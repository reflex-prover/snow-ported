#!/usr/bin/env python3
"""Compare the port with the pinned upstream, item by item, and check that every difference is accounted for.

  scripts/snow/port_diff.py <upstream src> [--show [name]]

Items are the functions, the methods that a trait declares, the first line of a trait, and the types, type aliases and constants. Items of
one name (the `from` of each `From<..> for Error`) are compared together. Both sides are read as tokens, without comments, attributes
(so without `derive`), visibility and tests. On the port's side what Verus erases is removed first: contracts, proof blocks, ghost and tracked lets,
arguments and parameters, and specification functions. What is left must be upstream's item token for token. If it is not:

- the port's item carries a `[port, T<n>]` or `[fix F<n>]` tag for each kind of change, and
- docs/ghost-log/snow/port-audit.md has a row for the item that names the same tags.

An upstream item with no counterpart needs a `not ported` row, and a port item with no counterpart a row with its tags. A row for an item
that does not differ is an error too. Of the files that upstream does not have, journal.rs has one row for all it is, an item of the others (EMPTY) would
need a row, and the five of CLAIM are not looked at: they are not the port (surface.py lists what they have, and refuses a call of the port
into them).
"""
import difflib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASE = os.path.join(HERE, "..", "..")
PORT = os.path.join(CASE, "src/ports/snow")
AUDIT = os.path.join(CASE, "docs/ghost-log/snow/port-audit.md")
# The files have upstream's names. Of upstream's lib.rs only re-exports are left out; the resolvers in default.rs and ring.rs are the host's.
FILES = ["builder.rs", "cipherstate.rs", "constants.rs", "error.rs", "handshakestate.rs", "params/mod.rs", "params/patterns.rs", "resolvers/mod.rs",
         "stateless_transportstate.rs", "symmetricstate.rs", "transportstate.rs", "types.rs", "utils.rs"]
HOST = ["lib.rs", "resolvers/default.rs", "resolvers/ring.rs"]
# of the port alone: the ways to the host's functions that record (T1), the list of the modules, and the proofs. What is in the last four
# and not erased would need a row of its own; they have nothing.
OURS = {"journal.rs": {"T1"}}
EMPTY = ["mod.rs", "write_proof.rs", "read_proof.rs", "transport_proof.rs"]
# not of the port: the second statements, and the application and the host that the claim runs
CLAIM = ["drive.rs", "exec_bridge.rs", "contracts.rs", "published.rs", "hosts.rs"]
TOKEN = re.compile(r"""b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^'\\])'|'\w+|\d[\w.]*(?<!\.)|\w+|=>|->|::|==|!=|<=|>=|&&|\|\||\.\.=?|[-+*/%^]=|\S""", re.S)
TAG = re.compile(r"\[port, (T\d+(?:, T\d+)*)\]|\[fix (F\d+)")
# Upstream's text is read with these applied, everywhere: the same rewrites the port made (port-audit.md, "Read as the same").
READINGS = [
    (r"\bmessage_vec!\[((?:\s*&\[[^\]]*\]\s*,?)*)\s*\]", lambda m: "vec![" + m[1].replace("&[", "vec![") + "]"),
    (r"\bstatic_slice!\[Token: ([^\]]*)\]", r"&[\1]"),
]


def strip_comments(text):
    out = []
    for line in text.split("\n"):
        quoted = False
        for i, c in enumerate(line):
            if c == '"' and line[i - 1:i] != "\\" and line[i - 1:i + 2] != "'\"'":
                quoted = not quoted
            if not quoted and line.startswith("//", i):
                line = line[:i]
                break
        out.append(line)
    return "\n".join(out)


def close(t, i):
    """The index after the bracket that closes the one at i."""
    depth = 0
    while True:
        depth += (t[i] in "([{") - (t[i] in ")]}")
        i += 1
        if depth == 0:
            return i


def erase_contracts(text):
    """Drop requires / ensures / invariant / decreases up to the line that opens the body or ends the declaration (`{` or `;` alone, by the
    port's layout)."""
    out, skipping = [], False
    for line in text.split("\n"):
        if re.match(r"\s*(requires|ensures|invariant|invariant_except_break|decreases)\b", line):
            skipping = True
        if skipping and re.match(r"\s*[{;]\s*$", line):
            skipping = False
        if not skipping:
            out.append(line)
    return "\n".join(out)


def erase_proofs(text):
    while m := re.search(r"\bproof \{", text):
        i, depth = m.end(), 1
        while depth:
            depth += (text[i] == "{") - (text[i] == "}")
            i += 1
        text = text[:m.start()] + text[i:]
    return text


def erase_ghost(t):
    out, i = [], 0
    while i < len(t):
        if t[i] == "let" and t[i + 1] in ("ghost", "tracked"):
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            i += 1
        elif t[i] in ("Ghost", "Tracked") and t[i + 1] == "(":
            i = close(t, i + 1)
            if i < len(t) and t[i] == ":":  # a parameter: its type goes too
                depth = 0
                while not (depth == 0 and t[i] in ",)"):
                    depth += (t[i] in "<([") - (t[i] in ">)]")
                    i += 1
            if out[-1] == ",":
                out.pop()
            elif i < len(t) and t[i] == ",":
                i += 1
        elif t[i:i + 3] == ["pass", ":", "Tracked"]:  # the pass of a host function
            i += 3
            depth = 0
            while not (depth == 0 and t[i] in ",)"):
                depth += (t[i] in "<([") - (t[i] in ">)]")
                i += 1
            if out[-1] == ",":
                out.pop()
        elif t[i] == "->" and t[i + 1] == "(" and t[i + 3] == ":":
            end = close(t, i + 1)
            out += ["->"] + t[i + 4:end - 1]
            i = end
        else:
            out.append(t[i])
            i += 1
    return out


def unnamed(t):
    """A result that has a name only so that a proof can come after it: `let r = X; r }` is `X }`."""
    for i in range(len(t) - 3):
        if t[i:i + 3] == ["let", "r", "="]:
            j = i + 3
            while t[j] != ";":
                j = close(t, j) if t[j] in "([{" else j + 1
            if t[j + 1:j + 3] == ["r", "}"]:
                return unnamed(t[:i] + t[i + 3:j] + t[j + 2:])
    return t


def normal(t):
    """Layout only: trailing commas and visibility."""
    out, i = [], 0
    while i < len(t):
        if t[i] == "pub":
            i = close(t, i + 1) if i + 1 < len(t) and t[i + 1] == "(" and t[i + 2] in ("crate", "super") else i + 1
        elif t[i] == "," and i + 1 < len(t) and t[i + 1] in ")]}":
            i += 1
        else:
            out.append(t[i])
            i += 1
    return out


def items(root, path, port):
    """{(impl type or trait, name): (tokens, tags)} of a file."""
    text = open(os.path.join(root, path)).read()
    if not port:
        text = re.split(r"\n#\[cfg\(test\)\]\n(?:#\[cfg\([^{]*?\)\]\n)?mod \w+ \{", text)[0]
        text = re.sub(r"^(\s*)#\[must_use\] +(?=pub)", r"\1", text, flags=re.M)
    lines, found = text.split("\n"), {}
    owner = ""
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"(?:pub(?:\(crate\))? )?(?:unsafe )?(impl|trait)\b(?:<[^{]*?>)?\s+(.*?)\s*(?:where.*)?\{\s*(?://.*)?$", line)
        if m:
            owner = re.sub(r"^.* for ", "", m[2]) if m[1] == "impl" else re.sub(r":.*", "", m[2])
            owner = re.sub(r"&?'\w+ ?|<.*>", "", owner).strip()
            if m[1] == "trait":
                found[("", owner)] = (normal(TOKEN.findall(strip_comments(line))), {x for a, b in TAG.findall(line) for x in (a or b).split(", ")})
        elif re.match(r"\}", line):
            owner = ""
        m = re.match(r"(\s*)(?:pub(?:\(\w+\))? )?((?:open |closed |uninterp |broadcast )*(?:spec|proof) )?(?:const )?(fn|struct|enum|const|type|ghost struct|tracked struct) (\w+)", line)
        if not m or (m[3] == "type" and m[1]):  # the types of an `impl` belong to its functions
            i += 1
            continue
        # up to the `}` or `;` at the item's own indentation, or to the end of its one line
        j = i
        while not (re.match(re.escape(m[1]) + r"(\}|;)", lines[j]) or (j == i and re.search(r"[;}]\s*(//.*)?$", line))
                   or (re.match(re.escape(m[1]) + r"\S.*;\s*$", lines[j]) and "{" not in "".join(lines[i:j + 1]))):
            j += 1
        head = i
        while head > 0 and re.match(r"\s*(//|#\[)", lines[head - 1]):
            head -= 1
        body = "\n".join(lines[i:j + 1])
        if not m[2] and "ghost" not in m[3] and "tracked" not in m[3]:
            tags = {x for a, b in TAG.findall("\n".join(lines[head:j + 1])) for x in (a or b).split(", ")}
            code = strip_comments(body)
            if port:
                code = re.sub(r"\bhide\([\w:]+\);|^\s*assert\([^;]*\);\s*$", "", erase_contracts(erase_proofs(code)), flags=re.M)
            else:
                for a, b in READINGS:
                    code = re.sub(a, b, code, flags=re.S)
            tokens = TOKEN.findall(re.sub(r"#!?\[[^\n]*?\]\s*$", "", code, flags=re.M))
            if port:
                tokens = unnamed(erase_ghost(tokens))
            before = found.get((owner, m[4]), ([], set()))
            found[(owner, m[4])] = (before[0] + normal(tokens), before[1] | tags)
        i = j + 1
    return found


def audited():
    """{item: tags, or None when it is not ported} from the tables of port-audit.md."""
    rows = {}
    for line in open(AUDIT):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not cells[0].startswith("`"):
            continue
        for name in re.findall(r"`([^`]+)`", cells[0]):
            if name in rows:
                sys.exit(f"{name}: two rows")
            rows[name] = None if cells[1] == "not ported" else set(re.findall(r"[TF]\d+", cells[1]))
    return rows


def main():
    up_dir = sys.argv[1]
    show = "--show" in sys.argv
    only = sys.argv[-1] if show and sys.argv[-1] != "--show" else None
    rows, used, errors = audited() if os.path.exists(AUDIT) else {}, set(), []
    verbatim = changed = missing = own = 0
    for root, known in ((PORT, FILES + EMPTY + CLAIM + list(OURS)), (up_dir, FILES + HOST)):
        for d, _, names in os.walk(root):
            for x in names:
                x = os.path.relpath(os.path.join(d, x), root)
                if x.endswith(".rs") and x not in known:
                    errors.append(f"{x}: a file that is not compared")
    for f, want in OURS.items():
        used.add(f)
        if rows.get(f) != want:
            errors.append(f"{f}: needs a row with {sorted(want)}")
    for f in FILES + EMPTY:
        up, port = {} if f in EMPTY else items(up_dir, f, False), items(PORT, f, True)
        for key in sorted(set(up) | set(port)):
            name = f"{f}: {key[0]}::{key[1]}" if key[0] else f"{f}: {key[1]}"
            a, (b, tags) = up.get(key, (None, None))[0], port.get(key, (None, set()))
            if a == b:
                verbatim += 1
                if name in rows:
                    errors.append(f"{name}: has a row and does not differ")
                continue
            used.add(name)
            if show and (only is None or only in name):
                print(f"--- {name}  tags {sorted(tags)}")
                if a and b:
                    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
                        if tag != "equal":
                            print(f"    - {' '.join(a[i1:i2])}\n    + {' '.join(b[j1:j2])}")
                else:
                    print("    upstream only" if a else "    port only")
            if b is None:
                missing += 1
                if name not in rows or rows[name] is not None:
                    errors.append(f"{name}: not in the port, and no `not ported` row")
                continue
            changed += a is not None
            own += a is None
            if not tags:
                errors.append(f"{name}: differs and carries no tag")
            elif rows.get(name) != tags:
                errors.append(f"{name}: tags {sorted(tags)}, audited as {sorted(rows[name]) if rows.get(name) else rows.get(name, 'no row')}")
    for name in sorted(set(rows) - used):
        errors.append(f"{name}: a row for no difference")
    print(f"{verbatim} items as upstream, {changed} changed, {own} only in the port, {missing} not ported")
    if not show:
        print("\n".join(errors))
        if errors:
            sys.exit(1)
    if verbatim < 50:
        sys.exit("too little compared")


main()
