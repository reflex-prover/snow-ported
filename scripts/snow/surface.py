#!/usr/bin/env python3
"""What Verus does not compare: the functions that the port has, the ones it calls outside, and whether they return.

  scripts/snow/surface.py CRATE.VIR [--src SRC] [--list]

CRATE.VIR is what `verus --log vir` writes for snow_harness.rs; SRC is the case's src. The second statements (contracts.rs, published.rs,
hosts.rs) fail when something that they name changes. This script fails when there is something that they do not name.

In src/ports/snow the five files of CLAIM are not the port: the second statements, and the application and the host that the claim runs.
All others are, also the three of PROOFS, which hold its proofs. "A function" is one that is compiled, not a specification or a proof.

  1. a function in src/ports/snow, of the port or not, that is not in surface/functions.txt, or one there that is gone; two of one name;
     any function in a file of PROOFS, or in this crate and not in src/ports/snow;
  2. a function that upstream exports (marked `exported` there) and that contracts.rs does not call;
  3. a function of one of the host's five traits that the adapters of hosts.rs do not pass on, in one direction or the other;
  4. a function outside this crate that the port calls and that is not in surface/calls.txt, or one there that is not called; a call of
     the port to a function of CLAIM, or a file, other than these, that names one of these modules;
  5. a function or a loop that Verus was told not to ask an end of;
  6. a type, a field, a variant or a constant in src/ports/snow, of the port or not, that is not in surface/types.txt, or one there that
     is gone;
  7. in a file under src, code outside `verus! { }`, a `static`, a macro of its own, `unsafe`, or an attribute that the case does not need:
     with `cfg`, what is compiled is not what Verus read; a block comment or a raw string, which this script does not read;
     a file under src that is neither in ports/snow nor in protocol/Noise nor the harness, where nothing looks for what is taken on trust;
     code of Verus in the harness, or a `#[path]` there to a file that is not of ReFlex's framework;
  8. an array of the port, or a function of it that uses memory of the heap, that is not in surface/memory.txt, or one there that is
     gone; or a function of the port that calls itself, on whatever way. A proof says nothing of memory: with these three the port needs
     no more for a long message than for a short one, and a constant amount of stack. Arrays are found by their text, `[x; n]`: one
     that is put together of others, in tuples or as `[x, x]`, is not found.
  9. what Verus takes on trust in this crate, but in ReFlex's framework: a function with no body or with one that Verus does not read, a
     contract for a function of another crate, and the words `assume`, `admit`, `axiom` and `uninterp` in the text. The manifest of trusted
     items is made from the text line by line, and does not find an `assume` with a space behind it.

So 1, 5, 6, 7 and 9 are for every file of src/ports/snow, and 4 and 8 for the port alone: what the files of CLAIM call outside, and what
memory they use, is not looked at.

--list prints the lists as they would be now."""
import os
from pathlib import Path
import re
import subprocess
import sys

CASE = Path(__file__).resolve().parents[2]
# not the port: the second statements, and the application and the host that the claim runs
CLAIM = {"contracts.rs", "drive.rs", "exec_bridge.rs", "hosts.rs", "published.rs"}
# proofs of the port
PROOFS = {"read_proof.rs", "transport_proof.rs", "write_proof.rs"}
TRAITS = {"types": ["Random", "Dh", "Cipher", "Hash"], "resolvers": ["CryptoResolver"]}
ATTRIBUTES = {"derive", "trigger", "verifier::loop_isolation", "verifier::opaque", "verifier::spinoff_prover", "verifier::type_invariant"}
HARNESS = {"allow", "path", "verifier::deprecated_postcondition_mut_ref_style"}  # in snow_harness.rs
FRAMEWORK = re.compile(r"\.\./\.\./\.\./\.\./src/protocol/ghost_log_\w+\.rs")
SPAN = re.compile(r'^\(@ "([^"]+?):(\d+):\d+: ')
NO_END = re.compile(r":(exec_allows_no_decreases_clause|exec_assume_termination|assume_termination)\s+true")
TRUST = re.compile(r":is_external_body\s+true")


def reflex():
    root = os.environ.get("REFLEX_ROOT") or subprocess.run(["git", "-C", str(CASE), "rev-parse", "--show-superproject-working-tree"],
                                                          text=True, stdout=subprocess.PIPE, check=True).stdout.strip()
    sys.path.insert(0, str(Path(root) / "scripts/locality"))
    sys.dont_write_bytecode = True
    import parse_vir
    return parse_vir


def owner(lines, n):
    """The `impl` or `trait` around line n, or for a derived function the type it is derived for."""
    if lines[n - 1].startswith("#[derive("):
        return "derived for " + next(m[1] for line in lines[n:] if (m := re.match(r"pub (?:struct|enum) (\w+)", line)))
    for line in reversed(lines[:n]):
        if m := re.match(r"(?:unsafe )?impl\b(?:<[^>]*>)? ?(.*?) \{", line):
            return re.sub(r"<'\w+>", "", m[1])
        if m := re.match(r"pub trait (\w+)", line):
            return m[1]
        if re.match(r"\}|(pub |#\[.*\] )*(proof |open spec |closed spec |tracked |exec )*fn\b", line):
            break
    return ""


def code(text):
    """The text without line comments, and without what is between quotes."""
    return re.sub(r"""//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\[^']+|\\'|[^'\\\n])'""", lambda m: "" if m[0][0] == "/" else m[0][0] * 2, text)


def outside(text):
    """What is outside `verus! { }`."""
    out = ""
    while (i := text.find("verus! {")) >= 0:
        out, depth, k = out + text[:i], 1, i + len("verus! {")
        while depth:
            depth += (text[k] == "{") - (text[k] == "}")
            k += 1
        text = text[k:]
    return out + text


def types(file, text):
    """Every type and constant that a file declares, one a line, with its derives, its parts and what it is made of."""
    text, out = code(text), []
    for m in re.finditer(r"((?:^[ \t]*#\[[^\]]*\]\n)*)^[ \t]*((?:pub(?:\([\w ]+\))? )?(?:tracked |ghost )?(?:struct|enum|union|type|const|trait)\b(?! fn\b))", text, re.M):
        k, depth = m.end(), 0
        while k < len(text) and not (depth == 0 and text[k] in ";{"):  # `;` may also be inside an array type
            depth += (text[k] in "([") - (text[k] in ")]")
            k += 1
        if text[k] == "{" and not m[2].endswith("trait"):
            depth, k = 1, k + 1
            while depth:
                depth += (text[k] == "{") - (text[k] == "}")
                k += 1
        derives = "".join(re.findall(r"#\[(derive\([^)]*\))\]", m[1]))
        out.append(" ".join(f"{file} {derives} {text[m.start(2):k]}".split()))
    return out


def arrays(text):
    """Every array type and array expression with a length, `[x; n]`, as it is written."""
    text, out, open_at = code(text), set(), []
    for k, ch in enumerate(text):
        if ch == "[":
            open_at.append([k, False, 0])
        elif ch in "({" and open_at:
            open_at[-1][2] += 1
        elif ch in ")}" and open_at:
            open_at[-1][2] -= 1
        elif ch == ";" and open_at and open_at[-1][2] == 0:
            open_at[-1][1] = True
        elif ch == "]" and open_at:
            start, is_array, _ = open_at.pop()
            if is_array:
                out.add("array " + " ".join(text[start:k + 1].split()))
    return out


def circle(graph):
    """The functions that lie on a way back to themselves."""
    out = []
    for start in graph:
        seen, todo = set(), list(graph[start])
        while todo:
            g = todo.pop()
            if g not in seen:
                seen.add(g)
                todo += graph.get(g, ())
        if start in seen:
            out.append(start)
    return sorted(out)


def read_list(path):
    rows = [re.split(r"(?:^|\s)#", line)[0].rstrip() for line in path.read_text().split("\n")]
    return [row for row in rows if row]


def main():
    vir = Path(sys.argv[1])
    src = Path(sys.argv[sys.argv.index("--src") + 1]) if "--src" in sys.argv else CASE / "src"
    port = src / "ports/snow"
    parse = reflex()
    texts = {}
    have, claim, calls, stated, passed, declared, wrong = {}, {}, {}, set(), {}, set(), []
    graph, heap, modes = {}, set(), {}
    for item in parse.items(str(vir)):
        f, m = parse.parse_item(item), SPAN.match(item)
        if not f:
            continue
        modes[f["path"]] = f["mode"]
        if not f["path"].startswith("lib::"):
            if m and re.search(r"src/(?:ports/snow|protocol/Noise)/[\w/]+\.rs$", m[1]):
                wrong.append(f"{m[1].split('src/')[-1]}: says what {f['path']} does, which is of another crate")
            continue
        if not m:
            raise SystemExit(f"no place in the text for {f['path']}")
        path, line = f["path"].removeprefix("lib::ports::snow::"), int(m[2])
        file = m[1].split("src/ports/snow/")[-1]
        if x := NO_END.search(item):
            wrong.append(f"{m[1].split('src/')[-1]}: {path.split('::')[-1]}: Verus is told not to ask that it ends ({x[1]})")
        if TRUST.search(item) and not f["path"].startswith("lib::protocol::ghost_log_"):
            wrong.append(f"{m[1].split('src/')[-1]}: {path.split('::')[-1]}: is taken on trust")
        if f["mode"] != "Exec" or "default%" in path:  # Verus lists a default body again for each implementation
            continue
        if path == f["path"]:
            wrong.append(f"{path}: a function that is compiled, and not in src/ports/snow")
            continue
        if file not in texts:
            texts[file] = (port / file).read_text().split("\n")
        who = owner(texts[file], line)
        name = f"{file} {who + '::' if who else ''}{path.split('::')[-1]}"
        if name in have or name in claim:
            wrong.append(f"{name}: two functions of this name")
        if file in PROOFS:
            wrong.append(f"{name}: a function that is compiled, in a file of proofs")
        used = set(f["sections"].get("body", []))
        module, _, rest = path.partition("::")
        if module in TRAITS and rest.split("::")[0] in TRAITS[module] and rest.count("::") == 1:
            declared.add(path)
        if file == "contracts.rs":
            stated |= used
        if file == "hosts.rs":
            passed.setdefault(who, set()).update(used)
            passed[who].add("has " + path.split("::")[-1])
        if file in CLAIM:
            claim[name] = f["path"]
        else:
            have[name] = f["path"]
            graph[f["path"]] = used
            for g in used:
                if not g.startswith("lib::"):
                    calls.setdefault(g, name)
                    if g.startswith("alloc::") and g.split("::")[-1] not in ("len", "as_str", "deref_mut") or g.endswith("::clone"):
                        heap.add((name, g))
    calls = {g: n for g, n in calls.items() if modes.get(g) == "Exec"}
    if not have or not declared:
        raise SystemExit("no functions of the port in " + str(vir))

    for name, path in have.items():
        for g in sorted(graph[path] & set(claim.values())):
            wrong.append(f"{name}: calls {g.removeprefix('lib::ports::snow::')}, which is not of the port")

    parts, memory = [], {f"heap {name}: {g}" for name, g in heap if modes.get(g) == "Exec"}
    for path in sorted(port.rglob("*.rs")):
        parts += types(path.relative_to(port), path.read_text())
        if str(path.relative_to(port)) not in CLAIM:
            memory |= arrays(path.read_text())
    listed = {}
    for row in read_list(port / "surface/functions.txt"):
        name, _, mark = row.rpartition(" ")
        listed[name.strip()] = mark
    if "--list" in sys.argv:
        for name in sorted([*have, *claim]):
            print(name, listed.get(name, "claim" if name in claim else "inside"))
        print("\n".join(sorted(calls)))
        print("\n".join(parts))
        print("\n".join(sorted(memory)))
        return 0
    for name in sorted({*have, *claim} - set(listed)):
        wrong.append(f"{name}: not in surface/functions.txt")
    for name in sorted(set(listed) - {*have, *claim}):
        wrong.append(f"{name}: in surface/functions.txt, but not in src/ports/snow")
    for name, mark in sorted(listed.items()):
        if mark not in ("exported", "host", "inside", "claim") or (mark == "claim") != (name.split(" ")[0] in CLAIM):
            wrong.append(f"{name}: marked `{mark}` in surface/functions.txt")
        if mark == "exported" and name in have and have[name] not in stated:
            wrong.append(f"{name}: exported, and contracts.rs does not call it")
    for path in sorted(declared):
        trait, name = path.split("::")[1:]
        there = [fs for who, fs in passed.items() if who.endswith(f"{trait} for ToPort<T>")]
        back = [fs for who, fs in passed.items() if who.endswith("for OfPort<T>")]
        if trait == "CryptoResolver":  # a resolver is asked only when it is sound: resolver_gives
            back = [fs for who, fs in passed.items() if who == ""]
        if not any(f"has {name}" in fs for fs in there) or not any("lib::ports::snow::" + path in fs for fs in back):
            wrong.append(f"{trait}::{name}: a function of the host that hosts.rs does not state")
    known = set(read_list(port / "surface/calls.txt"))
    for g in sorted(set(calls) - known):
        wrong.append(f"{calls[g]}: calls {g}, which is not in surface/calls.txt")
    for g in sorted(known - set(calls)):
        wrong.append(f"{g}: in surface/calls.txt, but not called")
    kinds = read_list(port / "surface/types.txt")
    for x in sorted(set(parts) - set(kinds)):
        wrong.append(f"{x}: not in surface/types.txt")
    for x in sorted(set(kinds) - set(parts)):
        wrong.append(f"{x}: in surface/types.txt, but not in src/ports/snow")
    room = read_list(port / "surface/memory.txt")
    for x in sorted(memory - set(room)):
        wrong.append(f"{x}: not in surface/memory.txt")
    for x in sorted(set(room) - memory):
        wrong.append(f"{x}: in surface/memory.txt, but not in the port")
    for x in circle(graph):
        wrong.append(f"{x}: calls itself")
    for path in sorted(src.rglob("*.rs")):
        text, file = code(path.read_text()), path.relative_to(src)
        if str(file) not in {f"ports/snow/{x}" for x in CLAIM}:
            for x in sorted(set(re.findall(r"\b(?:" + "|".join(x.removesuffix(".rs") for x in sorted(CLAIM)) + r")\b", re.sub(r"\bmod \w+;", "", text)))):
                wrong.append(f"{file}: names the module {x}, which is not of the port")
        for x in re.findall(r'\bpath\s*=\s*"([^"]*)"', path.read_text()):
            if not FRAMEWORK.fullmatch(x):
                wrong.append(f"{file}: takes a module from {x}")
        if str(file) == "snow_harness.rs" and "verus!" in text:
            wrong.append(f"{file}: has code of Verus")
        elif str(file) != "snow_harness.rs" and not str(file).startswith(("ports/snow/", "protocol/Noise/")):
            wrong.append(f"{file}: a file that is neither of the port nor of the specification")
        for x in re.findall(r"^.*(?:/\*|\bb?r#*\").*$", text, re.M):
            wrong.append(f"{file}: a block comment or a raw string: {x.strip()[:80]}")
        for part in re.split(r"[;}]", re.sub(r"\{[\w\s:,*]*\}", "", outside(text))):
            part = re.sub(r"#!?\[[^\]]*\]", "", part).strip()
            if part and not re.fullmatch(r"(pub )?(use [\w:\s,*]+|mod \w+( \{\s*(pub )?mod \w+)?)", part):
                wrong.append(f"{file}: outside `verus! {{ }}`: {' '.join(part.split())[:80]}")
        for x in sorted(set(re.findall(r"\b(?:assume\w*|admit|axiom|uninterp)\b", re.sub(r"#\s*!?\s*\[[^\]]*\]", "", text)))):
            wrong.append(f"{file}: the word `{x}`")
        for x in re.findall(r"#\s*!?\s*\[\s*([\w:]+)", text):
            if x not in ATTRIBUTES and not (x in HARNESS and str(file) == "snow_harness.rs"):
                wrong.append(f"{file}: the attribute `{x}`")
        for x in re.findall(r"^.*(?:\bcfg!|\bstatic\s+(?:mut\s+)?\w+\s*:|\bthread_local!|\bmacro_rules!|\bunsafe\b|\basm!|\binclude!).*$", text, re.M):
            wrong.append(f"{file}: {x.strip()[:80]}")
    for x in wrong:
        print("surface: " + x)
    print(f"surface: {len(have)} functions, {sum(m == 'exported' for m in listed.values())} exported, {len(declared)} of the host, {len(claim)} of the claim, {len(calls)} called outside, "
          f"{len(parts)} types and constants, {len(memory)} uses of memory: "
          + (f"{len(wrong)} wrong" if wrong else "ok"))
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
