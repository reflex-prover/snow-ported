#!/usr/bin/env python3
"""Compare the table `base` of src/protocol/Noise/pattern.rs with the patterns that the Noise specification prints.

  noise_patterns.py                          the table against noise_patterns.txt
  noise_patterns.py --extract <spec text>    print noise_patterns.txt from the text of the specification (revision 34, public domain)
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def patterns(path):
    """{name: (pre-messages, messages)} as printed; of a pattern printed twice, the first."""
    out, cur, pre, msgs = {}, None, [], []

    def flush():
        nonlocal cur, pre, msgs
        if cur and msgs:
            out.setdefault(cur, (tuple(pre), tuple(msgs)))
        cur, pre, msgs = None, [], []
    for line in open(path, encoding="utf8"):
        s = line.strip()
        if m := re.match(r"([NKXI]1?[NKXI]?1?):$", s):
            flush()
            cur = m[1]
        elif cur and s == "...":
            pre, msgs = msgs, []
        elif cur and (m := re.match(r"(->|<-)\s+([a-z, 0-9]+)$", s)):
            msgs.append((m[1], tuple(t.strip() for t in m[2].split(","))))
        elif s:
            flush()
    flush()
    return out


def table(path):
    """The same of `base`: the arrows are the turns."""
    out = {}
    text = open(path).read()
    body = text[text.index("pub open spec fn base("):]
    body = body[:body.index("\n}\n")]
    for name, kind, args in re.findall(r"Name::(\w+) => (oneway|interactive)\((.*)\),", body):
        args = args.replace("seq!", "")
        pre_i, pre_r, msgs = re.fullmatch(r"(\[S?\]), (\[S?\]), \[(.*)\]", args).groups()
        pre = [(way, ("s",)) for way, p in (("->", pre_i), ("<-", pre_r)) if p == "[S]"]
        msgs = [tuple(t.strip().lower() for t in m.split(",")) for m in re.findall(r"\[([^\[\]]*)\]", msgs)]
        if (kind == "oneway") != (len(name) == 1):
            sys.exit(f"{name}: {kind}")
        out[name] = (tuple(pre), tuple(("->" if i % 2 == 0 else "<-", m) for i, m in enumerate(msgs)))
    return out


def main():
    if sys.argv[1:2] == ["--extract"]:
        for name, (pre, msgs) in patterns(sys.argv[2]).items():
            print(f"{name}:")
            for way, ts in pre:
                print(f"  {way} {', '.join(ts)}")
            if pre:
                print("  ...")
            for way, ts in msgs:
                print(f"  {way} {', '.join(ts)}")
            print()
        return
    spec, ours = patterns(os.path.join(HERE, "noise_patterns.txt")), table(os.path.join(HERE, "../../src/protocol/Noise/pattern.rs"))
    bad = [n for n in sorted(set(spec) | set(ours)) if spec.get(n) != ours.get(n)]
    for n in bad:
        print(f"{n}: the specification has {spec.get(n)}, the table {ours.get(n)}")
    if bad or len(spec) != 38:
        sys.exit(1)
    print(f"noise patterns: {len(spec)}, as the specification prints them")


main()
