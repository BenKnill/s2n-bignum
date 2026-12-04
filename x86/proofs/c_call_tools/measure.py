"""From the x86 builder's clone, run python3 -I x86/proofs/c_call_tools/measure.py RECEIPT_DIR."""
import collections
import csv
import re
import sys
from pathlib import Path

d = Path(sys.argv[1])
tokens = re.compile(r"0x[\da-fA-F]+|\d+|[A-Za-z_][\w']*|<=>|==>|/\\|\\/|:>|,,|[^\s]")
cost = lambda s: len(tokens.findall(s))
with (d / "statements.tsv").open() as f:
    rows = list(csv.reader(f, delimiter="\t"))
names = [r[2] for r in rows]
print("bindings", len(rows), "distinct names", len(set(names)), "files", len(set(r[0] for r in rows)))
print("kinds", dict(collections.Counter(n.rsplit("_",1)[1] for n in names)))
print("computed", sum(not r[3] or r[3].startswith("ADD_IBT_RULE ") for r in rows))
defs = Path("x86/proofs/c_call.ml").read_text()
for term in re.findall(chr(96)+"([^"+chr(96)+"]+)"+chr(96), defs):
    print("definition tokens", term.split()[0], cost(term))
for expr in ["if stack = 0 then [] else [(base,stack)]", "[(base,stack)]",
             "if precise then", "else (\\s s'. T)", "stack + 8", "stack",
             "T", "F", "trace pc base ra"]:
    print("choice tokens",repr(expr),cost(expr))
for term in re.findall(chr(96)+"([^"+chr(96)+"]+)"+chr(96),Path("x86/proofs/curve25519_x25519_c_call.ml").read_text()):
    win = "C_CALL_WIN64" in term
    n = "CURVE25519_X25519_BYTE_" + ("WINDOWS_" if win else "") + "SUBROUTINE_CORRECT"
    old = next(r[3] for r in rows if r[2] == n)
    print("byte theorem tokens",n,cost(old),cost(term))
if (d / "coverage.tsv").exists():
    with (d / "coverage.tsv").open() as f:
        table=list(csv.DictReader(f,delimiter="\t"))
    assert names == [r["binding"] for r in table], "incomplete coverage"
    for name, fn in [("all",lambda n:True),("SysV",lambda n:"WINDOWS" not in n),
                     ("Win64",lambda n:"WINDOWS" in n),("CORRECT",lambda n:n.endswith("CORRECT")),
                     ("SAFE",lambda n:n.endswith("SAFE"))]:
        print("coverage",name,dict(collections.Counter(r["classification"] for r in table if fn(r["binding"]))))
    print("uncovered",collections.Counter(r["evidence"] for r in table if r["classification"]=="not covered"))
    print("conditional exact",sum(r["evidence"].startswith("under ") for r in table))
    print("X25519",collections.Counter(r["classification"] for r in table if r["source"]=="x86/proofs/curve25519_x25519.ml"))
    if (d / "mutations.tsv").exists():
        print("mutation outcomes",collections.Counter(r.split("\t")[1] for r in (d/"mutations.tsv").read_text().splitlines()))
