"""From the checkout: python3 -I x86/proofs/c_call_tools/verify.py RECEIPT."""
import collections
import csv
import hashlib
import subprocess
import sys
from pathlib import Path

out = Path(sys.argv[1])
def table(name, header=False):
    with (out / name).open() as f:
        return list((csv.DictReader if header else csv.reader)(f,delimiter="\t"))

sources = table("statements.tsv")
coverage = table("coverage.tsv",True)
forms = table("proved-forms.tsv",True)
mutants = table("mutations.tsv")
assert [r[2] for r in sources] == [r["binding"] for r in coverage]
assert len(set(r[2] for r in sources)) == len(sources)
proved = {r["binding"]:r["classification"] for r in coverage if r["classification"]!="not covered"}
assert proved == {r["binding"]:r["claim"] for r in forms}
assert len(forms) == len(proved)
catalogue = (out/"theorem-names.txt").read_text().splitlines()
assert catalogue == ["X86_C_CALL_SCHEMA_" + r["binding"] for r in forms]
assert len(set(catalogue)) == len(catalogue)
print("stable theorem names in source order", len(catalogue))
assert all(r["classification"] in {"exact","corollary","not covered"} for r in coverage)
assert all(r["evidence"].strip() for r in coverage)
assert [m[0] for m in mutants] == [r[0] for r in table("negative-inputs.tsv")]
assert all(m[1]=="rejected" for m in mutants)
print("source bindings",len(sources),"unique verdicts",len(coverage),"printed HOL conclusions",len(forms))
print("mutation rejections",len(mutants))
computed = {r[2] for r in sources if r[3].startswith("ADD_IBT_RULE ")}
print("computed",dict(collections.Counter(row["classification"] for row in coverage if row["binding"] in computed)))
for label, filt in [
    ("all",lambda s: True),("SysV",lambda s: "WINDOWS" not in s),
    ("Win64",lambda s: "WINDOWS" in s),("CORRECT",lambda s: s.endswith("CORRECT")),
    ("SAFE",lambda s: s.endswith("SAFE")),
]:
    counter=collections.Counter(r["classification"] for r in coverage if filt(r["binding"]))
    print(label,*(counter[k] for k in ["exact","corollary","not covered"]))
print("X25519",dict(collections.Counter(r["classification"] for r in coverage if r["source"]=="x86/proofs/curve25519_x25519.ml")))
print("discharged length evidence",sum("; discharged " in r["evidence"] for r in coverage))
print("open length premises",sum(r["evidence"].startswith("under ") for r in coverage))
print("memory-only SAFE predicates",sum("memory-only" in r["evidence"] for r in coverage))
print("address-specific successful forms",sum("_AT " in r["HOL conclusion"] for r in forms))
digests=set(tuple(r) for r in table("loaded-md5.tsv"))
for name in ["base.ml","c_call.ml","c_call_equiv.ml","c_call_corpus.ml","x86.ml"]:
    src=subprocess.check_output(["git","show","HEAD:x86/proofs/"+name])
    digest=hashlib.md5(src).hexdigest()
    assert (name,digest) in digests,(name,digest)
    print("HOL loaded committed source bytes",name,digest)
log = (out/"log").read_text()
assert "X86 C_CALL CORPUS COMPLETE" in log
assert f"Retained {len(catalogue)} named corpus theorems" in log
audit = log.split("BEGIN HOL AXIOMS\n",1)[1].split("\nEND HOL AXIOMS",1)[0]
assert audit.startswith("|-") and len(audit.splitlines()) >= 3
print("explicit kernel axioms", audit, sep="\n")
print("coverage/receipt cross-check PASS")
