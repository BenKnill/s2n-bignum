"""Extract public theorem quotations. Run from the repository root.

python3 -I x86/proofs/c_call_inputs.py NEW_DIRECTORY
All verdicts, including the negative tests, are produced separately by HOL.
"""
import argparse
import hashlib
import re
from pathlib import Path

BINDING = re.compile(r"^let ([A-Z0-9_]*SUBROUTINE_(?:CORRECT|SAFE))\s*=", re.M)
PROVE = re.compile(r"\bprove\s*\(\s*\x60([^\x60]+)\x60", re.S)


def uncomment_ml(text):
    """Blank nested OCaml comments, preserving offsets, strings, and quotations."""
    out = list(text)
    depth = 0
    quote = ""
    i = 0
    while i < len(text):
        c = text[i]
        pair = text[i:i + 2]
        if depth:
            if pair in {"(*", "*)"}:
                depth += 1 if pair == "(*" else -1
                out[i:i + 2] = "  "
                i += 2
                continue
            if c != "\n":
                out[i] = " "
        elif quote:
            if quote == '"' and c == "\\":
                i += 2
                continue
            if c == quote:
                quote = ""
        elif pair == "(*":
            depth = 1
            out[i:i + 2] = "  "
            i += 2
            continue
        elif c in {'"', chr(96)}:
            quote = c
        i += 1
    if depth or quote:
        raise ValueError("unterminated OCaml comment or quotation")
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--hol-dir", type=Path)
    options = parser.parse_args()
    dest = options.directory
    dest.mkdir(parents=True, exist_ok=True)
    if options.hol_dir:
        ring = (options.hol_dir / "Library/ringtheory.ml").read_text()
        start = ring.index("let ring_tybij =")
        binding = ring[start:ring.index(";;", start) + 2]
        (dest / "ring_type.ml").write_text(binding + "\n")
        print("ring_tybij source SHA256", hashlib.sha256(binding.encode()).hexdigest())
        # Evaluate only the upstream byte assertions, relocation definitions
        # and trims. No instruction decoder or correctness proof is needed.
        with (dest / "literal_lengths.ml").open("x") as ml:
            names = []
            for routine in ("curve25519_x25519base", "curve25519_x25519base_alt"):
                path = Path("x86/proofs", routine + ".ml")
                raw = path.read_text()
                for suffix in ("body", "mc", "tmc", "windows_mc", "windows_tmc"):
                    name = routine + "_" + suffix
                    begin = re.search(r"^let " + name + r"(?=[ ,:])", raw, re.M)
                    end = raw.index(";;", begin.end()) + 2
                    ml.write(raw[begin.start():end] + "\n")
                    if suffix != "body":
                        names.append(name)
            ml.write("""let x86_call_prove_length def =
  let vs,_ = strip_forall (concl def) in
  let len = AP_TERM `LENGTH:byte list->num` (SPEC_ALL def) in
  GENL vs (CONV_RULE (RAND_CONV
    (REWRITE_CONV [LENGTH; LENGTH_APPEND; LENGTH_BYTELIST_OF_NUM;
                   LENGTH_BYTELIST_OF_INT] THENC NUM_REDUCE_CONV)) len);;
""")
            ml.write("let x86_call_lengths = map x86_call_prove_length [" +
                     "; ".join(names) + "];;\n")
    sample = None
    with (dest / "statements.tsv").open("x") as stream:
        for path in sorted(Path("x86").rglob("*.ml")):
            raw = path.read_text()
            if not BINDING.search(raw):
                continue
            text = uncomment_ml(raw)
            for bind in BINDING.finditer(text):
                name = bind[1]
                end = text.index(";;", bind.end())
                block = text[bind.end():end]
                match = PROVE.search(block)
                if match:
                    # A local 'let th = prove ... in ... th' returns that theorem.
                    if "let th =" in block[:match.start()] and not block.rstrip().endswith("th"):
                        raise ValueError(f"transformed inner quotation at {name}")
                    quoted = " ".join(re.sub(r"//[^\n]*", "", match[1]).split())
                elif re.fullmatch(r"\s*ADD_IBT_RULE\s+\w+\s*", block):
                    quoted = "ADD_IBT_RULE " + block.split()[1]
                else:
                    raise ValueError(f"unrecognized binding {name}")
                loc = text.count("\n", 0, bind.start()) + 1
                print(path, loc, name, quoted, sep="\t", file=stream)
                if name == "CURVE25519_X25519_BYTE_WINDOWS_SUBROUTINE_CORRECT":
                    sample = quoted

    if sample is None:
        raise ValueError("missing mutation baseline")
    changes = [
        ("remove return-slot value", "read (memory :> bytes64 stackpointer) s = returnaddress", "T"),
        ("move saved return slot", "bytes64 stackpointer", "bytes64 (word_add stackpointer (word 8))"),
        ("swap point and scalar", "[res; scalar; point]", "[res; point; scalar]"),
        ("replace Win64 argument convention", "WINDOWS_C_ARGUMENTS", "C_ARGUMENTS"),
        ("return to another address", "read RIP s = returnaddress", "read RIP s = word 0"),
        ("pop sixteen bytes", "word_add stackpointer (word 8)", "word_add stackpointer (word 16)"),
        ("allow writes to return slot", "(word_sub stackpointer (word 480),488)",
         "(word_sub stackpointer (word 480),480)"),
        ("drop output/code separation", "nonoverlapping (res,32) (word pc,LENGTH curve25519_x25519_windows_mc)", "T"),
        ("change register clobber frame", "WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI",
         "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI"),
        ("change writable result size", "MAYCHANGE [memory :> bytes(res,32)", "MAYCHANGE [memory :> bytes(res,31)"),
        ("drop scalar memory precondition", "read (memory :> bytes(scalar,32)) s = n", "T"),
        ("change RFC result", "rfcx25519(n,X)", "rfcx25519(X,n)"),
    ]
    with (dest / "negative-inputs.tsv").open("x") as negatives:
        for tag, old, new in changes:
            if sample.count(old) != 1:
                raise ValueError(f"ambiguous mutation {tag}")
            print(tag, sample, sample.replace(old, new), sep="\t", file=negatives)


if __name__ == "__main__":
    main()
