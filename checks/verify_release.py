"""Check this distribution and run the short arithmetic checks offline.

Python 3.10+, standard library only. To rebuild the proofs, use lean/verify.py.
SHA256SUMS detects mismatched files, not replacement of the manifest itself.
"""

import hashlib
import importlib.util
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_files():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    names = set()
    for row in manifest:
        expected, name = row.split("  ", 1)
        rel = PurePosixPath(name)
        need(name and name == rel.as_posix() and not rel.is_absolute() and ".." not in rel.parts
             and "\\" not in name and ":" not in name and name not in names, "Invalid manifest path")
        file = (ROOT / name).resolve()
        need(ROOT in file.parents and file.is_file(), "Missing file " + name)
        need(re.fullmatch("[0-9a-f]{64}", expected) and digest(file) == expected,
             "Hash mismatch for " + name)
        names.add(name)
    for name in ("Iannucci.pdf", "lean/verify.py", "lean/verification.txt",
                 "checks/verify_example.py", "checks/primes.json", "checks/verify_release.py"):
        need(name in names, "Missing manifest entry for " + name)
    print(f"PASS. {len(names)} file digests match SHA256SUMS.", flush=True)


def verify_record():
    lean = ROOT / "lean"
    spec = importlib.util.spec_from_file_location("proof_guide", lean / "verify.py")
    guide = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guide)
    record = (lean / "verification.txt").read_text(encoding="utf-8")
    need(guide.MODULES and len(guide.MODULES) == 25, "Module count")
    need(set(guide.MODULES) == {p.stem for p in lean.glob("*.lean")}, "Module list")
    need(record.startswith("Lean (version 4.29.0,"), "Unexpected compiler version")
    lines = record.splitlines()
    total = 0
    for module, expected in guide.MODULES.items():
        source = lean / (module + ".lean")
        names = re.findall(r"(?m)^#print axioms Iannucci\.([\w.]+)\s*$",
                           source.read_text(encoding="utf-8"))
        need(names == expected, "Declared axiom report list for " + module)
        head = module + " SHA-256 " + digest(source)
        tail = f"All {len(names)} axiom reports passed for {module}."
        need(lines.count(head) == lines.count(tail) == 1, "Record for " + module)
        report = "\n".join(lines[lines.index(head)+1:lines.index(tail)])
        guide.check_axioms(report, names)
        need(lines.count("replaying " + module) == 1, "Replay record for " + module)
        total += len(names)
    need(total == 130 and lines[-1] ==
         "PASS. All 25 modules compiled. All 130 axiom reports and all replays passed.",
         "Incomplete summary")
    print("PASS. The recorded source hashes, 130 axiom reports and 25 replays match.", flush=True)
    print("This reads the record. Run lean/verify.py for fresh proof checking.", flush=True)


def run_script(command, compare=None):
    out = subprocess.run([sys.executable, "-B", *command], cwd=HERE, check=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding="utf-8").stdout
    if compare:
        need(out == (HERE / compare).read_text(encoding="utf-8"), "Mismatch with " + compare)
    print("PASS. " + " ".join(command), flush=True)
    return out


def main():
    sys.dont_write_bytecode = True
    verify_files()
    verify_record()
    run_script(["verify_example.py"], "example.txt")
    # The unit tests include the 10,000-exponent check and its transcript.
    run_script(["test_examples.py"])
    run_script(["check_small.py"], "small.txt")
    run_script(["check_subsets.py"], "subsets.txt")
    short = run_script(["check_digits.py", "10000", "--bits", "8", "--plain"])
    standard = (HERE / "narrow-test.txt").read_text(encoding="utf-8")
    need(short.splitlines()[1:] == standard.splitlines()[1:], "Narrow digit test")
    print("PASS. Short checks complete. See checks/README.md for the large calculations.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        print(exc.stdout or "", file=sys.stderr)
        sys.exit(f"Check failed with status {exc.returncode}.")
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))
