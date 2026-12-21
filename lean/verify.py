"""Compile the proof modules and replay each one against the pinned mathlib.

Run in the directory containing this script with Python 3.10+ and Lean via elan.
The default run uses Lake to prepare the packages pinned in lake-manifest.json.
It never publishes anything. It can download Lean and external dependencies.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = {
    "Weird": [
        "prime_sum",
        "power_sum",
        "binary",
        "triple",
        "Weird.reject",
        "Weird.avoid",
        "Weird.formula",
        "Gap.residue",
        "Gap.progression",
        "Gap.ratio",
        "Gap.restrict",
        "Gap.no_two",
        "Gap.no_neg_three",
        "Gap.no_three",
        "Gap.no_four",
        "Gap.upper",
        "to_gap",
        "Weird.lift",
        "bound",
        "conjecture_six"
    ],
    "Remainders": [
        "split",
        "sum_binary",
        "parts",
        "weird_of_avoid",
        "avoid_of_test",
        "at_most",
        "exact_test"
    ],
    "Shortlist": [
        "Gap.strip",
        "inside",
        "Strip.coeff",
        "Strip.width",
        "Strip.location",
        "small_product",
        "Strip.filter",
        "Gap.jzero",
        "Gap.recover",
        "endpoint_suffices",
        "Strip.nearest"
    ],
    "Quotient": [
        "Strip.plus",
        "Strip.negative_L",
        "Strip.minus",
        "Strip.both",
        "Strip.large",
        "Strip.one",
        "Strip.sharp",
        "Strip.balance",
        "Strip.cube",
        "Strip.jsquare",
        "Gap.quotient",
        "Gap.subquadratic",
        "Weird.subquadratic"
    ],
    "Lucas": [
        "ladder_spec",
        "factor_cover",
        "certify",
        "cert166153499473416715567879539828720089",
        "cert91343852333181432387729999813313045655457889831"
    ],
    "Example116": [
        "by_endpoints",
        "example_116",
        "example_value",
        "example_ratio"
    ],
    "Negative": [
        "negative_product",
        "Strip.negative_excess"
    ],
    "Steps": [
        "Strip.positive_step",
        "Strip.negative_step",
        "Strip.nonnegative_bounds"
    ],
    "Comparison": [
        "small_parameter",
        "large_parameter",
        "diagonal_large",
        "diagonal_polynomial",
        "excess_from_product"
    ],
    "Power": [
        "power_comparison"
    ],
    "Refinement": [
        "Exceptional.no_cube",
        "Strip.refinement",
        "Gap.refinement",
        "Weird.refinement",
        "Weird.cube_index",
        "Weird.power_bound"
    ],
    "Parameters": [
        "from_parameters"
    ],
    "ReadBack": [
        "excess_bounds",
        "condition_needed",
        "large_excess"
    ],
    "Candidates": [
        "Exceptional.candidate",
        "Candidate.parity",
        "odd_cancel_pow",
        "Candidate.window",
        "Candidate.step",
        "Candidate.division",
        "Candidate.not_two"
    ],
    "Spacing": [
        "Spacing.determinant_nonzero",
        "Spacing.determinant_even",
        "Spacing.quotient_bounds",
        "Spacing.factor_bounds",
        "Spacing.determinant_bounds",
        "Spacing.three_steps",
        "Spacing.gap"
    ],
    "Planes": [
        "Failure.candidate",
        "Failure.gap",
        "Plane.relation",
        "Plane.last_nonzero",
        "Plane.no_three_steps",
        "Plane.no_three",
        "Plane.residue_finite",
        "Plane.finite",
        "Failure.noncube",
        "finite_of_plane_cover"
    ],
    "DigitTest": [
        "digit_interval",
        "digit_residue"
    ],
    "Threshold": [
        "SecondOrder.threshold",
        "SecondOrder.coarse",
        "SecondOrder.close"
    ],
    "Near": [
        "Strip.negative_square",
        "Strip.small_coefficient",
        "Strip.near",
        "Weird.near_divisor"
    ],
    "Cube": [
        "SecondOrder.cube_shift",
        "SecondOrder.cube_parameters",
        "SecondOrder.cube_step",
        "no_prime_product",
        "Strip.cube_maximum",
        "Weird.cube_envelope"
    ],
    "Equality": [
        "equality_8",
        "equality_17"
    ],
    "ShiftedTest": [
        "shifted_interval",
        "shifted_residue"
    ],
    "Extremizers": [
        "envelope_pair",
        "envelope_power"
    ],
    "Survivors": [
        "SecondOrder.sign_test",
        "SecondOrder.exclude_17",
        "SecondOrder.exclude_28"
    ],
    "Offsets": [
        "offset_family"
    ]
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PIN = "8a178386ffc0f5fef0b77738bb5449d50efeea95"


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, env=None, capture=False):
    result = subprocess.run(
        [str(x) for x in args], cwd=ROOT, env=env, encoding="utf-8",
        errors="replace", stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT, check=False,
    )
    if result.returncode:
        if capture:
            print(result.stdout, flush=True)
        raise RuntimeError(f"{args[0]} exited with status {result.returncode}")
    return result.stdout or ""


def check_axioms(output, names):
    need("sorryAx" not in output and "declaration uses" not in output,
         "Lean reported an incomplete declaration")
    reports = re.findall(
        r"'Iannucci\.([A-Za-z0-9_.]+)' depends on axioms:\s*\[([^\]]*)\]", output
    )
    need(len(reports) == len(names) and {key for key, _ in reports} == set(names),
         "Missing, extra or repeated axiom reports")
    for key, body in reports:
        used = {part.strip() for part in body.split(",") if part.strip()}
        need(used <= STANDARD, f"Unexpected axioms for {key}: {used - STANDARD}")


def check_in_environment():
    version = run(["lean", "--version"], capture=True).strip()
    need("version 4.29.0," in version, "Expected Lean 4.29.0")
    print(version)
    sources = {m: ROOT / (m + ".lean") for m in MODULES}
    digests = {m: sha(p) for m, p in sources.items()}
    with tempfile.TemporaryDirectory(prefix="weird-excess-") as folder:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([folder, env.get("LEAN_PATH", "")])
        for module, names in MODULES.items():
            source = sources[module]
            print(module, "SHA-256", digests[module])
            print("Compiling", source.name, "to a fresh output directory...", flush=True)
            target = Path(folder) / (module + ".olean")
            output = run(["lean", "-j2", "-DwarningAsError=true", "-o", target, source.name],
                         env=env, capture=True)
            print(output.strip(), flush=True)
            need(target.is_file() and target.stat().st_size > 0, "Missing compiled proof")
            check_axioms(output, names)
            print(f"All {len(names)} axiom reports passed for {module}.", flush=True)
        for module in MODULES:
            print("Replaying", module, flush=True)
            replay = run(["leanchecker", "-v", module], env=env, capture=True)
            print(replay.strip(), flush=True)
            need(re.search(r"(?m)^replaying " + re.escape(module) + r"\s*$", replay),
                 "Missing replay confirmation for " + module)
        for module, source in sources.items():
            need(sha(source) == digests[module], "Source changed during verification")
    count = sum(len(names) for names in MODULES.values())
    print(f"PASS. All {len(MODULES)} modules compiled. All {count} axiom reports and all replays passed.",
          flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--skip-cache", action="store_true",
                    help="Skip downloads when mathlib is already built.")
    ap.add_argument("--in-lean-env", action="store_true",
                    help="Use an existing Lean 4.29.0 environment with a prepared LEAN_PATH.")
    args = ap.parse_args()
    meta = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    need([p["rev"] for p in meta["packages"] if p["name"] == "mathlib"] == [PIN],
         "The mathlib revision differs from the checked release")
    pins = [line.split() for line in (ROOT / "revisions.txt").read_text(encoding="utf-8").splitlines()]
    locked = [[pkg["name"], pkg["rev"]] for pkg in meta["packages"]]
    need(len(pins) == 9 and sorted(pins) == sorted(locked), "Dependency list differs from the release")
    need((ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.29.0",
         "Expected the pinned Lean 4.29.0 toolchain")
    need({p.stem for p in ROOT.glob("*.lean")} == set(MODULES),
         "The proof module list does not match the files present")
    if args.in_lean_env:
        check_in_environment()
        return
    if not args.skip_cache:
        source_text = "\n".join((ROOT / (m + ".lean")).read_text(encoding="utf-8") for m in MODULES)
        imports = sorted(set(re.findall(r"(?m)^import (Mathlib\.[\w.]+)$", source_text)))
        need(imports, "No mathlib imports found")
        print("Preparing the required mathlib modules...", flush=True)
        run(["lake", "exe", "cache", "get", "--skip-proofwidgets", *imports])
    run(["lake", "env", sys.executable, "-u", Path(__file__).name, "--in-lean-env"])


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError) as err:
        print("Verification stopped:", err, file=sys.stderr)
        sys.exit(1)
