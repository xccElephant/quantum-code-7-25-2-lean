#!/usr/bin/env python3
"""
Negative regression test suite for verify_general_k26_independent.py (pure Python stdlib).

Verifies that tampered certificates and witnesses are STRICTLY REJECTED under BOTH:
  - `python3 -I`     (isolated standard mode)
  - `python3 -I -O`  (isolated optimized mode, where Python strips all `assert` statements)

Covers:
  1. M13 audit PoC: appended cancelling indefinite blocks (`diag(1,-1)`, `diag(-1,1)`)
     on `box_00.json.gz` WITHOUT appending to `block_sizes` (full CLI invocation).
  2. M13 variant: appended cancelling indefinite blocks WITH matching `block_sizes`
     (caught by duplicate-key AND exact LDL^T checks).
  3. M13 variant: indefinite matrix on a non-duplicate unused valid block name
     (proves exact LDL^T rejection works under `-O`).
  4. Schema tampering: ragged matrix row, mismatched `nu` length, negative `lam`.
  5. Phase-1 binding tampering: modified `K`, `pure`, or `rho_hi`.
  6. M04 negative test: sign-flipped or perturbed K = 80/3 wall witness.
"""
import gzip
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


VERIFIER_DIR = Path(__file__).resolve().parent
VERIFIER_SCRIPT = VERIFIER_DIR / "verify_general_k26_independent.py"


def run_py(flags: list[str], args: list[str]) -> subprocess.CompletedProcess:
    cmd = [sys.executable, *flags, *args]
    return subprocess.run(cmd, capture_output=True, text=True, check=False)


def assert_rejected(proc: subprocess.CompletedProcess, label: str, expected_substr: str = "VerificationError") -> None:
    if proc.returncode == 0:
        raise RuntimeError(f"REGRESSION FAILURE [{label}]: expected non-zero exit, got rc=0!\nSTDOUT:\n{proc.stdout}")
    combined = proc.stdout + "\n" + proc.stderr
    if expected_substr not in combined:
        raise RuntimeError(
            f"REGRESSION FAILURE [{label}]: non-zero rc={proc.returncode}, but missing '{expected_substr}'!\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    print(f"  [PASS REJECTED] {label} (rc={proc.returncode})")


def test_m13_full_cli_poc() -> None:
    """Reproduce the exact M13 audit PoC against the full CLI verifier under -I and -I -O."""
    with tempfile.TemporaryDirectory(prefix="a49_m13_poc_") as tmp:
        copy_dir = Path(tmp) / "python-verifier"
        shutil.copytree(VERIFIER_DIR, copy_dir)
        box0 = copy_dir / "k26_general_certs" / "box_00.json.gz"
        data = json.loads(gzip.decompress(box0.read_bytes()).decode("utf-8"))
        # Exact M13 audit PoC: append two 2x2 indefinite cancelling blocks without updating block_sizes
        sz2_name = next(
            bn for bn, sz in zip(data["block_names"], data["block_sizes"], strict=True) if sz == 2
        )
        data["block_names"] += [sz2_name, sz2_name]
        data["Z_blocks"] += [[["1", "0"], ["0", "-1"]], [["-1", "0"], ["0", "1"]]]
        box0.write_bytes(gzip.compress(json.dumps(data).encode("utf-8")))

        for mode_name, flags in [("python3 -I", ["-I"]), ("python3 -I -O", ["-I", "-O"])]:
            proc = run_py(
                flags,
                [str(VERIFIER_SCRIPT), "--base-dir", str(copy_dir), "--skip-wall"],
            )
            assert_rejected(proc, f"M13 full-CLI PoC ({mode_name})", "block array length mismatch")


def test_targeted_regressions() -> None:
    """Run targeted negative tests for M13 variants, schema, Phase-1 binding, and M04 under -I and -I -O."""
    helper = r"""
import gzip, json, sys, tempfile
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, sys.argv[1])
import verify_general_k26_independent as v

base_dir = Path(sys.argv[1])
case = sys.argv[2]

R_SW, R_CY = v.compute_single_qubit_tables()

if case.startswith("box_"):
    model = v.IndependentBoxModel(R_SW, R_CY)
    src = base_dir / "k26_general_certs" / "box_00.json.gz"
    data = json.loads(gzip.decompress(src.read_bytes()).decode("utf-8"))
    if case == "box_m13_matching_sizes_dup":
        sz2_name = next(bn for bn, sz in zip(data["block_names"], data["block_sizes"], strict=True) if sz == 2)
        data["block_names"] += [sz2_name, sz2_name]
        data["block_sizes"] += [2, 2]
        data["Z_blocks"] += [[["1", "0"], ["0", "-1"]], [["-1", "0"], ["0", "1"]]]
    elif case == "box_m13_unused_indefinite":
        a, b, c, d = Fraction(data["a"]), Fraction(data["b"]), Fraction(data["c"]), Fraction(data["d"])
        _, blk_map = model.build_box_specific(a, b, c, d)
        used = set(data["block_names"])
        unused_name, unused_sz = next((bn, sz) for bn, (sz, _) in blk_map.items() if bn not in used and sz >= 2)
        indef = [["0"] * unused_sz for _ in range(unused_sz)]
        indef[0][0] = "1"
        indef[1][1] = "-1"
        data["block_names"].append(unused_name)
        data["block_sizes"].append(unused_sz)
        data["Z_blocks"].append(indef)
    elif case == "box_ragged_row":
        data["Z_blocks"][0][0] = data["Z_blocks"][0][0][:-1]
    elif case == "box_extra_nu":
        data["nu"].append("0")
    elif case == "box_neg_lam":
        data["lam"][0] = "-1/1000000"
    else:
        raise ValueError(case)
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "box_00.json.gz"
        p.write_bytes(gzip.compress(json.dumps(data).encode("utf-8")))
        v.verify_single_box_cert(p, model)
elif case.startswith("phase1_"):
    src = base_dir / "exact_ldlt_cert_general_7_26_2_rho_0p03.json"
    data = json.loads(src.read_text(encoding="utf-8"))
    if case == "phase1_wrong_K":
        data["K"] = "25"
    elif case == "phase1_wrong_pure":
        data["pure"] = True
    elif case == "phase1_wrong_rho_hi":
        data["rho_hi"] = "4/100"
    elif case == "phase1_m13_extra_block":
        sz2_name = next(bn for bn, sz in zip(data["block_names"], data["block_sizes"], strict=True) if sz == 2)
        data["block_names"] += [sz2_name, sz2_name]
        data["Z_blocks"] += [[["1", "0"], ["0", "-1"]], [["-1", "0"], ["0", "1"]]]
    else:
        raise ValueError(case)
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "cert.json"
        p.write_text(json.dumps(data), encoding="utf-8")
        v.verify_phase1_56var_cert(
            p, R_SW, R_CY,
            expected_K=Fraction(26), expected_pure=False,
            expected_rho_lo=Fraction(0), expected_rho_hi=Fraction(3, 100),
        )
elif case.startswith("wall_"):
    w = dict(v.DEFAULT_WALL_80_3_WITNESS)
    if case == "wall_sign_flip":
        w[(0, 0, 0, 1, 6)] = -w[(0, 0, 0, 1, 6)]
    elif case == "wall_bad_norm":
        w[(1, 0, 0, 6, 0)] = w[(1, 0, 0, 6, 0)] * Fraction(3 ** 6)
    else:
        raise ValueError(case)
    v.verify_auxiliary_3copy_wall_80_3(R_SW, R_CY, witness_terms=w)
else:
    raise ValueError(case)
"""
    cases = [
        ("box_m13_matching_sizes_dup", "duplicate block_name"),
        ("box_m13_unused_indefinite", "LDL^T pivot <= 0"),
        ("box_ragged_row", "row 0 length"),
        ("box_extra_nu", "len(eq_names)"),
        ("box_neg_lam", "negative inequality multiplier"),
        ("phase1_wrong_K", "expected K=26"),
        ("phase1_wrong_pure", "expected pure=False"),
        ("phase1_wrong_rho_hi", "expected rho_hi=3/100"),
        ("phase1_m13_extra_block", "block array length mismatch"),
        ("wall_sign_flip", "VerificationError"),
        ("wall_bad_norm", "expected 24/5"),
    ]
    for mode_name, flags in [("python3 -I", ["-I"]), ("python3 -I -O", ["-I", "-O"])]:
        for case, substr in cases:
            proc = run_py(flags, ["-c", helper, str(VERIFIER_DIR), case])
            assert_rejected(proc, f"{case} ({mode_name})", substr)


def main() -> None:
    print("=== RUNNING NEGATIVE REGRESSION TESTS (python3 -I AND python3 -I -O) ===")
    test_m13_full_cli_poc()
    test_targeted_regressions()
    print("=== ALL 24 NEGATIVE REGRESSION CHECKS PASSED (100% REJECTED UNDER -I AND -I -O) ===")


if __name__ == "__main__":
    main()
