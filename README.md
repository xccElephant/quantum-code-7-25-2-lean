# No General $((7, 26, 2))_2$ Quantum Error-Correcting Code Exists: A Machine-Checked Proof of $24 \le K_{\max}^{(2)}(7, 2) \le 25$

**Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID: [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))  
**Preprint:** [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex)) · [aiXiv:2612.03139](https://aixiv.online/abs/2612.03139)  
**Zenodo DOI:** [`10.5281/zenodo.25004278`](https://doi.org/10.5281/zenodo.25004278) (Concept DOI: [`10.5281/zenodo.25004277`](https://doi.org/10.5281/zenodo.25004277), [Record `25004278`](https://zenodo.org/records/25004278))  
**Repository:** `https://github.com/xccElephant/quantum-code-7-25-2-lean`

---

## Main Theorem

We prove unconditionally that **no general $((7, 26, 2))_2$ quantum error-correcting code exists**—with zero assumptions of purity, additivity, stabilizer or codeword-stabilized (CWS) structure, or qubit symmetry. Combined with Rains's explicit pure $((7, 24, 2))_2$ code, this establishes

$$24 \;\le\; K_{\max,\mathrm{pure}}^{(2)}(7, 2) \;\le\; K_{\max}^{(2)}(7, 2) \;\le\; 25,$$

shattering the 27-year-old Rains (1999) upper bound $K \le 26$ for **Open Quantum Problem A49** (`openquantumproblems.com/p/A49`) and cutting the open interval $\{24, 25, 26\}$ in half.

The entire proof is independently machine-checked in two completely separate systems:
1. **Lean 4.36.0 + Mathlib formalization** (repo root): **66 `.lean` files**, **38,831 lines**, **16 exported theorems** (`OqpA49.no_general_7_26_2`, `OqpA49.general_code_bounds`, `OqpA49.boxCert375_sound`, etc.), verified purely in the Lean kernel (`decide +kernel`, $461\times$ worst-case residual safety margin) with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero `unsafe`**, **zero `Lean.ofReduceBool`**, and **strictly standard axioms** `[propext, Classical.choice, Quot.sound]`.
2. **Standalone pure-Python standard-library verifier** (`python-verifier/`): zero third-party packages, zero floating-point operations (`fractions.Fraction` only), zero `assert` statements in verification paths (safe under `python3 -O`), replaying Rains's $((7, 24, 2))_2$ lower bound over $\mathbb{Q}(i)$, Rains Theorem 2 ($\sum_{j=1}^7 r_j^2 \le 1/31 < (18/100)^2$), the auxiliary $K=80/3$ 3-copy wall witness (`31/31` exact equalities, `360/360` exact $\mathbb{Q}$ PSD blocks), all **40 main general-code proof certificates** (`34,123` strictly positive pivots: `240` across the 2 Phase-1 general certs + `33,883` across the 38 compressed Phase-2 box certs, `2.43 MB`), the **1 standalone pure-code control certificate** (`120` pivots; **41 certificates / `34,243` pivots replayed in total**), and the zero-gap **283/283-cell** 2D rational tiling in **~28 seconds**, plus 24 automated negative regression checks (`test_verifier_regressions.py`) under both `python3 -I` and `python3 -I -O`.

---

## Quick Verification (~28 Seconds, Python 3 Standard Library Only)

Requires only Python 3 (zero third-party dependencies):

```bash
sha256sum -c SHA256SUMS.txt
python3 -I -u python-verifier/verify_general_k26_independent.py
python3 -I -u python-verifier/test_verifier_regressions.py
```

*(On macOS, replace `sha256sum -c` with `shasum -a 256 -c`.)*

**Expected output summary:**
- `[1. LOWER BOUND K >= 24]`: Rains's 22-term $((7, 24, 2))_2$ projector verified in exact $\mathbb{Q}(i)$ Pauli algebra.
- `[2. RAINS THM 2]`: $\sum_{j=1}^7 r_j^2 \le 1/31 < (18/100)^2 = 81/2500$ verified over $\mathbb{Q}$.
- `[2B. AUXILIARY 3-COPY WALL K=80/3]`: 6-term rational witness verified in exact $\mathbb{Q}$ (`sum(A_w/K^2)=24/5=128/K`, `31/31` exact equalities, `360/360` exact PSD blocks: `200` Schur–Weyl + `160` Terwilliger; auxiliary result not used by the $K=26$ exclusion proof).
- `[3A–3C. PHASE-1 CERTS & PURE CONTROL]`: Low-impurity $r_1 \in [0, 3/100]$, high-impurity $r_1 \in [16/100, 18/100]$, and standalone pure $((7,26,2))_2$ certificates pass (`120` strictly positive `LDL^T` pivots each, `56/56` exact `0/1` stationarity) with explicit target binding.
- `[4. 375-VAR MODEL & 38 BOX CERTS]`: All 38 Phase-2 gzipped JSON certificates (`box_00.json.gz` .. `box_37.json.gz`) pass strict equal-length/duplicate-free schema checks, strictly positive dual objective, nonnegative inequality multipliers, strictly positive exact rational `LDL^T` pivots (`33,883` box pivots; `34,123` across the 40 main proof certs; `34,243` across all 41 replayed certs), and `375/375` exact `0/1` stationarity over the same validated block list.
- `[5. ZERO-GAP 2D TILING]`: All `283/283` elementary rational grid cells intersecting $\{3/100 \le r_1 \le 4/25,\; 0 \le r_2 \le r_1,\; r_1^2 + r_2^2 \le 1/31\}$ covered with zero holes.

---

## Full Lean 4.36.0 + Mathlib Kernel Verification

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
# 1. Fetch prebuilt Mathlib v4.36.0 oleans
lake exe cache get

# 2. Build the core library (uses all available cores)
lake build OqpA49.DualCert375

# 3. Build all 38 kernel-checked Phase-2 box certificates
#    On a 16 GiB RAM machine, use -j 1 to stay at <= 8.65 GiB peak RSS (~19 min total):
lake build -j 1 OqpA49
#    (On a machine with >= 40 GiB RAM, `lake build OqpA49` builds in parallel in ~5 min.)

# 4. Audit axioms of all 16 exported theorems (~6s)
lake env lean audit_axioms.lean
```

### All 16 Kernel-Verified Exported Theorems

Every theorem below reports strictly `[propext, Classical.choice, Quot.sound]`:

| # | Exported Theorem | Mathematical Statement |
| :-: | :--- | :--- |
| 1 | `OqpA49.pure_lower_bound` | `ExistsPureQuantumCode 7 24` (Rains's 22-term code in exact $\mathbb{Z}[i]$) |
| 2 | `OqpA49.rains_upper_bound` | `∀ K, ExistsQuantumCode 7 K → K ≤ 26` |
| 3 | `OqpA49.no_pure_7_26_2` | `¬ ExistsPureQuantumCode 7 26` |
| 4 | `OqpA49.pure_upper_bound` | `∀ K, ExistsPureQuantumCode 7 K → K ≤ 25` |
| 5 | `OqpA49.pure_code_bounds` | `ExistsPureQuantumCode 7 24 ∧ ∀ K, ExistsPureQuantumCode 7 K → K ≤ 25` |
| 6 | `OqpA49.rains_bloch_bound_26` | `∀ P, IsQuantumCode 7 26 P → ∑ j, blochNormSq P 26 j ≤ 1 / 31` |
| 7 | `OqpA49.general_k26_no_low_impurity` | No general `((7, 26, 2))_2` with $\max_j \|\vec{c}_j\| \le 3/100$ |
| 8 | `OqpA49.general_k26_no_high_impurity` | No general `((7, 26, 2))_2` with $\max_j \|\vec{c}_j\| \ge 16/100$ |
| 9 | `OqpA49.tiling_38_boxes_complete` | Zero-gap 2D rational cover of $\mathcal{D}_{\mathrm{mid}}$ by `phase2Boxes3200` |
| 10 | `OqpA49.k26_in_phase2Boxes` | Every general `((7, 26, 2))_2` code lies in some box of `phase2Boxes3200` |
| 11 | `OqpA49.general_upper_bound_of_boxes` | Modular closure from 38-box infeasibility to `∀ K, ExistsQuantumCode 7 K → K ≤ 25` |
| 12 | `OqpA49.boxCert375_sound` | `checkBoxCert375 bx cert = true → ∀ P, ¬ CodeInBox bx P` |
| 13 | `OqpA49.phase2Boxes3200_infeasible` | All 38/38 Phase-2 boxes infeasible (`decide +kernel`, `461x` margin) |
| 14 | `OqpA49.no_general_7_26_2` | `¬ ExistsQuantumCode 7 26` |
| 15 | `OqpA49.general_upper_bound` | `∀ K, ExistsQuantumCode 7 K → K ≤ 25` |
| 16 | `OqpA49.general_code_bounds` | `ExistsQuantumCode 7 24 ∧ ∀ K, ExistsQuantumCode 7 K → K ≤ 25` |

---

## Proof Architecture & Repository Layout

- **3-Copy Obstruction Theorem**: Purely 7-qubit 3-copy $(\mathrm{SU}(2)^{\otimes 7}\rtimes S_7)\times S_3$ SDP hierarchies cannot improve Rains's $80/3$ bound even for pure codes (explicit 6-term exact rational feasible witness at $K = 80/3$).
- **1-Qubit Partial-Trace Complement $Q'_j$**: Coupling 7-qubit 3-copy moments to $Q'_j = I_{64} - P_{j,0} - P_{j,1}$ breaks $K_{\mathrm{pure}} \le 25.7772 < 26$ and yields Phase-1 exclusions for $\max_j r_j \le 3/100$ and $\max_j r_j \ge 16/100$.
- **Weighted Orthogonal Reparameterization & 38-Box Constant-Coefficient SDP**: Defining $Y_0 = (1+r_1)P_{1,0}$, $Y_1 = (1-r_1)P_{1,1}$ ($Y_0 Y_1 = 0$) eliminates $r_1$ identically from all 82 equalities of a 375-variable split-qubit model, while pairing an $O(b-a)$-slack qubit-1 complement $\widetilde{Q}_1$ with a $d$-slack complement $R_j = (1+d)I_{64} - T_j$ on qubits $\{2..7\}$ across 38 closed rational boxes ($b \le 4/25 < 1/3$) covering all 283 elementary cells.

```text
.
├── OqpA49.lean                       # Root Lean library
├── audit_axioms.lean                 # Standalone #print axioms check for all 16 theorems
├── lean-toolchain                    # leanprover/lean4:v4.36.0
├── lakefile.toml                     # Lake configuration (Mathlib v4.36.0)
├── lake-manifest.json                # Exact pinned Mathlib dependency lockfile
├── OqpA49/                           # 26 core formalization modules + 38 BoxCerts/Box00..Box37.lean
├── python-verifier/                  # Zero-dependency stdlib verifier + 40 main + 1 pure control certs
│   ├── verify_general_k26_independent.py
│   ├── test_verifier_regressions.py  # 24 negative regression checks under -I and -I -O
│   ├── exact_ldlt_cert_pure_7_26_2.json
│   ├── exact_ldlt_cert_general_7_26_2_rho_0p03.json
│   ├── exact_ldlt_cert_general_7_26_2_rho_0p16_0p18.json
│   └── k26_general_certs/            # manifest.json + box_00.json.gz .. box_37.json.gz (2.43 MB)
├── paper/
│   ├── paper.tex                     # Self-contained LaTeX preprint
│   └── paper.pdf                     # Compiled preprint
├── SHA256SUMS.txt                    # Full SHA-256 manifest of all artifacts
├── CITATION.cff / .zenodo.json / LICENSE
└── .github/workflows/verify.yml      # CI: verify-stdlib + verify-lean4
```

---

## Verification Provenance

Every mathematical claim rests solely on the complete proofs, the zero-dependency pure-Python rational verifier (`fractions.Fraction` only, zero floats), and the kernel-checked Lean 4.36.0 + Mathlib proof artifact (zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Citation

See [`CITATION.cff`](CITATION.cff) or cite:

```bibtex
@misc{xiang2026quantumcode7252,
  author       = {Xiang, Chucheng},
  title        = {No General $((7, 26, 2))_2$ Quantum Error-Correcting Code Exists: A Machine-Checked Proof of $24 \le K_{\max}^{(2)}(7, 2) \le 25$},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/xccElephant/quantum-code-7-25-2-lean}},
  doi          = {10.5281/zenodo.25004278},
  note         = {Preprint, Lean 4.36.0 formalization, and exact rational certificates, v1.0.0; aiXiv:2612.03139}
}
```

## License

Released under the [MIT License](LICENSE).
