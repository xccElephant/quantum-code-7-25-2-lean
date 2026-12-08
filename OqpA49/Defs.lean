import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core First-Principles Definitions for `((n, K, 2))_2` Quantum Error-Correcting Codes

This module defines:
* `QubitIdx n`: computational basis states `Fin n → Bool` of `(ℂ²)^{⊗ n}` (dimension `2^n`),
* `pauli1`: the four `2 × 2` single-qubit Pauli matrices `I, X, Y, Z` over `ℂ`,
* `PauliStr n` and `pauliMat`: `n`-qubit Pauli tensor products and their Hamming weight `pauliWeight`,
* `IsQuantumCode n K P` and `IsPureQuantumCode n K P`: orthogonal rank-`K` projectors satisfying the
  Knill–Laflamme conditions for all weight-1 Pauli errors (distance `d ≥ 2`),
* `partialTrace`: 1-qubit partial trace `Tr_j : M_{2^{n+1}}(ℂ) → M_{2^n}(ℂ)` and the complement
  `Q'_j = I_{2^n} - 2 Tr_j(P)`,
* `blochNormSq`: squared Euclidean norm `‖c_j‖²` of qubit `j`'s Bloch vector.
-/

namespace OqpA49

/-- Computational basis index for `n` qubits (`|QubitIdx n| = 2^n`). -/
abbrev QubitIdx (n : ℕ) := Fin n → Bool

/-- An `n`-qubit Pauli string (`0 = I, 1 = X, 2 = Y, 3 = Z` at each qubit). -/
abbrev PauliStr (n : ℕ) := Fin n → Fin 4

/-- Single-qubit Pauli matrices `I, X, Y, Z` indexed by `Fin 4`. -/
def pauli1 : Fin 4 → Matrix Bool Bool ℂ
  | ⟨0, _⟩ => Matrix.of fun a b => if a = b then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun a b => if a = b then 0 else 1
  | ⟨2, _⟩ => Matrix.of fun a b =>
      match a, b with
      | false, true  => -Complex.I
      | true,  false =>  Complex.I
      | _,     _     =>  0
  | ⟨3, _⟩ => Matrix.of fun a b =>
      match a, b with
      | false, false =>  1
      | true,  true  => -1
      | _,     _     =>  0

/-- Hamming weight (number of non-identity sites) of an `n`-qubit Pauli string. -/
def pauliWeight {n : ℕ} (s : PauliStr n) : ℕ :=
  (Finset.univ.filter fun q : Fin n => s q ≠ 0).card

/-- The `2^n × 2^n` complex matrix of an `n`-qubit Pauli string `s = σ_{s_0} ⊗ ⋯ ⊗ σ_{s_{n-1}}`. -/
def pauliMat {n : ℕ} (s : PauliStr n) : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.of fun x y => ∏ q : Fin n, pauli1 (s q) (x q) (y q)

/-- Single-qubit Pauli string placing Pauli `p` at site `j` and `I` (`0`) elsewhere. -/
def singleAt {n : ℕ} (j : Fin n) (p : Fin 4) : PauliStr n :=
  Function.update 0 j p

/-- Weight-1 Pauli string placing `X` (`1`), `Y` (`2`), or `Z` (`3`) at site `j`. -/
def weight1Pauli {n : ℕ} (j : Fin n) (p : Fin 3) : PauliStr n :=
  singleAt j p.succ

/-- An `n`-qubit distance-2 quantum error-correcting code `((n, K, 2))_2` represented by its
orthogonal projector `P` of rank `K` on `(ℂ²)^{⊗ n}`:
1. `P` is Hermitian (`Pᴴ = P`),
2. `P` is idempotent (`P² = P`),
3. `Tr(P) = K`,
4. Knill–Laflamme for all weight-1 Pauli errors: `∀ E (wt(E) = 1), ∃ c ∈ ℂ, P E P = c P`.
Arbitrary non-additive, non-CWS, degenerate/impure codes are included. -/
structure IsQuantumCode (n K : ℕ) (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) : Prop where
  hermitian : P.IsHermitian
  idempotent : P * P = P
  trace_eq : P.trace = (K : ℂ)
  kl : ∀ s : PauliStr n, pauliWeight s = 1 → ∃ c : ℂ, P * pauliMat s * P = c • P

/-- A pure `((n, K, 2))_2` quantum code: a distance-2 code with `Tr(P E) = 0` for all
weight-1 Pauli operators `E`. -/
structure IsPureQuantumCode (n K : ℕ) (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) : Prop where
  toCode : IsQuantumCode n K P
  pure : ∀ s : PauliStr n, pauliWeight s = 1 → (P * pauliMat s).trace = 0

/-- Existence of an arbitrary (possibly impure/non-additive) `((n, K, 2))_2` quantum code. -/
def ExistsQuantumCode (n K : ℕ) : Prop :=
  ∃ P : Matrix (QubitIdx n) (QubitIdx n) ℂ, IsQuantumCode n K P

/-- Existence of a pure `((n, K, 2))_2` quantum code. -/
def ExistsPureQuantumCode (n K : ℕ) : Prop :=
  ∃ P : Matrix (QubitIdx n) (QubitIdx n) ℂ, IsPureQuantumCode n K P

/-- 1-qubit partial trace `Tr_j` tracing out qubit `j : Fin (n + 1)`. -/
def partialTrace {n : ℕ} (j : Fin (n + 1))
    (M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.of fun x y => ∑ b : Bool, M (j.insertNth b x) (j.insertNth b y)

/-- Scaled 1-qubit partial trace `T_j := 2 Tr_j(P)` on `n` qubits. -/
def scaledPartialTrace {n : ℕ} (j : Fin (n + 1))
    (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  (2 : ℂ) • partialTrace j P

/-- 1-qubit partial-trace complement `Q'_j := I_{2^n} - 2 Tr_j(P)`. -/
def partialTraceComplement {n : ℕ} (j : Fin (n + 1))
    (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  1 - scaledPartialTrace j P

/-- Real Pauli expectation coefficient `c_s(M) := Re(Tr(M E_s))`. -/
noncomputable def pauliCoeff {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (s : PauliStr n) : ℝ :=
  (M * pauliMat s).trace.re

/-- Squared Euclidean norm `‖c⃗_j‖² = ∑_{α ∈ {X,Y,Z}} (Tr(P σ_{j,α}) / K)²` of qubit `j`'s
Bloch vector. -/
noncomputable def blochNormSq {n : ℕ} (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) (K : ℕ)
    (j : Fin n) : ℝ :=
  ∑ p : Fin 3, (pauliCoeff P (weight1Pauli j p) / (K : ℝ)) ^ 2

end OqpA49
