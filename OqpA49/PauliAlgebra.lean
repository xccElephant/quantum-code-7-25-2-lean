import OqpA49.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# `n`-Qubit Pauli Algebra, Completeness, and Partial Trace

Establishes from first principles:
* Single-qubit Pauli product `pauli1Xor`, `pauli1Phase`, Hermiticity, trace orthogonality,
  completeness, transpose/`Y`-conjugation, and 1-qubit depolarizing identity;
* `n`-qubit lifts via `Fintype.prod_sum`: Hermiticity, multiplication, commutation sign,
  trace orthogonality, and exact Pauli-basis expansion;
* Partial trace identities (`partialTrace_mul_pauliMat_trace`, `depolarize_eq_tensorId_partialTrace`).
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### Single-qubit Pauli algebra -/

/-- XOR on `Fin 4` corresponding to single-qubit Pauli multiplication up to phase. -/
def pauli1Xor (a b : Fin 4) : Fin 4 :=
  ⟨a.1 ^^^ b.1, by
    have ha := a.2; have hb := b.2
    interval_cases a.1 <;> interval_cases b.1 <;> decide⟩

/-- Complex phase in `{1, i, -i}` for `pauli1 a * pauli1 b = pauli1Phase a b • pauli1 (pauli1Xor a b)`. -/
def pauli1Phase (a b : Fin 4) : ℂ :=
  match a.1, b.1 with
  | 1, 2 =>  Complex.I
  | 2, 3 =>  Complex.I
  | 3, 1 =>  Complex.I
  | 2, 1 => -Complex.I
  | 3, 2 => -Complex.I
  | 1, 3 => -Complex.I
  | _, _ =>  1

/-- Commutation sign `+1` or `-1` (`pauli1 a * pauli1 b = commSign1 a b • (pauli1 b * pauli1 a)`). -/
def commSign1 (a b : Fin 4) : ℤ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

/-- Single-qubit Pauli pair type in `Fin 5`:
`0`: `(I, I)`, `1`: `(σ, σ)`, `2`: `(σ, I)`, `3`: `(I, σ)`, `4`: distinct nonzero `(σ_a, σ_b)`. -/
def pairType1 (a b : Fin 4) : Fin 5 :=
  if a = 0 ∧ b = 0 then 0
  else if a = b then 1
  else if b = 0 then 2
  else if a = 0 then 3
  else 4

/-- Levi-Civita sign `∈ {1, -1}` on single-qubit pairs (`1` for types `0..3`, `ε_{a,b,a⊕b}` for type `4`). -/
def pairEps1 (a b : Fin 4) : ℤ :=
  match a.1, b.1 with
  | 2, 1 => -1
  | 3, 2 => -1
  | 1, 3 => -1
  | _, _ =>  1

lemma pauli1Xor_self (a : Fin 4) : pauli1Xor a a = 0 := by
  fin_cases a <;> decide

lemma pauli1Xor_comm (a b : Fin 4) : pauli1Xor a b = pauli1Xor b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma pauli1Xor_assoc (a b c : Fin 4) :
    pauli1Xor (pauli1Xor a b) c = pauli1Xor a (pauli1Xor b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma pauli1Xor_zero_left (a : Fin 4) : pauli1Xor 0 a = a := by
  fin_cases a <;> decide

lemma pauli1Xor_zero_right (a : Fin 4) : pauli1Xor a 0 = a := by
  fin_cases a <;> decide

lemma pauli1Xor_eq_zero_iff (a b : Fin 4) : pauli1Xor a b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

lemma pauli1Phase_self (a : Fin 4) : pauli1Phase a a = 1 := by
  fin_cases a <;> simp [pauli1Phase]

lemma pauli1Phase_eq_pairType (a b : Fin 4) :
    pauli1Phase a b = (if pairType1 a b = 4 then Complex.I else 1) * (pairEps1 a b : ℂ) := by
  fin_cases a <;> fin_cases b <;> simp [pauli1Phase, pairType1, pairEps1]

lemma pauli1_hermitian (a : Fin 4) : (pauli1 a).IsHermitian := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;> simp [pauli1, Matrix.conjTranspose]

lemma pauli1_zero : pauli1 0 = (1 : Matrix Bool Bool ℂ) := by
  ext x y; cases x <;> cases y <;> simp [pauli1]

lemma pauli1_mul (a b : Fin 4) :
    pauli1 a * pauli1 b = pauli1Phase a b • pauli1 (pauli1Xor a b) := by
  ext x y
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;>
    simp [pauli1, pauli1Phase, pauli1Xor, Matrix.mul_apply]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  rw [pauli1_mul, pauli1Xor_self, pauli1_zero, pauli1Phase_self, one_smul]

lemma pauli1_comm (a b : Fin 4) :
    pauli1 a * pauli1 b = (commSign1 a b : ℂ) • (pauli1 b * pauli1 a) := by
  ext x y
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;>
    simp [pauli1, commSign1, Matrix.mul_apply]

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauli1, Matrix.trace, Matrix.diag]

lemma pauli1_trace_mul (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  rw [pauli1_mul, Matrix.trace_smul, pauli1_trace]
  fin_cases a <;> fin_cases b <;> simp [pauli1Phase, pauli1Xor]

lemma pauli1_completeness (x y z w : Bool) :
    ∑ p : Fin 4, pauli1 p x y * pauli1 p z w = if x = w ∧ y = z then 2 else 0 := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [Fin.sum_univ_four, pauli1] <;> norm_num

lemma pauli1_Y_conj_transpose (a : Fin 4) :
    pauli1 2 * (pauli1 a)ᵀ * pauli1 2 = (if a = 0 then (1 : ℂ) else -1) • pauli1 a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [pauli1, Matrix.mul_apply]

lemma pauli1_depolarize (A : Matrix Bool Bool ℂ) :
    ∑ p : Fin 4, pauli1 p * A * pauli1 p = (2 * A.trace) • (1 : Matrix Bool Bool ℂ) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fintype.sum_bool, smul_eq_mul]
  cases x <;> cases y <;> simp [pauli1] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### `n`-qubit Pauli strings -/

/-- Componentwise XOR of two `n`-qubit Pauli strings. -/
def pauliXor {n : ℕ} (s t : PauliStr n) : PauliStr n :=
  fun q => pauli1Xor (s q) (t q)

/-- Product phase for `pauliMat s * pauliMat t = pauliPhase s t • pauliMat (pauliXor s t)`. -/
def pauliPhase {n : ℕ} (s t : PauliStr n) : ℂ :=
  ∏ q : Fin n, pauli1Phase (s q) (t q)

/-- Commutation sign `∈ {1, -1}` of two `n`-qubit Pauli strings. -/
def commSign {n : ℕ} (s t : PauliStr n) : ℤ :=
  ∏ q : Fin n, commSign1 (s q) (t q)

/-- Total Levi-Civita sign `∈ {1, -1}` of a pair of `n`-qubit Pauli strings. -/
def pairEps {n : ℕ} (s t : PauliStr n) : ℤ :=
  ∏ q : Fin n, pairEps1 (s q) (t q)

/-- Number of sites of a given pair type `a ∈ Fin 5`. -/
def pairTypeCount {n : ℕ} (a : Fin 5) (s t : PauliStr n) : ℕ :=
  (Finset.univ.filter fun q : Fin n => pairType1 (s q) (t q) = a).card

lemma pauliXor_self {n : ℕ} (s : PauliStr n) : pauliXor s s = 0 := by
  funext q; exact pauli1Xor_self (s q)

lemma pauliXor_comm {n : ℕ} (s t : PauliStr n) : pauliXor s t = pauliXor t s := by
  funext q; exact pauli1Xor_comm (s q) (t q)

lemma pauliXor_assoc {n : ℕ} (s t u : PauliStr n) :
    pauliXor (pauliXor s t) u = pauliXor s (pauliXor t u) := by
  funext q; exact pauli1Xor_assoc (s q) (t q) (u q)

lemma pauliXor_zero_left {n : ℕ} (s : PauliStr n) : pauliXor 0 s = s := by
  funext q; exact pauli1Xor_zero_left (s q)

lemma pauliXor_zero_right {n : ℕ} (s : PauliStr n) : pauliXor s 0 = s := by
  funext q; exact pauli1Xor_zero_right (s q)

lemma pauliXor_eq_zero_iff {n : ℕ} (s t : PauliStr n) : pauliXor s t = 0 ↔ s = t := by
  constructor
  · intro h; funext q
    have hq := congr_fun h q
    exact (pauli1Xor_eq_zero_iff _ _).mp hq
  · rintro rfl; exact pauliXor_self s

lemma pauliPhase_self {n : ℕ} (s : PauliStr n) : pauliPhase s s = 1 :=
  Finset.prod_eq_one fun q _ => pauli1Phase_self (s q)

lemma pauliPhase_eq_pow_I {n : ℕ} (s t : PauliStr n) :
    pauliPhase s t = Complex.I ^ pairTypeCount 4 s t * (pairEps s t : ℂ) := by
  simp only [pauliPhase, pairEps, Int.cast_prod]
  trans (∏ q : Fin n, (if pairType1 (s q) (t q) = 4 then Complex.I else 1)) *
      ∏ q : Fin n, (pairEps1 (s q) (t q) : ℂ)
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => pauli1Phase_eq_pairType (s q) (t q)
  · congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl

lemma pauliMat_zero {n : ℕ} : pauliMat (0 : PauliStr n) = 1 := by
  ext x y
  simp only [pauliMat, Matrix.of_apply, Pi.zero_apply, pauli1_zero, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have ⟨q, hq⟩ : ∃ q, x q ≠ y q := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma pauliMat_hermitian {n : ℕ} (s : PauliStr n) : (pauliMat s).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliMat, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := congr_fun (congr_fun (pauli1_hermitian (s q)).eq (x q)) (y q)
  simpa [Matrix.conjTranspose_apply] using h

lemma pauliMat_mul {n : ℕ} (s t : PauliStr n) :
    pauliMat s * pauliMat t = pauliPhase s t • pauliMat (pauliXor s t) := by
  ext x z
  simp only [Matrix.mul_apply, pauliMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    pauliPhase, pauliXor]
  rw [← Finset.prod_mul_distrib]
  trans ∏ q : Fin n, ∑ b : Bool, pauli1 (s q) (x q) b * pauli1 (t q) b (z q)
  · rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun q _ => ?_
    have h := congr_fun (congr_fun (pauli1_mul (s q) (t q)) (x q)) (z q)
    simpa [Matrix.mul_apply] using h

lemma pauliMat_mul_self {n : ℕ} (s : PauliStr n) : pauliMat s * pauliMat s = 1 := by
  rw [pauliMat_mul, pauliXor_self, pauliMat_zero, pauliPhase_self, one_smul]

lemma pauliMat_comm {n : ℕ} (s t : PauliStr n) :
    pauliMat s * pauliMat t = (commSign s t : ℂ) • (pauliMat t * pauliMat s) := by
  ext x z
  simp only [Matrix.mul_apply, pauliMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    commSign, Int.cast_prod]
  have hL : (∑ y : QubitIdx n, (∏ q, pauli1 (s q) (x q) (y q)) * ∏ q, pauli1 (t q) (y q) (z q))
      = ∏ q : Fin n, ∑ b : Bool, pauli1 (s q) (x q) b * pauli1 (t q) b (z q) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => by rw [← Finset.prod_mul_distrib]
  have hR : (∑ y : QubitIdx n, (∏ q, pauli1 (t q) (x q) (y q)) * ∏ q, pauli1 (s q) (y q) (z q))
      = ∏ q : Fin n, ∑ b : Bool, pauli1 (t q) (x q) b * pauli1 (s q) b (z q) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => by rw [← Finset.prod_mul_distrib]
  rw [hL, hR, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := congr_fun (congr_fun (pauli1_comm (s q) (t q)) (x q)) (z q)
  simpa [Matrix.mul_apply] using h

lemma pauliMat_trace {n : ℕ} (s : PauliStr n) :
    (pauliMat s).trace = if s = 0 then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliMat, Matrix.of_apply]
  have hprod : (∑ x : QubitIdx n, ∏ q : Fin n, pauli1 (s q) (x q) (x q)) =
      ∏ q : Fin n, ∑ b : Bool, pauli1 (s q) b b := by
    rw [Fintype.prod_sum]
  rw [hprod]
  have htr : ∀ q : Fin n, (∑ b : Bool, pauli1 (s q) b b) = if s q = 0 then 2 else 0 :=
    fun q => pauli1_trace (s q)
  simp_rw [htr]
  by_cases hs : s = 0
  · subst hs; simp
  · simp only [hs, ↓reduceIte]
    have ⟨q, hq⟩ : ∃ q, s q ≠ 0 := Function.ne_iff.mp hs
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma pauliMat_trace_mul {n : ℕ} (s t : PauliStr n) :
    (pauliMat s * pauliMat t).trace = if s = t then (2 : ℂ) ^ n else 0 := by
  rw [pauliMat_mul, Matrix.trace_smul, pauliMat_trace]
  by_cases h : s = t
  · subst h
    simp [pauliXor_self, pauliPhase_self]
  · have hne : pauliXor s t ≠ 0 := fun h0 => h ((pauliXor_eq_zero_iff s t).mp h0)
    simp [h, hne]

lemma pauliMat_completeness {n : ℕ} (x y z w : QubitIdx n) :
    ∑ s : PauliStr n, pauliMat s x y * pauliMat s z w =
      if x = w ∧ y = z then (2 : ℂ) ^ n else 0 := by
  simp only [pauliMat, Matrix.of_apply]
  have hprod : (∑ s : PauliStr n, (∏ q, pauli1 (s q) (x q) (y q)) *
        ∏ q, pauli1 (s q) (z q) (w q)) =
      ∏ q : Fin n, ∑ p : Fin 4, pauli1 p (x q) (y q) * pauli1 p (z q) (w q) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [pauli1_completeness]
  by_cases h : x = w ∧ y = z
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ↓reduceIte]
    have ⟨q, hq⟩ : ∃ q, ¬ (x q = w q ∧ y q = z q) := by
      by_contra hall
      exact h ⟨funext fun q => by by_contra hne; exact hall ⟨q, fun hp => hne hp.1⟩,
        funext fun q => by by_contra hne; exact hall ⟨q, fun hp => hne hp.2⟩⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- Exact Pauli-basis expansion of ANY `2^n × 2^n` complex matrix `M`. -/
theorem pauli_expansion {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    M = (((2 : ℂ) ^ n)⁻¹) • ∑ s : PauliStr n, (M * pauliMat s).trace • pauliMat s := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have hswap : (∑ s : PauliStr n, (∑ z, ∑ w, M z w * pauliMat s w z) * pauliMat s x y) =
      ∑ z, ∑ w, M z w * (∑ s : PauliStr n, pauliMat s x y * pauliMat s w z) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hswap]
  simp_rw [pauliMat_completeness]
  have hsum : (∑ z : QubitIdx n, ∑ w : QubitIdx n,
      M z w * if x = z ∧ y = w then (2 : ℂ) ^ n else 0) = M x y * (2 : ℂ) ^ n := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro w _ hwy; simp [hwy.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro z _ hzx
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [hzx.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

/-- For a Hermitian matrix `M`, `Tr(M E_s)` is real, hence equals `(pauliCoeff M s : ℂ)`. -/
lemma trace_mul_pauliMat_eq_coe {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hM : M.IsHermitian) (s : PauliStr n) :
    (M * pauliMat s).trace = (pauliCoeff M s : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    have hconj : star (M * pauliMat s).trace = (M * pauliMat s).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        (pauliMat_hermitian s).eq, hM.eq, Matrix.trace_mul_comm]
    have him := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

lemma pauli_expansion_hermitian {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hM : M.IsHermitian) :
    M = (((2 : ℂ) ^ n)⁻¹) • ∑ s : PauliStr n, (pauliCoeff M s : ℂ) • pauliMat s := by
  conv_lhs => rw [pauli_expansion M]
  congr 1
  refine Finset.sum_congr rfl fun s _ => by rw [trace_mul_pauliMat_eq_coe hM s]

/-- `Y^{⊗ n}` conjugation of transpose flips sign by `(-1)^{wt(s)}`. -/
def allY (n : ℕ) : PauliStr n := fun _ => 2

lemma pauliMat_allY_conj_transpose {n : ℕ} (s : PauliStr n) :
    pauliMat (allY n) * (pauliMat s)ᵀ * pauliMat (allY n) =
      ((-1 : ℂ) ^ pauliWeight s) • pauliMat s := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pauliMat, allY, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hL : (∑ y : QubitIdx n,
      (∑ u : QubitIdx n, (∏ q, pauli1 2 (x q) (u q)) * ∏ q, pauli1 (s q) (y q) (u q)) *
      ∏ q, pauli1 2 (y q) (z q)) =
      ∏ q : Fin n, ∑ y : Bool,
        (∑ u : Bool, pauli1 2 (x q) u * (pauli1 (s q))ᵀ u y) * pauli1 2 y (z q) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => by rw [← Finset.prod_mul_distrib]; rfl
  rw [hL]
  have hq : ∀ q : Fin n,
      (∑ y : Bool, (∑ u : Bool, pauli1 2 (x q) u * (pauli1 (s q))ᵀ u y) * pauli1 2 y (z q)) =
        (if s q = 0 then (1 : ℂ) else -1) * pauli1 (s q) (x q) (z q) := by
    intro q
    have h := congr_fun (congr_fun (pauli1_Y_conj_transpose (s q)) (x q)) (z q)
    simpa [Matrix.mul_apply] using h
  simp_rw [hq, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

/-! ### Partial trace and 1-qubit depolarizing channel -/

/-- Tensor product of `I_2` at qubit `j` with an `n`-qubit matrix `A`. -/
def tensorId {n : ℕ} (j : Fin (n + 1)) (A : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ :=
  Matrix.of fun x y => if x j = y j then A (j.removeNth x) (j.removeNth y) else 0

lemma tensorId_one {n : ℕ} (j : Fin (n + 1)) :
    tensorId j (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) = 1 := by
  ext x y
  simp only [tensorId, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    by_cases hj : x j = y j
    · simp only [hj, ↓reduceIte]
      have hrem : j.removeNth x ≠ j.removeNth y := by
        intro hrem
        apply hxy
        funext i
        by_cases hij : i = j
        · subst hij; exact hj
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          have hk := congr_fun hrem k
          simpa [Fin.removeNth] using hk
      simp [hrem]
    · simp [hj]

lemma tensorId_add {n : ℕ} (j : Fin (n + 1)) (A B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    tensorId j (A + B) = tensorId j A + tensorId j B := by
  ext x y; by_cases h : x j = y j <;> simp [tensorId, h]

lemma tensorId_sub {n : ℕ} (j : Fin (n + 1)) (A B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    tensorId j (A - B) = tensorId j A - tensorId j B := by
  ext x y; by_cases h : x j = y j <;> simp [tensorId, h]

lemma tensorId_smul {n : ℕ} (j : Fin (n + 1)) (c : ℂ) (A : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    tensorId j (c • A) = c • tensorId j A := by
  ext x y; by_cases h : x j = y j <;> simp [tensorId, h]

lemma tensorId_mul {n : ℕ} (j : Fin (n + 1)) (A B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    tensorId j (A * B) = tensorId j A * tensorId j B := by
  ext x z
  simp only [tensorId, Matrix.of_apply, Matrix.mul_apply]
  let e : (Bool × QubitIdx n) ≃ QubitIdx (n + 1) :=
    { toFun := fun p => j.insertNth p.1 p.2
      invFun := fun y => (y j, j.removeNth y)
      left_inv := fun ⟨b, y'⟩ => by simp
      right_inv := fun y => by simp }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    Fin.removeNth_insertNth]
  by_cases hxz : x j = z j
  · simp only [hxz, ↓reduceIte]
    rw [Finset.sum_eq_single (z j)]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun y' _ => by simp [hb.symm]
    · intro hz; exact absurd (Finset.mem_univ _) hz
  · simp only [hxz, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y' _ => ?_
    by_cases h1 : x j = b
    · have h2 : b ≠ z j := by rw [← h1]; exact hxz
      simp [h1, h2]
    · simp [h1]

lemma tensorId_injective {n : ℕ} (j : Fin (n + 1)) : Function.Injective (tensorId (n := n) j) := by
  intro A B h
  ext x y
  have hxy := congr_fun (congr_fun h (j.insertNth false x)) (j.insertNth false y)
  simpa [tensorId] using hxy

lemma pauliMat_singleAt_apply {n : ℕ} (j : Fin (n + 1)) (p : Fin 4) (x y : QubitIdx (n + 1)) :
    pauliMat (singleAt j p) x y =
      if j.removeNth x = j.removeNth y then pauli1 p (x j) (y j) else 0 := by
  simp only [pauliMat, Matrix.of_apply, singleAt]
  rw [Fin.prod_univ_succAbove _ j]
  simp only [Function.update_self]
  have hrest : (∏ i : Fin n, pauli1 (Function.update (0 : PauliStr (n + 1)) j p (j.succAbove i))
        (x (j.succAbove i)) (y (j.succAbove i))) =
      if j.removeNth x = j.removeNth y then 1 else 0 := by
    by_cases h : j.removeNth x = j.removeNth y
    · simp only [h, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi := congr_fun h i
      simp only [Fin.removeNth] at hi
      rw [Function.update_of_ne (Fin.succAbove_ne j i), Pi.zero_apply, pauli1_zero,
        Matrix.one_apply]
      simp [hi]
    · simp only [h, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, j.removeNth x i ≠ j.removeNth y i := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Function.update_of_ne (Fin.succAbove_ne j i), Pi.zero_apply, pauli1_zero,
        Matrix.one_apply]
      simp [Fin.removeNth] at hi
      simp [hi]
  rw [hrest]
  split_ifs <;> simp

lemma tensorId_comm_singleAt {n : ℕ} (j : Fin (n + 1)) (p : Fin 4)
    (A : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    tensorId j A * pauliMat (singleAt j p) = pauliMat (singleAt j p) * tensorId j A := by
  ext x z
  simp only [Matrix.mul_apply, tensorId, Matrix.of_apply, pauliMat_singleAt_apply]
  let e : (Bool × QubitIdx n) ≃ QubitIdx (n + 1) :=
    { toFun := fun q => j.insertNth q.1 q.2
      invFun := fun y => (y j, j.removeNth y)
      left_inv := fun ⟨b, y'⟩ => by simp
      right_inv := fun y => by simp }
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    Fin.removeNth_insertNth]
  rw [Finset.sum_eq_single (x j)]
  · rw [Finset.sum_eq_single (j.removeNth z)]
    · symm
      rw [Finset.sum_eq_single (z j)]
      · rw [Finset.sum_eq_single (j.removeNth x)]
        · simp [mul_comm]
        · intro y' _ hy'; simp [hy'.symm]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · intro b _ hb; refine Finset.sum_eq_zero fun y' _ => by simp [hb]
      · intro hz; exact absurd (Finset.mem_univ _) hz
    · intro y' _ hy'; simp [hy']
    · intro hz; exact absurd (Finset.mem_univ _) hz
  · intro b _ hb; refine Finset.sum_eq_zero fun y' _ => by simp [hb.symm]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- 1-qubit depolarizing channel:
`∑_{p ∈ {I, X, Y, Z}} E_{j, p} M E_{j, p} = 2 • (I_j ⊗ Tr_j(M))`. -/
theorem depolarize_eq_tensorId_partialTrace {n : ℕ} (j : Fin (n + 1))
    (M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    ∑ p : Fin 4, pauliMat (singleAt j p) * M * pauliMat (singleAt j p) =
      tensorId j (scaledPartialTrace j M) := by
  let e : (Bool × QubitIdx n) ≃ QubitIdx (n + 1) :=
    { toFun := fun q => j.insertNth q.1 q.2
      invFun := fun y => (y j, j.removeNth y)
      left_inv := fun ⟨b, y'⟩ => by simp
      right_inv := fun y => by simp }
  ext x z
  simp only [Matrix.sum_apply, tensorId, scaledPartialTrace, partialTrace, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  let A : Matrix Bool Bool ℂ :=
    Matrix.of fun a b => M (j.insertNth a (j.removeNth x)) (j.insertNth b (j.removeNth z))
  have hterm : ∀ p : Fin 4,
      (pauliMat (singleAt j p) * M * pauliMat (singleAt j p)) x z =
        (pauli1 p * A * pauli1 p) (x j) (z j) := by
    intro p
    simp only [Matrix.mul_apply, pauliMat_singleAt_apply, A, Matrix.of_apply]
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
      Fin.removeNth_insertNth]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (j.removeNth z)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [↓reduceIte]
      congr 1
      rw [← Equiv.sum_comp e]
      simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
        Fin.removeNth_insertNth]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (j.removeNth x)]
      · simp
      · intro y' _ hy'; refine Finset.sum_eq_zero fun a _ => by simp [hy'.symm]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · intro y' _ hy'; refine Finset.sum_eq_zero fun b _ => by simp [hy']
    · intro hz; exact absurd (Finset.mem_univ _) hz
  simp_rw [hterm]
  have hdep := congr_fun (congr_fun (pauli1_depolarize A) (x j)) (z j)
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
    smul_eq_mul, A, Matrix.of_apply, mul_ite, mul_one, mul_zero] using hdep

lemma partialTrace_isHermitian {n : ℕ} (j : Fin (n + 1))
    {M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ} (hM : M.IsHermitian) :
    (partialTrace j M).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, partialTrace, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congr_fun (congr_fun hM.eq (j.insertNth b x)) (j.insertNth b y)
  simpa [Matrix.conjTranspose_apply] using h

lemma partialTrace_trace {n : ℕ} (j : Fin (n + 1))
    (M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    (partialTrace j M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTrace, Matrix.of_apply]
  let e : (QubitIdx n × Bool) ≃ QubitIdx (n + 1) :=
    { toFun := fun p => j.insertNth p.2 p.1
      invFun := fun y => (j.removeNth y, y j)
      left_inv := fun ⟨x', b⟩ => by simp
      right_inv := fun y => by simp }
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun y : QubitIdx (n + 1) => M y y)

lemma partialTrace_mul_pauliMat_trace {n : ℕ} (j : Fin (n + 1))
    (M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (s : PauliStr n) :
    (partialTrace j M * pauliMat s).trace = (M * pauliMat (j.insertNth 0 s)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace, pauliMat, Matrix.of_apply]
  let e : (QubitIdx n × Bool) ≃ QubitIdx (n + 1) :=
    { toFun := fun p => j.insertNth p.2 p.1
      invFun := fun y => (j.removeNth y, y j)
      left_inv := fun ⟨x', b⟩ => by simp
      right_inv := fun y => by simp }
  symm
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  trans ∑ b : Bool, ∑ y : QubitIdx n,
      M (j.insertNth b x) (j.insertNth b y) * ∏ q : Fin n, pauli1 (s q) (y q) (x q)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single b]
    · congr 1
      rw [Fin.prod_univ_succAbove _ j]
      simp [pauli1_zero]
    · intro b' _ hb'
      have hzero : (∏ q : Fin (n + 1),
          pauli1 ((j.insertNth (0 : Fin 4) s : PauliStr (n + 1)) q)
            ((j.insertNth b' y : QubitIdx (n + 1)) q)
            ((j.insertNth b x : QubitIdx (n + 1)) q)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [pauli1_zero, hb']
      rw [hzero, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]

lemma pauliCoeff_scaledPartialTrace {n : ℕ} (j : Fin (n + 1))
    (M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (s : PauliStr n) :
    pauliCoeff (scaledPartialTrace j M) s = 2 * pauliCoeff M (j.insertNth 0 s) := by
  simp only [pauliCoeff, scaledPartialTrace, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    partialTrace_mul_pauliMat_trace]
  simp

lemma pauliWeight_weight1Pauli {n : ℕ} (j : Fin n) (p : Fin 3) :
    pauliWeight (weight1Pauli j p) = 1 := by
  unfold pauliWeight
  rw [← Finset.card_singleton j]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hq : q = j
  · subst hq
    simp [weight1Pauli, singleAt, Fin.succ_ne_zero]
  · simp [weight1Pauli, singleAt, hq]

lemma exists_weight1Pauli_of_weight_one {n : ℕ} {s : PauliStr n} (hs : pauliWeight s = 1) :
    ∃ (j : Fin n) (p : Fin 3), s = weight1Pauli j p := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hs
  have hjm : j ∈ Finset.univ.filter (fun q : Fin n => s q ≠ 0) := by rw [hj]; simp
  have hsj : s j ≠ 0 := (Finset.mem_filter.mp hjm).2
  obtain ⟨p, hp⟩ : ∃ p : Fin 3, s j = p.succ := by
    match h : s j with
    | ⟨0, _⟩ => exact absurd h hsj
    | ⟨1, _⟩ => exact ⟨0, rfl⟩
    | ⟨2, _⟩ => exact ⟨1, rfl⟩
    | ⟨3, _⟩ => exact ⟨2, rfl⟩
  refine ⟨j, p, ?_⟩
  funext q
  by_cases hq : q = j
  · subst hq; simp [weight1Pauli, singleAt, hp]
  · simp only [weight1Pauli, singleAt, Function.update_of_ne hq, Pi.zero_apply]
    by_contra hne
    have hqm : q ∈ Finset.univ.filter (fun q : Fin n => s q ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩
    rw [hj, Finset.mem_singleton] at hqm
    exact hq hqm

end OqpA49
