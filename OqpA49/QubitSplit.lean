import OqpA49.Tiling2D

/-!
# Qubit-0 `SU(2)` Bloch Alignment, Permutation Invariance, and Weighted Split `(Y₀, Y₁, Q̃₁)`

Establishes from first principles:
* Universal Pauli expectation bound `|pauliCoeff A s| ≤ A.trace.re` for any `A.PosSemidef`;
* Qubit permutation invariance (`permMatrix`, `isQuantumCode_perm`, `blochNormSq_perm`);
* Local 1-qubit `SU(2)` conjugation invariance on qubit 0 (`kron0`, `localUnitary0`,
  `alignBlochU`), yielding `exists_aligned_code_in_box : CodeInBox bx P → ∃ P', AlignedCodeInBox bx P'`;
* Exact `2 × 2` block decomposition of an aligned `((7, 26, 2))_2` projector `P` along qubit 0:
  - `Y₀ := 2 P₀₀ ⪰ 0`, `Y₁ := 2 P₁₁ ⪰ 0`, `Y₀ Y₁ = 0`, `Y₁ Y₀ = 0`,
  - `Y₀² = (1 + r₁) Y₀`, `Y₁² = (1 - r₁) Y₁`, `Tr(Y₀) = (1 + r₁) K`, `Tr(Y₁) = (1 - r₁) K`,
  - `T₁ := 2 Tr₀(P) = Y₀ + Y₁`, `S₁ := 2 Tr₀(Z₀ P) = Y₀ - Y₁`,
  - `Tr(T₁²) = 2K(1 + r₁²)`, `Tr(T₁³) = 2K(1 + 3r₁²)`,
  - `Q̃₁ := I₆₄ - (1/(1+b)) Y₀ - (1/(1-a)) Y₁ ⪰ 0` whenever `a ≤ r₁ ≤ b ≤ 1/3`.
-/

namespace OqpA49

open scoped Matrix BigOperators ComplexOrder

/-! ### Part 1: Universal Pauli Expectation Bound & Polymorphic PSD Helpers -/

private lemma posSemidef_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  exact hA.smul hc'

private lemma psd_of_sq_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hsq : A * A = (c : ℂ) • A) : A.PosSemidef := by
  have heq : A = ((c⁻¹ : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hH.eq, hsq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc),
      Complex.ofReal_one, one_smul]
  rw [heq]
  exact posSemidef_real_smul (Matrix.posSemidef_conjTranspose_mul_self A) (le_of_lt (inv_pos.mpr hc))

private lemma psd_of_orth_proj_comb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P0 P1 : Matrix ι ι ℂ}
    (h0h : P0.IsHermitian) (h1h : P1.IsHermitian)
    (h0sq : P0 * P0 = P0) (h1sq : P1 * P1 = P1)
    (h01 : P0 * P1 = 0) (h10 : P1 * P0 = 0)
    {α0 α1 : ℝ} (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1) :
    ((1 : Matrix ι ι ℂ) - P0 - P1 + (α0 : ℂ) • P0 + (α1 : ℂ) • P1).PosSemidef := by
  let Q' : Matrix ι ι ℂ := 1 - P0 - P1
  have hQ'h : Q'ᴴ = Q' := by
    simp only [Q', Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h0h.eq, h1h.eq]
  have hQ'sq : Q'ᴴ * Q' = Q' := by
    rw [hQ'h]
    simp only [Q', sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, h0sq, h1sq, h01, h10]
    abel
  have hQ'_psd : Q'.PosSemidef := by rw [← hQ'sq]; exact Matrix.posSemidef_conjTranspose_mul_self Q'
  have h0_psd : P0.PosSemidef := by
    have : P0ᴴ * P0 = P0 := by rw [h0h.eq, h0sq]
    rw [← this]; exact Matrix.posSemidef_conjTranspose_mul_self P0
  have h1_psd : P1.PosSemidef := by
    have : P1ᴴ * P1 = P1 := by rw [h1h.eq, h1sq]
    rw [← this]; exact Matrix.posSemidef_conjTranspose_mul_self P1
  exact (hQ'_psd.add (posSemidef_real_smul h0_psd hα0)).add (posSemidef_real_smul h1_psd hα1)

/-- For any Hermitian PSD matrix `A` on `n` qubits and any Pauli string `s`,
`|pauliCoeff A s| ≤ A.trace.re`. -/
theorem abs_pauliCoeff_le_trace {n : ℕ} {A : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hA : A.PosSemidef) (s : PauliStr n) :
    |pauliCoeff A s| ≤ A.trace.re := by
  have h1 : (1 - pauliMat s).PosSemidef := by
    have hsq : ((1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) - pauliMat s) =
        (((1 / 2 : ℝ) : ℂ) • ((1 - pauliMat s)ᴴ * (1 - pauliMat s))) := by
      have hh : (pauliMat s)ᴴ = pauliMat s := (pauliMat_hermitian s).eq
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh, mul_sub, sub_mul, sub_mul,
        Matrix.one_mul, Matrix.mul_one, pauliMat_mul_self]
      ext x y; simp; ring
    rw [hsq]
    exact posSemidef_real_smul (Matrix.posSemidef_conjTranspose_mul_self (1 - pauliMat s)) (by norm_num)
  have h2 : (1 + pauliMat s).PosSemidef := by
    have hsq : ((1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) + pauliMat s) =
        (((1 / 2 : ℝ) : ℂ) • ((1 + pauliMat s)ᴴ * (1 + pauliMat s))) := by
      have hh : (pauliMat s)ᴴ = pauliMat s := (pauliMat_hermitian s).eq
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hh, mul_add, add_mul, add_mul,
        Matrix.one_mul, Matrix.mul_one, pauliMat_mul_self]
      ext x y; simp; ring
    rw [hsq]
    exact posSemidef_real_smul (Matrix.posSemidef_conjTranspose_mul_self (1 + pauliMat s)) (by norm_num)
  have ht1 := trace_mul_nonneg_of_posSemidef hA h1
  have ht2 := trace_mul_nonneg_of_posSemidef hA h2
  rw [mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at ht1
  rw [mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re] at ht2
  rw [abs_le]
  exact ⟨by linarith [show pauliCoeff A s = (A * pauliMat s).trace.re from rfl],
         by linarith [show pauliCoeff A s = (A * pauliMat s).trace.re from rfl]⟩

/-! ### Part 2: Qubit Permutation Invariance -/

/-- Permutation unitary on `QubitIdx n = Fin n → Bool` induced by `σ : Equiv.Perm (Fin n)`:
`(permMatrix σ) x y = 1` iff `y = x ∘ σ`. -/
def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.of fun x y => if y = x ∘ σ then 1 else 0

lemma permMatrix_mul_conjTranspose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrix σ * (permMatrix σ)ᴴ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (x ∘ σ)]
  · simp only [↓reduceIte, one_mul]
    by_cases h : x = y
    · subst h; simp
    · have hne : x ∘ σ ≠ y ∘ σ := fun heq => h (funext fun i => by
        have := congr_fun heq (σ.symm i); simpa using this)
      simp [h, hne]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma conjTranspose_mul_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᴴ * permMatrix σ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (x ∘ σ.symm)]
  · have hx : (x ∘ σ.symm) ∘ σ = x := by funext i; simp
    simp only [hx, ↓reduceIte, star_one, one_mul]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro z _ hz
    have hne : x ≠ z ∘ σ := fun heq => hz (funext fun i => by
      have := congr_fun heq (σ.symm i); simpa using this.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_conj_pauliMat {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : PauliStr n) :
    permMatrix σ * pauliMat s * (permMatrix σ)ᴴ = pauliMat (s ∘ σ.symm) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, pauliMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (y ∘ σ)]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (x ∘ σ)]
    · simp only [↓reduceIte, one_mul]
      exact Fintype.prod_equiv σ _ _ (fun i => by simp)
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliWeight_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : PauliStr n) :
    pauliWeight (s ∘ σ) = pauliWeight s := by
  simp only [pauliWeight]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
  · intro i1 _ i2 _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, by simp⟩

lemma isQuantumCode_perm {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) (σ : Equiv.Perm (Fin n)) :
    IsQuantumCode n K (permMatrix σ * P * (permMatrix σ)ᴴ) := by
  set U := permMatrix σ
  have hU'U : Uᴴ * U = 1 := conjTranspose_mul_permMatrix σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP.hermitian.eq, Matrix.mul_assoc]
  · calc (U * P * Uᴴ) * (U * P * Uᴴ)
        = U * P * (Uᴴ * U) * P * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P * P) * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hP.idempotent]
  · calc (U * P * Uᴴ).trace = (Uᴴ * (U * P)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * P).trace := by rw [Matrix.mul_assoc]
      _ = P.trace := by rw [hU'U, Matrix.one_mul]
      _ = (K : ℂ) := hP.trace_eq
  · intro s hs
    have hs' : pauliWeight (s ∘ σ) = 1 := by rw [pauliWeight_comp_equiv, hs]
    obtain ⟨c, hc⟩ := hP.kl (s ∘ σ) hs'
    refine ⟨c, ?_⟩
    have hconj : Uᴴ * pauliMat s * U = pauliMat (s ∘ σ) := by
      have h1 := permMatrix_conj_pauliMat σ (s ∘ σ)
      have h2 : (s ∘ σ) ∘ σ.symm = s := by funext i; simp
      rw [h2] at h1
      calc Uᴴ * pauliMat s * U
          = Uᴴ * (U * pauliMat (s ∘ σ) * Uᴴ) * U := by rw [h1]
        _ = (Uᴴ * U) * pauliMat (s ∘ σ) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = pauliMat (s ∘ σ) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    calc (U * P * Uᴴ) * pauliMat s * (U * P * Uᴴ)
        = U * (P * (Uᴴ * pauliMat s * U) * P) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (c • P) * Uᴴ := by rw [hconj, hc]
      _ = c • (U * P * Uᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]

lemma pauliCoeff_perm {n : ℕ} (P : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (σ : Equiv.Perm (Fin n)) (s : PauliStr n) :
    pauliCoeff (permMatrix σ * P * (permMatrix σ)ᴴ) s = pauliCoeff P (s ∘ σ) := by
  set U := permMatrix σ
  have hU'U : Uᴴ * U = 1 := conjTranspose_mul_permMatrix σ
  have hconj : Uᴴ * pauliMat s * U = pauliMat (s ∘ σ) := by
    have h1 := permMatrix_conj_pauliMat σ (s ∘ σ)
    have h2 : (s ∘ σ) ∘ σ.symm = s := by funext i; simp
    rw [h2] at h1
    calc Uᴴ * pauliMat s * U
        = Uᴴ * (U * pauliMat (s ∘ σ) * Uᴴ) * U := by rw [h1]
      _ = (Uᴴ * U) * pauliMat (s ∘ σ) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = pauliMat (s ∘ σ) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
  unfold pauliCoeff
  congr 1
  calc (U * P * Uᴴ * pauliMat s).trace
      = (U * (P * (Uᴴ * pauliMat s))).trace := by simp only [Matrix.mul_assoc]
    _ = ((P * (Uᴴ * pauliMat s)) * U).trace := Matrix.trace_mul_comm _ _
    _ = (P * (Uᴴ * pauliMat s * U)).trace := by simp only [Matrix.mul_assoc]
    _ = (P * pauliMat (s ∘ σ)).trace := by rw [hconj]

lemma blochNormSq_perm {n : ℕ} (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) (K : ℕ)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    blochNormSq (permMatrix σ * P * (permMatrix σ)ᴴ) K j = blochNormSq P K (σ.symm j) := by
  unfold blochNormSq
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pauliCoeff_perm]
  have hcomp : weight1Pauli j p ∘ σ = weight1Pauli (σ.symm j) p := by
    funext i
    simp only [Function.comp_apply, weight1Pauli, singleAt, Function.update]
    by_cases h : σ i = j
    · have hi : i = σ.symm j := by rw [← h, Equiv.symm_apply_apply]
      simp [h, hi]
    · have hi : i ≠ σ.symm j := fun heq => h (by rw [heq, Equiv.apply_symm_apply])
      simp [h, hi]
  rw [hcomp]

/-! ### Part 3: Tensor Product `kron0`, Local Unitary on Qubit 0, and Bloch Alignment -/

/-- Equivalence splitting `QubitIdx (n + 1)` into `(qubit 0, remaining n qubits)`. -/
def qubitSplitEquiv (n : ℕ) : Bool × QubitIdx n ≃ QubitIdx (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv p := by ext <;> simp
  right_inv x := by funext q; refine Fin.cases ?_ ?_ q <;> simp

/-- Tensor product `A ⊗ B` of a 1-qubit matrix `A` (on qubit 0) and an `n`-qubit matrix `B`. -/
def kron0 {n : ℕ} (A : Matrix Bool Bool ℂ) (B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ :=
  Matrix.of fun x y => A (x 0) (y 0) * B (fun i => x i.succ) (fun i => y i.succ)

lemma kron0_conjTranspose {n : ℕ} (A : Matrix Bool Bool ℂ) (B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    (kron0 A B)ᴴ = kron0 Aᴴ Bᴴ := by
  ext x y; simp [kron0, Matrix.conjTranspose_apply, mul_comm]

lemma kron0_one {n : ℕ} : kron0 (n := n) 1 1 = 1 := by
  ext x y
  simp only [kron0, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · by_cases ht : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ)
    · have h0 : x 0 ≠ y 0 := fun h0 => h (funext fun q => Fin.cases h0 (fun i => congr_fun ht i) q)
      simp [h, ht, h0]
    · simp [h, ht]

lemma kron0_mul {n : ℕ} (A C : Matrix Bool Bool ℂ)
    (B D : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    kron0 A B * kron0 C D = kron0 (A * C) (B * D) := by
  ext x y
  simp only [Matrix.mul_apply, kron0, Matrix.of_apply]
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

lemma kron0_add_left {n : ℕ} (A C : Matrix Bool Bool ℂ) (B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    kron0 (A + C) B = kron0 A B + kron0 C B := by
  ext x y; simp [kron0, add_mul]

lemma kron0_smul_left {n : ℕ} (c : ℂ) (A : Matrix Bool Bool ℂ) (B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    kron0 (c • A) B = c • kron0 A B := by
  ext x y; simp [kron0, mul_assoc]

lemma pauliMat_cons {n : ℕ} (p : Fin 4) (t : PauliStr n) :
    pauliMat (Fin.cons p t) = kron0 (pauli1 p) (pauliMat t) := by
  ext x y
  simp [pauliMat, kron0, Fin.prod_univ_succ]

/-- Local unitary `U ⊗ I_{2^n}` acting on qubit `0`. -/
def localUnitary0 {n : ℕ} (U : Matrix Bool Bool ℂ) :
    Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ :=
  kron0 U 1

lemma localUnitary0_conjTranspose {n : ℕ} (U : Matrix Bool Bool ℂ) :
    (localUnitary0 (n := n) U)ᴴ = localUnitary0 Uᴴ := by
  simp [localUnitary0, kron0_conjTranspose]

lemma localUnitary0_mul {n : ℕ} (U V : Matrix Bool Bool ℂ) :
    localUnitary0 (n := n) U * localUnitary0 (n := n) V = localUnitary0 (U * V) := by
  simp [localUnitary0, kron0_mul]

lemma localUnitary0_conj_pauliMat_cons {n : ℕ} (U : Matrix Bool Bool ℂ) (p : Fin 4) (t : PauliStr n) :
    localUnitary0 U * pauliMat (Fin.cons p t) * (localUnitary0 U)ᴴ =
      kron0 (U * pauli1 p * Uᴴ) (pauliMat t) := by
  rw [localUnitary0_conjTranspose, localUnitary0, localUnitary0, pauliMat_cons, kron0_mul, kron0_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Any `2 × 2` traceless matrix expands in `{X, Y, Z}`. -/
lemma pauli1_basis_traceless (M : Matrix Bool Bool ℂ) (hT : M.trace = 0) :
    M = ((M * pauli1 1).trace / 2) • pauli1 1 +
        ((M * pauli1 2).trace / 2) • pauli1 2 +
        ((M * pauli1 3).trace / 2) • pauli1 3 := by
  have htr : M true true + M false false = 0 := by
    simpa [Matrix.trace, Fintype.sum_bool] using hT
  have htf : M true true = -M false false := eq_neg_of_add_eq_zero_left htr
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fintype.sum_bool, pauli1, Matrix.of_apply]
  cases a <;> cases b <;> simp [htf] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

lemma isQuantumCode_localU0 {n K : ℕ} {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : IsQuantumCode (n + 1) K P) {U : Matrix Bool Bool ℂ}
    (hUU : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1) :
    IsQuantumCode (n + 1) K (localUnitary0 U * P * (localUnitary0 U)ᴴ) := by
  set W := localUnitary0 (n := n) U
  have hW'W : Wᴴ * W = 1 := by rw [localUnitary0_conjTranspose, localUnitary0_mul, hU'U, localUnitary0, kron0_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP.hermitian.eq, Matrix.mul_assoc]
  · calc (W * P * Wᴴ) * (W * P * Wᴴ)
        = W * P * (Wᴴ * W) * P * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (P * P) * Wᴴ := by rw [hW'W, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * P * Wᴴ := by rw [hP.idempotent]
  · calc (W * P * Wᴴ).trace = (Wᴴ * (W * P)).trace := Matrix.trace_mul_comm _ _
      _ = ((Wᴴ * W) * P).trace := by rw [Matrix.mul_assoc]
      _ = P.trace := by rw [hW'W, Matrix.one_mul]
      _ = (K : ℂ) := hP.trace_eq
  · intro s hs
    have hs_eq : s = Fin.cons (s 0) (fun i : Fin n => s i.succ) := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp
    by_cases hs0 : s 0 = 0
    · obtain ⟨c, hc⟩ := hP.kl s hs
      refine ⟨c, ?_⟩
      have hconj : Wᴴ * pauliMat s * W = pauliMat s := by
        conv_lhs => rw [hs_eq, hs0, localUnitary0_conjTranspose]
        have h1 := localUnitary0_conj_pauliMat_cons Uᴴ 0 (fun i : Fin n => s i.succ)
        rw [localUnitary0_conjTranspose, Matrix.conjTranspose_conjTranspose] at h1
        rw [h1, pauli1_zero, Matrix.mul_one, hU'U, ← pauli1_zero, ← pauliMat_cons, ← hs0, ← hs_eq]
      calc (W * P * Wᴴ) * pauliMat s * (W * P * Wᴴ)
          = W * (P * (Wᴴ * pauliMat s * W) * P) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (c • P) * Wᴴ := by rw [hconj, hc]
        _ = c • (W * P * Wᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
    · have htail : (fun i : Fin n => s i.succ) = 0 := by
        funext i; by_contra hi
        have hsub : ({0, i.succ} : Finset (Fin (n + 1))) ⊆ Finset.univ.filter (fun q => s q ≠ 0) := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hq with rfl | rfl <;> assumption
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair (Fin.succ_ne_zero i).symm] at hcard
        change 2 ≤ pauliWeight s at hcard; omega
      set M := Uᴴ * pauli1 (s 0) * U
      have hMT : M.trace = 0 := by
        calc (Uᴴ * pauli1 (s 0) * U).trace = (U * (Uᴴ * pauli1 (s 0))).trace := Matrix.trace_mul_comm _ _
          _ = ((U * Uᴴ) * pauli1 (s 0)).trace := by rw [Matrix.mul_assoc]
          _ = (pauli1 (s 0)).trace := by rw [hUU, Matrix.one_mul]
          _ = 0 := by rw [pauli1_trace]; simp [hs0]
      have hMexp := pauli1_basis_traceless M hMT
      have hconj : Wᴴ * pauliMat s * W =
          ((M * pauli1 1).trace / 2) • pauliMat (Fin.cons 1 0) +
          ((M * pauli1 2).trace / 2) • pauliMat (Fin.cons 2 0) +
          ((M * pauli1 3).trace / 2) • pauliMat (Fin.cons 3 0) := by
        have h1 := localUnitary0_conj_pauliMat_cons Uᴴ (s 0) (0 : PauliStr n)
        rw [localUnitary0_conjTranspose, Matrix.conjTranspose_conjTranspose] at h1
        have h2 : Wᴴ * pauliMat s * W = kron0 M (pauliMat 0) := by
          calc Wᴴ * pauliMat s * W
              = localUnitary0 Uᴴ * pauliMat (Fin.cons (s 0) 0) * localUnitary0 U := by
                  rw [localUnitary0_conjTranspose]; conv_lhs => rw [hs_eq, htail]
            _ = kron0 M (pauliMat 0) := h1
        rw [h2]
        conv_lhs => rw [hMexp]
        rw [kron0_add_left, kron0_add_left, kron0_smul_left, kron0_smul_left, kron0_smul_left,
          ← pauliMat_cons, ← pauliMat_cons, ← pauliMat_cons]
      have hwt : ∀ p : Fin 3, pauliWeight (Fin.cons p.succ (0 : PauliStr n)) = 1 := fun p => by
        have : Fin.cons p.succ (0 : PauliStr n) = weight1Pauli 0 p := by
          funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
        rw [this]; exact pauliWeight_weight1Pauli 0 p
      obtain ⟨c1, hc1⟩ := hP.kl (Fin.cons 1 0) (hwt 0)
      obtain ⟨c2, hc2⟩ := hP.kl (Fin.cons 2 0) (hwt 1)
      obtain ⟨c3, hc3⟩ := hP.kl (Fin.cons 3 0) (hwt 2)
      refine ⟨((M * pauli1 1).trace / 2) * c1 + ((M * pauli1 2).trace / 2) * c2 + ((M * pauli1 3).trace / 2) * c3, ?_⟩
      calc (W * P * Wᴴ) * pauliMat s * (W * P * Wᴴ)
          = W * (P * (Wᴴ * pauliMat s * W) * P) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (((M * pauli1 1).trace / 2) • (P * pauliMat (Fin.cons 1 0) * P) +
                 ((M * pauli1 2).trace / 2) • (P * pauliMat (Fin.cons 2 0) * P) +
                 ((M * pauli1 3).trace / 2) • (P * pauliMat (Fin.cons 3 0) * P)) * Wᴴ := by
              rw [hconj]; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = W * ((((M * pauli1 1).trace / 2) * c1 + ((M * pauli1 2).trace / 2) * c2 +
                  ((M * pauli1 3).trace / 2) * c3) • P) * Wᴴ := by
              rw [hc1, hc2, hc3]; simp only [smul_smul, add_smul]
        _ = (((M * pauli1 1).trace / 2) * c1 + ((M * pauli1 2).trace / 2) * c2 +
             ((M * pauli1 3).trace / 2) * c3) • (W * P * Wᴴ) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Local unitary on qubit `0` leaves `blochNormSq` invariant on every qubit `j ≥ 1`. -/
lemma blochNormSq_localU0_succ {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (K : ℕ)
    {U : Matrix Bool Bool ℂ} (hU'U : Uᴴ * U = 1) (j : Fin n) :
    blochNormSq (localUnitary0 U * P * (localUnitary0 U)ᴴ) K j.succ = blochNormSq P K j.succ := by
  set W := localUnitary0 (n := n) U
  unfold blochNormSq
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : weight1Pauli j.succ p = Fin.cons 0 (weight1Pauli j p) := by
    funext q; refine Fin.cases ?_ ?_ q
    · simp only [weight1Pauli, singleAt, Function.update, Fin.cons_zero]
      rw [dif_neg (Fin.succ_ne_zero j).symm]; rfl
    · intro i; simp [weight1Pauli, singleAt, Function.update]
  have hconj : Wᴴ * pauliMat (weight1Pauli j.succ p) * W = pauliMat (weight1Pauli j.succ p) := by
    rw [hs, localUnitary0_conjTranspose]
    have h1 := localUnitary0_conj_pauliMat_cons Uᴴ 0 (weight1Pauli j p)
    rw [localUnitary0_conjTranspose, Matrix.conjTranspose_conjTranspose] at h1
    rw [h1, pauli1_zero, Matrix.mul_one, hU'U, ← pauli1_zero, ← pauliMat_cons]
  have hcoeff : pauliCoeff (W * P * Wᴴ) (weight1Pauli j.succ p) = pauliCoeff P (weight1Pauli j.succ p) := by
    unfold pauliCoeff; congr 1
    calc (W * P * Wᴴ * pauliMat (weight1Pauli j.succ p)).trace
        = (W * (P * (Wᴴ * pauliMat (weight1Pauli j.succ p)))).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * (Wᴴ * pauliMat (weight1Pauli j.succ p))) * W).trace := Matrix.trace_mul_comm _ _
      _ = (P * (Wᴴ * pauliMat (weight1Pauli j.succ p) * W)).trace := by simp only [Matrix.mul_assoc]
      _ = (P * pauliMat (weight1Pauli j.succ p)).trace := by rw [hconj]
  rw [hcoeff]

/-- Explicit `2 × 2` unitary aligning any real Bloch vector `(x, y, z)` to `(0, 0, √(x² + y² + z²))`. -/
noncomputable def alignBlochU (x y z : ℝ) : Matrix Bool Bool ℂ :=
  if x = 0 ∧ y = 0 then
    if 0 ≤ z then 1 else pauli1 1
  else
    let r := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    let a := r + z
    let s : ℂ := ((Real.sqrt (2 * r * a) : ℝ) : ℂ)⁻¹
    Matrix.of fun row col =>
      match row, col with
      | false, false => s * (a : ℂ)
      | false, true  => s * ((x : ℂ) - Complex.I * (y : ℂ))
      | true,  false => s * (-(x : ℂ) - Complex.I * (y : ℂ))
      | true,  true  => s * (a : ℂ)

private lemma abs_lt_sqrt_add {x y z : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) :
    |z| < Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hr_nn : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := Real.sqrt_nonneg _
  have hsq : |z| ^ 2 < (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [abs_nonneg z]

lemma alignBlochU_unitary (x y z : ℝ) :
    alignBlochU x y z * (alignBlochU x y z)ᴴ = 1 ∧
    (alignBlochU x y z)ᴴ * alignBlochU x y z = 1 := by
  unfold alignBlochU
  split_ifs with hxy hz
  · simp
  · have hh : (pauli1 1)ᴴ = pauli1 1 := (pauli1_hermitian 1).eq
    rw [hh, pauli1_mul_self]; exact ⟨rfl, rfl⟩
  · have hxy_pos : 0 < x ^ 2 + y ^ 2 := by
      have : x ≠ 0 ∨ y ≠ 0 := by tauto
      rcases this with hx | hy <;> positivity
    set r := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have ha_pos : 0 < r + z := by
      have habs : |z| < r := abs_lt_sqrt_add hxy_pos
      linarith [(abs_lt.mp habs).1]
    have h2ra_pos : 0 < 2 * r * (r + z) := by positivity
    set sR := Real.sqrt (2 * r * (r + z))
    have hsR_sq : sR ^ 2 = 2 * r * (r + z) := Real.sq_sqrt (le_of_lt h2ra_pos)
    have hsR_ne : (sR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr h2ra_pos))
    have hnorm : ((r : ℂ) + (z : ℂ)) ^ 2 + ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = (sR : ℂ) ^ 2 := by
      have hR : (r + z) ^ 2 + (x ^ 2 + y ^ 2) = sR ^ 2 := by nlinarith [hr_sq, hsR_sq]
      exact_mod_cast hR
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    constructor
    · ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_bool]
      cases i <;> cases j <;> simp [Complex.conj_ofReal, Complex.conj_I]
      · field_simp [hsR_ne]; linear_combination hnorm - (y : ℂ) ^ 2 * hI2
      · ring
      · ring
      · field_simp [hsR_ne]; linear_combination hnorm - (y : ℂ) ^ 2 * hI2
    · ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_bool]
      cases i <;> cases j <;> simp [Complex.conj_ofReal, Complex.conj_I]
      · field_simp [hsR_ne]; linear_combination hnorm - (y : ℂ) ^ 2 * hI2
      · ring
      · ring
      · field_simp [hsR_ne]; linear_combination hnorm - (y : ℂ) ^ 2 * hI2

/-- Core alignment identity: `U (x X + y Y + z Z) Uᴴ = √(x² + y² + z²) Z`. -/
lemma alignBlochU_conj (x y z : ℝ) :
    alignBlochU x y z * ((x : ℂ) • pauli1 1 + (y : ℂ) • pauli1 2 + (z : ℂ) • pauli1 3) * (alignBlochU x y z)ᴴ =
      ((Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ) • pauli1 3 := by
  unfold alignBlochU
  split_ifs with hxy hz
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [Complex.ofReal_zero, zero_smul, zero_add, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq hz]
  · rcases hxy with ⟨rfl, rfl⟩
    have hzn : 0 ≤ -z := by linarith
    have hsq : Real.sqrt (0 ^ 2 + 0 ^ 2 + z ^ 2) = -z := by
      rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + z ^ 2 = (-z) ^ 2 by ring, Real.sqrt_sq hzn]
    rw [hsq]
    ext a b
    cases a <;> cases b <;> simp [pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hxy_pos : 0 < x ^ 2 + y ^ 2 := by
      have : x ≠ 0 ∨ y ≠ 0 := by tauto
      rcases this with hx | hy <;> positivity
    set r := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have ha_pos : 0 < r + z := by
      have habs : |z| < r := abs_lt_sqrt_add hxy_pos
      linarith [(abs_lt.mp habs).1]
    have h2ra_pos : 0 < 2 * r * (r + z) := by positivity
    set sR := Real.sqrt (2 * r * (r + z))
    have hsR_sq : sR ^ 2 = 2 * r * (r + z) := Real.sq_sqrt (le_of_lt h2ra_pos)
    have hsR_ne : (sR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr h2ra_pos))
    have hxy_c : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = (r : ℂ) ^ 2 - (z : ℂ) ^ 2 := by
      have : x ^ 2 + y ^ 2 = r ^ 2 - z ^ 2 := by linarith [hr_sq]
      exact_mod_cast this
    have hsR_c : (sR : ℂ) ^ 2 = 2 * (r : ℂ) * ((r : ℂ) + (z : ℂ)) := by exact_mod_cast hsR_sq
    have hmul : ((x : ℂ) - Complex.I * (y : ℂ)) * ((x : ℂ) + Complex.I * (y : ℂ)) = (r : ℂ) ^ 2 - (z : ℂ) ^ 2 := by
      calc ((x : ℂ) - Complex.I * (y : ℂ)) * ((x : ℂ) + Complex.I * (y : ℂ))
          = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by ring_nf; rw [Complex.I_sq]; ring
        _ = (r : ℂ) ^ 2 - (z : ℂ) ^ 2 := hxy_c
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, pauli1, Fintype.sum_bool]
    cases i <;> cases j <;> simp [Complex.conj_ofReal, Complex.conj_I]
    · field_simp [hsR_ne]
      rw [hsR_c]
      linear_combination ((r : ℂ) + (z : ℂ)) * hmul + (r : ℂ) * hmul
    · field_simp [hsR_ne]
      linear_combination (-(x : ℂ) + Complex.I * (y : ℂ)) * hmul
    · field_simp [hsR_ne]
      linear_combination -((x : ℂ) + Complex.I * (y : ℂ)) * hmul
    · field_simp [hsR_ne]
      rw [hsR_c]
      linear_combination -(r : ℂ) * hmul - ((r : ℂ) + (z : ℂ)) * hmul

/-- Reduced 1-qubit density operator on qubit `0`: `(reduced0 P) a b = ∑ u, P (a::u) (b::u)`. -/
def reduced0 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => ∑ u : QubitIdx n, P (Fin.cons a u) (Fin.cons b u)

private lemma kron0_cons_cons {n : ℕ} (A : Matrix Bool Bool ℂ) (B : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (a b : Bool) (u v : QubitIdx n) :
    kron0 A B (Fin.cons a u) (Fin.cons b v) = A a b * B u v := by
  change A (Fin.cons (α := fun _ => Bool) a u 0) (Fin.cons (α := fun _ => Bool) b v 0) *
    B (fun i => Fin.cons (α := fun _ => Bool) a u i.succ) (fun i => Fin.cons (α := fun _ => Bool) b v i.succ) = _
  have h1 : ∀ (c : Bool) (w : QubitIdx n), (fun i : Fin n => Fin.cons (α := fun _ => Bool) c w i.succ) = w :=
    fun _ _ => by funext i; rfl
  rw [Fin.cons_zero, Fin.cons_zero, h1, h1]

lemma reduced0_trace_pauli1 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (p : Fin 4) :
    (reduced0 P * pauli1 p).trace = (P * pauliMat (Fin.cons p 0)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, reduced0, Matrix.of_apply]
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ x : Bool, (∑ u : QubitIdx n, P (Fin.cons a u) (Fin.cons x u)) * pauli1 p x a
      = ∑ u : QubitIdx n, ∑ x : Bool, P (Fin.cons a u) (Fin.cons x u) * pauli1 p x a := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ u : QubitIdx n, ∑ y : QubitIdx (n + 1), P (Fin.cons a u) y * pauliMat (Fin.cons p 0) y (Fin.cons a u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Equiv.sum_comp (qubitSplitEquiv n)]
          simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          symm
          rw [Finset.sum_eq_single u]
          · rw [pauliMat_cons, pauliMat_zero, kron0_cons_cons, Matrix.one_apply_eq, mul_one]
          · intro v _ hv
            rw [pauliMat_cons, pauliMat_zero, kron0_cons_cons, Matrix.one_apply_ne hv, mul_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h

lemma reduced0_conj_localU0 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (U : Matrix Bool Bool ℂ) :
    reduced0 (localUnitary0 U * P * (localUnitary0 U)ᴴ) = U * reduced0 P * Uᴴ := by
  ext a b
  rw [localUnitary0_conjTranspose]
  simp only [reduced0, Matrix.of_apply, Matrix.mul_apply]
  have hterm : ∀ u : QubitIdx n,
      (∑ x : QubitIdx (n + 1),
        (∑ y : QubitIdx (n + 1),
          localUnitary0 U (Fin.cons a u) y * P y x) *
        localUnitary0 Uᴴ x (Fin.cons b u)) =
      ∑ c : Bool, (∑ d : Bool, U a d * P (Fin.cons d u) (Fin.cons c u)) * Uᴴ c b := by
    intro u
    rw [← Equiv.sum_comp (qubitSplitEquiv n)]
    simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single u]
    · simp only [localUnitary0, kron0_cons_cons, Matrix.one_apply_eq, mul_one]; congr 1
      rw [← Equiv.sum_comp (qubitSplitEquiv n)]
      simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single u]
      · simp only [kron0_cons_cons, Matrix.one_apply_eq, mul_one]
      · intro v _ hv
        simp only [kron0_cons_cons, Matrix.one_apply_ne (Ne.symm hv), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      simp only [localUnitary0, kron0_cons_cons, Matrix.one_apply_ne hv, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  calc ∑ u : QubitIdx n, ∑ c : Bool, (∑ d : Bool, U a d * P (Fin.cons d u) (Fin.cons c u)) * Uᴴ c b
      = ∑ c : Bool, ∑ u : QubitIdx n, (∑ d : Bool, U a d * P (Fin.cons d u) (Fin.cons c u)) * Uᴴ c b := Finset.sum_comm
    _ = ∑ c : Bool, (∑ d : Bool, U a d * ∑ u : QubitIdx n, P (Fin.cons d u) (Fin.cons c u)) * Uᴴ c b := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_mul]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]

/-- A `((7, 26, 2))_2` quantum code aligned inside box `bx`:
qubit `0` has Bloch vector `(0, 0, r₁)` with `bx.a / 3200 ≤ r₁ ≤ bx.b / 3200`,
qubit `1` has Bloch norm `r₂ ≥ bx.c / 3200`,
and all qubits `j ≠ 0` have Bloch norm `≤ bx.d / 3200`. -/
structure AlignedCodeInBox (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : Prop where
  code : IsQuantumCode 7 26 P
  c0_x : pauliCoeff P (weight1Pauli 0 0) = 0
  c0_y : pauliCoeff P (weight1Pauli 0 1) = 0
  r1_lo : ((bx.a : ℝ) / 3200) ≤ pauliCoeff P (weight1Pauli 0 2) / 26
  r1_hi : pauliCoeff P (weight1Pauli 0 2) / 26 ≤ ((bx.b : ℝ) / 3200)
  r2_lo : ((bx.c : ℝ) / 3200) ≤ Real.sqrt (blochNormSq P 26 1)
  r_rest_hi : ∀ j : Fin 7, j ≠ 0 → Real.sqrt (blochNormSq P 26 j) ≤ ((bx.d : ℝ) / 3200)

/-- Every `CodeInBox bx P` can be transformed by a qubit permutation and a local `SU(2)`
rotation on qubit 0 into an `AlignedCodeInBox bx P'`. -/
theorem exists_aligned_code_in_box {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (h : CodeInBox bx P) :
    ∃ P', AlignedCodeInBox bx P' := by
  obtain ⟨hP, j1, j2, hj12, hr1_lo, hr1_hi, hr2_lo, _, hrest⟩ := h
  let σ1 : Equiv.Perm (Fin 7) := Equiv.swap j1 0
  have hσ1_j2 : σ1 j2 ≠ 0 := by
    intro heq
    have : σ1 j2 = σ1 j1 := by simp [σ1, heq]
    exact hj12 (σ1.injective this).symm
  let σ : Equiv.Perm (Fin 7) := Equiv.swap (σ1 j2) 1 * σ1
  have hσ_j1 : σ.symm 0 = j1 := by
    have h1 : σ j1 = 0 := by
      simp only [σ, Equiv.Perm.mul_apply, σ1, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hσ1_j2.symm (by decide)
    exact (Equiv.symm_apply_eq σ).mpr h1.symm
  have hσ_j2 : σ.symm 1 = j2 := by
    have h2 : σ j2 = 1 := by simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact (Equiv.symm_apply_eq σ).mpr h2.symm
  let P1 := permMatrix σ * P * (permMatrix σ)ᴴ
  have hP1 : IsQuantumCode 7 26 P1 := isQuantumCode_perm hP σ
  let x := pauliCoeff P1 (weight1Pauli 0 0)
  let y := pauliCoeff P1 (weight1Pauli 0 1)
  let z := pauliCoeff P1 (weight1Pauli 0 2)
  let U := alignBlochU x y z
  obtain ⟨hUU, hU'U⟩ := alignBlochU_unitary x y z
  let P2 := localUnitary0 U * P1 * (localUnitary0 U)ᴴ
  have hP2 : IsQuantumCode 7 26 P2 := isQuantumCode_localU0 hP1 hUU hU'U
  have hred1 : reduced0 P1 =
      ((26 : ℂ) / 2) • (1 : Matrix Bool Bool ℂ) +
      ((x : ℂ) / 2) • pauli1 1 + ((y : ℂ) / 2) • pauli1 2 + ((z : ℂ) / 2) • pauli1 3 := by
    have htr0 : (reduced0 P1).trace = 26 := by
      have h := reduced0_trace_pauli1 P1 0
      have hpm0 : pauliMat (Fin.cons (0 : Fin 4) (0 : PauliStr 6)) = 1 := by
        have : Fin.cons (0 : Fin 4) (0 : PauliStr 6) = (0 : PauliStr 7) := by
          funext q; refine Fin.cases rfl (fun _ => rfl) q
        rw [this]; exact pauliMat_zero
      rw [pauli1_zero, Matrix.mul_one, hpm0, Matrix.mul_one, hP1.trace_eq] at h
      exact h
    have hM := pauli1_basis_traceless (reduced0 P1 - ((26 : ℂ) / 2) • 1)
      (by rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr0]
          simp [Matrix.trace, Fintype.sum_bool])
    have htp : ∀ p : Fin 3, ((reduced0 P1 - ((26 : ℂ) / 2) • 1) * pauli1 p.succ).trace =
        (pauliCoeff P1 (weight1Pauli 0 p) : ℂ) := by
      intro p
      have h0 : (pauli1 p.succ).trace = 0 := by rw [pauli1_trace]; simp
      rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, h0, mul_zero, sub_zero, reduced0_trace_pauli1]
      have hw : Fin.cons p.succ (0 : PauliStr 6) = weight1Pauli 0 p := by
        funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
      rw [hw]
      exact trace_mul_pauliMat_eq_coe hP1.hermitian _
    have htp1 : ((reduced0 P1 - ((26 : ℂ) / 2) • 1) * pauli1 1).trace = (x : ℂ) := htp 0
    have htp2 : ((reduced0 P1 - ((26 : ℂ) / 2) • 1) * pauli1 2).trace = (y : ℂ) := htp 1
    have htp3 : ((reduced0 P1 - ((26 : ℂ) / 2) • 1) * pauli1 3).trace = (z : ℂ) := htp 2
    rw [htp1, htp2, htp3] at hM
    calc reduced0 P1 = ((26 : ℂ) / 2) • 1 + (reduced0 P1 - ((26 : ℂ) / 2) • 1) := by abel
      _ = _ := by rw [hM]; abel
  have hred2 : reduced0 P2 = ((26 : ℂ) / 2) • 1 +
      (((Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ) / 2) • pauli1 3 := by
    rw [reduced0_conj_localU0, hred1]
    have hlin : U * (((26 : ℂ) / 2) • 1 + ((x : ℂ) / 2) • pauli1 1 +
          ((y : ℂ) / 2) • pauli1 2 + ((z : ℂ) / 2) • pauli1 3) * Uᴴ =
        ((26 : ℂ) / 2) • (U * Uᴴ) +
        ((1 / 2 : ℂ) • (U * ((x : ℂ) • pauli1 1 + (y : ℂ) • pauli1 2 + (z : ℂ) • pauli1 3) * Uᴴ)) := by
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      ext a b; simp; ring
    rw [hlin, hUU, alignBlochU_conj, smul_smul]
    congr 2; ring
  have hcoeff0 : ∀ p : Fin 3, (pauliCoeff P2 (weight1Pauli 0 p) : ℂ) =
      (reduced0 P2 * pauli1 p.succ).trace := by
    intro p
    have hw : Fin.cons p.succ (0 : PauliStr 6) = weight1Pauli 0 p := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
    rw [reduced0_trace_pauli1, hw]
    exact (trace_mul_pauliMat_eq_coe hP2.hermitian _).symm
  have hc0_x : pauliCoeff P2 (weight1Pauli 0 0) = 0 := by
    have h := hcoeff0 0
    change (pauliCoeff P2 (weight1Pauli 0 0) : ℂ) = (reduced0 P2 * pauli1 1).trace at h
    rw [hred2, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, pauli1_trace, pauli1_trace_mul] at h
    simp at h; exact h
  have hc0_y : pauliCoeff P2 (weight1Pauli 0 1) = 0 := by
    have h := hcoeff0 1
    change (pauliCoeff P2 (weight1Pauli 0 1) : ℂ) = (reduced0 P2 * pauli1 2).trace at h
    rw [hred2, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, pauli1_trace, pauli1_trace_mul] at h
    simp at h; exact h
  have hc0_z : pauliCoeff P2 (weight1Pauli 0 2) = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
    have h := hcoeff0 2
    change (pauliCoeff P2 (weight1Pauli 0 2) : ℂ) = (reduced0 P2 * pauli1 3).trace at h
    rw [hred2, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, pauli1_trace, pauli1_trace_mul] at h
    simp only [Fin.isValue, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, smul_eq_mul, mul_zero,
      zero_add] at h
    have h' : (pauliCoeff P2 (weight1Pauli 0 2) : ℂ) = ((Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ) := by
      rw [h]; ring
    exact_mod_cast h'
  have hr1_eq : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) / 26 = Real.sqrt (blochNormSq P 26 j1) := by
    have hbn : blochNormSq P 26 j1 = (x ^ 2 + y ^ 2 + z ^ 2) / 26 ^ 2 := by
      have h1 := blochNormSq_perm P 26 σ 0
      rw [hσ_j1] at h1
      rw [← h1]
      unfold blochNormSq
      rw [Fin.sum_univ_three]
      simp only [x, y, z]; norm_num; ring
    rw [hbn, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26)]
  refine ⟨P2, ⟨hP2, hc0_x, hc0_y, ?_, ?_, ?_, ?_⟩⟩
  · rw [hc0_z, hr1_eq]; exact hr1_lo
  · rw [hc0_z, hr1_eq]; exact hr1_hi
  · have hb1 : blochNormSq P2 26 1 = blochNormSq P 26 j2 := by
      have h1 := blochNormSq_localU0_succ P1 26 hU'U 0
      have h2 := blochNormSq_perm P 26 σ 1
      rw [hσ_j2] at h2
      exact h1.trans h2
    rw [hb1]; exact hr2_lo
  · intro j hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have hbi : blochNormSq P2 26 i.succ = blochNormSq P 26 (σ.symm i.succ) :=
      (blochNormSq_localU0_succ P1 26 hU'U i).trans (blochNormSq_perm P 26 σ i.succ)
    have hne : σ.symm i.succ ≠ j1 := by
      intro heq
      have := congr_arg σ heq
      rw [Equiv.apply_symm_apply] at this
      have h0 : σ j1 = 0 := by rw [← hσ_j1, Equiv.apply_symm_apply]
      rw [h0] at this
      exact Fin.succ_ne_zero i this
    rw [hbi]; exact hrest (σ.symm i.succ) hne

/-! ### Part 4: Exact Block Decomposition Along Qubit 0 (`Y₀, Y₁, T₁, S₁, Q̃₁`) -/

/-- `(a, b)`-block of an `(n + 1)`-qubit matrix along qubit `0`. -/
def q0Block {n : ℕ} (a b : Bool) (M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.of fun u v => M (Fin.cons a u) (Fin.cons b v)

/-- Weighted orthogonal operator `Y₀ := 2 P₀₀ = (T₁ + S₁) / 2` on 6 qubits. -/
def Y0 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : Matrix (QubitIdx 6) (QubitIdx 6) ℂ :=
  (2 : ℂ) • q0Block false false P

/-- Weighted orthogonal operator `Y₁ := 2 P₁₁ = (T₁ - S₁) / 2` on 6 qubits. -/
def Y1 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : Matrix (QubitIdx 6) (QubitIdx 6) ℂ :=
  (2 : ℂ) • q0Block true true P

/-- `T₁ := 2 Tr₀(P) = Y₀ + Y₁` on 6 qubits. -/
def T1 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : Matrix (QubitIdx 6) (QubitIdx 6) ℂ :=
  Y0 P + Y1 P

/-- `S₁ := 2 Tr₀(Z₀ P) = Y₀ - Y₁` on 6 qubits. -/
def S1 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : Matrix (QubitIdx 6) (QubitIdx 6) ℂ :=
  Y0 P - Y1 P

/-- Box-constant qubit-1 complement `Q̃₁ := I₆₄ - (1/(1+b)) Y₀ - (1/(1-a)) Y₁`. -/
noncomputable def Qtilde1 (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) :
    Matrix (QubitIdx 6) (QubitIdx 6) ℂ :=
  (1 : Matrix (QubitIdx 6) (QubitIdx 6) ℂ)
    - ((((1 + (bx.b : ℝ) / 3200)⁻¹ : ℝ) : ℂ)) • Y0 P
    - ((((1 - (bx.a : ℝ) / 3200)⁻¹ : ℝ) : ℂ)) • Y1 P

lemma q0Block_mul {n : ℕ} (a b : Bool) (A B : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    q0Block a b (A * B) = q0Block a false A * q0Block false b B + q0Block a true A * q0Block true b B := by
  ext u v
  simp only [q0Block, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

lemma q0Block_conjTranspose {n : ℕ} (a b : Bool) (A : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    (q0Block a b A)ᴴ = q0Block b a Aᴴ := by
  ext u v; simp [q0Block, Matrix.conjTranspose_apply]

lemma T1_eq_scaledPartialTrace (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) :
    T1 P = scaledPartialTrace 0 P := by
  ext u v
  simp only [T1, Y0, Y1, q0Block, scaledPartialTrace, partialTrace, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fintype.sum_bool]
  have hcons : ∀ (b : Bool) (w : QubitIdx 6), Fin.insertNth (α := fun _ => Bool) 0 b w = Fin.cons b w := fun b w => by
    funext q; refine Fin.cases ?_ ?_ q <;> simp
  simp only [hcons]; ring

lemma pauliCoeff_T1 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (s : PauliStr 6) :
    pauliCoeff (T1 P) s = 2 * pauliCoeff P (Fin.cons 0 s) := by
  rw [T1_eq_scaledPartialTrace]
  have hins : Fin.insertNth (α := fun _ => Fin 4) 0 (0 : Fin 4) s = Fin.cons 0 s := by
    funext q; refine Fin.cases ?_ ?_ q <;> simp
  rw [← hins]
  exact pauliCoeff_scaledPartialTrace 0 P s

lemma pauliCoeff_S1 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (s : PauliStr 6) :
    pauliCoeff (S1 P) s = 2 * pauliCoeff P (Fin.cons 3 s) := by
  unfold pauliCoeff
  have htr : (S1 P * pauliMat s).trace = 2 * (P * pauliMat (Fin.cons 3 s)).trace := by
    have h1 : (P * pauliMat (Fin.cons 3 s)).trace =
        (q0Block false false P * pauliMat s).trace - (q0Block true true P * pauliMat s).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, q0Block, Matrix.of_apply]
      rw [← Equiv.sum_comp (qubitSplitEquiv 6)]
      simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ b : Bool, (∑ u : QubitIdx 6, ∑ x : QubitIdx 7,
          P (Fin.cons b u) x * pauliMat (Fin.cons 3 s) x (Fin.cons b u)) =
          (if b = false then (1 : ℂ) else -1) * ∑ u : QubitIdx 6, ∑ v : QubitIdx 6,
            P (Fin.cons b u) (Fin.cons b v) * pauliMat s v u := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Equiv.sum_comp (qubitSplitEquiv 6)]
        simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool,
          pauliMat_cons, kron0, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
        cases b <;> simp [pauli1, Finset.mul_sum]
      rw [hterm false, hterm true]; simp; ring
    rw [h1]
    simp only [S1, Y0, Y1, sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [htr]; simp

lemma q0Block_P_head_P {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (p : Fin 4) (a b : Bool) :
    q0Block a b (P * pauliMat (Fin.cons p 0) * P) =
      ∑ c : Bool, ∑ d : Bool, pauli1 p c d • (q0Block a c P * q0Block d b P) := by
  ext u v
  simp only [q0Block, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  have hinner : ∀ (d : Bool) (w : QubitIdx n),
      (∑ x : QubitIdx (n + 1), P (Fin.cons a u) x * pauliMat (Fin.cons p 0) x (Fin.cons d w)) =
      ∑ c : Bool, pauli1 p c d * P (Fin.cons a u) (Fin.cons c w) := by
    intro d w
    rw [← Equiv.sum_comp (qubitSplitEquiv n)]
    simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    have htail : ∀ (b : Bool) (u : QubitIdx n), (fun i : Fin n => Fin.cons (α := fun _ => Bool) b u i.succ) = u :=
      fun _ _ => by funext i; rfl
    rw [Finset.sum_eq_single w]
    · have hp : pauliMat (Fin.cons p (0 : PauliStr n)) (Fin.cons c w) (Fin.cons d w) = pauli1 p c d := by
        rw [pauliMat_cons, pauliMat_zero]
        change pauli1 p (Fin.cons (α := fun _ => Bool) c w 0) (Fin.cons (α := fun _ => Bool) d w 0) *
          (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ)
            (fun i => Fin.cons (α := fun _ => Bool) c w i.succ)
            (fun i => Fin.cons (α := fun _ => Bool) d w i.succ) = _
        rw [Fin.cons_zero, Fin.cons_zero, htail, htail, Matrix.one_apply_eq, mul_one]
      rw [hp]; ring
    · intro z _ hz
      have hp0 : pauliMat (Fin.cons p (0 : PauliStr n)) (Fin.cons c z) (Fin.cons d w) = 0 := by
        rw [pauliMat_cons, pauliMat_zero]
        change pauli1 p (Fin.cons (α := fun _ => Bool) c z 0) (Fin.cons (α := fun _ => Bool) d w 0) *
          (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ)
            (fun i => Fin.cons (α := fun _ => Bool) c z i.succ)
            (fun i => Fin.cons (α := fun _ => Bool) d w i.succ) = 0
        rw [htail, htail, Matrix.one_apply_ne hz, mul_zero]
      rw [hp0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.sum_mul]
  calc ∑ d : Bool, ∑ w : QubitIdx n, ∑ c : Bool,
        pauli1 p c d * P (Fin.cons a u) (Fin.cons c w) * P (Fin.cons d w) (Fin.cons b v)
      = ∑ c : Bool, ∑ d : Bool, ∑ w : QubitIdx n,
        pauli1 p c d * (P (Fin.cons a u) (Fin.cons c w) * P (Fin.cons d w) (Fin.cons b v)) := by
          trans (∑ d : Bool, ∑ c : Bool, ∑ w : QubitIdx n,
            pauli1 p c d * (P (Fin.cons a u) (Fin.cons c w) * P (Fin.cons d w) (Fin.cons b v)))
          · refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => by ring
          · rw [Finset.sum_comm]
    _ = ∑ c : Bool, ∑ d : Bool, pauli1 p c d *
          ∑ w : QubitIdx n, P (Fin.cons a u) (Fin.cons c w) * P (Fin.cons d w) (Fin.cons b v) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]

section AlignedBlocks

variable {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}

lemma aligned_kl_head (hA : AlignedCodeInBox bx P) :
    P * pauliMat (Fin.cons 1 0) * P = 0 ∧
    P * pauliMat (Fin.cons 2 0) * P = 0 ∧
    P * pauliMat (Fin.cons 3 0) * P = (((pauliCoeff P (weight1Pauli 0 2) / 26 : ℝ) : ℂ)) • P := by
  have hkl : ∀ p : Fin 3, P * pauliMat (Fin.cons p.succ 0) * P =
      (((pauliCoeff P (weight1Pauli 0 p) / 26 : ℝ) : ℂ)) • P := by
    intro p
    have hw : Fin.cons p.succ (0 : PauliStr 6) = weight1Pauli 0 p := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
    rw [hw]
    obtain ⟨c, hc⟩ := hA.code.kl (weight1Pauli 0 p) (pauliWeight_weight1Pauli 0 p)
    have htr : c * 26 = (pauliCoeff P (weight1Pauli 0 p) : ℂ) := by
      have h1 := congr_arg Matrix.trace hc
      rw [Matrix.trace_smul, smul_eq_mul, hA.code.trace_eq, Matrix.trace_mul_cycle,
        hA.code.idempotent, trace_mul_pauliMat_eq_coe hA.code.hermitian] at h1
      exact h1.symm
    have hc_eq : c = (((pauliCoeff P (weight1Pauli 0 p) / 26 : ℝ) : ℂ)) := by
      push_cast
      have h26 : (26 : ℂ) ≠ 0 := by norm_num
      exact eq_div_of_mul_eq h26 htr
    rwa [← hc_eq]
  refine ⟨?_, ?_, hkl 2⟩
  · have h := hkl 0; rw [hA.c0_x] at h; simpa using h
  · have h := hkl 1; rw [hA.c0_y] at h; simpa using h

lemma Y0_herm (hA : AlignedCodeInBox bx P) : (Y0 P).IsHermitian := by
  rw [Matrix.IsHermitian, Y0, Matrix.conjTranspose_smul, q0Block_conjTranspose, hA.code.hermitian.eq]
  simp

lemma Y1_herm (hA : AlignedCodeInBox bx P) : (Y1 P).IsHermitian := by
  rw [Matrix.IsHermitian, Y1, Matrix.conjTranspose_smul, q0Block_conjTranspose, hA.code.hermitian.eq]
  simp

lemma Y0_mul_Y1 (hA : AlignedCodeInBox bx P) : Y0 P * Y1 P = 0 := by
  obtain ⟨hX, hY, _⟩ := aligned_kl_head hA
  have hX01 := congr_arg (q0Block false true) hX
  have hY01 := congr_arg (q0Block false true) hY
  rw [q0Block_P_head_P] at hX01 hY01
  have hq0 : q0Block false true (0 : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) = 0 := by ext u v; rfl
  rw [hq0] at hX01 hY01
  simp only [Fintype.sum_bool, pauli1, Matrix.of_apply, zero_smul, zero_add, add_zero] at hX01 hY01
  have h1 : q0Block false false P * q0Block true true P + q0Block false true P * q0Block false true P = 0 := by
    simpa [add_comm] using hX01
  have h2 : (-Complex.I) • (q0Block false false P * q0Block true true P) +
            Complex.I • (q0Block false true P * q0Block false true P) = 0 := by
    simpa [add_comm] using hY01
  have h3 : Complex.I • (q0Block false false P * q0Block true true P) +
            Complex.I • (q0Block false true P * q0Block false true P) = 0 := by
    rw [← smul_add, h1, smul_zero]
  have h4 : (2 * Complex.I) • (q0Block false false P * q0Block true true P) = 0 := by
    ext u v
    have h3' := congr_fun (congr_fun h3 u) v
    have h2' := congr_fun (congr_fun h2 u) v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h3' h2' ⊢
    linear_combination h3' - h2'
  have h0011 : q0Block false false P * q0Block true true P = 0 := by
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact (smul_eq_zero.mp h4).resolve_left h2i
  simp [Y0, Y1, h0011]

lemma Y1_mul_Y0 (hA : AlignedCodeInBox bx P) : Y1 P * Y0 P = 0 := by
  have h := congr_arg Matrix.conjTranspose (Y0_mul_Y1 hA)
  rw [Matrix.conjTranspose_mul, (Y0_herm hA).eq, (Y1_herm hA).eq, Matrix.conjTranspose_zero] at h
  exact h

lemma Y0_sq (hA : AlignedCodeInBox bx P) :
    Y0 P * Y0 P = (((1 + pauliCoeff P (weight1Pauli 0 2) / 26 : ℝ) : ℂ)) • Y0 P := by
  obtain ⟨_, _, hZ⟩ := aligned_kl_head hA
  set r1 : ℝ := pauliCoeff P (weight1Pauli 0 2) / 26
  have hI00 : q0Block false false P * q0Block false false P +
              q0Block false true P * q0Block true false P = q0Block false false P := by
    have h := congr_arg (q0Block false false) hA.code.idempotent
    rwa [q0Block_mul] at h
  have hZ00 : q0Block false false P * q0Block false false P -
              q0Block false true P * q0Block true false P = (r1 : ℂ) • q0Block false false P := by
    have h := congr_arg (q0Block false false) hZ
    rw [q0Block_P_head_P] at h
    have hqs : q0Block false false ((r1 : ℂ) • P) = (r1 : ℂ) • q0Block false false P := by ext u v; rfl
    rw [hqs] at h
    simp only [Fintype.sum_bool, pauli1, Matrix.of_apply, one_smul, zero_smul, neg_smul,
      add_zero, zero_add] at h
    rw [sub_eq_add_neg, add_comm]; exact h
  have hsum : (2 : ℂ) • (q0Block false false P * q0Block false false P) =
      (((1 + r1 : ℝ) : ℂ)) • q0Block false false P := by
    ext u v
    have h1 := congr_fun (congr_fun hI00 u) v
    have h2 := congr_fun (congr_fun hZ00 u) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    push_cast; linear_combination h1 + h2
  simp only [Y0, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc (2 * 2 : ℂ) • (q0Block false false P * q0Block false false P)
      = (2 : ℂ) • ((2 : ℂ) • (q0Block false false P * q0Block false false P)) := by rw [smul_smul]
    _ = (2 : ℂ) • ((((1 + r1 : ℝ) : ℂ)) • q0Block false false P) := by rw [hsum]
    _ = (((1 + r1 : ℝ) : ℂ) * 2) • q0Block false false P := by rw [smul_smul, mul_comm]

lemma Y1_sq (hA : AlignedCodeInBox bx P) :
    Y1 P * Y1 P = (((1 - pauliCoeff P (weight1Pauli 0 2) / 26 : ℝ) : ℂ)) • Y1 P := by
  obtain ⟨_, _, hZ⟩ := aligned_kl_head hA
  set r1 : ℝ := pauliCoeff P (weight1Pauli 0 2) / 26
  have hI11 : q0Block true false P * q0Block false true P +
              q0Block true true P * q0Block true true P = q0Block true true P := by
    have h := congr_arg (q0Block true true) hA.code.idempotent
    rwa [q0Block_mul] at h
  have hZ11 : q0Block true false P * q0Block false true P -
              q0Block true true P * q0Block true true P = (r1 : ℂ) • q0Block true true P := by
    have h := congr_arg (q0Block true true) hZ
    rw [q0Block_P_head_P] at h
    have hqs : q0Block true true ((r1 : ℂ) • P) = (r1 : ℂ) • q0Block true true P := by ext u v; rfl
    rw [hqs] at h
    simp only [Fintype.sum_bool, pauli1, Matrix.of_apply, one_smul, zero_smul, neg_smul,
      add_zero, zero_add] at h
    rw [sub_eq_add_neg, add_comm]; exact h
  have hdiff : (2 : ℂ) • (q0Block true true P * q0Block true true P) =
      (((1 - r1 : ℝ) : ℂ)) • q0Block true true P := by
    ext u v
    have h1 := congr_fun (congr_fun hI11 u) v
    have h2 := congr_fun (congr_fun hZ11 u) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    push_cast; linear_combination h1 - h2
  simp only [Y1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc (2 * 2 : ℂ) • (q0Block true true P * q0Block true true P)
      = (2 : ℂ) • ((2 : ℂ) • (q0Block true true P * q0Block true true P)) := by rw [smul_smul]
    _ = (2 : ℂ) • ((((1 - r1 : ℝ) : ℂ)) • q0Block true true P) := by rw [hdiff]
    _ = (((1 - r1 : ℝ) : ℂ) * 2) • q0Block true true P := by rw [smul_smul, mul_comm]

lemma Y0_psd (hA : AlignedCodeInBox bx P) : (Y0 P).PosSemidef := by
  have hsq := Y0_sq hA
  have hlo := hA.r1_lo
  generalize pauliCoeff P (weight1Pauli 0 2) / 26 = r1 at hsq hlo
  have hr1_nn : 0 ≤ r1 := le_trans (by positivity) hlo
  have hpos : (0 : ℝ) < 1 + r1 := by linarith only [hr1_nn]
  exact psd_of_sq_eq_smul (Y0_herm hA) hpos hsq

lemma Y1_psd (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) : (Y1 P).PosSemidef := by
  have hsq := Y1_sq hA
  have hhi := hA.r1_hi
  generalize pauliCoeff P (weight1Pauli 0 2) / 26 = r1 at hsq hhi
  have hbR : (bx.b : ℝ) / 3200 ≤ 1 / 3 := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    linarith only [h1]
  have hpos : (0 : ℝ) < 1 - r1 := by linarith only [hbR, hhi]
  exact psd_of_sq_eq_smul (Y1_herm hA) hpos hsq

lemma T1_trace (hA : AlignedCodeInBox bx P) : (T1 P).trace = (52 : ℂ) := by
  rw [T1_eq_scaledPartialTrace, scaledPartialTrace, Matrix.trace_smul, smul_eq_mul,
    partialTrace_trace, hA.code.trace_eq]
  norm_num

lemma S1_trace (hA : AlignedCodeInBox bx P) :
    (S1 P).trace = (2 * pauliCoeff P (weight1Pauli 0 2) : ℂ) := by
  have hh : (S1 P).IsHermitian := (Y0_herm hA).sub (Y1_herm hA)
  have h1 := trace_mul_pauliMat_eq_coe hh 0
  rw [pauliMat_zero, Matrix.mul_one, pauliCoeff_S1] at h1
  have hw : Fin.cons (3 : Fin 4) (0 : PauliStr 6) = weight1Pauli 0 2 := by
    funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
  rw [hw] at h1
  simpa using h1

lemma Y0_trace (hA : AlignedCodeInBox bx P) :
    (Y0 P).trace = (((1 + pauliCoeff P (weight1Pauli 0 2) / 26) * 26 : ℝ) : ℂ) := by
  have hsum : (Y0 P).trace + (Y1 P).trace = 52 := by simpa [T1, Matrix.trace_add] using T1_trace hA
  have hdiff : (Y0 P).trace - (Y1 P).trace = 2 * (pauliCoeff P (weight1Pauli 0 2) : ℂ) := by
    simpa [S1, Matrix.trace_sub] using S1_trace hA
  push_cast; linear_combination (hsum + hdiff) / 2

lemma Y1_trace (hA : AlignedCodeInBox bx P) :
    (Y1 P).trace = (((1 - pauliCoeff P (weight1Pauli 0 2) / 26) * 26 : ℝ) : ℂ) := by
  have hsum : (Y0 P).trace + (Y1 P).trace = 52 := by simpa [T1, Matrix.trace_add] using T1_trace hA
  have hY0 := Y0_trace hA
  push_cast at hY0 ⊢
  linear_combination hsum - hY0

/-- **Qubit-1 Box Complement Positivity**:
`Q̃₁ = I₆₄ - (1/(1+b)) Y₀ - (1/(1-a)) Y₁ ⪰ 0` whenever `a ≤ r₁ ≤ b ≤ 1/3`! -/
theorem Qtilde1_psd (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) :
    (Qtilde1 bx P).PosSemidef := by
  have hY0sq := Y0_sq hA
  have hY1sq := Y1_sq hA
  have hY0h := Y0_herm hA
  have hY1h := Y1_herm hA
  have h01 := Y0_mul_Y1 hA
  have h10 := Y1_mul_Y0 hA
  have hr1_lo := hA.r1_lo
  have hr1_hi := hA.r1_hi
  generalize pauliCoeff P (weight1Pauli 0 2) / 26 = r1 at hY0sq hY1sq hr1_lo hr1_hi
  set aR : ℝ := (bx.a : ℝ) / 3200
  set bR : ℝ := (bx.b : ℝ) / 3200
  have hb_le : bR ≤ 1 / 3 := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    dsimp [bR]; linarith only [h1]
  have ha_nn : 0 ≤ aR := by positivity
  have hp0_pos : (0 : ℝ) < 1 + r1 := by linarith only [ha_nn, hr1_lo]
  have hp1_pos : (0 : ℝ) < 1 - r1 := by linarith only [hb_le, hr1_hi]
  have hb_pos : (0 : ℝ) < 1 + bR := by linarith only [ha_nn, hr1_lo, hr1_hi]
  have ha_pos : (0 : ℝ) < 1 - aR := by linarith only [hb_le, hr1_lo, hr1_hi]
  let P10 := (((1 + r1)⁻¹ : ℝ) : ℂ) • Y0 P
  let P11 := (((1 - r1)⁻¹ : ℝ) : ℂ) • Y1 P
  have hP10_h : P10.IsHermitian := by
    rw [Matrix.IsHermitian]; simp only [P10, Matrix.conjTranspose_smul, hY0h.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hP11_h : P11.IsHermitian := by
    rw [Matrix.IsHermitian]; simp only [P11, Matrix.conjTranspose_smul, hY1h.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hP10_sq : P10 * P10 = P10 := by
    simp only [P10, Matrix.smul_mul, Matrix.mul_smul, hY0sq, smul_smul]
    congr 1; push_cast; field_simp [ne_of_gt hp0_pos]
  have hP11_sq : P11 * P11 = P11 := by
    simp only [P11, Matrix.smul_mul, Matrix.mul_smul, hY1sq, smul_smul]
    congr 1; push_cast; field_simp [ne_of_gt hp1_pos]
  have hP10_11 : P10 * P11 = 0 := by simp [P10, P11, h01]
  have hP11_10 : P11 * P10 = 0 := by simp [P10, P11, h10]
  have hα0 : 0 ≤ 1 - (1 + r1) / (1 + bR) := by rw [sub_nonneg, div_le_one hb_pos]; linarith only [hr1_hi]
  have hα1 : 0 ≤ 1 - (1 - r1) / (1 - aR) := by rw [sub_nonneg, div_le_one ha_pos]; linarith only [hr1_lo]
  have hdecomp : Qtilde1 bx P =
      (1 : Matrix (QubitIdx 6) (QubitIdx 6) ℂ) - P10 - P11 +
        (((1 - (1 + r1) / (1 + bR) : ℝ) : ℂ)) • P10 +
        (((1 - (1 - r1) / (1 - aR) : ℝ) : ℂ)) • P11 := by
    simp only [Qtilde1, P10, P11, smul_smul]
    have hc0 : (((1 - (1 + r1) / (1 + bR) : ℝ) : ℂ)) * (((1 + r1)⁻¹ : ℝ) : ℂ) - (((1 + r1)⁻¹ : ℝ) : ℂ) =
        -((((1 + bR)⁻¹ : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg]
      congr 1; field_simp [ne_of_gt hp0_pos, ne_of_gt hb_pos]; ring
    have hc1 : (((1 - (1 - r1) / (1 - aR) : ℝ) : ℂ)) * (((1 - r1)⁻¹ : ℝ) : ℂ) - (((1 - r1)⁻¹ : ℝ) : ℂ) =
        -((((1 - aR)⁻¹ : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg]
      congr 1; field_simp [ne_of_gt hp1_pos, ne_of_gt ha_pos]; ring
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 := congr_arg (· * (Y0 P u v)) hc0
    have h1 := congr_arg (· * (Y1 P u v)) hc1
    linear_combination -h0 - h1
  rw [hdecomp]
  exact psd_of_orth_proj_comb hP10_h hP11_h hP10_sq hP11_sq hP10_11 hP11_10 hα0 hα1

lemma T1_sq_trace (hA : AlignedCodeInBox bx P) :
    (T1 P * T1 P).trace = (((52 * (1 + (pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2) : ℝ) : ℂ)) := by
  have hT2 : T1 P * T1 P =
      (((1 + pauliCoeff P (weight1Pauli 0 2) / 26 : ℝ) : ℂ)) • Y0 P +
      (((1 - pauliCoeff P (weight1Pauli 0 2) / 26 : ℝ) : ℂ)) • Y1 P := by
    simp only [T1, add_mul, mul_add, Y0_mul_Y1 hA, Y1_mul_Y0 hA, Y0_sq hA, Y1_sq hA, add_zero, zero_add]
  rw [hT2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Y0_trace hA, Y1_trace hA]
  push_cast; ring

lemma T1_cube_trace (hA : AlignedCodeInBox bx P) :
    (T1 P * T1 P * T1 P).trace = (((52 * (1 + 3 * (pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2) : ℝ) : ℂ)) := by
  have hT2 : T1 P * T1 P =
      (((1 + pauliCoeff P (weight1Pauli 0 2) / 26 : ℝ) : ℂ)) • Y0 P +
      (((1 - pauliCoeff P (weight1Pauli 0 2) / 26 : ℝ) : ℂ)) • Y1 P := by
    simp only [T1, add_mul, mul_add, Y0_mul_Y1 hA, Y1_mul_Y0 hA, Y0_sq hA, Y1_sq hA, add_zero, zero_add]
  have hT3 : T1 P * T1 P * T1 P =
      ((((1 + pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2 : ℝ) : ℂ)) • Y0 P +
      ((((1 - pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2 : ℝ) : ℂ)) • Y1 P := by
    rw [hT2]
    simp only [T1, add_mul, mul_add, Matrix.smul_mul, Y0_mul_Y1 hA, Y1_mul_Y0 hA, Y0_sq hA, Y1_sq hA,
      smul_zero, add_zero, zero_add, smul_smul]
    push_cast; simp only [sq]
  rw [hT3, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Y0_trace hA, Y1_trace hA]
  push_cast; ring

end AlignedBlocks

end OqpA49
