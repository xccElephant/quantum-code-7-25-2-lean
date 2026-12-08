import OqpA49.ThreeCopyMoments

/-!
# Terwilliger Kernel `Γ(A, B)`, `G_n`-Symmetrization, and Orbit Evaluation

Establishes from first principles:
* For any Hermitian `A` and Hermitian PSD `B` on `n` qubits, the `4^n × 4^n` real kernel
  `gammaMat A B x y := Re(c_x(A) c_y(A) Tr(E_x E_y B))` is positive semidefinite;
* Symmetrizing over the finite symmetry group `G_n = S_n × (Fin n → S_3)` preserves PSD and
  replaces `gammaMat A B x y` by its exact orbit average over `{ (x', y') | pairTuple x' y' = t }`;
* Exact orbit cardinality `|pairOrbit n t| = multinom5 t * 3^(n1 + n2 + n3) * 6^n4`;
* Exact moment evaluations:
  - `n = 7`, `A = B = P`: `gammaAvg P P x y` in terms of `canonMoment7 P (toC7 t)`,
  - `n = 6`, `A = T_j`, `B = R_j(α)` averaged over `j : Fin 7`: `gammaAvg6R P α x y` in terms of
    `canonMoment7 P (toC7 (m0 + 1, m1, m2, m3, m4))`.
-/

namespace OqpA49

open scoped Matrix BigOperators ComplexOrder

/-! ### Part 1: Positive semidefiniteness of `Γ(A, B)` -/

/-- Real part of the Terwilliger matrix `Γ^{(A, A, B)}_{x, y} = c_x(A) c_y(A) Tr(E_x E_y B)`. -/
noncomputable def gammaMat {n : ℕ} (A B : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (x y : PauliStr n) : ℝ :=
  ((pauliCoeff A x : ℂ) * (pauliCoeff A y : ℂ) * (pauliMat x * pauliMat y * B).trace).re

/-- Exact formula for `gammaMat A B x y` in terms of `pauliCoeff` and `pairEps`. -/
lemma gammaMat_eq {n : ℕ} {A B : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hB : B.IsHermitian) (x y : PauliStr n) :
    gammaMat A B x y =
      if (pairTuple x y).2.2.2.2 % 2 = 0 then
        ((-1 : ℝ) ^ ((pairTuple x y).2.2.2.2 / 2)) * (pairEps x y : ℝ) *
          pauliCoeff A x * pauliCoeff A y * pauliCoeff B (pauliXor x y)
      else 0 := by
  unfold gammaMat
  have htr : (pauliMat x * pauliMat y * B).trace =
      pauliPhase x y * (pauliCoeff B (pauliXor x y) : ℂ) := by
    rw [pauliMat_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
      trace_mul_pauliMat_eq_coe hB]
  rw [htr, pauliPhase_eq_pow_I]
  have hcnt : pairTypeCount 4 x y = (pairTuple x y).2.2.2.2 := rfl
  rw [hcnt]
  set m := (pairTuple x y).2.2.2.2
  set r : ℝ := (pairEps x y : ℝ) * pauliCoeff A x * pauliCoeff A y * pauliCoeff B (pauliXor x y)
  have hreal : ((pauliCoeff A x : ℂ) * (pauliCoeff A y : ℂ) *
      (Complex.I ^ m * (pairEps x y : ℂ) * (pauliCoeff B (pauliXor x y) : ℂ))) =
      Complex.I ^ m * (r : ℂ) := by
    simp only [r]; push_cast; ring
  rw [hreal]
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte]
    have hI : Complex.I ^ m = (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by
      have hm2 : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm2]
      rw [pow_mul, Complex.I_sq]; push_cast; rfl
    rw [hI, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [r]; ring
  · simp only [hm, ↓reduceIte]
    have hm2 : m = 2 * (m / 2) + 1 := by omega
    have hI : Complex.I ^ m = Complex.I * (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hm2]
      rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; ring
    rw [hI, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re]
    simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, neg_eq_zero]
    exact Complex.ofReal_im _

/-- **Core PSD Lemma**: for any `A` and any Hermitian PSD `B`, `gammaMat A B` is PSD on `PauliStr n → ℝ`. -/
theorem gammaMat_psd {n : ℕ} (A : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {B : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hB : B.PosSemidef)
    (v : PauliStr n → ℝ) :
    0 ≤ ∑ x : PauliStr n, ∑ y : PauliStr n, v x * gammaMat A B x y * v y := by
  let X : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
    ∑ y : PauliStr n, ((v y * pauliCoeff A y : ℝ) : ℂ) • pauliMat y
  have hXh : Xᴴ = X := by
    simp only [X, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(pauliMat_hermitian y).eq]; simp
  have hXBX : (X * B * Xᴴ).PosSemidef := hB.mul_mul_conjTranspose_same X
  have htr_nonneg : 0 ≤ (X * B * Xᴴ).trace.re := by
    simpa using trace_mul_nonneg_of_posSemidef hXBX Matrix.PosSemidef.one
  have hquad : (X * B * Xᴴ).trace =
      ∑ x : PauliStr n, ∑ y : PauliStr n,
        (v x : ℂ) * ((pauliCoeff A x : ℂ) * (pauliCoeff A y : ℂ) *
          (pauliMat x * pauliMat y * B).trace) * (v y : ℂ) := by
    calc (X * B * Xᴴ).trace
        = (Xᴴ * (X * B)).trace := Matrix.trace_mul_comm _ _
      _ = (X * X * B).trace := by rw [hXh, Matrix.mul_assoc]
      _ = (∑ x : PauliStr n, ∑ y : PauliStr n,
            (((v x * pauliCoeff A x : ℝ) : ℂ) * ((v y * pauliCoeff A y : ℝ) : ℂ)) •
              (pauliMat x * pauliMat y * B)).trace := by
            congr 1
            have hXX : X * X = ∑ x : PauliStr n, ∑ y : PauliStr n,
                (((v x * pauliCoeff A x : ℝ) : ℂ) * ((v y * pauliCoeff A y : ℝ) : ℂ)) •
                  (pauliMat x * pauliMat y) := by
              simp only [X]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            rw [hXX, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => Matrix.smul_mul _ _ _
      _ = ∑ x : PauliStr n, ∑ y : PauliStr n,
            (v x : ℂ) * ((pauliCoeff A x : ℂ) * (pauliCoeff A y : ℂ) *
              (pauliMat x * pauliMat y * B).trace) * (v y : ℂ) := by
            simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            push_cast; ring
  have hre := congr_arg Complex.re hquad
  simp only [Complex.re_sum] at hre
  have hterm : ∀ x y : PauliStr n,
      ((v x : ℂ) * ((pauliCoeff A x : ℂ) * (pauliCoeff A y : ℂ) *
        (pauliMat x * pauliMat y * B).trace) * (v y : ℂ)).re =
      v x * gammaMat A B x y * v y := by
    intro x y
    unfold gammaMat
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
  simp_rw [hterm] at hre
  linarith

/-! ### Part 2: Finite symmetry group `G_n = S_n × (Fin n → S_3)` and orbit averaging -/

/-- Symmetry group `G_n` permuting qubits and permuting `{X, Y, Z}` independently at each qubit. -/
abbrev SymG (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 3))

/-- Action of `σ ∈ S_3` on `Fin 4` fixing `0` and permuting `{1, 2, 3}`. -/
def act1 (σ : Equiv.Perm (Fin 3)) (p : Fin 4) : Fin 4 :=
  if h : p = 0 then 0 else (σ ⟨p.1 - 1, by omega⟩).succ

lemma act1_zero (σ : Equiv.Perm (Fin 3)) : act1 σ 0 = 0 := by simp [act1]

lemma act1_inv_act1 (σ : Equiv.Perm (Fin 3)) (p : Fin 4) : act1 σ.symm (act1 σ p) = p := by
  fin_cases p <;> simp [act1]

lemma act1_act1_inv (σ : Equiv.Perm (Fin 3)) (p : Fin 4) : act1 σ (act1 σ.symm p) = p := by
  simpa using act1_inv_act1 σ.symm p

lemma pairType1_act1 (σ : Equiv.Perm (Fin 3)) (a b : Fin 4) :
    pairType1 (act1 σ a) (act1 σ b) = pairType1 a b := by
  have hbij : Function.Injective (act1 σ) := fun x y h => by
    have := congr_arg (act1 σ.symm) h
    simpa [act1_inv_act1] using this
  have hz : ∀ x, act1 σ x = 0 ↔ x = 0 :=
    fun x => ⟨fun h => hbij (h.trans (act1_zero σ).symm), fun h => h ▸ act1_zero σ⟩
  simp only [pairType1, hz, hbij.eq_iff]

/-- Action of `g ∈ SymG n` on `PauliStr n` as an explicit bijection. -/
def actG {n : ℕ} (g : SymG n) : PauliStr n ≃ PauliStr n where
  toFun s := fun q => act1 (g.2 q) (s (g.1 q))
  invFun s := fun q => act1 (g.2 (g.1.symm q)).symm (s (g.1.symm q))
  left_inv s := by funext q; simp [act1_inv_act1]
  right_inv s := by funext q; simp [act1_act1_inv]

lemma pairTuple_actG {n : ℕ} (g : SymG n) (x y : PauliStr n) :
    pairTuple (actG g x) (actG g y) = pairTuple x y := by
  have hprof : pairProfile (actG g x) (actG g y) = pairProfile x y ∘ g.1 := by
    funext q
    simp [pairProfile, actG, pairType1_act1]
  rw [pairTuple, hprof, funCounts_comp_perm]
  rfl

/-- Helper: on a single qubit, any two pairs `(a, b)` and `(a', b')` of the SAME `pairType1`
are related by some `σ ∈ Equiv.Perm (Fin 3)`. -/
lemma exists_perm3_of_pairType1_eq (a b a' b' : Fin 4) (h : pairType1 a b = pairType1 a' b') :
    ∃ σ : Equiv.Perm (Fin 3), act1 σ a = a' ∧ act1 σ b = b' := by
  have hnz : ∀ (u v : Fin 3), ∃ σ : Equiv.Perm (Fin 3), σ u = v :=
    fun u v => ⟨Equiv.swap u v, Equiv.swap_apply_left u v⟩
  have hpair : ∀ (u1 u2 v1 v2 : Fin 3), u1 ≠ u2 → v1 ≠ v2 →
      ∃ σ : Equiv.Perm (Fin 3), σ u1 = v1 ∧ σ u2 = v2 := by
    intro u1 u2 v1 v2 hu hv
    let τ1 := Equiv.swap u1 v1
    have hne : τ1 u2 ≠ v1 := by
      intro heq
      exact hu (τ1.injective (heq.trans (Equiv.swap_apply_left u1 v1).symm)).symm
    let τ2 := Equiv.swap (τ1 u2) v2
    refine ⟨τ1.trans τ2, ?_, ?_⟩
    · simp only [Equiv.trans_apply, τ1, τ2, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hv
    · simp [τ2]
  have to3 : ∀ x : Fin 4, x ≠ 0 → ∃ u : Fin 3, x = u.succ := by
    intro x hx; fin_cases x
    · exact absurd rfl hx
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hsucc : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3), act1 σ u.succ = (σ u).succ := by
    intro σ u; simp [act1, Fin.succ_ne_zero]
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have h0 : a' = 0 ∧ b' = 0 := (pairType1_eq_zero_iff a' b').mp h.symm
      exact ⟨Equiv.refl _, by simp [h0.1, act1], by simp [h0.2, act1]⟩
    · obtain ⟨u, rfl⟩ := to3 b hb
      have ht : pairType1 a' b' = 3 := h.symm.trans (by fin_cases u <;> decide)
      have ha' : a' = 0 := by
        generalize a' = x at ht; generalize b' = y at ht
        fin_cases x <;> fin_cases y <;> first | rfl | exact absurd ht (by decide)
      have hb' : b' ≠ 0 := by
        subst ha'; generalize b' = y at ht; fin_cases y <;> first | exact absurd ht (by decide) | decide
      obtain ⟨v, rfl⟩ := to3 b' hb'
      obtain ⟨σ, hσ⟩ := hnz u v
      exact ⟨σ, by simp [ha', act1], by rw [hsucc, hσ]⟩
  · obtain ⟨u, rfl⟩ := to3 a ha
    by_cases hb : b = 0
    · subst hb
      have ht : pairType1 a' b' = 2 := h.symm.trans (by fin_cases u <;> decide)
      have hb' : b' = 0 := by
        generalize a' = x at ht; generalize b' = y at ht
        fin_cases x <;> fin_cases y <;> first | rfl | exact absurd ht (by decide)
      have ha' : a' ≠ 0 := by
        subst hb'; generalize a' = x at ht; fin_cases x <;> first | exact absurd ht (by decide) | decide
      obtain ⟨v, rfl⟩ := to3 a' ha'
      obtain ⟨σ, hσ⟩ := hnz u v
      exact ⟨σ, by rw [hsucc, hσ], by simp [hb', act1]⟩
    · obtain ⟨u2, rfl⟩ := to3 b hb
      by_cases hu : u = u2
      · subst hu
        have ht : pairType1 a' b' = 1 := h.symm.trans (by fin_cases u <;> decide)
        have ha' : a' ≠ 0 := by
          generalize a' = x at ht; generalize b' = y at ht
          fin_cases x <;> fin_cases y <;> first | exact absurd ht (by decide) | decide
        have hab' : a' = b' := by
          generalize a' = x at ht; generalize b' = y at ht
          fin_cases x <;> fin_cases y <;> first | rfl | exact absurd ht (by decide)
        obtain ⟨v, rfl⟩ := to3 a' ha'
        subst hab'
        obtain ⟨σ, hσ⟩ := hnz u v
        exact ⟨σ, by rw [hsucc, hσ], by rw [hsucc, hσ]⟩
      · have ht : pairType1 a' b' = 4 := h.symm.trans (by
          fin_cases u <;> fin_cases u2 <;> first | exact absurd rfl hu | decide)
        have ha' : a' ≠ 0 := by
          generalize a' = x at ht; generalize b' = y at ht
          fin_cases x <;> fin_cases y <;> first | exact absurd ht (by decide) | decide
        have hb' : b' ≠ 0 := by
          generalize a' = x at ht; generalize b' = y at ht
          fin_cases x <;> fin_cases y <;> first | exact absurd ht (by decide) | decide
        obtain ⟨v1, rfl⟩ := to3 a' ha'
        obtain ⟨v2, rfl⟩ := to3 b' hb'
        have hv : v1 ≠ v2 := by
          intro heq; subst heq
          have : pairType1 v1.succ v1.succ = 1 := by fin_cases v1 <;> decide
          rw [this] at ht; cases ht
        obtain ⟨σ, h1, h2⟩ := hpair u u2 v1 v2 hu hv
        exact ⟨σ, by rw [hsucc, h1], by rw [hsucc, h2]⟩

/-- **Transitivity of `SymG n`**: any two pairs `(x, y)` and `(x', y')` with the same `pairTuple`
are related by some `g ∈ SymG n`. -/
lemma exists_symG_of_pairTuple_eq {n : ℕ} {x y x' y' : PauliStr n}
    (h : pairTuple x y = pairTuple x' y') :
    ∃ g : SymG n, actG g x = x' ∧ actG g y = y' := by
  obtain ⟨π, hπ⟩ := exists_perm_of_funCounts_eq h
  have hsite : ∀ q : Fin n, ∃ σ : Equiv.Perm (Fin 3),
      act1 σ (x (π q)) = x' q ∧ act1 σ (y (π q)) = y' q := by
    intro q
    have hq : pairType1 (x (π q)) (y (π q)) = pairType1 (x' q) (y' q) := congr_fun hπ q
    exact exists_perm3_of_pairType1_eq _ _ _ _ hq
  choose σ hσ using hsite
  exact ⟨(π, σ), funext fun q => (hσ q).1, funext fun q => (hσ q).2⟩

/-- `SymG n`-symmetrized Terwilliger kernel. -/
noncomputable def gammaAvg {n : ℕ} (A B : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (x y : PauliStr n) : ℝ :=
  ((Fintype.card (SymG n) : ℕ) : ℝ)⁻¹ * ∑ g : SymG n, gammaMat A B (actG g x) (actG g y)

/-- Helper: swap nested finite sum `∑ x, ∑ y, ∑ k, F x y k = ∑ k, ∑ x, ∑ y, F x y k`. -/
lemma sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    (∑ x : α, ∑ y : β, ∑ k : γ, F x y k) = ∑ k : γ, ∑ x : α, ∑ y : β, F x y k := by
  calc (∑ x : α, ∑ y : β, ∑ k : γ, F x y k)
      = ∑ x : α, ∑ k : γ, ∑ y : β, F x y k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : γ, ∑ x : α, ∑ y : β, F x y k := Finset.sum_comm

/-- `gammaAvg A B` is positive semidefinite whenever `B` is PSD. -/
theorem gammaAvg_psd {n : ℕ} (A : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {B : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hB : B.PosSemidef)
    (v : PauliStr n → ℝ) :
    0 ≤ ∑ x : PauliStr n, ∑ y : PauliStr n, v x * gammaAvg A B x y * v y := by
  let c : ℝ := ((Fintype.card (SymG n) : ℕ) : ℝ)⁻¹
  have h1 : (∑ x : PauliStr n, ∑ y : PauliStr n, v x * gammaAvg A B x y * v y) =
      ∑ x : PauliStr n, ∑ y : PauliStr n, ∑ g : SymG n,
        c * (v x * gammaMat A B (actG g x) (actG g y) * v y) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold gammaAvg
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => by simp only [c]; ring
  rw [h1, sum_comm3]
  have h2 : (∑ g : SymG n, ∑ x : PauliStr n, ∑ y : PauliStr n,
        c * (v x * gammaMat A B (actG g x) (actG g y) * v y)) =
      c * ∑ g : SymG n, ∑ x : PauliStr n, ∑ y : PauliStr n,
        v ((actG g).symm x) * gammaMat A B x y * v ((actG g).symm y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    trans ∑ x : PauliStr n, c * ∑ y : PauliStr n, v x * gammaMat A B (actG g x) (actG g y) * v y
    · exact Finset.sum_congr rfl fun x _ =>
        (Finset.mul_sum Finset.univ (fun y : PauliStr n => v x * gammaMat A B (actG g x) (actG g y) * v y) c).symm
    · rw [← Finset.mul_sum]
      apply congr_arg (c * ·)
      have hx : (∑ x : PauliStr n, ∑ y : PauliStr n, v x * gammaMat A B (actG g x) (actG g y) * v y) =
          ∑ x : PauliStr n, ∑ y : PauliStr n,
            v ((actG g).symm x) * gammaMat A B (actG g ((actG g).symm x)) (actG g y) * v y :=
        (Equiv.sum_comp (actG g).symm (fun x : PauliStr n =>
          ∑ y : PauliStr n, v x * gammaMat A B (actG g x) (actG g y) * v y)).symm
      rw [hx]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hy : (∑ y : PauliStr n, v ((actG g).symm x) * gammaMat A B (actG g ((actG g).symm x)) (actG g y) * v y) =
          ∑ y : PauliStr n, v ((actG g).symm x) * gammaMat A B (actG g ((actG g).symm x)) (actG g ((actG g).symm y)) * v ((actG g).symm y) :=
        (Equiv.sum_comp (actG g).symm (fun y : PauliStr n =>
          v ((actG g).symm x) * gammaMat A B (actG g ((actG g).symm x)) (actG g y) * v y)).symm
      rw [hy]
      refine Finset.sum_congr rfl fun y _ => by simp
  rw [h2]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => gammaMat_psd A hB _)

/-- Orbit of pairs `(x, y)` with a given `pairTuple t`. -/
def pairOrbit (n : ℕ) (t : Tuple5) : Finset (PauliStr n × PauliStr n) :=
  Finset.univ.filter fun pq => pairTuple pq.1 pq.2 = t

/-- Group composition on `SymG n` matching `actG (mulG g1 g2) s = actG g2 (actG g1 s)`. -/
def mulG {n : ℕ} (g1 g2 : SymG n) : SymG n :=
  (g2.1.trans g1.1, fun q => (g1.2 (g2.1 q)).trans (g2.2 q))

def invG {n : ℕ} (g : SymG n) : SymG n :=
  (g.1.symm, fun q => (g.2 (g.1.symm q)).symm)

lemma act1_trans (σ1 σ2 : Equiv.Perm (Fin 3)) (p : Fin 4) :
    act1 (σ1.trans σ2) p = act1 σ2 (act1 σ1 p) := by
  fin_cases p <;> simp [act1, Fin.succ_ne_zero]

lemma actG_mulG {n : ℕ} (g1 g2 : SymG n) (s : PauliStr n) :
    actG (mulG g1 g2) s = actG g2 (actG g1 s) := by
  funext q
  simp only [actG, mulG, Equiv.coe_fn_mk, Equiv.trans_apply]
  exact act1_trans _ _ _

/-- Left-multiplication bijection on `SymG n`. -/
def leftMulGEquiv {n : ℕ} (g0 : SymG n) : SymG n ≃ SymG n where
  toFun g := mulG g0 g
  invFun g := mulG (invG g0) g
  left_inv g := by
    apply Prod.ext
    · ext q; simp [mulG, invG]
    · funext q; ext a; simp [mulG, invG]
  right_inv g := by
    apply Prod.ext
    · ext q; simp [mulG, invG]
    · funext q; ext a; simp [mulG, invG]

/-- **Orbit-Averaging Formula**: for any `(x0, y0)` with `pairTuple x0 y0 = t`,
`gammaAvg A B x0 y0 = (|pairOrbit n t|)⁻¹ * ∑_{(x, y) ∈ pairOrbit n t} gammaMat A B x y`. -/
theorem gammaAvg_eq_orbitAvg {n : ℕ} (A B : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (x0 y0 : PauliStr n) :
    gammaAvg A B x0 y0 =
      ((pairOrbit n (pairTuple x0 y0)).card : ℝ)⁻¹ *
        ∑ pq ∈ pairOrbit n (pairTuple x0 y0), gammaMat A B pq.1 pq.2 := by
  let orb := pairOrbit n (pairTuple x0 y0)
  have hconst : ∀ pq ∈ orb,
      (∑ g : SymG n, gammaMat A B (actG g pq.1) (actG g pq.2)) =
        ∑ g : SymG n, gammaMat A B (actG g x0) (actG g y0) := by
    intro ⟨x, y⟩ hxy
    have ht : pairTuple x0 y0 = pairTuple x y := (Finset.mem_filter.mp hxy).2.symm
    obtain ⟨g0, hx, hy⟩ := exists_symG_of_pairTuple_eq ht
    rw [← hx, ← hy]
    have hstep : ∀ g : SymG n,
        gammaMat A B (actG g (actG g0 x0)) (actG g (actG g0 y0)) =
          gammaMat A B (actG (mulG g0 g) x0) (actG (mulG g0 g) y0) :=
      fun g => by rw [actG_mulG, actG_mulG]
    simp_rw [hstep]
    exact Equiv.sum_comp (leftMulGEquiv g0) (fun g => gammaMat A B (actG g x0) (actG g y0))
  have hdouble : (orb.card : ℝ) * ∑ g : SymG n, gammaMat A B (actG g x0) (actG g y0) =
      ∑ pq ∈ orb, ∑ g : SymG n, gammaMat A B (actG g pq.1) (actG g pq.2) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_comm] at hdouble
  have hinner : ∀ g : SymG n,
      (∑ pq ∈ orb, gammaMat A B (actG g pq.1) (actG g pq.2)) =
        ∑ pq ∈ orb, gammaMat A B pq.1 pq.2 := by
    intro g
    refine Finset.sum_bij (fun pq _ => (actG g pq.1, actG g pq.2)) ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ h
      simp only [orb, pairOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rw [pairTuple_actG, h]
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext ((actG g).injective h1) ((actG g).injective h2)
    · intro ⟨x, y⟩ h
      refine ⟨((actG g).symm x, (actG g).symm y), ?_, by simp⟩
      simp only [orb, pairOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      have := pairTuple_actG g ((actG g).symm x) ((actG g).symm y)
      simpa [h] using this.symm
    · intro _ _; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdouble
  have horb_pos : (0 : ℝ) < (orb.card : ℝ) := by
    have : 0 < orb.card := Finset.card_pos.mpr ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hG_pos : (0 : ℝ) < ((Fintype.card (SymG n) : ℕ) : ℝ) := by
    have : 0 < Fintype.card (SymG n) := Fintype.card_pos
    exact_mod_cast this
  unfold gammaAvg
  change ((Fintype.card (SymG n) : ℕ) : ℝ)⁻¹ * ∑ g : SymG n, gammaMat A B (actG g x0) (actG g y0) =
    (orb.card : ℝ)⁻¹ * ∑ pq ∈ orb, gammaMat A B pq.1 pq.2
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (ne_of_gt hG_pos) (ne_of_gt horb_pos)]
  linarith

/-! ### Part 3: Exact orbit cardinality `|pairOrbit n t| = multinom5 t * 3^(n1+n2+n3) * 6^n4` -/

lemma card_pairType1_fiber (a : Fin 5) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => pairType1 p.1 p.2 = a).card =
      match a.1 with
      | 0 => 1
      | 4 => 6
      | _ => 3 := by
  fin_cases a <;> decide

/-- Exact cardinality of `pairOrbit n (pairTuple x0 y0)`. -/
theorem card_pairOrbit {n : ℕ} (x0 y0 : PauliStr n) :
    let t := pairTuple x0 y0
    (pairOrbit n t).card =
      multinom5 t * 3 ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * 6 ^ t.2.2.2.2 := by
  intro t
  let profiles := Finset.univ.filter fun f : Fin n → Fin 5 => funCounts f = t
  have hbi : pairOrbit n t =
      profiles.biUnion fun f => Finset.univ.filter fun pq : PauliStr n × PauliStr n => pairProfile pq.1 pq.2 = f := by
    ext ⟨x, y⟩
    simp only [pairOrbit, profiles, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    exact ⟨fun h => ⟨pairProfile x y, h, rfl⟩, fun ⟨f, hf, hEq⟩ => by
      change funCounts (pairProfile x y) = t; rw [hEq, hf]⟩
  have hdisj : Set.PairwiseDisjoint (profiles : Set (Fin n → Fin 5))
      (fun f => Finset.univ.filter fun pq : PauliStr n × PauliStr n => pairProfile pq.1 pq.2 = f) := by
    intro f1 _ f2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro pq h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hbi, Finset.card_biUnion hdisj]
  have hper_f : ∀ f ∈ profiles,
      (Finset.univ.filter fun pq : PauliStr n × PauliStr n => pairProfile pq.1 pq.2 = f).card =
        3 ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * 6 ^ t.2.2.2.2 := by
    intro f hf
    have hft : funCounts f = t := (Finset.mem_filter.mp hf).2
    let choice : Fin n → Finset (Fin 4 × Fin 4) := fun q =>
      Finset.univ.filter fun p : Fin 4 × Fin 4 => pairType1 p.1 p.2 = f q
    have hbij : (Finset.univ.filter fun pq : PauliStr n × PauliStr n => pairProfile pq.1 pq.2 = f).card =
        (Fintype.piFinset choice).card := by
      refine Finset.card_bij (fun pq _ q => (pq.1 q, pq.2 q)) ?_ ?_ ?_
      · intro ⟨x, y⟩ h
        rw [Fintype.mem_piFinset]
        intro q
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_fun (Finset.mem_filter.mp h).2 q⟩
      · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
        exact Prod.ext (funext fun q => congr_arg Prod.fst (congr_fun h q))
          (funext fun q => congr_arg Prod.snd (congr_fun h q))
      · intro g hg
        rw [Fintype.mem_piFinset] at hg
        refine ⟨(fun q => (g q).1, fun q => (g q).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        funext q
        exact (Finset.mem_filter.mp (hg q)).2
    rw [hbij, Fintype.card_piFinset]
    have hsite : ∀ q : Fin n, (choice q).card =
        (if f q = 4 then 6 else if f q = 0 then 1 else 3) := by
      intro q
      rw [card_pairType1_fiber (f q)]
      generalize f q = a; fin_cases a <;> decide
    simp_rw [hsite]
    rw [Finset.prod_ite, Finset.prod_const]
    have h1 : (Finset.univ.filter fun q : Fin n => f q = 4).card = t.2.2.2.2 :=
      congr_arg (fun u : Tuple5 => u.2.2.2.2) hft
    rw [h1, mul_comm]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hsum := tuple5Sum_funCounts f
    have h4 : (Finset.univ.filter fun q : Fin n => f q = 4).card = t.2.2.2.2 := h1
    have h0 : (Finset.univ.filter fun q : Fin n => f q = 0).card = t.1 :=
      congr_arg (fun u : Tuple5 => u.1) hft
    have hcard_not : ((Finset.univ.filter fun q : Fin n => ¬ f q = 4).filter fun q => ¬ f q = 0).card =
        t.2.1 + t.2.2.1 + t.2.2.2.1 := by
      have hdisj04 : Disjoint (Finset.univ.filter fun q : Fin n => f q = 0)
          (Finset.univ.filter fun q : Fin n => f q = 4) := by
        rw [Finset.disjoint_left]; intro q hq0 hq4
        have := (Finset.mem_filter.mp hq0).2.symm.trans (Finset.mem_filter.mp hq4).2; cases this
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun q => f q = 0 ∨ f q = 4)
      have hfilt_eq : (Finset.univ.filter fun q : Fin n => ¬ (f q = 0 ∨ f q = 4)) =
          (Finset.univ.filter fun q : Fin n => ¬ f q = 4).filter fun q => ¬ f q = 0 := by
        ext q; simp [and_comm]
      have hunion : (Finset.univ.filter fun q : Fin n => f q = 0 ∨ f q = 4) =
          (Finset.univ.filter fun q : Fin n => f q = 0) ∪
          (Finset.univ.filter fun q : Fin n => f q = 4) := by ext q; simp
      rw [hfilt_eq, hunion, Finset.card_union_of_disjoint hdisj04, h0, h4,
        Finset.card_univ, Fintype.card_fin] at hcomp
      rw [hft, tuple5Sum] at hsum
      omega
    exact hcard_not
  rw [Finset.sum_congr rfl hper_f, Finset.sum_const, smul_eq_mul]
  have hprof_card : profiles.card = multinom5 t := card_funCounts_eq_multinom5 (pairProfile x0 y0)
  rw [hprof_card, mul_assoc]

/-! ### Part 4: Exact Moment Evaluations of `gammaAvg` on `n = 7` and `gammaAvg6R` on `n = 6` -/

/-- General-`n` evaluation of `gammaAvg P P x y` in terms of `normMoment P`. -/
lemma gammaAvg_PP_gen {n : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : P.IsHermitian) (x y : PauliStr n) :
    let t := pairTuple x y
    gammaAvg P P x y =
      if t.2.2.2.2 % 2 = 0 then
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) /
          ((3 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * (6 : ℝ) ^ t.2.2.2.2)) *
          normMoment P t
      else 0 := by
  intro t
  rw [gammaAvg_eq_orbitAvg P P x y]
  change ((pairOrbit n t).card : ℝ)⁻¹ * ∑ pq ∈ pairOrbit n t, gammaMat P P pq.1 pq.2 = _
  have hcard := card_pairOrbit x y
  change (pairOrbit n t).card = multinom5 t * 3 ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * 6 ^ t.2.2.2.2 at hcard
  have hsum : ∑ pq ∈ pairOrbit n t, gammaMat P P pq.1 pq.2 =
      if t.2.2.2.2 % 2 = 0 then
        ((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * rawMoment P t
      else 0 := by
    have hterm : ∀ pq ∈ pairOrbit n t,
        gammaMat P P pq.1 pq.2 =
          if t.2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ (t.2.2.2.2 / 2)) *
              ((pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
                pauliCoeff P (pauliXor pq.1 pq.2))
          else 0 := by
      intro pq hpq
      have ht : pairTuple pq.1 pq.2 = t := (Finset.mem_filter.mp hpq).2
      rw [gammaMat_eq hP, ht]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    split_ifs
    · rw [← Finset.mul_sum]; rfl
    · simp
  rw [hsum]
  split_ifs with heven
  · rw [normMoment, hcard]
    push_cast
    ring
  · simp

/-- Exact evaluation of `gammaAvg P P x y` on `n = 7` in terms of `canonMoment7 P`. -/
theorem gammaAvg_7_PPP {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (x y : PauliStr 7) :
    let t := pairTuple x y
    gammaAvg P P x y =
      if t.2.2.2.2 % 2 = 0 then
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) /
          ((3 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * (6 : ℝ) ^ t.2.2.2.2)) *
          canonMoment7 P (toC7 t)
      else 0 := by
  intro t
  have hgen := gammaAvg_PP_gen hP.hermitian x y
  change gammaAvg P P x y = if t.2.2.2.2 % 2 = 0 then _ * normMoment P t else 0 at hgen
  rw [hgen]
  by_cases heven : t.2.2.2.2 % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hnm : normMoment P t = canonMoment7 P (toC7 t) :=
      normMoment_eq_canonMoment7 P (tuple5Sum_funCounts (pairProfile x y)) heven
    rw [hnm]
  · simp only [heven, ↓reduceIte]

/-- Qubit-averaged `n`-qubit Terwilliger kernel for `(T_j, T_j, R_j(α))` (general `n`). -/
noncomputable def gammaAvgR_gen {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (α : ℝ) (x y : PauliStr n) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1),
    gammaAvg (scaledPartialTrace j P) ((α : ℂ) • 1 - scaledPartialTrace j P) x y

/-- Qubit-averaged 6-qubit Terwilliger kernel for `(T_j, T_j, R_j(α))`. -/
noncomputable def gammaAvg6R (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (α : ℝ)
    (x y : PauliStr 6) : ℝ :=
  gammaAvgR_gen P α x y

/-- General-`n` PSD theorem for `gammaAvgR_gen P (1 + ρ)`. -/
lemma gammaAvgR_gen_psd {n K : ℕ} {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : IsQuantumCode (n + 1) K P) (hK : K ≠ 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hr : ∀ j : Fin (n + 1), blochNormSq P K j ≤ ρ ^ 2)
    (v : PauliStr n → ℝ) :
    0 ≤ ∑ x : PauliStr n, ∑ y : PauliStr n, v x * gammaAvgR_gen P (1 + ρ) x y * v y := by
  let c : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have h1 : (∑ x : PauliStr n, ∑ y : PauliStr n, v x * gammaAvgR_gen P (1 + ρ) x y * v y) =
      ∑ x : PauliStr n, ∑ y : PauliStr n, ∑ j : Fin (n + 1),
        c * (v x * gammaAvg (scaledPartialTrace j P)
          (((1 + ρ : ℝ) : ℂ) • 1 - scaledPartialTrace j P) x y * v y) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold gammaAvgR_gen
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  rw [h1, sum_comm3]
  have h2 : (∑ j : Fin (n + 1), ∑ x : PauliStr n, ∑ y : PauliStr n,
        c * (v x * gammaAvg (scaledPartialTrace j P)
          (((1 + ρ : ℝ) : ℂ) • 1 - scaledPartialTrace j P) x y * v y)) =
      c * ∑ j : Fin (n + 1), ∑ x : PauliStr n, ∑ y : PauliStr n,
        v x * gammaAvg (scaledPartialTrace j P)
          (((1 + ρ : ℝ) : ℂ) • 1 - scaledPartialTrace j P) x y * v y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [h2]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  exact gammaAvg_psd _ (scaledComplement_posSemidef hP hK j hρ (hr j)) v

/-- `gammaAvg6R P (1 + ρ)` is PSD whenever `0 ≤ ρ` and `∀ j, blochNormSq P K j ≤ ρ^2`. -/
theorem gammaAvg6R_psd {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hr : ∀ j : Fin 7, blochNormSq P K j ≤ ρ ^ 2)
    (v : PauliStr 6 → ℝ) :
    0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, v x * gammaAvg6R P (1 + ρ) x y * v y :=
  gammaAvgR_gen_psd hP hK hρ hr v

/-- Helper: inserting `0` at qubit `j` increments `n0` by 1 and leaves `n1, n2, n3, n4` unchanged. -/
lemma pairTuple_insertNth_zero {n : ℕ} (j : Fin (n + 1)) (x y : PauliStr n) :
    let m := pairTuple x y
    pairTuple (j.insertNth (0 : Fin 4) x) (j.insertNth (0 : Fin 4) y) =
      (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) := by
  have hprof : pairProfile (j.insertNth (0 : Fin 4) x) (j.insertNth (0 : Fin 4) y) =
      j.insertNth (α := fun _ => Fin 5) (0 : Fin 5) (pairProfile x y) := by
    funext q
    by_cases hq : q = j
    · subst hq; simp [pairProfile, pairType1]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hq
      simp [pairProfile]
  have hcard0 : (Finset.univ.filter fun q : Fin (n + 1) =>
        j.insertNth (α := fun _ => Fin 5) (0 : Fin 5) (pairProfile x y) q = 0).card =
      (Finset.univ.filter fun i : Fin n => pairProfile x y i = 0).card + 1 := by
    have hsplit : (Finset.univ.filter fun q : Fin (n + 1) =>
          j.insertNth (α := fun _ => Fin 5) (0 : Fin 5) (pairProfile x y) q = 0) =
        insert j ((Finset.univ.filter fun i : Fin n => pairProfile x y i = 0).map
          ⟨j.succAbove, j.succAbove_right_injective⟩) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      by_cases hq : q = j
      · subst hq; simp
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hq
        simp [Fin.succAbove_ne, j.succAbove_right_injective.eq_iff]
    rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map]
    simp [Fin.succAbove_ne]
  have hcard_nz : ∀ a : Fin 5, a ≠ 0 →
      (Finset.univ.filter fun q : Fin (n + 1) =>
        j.insertNth (α := fun _ => Fin 5) (0 : Fin 5) (pairProfile x y) q = a).card =
        (Finset.univ.filter fun i : Fin n => pairProfile x y i = a).card := by
    intro a ha
    symm
    refine Finset.card_bij (fun i _ => j.succAbove i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · intro i1 _ i2 _ h; exact j.succAbove_right_injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqj : q ≠ j := by intro h; subst h; simp at hq; exact ha hq.symm
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqj
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hq⟩, rfl⟩
  simp only [pairTuple, hprof, funCounts]
  exact Prod.ext hcard0
    (Prod.ext (hcard_nz 1 (by decide))
      (Prod.ext (hcard_nz 2 (by decide))
        (Prod.ext (hcard_nz 3 (by decide)) (hcard_nz 4 (by decide)))))

lemma pairEps_insertNth_zero {n : ℕ} (j : Fin (n + 1)) (x y : PauliStr n) :
    pairEps (j.insertNth (0 : Fin 4) x) (j.insertNth (0 : Fin 4) y) = pairEps x y := by
  simp only [pairEps]
  rw [Fin.prod_univ_succAbove _ j]
  simp [pairEps1]

lemma pauliXor_insertNth_zero {n : ℕ} (j : Fin (n + 1)) (x y : PauliStr n) :
    pauliXor (j.insertNth (0 : Fin 4) x) (j.insertNth (0 : Fin 4) y) =
      j.insertNth (0 : Fin 4) (pauliXor x y) := by
  funext q
  by_cases hq : q = j
  · subst hq; simp [pauliXor, pauli1Xor_self]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hq
    simp [pauliXor]

/-- Exact sum over `j : Fin (n + 1)` of lifted `rawMoment` equals `(m0 + 1) * rawMoment P (m0 + 1, ...)`. -/
lemma sum_rawMoment_insertNth_zero {n : ℕ}
    (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (m : Tuple5) :
    (∑ j : Fin (n + 1),
      ∑ pq ∈ pairOrbit n m,
        (pairEps pq.1 pq.2 : ℝ) *
          pauliCoeff P (j.insertNth 0 pq.1) * pauliCoeff P (j.insertNth 0 pq.2) *
          pauliCoeff P (j.insertNth 0 (pauliXor pq.1 pq.2))) =
    ((m.1 + 1 : ℕ) : ℝ) * rawMoment P (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) := by
  let m' : Tuple5 := (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2)
  have hper_j : ∀ j : Fin (n + 1),
      (∑ pq ∈ pairOrbit n m,
        (pairEps pq.1 pq.2 : ℝ) *
          pauliCoeff P (j.insertNth 0 pq.1) * pauliCoeff P (j.insertNth 0 pq.2) *
          pauliCoeff P (j.insertNth 0 (pauliXor pq.1 pq.2))) =
      ∑ pq ∈ pairOrbit (n + 1) m',
        if pairProfile pq.1 pq.2 j = 0 then
          (pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
            pauliCoeff P (pauliXor pq.1 pq.2)
        else 0 := by
    intro j
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun pq _ => (j.insertNth (0 : Fin 4) pq.1, j.insertNth (0 : Fin 4) pq.2)) ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ h
      have hm : pairTuple x y = m := (Finset.mem_filter.mp h).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [pairTuple_insertNth_zero, hm]
      · simp [pairProfile, pairType1]
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (funext fun i => by simpa using congr_fun h1 (j.succAbove i))
        (funext fun i => by simpa using congr_fun h2 (j.succAbove i))
    · intro ⟨p, q⟩ h
      rcases Finset.mem_filter.mp h with ⟨hm', hj0⟩
      have htp : pairTuple p q = m' := (Finset.mem_filter.mp hm').2
      have ⟨hp0, hq0⟩ := (pairType1_eq_zero_iff (p j) (q j)).mp hj0
      have hpinv : j.insertNth (0 : Fin 4) (j.removeNth p) = p := by
        rw [← hp0]; exact Fin.insertNth_self_removeNth j p
      have hqinv : j.insertNth (0 : Fin 4) (j.removeNth q) = q := by
        rw [← hq0]; exact Fin.insertNth_self_removeNth j q
      refine ⟨(j.removeNth p, j.removeNth q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hpinv hqinv⟩
      have hti := pairTuple_insertNth_zero j (j.removeNth p) (j.removeNth q)
      rw [hpinv, hqinv, htp] at hti
      rcases Prod.mk.inj hti with ⟨h0, h1234⟩
      rcases Prod.mk.inj h1234 with ⟨h1, h234⟩
      rcases Prod.mk.inj h234 with ⟨h2, h34⟩
      rcases Prod.mk.inj h34 with ⟨h3, h4⟩
      exact Prod.ext (Nat.succ.inj h0).symm (Prod.ext h1.symm (Prod.ext h2.symm (Prod.ext h3.symm h4.symm)))
    · intro ⟨x, y⟩ _
      rw [pairEps_insertNth_zero, pauliXor_insertNth_zero]
  simp_rw [hper_j]
  rw [Finset.sum_comm, rawMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have htp : pairTuple pq.1 pq.2 = m' := (Finset.mem_filter.mp hpq).2
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc0 : (Finset.univ.filter fun j : Fin (n + 1) => pairProfile pq.1 pq.2 j = 0).card = m.1 + 1 :=
    congr_arg (fun u : Tuple5 => u.1) htp
  rw [hc0]

/-- Trace-factor for `TERW6_T_T_R`:
`α * 2^n / (2K) - 1` on diagonal classes (`m2 = m3 = m4 = 0`), `-1` otherwise. -/
noncomputable def trFacGen (n K : ℕ) (α : ℝ) (m : Tuple5) : ℝ :=
  if m.2.2.1 = 0 ∧ m.2.2.2.1 = 0 ∧ m.2.2.2.2 = 0 then α * (2 : ℝ) ^ n / (2 * (K : ℝ)) - 1 else -1

/-- Exact rational trace-factor for `n = 6`: `α * 64 / (2K) - 1` on diagonal, `-1` off-diagonal. -/
noncomputable def trFac6 (K : ℕ) (α : ℝ) (m : Tuple5) : ℝ :=
  if m.2.2.1 = 0 ∧ m.2.2.2.1 = 0 ∧ m.2.2.2.2 = 0 then α * 64 / (2 * (K : ℝ)) - 1 else -1

lemma trFacGen_six (K : ℕ) (α : ℝ) (m : Tuple5) : trFacGen 6 K α m = trFac6 K α m := by
  unfold trFacGen trFac6; norm_num

/-- General-`n` evaluation of `gammaAvgR_gen P α x y` in terms of `rawMoment P (m0+1, ...)`. -/
lemma gammaAvgR_gen_eval {n K : ℕ} {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : IsQuantumCode (n + 1) K P) (hK : K ≠ 0) (α : ℝ) (x y : PauliStr n) :
    let m := pairTuple x y
    gammaAvgR_gen P α x y =
      if m.2.2.2.2 % 2 = 0 then
        ((n + 1 : ℕ) : ℝ)⁻¹ *
          ((multinom5 m * 3 ^ (m.2.1 + m.2.2.1 + m.2.2.2.1) * 6 ^ m.2.2.2.2 : ℕ) : ℝ)⁻¹ *
          (8 * trFacGen n K α m * ((-1 : ℝ) ^ (m.2.2.2.2 / 2)) *
            ((m.1 + 1 : ℕ) : ℝ) * rawMoment P (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2))
      else 0 := by
  intro m
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hcard := card_pairOrbit x y
  change (pairOrbit n m).card = multinom5 m * 3 ^ (m.2.1 + m.2.2.1 + m.2.2.2.1) * 6 ^ m.2.2.2.2 at hcard
  have hRj_herm : ∀ j : Fin (n + 1), ((α : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) -
      scaledPartialTrace j P).IsHermitian := by
    intro j
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, scaledPartialTrace, Matrix.conjTranspose_smul,
      (partialTrace_isHermitian j hP.hermitian).eq]
    simp
  have hx_eq_y_iff : ∀ pq : PauliStr n × PauliStr n, pairTuple pq.1 pq.2 = m →
      (pauliXor pq.1 pq.2 = 0 ↔ m.2.2.1 = 0 ∧ m.2.2.2.1 = 0 ∧ m.2.2.2.2 = 0) := by
    intro ⟨p, q⟩ hpq
    change pairTuple p q = m at hpq
    rw [pauliXor_eq_zero_iff]
    have hwt : pauliWeight (pauliXor p q) = m.2.2.1 + m.2.2.2.1 + m.2.2.2.2 := by
      have hdisj : ∀ a b : Fin 5, a ≠ b →
          Disjoint (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = a)
            (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = b) := by
        intro a b hab
        rw [Finset.disjoint_left]; intro s ha hb
        exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      have hunion : (Finset.univ.filter fun s : Fin n => pauliXor p q s ≠ 0) =
          ((Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 2) ∪
           (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 3)) ∪
          (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 4) := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact pairType1_xor_ne_zero (p s) (q s)
      rw [pauliWeight, hunion,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj 2 4 (by decide), hdisj 3 4 (by decide)⟩),
        Finset.card_union_of_disjoint (hdisj 2 3 (by decide))]
      have h2 : (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 2).card = m.2.2.1 :=
        congr_arg (fun u : Tuple5 => u.2.2.1) hpq
      have h3 : (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 3).card = m.2.2.2.1 :=
        congr_arg (fun u : Tuple5 => u.2.2.2.1) hpq
      have h4 : (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 4).card = m.2.2.2.2 :=
        congr_arg (fun u : Tuple5 => u.2.2.2.2) hpq
      rw [h2, h3, h4]
    constructor
    · intro hpeq
      change p = q at hpeq
      rw [hpeq, pauliXor_self] at hwt
      have h0 : pauliWeight (0 : PauliStr n) = 0 := by simp [pauliWeight]
      omega
    · intro h0
      have hw0 : pauliWeight (pauliXor p q) = 0 := by omega
      have hmem : pauliXor p q ∈ Finset.univ.filter (fun s : PauliStr n => pauliWeight s = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩
      rw [filter_pauliWeight_zero] at hmem
      exact (pauliXor_eq_zero_iff p q).mp (Finset.mem_singleton.mp hmem)
  unfold gammaAvgR_gen
  simp_rw [gammaAvg_eq_orbitAvg]
  change ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), ((pairOrbit n m).card : ℝ)⁻¹ *
      ∑ pq ∈ pairOrbit n m, gammaMat (scaledPartialTrace j P) ((α : ℂ) • 1 - scaledPartialTrace j P) pq.1 pq.2 = _
  rw [← Finset.mul_sum, ← mul_assoc, hcard]
  have hterm : ∀ (j : Fin (n + 1)) (pq : PauliStr n × PauliStr n), pq ∈ pairOrbit n m →
      gammaMat (scaledPartialTrace j P) ((α : ℂ) • 1 - scaledPartialTrace j P) pq.1 pq.2 =
        if m.2.2.2.2 % 2 = 0 then
          8 * trFacGen n K α m * ((-1 : ℝ) ^ (m.2.2.2.2 / 2)) *
            ((pairEps pq.1 pq.2 : ℝ) *
              pauliCoeff P (j.insertNth 0 pq.1) * pauliCoeff P (j.insertNth 0 pq.2) *
              pauliCoeff P (j.insertNth 0 (pauliXor pq.1 pq.2)))
        else 0 := by
    intro j ⟨p, q⟩ hpq
    have hm : pairTuple p q = m := (Finset.mem_filter.mp hpq).2
    rw [gammaMat_eq (hRj_herm j), hm]
    split_ifs with heven
    · rw [pauliCoeff_scaledPartialTrace, pauliCoeff_scaledPartialTrace, pauliCoeff_scaledComplement]
      have hdiag := hx_eq_y_iff (p, q) hm
      unfold trFacGen
      by_cases h0 : pauliXor p q = 0
      · have hd : m.2.2.1 = 0 ∧ m.2.2.2.1 = 0 ∧ m.2.2.2.2 = 0 := hdiag.mp h0
        simp only [h0, hd, and_self, ↓reduceIte]
        have hins0 : j.insertNth (α := fun _ => Fin 4) (0 : Fin 4) (0 : PauliStr n) = 0 := by
          funext s
          by_cases hs : s = j
          · subst hs; simp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hs; simp
        rw [hins0, hP.pauliCoeff_zero]
        field_simp [hKne]
        ring
      · have hnd : ¬ (m.2.2.1 = 0 ∧ m.2.2.2.1 = 0 ∧ m.2.2.2.2 = 0) := fun hd => h0 (hdiag.mpr hd)
        simp only [h0, hnd, ↓reduceIte]
        ring
    · rfl
  have hsum_j : (∑ j : Fin (n + 1), ∑ pq ∈ pairOrbit n m,
        gammaMat (scaledPartialTrace j P) ((α : ℂ) • 1 - scaledPartialTrace j P) pq.1 pq.2) =
      if m.2.2.2.2 % 2 = 0 then
        8 * trFacGen n K α m * ((-1 : ℝ) ^ (m.2.2.2.2 / 2)) *
          ((m.1 + 1 : ℕ) : ℝ) * rawMoment P (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2)
      else 0 := by
    trans ∑ j : Fin (n + 1), ∑ pq ∈ pairOrbit n m,
        if m.2.2.2.2 % 2 = 0 then
          8 * trFacGen n K α m * ((-1 : ℝ) ^ (m.2.2.2.2 / 2)) *
            ((pairEps pq.1 pq.2 : ℝ) *
              pauliCoeff P (j.insertNth 0 pq.1) * pauliCoeff P (j.insertNth 0 pq.2) *
              pauliCoeff P (j.insertNth 0 (pauliXor pq.1 pq.2)))
        else 0
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun pq hpq => hterm j pq hpq
    · split_ifs
      · simp_rw [← Finset.mul_sum]
        rw [sum_rawMoment_insertNth_zero P m]
        ring
      · simp
  rw [hsum_j]
  split_ifs <;> simp

/-- Exact multinomial identity `7 * multinom5 m = (m0 + 1) * multinom5 (m0+1, m1, m2, m3, m4)`
for any 6-tuple `m`. -/
lemma multinom5_six_to_seven {m : Tuple5} (hsum : tuple5Sum m = 6) :
    7 * multinom5 m = (m.1 + 1) * multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) := by
  rcases m with ⟨m0, m1, m2, m3, m4⟩
  simp only [tuple5Sum] at hsum
  have hfin : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 6 →
      7 * multinom5 (a0.1, a1.1, a2.1, a3.1, a4.1) =
        (a0.1 + 1) * multinom5 (a0.1 + 1, a1.1, a2.1, a3.1, a4.1) := by decide
  exact hfin ⟨m0, by omega⟩ ⟨m1, by omega⟩ ⟨m2, by omega⟩ ⟨m3, by omega⟩ ⟨m4, by omega⟩ hsum

/-- Exact evaluation of `gammaAvg6R P α x y` on `n = 6` in terms of `canonMoment7 P`! -/
theorem gammaAvg6R_eq_canonMoment7 {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) (α : ℝ) (x y : PauliStr 6) :
    let m := pairTuple x y
    gammaAvg6R P α x y =
      if m.2.2.2.2 % 2 = 0 then
        8 * trFac6 K α m *
          (((-1 : ℝ) ^ (m.2.2.2.2 / 2)) /
            ((3 : ℝ) ^ (m.2.1 + m.2.2.1 + m.2.2.2.1) * (6 : ℝ) ^ m.2.2.2.2)) *
          canonMoment7 P (toC7 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2))
      else 0 := by
  intro m
  rw [gammaAvg6R, gammaAvgR_gen_eval hP hK α x y, trFacGen_six]
  split_ifs with heven
  · have hmsum : tuple5Sum m = 6 := tuple5Sum_funCounts (pairProfile x y)
    have hm7sum : tuple5Sum (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) = 7 := by
      simp only [tuple5Sum] at hmsum ⊢; omega
    rw [← normMoment_eq_canonMoment7 P hm7sum heven, normMoment]
    have hm_rel_nat : 7 * multinom5 m = (m.1 + 1) * multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) :=
      multinom5_six_to_seven hmsum
    have hm6_pos_nat : 0 < multinom5 m := multinom5_funCounts_pos (pairProfile x y)
    have hm7_pos_nat : 0 < multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) := by
      have : 0 < (m.1 + 1) * multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) := by
        rw [← hm_rel_nat]; omega
      exact Nat.pos_of_mul_pos_left this
    have hm_rel : (7 : ℝ) * (multinom5 m : ℝ) =
        ((m.1 : ℝ) + 1) * (multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) : ℝ) := by
      have h : ((7 * multinom5 m : ℕ) : ℝ) =
          (((m.1 + 1) * multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) : ℕ) : ℝ) := by
        exact_mod_cast hm_rel_nat
      push_cast at h; exact h
    have hm6_ne : (multinom5 m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm6_pos_nat)
    have hm7_ne : (multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm7_pos_nat)
    have hpow_ne : (3 : ℝ) ^ (m.2.1 + m.2.2.1 + m.2.2.2.1) * (6 : ℝ) ^ m.2.2.2.2 ≠ 0 := by positivity
    set R : ℝ := rawMoment P (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2)
    set M6 : ℝ := (multinom5 m : ℝ)
    set M7 : ℝ := (multinom5 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) : ℝ)
    set PW : ℝ := (3 : ℝ) ^ (m.2.1 + m.2.2.1 + m.2.2.2.1) * (6 : ℝ) ^ m.2.2.2.2
    push_cast
    have hratio : (7 : ℝ)⁻¹ * (M6 * PW)⁻¹ * ((m.1 : ℝ) + 1) = (PW * M7)⁻¹ := by
      field_simp [hm6_ne, hm7_ne, hpow_ne]
      linarith [hm_rel]
    have hlhs : (7 : ℝ)⁻¹ * (M6 * PW)⁻¹ *
          (8 * trFac6 K α m * (-1 : ℝ) ^ (m.2.2.2.2 / 2) * ((m.1 : ℝ) + 1) * R) =
        8 * trFac6 K α m * ((-1 : ℝ) ^ (m.2.2.2.2 / 2) / PW) * (R / M7) := by
      calc (7 : ℝ)⁻¹ * (M6 * PW)⁻¹ *
            (8 * trFac6 K α m * (-1 : ℝ) ^ (m.2.2.2.2 / 2) * ((m.1 : ℝ) + 1) * R)
          = 8 * trFac6 K α m * (-1 : ℝ) ^ (m.2.2.2.2 / 2) *
            ((7 : ℝ)⁻¹ * (M6 * PW)⁻¹ * ((m.1 : ℝ) + 1)) * R := by ring
        _ = 8 * trFac6 K α m * (-1 : ℝ) ^ (m.2.2.2.2 / 2) * (PW * M7)⁻¹ * R := by rw [hratio]
        _ = 8 * trFac6 K α m * ((-1 : ℝ) ^ (m.2.2.2.2 / 2) / PW) * (R / M7) := by ring
    simpa only [M6, M7, PW, R, m, mul_assoc] using hlhs
  · rfl

end OqpA49
