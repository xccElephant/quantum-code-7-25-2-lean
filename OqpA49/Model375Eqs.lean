import OqpA49.Model375RTab

/-!
# Remaining 41 Active Equalities (`bivariate KL`, `exact_TrT`, `xy_diag`, `xy_wt0`, `idem7`)

Completes first-principles proofs of all **82/82** active equalities of the 375-variable box model:
* Exact bivariate weight enumerators `weightAI`, `weightAZ`, `weightAXY` in terms of `xFull P`,
  plus `tr_T1_3` (`weightAI P 0 = 676`), `A_XY_0` (`weightAXY P 0 = 0`), and the 4 bivariate
  MacWilliams + Knill–Laflamme equalities (`KL_0_0`, `KL_0_1`, `KL_Z_0`, `KL_XY_0`);
* Exact trace identities `exact_TrT1_2`, `exact_TrT1_3`, `exact_TrTrest_2`, `exact_TrTrest_3`;
* All **7** `xy_diag_w0..6` and all **7** `xy_wt0_xx_(6-w,0,0,w,0)` equalities;
* All **21** `idem7_I_unsimp_w0..6`, `idem7_Z_unsimp_w0..6`, `idem7_X_w0..6` equalities from
  the polymorphic idempotency identity `pauliCoeff_sq_idempotent`.
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### Part 1: Bivariate Weight Enumerators `A_w^(I)`, `A_w^(Z)`, `A_w^(XY)` -/

noncomputable def weightAI (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (w : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
    (pauliCoeff P (Fin.cons 0 s)) ^ 2

noncomputable def weightAZ (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (w : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
    (pauliCoeff P (Fin.cons 3 s)) ^ 2

def aiRowCoeff (w : ℕ) (col : Fin 375) : ℚ :=
  ((Nat.choose 6 w : ℚ) / (8 * 26)) * yIZCoeff false false false (6 - w, w, 0, 0, 0) col

def azRowCoeff (w : ℕ) (col : Fin 375) : ℚ :=
  ((Nat.choose 6 w : ℚ) / (8 * 26)) * yIZCoeff true true false (6 - w, w, 0, 0, 0) col

def unitRowCoeff (col : Fin 375) : ℚ := aiRowCoeff 0 col / (26 ^ 2 : ℚ)

/-- Polymorphic diagonal-tuple characterization: `pairTuple p q = (n - w, w, 0, 0, 0) ↔ p = q ∧ wt(p) = w`! -/
lemma pairTuple_diag_iff {n : ℕ} {w : ℕ} (hw : w ≤ n) (p q : PauliStr n) :
    pairTuple p q = (n - w, w, 0, 0, 0) ↔ p = q ∧ pauliWeight p = w := by
  have h1 : ∀ a b : Fin 4, pairType1 a b = 0 ↔ a = 0 ∧ b = 0 := by decide
  have h2 : ∀ a b : Fin 4, pairType1 a b = 1 ↔ a = b ∧ a ≠ 0 := by decide
  constructor
  · intro ht
    have h0 : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 0).card = n - w := congr_arg Prod.fst ht
    have h1c : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 1).card = w := congr_arg (fun x => x.2.1) ht
    have h2c : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 2).card = 0 := congr_arg (fun x => x.2.2.1) ht
    have h3c : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 3).card = 0 := congr_arg (fun x => x.2.2.2.1) ht
    have h4c : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 4).card = 0 := congr_arg (fun x => x.2.2.2.2) ht
    have hpq : p = q := by
      funext i
      have hne : ∀ a b : Fin 4, a ≠ b → pairType1 a b = 2 ∨ pairType1 a b = 3 ∨ pairType1 a b = 4 := by decide
      by_contra hne_i
      rcases hne (p i) (q i) hne_i with h' | h' | h'
      · have : 0 < (Finset.univ.filter fun j : Fin n => pairType1 (p j) (q j) = 2).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩
        omega
      · have : 0 < (Finset.univ.filter fun j : Fin n => pairType1 (p j) (q j) = 3).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩
        omega
      · have : 0 < (Finset.univ.filter fun j : Fin n => pairType1 (p j) (q j) = 4).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩
        omega
    refine ⟨hpq, ?_⟩
    subst hpq
    unfold pauliWeight
    rw [← h1c]
    congr 1; ext i; simp [h2]
  · rintro ⟨rfl, hwt⟩
    have hc0 : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (p i) = 0).card = n - w := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => p i = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      have hflt : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (p i) = 0) =
          Finset.univ.filter fun i : Fin n => p i = 0 := by ext i; simp [h1]
      rw [hflt]; change _ = n - w
      have hw' : (Finset.univ.filter fun i : Fin n => ¬ p i = 0).card = w := hwt
      omega
    have hc1 : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (p i) = 1).card = w := by
      have hflt : (Finset.univ.filter fun i : Fin n => pairType1 (p i) (p i) = 1) =
          Finset.univ.filter fun i : Fin n => p i ≠ 0 := by ext i; simp [h2]
      rw [hflt]; exact hwt
    have hzero : ∀ k : Fin 5, (k = 2 ∨ k = 3 ∨ k = 4) →
        (Finset.univ.filter fun i : Fin n => pairType1 (p i) (p i) = k).card = 0 := fun k hk => by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => ?_)
      have hf : ∀ a : Fin 4, pairType1 a a ≠ 2 ∧ pairType1 a a ≠ 3 ∧ pairType1 a a ≠ 4 := by decide
      rcases hk with rfl | rfl | rfl
      · exact (hf (p i)).1
      · exact (hf (p i)).2.1
      · exact (hf (p i)).2.2
    exact Prod.ext hc0 (Prod.ext hc1 (Prod.ext (hzero 2 (by simp))
      (Prod.ext (hzero 3 (by simp)) (hzero 4 (by simp)))))

lemma pairEps_self {n : ℕ} (p : PauliStr n) : pairEps p p = 1 := by
  unfold pairEps
  refine Finset.prod_eq_one fun i _ => ?_
  have hf : ∀ a : Fin 4, pairEps1 a a = 1 := by decide
  exact hf (p i)

lemma rawMoment3_diag {n : ℕ} (A C : Matrix (QubitIdx n) (QubitIdx n) ℂ) {w : ℕ} (hw : w ≤ n) :
    rawMoment3 A A C (n - w, w, 0, 0, 0) =
      pauliCoeff C 0 * ∑ s ∈ Finset.univ.filter (fun s : PauliStr n => pauliWeight s = w), (pauliCoeff A s) ^ 2 := by
  unfold rawMoment3
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hwt : pauliWeight p = w
  · rw [if_pos hwt, Finset.sum_eq_single p]
    · have ht := (pairTuple_diag_iff hw p p).mpr ⟨rfl, hwt⟩
      rw [if_pos ht, pairEps_self, pauliXor_self]; push_cast; ring
    · intro q _ hqp
      rw [if_neg (fun h => hqp ((pairTuple_diag_iff hw p q).mp h).1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hwt]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg (fun h => hwt ((pairTuple_diag_iff hw p q).mp h).2)]

private lemma multinom5_diag6 {w : ℕ} (hw : w ≤ 6) : multinom5 (6 - w, w, 0, 0, 0) = Nat.choose 6 w := by
  have hf : ∀ w : Fin 7, multinom5 (6 - w.1, w.1, 0, 0, 0) = Nat.choose 6 w.1 := by decide
  exact hf ⟨w, by omega⟩

theorem weightAI_eq_xFull {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) {w : ℕ} (hw : w ≤ 6) :
    weightAI P w = ∑ col : Fin 375, (aiRowCoeff w col : ℝ) * xFull P col := by
  have hsum6 : tuple5Sum (6 - w, w, 0, 0, 0) = 6 := by simp [tuple5Sum]; omega
  have hiz := normMoment3_IZ_eq P false false false hsum6 rfl
  simp only [Bool.false_eq_true, ↓reduceIte, normMoment3, multinom5_diag6 hw] at hiz
  rw [rawMoment3_diag (T1 P) (T1 P) hw] at hiz
  have hcT0 : pauliCoeff (T1 P) 0 = 52 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, T1_trace hA]; norm_num
  have hsum_eq : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w), (pauliCoeff (T1 P) s) ^ 2) =
      4 * weightAI P w := by
    unfold weightAI; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [pauliCoeff_T1]; ring
  rw [hcT0, hsum_eq] at hiz
  have hcw : (Nat.choose 6 w : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hw).ne'
  have hsolve : weightAI P w = ((Nat.choose 6 w : ℝ) / (8 * 26)) *
      ∑ col : Fin 375, (yIZCoeff false false false (6 - w, w, 0, 0, 0) col : ℝ) * xFull P col := by
    rw [← hiz]; field_simp [hcw]; ring
  rw [hsolve, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => by unfold aiRowCoeff; push_cast; ring

theorem weightAZ_eq_xFull {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) {w : ℕ} (hw : w ≤ 6) :
    weightAZ P w = ∑ col : Fin 375, (azRowCoeff w col : ℝ) * xFull P col := by
  have hsum6 : tuple5Sum (6 - w, w, 0, 0, 0) = 6 := by simp [tuple5Sum]; omega
  have hiz := normMoment3_IZ_eq P true true false hsum6 rfl
  simp only [Bool.false_eq_true, ↓reduceIte, normMoment3, multinom5_diag6 hw] at hiz
  rw [rawMoment3_diag (S1 P) (T1 P) hw] at hiz
  have hcT0 : pauliCoeff (T1 P) 0 = 52 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, T1_trace hA]; norm_num
  have hsum_eq : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w), (pauliCoeff (S1 P) s) ^ 2) =
      4 * weightAZ P w := by
    unfold weightAZ; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [pauliCoeff_S1]; ring
  rw [hcT0, hsum_eq] at hiz
  have hcw : (Nat.choose 6 w : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hw).ne'
  have hsolve : weightAZ P w = ((Nat.choose 6 w : ℝ) / (8 * 26)) *
      ∑ col : Fin 375, (yIZCoeff true true false (6 - w, w, 0, 0, 0) col : ℝ) * xFull P col := by
    rw [← hiz]; field_simp [hcw]; ring
  rw [hsolve, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => by unfold azRowCoeff; push_cast; ring

lemma weightAI_zero {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) : weightAI P 0 = 676 := by
  unfold weightAI
  rw [filter_pauliWeight_zero, Finset.sum_singleton]
  have h0 : Fin.cons (α := fun _ => Fin 4) (0 : Fin 4) (0 : PauliStr 6) = 0 := by
    funext q; refine Fin.cases rfl (fun _ => rfl) q
  rw [h0, pauliCoeff, pauliMat_zero, Matrix.mul_one, hA.code.trace_eq]; norm_num

lemma weightAXY_zero {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) : weightAXY P 0 = 0 := by
  unfold weightAXY
  rw [filter_pauliWeight_zero, Finset.sum_singleton]
  have h1 : Fin.cons (α := fun _ => Fin 4) (1 : Fin 4) (0 : PauliStr 6) = weight1Pauli 0 0 := by
    funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
  have h2 : Fin.cons (α := fun _ => Fin 4) (2 : Fin 4) (0 : PauliStr 6) = weight1Pauli 0 1 := by
    funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
  rw [h1, h2, hA.c0_x, hA.c0_y]; norm_num

lemma weightAZ_zero {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    weightAZ P 0 = (pauliCoeff P (weight1Pauli 0 2)) ^ 2 := by
  unfold weightAZ
  rw [filter_pauliWeight_zero, Finset.sum_singleton]
  have h3 : Fin.cons (α := fun _ => Fin 4) (3 : Fin 4) (0 : PauliStr 6) = weight1Pauli 0 2 := by
    funext q; refine Fin.cases ?_ ?_ q <;> simp [weight1Pauli, singleAt]
  rw [h3]

lemma weightAI_one {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    weightAI P 1 = (26 : ℝ) ^ 2 * ∑ j : Fin 6, blochNormSq P 26 j.succ := by
  unfold weightAI blochNormSq
  rw [Finset.mul_sum]
  have hbij : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = 1),
        (pauliCoeff P (Fin.cons 0 s)) ^ 2) =
      ∑ jp : Fin 6 × Fin 3, (pauliCoeff P (weight1Pauli jp.1.succ jp.2)) ^ 2 := by
    symm
    refine Finset.sum_bij (fun jp _ => weight1Pauli jp.1 jp.2) ?_ ?_ ?_ ?_
    · intro jp _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pauliWeight_weight1Pauli jp.1 jp.2⟩
    · intro ⟨j1, p1⟩ _ ⟨j2, p2⟩ _ h
      have hj : j1 = j2 := by
        by_contra hne
        have h1 := congr_fun h j1
        simp [weight1Pauli, singleAt, Function.update, hne] at h1
      subst hj
      have hp := congr_fun h j1
      simp only [weight1Pauli, singleAt, Function.update_self] at hp
      exact Prod.ext rfl (Fin.succ_injective _ hp)
    · intro s hs
      obtain ⟨j, p, rfl⟩ := exists_weight1Pauli_of_weight_one (Finset.mem_filter.mp hs).2
      exact ⟨(j, p), Finset.mem_univ _, rfl⟩
    · intro ⟨j, p⟩ _
      have heq : Fin.cons (0 : Fin 4) (weight1Pauli j p) = weight1Pauli j.succ p := by
        funext q; refine Fin.cases ?_ ?_ q
        · simp only [weight1Pauli, singleAt, Function.update, Fin.cons_zero]
          rw [dif_neg (Fin.succ_ne_zero j).symm]; rfl
        · intro i; simp [weight1Pauli, singleAt, Function.update]
      rw [heq]
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

/-! ### Part 2: Bivariate MacWilliams & Weight-1 KL Equalities (`KL_0_0`, `KL_0_1`, `KL_Z_0`, `KL_XY_0`) -/

private lemma commSign_cons {n : ℕ} (a b : Fin 4) (s t : PauliStr n) :
    commSign (Fin.cons a s) (Fin.cons b t) = commSign1 a b * commSign s t := by
  simp [commSign, Fin.prod_univ_succ]

private lemma trace_PEPE_re {n : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : P.IsHermitian) (u : PauliStr n) :
    ((P * pauliMat u * P * pauliMat u).trace).re =
      ((2 : ℝ) ^ n)⁻¹ * ∑ t : PauliStr n, (commSign u t : ℝ) * (pauliCoeff P t) ^ 2 := by
  have h1 : (P * pauliMat u * P * pauliMat u).trace =
      (((2 : ℂ) ^ n)⁻¹) * ∑ t : PauliStr n, ((commSign u t : ℂ) * ((pauliCoeff P t : ℂ) ^ 2)) := by
    conv_lhs => rw [pauli_expansion_hermitian hP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · have hcomm : pauliMat u * pauliMat t = (commSign u t : ℂ) • (pauliMat t * pauliMat u) := pauliMat_comm u t
      have hstep : (pauliMat t * pauliMat u * pauliMat t * pauliMat u).trace = (commSign u t : ℂ) * (2 : ℂ) ^ n := by
        calc (pauliMat t * pauliMat u * pauliMat t * pauliMat u).trace
            = (pauliMat t * (pauliMat u * pauliMat t) * pauliMat u).trace := by simp only [Matrix.mul_assoc]
          _ = ((commSign u t : ℂ) • ((pauliMat t * pauliMat t) * (pauliMat u * pauliMat u))).trace := by
                rw [hcomm]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (commSign u t : ℂ) * (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ).trace := by
                rw [pauliMat_mul_self, pauliMat_mul_self, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
          _ = (commSign u t : ℂ) * (2 : ℂ) ^ n := by simp [Matrix.trace, QubitIdx]
      rw [hstep]
      have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2ne]
    · intro r _ hrt
      have hcomm : pauliMat u * pauliMat t = (commSign u t : ℂ) • (pauliMat t * pauliMat u) := pauliMat_comm u t
      have hstep : (pauliMat r * pauliMat u * pauliMat t * pauliMat u).trace = 0 := by
        calc (pauliMat r * pauliMat u * pauliMat t * pauliMat u).trace
            = (pauliMat r * (pauliMat u * pauliMat t) * pauliMat u).trace := by simp only [Matrix.mul_assoc]
          _ = ((commSign u t : ℂ) • ((pauliMat r * pauliMat t) * (pauliMat u * pauliMat u))).trace := by
                rw [hcomm]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (commSign u t : ℂ) * (pauliMat r * pauliMat t).trace := by
                rw [pauliMat_mul_self, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
          _ = 0 := by rw [pauliMat_trace_mul]; simp [hrt]
      rw [hstep]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hs : (∑ t : PauliStr n, ((commSign u t : ℂ) * ((pauliCoeff P t : ℂ) ^ 2))) =
      (((∑ t : PauliStr n, (commSign u t : ℝ) * (pauliCoeff P t) ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun t _ => by push_cast; rfl
  have h2 : (((2 : ℂ) ^ n)⁻¹) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hs, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact bivariate MacWilliams identity: for any `p₀ : Fin 4` and `j : ℕ`,
`∑_{wt(s) = j} Tr((P (σ_{p₀} ⊗ E_s))²) = (1/128) ∑_{b : Fin 4} commSign1 p₀ b * ∑_{i=0}^6 K_j(i; 6) * A_i^{(b)}`! -/
lemma sum_pauli_by_weight {n : ℕ} (f : PauliStr n → ℝ) :
    (∑ t' : PauliStr n, f t') =
      ∑ i ∈ Finset.range (n + 1),
        ∑ t' ∈ Finset.univ.filter (fun t' : PauliStr n => pauliWeight t' = i), f t' := by
  rw [← Finset.sum_biUnion]
  · congr 1; ext t'
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
    refine ⟨pauliWeight t', ?_, rfl⟩
    have hle : pauliWeight t' ≤ n := by
      unfold pauliWeight; exact (Finset.card_le_univ _).trans (by simp)
    omega
  · intro i1 _ i2 _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro t' ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)

/-- Exact bivariate MacWilliams identities for `I` (`p0=0`), `Z` (`p0=3`), and `X + Y` (`p0=1,2`)! -/
theorem biv_weightB_eq_kraw (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (hP : P.IsHermitian) (j : ℕ) :
    ((∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
      ((P * pauliMat (Fin.cons 0 s) * P * pauliMat (Fin.cons 0 s)).trace).re) =
      (1 / 128 : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk j i 6 : ℝ) * (weightAI P i + weightAZ P i + weightAXY P i)) ∧
    ((∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
      ((P * pauliMat (Fin.cons 3 s) * P * pauliMat (Fin.cons 3 s)).trace).re) =
      (1 / 128 : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk j i 6 : ℝ) * (weightAI P i + weightAZ P i - weightAXY P i)) ∧
    ((∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
      (((P * pauliMat (Fin.cons 1 s) * P * pauliMat (Fin.cons 1 s)).trace).re +
       ((P * pauliMat (Fin.cons 2 s) * P * pauliMat (Fin.cons 2 s)).trace).re)) =
      (1 / 64 : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk j i 6 : ℝ) * (weightAI P i - weightAZ P i)) := by
  have hgen : ∀ p0 : Fin 4,
      (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
        ((P * pauliMat (Fin.cons p0 s) * P * pauliMat (Fin.cons p0 s)).trace).re) =
      (1 / 128 : ℝ) * ∑ i ∈ Finset.range 7,
        (krawtchouk j i 6 : ℝ) *
          ((commSign1 p0 0 : ℝ) * weightAI P i +
           (commSign1 p0 1 : ℝ) * (∑ t' ∈ Finset.univ.filter (fun t' : PauliStr 6 => pauliWeight t' = i), (pauliCoeff P (Fin.cons 1 t')) ^ 2) +
           (commSign1 p0 2 : ℝ) * (∑ t' ∈ Finset.univ.filter (fun t' : PauliStr 6 => pauliWeight t' = i), (pauliCoeff P (Fin.cons 2 t')) ^ 2) +
           (commSign1 p0 3 : ℝ) * weightAZ P i) := by
    intro p0
    have htr : ∀ (u : PauliStr 7),
        ((P * pauliMat u * P * pauliMat u).trace).re =
        (1 / 128 : ℝ) * ∑ t : PauliStr 7, (commSign u t : ℝ) * (pauliCoeff P t) ^ 2 := fun u => by
      have h := trace_PEPE_re hP u; norm_num at h; exact h
    have h1 : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
        ((P * pauliMat (Fin.cons p0 s) * P * pauliMat (Fin.cons p0 s)).trace).re) =
        (1 / 128 : ℝ) * ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
          ∑ t : PauliStr 7, (commSign (Fin.cons p0 s) t : ℝ) * (pauliCoeff P t) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => htr (Fin.cons p0 s)
    rw [h1]
    apply congr_arg ((1 / 128 : ℝ) * ·)
    rw [Finset.sum_comm]
    let e : Fin 4 × PauliStr 6 ≃ PauliStr 7 :=
      Equiv.mk (fun x => Fin.cons x.1 x.2) (fun s => (s 0, fun i => s i.succ))
        (fun x => by ext <;> simp)
        (fun s => by funext q; refine Fin.cases ?_ ?_ q <;> simp)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hper_b : ∀ b : Fin 4,
        (∑ t' : PauliStr 6, ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
          (commSign (Fin.cons p0 s) (Fin.cons b t') : ℝ) * (pauliCoeff P (Fin.cons b t')) ^ 2) =
        (commSign1 p0 b : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk j i 6 : ℝ) *
          ∑ t' ∈ Finset.univ.filter (fun t' : PauliStr 6 => pauliWeight t' = i), (pauliCoeff P (Fin.cons b t')) ^ 2 := by
      intro b
      have hterm : ∀ t' : PauliStr 6,
          (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
            (commSign (Fin.cons p0 s) (Fin.cons b t') : ℝ) * (pauliCoeff P (Fin.cons b t')) ^ 2) =
          (commSign1 p0 b : ℝ) * ((krawtchouk j (pauliWeight t') 6 : ℝ) * (pauliCoeff P (Fin.cons b t')) ^ 2) := by
        intro t'
        have hs : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
            (commSign (Fin.cons p0 s) (Fin.cons b t') : ℝ) * (pauliCoeff P (Fin.cons b t')) ^ 2) =
          (commSign1 p0 b : ℝ) * (pauliCoeff P (Fin.cons b t')) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j), (commSign s t' : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [commSign_cons]; push_cast; ring
        rw [hs]
        have hk : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j), (commSign s t' : ℝ)) =
            (krawtchouk j (pauliWeight t') 6 : ℝ) := by exact_mod_cast sum_commSign_weight j t'
        rw [hk]; ring
      rw [Finset.sum_congr rfl fun t' _ => hterm t', ← Finset.mul_sum]
      apply congr_arg ((commSign1 p0 b : ℝ) * ·)
      rw [sum_pauli_by_weight]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' ht' => by rw [(Finset.mem_filter.mp ht').2]
    change (∑ b : Fin 4, ∑ t' : PauliStr 6, ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
        (commSign (Fin.cons p0 s) (Fin.cons b t') : ℝ) * (pauliCoeff P (Fin.cons b t')) ^ 2) = _
    rw [Finset.sum_congr rfl fun b _ => hper_b b, Fin.sum_univ_four]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAI : (∑ t' ∈ Finset.univ.filter (fun t' : PauliStr 6 => pauliWeight t' = i), (pauliCoeff P (Fin.cons 0 t')) ^ 2) = weightAI P i := rfl
    have hAZ : (∑ t' ∈ Finset.univ.filter (fun t' : PauliStr 6 => pauliWeight t' = i), (pauliCoeff P (Fin.cons 3 t')) ^ 2) = weightAZ P i := rfl
    rw [hAI, hAZ]; ring
  have hAXY : ∀ i, (∑ t' ∈ Finset.univ.filter (fun t' : PauliStr 6 => pauliWeight t' = i), (pauliCoeff P (Fin.cons 1 t')) ^ 2) +
      (∑ t' ∈ Finset.univ.filter (fun t' : PauliStr 6 => pauliWeight t' = i), (pauliCoeff P (Fin.cons 2 t')) ^ 2) = weightAXY P i := fun i => by
    unfold weightAXY; rw [Finset.sum_add_distrib]
  have hc : ∀ a b : Fin 4, commSign1 a b = if a = 0 ∨ b = 0 ∨ a = b then 1 else -1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hgen 0]; apply congr_arg ((1 / 128 : ℝ) * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    apply congr_arg ((krawtchouk j i 6 : ℝ) * ·)
    simp only [hc]; norm_num; linear_combination hAXY i
  · rw [hgen 3]; apply congr_arg ((1 / 128 : ℝ) * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    apply congr_arg ((krawtchouk j i 6 : ℝ) * ·)
    simp only [hc]; norm_num; linear_combination -hAXY i
  · have hadd : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
        (((P * pauliMat (Fin.cons 1 s) * P * pauliMat (Fin.cons 1 s)).trace).re +
         ((P * pauliMat (Fin.cons 2 s) * P * pauliMat (Fin.cons 2 s)).trace).re)) =
        (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
          ((P * pauliMat (Fin.cons 1 s) * P * pauliMat (Fin.cons 1 s)).trace).re) +
        (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
          ((P * pauliMat (Fin.cons 2 s) * P * pauliMat (Fin.cons 2 s)).trace).re) := Finset.sum_add_distrib
    rw [hadd, hgen 1, hgen 2, ← mul_add, ← Finset.sum_add_distrib]
    have h128 : (1 / 64 : ℝ) = (1 / 128 : ℝ) * 2 := by norm_num
    rw [h128, mul_assoc]
    apply congr_arg ((1 / 128 : ℝ) * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h10 : commSign1 1 0 = 1 := rfl; have h11 : commSign1 1 1 = 1 := rfl
    have h12 : commSign1 1 2 = -1 := rfl; have h13 : commSign1 1 3 = -1 := rfl
    have h20 : commSign1 2 0 = 1 := rfl; have h21 : commSign1 2 1 = -1 := rfl
    have h22 : commSign1 2 2 = 1 := rfl; have h23 : commSign1 2 3 = -1 := rfl
    rw [h10, h11, h12, h13, h20, h21, h22, h23]
    simp only [Int.cast_one, Int.cast_neg]; ring

/-- Weight-1 KL equality on `(p0, j)` whenever `(p0 = 0 ∧ j ≤ 1) ∨ (p0 ≠ 0 ∧ j = 0)`! -/
theorem eq_biv_KL {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) {p0 : Fin 4} {j : ℕ}
    (hwt : (p0 = 0 ∧ j ≤ 1) ∨ j = 0) :
    (26 : ℝ) *
      (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
        ((P * pauliMat (Fin.cons p0 s) * P * pauliMat (Fin.cons p0 s)).trace).re) =
      ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = j),
        (pauliCoeff P (Fin.cons p0 s)) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsj : pauliWeight s = j := (Finset.mem_filter.mp hs).2
  have hwt7 : pauliWeight (Fin.cons p0 s) ≤ 1 := by
    have hw : pauliWeight (Fin.cons (α := fun _ => Fin 4) p0 s) = (if p0 = 0 then 0 else 1) + pauliWeight s := by
      unfold pauliWeight
      let S := Finset.univ.filter fun q : Fin 7 => (Fin.cons (α := fun _ => Fin 4) p0 s) q ≠ 0
      have hc := (Finset.card_filter_add_card_filter_not (s := S) (p := (· = 0))).symm
      have h0 : (S.filter (· = 0)).card = if p0 = 0 then 0 else 1 := by
        by_cases hp : p0 = 0
        · rw [if_pos hp]; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
          intro q hq; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          intro hq0; subst hq0; exact hq (by simpa using hp)
        · rw [if_neg hp]
          have : S.filter (· = 0) = {0} := by
            ext q; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rw [h]; simpa using hp, h⟩⟩
          rw [this, Finset.card_singleton]
      have h1 : (S.filter (· ≠ 0)).card = (Finset.univ.filter fun i : Fin 6 => s i ≠ 0).card := by
        symm
        refine Finset.card_bij (fun (i : Fin 6) _ => i.succ) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩, Fin.succ_ne_zero i⟩
        · intro _ _ _ _ h; exact Fin.succ_injective _ h
        · intro q hq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hq.2
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hq.1⟩, rfl⟩
      exact hc.trans (by rw [h0, h1])
    rw [hw, hsj]; rcases hwt with ⟨rfl, hj⟩ | rfl <;> split_ifs <;> omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hwt7 with h0 | h1
  · have hcons0 : Fin.cons (α := fun _ => Fin 4) p0 s = 0 := by
      funext q; by_contra hne
      have : 0 < pauliWeight (Fin.cons p0 s) := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    have hcons0' : Fin.cons p0 s = (0 : PauliStr 7) := hcons0
    rw [hcons0', pauliMat_zero, Matrix.mul_one, Matrix.mul_one, hA.code.idempotent, hA.code.trace_eq,
      pauliCoeff, pauliMat_zero, Matrix.mul_one, hA.code.trace_eq]
    norm_num
  · obtain ⟨c, hc⟩ := hA.code.kl (Fin.cons p0 s) h1
    have htr := congr_arg Matrix.trace hc
    rw [Matrix.trace_smul, smul_eq_mul, hA.code.trace_eq, Matrix.trace_mul_cycle, hA.code.idempotent,
      trace_mul_pauliMat_eq_coe hA.code.hermitian] at htr
    have htr' : c * (26 : ℂ) = (pauliCoeff P (Fin.cons p0 s) : ℂ) := by simpa using htr.symm
    have hkl2 : (26 : ℂ) * (P * pauliMat (Fin.cons p0 s) * P * pauliMat (Fin.cons p0 s)).trace =
        (pauliCoeff P (Fin.cons p0 s) : ℂ) ^ 2 := by
      rw [hc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_mul_pauliMat_eq_coe hA.code.hermitian]
      calc (26 : ℂ) * (c * ↑(pauliCoeff P (Fin.cons p0 s)))
          = (c * 26) * ↑(pauliCoeff P (Fin.cons p0 s)) := by ring
        _ = ↑(pauliCoeff P (Fin.cons p0 s)) * ↑(pauliCoeff P (Fin.cons p0 s)) := by rw [htr']
        _ = (pauliCoeff P (Fin.cons p0 s) : ℂ) ^ 2 := by ring
    have hre := congr_arg Complex.re hkl2
    have hcoe1 : ((26 : ℂ) * (P * pauliMat (Fin.cons p0 s) * P * pauliMat (Fin.cons p0 s)).trace).re =
        (26 : ℝ) * ((P * pauliMat (Fin.cons p0 s) * P * pauliMat (Fin.cons p0 s)).trace).re := by
      change (((26 : ℝ) : ℂ) * _).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcoe2 : ((pauliCoeff P (Fin.cons p0 s) : ℂ) ^ 2).re = (pauliCoeff P (Fin.cons p0 s)) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hcoe1, hcoe2] at hre; exact hre

/-! ### Part 3: Exact `Tr(T_j²)` and `Tr(T_j³)` for ALL `j : Fin 7` (Giving All 4 `exact_TrT*` Equalities) -/

private lemma trace_mul_tensorId {n : ℕ} (j : Fin (n + 1))
    (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    (P * tensorId j M).trace = (partialTrace j P * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace, tensorId, Matrix.of_apply]
  let e : Bool × QubitIdx n ≃ QubitIdx (n + 1) :=
    Equiv.mk (fun bx => j.insertNth bx.1 bx.2) (fun x => (x j, j.removeNth x))
      (fun ⟨b, x⟩ => by ext <;> simp)
      (fun x => by simp)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hterm : ∀ b : Bool,
      (∑ y : QubitIdx (n + 1), P (j.insertNth b u) y *
        (if y j = b then M (j.removeNth y) u else 0)) =
      ∑ v : QubitIdx n, P (j.insertNth b u) (j.insertNth b v) * M v u := fun b => by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun v _ => by simp [e]
    · intro b' _ hne; refine Finset.sum_eq_zero fun v _ => by simp [e, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e, Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]

/-- From `scaledPartialTrace_cubic` (`T_j³ - 2 T_j² + (1 - r_j²) T_j = 0`):
`Tr(T_j²) = 2K (1 + r_j²)` and `Tr(T_j³) = 2K (1 + 3 r_j²)` for EVERY `j : Fin (n + 1)`! -/
lemma scaledPartialTrace_sq_and_cube_trace {n K : ℕ} {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : IsQuantumCode (n + 1) K P) (hK : K ≠ 0) (j : Fin (n + 1)) :
    ((scaledPartialTrace j P * scaledPartialTrace j P).trace).re =
      2 * (K : ℝ) * (1 + blochNormSq P K j) ∧
    ((scaledPartialTrace j P * scaledPartialTrace j P * scaledPartialTrace j P).trace).re =
      2 * (K : ℝ) * (1 + 3 * blochNormSq P K j) := by
  have hT_sq : ((scaledPartialTrace j P * scaledPartialTrace j P).trace).re =
      2 * (K : ℝ) * (1 + blochNormSq P K j) := by
    have hdep := depolarize_eq_tensorId_partialTrace j P
    have hT_ten : tensorId j (scaledPartialTrace j P) =
        ∑ p : Fin 4, pauliMat (singleAt j p) * P * pauliMat (singleAt j p) := hdep.symm
    have htr_T2 : (scaledPartialTrace j P * scaledPartialTrace j P).trace =
        (2 : ℂ) * (P * tensorId j (scaledPartialTrace j P)).trace := by
      rw [trace_mul_tensorId j P (scaledPartialTrace j P), scaledPartialTrace, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
    have hmul : (P * tensorId j (scaledPartialTrace j P)).trace =
        (K : ℂ) + ∑ p : Fin 3, ((pauliCoeff P (weight1Pauli j p) : ℂ) ^ 2 / (K : ℂ)) := by
      rw [hT_ten, Matrix.mul_sum, Matrix.trace_sum, Fin.sum_univ_succ]
      have h0 : (P * (pauliMat (singleAt j 0) * P * pauliMat (singleAt j 0))).trace = (K : ℂ) := by
        have hs0 : singleAt j (0 : Fin 4) = 0 := by funext q; simp [singleAt, Function.update]
        rw [hs0, pauliMat_zero, Matrix.one_mul, Matrix.mul_one, hP.idempotent, hP.trace_eq]
      rw [h0]; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      change (P * (pauliMat (weight1Pauli j p) * P * pauliMat (weight1Pauli j p))).trace = _
      obtain ⟨c, hc⟩ := hP.kl (weight1Pauli j p) (pauliWeight_weight1Pauli j p)
      have htrc := congr_arg Matrix.trace hc
      rw [Matrix.trace_smul, smul_eq_mul, hP.trace_eq, Matrix.trace_mul_cycle, hP.idempotent,
        trace_mul_pauliMat_eq_coe hP.hermitian] at htrc
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK
      have hc_eq : c = (pauliCoeff P (weight1Pauli j p) : ℂ) / (K : ℂ) := eq_div_of_mul_eq hK_ne htrc.symm
      calc (P * (pauliMat (weight1Pauli j p) * P * pauliMat (weight1Pauli j p))).trace
          = ((P * pauliMat (weight1Pauli j p) * P) * pauliMat (weight1Pauli j p)).trace := by simp only [Matrix.mul_assoc]
        _ = (c • (P * pauliMat (weight1Pauli j p))).trace := by rw [hc, Matrix.smul_mul]
        _ = c * (pauliCoeff P (weight1Pauli j p) : ℂ) := by
              rw [Matrix.trace_smul, smul_eq_mul, trace_mul_pauliMat_eq_coe hP.hermitian]
        _ = (pauliCoeff P (weight1Pauli j p) : ℂ) ^ 2 / (K : ℂ) := by rw [hc_eq]; ring
    rw [htr_T2, hmul]
    have hcoe : (2 : ℂ) * ((K : ℂ) + ∑ p : Fin 3, (pauliCoeff P (weight1Pauli j p) : ℂ) ^ 2 / (K : ℂ)) =
        (((2 * (K : ℝ) * (1 + blochNormSq P K j) : ℝ)) : ℂ) := by
      unfold blochNormSq
      have hs : (∑ p : Fin 3, ((pauliCoeff P (weight1Pauli j p) / (K : ℝ)) ^ 2 : ℝ)) * (2 * (K : ℝ)) =
          ∑ p : Fin 3, (2 : ℝ) * ((pauliCoeff P (weight1Pauli j p)) ^ 2 / (K : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by
          have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK; field_simp [hKR]
      have hsC : (2 : ℂ) * ((K : ℂ) + ∑ p : Fin 3, (pauliCoeff P (weight1Pauli j p) : ℂ) ^ 2 / (K : ℂ)) =
          ((2 * (K : ℝ) + ∑ p : Fin 3, 2 * ((pauliCoeff P (weight1Pauli j p)) ^ 2 / (K : ℝ)) : ℝ) : ℂ) := by
        rw [mul_add, Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum]
        congr 1; · push_cast; rfl
        · refine Finset.sum_congr rfl fun p _ => by push_cast; rfl
      rw [hsC]; congr 1; linarith only [hs]
    rw [hcoe, Complex.ofReal_re]
  refine ⟨hT_sq, ?_⟩
  have hcub := scaledPartialTrace_cubic hP hK j
  set T := scaledPartialTrace j P
  have htr3 : (T * T * T).trace = (2 : ℂ) * (T * T).trace - (((1 - blochNormSq P K j : ℝ) : ℂ)) * T.trace := by
    have h0 := congr_arg Matrix.trace hcub
    simp only [mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_zero, ← Matrix.mul_assoc] at h0
    linear_combination h0
  have htr1 : T.trace = (2 * (K : ℂ)) := by
    change (scaledPartialTrace j P).trace = _
    rw [scaledPartialTrace, Matrix.trace_smul, smul_eq_mul, partialTrace_trace, hP.trace_eq]
  rw [htr3, htr1]
  have hre := Complex.sub_re ((2 : ℂ) * (T * T).trace) ((((1 - blochNormSq P K j : ℝ) : ℂ)) * (2 * (K : ℂ)))
  rw [hre]
  have hre1 : ((2 : ℂ) * (T * T).trace).re = 2 * ((T * T).trace).re := by
    change (((2 : ℝ) : ℂ) * _).re = _; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre2 : ((((1 - blochNormSq P K j : ℝ) : ℂ)) * (2 * (K : ℂ))).re = (1 - blochNormSq P K j) * (2 * (K : ℝ)) := by
    have h2K : (2 * (K : ℂ)) = (((2 * (K : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [h2K, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre1, hre2, hT_sq]; ring

/-! ### Part 4: `xy_diag_w0..6` (7) and `xy_wt0_xx` (7) -/

theorem eq_xy_diag {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) {w : ℕ} (hw : w ≤ 6) :
    (gmult (6 - w, w, 0, 0, 0) : ℝ) * xFull P (vXX (6 - w, w, 0, 0, 0)) =
      (13 : ℝ) * weightAXY P w := by
  have hsum6 : tuple5Sum (6 - w, w, 0, 0, 0) = 6 := by simp [tuple5Sum]; omega
  rw [← zXX_eq_xFull P hsum6 rfl, zXX]
  have hgne : (gmult (6 - w, w, 0, 0, 0) : ℝ) ≠ 0 := by
    have := gmult_pos_of_sum6 hsum6; exact_mod_cast (by omega : gmult (6 - w, w, 0, 0, 0) ≠ 0)
  rw [mul_div_cancel₀ _ hgne]
  unfold rawXX rawXXGen weightAXY
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hwt : pauliWeight p = w
  · rw [if_pos hwt, Finset.sum_eq_single p]
    · have ht := (pairTuple_diag_iff hw p p).mpr ⟨rfl, hwt⟩
      rw [if_pos ht, pairEps_self, pauliXor_self]
      have h0 : pauliCoeff P (Fin.cons (0 : Fin 4) (0 : PauliStr 6)) = 26 := by
        have h0' : Fin.cons (0 : Fin 4) (0 : PauliStr 6) = (0 : PauliStr 7) := by
          funext q; refine Fin.cases rfl (fun _ => rfl) q
        rw [h0', pauliCoeff, pauliMat_zero, Matrix.mul_one, hA.code.trace_eq]; norm_num
      rw [h0]; norm_num; ring
    · intro q _ hqp
      rw [if_neg (fun h => hqp ((pairTuple_diag_iff hw p q).mp h).1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hwt]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg (fun h => hwt ((pairTuple_diag_iff hw p q).mp h).2)]

theorem eq_xy_wt0_xx {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) {w : ℕ} (hw : w ≤ 6) :
    xFull P (vXX (6 - w, 0, 0, w, 0)) = 0 := by
  have hsum6 : tuple5Sum (6 - w, 0, 0, w, 0) = 6 := by simp [tuple5Sum]; omega
  rw [← zXX_eq_xFull P hsum6 rfl, zXX]
  have hraw0 : rawXX P (6 - w, 0, 0, w, 0) = 0 := by
    unfold rawXX rawXXGen
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases ht : pairTuple p q = (6 - w, 0, 0, w, 0)
    · rw [if_pos ht]
      have hp0 : p = 0 := by
        funext i
        have h1c : (Finset.univ.filter fun j : Fin 6 => pairType1 (p j) (q j) = 1).card = 0 := congr_arg (fun x => x.2.1) ht
        have h2c : (Finset.univ.filter fun j : Fin 6 => pairType1 (p j) (q j) = 2).card = 0 := congr_arg (fun x => x.2.2.1) ht
        have h4c : (Finset.univ.filter fun j : Fin 6 => pairType1 (p j) (q j) = 4).card = 0 := congr_arg (fun x => x.2.2.2.2) ht
        have hf : ∀ a b : Fin 4, a ≠ 0 → pairType1 a b = 1 ∨ pairType1 a b = 2 ∨ pairType1 a b = 4 := by decide
        by_contra hne
        rcases hf (p i) (q i) hne with h' | h' | h'
        · have : 0 < (Finset.univ.filter fun j : Fin 6 => pairType1 (p j) (q j) = 1).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩; omega
        · have : 0 < (Finset.univ.filter fun j : Fin 6 => pairType1 (p j) (q j) = 2).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩; omega
        · have : 0 < (Finset.univ.filter fun j : Fin 6 => pairType1 (p j) (q j) = 4).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩; omega
      have h1 : Fin.cons (1 : Fin 4) (0 : PauliStr 6) = weight1Pauli 0 0 := by
        funext r; refine Fin.cases ?_ ?_ r <;> simp [weight1Pauli, singleAt]
      have h2 : Fin.cons (2 : Fin 4) (0 : PauliStr 6) = weight1Pauli 0 1 := by
        funext r; refine Fin.cases ?_ ?_ r <;> simp [weight1Pauli, singleAt]
      rw [hp0, h1, h2, hA.c0_x, hA.c0_y]; ring
    · rw [if_neg ht]
  rw [hraw0, zero_div]

/-! ### Part 5: All 21 `idem7_I_unsimp_w`, `idem7_Z_unsimp_w`, `idem7_X_w` Equalities -/

/-- Master polymorphic idempotency identity on `n` qubits:
for any Hermitian idempotent `P² = P` and any `s : PauliStr n`,
`2^n * c_s(P)² = ∑_t (if even n4 then (-1)^{n4/2} ε(s, t) c_s(P) c_t(P) c_{s⊕t}(P) else 0)`. -/
theorem pauliCoeff_sq_idempotent {n : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hH : P.IsHermitian) (hId : P * P = P) (s : PauliStr n) :
    (2 : ℝ) ^ n * (pauliCoeff P s) ^ 2 =
      ∑ t : PauliStr n,
        if (pairTuple s t).2.2.2.2 % 2 = 0 then
          ((-1 : ℝ) ^ ((pairTuple s t).2.2.2.2 / 2)) * (pairEps s t : ℝ) *
            pauliCoeff P s * pauliCoeff P t * pauliCoeff P (pauliXor s t)
        else 0 := by
  have htr : (2 : ℂ) ^ n * (pauliCoeff P s : ℂ) =
      ∑ t : PauliStr n, (pauliCoeff P t : ℂ) * (pauliPhase s t * (pauliCoeff P (pauliXor s t) : ℂ)) := by
    have h1 : (P * P * pauliMat s).trace = (pauliCoeff P s : ℂ) := by
      rw [hId]; exact trace_mul_pauliMat_eq_coe hH s
    have h2 := congr_arg (fun X => (X * P * pauliMat s).trace) (pauli_expansion_hermitian hH)
    rw [h1] at h2
    rw [h2]
    have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ h2ne, one_mul,
      Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    apply congr_arg ((pauliCoeff P t : ℂ) * ·)
    calc (pauliMat t * P * pauliMat s).trace
        = (P * (pauliMat s * pauliMat t)).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = pauliPhase s t * (pauliCoeff P (pauliXor s t) : ℂ) := by
            rw [pauliMat_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              trace_mul_pauliMat_eq_coe hH]
  have hre : (2 : ℝ) ^ n * (pauliCoeff P s) ^ 2 =
      ∑ t : PauliStr n, ((pauliCoeff P s : ℂ) * ((pauliCoeff P t : ℂ) *
        (pauliPhase s t * (pauliCoeff P (pauliXor s t) : ℂ)))).re := by
    have hlhs : ((pauliCoeff P s : ℂ) * ((2 : ℂ) ^ n * (pauliCoeff P s : ℂ))).re =
        (2 : ℝ) ^ n * (pauliCoeff P s) ^ 2 := by
      have : (pauliCoeff P s : ℂ) * ((2 : ℂ) ^ n * (pauliCoeff P s : ℂ)) =
          (((2 : ℝ) ^ n * (pauliCoeff P s) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [← hlhs, htr, Finset.mul_sum, Complex.re_sum]
  rw [hre]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pauliPhase_eq_pow_I]
  set m := (pairTuple s t).2.2.2.2
  set r : ℝ := (pairEps s t : ℝ) * pauliCoeff P s * pauliCoeff P t * pauliCoeff P (pauliXor s t)
  have hpack : (pauliCoeff P s : ℂ) * ((pauliCoeff P t : ℂ) *
      (Complex.I ^ pairTypeCount 4 s t * (pairEps s t : ℂ) * (pauliCoeff P (pauliXor s t) : ℂ))) =
      Complex.I ^ m * (r : ℂ) := by
    change _ = Complex.I ^ pairTypeCount 4 s t * _; simp only [r]; push_cast; ring
  rw [hpack]
  by_cases hm : m % 2 = 0
  · rw [if_pos hm]
    have hI : Complex.I ^ m = (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by
      have hm2 : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm2]
      rw [pow_mul, Complex.I_sq]; push_cast; rfl
    rw [hI, ← Complex.ofReal_mul, Complex.ofReal_re]; simp only [r]; ring
  · rw [if_neg hm]
    have hm2 : m = 2 * (m / 2) + 1 := by omega
    have hI : Complex.I ^ m = Complex.I * (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hm2]
      rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; ring
    rw [hI, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re]
    simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, neg_eq_zero]
    exact Complex.ofReal_im _

private lemma pauliWeight_eq_pairTuple_fst {n : ℕ} (p q : PauliStr n) :
    pauliWeight p = (pairTuple p q).2.1 + (pairTuple p q).2.2.1 + (pairTuple p q).2.2.2.2 := by
  have h1 : ∀ a b : Fin 4, a ≠ 0 ↔ pairType1 a b = 1 ∨ pairType1 a b = 2 ∨ pairType1 a b = 4 := by decide
  unfold pauliWeight
  let S1 := Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 1
  let S2 := Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 2
  let S4 := Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 4
  have hunion : (Finset.univ.filter fun i : Fin n => p i ≠ 0) = (S1 ∪ S2) ∪ S4 := by
    ext i; simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1 (p i) (q i)]; tauto
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1' h2' => by
    have := (Finset.mem_filter.mp h1').2; have := (Finset.mem_filter.mp h2').2; omega
  have hd124 : Disjoint (S1 ∪ S2) S4 := Finset.disjoint_left.mpr fun i h12' h4' => by
    have := (Finset.mem_filter.mp h4').2
    rcases Finset.mem_union.mp h12' with h1' | h2'
    · have := (Finset.mem_filter.mp h1').2; omega
    · have := (Finset.mem_filter.mp h2').2; omega
  rw [hunion, Finset.card_union_of_disjoint hd124, Finset.card_union_of_disjoint hd12]; rfl

lemma pauliWeight_xor_eq_pairTuple {n : ℕ} (p q : PauliStr n) :
    pauliWeight (pauliXor p q) = (pairTuple p q).2.2.1 + (pairTuple p q).2.2.2.1 + (pairTuple p q).2.2.2.2 := by
  have h1 : ∀ a b : Fin 4, pauli1Xor a b ≠ 0 ↔ pairType1 a b = 2 ∨ pairType1 a b = 3 ∨ pairType1 a b = 4 := by decide
  unfold pauliWeight
  let S2 := Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 2
  let S3 := Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 3
  let S4 := Finset.univ.filter fun i : Fin n => pairType1 (p i) (q i) = 4
  have hunion : (Finset.univ.filter fun i : Fin n => pauliXor p q i ≠ 0) = (S2 ∪ S3) ∪ S4 := by
    ext i
    simp only [S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    change pauli1Xor (p i) (q i) ≠ 0 ↔ _
    rw [h1 (p i) (q i)]; tauto
  have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun i h2' h3' => by
    have := (Finset.mem_filter.mp h2').2; have := (Finset.mem_filter.mp h3').2; omega
  have hd234 : Disjoint (S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun i h23' h4' => by
    have := (Finset.mem_filter.mp h4').2
    rcases Finset.mem_union.mp h23' with h2' | h3'
    · have := (Finset.mem_filter.mp h2').2; omega
    · have := (Finset.mem_filter.mp h3').2; omega
  rw [hunion, Finset.card_union_of_disjoint hd234, Finset.card_union_of_disjoint hd23]; rfl

private lemma pairTuple_cons_n4 {n : ℕ} (a b : Fin 4) (p q : PauliStr n) :
    (pairTuple (Fin.cons a p) (Fin.cons b q)).2.2.2.2 =
      (pairTuple p q).2.2.2.2 + (if pairType1 a b = 4 then 1 else 0) := by
  have h := pairTuple_cons a b p q
  exact congr_arg (fun t : Tuple5 => t.2.2.2.2) h

private lemma s12Tuple6_even (i : Fin 80) : (s12Tuple6 i).2.2.2.2 % 2 = 0 := by
  fin_cases i <;> decide

private lemma s12Tuple6_le (i : Fin 80) : (s12Tuple6 i).2.2.1 ≤ (s12Tuple6 i).2.2.2.1 := by
  fin_cases i <;> decide

private lemma toS12Idx6_s12Tuple6 (i : Fin 80) : toS12Idx6 (s12Tuple6 i) = i := by
  fin_cases i <;> decide

private lemma allEven6_toS12_card (i : Fin 80) :
    (allEven6.filter (fun t => toS12Idx6 t = i)).card =
      if (s12Tuple6 i).2.2.1 < (s12Tuple6 i).2.2.2.1 then 2 else 1 := by
  rcases hi : s12Tuple6 i with ⟨a0, a1, a2, a3, a4⟩
  have hsum := s12List6_sum6 i; have hev := s12Tuple6_even i; have hle := s12Tuple6_le i
  rw [hi] at hsum hev hle
  have hset : allEven6.filter (fun t => toS12Idx6 t = i) =
      ({(a0, a1, a2, a3, a4), (a0, a1, a3, a2, a4)} : Finset Tuple5) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ht6, hidx⟩
      obtain ⟨hb6, hbev⟩ := allEven6_props ht6
      have hs := s12Tuple6_toS12Idx6 hb6 hbev
      rw [hidx, hi] at hs
      rcases t with ⟨b0, b1, b2, b3, b4⟩
      unfold sort2 at hs
      split_ifs at hs with h23
      · left; exact hs.symm
      · right; simp only [Prod.mk.injEq] at hs ⊢; exact ⟨hs.1.symm, hs.2.1.symm, hs.2.2.2.1.symm, hs.2.2.1.symm, hs.2.2.2.2.symm⟩
    · rintro (rfl | rfl)
      · exact ⟨mem_allEven6_of_sum6 hsum hev, by rw [← hi]; exact toS12Idx6_s12Tuple6 i⟩
      · have hsum' : tuple5Sum (a0, a1, a3, a2, a4) = 6 := by simp [tuple5Sum] at hsum ⊢; omega
        refine ⟨mem_allEven6_of_sum6 hsum' hev, ?_⟩
        have hs := s12Tuple6_toS12Idx6 hsum' hev
        have hsort : (a0, a1, (sort2 a3 a2).1, (sort2 a3 a2).2, a4) = s12Tuple6 i := by
          rw [hi]; unfold sort2; split_ifs with h32
          · have : a2 = a3 := by dsimp only at hle; omega
            subst this; rfl
          · rfl
        rw [hsort] at hs
        have hinj : ∀ j k : Fin 80, s12Tuple6 j = s12Tuple6 k → j = k := by
          intro j k h; rw [← toS12Idx6_s12Tuple6 j, ← toS12Idx6_s12Tuple6 k, h]
        exact hinj _ _ hs
  rw [hset]
  by_cases hlt : a2 < a3
  · rw [if_pos hlt, Finset.card_pair]
    intro heq; simp only [Prod.mk.injEq] at heq; omega
  · rw [if_neg hlt]
    have heq : a2 = a3 := by dsimp only at hle; omega
    subst heq; simp

/-- Exact `idem7_I_unsimp_w` (`w ∈ 0..6`, 7 equalities)! -/
theorem eq_idem7_I {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (w : ℕ) :
    (128 : ℝ) * weightAI P w =
      (∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
          (∑ col : Fin 375, ((yIZCoeff false false false t col + yIZCoeff false true true t col : ℚ) : ℝ) * xFull P col)) +
      (∑ i : Fin 80,
        let t := s12Tuple6 i
        if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then
          (2 * (if t.2.2.1 < t.2.2.2.1 then (2 : ℝ) else 1) * (gmult t : ℝ)) * xFull P (vXX t)
        else 0) := by
  have hsum : (128 : ℝ) * weightAI P w =
      ∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ b : Fin 4, ∑ g : PauliStr 6,
          if (pairTuple (Fin.cons 0 f) (Fin.cons b g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 0 f) (Fin.cons b g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 0 f) (Fin.cons b g) : ℝ) *
              pauliCoeff P (Fin.cons 0 f) * pauliCoeff P (Fin.cons b g) *
              pauliCoeff P (Fin.cons b (pauliXor f g))
          else 0 := by
    unfold weightAI; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hid := pauliCoeff_sq_idempotent hA.code.hermitian hA.code.idempotent (Fin.cons 0 f)
    norm_num at hid; rw [hid]
    let e : Fin 4 × PauliStr 6 ≃ PauliStr 7 :=
      Equiv.mk (fun x => Fin.cons x.1 x.2) (fun s => (s 0, fun i => s i.succ))
        (fun x => by ext <;> simp) (fun s => by funext q; refine Fin.cases ?_ ?_ q <;> simp)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => ?_
    have hxor : pauliXor (Fin.cons (0 : Fin 4) f) (Fin.cons b g) = Fin.cons b (pauliXor f g) := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [pauliXor, pauli1Xor]
    dsimp only [e, Equiv.coe_fn_mk]; rw [hxor]
  rw [hsum]
  have heps0 : ∀ (b : Fin 4) (f g : PauliStr 6), pairEps (Fin.cons 0 f) (Fin.cons b g) = pairEps f g := fun b f g => by
    simp [pairEps, Fin.prod_univ_succ, pairEps1]
  have hn40 : ∀ (b : Fin 4) (f g : PauliStr 6), (pairTuple (Fin.cons 0 f) (Fin.cons b g)).2.2.2.2 = (pairTuple f g).2.2.2.2 := fun b f g => by
    rw [pairTuple_cons_n4]; have : pairType1 0 b ≠ 4 := by fin_cases b <;> decide
    simp [this]
  simp_rw [heps0, hn40]
  have h4split : ∀ (F : PauliStr 6 → Fin 4 → ℝ),
      (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), ∑ b : Fin 4, F f b) =
      ((∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 0) +
       (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 3)) +
      ((∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 1) +
       (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 2)) := fun F => by
    simp_rw [Fin.sum_univ_four, Finset.sum_add_distrib]; ring
  rw [h4split]
  -- Group `(b = 0) + (b = 3)` and `(b = 1) + (b = 2)`!
  have hIZ : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              pauliCoeff P (Fin.cons 0 f) * pauliCoeff P (Fin.cons 0 g) * pauliCoeff P (Fin.cons 0 (pauliXor f g))
          else 0) +
      (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              pauliCoeff P (Fin.cons 0 f) * pauliCoeff P (Fin.cons 3 g) * pauliCoeff P (Fin.cons 3 (pauliXor f g))
          else 0) =
      ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
          (∑ col : Fin 375, ((yIZCoeff false false false t col + yIZCoeff false true true t col : ℚ) : ℝ) * xFull P col) := by
    -- Partition `(f, g)` by `t = pairTuple f g`!
    have hpart : ∀ (a2 a3 : Bool),
        (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 0 f) *
                pauliCoeff P (Fin.cons (if a2 then 3 else 0) g) *
                pauliCoeff P (Fin.cons (if a3 then 3 else 0) (pauliXor f g))
            else 0) =
        ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
          (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            ∑ col : Fin 375, (yIZCoeff false a2 a3 t col : ℝ) * xFull P col := by
      intro a2 a3
      have hterm : ∀ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
          (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            ∑ col : Fin 375, (yIZCoeff false a2 a3 t col : ℝ) * xFull P col =
          ∑ f : PauliStr 6, ∑ g : PauliStr 6,
            if pairTuple f g = t then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 0 f) *
                pauliCoeff P (Fin.cons (if a2 then 3 else 0) g) *
                pauliCoeff P (Fin.cons (if a3 then 3 else 0) (pauliXor f g))
            else 0 := by
        intro t ht
        obtain ⟨h6, hev⟩ := allEven6_props (Finset.mem_filter.mp ht).1
        rw [← normMoment3_IZ_eq P false a2 a3 h6 hev, normMoment3]
        have hmn : (multinom5 t : ℝ) ≠ 0 := by have := multinom5_pos_of_sum6 h6; exact_mod_cast (by omega : multinom5 t ≠ 0)
        have hcancel : (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            (rawMoment3 (T1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) t / (multinom5 t : ℝ)) =
            ((-1 : ℝ) ^ (t.2.2.2.2 / 2) / 8) * rawMoment3 (T1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) t := by
          field_simp [hmn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcancel]; unfold rawMoment3; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h : pairTuple f g = t
        · rw [if_pos h, if_pos h, h]
          cases a2 <;> cases a3 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, pauliCoeff_T1, pauliCoeff_S1] <;> ring
        · rw [if_neg h, if_neg h, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm (s := allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
          (t := (Finset.univ : Finset (PauliStr 6)))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm (s := allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
          (t := (Finset.univ : Finset (PauliStr 6)))]
      by_cases hfw : pauliWeight f = w
      · rw [if_pos hfw]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hev : (pairTuple f g).2.2.2.2 % 2 = 0
        · rw [if_pos hev]
          have hmem : pairTuple f g ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w) :=
            Finset.mem_filter.mpr ⟨mem_allEven6_of_sum6 (tuple5Sum_funCounts (pairProfile f g)) hev,
              by rw [← pauliWeight_eq_pairTuple_fst, hfw]⟩
          symm; rw [Finset.sum_eq_single (pairTuple f g)]
          · rw [if_pos rfl]
          · intro t _ hne; exact if_neg hne.symm
          · intro h; exact absurd hmem h
        · rw [if_neg hev]; symm
          refine Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t =>
            hev (heq.symm ▸ (allEven6_props (Finset.mem_filter.mp ht).1).2)
      · rw [if_neg hfw]; symm
        refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t => hfw ?_
        rw [pauliWeight_eq_pairTuple_fst f g, heq]; exact (Finset.mem_filter.mp ht).2
    have h00 := hpart false false; have h11 := hpart true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00 h11
    rw [h00, h11, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun col _ => by rw [Rat.cast_add, add_mul])
  have hXY : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              pauliCoeff P (Fin.cons 0 f) * pauliCoeff P (Fin.cons 1 g) * pauliCoeff P (Fin.cons 1 (pauliXor f g))
          else 0) +
      (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              pauliCoeff P (Fin.cons 0 f) * pauliCoeff P (Fin.cons 2 g) * pauliCoeff P (Fin.cons 2 (pauliXor f g))
          else 0) =
      ∑ i : Fin 80,
        let t := s12Tuple6 i
        if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then
          (2 * (if t.2.2.1 < t.2.2.2.1 then (2 : ℝ) else 1) * (gmult t : ℝ)) * xFull P (vXX t)
        else 0 := by
    -- Reindex `(f, g) ↦ (g, f⊕g)`: `f = p⊕q` has weight `n2 + n3 + n4`, and `c_{0::f} (c_{1::g} c_{1::f⊕g} + c_{2::g} c_{2::f⊕g})` is `2 * rawXX`!
    have hreidx : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 0 f) *
                (pauliCoeff P (Fin.cons 1 g) * pauliCoeff P (Fin.cons 1 (pauliXor f g)) +
                 pauliCoeff P (Fin.cons 2 g) * pauliCoeff P (Fin.cons 2 (pauliXor f g)))
            else 0) =
        2 * ∑ t ∈ allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w), rawXX P t := by
      rw [Finset.sum_filter]
      have hpush : (∑ f : PauliStr 6, if pauliWeight f = w then
            ∑ g : PauliStr 6,
              if (pairTuple f g).2.2.2.2 % 2 = 0 then
                ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                  pauliCoeff P (Fin.cons 0 f) *
                  (pauliCoeff P (Fin.cons 1 g) * pauliCoeff P (Fin.cons 1 (pauliXor f g)) +
                   pauliCoeff P (Fin.cons 2 g) * pauliCoeff P (Fin.cons 2 (pauliXor f g)))
              else 0
          else 0) =
          ∑ fg : PauliStr 6 × PauliStr 6,
            if pauliWeight fg.1 = w then
              if (pairTuple fg.1 fg.2).2.2.2.2 % 2 = 0 then
                ((-1 : ℝ) ^ ((pairTuple fg.1 fg.2).2.2.2.2 / 2)) * (pairEps fg.1 fg.2 : ℝ) *
                  pauliCoeff P (Fin.cons 0 fg.1) *
                  (pauliCoeff P (Fin.cons 1 fg.2) * pauliCoeff P (Fin.cons 1 (pauliXor fg.1 fg.2)) +
                   pauliCoeff P (Fin.cons 2 fg.2) * pauliCoeff P (Fin.cons 2 (pauliXor fg.1 fg.2)))
              else 0
            else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ => by by_cases h : pauliWeight f = w <;> simp [h]
      rw [hpush]
      let e : PauliStr 6 × PauliStr 6 ≃ PauliStr 6 × PauliStr 6 :=
        Equiv.mk (fun fg => (fg.2, pauliXor fg.1 fg.2)) (fun pq => (pauliXor pq.1 pq.2, pq.1))
          (fun ⟨f, g⟩ => by ext1; simp only; rw [pauliXor_comm g, pauliXor_assoc, pauliXor_self, pauliXor_zero_right]; rfl)
          (fun ⟨p, q⟩ => by ext1; rfl; simp only; rw [pauliXor_comm p q, pauliXor_assoc, pauliXor_self, pauliXor_zero_right])
      have heq1 : (∑ fg : PauliStr 6 × PauliStr 6,
          if pauliWeight fg.1 = w then
            if (pairTuple fg.1 fg.2).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple fg.1 fg.2).2.2.2.2 / 2)) * (pairEps fg.1 fg.2 : ℝ) *
                pauliCoeff P (Fin.cons 0 fg.1) *
                (pauliCoeff P (Fin.cons 1 fg.2) * pauliCoeff P (Fin.cons 1 (pauliXor fg.1 fg.2)) +
                 pauliCoeff P (Fin.cons 2 fg.2) * pauliCoeff P (Fin.cons 2 (pauliXor fg.1 fg.2)))
            else 0
          else 0) =
          ∑ pq : PauliStr 6 × PauliStr 6,
            if pauliWeight (pauliXor pq.1 pq.2) = w ∧ (pairTuple pq.1 pq.2).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple pq.1 pq.2).2.2.2.2 / 2)) * (pairEps pq.1 pq.2 : ℝ) *
                (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 1 pq.2) +
                 pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 2 pq.2)) *
                pauliCoeff P (Fin.cons 0 (pauliXor pq.1 pq.2))
            else 0 := by
        refine Fintype.sum_equiv e _ _ fun ⟨f, g⟩ => ?_
        simp only [e, Equiv.coe_fn_mk]
        have hxor : pauliXor g (pauliXor f g) = f := by
          rw [pauliXor_comm f g, ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
        have hn4 : (pairTuple g (pauliXor f g)).2.2.2.2 = (pairTuple f g).2.2.2.2 := by
          rw [pauliXor_comm f g, pairTuple_xor, pairTuple_swap]
        have heps : (pairTuple f g).2.2.2.2 % 2 = 0 → pairEps g (pauliXor f g) = pairEps f g := fun hev => by
          rw [pauliXor_comm f g, pairEps_xor, pairEps_swap, pairTuple_swap]
          obtain ⟨k, hk⟩ := Nat.even_iff.mpr hev
          have : (-1 : ℤ) ^ (pairTuple f g).2.2.2.2 = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
          simp [this]
        rw [hxor, hn4]
        by_cases hfw : pauliWeight f = w
        · by_cases hev : (pairTuple f g).2.2.2.2 % 2 = 0
          · rw [if_pos hfw, if_pos hev, if_pos ⟨hfw, hev⟩, heps hev]; ring
          · rw [if_pos hfw, if_neg hev, if_neg (fun h => hev h.2)]
        · rw [if_neg hfw, if_neg (fun h => hfw h.1)]
      rw [heq1, Finset.mul_sum]
      -- Partition `∑ pq` by `t = pairTuple pq.1 pq.2`!
      have hpart : ∀ t ∈ allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w),
          2 * rawXX P t = ∑ pq : PauliStr 6 × PauliStr 6,
            if pairTuple pq.1 pq.2 = t then
              ((-1 : ℝ) ^ ((pairTuple pq.1 pq.2).2.2.2.2 / 2)) * (pairEps pq.1 pq.2 : ℝ) *
                (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 1 pq.2) +
                 pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 2 pq.2)) *
                pauliCoeff P (Fin.cons 0 (pauliXor pq.1 pq.2))
            else 0 := fun t _ => by
        unfold rawXX rawXXGen
        rw [← Fintype.sum_prod_type (fun pq : PauliStr 6 × PauliStr 6 =>
          if pairTuple pq.1 pq.2 = t then
            (1 / 2 : ℝ) * (-1 : ℝ) ^ (t.2.2.2.2 / 2) * (pairEps pq.1 pq.2 : ℝ) *
              (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 1 pq.2) +
               pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 2 pq.2)) *
              pauliCoeff P (Fin.cons 0 (pauliXor pq.1 pq.2))
          else 0), Finset.mul_sum]
        refine Finset.sum_congr rfl fun pq _ => ?_
        by_cases h : pairTuple pq.1 pq.2 = t
        · rw [if_pos h, if_pos h, h]; ring
        · rw [if_neg h, if_neg h, mul_zero]
      rw [Finset.sum_congr rfl hpart]
      rw [Finset.sum_comm (s := allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w))
          (t := (Finset.univ : Finset (PauliStr 6 × PauliStr 6)))]
      refine Finset.sum_congr rfl fun pq _ => ?_
      by_cases hcond : pauliWeight (pauliXor pq.1 pq.2) = w ∧ (pairTuple pq.1 pq.2).2.2.2.2 % 2 = 0
      · rw [if_pos hcond]
        have hmem : pairTuple pq.1 pq.2 ∈ allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w) :=
          Finset.mem_filter.mpr ⟨mem_allEven6_of_sum6 (tuple5Sum_funCounts (pairProfile pq.1 pq.2)) hcond.2,
            by rw [← pauliWeight_xor_eq_pairTuple, hcond.1]⟩
        symm; rw [Finset.sum_eq_single (pairTuple pq.1 pq.2)]
        · rw [if_pos rfl]
        · intro t _ hne; exact if_neg hne.symm
        · intro h; exact absurd hmem h
      · rw [if_neg hcond]; symm
        refine Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple pq.1 pq.2 = t => hcond ?_
        have htm := Finset.mem_filter.mp ht
        exact ⟨by rw [pauliWeight_xor_eq_pairTuple, heq, htm.2], heq.symm ▸ (allEven6_props htm.1).2⟩
    have hadd : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 0 f) * pauliCoeff P (Fin.cons 1 g) * pauliCoeff P (Fin.cons 1 (pauliXor f g))
            else 0) +
        (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 0 f) * pauliCoeff P (Fin.cons 2 g) * pauliCoeff P (Fin.cons 2 (pauliXor f g))
            else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 0 f) *
                (pauliCoeff P (Fin.cons 1 g) * pauliCoeff P (Fin.cons 1 (pauliXor f g)) +
                 pauliCoeff P (Fin.cons 2 g) * pauliCoeff P (Fin.cons 2 (pauliXor f g)))
            else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
    rw [hadd, hreidx]
    have hraw_x : ∀ t ∈ allEven6, rawXX P t = (gmult t : ℝ) * xFull P (vXX t) := fun t ht => by
      obtain ⟨h6, hev⟩ := allEven6_props ht
      rw [← zXX_eq_xFull P h6 hev, zXX]
      have hgne : (gmult t : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 h6; exact_mod_cast (by omega : gmult t ≠ 0)
      exact (mul_div_cancel₀ _ hgne).symm
    have hgrp80 : ∀ (G : Fin 80 → ℝ),
        (∑ t ∈ allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w), G (toS12Idx6 t)) =
        ∑ i : Fin 80,
          if (s12Tuple6 i).2.2.1 + (s12Tuple6 i).2.2.2.1 + (s12Tuple6 i).2.2.2.2 = w then
            (if (s12Tuple6 i).2.2.1 < (s12Tuple6 i).2.2.2.1 then (2 : ℝ) else 1) * G i
          else 0 := by
      intro G
      have hcard_pre : ∀ i : Fin 80,
          ((allEven6.filter (fun t => toS12Idx6 t = i)).card : ℝ) =
            if (s12Tuple6 i).2.2.1 < (s12Tuple6 i).2.2.2.1 then (2 : ℝ) else 1 := fun i => by
        rw [allEven6_toS12_card i]; split_ifs <;> norm_num
      have hwt_inv : ∀ t ∈ allEven6,
          t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 =
            (s12Tuple6 (toS12Idx6 t)).2.2.1 + (s12Tuple6 (toS12Idx6 t)).2.2.2.1 + (s12Tuple6 (toS12Idx6 t)).2.2.2.2 := by
        intro t ht
        obtain ⟨h6, hev⟩ := allEven6_props ht
        rw [s12Tuple6_toS12Idx6 h6 hev]
        unfold sort2; split_ifs <;> dsimp only <;> omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := toS12Idx6) (t := (Finset.univ : Finset (Fin 80)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiw : (s12Tuple6 i).2.2.1 + (s12Tuple6 i).2.2.2.1 + (s12Tuple6 i).2.2.2.2 = w
      · rw [if_pos hiw, ← hcard_pre i]
        have hflt : (allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w)).filter (fun t => toS12Idx6 t = i) =
            allEven6.filter (fun t => toS12Idx6 t = i) := by
          ext t; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨ht, _⟩, hi⟩ => ⟨ht, hi⟩, fun ⟨ht, hi⟩ => ⟨⟨ht, by rw [hwt_inv t ht, hi, hiw]⟩, hi⟩⟩
        rw [hflt, Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
          Finset.sum_const, nsmul_eq_mul]
      · rw [if_neg hiw]
        refine Finset.sum_eq_zero fun t ht => ?_
        have h1 := Finset.mem_filter.mp ht
        have h2 := Finset.mem_filter.mp h1.1
        exfalso; apply hiw; rw [← h1.2, ← hwt_inv t h2.1, h2.2]
    have hgm_eq : ∀ t ∈ allEven6, gmult t = gmult (s12Tuple6 (toS12Idx6 t)) := fun t ht => by
      obtain ⟨h6, hev⟩ := allEven6_props ht
      rw [s12Tuple6_toS12Idx6 h6 hev]
      unfold sort2; split_ifs
      · rfl
      · exact (gmult_perm23 _ _ _ _ _).symm
    have hvxx_eq : ∀ t ∈ allEven6, vXX t = vXX (s12Tuple6 (toS12Idx6 t)) := fun t _ => by
      simp only [vXX, toS12Idx6_s12Tuple6]
    have hstep : (∑ t ∈ allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w), rawXX P t) =
        ∑ t ∈ allEven6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w),
          (gmult (s12Tuple6 (toS12Idx6 t)) : ℝ) * xFull P (vXX (s12Tuple6 (toS12Idx6 t))) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht6 := (Finset.mem_filter.mp ht).1
      rw [hraw_x t ht6, hgm_eq t ht6, hvxx_eq t ht6]
    rw [hstep, hgrp80 (fun i => (gmult (s12Tuple6 i) : ℝ) * xFull P (vXX (s12Tuple6 i))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hw' : (s12Tuple6 i).2.2.1 + (s12Tuple6 i).2.2.2.1 + (s12Tuple6 i).2.2.2.2 = w
    · rw [if_pos hw', if_pos hw']; ring
    · rw [if_neg hw', if_neg hw', mul_zero]
  rw [hIZ, hXY]

/-- Exact list of all odd-`n4` 6-qubit tuples `(n0, n1, n2, n3, n4)`. -/
def allOdd6List : List Tuple5 :=
  (List.range 7).flatMap fun n4 =>
    if n4 % 2 = 0 then []
    else (List.range (7 - n4)).flatMap fun n0 =>
      (List.range (7 - n4 - n0)).flatMap fun n1 =>
        (List.range (7 - n4 - n0 - n1)).map fun n2 =>
          (n0, n1, n2, 6 - n4 - n0 - n1 - n2, n4)

def allOdd6 : Finset Tuple5 := allOdd6List.toFinset

lemma mem_allOdd6_of_sum6 {t : Tuple5} (hsum : tuple5Sum t = 6) (hodd : t.2.2.2.2 % 2 = 1) :
    t ∈ allOdd6 := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum; simp only [] at hodd
  have hf : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 6 → a4.1 % 2 = 1 →
      (a0.1, a1.1, a2.1, a3.1, a4.1) ∈ allOdd6List := by decide
  exact List.mem_toFinset.mpr (hf ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum hodd)

lemma allOdd6_props {t : Tuple5} (ht : t ∈ allOdd6) :
    tuple5Sum t = 6 ∧ t.2.2.2.2 % 2 = 1 := by
  have hmem : t ∈ allOdd6List := List.mem_toFinset.mp ht
  have hall : allOdd6List.all (fun u => decide (tuple5Sum u = 6 ∧ u.2.2.2.2 % 2 = 1)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall t hmem)

private lemma mxyTuple6_odd (i : Fin 50) : (mxyTuple6 i).2.2.2.2 % 2 = 1 := by fin_cases i <;> decide
private lemma mxyTuple6_le (i : Fin 50) : (mxyTuple6 i).2.2.1 ≤ (mxyTuple6 i).2.2.2.1 := by fin_cases i <;> decide
private lemma toMxyIdx6_mxyTuple6 (i : Fin 50) : toMxyIdx6 (mxyTuple6 i) = i := by fin_cases i <;> decide

private lemma allOdd6_toMxy_set (i : Fin 50) :
    let t := mxyTuple6 i
    allOdd6.filter (fun u => toMxyIdx6 u = i) = ({t, (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)} : Finset Tuple5) := by
  rcases hi : mxyTuple6 i with ⟨a0, a1, a2, a3, a4⟩
  have hsum := mxyList6_sum6 i; have hodd := mxyTuple6_odd i; have hle := mxyTuple6_le i
  rw [hi] at hsum hodd hle
  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu6, hidx⟩
    obtain ⟨hb6, hbodd⟩ := allOdd6_props hu6
    have hs := mxyTuple6_toMxyIdx6 hb6 hbodd
    rw [hidx, hi] at hs
    rcases u with ⟨b0, b1, b2, b3, b4⟩
    unfold sort2 at hs
    split_ifs at hs with h23
    · left; exact hs.symm
    · right; simp only [Prod.mk.injEq] at hs ⊢; exact ⟨hs.1.symm, hs.2.1.symm, hs.2.2.2.1.symm, hs.2.2.1.symm, hs.2.2.2.2.symm⟩
  · rintro (rfl | rfl)
    · exact ⟨mem_allOdd6_of_sum6 hsum hodd, by rw [← hi]; exact toMxyIdx6_mxyTuple6 i⟩
    · have hsum' : tuple5Sum (a0, a1, a3, a2, a4) = 6 := by simp [tuple5Sum] at hsum ⊢; omega
      refine ⟨mem_allOdd6_of_sum6 hsum' hodd, ?_⟩
      have hs := mxyTuple6_toMxyIdx6 hsum' hodd
      have hsort : (a0, a1, (sort2 a3 a2).1, (sort2 a3 a2).2, a4) = mxyTuple6 i := by
        rw [hi]; unfold sort2; split_ifs with h32
        · have : a2 = a3 := by dsimp only at hle; omega
          subst this; rfl
        · rfl
      rw [hsort] at hs
      have hinj : ∀ j k : Fin 50, mxyTuple6 j = mxyTuple6 k → j = k := fun j k h => by
        rw [← toMxyIdx6_mxyTuple6 j, ← toMxyIdx6_mxyTuple6 k, h]
      exact hinj _ _ hs

private lemma allEven6_toS12_set (i : Fin 80) :
    let t := s12Tuple6 i
    allEven6.filter (fun u => toS12Idx6 u = i) = ({t, (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)} : Finset Tuple5) := by
  rcases hi : s12Tuple6 i with ⟨a0, a1, a2, a3, a4⟩
  have hsum := s12List6_sum6 i; have hev := s12Tuple6_even i; have hle := s12Tuple6_le i
  rw [hi] at hsum hev hle
  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu6, hidx⟩
    obtain ⟨hb6, hbev⟩ := allEven6_props hu6
    have hs := s12Tuple6_toS12Idx6 hb6 hbev
    rw [hidx, hi] at hs
    rcases u with ⟨b0, b1, b2, b3, b4⟩
    unfold sort2 at hs
    split_ifs at hs with h23
    · left; exact hs.symm
    · right; simp only [Prod.mk.injEq] at hs ⊢; exact ⟨hs.1.symm, hs.2.1.symm, hs.2.2.2.1.symm, hs.2.2.1.symm, hs.2.2.2.2.symm⟩
  · rintro (rfl | rfl)
    · exact ⟨mem_allEven6_of_sum6 hsum hev, by rw [← hi]; exact toS12Idx6_s12Tuple6 i⟩
    · have hsum' : tuple5Sum (a0, a1, a3, a2, a4) = 6 := by simp [tuple5Sum] at hsum ⊢; omega
      refine ⟨mem_allEven6_of_sum6 hsum' hev, ?_⟩
      have hs := s12Tuple6_toS12Idx6 hsum' hev
      have hsort : (a0, a1, (sort2 a3 a2).1, (sort2 a3 a2).2, a4) = s12Tuple6 i := by
        rw [hi]; unfold sort2; split_ifs with h32
        · have : a2 = a3 := by dsimp only at hle; omega
          subst this; rfl
        · rfl
      rw [hsort] at hs
      have hinj : ∀ j k : Fin 80, s12Tuple6 j = s12Tuple6 k → j = k := fun j k h => by
        rw [← toS12Idx6_s12Tuple6 j, ← toS12Idx6_s12Tuple6 k, h]
      exact hinj _ _ hs

/-- Exact `idem7_Z_unsimp_w` (`w ∈ 0..6`, 7 equalities)! -/
theorem eq_idem7_Z {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (w : ℕ) :
    (128 : ℝ) * weightAZ P w =
      (∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
          (∑ col : Fin 375, ((yIZCoeff true false true t col + yIZCoeff true true false t col : ℚ) : ℝ) * xFull P col)) +
      (∑ i : Fin 50,
        let t := mxyTuple6 i
        if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then
          (2 * (if t.2.2.1 < t.2.2.2.1 then (2 : ℝ) else 1) * (gmult t : ℝ)) * xFull P (vXY t)
        else 0) := by
  have hsum : (128 : ℝ) * weightAZ P w =
      ∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ b : Fin 4, ∑ g : PauliStr 6,
          if (pairTuple (Fin.cons 3 f) (Fin.cons b g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons b g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 3 f) (Fin.cons b g) : ℝ) *
              pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons b g) *
              pauliCoeff P (Fin.cons (pauli1Xor 3 b) (pauliXor f g))
          else 0 := by
    unfold weightAZ; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hid := pauliCoeff_sq_idempotent hA.code.hermitian hA.code.idempotent (Fin.cons 3 f)
    norm_num at hid; rw [hid]
    let e : Fin 4 × PauliStr 6 ≃ PauliStr 7 :=
      Equiv.mk (fun x => Fin.cons x.1 x.2) (fun s => (s 0, fun i => s i.succ))
        (fun x => by ext <;> simp) (fun s => by funext q; refine Fin.cases ?_ ?_ q <;> simp)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => ?_
    have hxor : pauliXor (Fin.cons (3 : Fin 4) f) (Fin.cons b g) = Fin.cons (pauli1Xor 3 b) (pauliXor f g) := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [pauliXor]
    dsimp only [e, Equiv.coe_fn_mk]; rw [hxor]
  rw [hsum]
  have h4split : ∀ (F : PauliStr 6 → Fin 4 → ℝ),
      (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), ∑ b : Fin 4, F f b) =
      ((∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 0) +
       (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 3)) +
      ((∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 1) +
       (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w), F f 2)) := fun F => by
    simp_rw [Fin.sum_univ_four, Finset.sum_add_distrib]; ring
  rw [h4split]
  have heps3 : ∀ (b : Fin 4) (f g : PauliStr 6), pairEps (Fin.cons 3 f) (Fin.cons b g) = pairEps1 3 b * pairEps f g := fun b f g => by
    simp [pairEps, Fin.prod_univ_succ]
  have hIZ : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple (Fin.cons 3 f) (Fin.cons 0 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 0 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 3 f) (Fin.cons 0 g) : ℝ) *
              pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 0 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 0) (pauliXor f g))
          else 0) +
      (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple (Fin.cons 3 f) (Fin.cons 3 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 3 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 3 f) (Fin.cons 3 g) : ℝ) *
              pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 3 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 3) (pauliXor f g))
          else 0) =
      ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
          (∑ col : Fin 375, ((yIZCoeff true false true t col + yIZCoeff true true false t col : ℚ) : ℝ) * xFull P col) := by
    have hn4_0 : ∀ f g : PauliStr 6, (pairTuple (Fin.cons 3 f) (Fin.cons 0 g)).2.2.2.2 = (pairTuple f g).2.2.2.2 := fun f g => by
      rw [pairTuple_cons_n4]; simp [pairType1]
    have hn4_3 : ∀ f g : PauliStr 6, (pairTuple (Fin.cons 3 f) (Fin.cons 3 g)).2.2.2.2 = (pairTuple f g).2.2.2.2 := fun f g => by
      rw [pairTuple_cons_n4]; simp [pairType1]
    have hpart : ∀ (a2 a3 : Bool),
        (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 3 f) *
                pauliCoeff P (Fin.cons (if a2 then 3 else 0) g) *
                pauliCoeff P (Fin.cons (if a3 then 3 else 0) (pauliXor f g))
            else 0) =
        ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
          (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            ∑ col : Fin 375, (yIZCoeff true a2 a3 t col : ℝ) * xFull P col := by
      intro a2 a3
      have hterm : ∀ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
          (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            ∑ col : Fin 375, (yIZCoeff true a2 a3 t col : ℝ) * xFull P col =
          ∑ f : PauliStr 6, ∑ g : PauliStr 6,
            if pairTuple f g = t then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 3 f) *
                pauliCoeff P (Fin.cons (if a2 then 3 else 0) g) *
                pauliCoeff P (Fin.cons (if a3 then 3 else 0) (pauliXor f g))
            else 0 := by
        intro t ht
        obtain ⟨h6, hev⟩ := allEven6_props (Finset.mem_filter.mp ht).1
        rw [← normMoment3_IZ_eq P true a2 a3 h6 hev, normMoment3]
        have hmn : (multinom5 t : ℝ) ≠ 0 := by have := multinom5_pos_of_sum6 h6; exact_mod_cast (by omega : multinom5 t ≠ 0)
        have hcancel : (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            (rawMoment3 (S1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) t / (multinom5 t : ℝ)) =
            ((-1 : ℝ) ^ (t.2.2.2.2 / 2) / 8) * rawMoment3 (S1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) t := by
          field_simp [hmn]
        simp only [↓reduceIte]; rw [hcancel]; unfold rawMoment3; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h : pairTuple f g = t
        · rw [if_pos h, if_pos h, h]
          cases a2 <;> cases a3 <;> simp only [Bool.false_eq_true, ↓reduceIte, pauliCoeff_T1, pauliCoeff_S1] <;> ring
        · rw [if_neg h, if_neg h, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm (s := allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
          (t := (Finset.univ : Finset (PauliStr 6)))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm (s := allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
          (t := (Finset.univ : Finset (PauliStr 6)))]
      by_cases hfw : pauliWeight f = w
      · rw [if_pos hfw]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hev : (pairTuple f g).2.2.2.2 % 2 = 0
        · rw [if_pos hev]
          have hmem : pairTuple f g ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w) :=
            Finset.mem_filter.mpr ⟨mem_allEven6_of_sum6 (tuple5Sum_funCounts (pairProfile f g)) hev,
              by rw [← pauliWeight_eq_pairTuple_fst, hfw]⟩
          symm; rw [Finset.sum_eq_single (pairTuple f g)]
          · rw [if_pos rfl]
          · intro t _ hne; exact if_neg hne.symm
          · intro h; exact absurd hmem h
        · rw [if_neg hev]; symm
          refine Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t =>
            hev (heq.symm ▸ (allEven6_props (Finset.mem_filter.mp ht).1).2)
      · rw [if_neg hfw]; symm
        refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t => hfw ?_
        rw [pauliWeight_eq_pairTuple_fst f g, heq]; exact (Finset.mem_filter.mp ht).2
    have h01 := hpart false true; have h10 := hpart true false
    simp only [Bool.false_eq_true, ↓reduceIte] at h01 h10
    have heq_l : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple (Fin.cons 3 f) (Fin.cons 0 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 0 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 3 f) (Fin.cons 0 g) : ℝ) *
                pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 0 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 0) (pauliXor f g))
            else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 0 g) * pauliCoeff P (Fin.cons 3 (pauliXor f g))
            else 0 := Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by
      rw [hn4_0, heps3]; have hx : pauli1Xor 3 0 = 3 := rfl; have he : pairEps1 3 0 = 1 := rfl
      rw [hx, he]; simp
    have heq_r : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple (Fin.cons 3 f) (Fin.cons 3 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 3 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 3 f) (Fin.cons 3 g) : ℝ) *
                pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 3 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 3) (pauliXor f g))
            else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 3 g) * pauliCoeff P (Fin.cons 0 (pauliXor f g))
            else 0 := Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by
      rw [hn4_3, heps3]; have hx : pauli1Xor 3 3 = 0 := rfl; have he : pairEps1 3 3 = 1 := rfl
      rw [hx, he]; simp
    rw [heq_l, heq_r, h01, h10, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun col _ => by rw [Rat.cast_add, add_mul])
  have hXY : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple (Fin.cons 3 f) (Fin.cons 1 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 1 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 3 f) (Fin.cons 1 g) : ℝ) *
              pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 1 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 1) (pauliXor f g))
          else 0) +
      (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple (Fin.cons 3 f) (Fin.cons 2 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 2 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 3 f) (Fin.cons 2 g) : ℝ) *
              pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 2 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 2) (pauliXor f g))
          else 0) =
      ∑ i : Fin 50,
        let t := mxyTuple6 i
        if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then
          (2 * (if t.2.2.1 < t.2.2.2.1 then (2 : ℝ) else 1) * (gmult t : ℝ)) * xFull P (vXY t)
        else 0 := by
    have hn4_1 : ∀ f g : PauliStr 6, (pairTuple (Fin.cons 3 f) (Fin.cons 1 g)).2.2.2.2 = (pairTuple f g).2.2.2.2 + 1 := fun f g => by
      rw [pairTuple_cons_n4]; simp [pairType1]
    have hn4_2 : ∀ f g : PauliStr 6, (pairTuple (Fin.cons 3 f) (Fin.cons 2 g)).2.2.2.2 = (pairTuple f g).2.2.2.2 + 1 := fun f g => by
      rw [pairTuple_cons_n4]; simp [pairType1]
    have hcomb : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple (Fin.cons 3 f) (Fin.cons 1 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 1 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 3 f) (Fin.cons 1 g) : ℝ) *
                pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 1 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 1) (pauliXor f g))
            else 0) +
        (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
          ∑ g : PauliStr 6,
            if (pairTuple (Fin.cons 3 f) (Fin.cons 2 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 3 f) (Fin.cons 2 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 3 f) (Fin.cons 2 g) : ℝ) *
                pauliCoeff P (Fin.cons 3 f) * pauliCoeff P (Fin.cons 2 g) * pauliCoeff P (Fin.cons (pauli1Xor 3 2) (pauliXor f g))
            else 0) =
        ∑ fg : PauliStr 6 × PauliStr 6,
          if pauliWeight fg.1 = w ∧ (pairTuple fg.1 fg.2).2.2.2.2 % 2 = 1 then
            ((-1 : ℝ) ^ (((pairTuple fg.1 fg.2).2.2.2.2 + 1) / 2)) * (pairEps fg.1 fg.2 : ℝ) *
              pauliCoeff P (Fin.cons 3 fg.1) *
              (pauliCoeff P (Fin.cons 1 fg.2) * pauliCoeff P (Fin.cons 2 (pauliXor fg.1 fg.2)) -
               pauliCoeff P (Fin.cons 2 fg.2) * pauliCoeff P (Fin.cons 1 (pauliXor fg.1 fg.2)))
          else 0 := by
      rw [← Finset.sum_add_distrib, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hfw : pauliWeight f = w
      · rw [if_pos hfw, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hn4_1, hn4_2, heps3, heps3]
        have hx1 : pauli1Xor 3 1 = 2 := rfl; have hx2 : pauli1Xor 3 2 = 1 := rfl
        have he1 : pairEps1 3 1 = 1 := rfl; have he2 : pairEps1 3 2 = -1 := rfl
        rw [hx1, hx2, he1, he2]
        by_cases hodd : (pairTuple f g).2.2.2.2 % 2 = 1
        · have hev : ((pairTuple f g).2.2.2.2 + 1) % 2 = 0 := by omega
          rw [if_pos hev, if_pos hev, if_pos ⟨hfw, hodd⟩]; push_cast; ring
        · have hne : ((pairTuple f g).2.2.2.2 + 1) % 2 ≠ 0 := by omega
          rw [if_neg hne, if_neg hne, if_neg (fun h => hodd h.2)]; ring
      · rw [if_neg hfw]; symm; refine Finset.sum_eq_zero fun g _ => if_neg (fun h => hfw h.1)
    rw [hcomb]
    -- Reindex `(f, g) ↦ (g, f⊕g)`: `f = p⊕q` has weight `n2 + n3 + n4`, `pairEps` invariant for odd `n4`!
    let e : PauliStr 6 × PauliStr 6 ≃ PauliStr 6 × PauliStr 6 :=
      Equiv.mk (fun fg => (fg.2, pauliXor fg.1 fg.2)) (fun pq => (pauliXor pq.1 pq.2, pq.1))
        (fun ⟨f, g⟩ => by ext1; simp only; rw [pauliXor_comm g, pauliXor_assoc, pauliXor_self, pauliXor_zero_right]; rfl)
        (fun ⟨p, q⟩ => by ext1; rfl; simp only; rw [pauliXor_comm p q, pauliXor_assoc, pauliXor_self, pauliXor_zero_right])
    have heq1 : (∑ fg : PauliStr 6 × PauliStr 6,
          if pauliWeight fg.1 = w ∧ (pairTuple fg.1 fg.2).2.2.2.2 % 2 = 1 then
            ((-1 : ℝ) ^ (((pairTuple fg.1 fg.2).2.2.2.2 + 1) / 2)) * (pairEps fg.1 fg.2 : ℝ) *
              pauliCoeff P (Fin.cons 3 fg.1) *
              (pauliCoeff P (Fin.cons 1 fg.2) * pauliCoeff P (Fin.cons 2 (pauliXor fg.1 fg.2)) -
               pauliCoeff P (Fin.cons 2 fg.2) * pauliCoeff P (Fin.cons 1 (pauliXor fg.1 fg.2)))
          else 0) =
        2 * ∑ t ∈ allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w), rawXY P t := by
      have hre : (∑ fg : PauliStr 6 × PauliStr 6,
            if pauliWeight fg.1 = w ∧ (pairTuple fg.1 fg.2).2.2.2.2 % 2 = 1 then
              ((-1 : ℝ) ^ (((pairTuple fg.1 fg.2).2.2.2.2 + 1) / 2)) * (pairEps fg.1 fg.2 : ℝ) *
                pauliCoeff P (Fin.cons 3 fg.1) *
                (pauliCoeff P (Fin.cons 1 fg.2) * pauliCoeff P (Fin.cons 2 (pauliXor fg.1 fg.2)) -
                 pauliCoeff P (Fin.cons 2 fg.2) * pauliCoeff P (Fin.cons 1 (pauliXor fg.1 fg.2)))
            else 0) =
          ∑ pq : PauliStr 6 × PauliStr 6,
            if pauliWeight (pauliXor pq.1 pq.2) = w ∧ (pairTuple pq.1 pq.2).2.2.2.2 % 2 = 1 then
              ((-1 : ℝ) ^ (((pairTuple pq.1 pq.2).2.2.2.2 + 1) / 2)) * (pairEps pq.1 pq.2 : ℝ) *
                (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 2 pq.2) -
                 pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 1 pq.2)) *
                pauliCoeff P (Fin.cons 3 (pauliXor pq.1 pq.2))
            else 0 := by
        refine Fintype.sum_equiv e _ _ fun ⟨f, g⟩ => ?_
        simp only [e, Equiv.coe_fn_mk]
        have hxor : pauliXor g (pauliXor f g) = f := by
          rw [pauliXor_comm f g, ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
        have hn4 : (pairTuple g (pauliXor f g)).2.2.2.2 = (pairTuple f g).2.2.2.2 := by
          rw [pauliXor_comm f g, pairTuple_xor, pairTuple_swap]
        have heps : (pairTuple f g).2.2.2.2 % 2 = 1 → pairEps g (pauliXor f g) = pairEps f g := fun hodd => by
          rw [pauliXor_comm f g, pairEps_xor, pairEps_swap, pairTuple_swap]
          have : (-1 : ℤ) ^ (pairTuple f g).2.2.2.2 = -1 := by
            have hm : (pairTuple f g).2.2.2.2 = 2 * ((pairTuple f g).2.2.2.2 / 2) + 1 := by omega
            rw [hm, pow_succ, pow_mul]; norm_num
          simp [this]
        rw [hxor, hn4]
        by_cases hcond : pauliWeight f = w ∧ (pairTuple f g).2.2.2.2 % 2 = 1
        · rw [if_pos hcond, if_pos hcond, heps hcond.2]; ring
        · rw [if_neg hcond, if_neg hcond]
      rw [hre, Finset.mul_sum]
      have hpart : ∀ t ∈ allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w),
          2 * rawXY P t = ∑ pq : PauliStr 6 × PauliStr 6,
            if pairTuple pq.1 pq.2 = t then
              ((-1 : ℝ) ^ (((pairTuple pq.1 pq.2).2.2.2.2 + 1) / 2)) * (pairEps pq.1 pq.2 : ℝ) *
                (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 2 pq.2) -
                 pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 1 pq.2)) *
                pauliCoeff P (Fin.cons 3 (pauliXor pq.1 pq.2))
            else 0 := fun t _ => by
        unfold rawXY rawXYGen
        rw [← Fintype.sum_prod_type (fun pq : PauliStr 6 × PauliStr 6 =>
          if pairTuple pq.1 pq.2 = t then
            (1 / 2 : ℝ) * (-1 : ℝ) ^ ((t.2.2.2.2 + 1) / 2) * (pairEps pq.1 pq.2 : ℝ) *
              (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 2 pq.2) -
               pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 1 pq.2)) *
              pauliCoeff P (Fin.cons 3 (pauliXor pq.1 pq.2))
          else 0), Finset.mul_sum]
        refine Finset.sum_congr rfl fun pq _ => ?_
        by_cases h : pairTuple pq.1 pq.2 = t
        · rw [if_pos h, if_pos h, h]; ring
        · rw [if_neg h, if_neg h, mul_zero]
      rw [Finset.sum_congr rfl hpart]
      rw [Finset.sum_comm (s := allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w))
          (t := (Finset.univ : Finset (PauliStr 6 × PauliStr 6)))]
      refine Finset.sum_congr rfl fun pq _ => ?_
      by_cases hcond : pauliWeight (pauliXor pq.1 pq.2) = w ∧ (pairTuple pq.1 pq.2).2.2.2.2 % 2 = 1
      · rw [if_pos hcond]
        have hmem : pairTuple pq.1 pq.2 ∈ allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w) :=
          Finset.mem_filter.mpr ⟨mem_allOdd6_of_sum6 (tuple5Sum_funCounts (pairProfile pq.1 pq.2)) hcond.2,
            by rw [← pauliWeight_xor_eq_pairTuple, hcond.1]⟩
        symm; rw [Finset.sum_eq_single (pairTuple pq.1 pq.2)]
        · rw [if_pos rfl]
        · intro t _ hne; exact if_neg hne.symm
        · intro h; exact absurd hmem h
      · rw [if_neg hcond]; symm
        refine Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple pq.1 pq.2 = t => hcond ?_
        have htm := Finset.mem_filter.mp ht
        exact ⟨by rw [pauliWeight_xor_eq_pairTuple, heq, htm.2], heq.symm ▸ (allOdd6_props htm.1).2⟩
    rw [heq1]
    -- Group `allOdd6.filter (n2+n3+n4 = w)` by `toMxyIdx6` (`Fin 50`)!
    have hraw_x : ∀ t ∈ allOdd6, rawXY P t = (gmult t : ℝ) * xFull P (vXY t) := fun t ht => by
      obtain ⟨h6, hodd⟩ := allOdd6_props ht
      rw [← zXY_eq_xFull P h6 hodd, zXY]
      have hgne : (gmult t : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 h6; exact_mod_cast (by omega : gmult t ≠ 0)
      exact (mul_div_cancel₀ _ hgne).symm
    have hgm_eq : ∀ t ∈ allOdd6, gmult t = gmult (mxyTuple6 (toMxyIdx6 t)) := fun t ht => by
      obtain ⟨h6, hodd⟩ := allOdd6_props ht; rw [mxyTuple6_toMxyIdx6 h6 hodd]
      unfold sort2; split_ifs
      · rfl
      · exact (gmult_perm23 _ _ _ _ _).symm
    have hvxy_eq : ∀ t ∈ allOdd6, vXY t = vXY (mxyTuple6 (toMxyIdx6 t)) := fun t _ => by
      simp only [vXY, toMxyIdx6_mxyTuple6]
    have hstep : (∑ t ∈ allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w), rawXY P t) =
        ∑ t ∈ allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w),
          (gmult (mxyTuple6 (toMxyIdx6 t)) : ℝ) * xFull P (vXY (mxyTuple6 (toMxyIdx6 t))) :=
      Finset.sum_congr rfl fun t ht => by have ht6 := (Finset.mem_filter.mp ht).1; rw [hraw_x t ht6, hgm_eq t ht6, hvxy_eq t ht6]
    rw [hstep, ← Finset.sum_fiberwise_of_maps_to (g := toMxyIdx6) (t := (Finset.univ : Finset (Fin 50)))
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwt_inv : ∀ t ∈ allOdd6,
        t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 =
          (mxyTuple6 (toMxyIdx6 t)).2.2.1 + (mxyTuple6 (toMxyIdx6 t)).2.2.2.1 + (mxyTuple6 (toMxyIdx6 t)).2.2.2.2 := fun t ht => by
      obtain ⟨h6, hodd⟩ := allOdd6_props ht; rw [mxyTuple6_toMxyIdx6 h6 hodd]
      unfold sort2; split_ifs <;> dsimp only <;> omega
    by_cases hiw : (mxyTuple6 i).2.2.1 + (mxyTuple6 i).2.2.2.1 + (mxyTuple6 i).2.2.2.2 = w
    · rw [if_pos hiw]
      have hflt : (allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w)).filter (fun t => toMxyIdx6 t = i) =
          allOdd6.filter (fun t => toMxyIdx6 t = i) := by
        ext t; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨ht, _⟩, hi⟩ => ⟨ht, hi⟩, fun ⟨ht, hi⟩ => ⟨⟨ht, by rw [hwt_inv t ht, hi, hiw]⟩, hi⟩⟩
      have hcard : ((allOdd6.filter (fun t => toMxyIdx6 t = i)).card : ℝ) =
          if (mxyTuple6 i).2.2.1 < (mxyTuple6 i).2.2.2.1 then (2 : ℝ) else 1 := by
        rw [allOdd6_toMxy_set i]
        have hle := mxyTuple6_le i
        by_cases hlt : (mxyTuple6 i).2.2.1 < (mxyTuple6 i).2.2.2.1
        · have hne : mxyTuple6 i ≠ ((mxyTuple6 i).1, (mxyTuple6 i).2.1, (mxyTuple6 i).2.2.2.1,
              (mxyTuple6 i).2.2.1, (mxyTuple6 i).2.2.2.2) := fun heq => by
            have h2 := congr_arg (fun u : Tuple5 => u.2.2.1) heq; dsimp only at h2; omega
          rw [if_pos hlt, Finset.card_pair hne]; norm_num
        · rw [if_neg hlt]
          have heq : (mxyTuple6 i).2.2.1 = (mxyTuple6 i).2.2.2.1 := by omega
          have hpair : ((mxyTuple6 i).1, (mxyTuple6 i).2.1, (mxyTuple6 i).2.2.2.1, (mxyTuple6 i).2.2.1, (mxyTuple6 i).2.2.2.2) = mxyTuple6 i := by
            rcases hmi : mxyTuple6 i with ⟨b0, b1, b2, b3, b4⟩; rw [hmi] at heq; dsimp only at heq; subst heq; rfl
          rw [hpair]; simp
      rw [hflt, Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
        Finset.sum_const, nsmul_eq_mul, hcard]; ring
    · rw [if_neg hiw]
      have hz : (∑ t ∈ (allOdd6.filter (fun t => t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w)).filter (fun t => toMxyIdx6 t = i),
          (gmult (mxyTuple6 (toMxyIdx6 t)) : ℝ) * xFull P (vXY (mxyTuple6 (toMxyIdx6 t)))) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have h1 := Finset.mem_filter.mp ht; have h2 := Finset.mem_filter.mp h1.1
          exfalso; apply hiw; rw [← h1.2, ← hwt_inv t h2.1, h2.2]
      rw [hz, mul_zero]
  rw [hIZ, hXY]

/-- Exact `idem7_X_w` (`w ∈ 0..6`, 7 equalities)! -/
theorem eq_idem7_X {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (w : ℕ) :
    (64 : ℝ) * weightAXY P w =
      (∑ i : Fin 80,
        let t := s12Tuple6 i
        ((if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then (2 * (gmult t : ℝ)) else 0) +
         (if t.2.2.1 < t.2.2.2.1 ∧ t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then (2 * (gmult t : ℝ)) else 0)) *
          xFull P (vXX t)) +
      (∑ i : Fin 50,
        let t := mxyTuple6 i
        ((if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then (2 * (gmult t : ℝ)) else 0) +
         (if t.2.2.1 < t.2.2.2.1 ∧ t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then (2 * (gmult t : ℝ)) else 0)) *
          xFull P (vXY t)) := by
  -- Sum `pauliCoeff_sq_idempotent` at `Fin.cons 1 f` and `Fin.cons 2 f` over `wt(f) = w`!
  have h128 : (128 : ℝ) * weightAXY P w =
      ∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ b : Fin 4, ∑ g : PauliStr 6,
          ((if (pairTuple (Fin.cons 1 f) (Fin.cons b g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 1 f) (Fin.cons b g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 1 f) (Fin.cons b g) : ℝ) *
                pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons b g) *
                pauliCoeff P (Fin.cons (pauli1Xor 1 b) (pauliXor f g))
            else 0) +
           (if (pairTuple (Fin.cons 2 f) (Fin.cons b g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 2 f) (Fin.cons b g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 2 f) (Fin.cons b g) : ℝ) *
                pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons b g) *
                pauliCoeff P (Fin.cons (pauli1Xor 2 b) (pauliXor f g))
            else 0)) := by
    unfold weightAXY; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hid1 := pauliCoeff_sq_idempotent hA.code.hermitian hA.code.idempotent (Fin.cons 1 f)
    have hid2 := pauliCoeff_sq_idempotent hA.code.hermitian hA.code.idempotent (Fin.cons 2 f)
    norm_num at hid1 hid2
    rw [mul_add, hid1, hid2, ← Finset.sum_add_distrib]
    let e : Fin 4 × PauliStr 6 ≃ PauliStr 7 :=
      Equiv.mk (fun x => Fin.cons x.1 x.2) (fun s => (s 0, fun i => s i.succ))
        (fun x => by ext <;> simp) (fun s => by funext q; refine Fin.cases ?_ ?_ q <;> simp)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => ?_
    have hx1 : pauliXor (Fin.cons (1 : Fin 4) f) (Fin.cons b g) = Fin.cons (pauli1Xor 1 b) (pauliXor f g) := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [pauliXor]
    have hx2 : pauliXor (Fin.cons (2 : Fin 4) f) (Fin.cons b g) = Fin.cons (pauli1Xor 2 b) (pauliXor f g) := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [pauliXor]
    dsimp only [e, Equiv.coe_fn_mk]; rw [hx1, hx2]
  -- Evaluate `b ∈ {1, 2}` and `b ∈ {0, 3}`: BOTH equal `2 * (∑_{n1+n2+n4=w} rawXX + ∑_{n1+n2+n4=w} rawXY)`!
  have hS_xx : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 1 g) +
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 2 g)) *
              pauliCoeff P (Fin.cons 0 (pauliXor f g))
          else 0) =
      2 * ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w), rawXX P t := by
    rw [Finset.mul_sum]
    have hpart : ∀ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
        2 * rawXX P t = ∑ f : PauliStr 6, ∑ g : PauliStr 6,
          if pairTuple f g = t then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 1 g) +
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 2 g)) *
              pauliCoeff P (Fin.cons 0 (pauliXor f g))
          else 0 := fun t _ => by
      unfold rawXX rawXXGen; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : pairTuple f g = t
      · rw [if_pos h, if_pos h, h]; ring
      · rw [if_neg h, if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hpart]
    rw [Finset.sum_comm (s := allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
        (t := (Finset.univ : Finset (PauliStr 6)))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm (s := allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
        (t := (Finset.univ : Finset (PauliStr 6)))]
    by_cases hfw : pauliWeight f = w
    · rw [if_pos hfw]; refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hev : (pairTuple f g).2.2.2.2 % 2 = 0
      · rw [if_pos hev]
        have hmem : pairTuple f g ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w) :=
          Finset.mem_filter.mpr ⟨mem_allEven6_of_sum6 (tuple5Sum_funCounts (pairProfile f g)) hev,
            by rw [← pauliWeight_eq_pairTuple_fst, hfw]⟩
        symm; rw [Finset.sum_eq_single (pairTuple f g)]
        · rw [if_pos rfl]
        · intro t _ hne; exact if_neg hne.symm
        · intro h; exact absurd hmem h
      · rw [if_neg hev]; symm
        refine Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t =>
          hev (heq.symm ▸ (allEven6_props (Finset.mem_filter.mp ht).1).2)
    · rw [if_neg hfw]; symm
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t => hfw ?_
      rw [pauliWeight_eq_pairTuple_fst f g, heq]; exact (Finset.mem_filter.mp ht).2
  have hS_xy : (∑ f ∈ Finset.univ.filter (fun f : PauliStr 6 => pauliWeight f = w),
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 1 then
            ((-1 : ℝ) ^ (((pairTuple f g).2.2.2.2 + 1) / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 2 g) -
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 1 g)) *
              pauliCoeff P (Fin.cons 3 (pauliXor f g))
          else 0) =
      2 * ∑ t ∈ allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w), rawXY P t := by
    rw [Finset.mul_sum]
    have hpart : ∀ t ∈ allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
        2 * rawXY P t = ∑ f : PauliStr 6, ∑ g : PauliStr 6,
          if pairTuple f g = t then
            ((-1 : ℝ) ^ (((pairTuple f g).2.2.2.2 + 1) / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 2 g) -
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 1 g)) *
              pauliCoeff P (Fin.cons 3 (pauliXor f g))
          else 0 := fun t _ => by
      unfold rawXY rawXYGen; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : pairTuple f g = t
      · rw [if_pos h, if_pos h, h]; ring
      · rw [if_neg h, if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hpart]
    rw [Finset.sum_comm (s := allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
        (t := (Finset.univ : Finset (PauliStr 6)))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm (s := allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w))
        (t := (Finset.univ : Finset (PauliStr 6)))]
    by_cases hfw : pauliWeight f = w
    · rw [if_pos hfw]; refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hodd : (pairTuple f g).2.2.2.2 % 2 = 1
      · rw [if_pos hodd]
        have hmem : pairTuple f g ∈ allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w) :=
          Finset.mem_filter.mpr ⟨mem_allOdd6_of_sum6 (tuple5Sum_funCounts (pairProfile f g)) hodd,
            by rw [← pauliWeight_eq_pairTuple_fst, hfw]⟩
        symm; rw [Finset.sum_eq_single (pairTuple f g)]
        · rw [if_pos rfl]
        · intro t _ hne; exact if_neg hne.symm
        · intro h; exact absurd hmem h
      · rw [if_neg hodd]; symm
        refine Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t =>
          hodd (heq.symm ▸ (allOdd6_props (Finset.mem_filter.mp ht).1).2)
    · rw [if_neg hfw]; symm
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun t ht => if_neg fun heq : pairTuple f g = t => hfw ?_
      rw [pauliWeight_eq_pairTuple_fst f g, heq]; exact (Finset.mem_filter.mp ht).2
  -- Show the inner `∑ b : Fin 4, ∑ g` equals `2 * (xx_term + xy_term)` for every `f` via `g ↦ f ⊕ g`!
  have hper_f : ∀ f : PauliStr 6,
      (∑ b : Fin 4, ∑ g : PauliStr 6,
        ((if (pairTuple (Fin.cons 1 f) (Fin.cons b g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 1 f) (Fin.cons b g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 1 f) (Fin.cons b g) : ℝ) *
              pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons b g) *
              pauliCoeff P (Fin.cons (pauli1Xor 1 b) (pauliXor f g))
          else 0) +
         (if (pairTuple (Fin.cons 2 f) (Fin.cons b g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 2 f) (Fin.cons b g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 2 f) (Fin.cons b g) : ℝ) *
              pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons b g) *
              pauliCoeff P (Fin.cons (pauli1Xor 2 b) (pauliXor f g))
          else 0))) =
      2 * ((∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
                (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 1 g) +
                 pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 2 g)) *
                pauliCoeff P (Fin.cons 0 (pauliXor f g))
            else 0) +
           (∑ g : PauliStr 6,
            if (pairTuple f g).2.2.2.2 % 2 = 1 then
              ((-1 : ℝ) ^ (((pairTuple f g).2.2.2.2 + 1) / 2)) * (pairEps f g : ℝ) *
                (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 2 g) -
                 pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 1 g)) *
                pauliCoeff P (Fin.cons 3 (pauliXor f g))
            else 0)) := by
    intro f
    have hinv : ∀ g : PauliStr 6, pauliXor f (pauliXor f g) = g := fun g => by
      rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
    let exor : PauliStr 6 ≃ PauliStr 6 := Equiv.mk (pauliXor f) (pauliXor f) hinv hinv
    have h0_eq : (∑ g : PauliStr 6,
        ((if (pairTuple (Fin.cons 1 f) (Fin.cons 0 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 1 f) (Fin.cons 0 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 1 f) (Fin.cons 0 g) : ℝ) *
              pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 0 g) *
              pauliCoeff P (Fin.cons (pauli1Xor 1 0) (pauliXor f g))
          else 0) +
         (if (pairTuple (Fin.cons 2 f) (Fin.cons 0 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 2 f) (Fin.cons 0 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 2 f) (Fin.cons 0 g) : ℝ) *
              pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 0 g) *
              pauliCoeff P (Fin.cons (pauli1Xor 2 0) (pauliXor f g))
          else 0))) =
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 1 g) +
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 2 g)) *
              pauliCoeff P (Fin.cons 0 (pauliXor f g))
          else 0 := by
      refine Fintype.sum_equiv exor _ _ fun g => ?_
      have hep : ∀ (a b : Fin 4) (u v : PauliStr 6), pairEps (Fin.cons a u) (Fin.cons b v) = pairEps1 a b * pairEps u v :=
        fun a b u v => by simp [pairEps, Fin.prod_univ_succ]
      simp only [exor, Equiv.coe_fn_mk, pairTuple_cons_n4, hep]
      have hx1 : pauli1Xor 1 0 = 1 := rfl; have hx2 : pauli1Xor 2 0 = 2 := rfl
      have ht1 : (if pairType1 1 0 = 4 then 1 else 0) = 0 := rfl
      have ht2 : (if pairType1 2 0 = 4 then 1 else 0) = 0 := rfl
      have he1 : pairEps1 1 0 = 1 := rfl; have he2 : pairEps1 2 0 = 1 := rfl
      rw [hx1, hx2, ht1, ht2, he1, he2, pairTuple_xor]
      simp only [add_zero, one_mul]
      by_cases hev : (pairTuple f g).2.2.2.2 % 2 = 0
      · rw [if_pos hev, if_pos hev, if_pos hev]
        have heps : pairEps f (pauliXor f g) = pairEps f g := by
          rw [pairEps_xor]; obtain ⟨k, hk⟩ := Nat.even_iff.mpr hev
          have : (-1 : ℤ) ^ (pairTuple f g).2.2.2.2 = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
          simp [this]
        rw [hinv, heps]; ring
      · rw [if_neg hev, if_neg hev, if_neg hev]; ring
    have h3_eq : (∑ g : PauliStr 6,
        ((if (pairTuple (Fin.cons 1 f) (Fin.cons 3 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 1 f) (Fin.cons 3 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 1 f) (Fin.cons 3 g) : ℝ) *
              pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 3 g) *
              pauliCoeff P (Fin.cons (pauli1Xor 1 3) (pauliXor f g))
          else 0) +
         (if (pairTuple (Fin.cons 2 f) (Fin.cons 3 g)).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple (Fin.cons 2 f) (Fin.cons 3 g)).2.2.2.2 / 2)) *
              (pairEps (Fin.cons 2 f) (Fin.cons 3 g) : ℝ) *
              pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 3 g) *
              pauliCoeff P (Fin.cons (pauli1Xor 2 3) (pauliXor f g))
          else 0))) =
        ∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 1 then
            ((-1 : ℝ) ^ (((pairTuple f g).2.2.2.2 + 1) / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 2 g) -
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 1 g)) *
              pauliCoeff P (Fin.cons 3 (pauliXor f g))
          else 0 := by
      refine Fintype.sum_equiv exor _ _ fun g => ?_
      have hep : ∀ (a b : Fin 4) (u v : PauliStr 6), pairEps (Fin.cons a u) (Fin.cons b v) = pairEps1 a b * pairEps u v :=
        fun a b u v => by simp [pairEps, Fin.prod_univ_succ]
      simp only [exor, Equiv.coe_fn_mk, pairTuple_cons_n4, hep]
      have hx1 : pauli1Xor 1 3 = 2 := rfl; have hx2 : pauli1Xor 2 3 = 1 := rfl
      have ht1 : (if pairType1 1 3 = 4 then 1 else 0) = 1 := rfl
      have ht2 : (if pairType1 2 3 = 4 then 1 else 0) = 1 := rfl
      have he1 : pairEps1 1 3 = -1 := rfl; have he2 : pairEps1 2 3 = 1 := rfl
      rw [hx1, hx2, ht1, ht2, he1, he2, pairTuple_xor]
      by_cases hodd : (pairTuple f g).2.2.2.2 % 2 = 1
      · have hev : ((pairTuple f g).2.2.2.2 + 1) % 2 = 0 := by omega
        rw [if_pos hev, if_pos hev, if_pos hodd]
        have heps : pairEps f (pauliXor f g) = -pairEps f g := by
          rw [pairEps_xor]
          have : (-1 : ℤ) ^ (pairTuple f g).2.2.2.2 = -1 := by
            have hm : (pairTuple f g).2.2.2.2 = 2 * ((pairTuple f g).2.2.2.2 / 2) + 1 := by omega
            rw [hm, pow_succ, pow_mul]; norm_num
          simp [this]
        rw [hinv, heps]; push_cast; ring
      · have hne : ((pairTuple f g).2.2.2.2 + 1) % 2 ≠ 0 := by omega
        rw [if_neg hne, if_neg hne, if_neg hodd]; ring
    have h12_eq : (∑ g : PauliStr 6,
          ((if (pairTuple (Fin.cons 1 f) (Fin.cons 1 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 1 f) (Fin.cons 1 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 1 f) (Fin.cons 1 g) : ℝ) *
                pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 1 g) *
                pauliCoeff P (Fin.cons (pauli1Xor 1 1) (pauliXor f g))
            else 0) +
           (if (pairTuple (Fin.cons 2 f) (Fin.cons 1 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 2 f) (Fin.cons 1 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 2 f) (Fin.cons 1 g) : ℝ) *
                pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 1 g) *
                pauliCoeff P (Fin.cons (pauli1Xor 2 1) (pauliXor f g))
            else 0))) +
        (∑ g : PauliStr 6,
          ((if (pairTuple (Fin.cons 1 f) (Fin.cons 2 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 1 f) (Fin.cons 2 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 1 f) (Fin.cons 2 g) : ℝ) *
                pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 2 g) *
                pauliCoeff P (Fin.cons (pauli1Xor 1 2) (pauliXor f g))
            else 0) +
           (if (pairTuple (Fin.cons 2 f) (Fin.cons 2 g)).2.2.2.2 % 2 = 0 then
              ((-1 : ℝ) ^ ((pairTuple (Fin.cons 2 f) (Fin.cons 2 g)).2.2.2.2 / 2)) *
                (pairEps (Fin.cons 2 f) (Fin.cons 2 g) : ℝ) *
                pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 2 g) *
                pauliCoeff P (Fin.cons (pauli1Xor 2 2) (pauliXor f g))
            else 0))) =
        (∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 0 then
            ((-1 : ℝ) ^ ((pairTuple f g).2.2.2.2 / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 1 g) +
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 2 g)) *
              pauliCoeff P (Fin.cons 0 (pauliXor f g))
          else 0) +
        (∑ g : PauliStr 6,
          if (pairTuple f g).2.2.2.2 % 2 = 1 then
            ((-1 : ℝ) ^ (((pairTuple f g).2.2.2.2 + 1) / 2)) * (pairEps f g : ℝ) *
              (pauliCoeff P (Fin.cons 1 f) * pauliCoeff P (Fin.cons 2 g) -
               pauliCoeff P (Fin.cons 2 f) * pauliCoeff P (Fin.cons 1 g)) *
              pauliCoeff P (Fin.cons 3 (pauliXor f g))
          else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [pairTuple_cons_n4, pairEps, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hx11 : pauli1Xor 1 1 = 0 := rfl; have hx22 : pauli1Xor 2 2 = 0 := rfl
      have hx12 : pauli1Xor 1 2 = 3 := rfl; have hx21 : pauli1Xor 2 1 = 3 := rfl
      have ht11 : (if pairType1 1 1 = 4 then 1 else 0) = 0 := rfl
      have ht22 : (if pairType1 2 2 = 4 then 1 else 0) = 0 := rfl
      have ht12 : (if pairType1 1 2 = 4 then 1 else 0) = 1 := rfl
      have ht21 : (if pairType1 2 1 = 4 then 1 else 0) = 1 := rfl
      have he11 : pairEps1 1 1 = 1 := rfl; have he22 : pairEps1 2 2 = 1 := rfl
      have he12 : pairEps1 1 2 = 1 := rfl; have he21 : pairEps1 2 1 = -1 := rfl
      rw [hx11, hx22, hx12, hx21, ht11, ht22, ht12, ht21, he11, he22, he12, he21]
      simp only [add_zero]
      by_cases hev : (pairTuple f g).2.2.2.2 % 2 = 0
      · have hne : ((pairTuple f g).2.2.2.2 + 1) % 2 ≠ 0 := by omega
        have hno : (pairTuple f g).2.2.2.2 % 2 ≠ 1 := by omega
        rw [if_pos hev, if_neg hne, if_neg hne, if_pos hev, if_pos hev, if_neg hno]
        push_cast; ring
      · have hodd : (pairTuple f g).2.2.2.2 % 2 = 1 := by omega
        have hev1 : ((pairTuple f g).2.2.2.2 + 1) % 2 = 0 := by omega
        rw [if_neg hev, if_pos hev1, if_pos hev1, if_neg hev, if_neg hev, if_pos hodd]
        push_cast; ring
    rw [Fin.sum_univ_four]
    have hrearr : ∀ a b c d : ℝ, a + b + c + d = a + (b + c) + d := fun a b c d => by ring
    rw [hrearr, h0_eq, h12_eq, h3_eq]; ring
  rw [Finset.sum_congr rfl fun f _ => hper_f f, ← Finset.mul_sum, Finset.sum_add_distrib, hS_xx, hS_xy] at h128
  have h64 : (64 : ℝ) * weightAXY P w =
      2 * (∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w), rawXX P t) +
      2 * (∑ t ∈ allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w), rawXY P t) := by linarith only [h128]
  rw [h64]
  refine congr_arg₂ (· + ·) ?_ ?_
  · have hraw_x : ∀ t ∈ allEven6, rawXX P t = (gmult t : ℝ) * xFull P (vXX t) := fun t ht => by
      obtain ⟨h6, hev⟩ := allEven6_props ht
      rw [← zXX_eq_xFull P h6 hev, zXX]
      have hgne : (gmult t : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 h6; exact_mod_cast (by omega : gmult t ≠ 0)
      exact (mul_div_cancel₀ _ hgne).symm
    have hgm_eq : ∀ t ∈ allEven6, gmult t = gmult (s12Tuple6 (toS12Idx6 t)) := fun t ht => by
      obtain ⟨h6, hev⟩ := allEven6_props ht; rw [s12Tuple6_toS12Idx6 h6 hev]
      unfold sort2; split_ifs
      · rfl
      · exact (gmult_perm23 _ _ _ _ _).symm
    have hvxx_eq : ∀ t ∈ allEven6, vXX t = vXX (s12Tuple6 (toS12Idx6 t)) := fun t _ => by
      simp only [vXX, toS12Idx6_s12Tuple6]
    have hstep : (∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w), rawXX P t) =
        ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
          (gmult (s12Tuple6 (toS12Idx6 t)) : ℝ) * xFull P (vXX (s12Tuple6 (toS12Idx6 t))) :=
      Finset.sum_congr rfl fun t ht => by have ht6 := (Finset.mem_filter.mp ht).1; rw [hraw_x t ht6, hgm_eq t ht6, hvxx_eq t ht6]
    rw [hstep, ← Finset.sum_fiberwise_of_maps_to (g := toS12Idx6) (t := (Finset.univ : Finset (Fin 80)))
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set t := s12Tuple6 i
    have hflt : (allEven6.filter (fun u => u.2.1 + u.2.2.1 + u.2.2.2.2 = w)).filter (fun u => toS12Idx6 u = i) =
        ({t, (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)} : Finset Tuple5).filter (fun u => u.2.1 + u.2.2.1 + u.2.2.2.2 = w) := by
      rw [Finset.filter_comm, allEven6_toS12_set i]
    rw [hflt, Finset.sum_congr rfl (fun u hu => by
      have hu' : u ∈ allEven6.filter (fun u => toS12Idx6 u = i) := by rw [allEven6_toS12_set i]; exact (Finset.mem_filter.mp hu).1
      rw [(Finset.mem_filter.mp hu').2]), Finset.sum_const, nsmul_eq_mul]
    have hle : t.2.2.1 ≤ t.2.2.2.1 := s12Tuple6_le i
    by_cases hlt : t.2.2.1 < t.2.2.2.1
    · have hne : t ≠ (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2) := fun heq => by
        have := congr_arg (fun u : Tuple5 => u.2.2.1) heq; dsimp only at this; omega
      have hcard : ((({t, (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)} : Finset Tuple5).filter
          (fun u => u.2.1 + u.2.2.1 + u.2.2.2.2 = w)).card : ℝ) =
          (if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then 1 else 0) +
          (if t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then 1 else 0) := by
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : t.2.1 + t.2.2.1 + t.2.2.2.2 = w <;> by_cases h2 : t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w
        · simp only [h1, h2, ↓reduceIte, Finset.card_pair hne]; norm_num
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hcard]; simp only [hlt, true_and]; split_ifs <;> ring
    · have heq : t.2.2.1 = t.2.2.2.1 := by omega
      have hpair : (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2) = t := by
        rcases ht : t with ⟨b0, b1, b2, b3, b4⟩; rw [ht] at heq; dsimp only at heq; subst heq; rfl
      rw [hpair, Finset.pair_eq_singleton, Finset.filter_singleton]
      simp only [hlt, false_and, ↓reduceIte, add_zero]
      by_cases h1 : t.2.1 + t.2.2.1 + t.2.2.2.2 = w <;> simp [h1] <;> ring
  · have hraw_x : ∀ t ∈ allOdd6, rawXY P t = (gmult t : ℝ) * xFull P (vXY t) := fun t ht => by
      obtain ⟨h6, hodd⟩ := allOdd6_props ht
      rw [← zXY_eq_xFull P h6 hodd, zXY]
      have hgne : (gmult t : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 h6; exact_mod_cast (by omega : gmult t ≠ 0)
      exact (mul_div_cancel₀ _ hgne).symm
    have hgm_eq : ∀ t ∈ allOdd6, gmult t = gmult (mxyTuple6 (toMxyIdx6 t)) := fun t ht => by
      obtain ⟨h6, hodd⟩ := allOdd6_props ht; rw [mxyTuple6_toMxyIdx6 h6 hodd]
      unfold sort2; split_ifs
      · rfl
      · exact (gmult_perm23 _ _ _ _ _).symm
    have hvxy_eq : ∀ t ∈ allOdd6, vXY t = vXY (mxyTuple6 (toMxyIdx6 t)) := fun t _ => by
      simp only [vXY, toMxyIdx6_mxyTuple6]
    have hstep : (∑ t ∈ allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w), rawXY P t) =
        ∑ t ∈ allOdd6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = w),
          (gmult (mxyTuple6 (toMxyIdx6 t)) : ℝ) * xFull P (vXY (mxyTuple6 (toMxyIdx6 t))) :=
      Finset.sum_congr rfl fun t ht => by have ht6 := (Finset.mem_filter.mp ht).1; rw [hraw_x t ht6, hgm_eq t ht6, hvxy_eq t ht6]
    rw [hstep, ← Finset.sum_fiberwise_of_maps_to (g := toMxyIdx6) (t := (Finset.univ : Finset (Fin 50)))
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set t := mxyTuple6 i
    have hflt : (allOdd6.filter (fun u => u.2.1 + u.2.2.1 + u.2.2.2.2 = w)).filter (fun u => toMxyIdx6 u = i) =
        ({t, (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)} : Finset Tuple5).filter (fun u => u.2.1 + u.2.2.1 + u.2.2.2.2 = w) := by
      rw [Finset.filter_comm, allOdd6_toMxy_set i]
    rw [hflt, Finset.sum_congr rfl (fun u hu => by
      have hu' : u ∈ allOdd6.filter (fun u => toMxyIdx6 u = i) := by rw [allOdd6_toMxy_set i]; exact (Finset.mem_filter.mp hu).1
      rw [(Finset.mem_filter.mp hu').2]), Finset.sum_const, nsmul_eq_mul]
    have hle : t.2.2.1 ≤ t.2.2.2.1 := mxyTuple6_le i
    by_cases hlt : t.2.2.1 < t.2.2.2.1
    · have hne : t ≠ (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2) := fun heq => by
        have := congr_arg (fun u : Tuple5 => u.2.2.1) heq; dsimp only at this; omega
      have hcard : ((({t, (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)} : Finset Tuple5).filter
          (fun u => u.2.1 + u.2.2.1 + u.2.2.2.2 = w)).card : ℝ) =
          (if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then 1 else 0) +
          (if t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then 1 else 0) := by
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : t.2.1 + t.2.2.1 + t.2.2.2.2 = w <;> by_cases h2 : t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w
        · simp only [h1, h2, ↓reduceIte, Finset.card_pair hne]; norm_num
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hcard]; simp only [hlt, true_and]; split_ifs <;> ring
    · have heq : t.2.2.1 = t.2.2.2.1 := by omega
      have hpair : (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2) = t := by
        rcases ht : t with ⟨b0, b1, b2, b3, b4⟩; rw [ht] at heq; dsimp only at heq; subst heq; rfl
      rw [hpair, Finset.pair_eq_singleton, Finset.filter_singleton]
      simp only [hlt, false_and, ↓reduceIte, add_zero]
      by_cases h1 : t.2.1 + t.2.2.1 + t.2.2.2.2 = w <;> simp [h1] <;> ring

end OqpA49
