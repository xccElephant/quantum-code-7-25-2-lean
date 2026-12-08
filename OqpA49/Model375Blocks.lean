import OqpA49.Model375IneqBlk

open scoped Matrix ComplexOrder

/-!
# OqpA49.Model375Blocks — Exact PSD Block Evaluations for All 24 Block Families & Remaining Equalities

This module bridges `Model375IneqBlk` (general PSD kernels + GST block PSD theorems) to the exact
coefficients in `xFull P` for:
1. All 4 remaining homogenized trace equalities (`exact_TrT1_{2,3}`, `exact_TrTrest_{2,3}`),
2. All 24 PSD block families (298 blocks):
   - 7-qubit (`B7_TERW_P_P_P`, `B7_TERW_P_P_Ptilde`),
   - 6-qubit rest-qubits (`BREST_TERW6_T_T_R`, `T_T_Rtilde`, `R_R_R`, `R_R_Rtilde`),
   - 6-qubit base (`TERW_P0_P0_P0`, `P0_P0_P1`, `P1_P1_P0`, `P1_P1_P1`, `Pp_Pp_Pp`, `Pp_Pp_Ppt`),
   - 6-qubit `Q̃₁` (`TERW_QT_T1_T1_Qt`, `T1_T1_Qt_shad`, `Y0_Y0_Qt`, `Y1_Y1_Qt`),
   - 6-qubit `Q̃₁³` principal minors (`TERW_QtQtQt`, `TERW_QtQtQt_shad`),
   - 6-qubit `{X₁, Y₁}` (`TERW_XY_{P, Ptilde, I-P}_{sp, sm}`).
-/

namespace OqpA49

/-! ### Part 0: Polymorphic Sum & Kernel Helpers (Zero `Finset.univ` Unfolding) -/

lemma quad_nonneg_of_eq {α : Type*} [Fintype α] {K1 K2 : α → α → ℝ} (w : α → ℝ)
    (h1 : 0 ≤ ∑ x : α, ∑ y : α, w x * K1 x y * w y)
    (heq : ∀ x y : α, K1 x y = K2 x y) :
    0 ≤ ∑ x : α, ∑ y : α, w x * K2 x y * w y := by
  refine le_trans h1 (le_of_eq ?_)
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [heq x y]

lemma avg_quad_nonneg {α κ : Type*} [Fintype α] [Fintype κ] {K : κ → α → α → ℝ} (c : ℝ)
    (hc : 0 ≤ c) (w : α → ℝ)
    (hK : ∀ j : κ, 0 ≤ ∑ x : α, ∑ y : α, w x * K j x y * w y) :
    0 ≤ ∑ x : α, ∑ y : α, w x * (c * ∑ j : κ, K j x y) * w y := by
  have h1 : 0 ≤ c * ∑ j : κ, ∑ x : α, ∑ y : α, w x * K j x y * w y :=
    mul_nonneg hc (Finset.sum_nonneg fun j _ => hK j)
  refine le_trans h1 (le_of_eq ?_)
  have hsw : (∑ j : κ, ∑ x : α, ∑ y : α, w x * K j x y * w y) =
      ∑ x : α, ∑ y : α, ∑ j : κ, w x * K j x y * w y := by
    calc _ = ∑ x, ∑ j, ∑ y, w x * K j x y * w y := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma sum_mul_avg_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℝ) (f : κ → ι → ℝ) (a : ℝ) :
    (∑ m : ι, c m * (a * ∑ j : κ, f j m)) = a * ∑ j : κ, ∑ m : ι, c m * f j m := by
  calc (∑ m : ι, c m * (a * ∑ j : κ, f j m))
      = ∑ m : ι, a * ∑ j : κ, c m * f j m :=
          Finset.sum_congr rfl fun m _ => by rw [mul_left_comm, Finset.mul_sum]
    _ = a * ∑ m : ι, ∑ j : κ, c m * f j m := by rw [← Finset.mul_sum]
    _ = a * ∑ j : κ, ∑ m : ι, c m * f j m := by rw [Finset.sum_comm]

lemma normMoment3_scale_eq {n : ℕ}
    {A1 A2 A3 B1 B2 B3 : Matrix (QubitIdx n) (QubitIdx n) ℂ} {t : Tuple5} {s : ℝ}
    (h : ∀ p q : PauliStr n, pairTuple p q = t →
      pauliCoeff A1 p * pauliCoeff A2 q * pauliCoeff A3 (pauliXor p q) =
      s * (pauliCoeff B1 p * pauliCoeff B2 q * pauliCoeff B3 (pauliXor p q))) :
    normMoment3 A1 A2 A3 t = s * normMoment3 B1 B2 B3 t := by
  unfold normMoment3; rw [← mul_div_assoc]; congr 1
  unfold rawMoment3; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : pairTuple p q = t
  · rw [if_pos hpq, if_pos hpq]
    have h' := h p q hpq
    linear_combination (pairEps p q : ℝ) * h'
  · rw [if_neg hpq, if_neg hpq, mul_zero]

lemma normMoment3_lin2_eq {n : ℕ}
    {A1 A2 A3 B3 C3 : Matrix (QubitIdx n) (QubitIdx n) ℂ} {t : Tuple5} {c1 c2 : ℝ}
    (h : ∀ p q : PauliStr n, pairTuple p q = t →
      pauliCoeff A3 (pauliXor p q) =
        c1 * pauliCoeff B3 (pauliXor p q) + c2 * pauliCoeff C3 (pauliXor p q)) :
    normMoment3 A1 A2 A3 t = c1 * normMoment3 A1 A2 B3 t + c2 * normMoment3 A1 A2 C3 t := by
  unfold normMoment3; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]; congr 1
  unfold rawMoment3; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : pairTuple p q = t
  · rw [if_pos hpq, if_pos hpq, if_pos hpq, h p q hpq]; ring
  · rw [if_neg hpq, if_neg hpq, if_neg hpq]; ring

lemma sum_congr_univ {α : Type*} [Fintype α] (f g : α → ℝ) (h : ∀ x, f x = g x) :
    (∑ x : α, f x) = ∑ x : α, g x :=
  Finset.sum_congr rfl fun x _ => h x

lemma normMoment3_bilin2_eq {n : ℕ}
    {A B0 B1 C : Matrix (QubitIdx n) (QubitIdx n) ℂ} {t : Tuple5} {a0 a1 : ℝ}
    (h : ∀ p q : PauliStr n, pairTuple p q = t →
      pauliCoeff A p = a0 * pauliCoeff B0 p + a1 * pauliCoeff B1 p ∧
      pauliCoeff A q = a0 * pauliCoeff B0 q + a1 * pauliCoeff B1 q) :
    normMoment3 A A C t =
      a0 * a0 * normMoment3 B0 B0 C t + a0 * a1 * normMoment3 B0 B1 C t +
      a1 * a0 * normMoment3 B1 B0 C t + a1 * a1 * normMoment3 B1 B1 C t := by
  unfold normMoment3
  simp_rw [← mul_div_assoc]
  rw [← add_div, ← add_div, ← add_div]; congr 1
  unfold rawMoment3
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : pairTuple p q = t
  · obtain ⟨hp, hq⟩ := h p q hpq
    rw [if_pos hpq, if_pos hpq, if_pos hpq, if_pos hpq, if_pos hpq, hp, hq]; ring
  · rw [if_neg hpq, if_neg hpq, if_neg hpq, if_neg hpq, if_neg hpq]; ring

/-! ### Part 1: The 4 Remaining Homogenized Trace Equalities (`exact_TrT1_{2,3}`, `exact_TrTrest_{2,3}`) -/

/-- Exact `exact_TrT1_2` and `exact_TrT1_3` equalities in `xFull P`! -/
theorem eq_exact_TrT1 {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    ((∑ m : Fin 39,
        (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
          (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) *
          (∑ col : Fin 375, (xT1MapCoeff m col : ℝ) * xFull P col)) -
        4 * weightAZ P 0 - 4 * (26 : ℝ) ^ 2 * (weightAI P 0 / 676) = 0) ∧
    ((∑ m : Fin 39,
        (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
          (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) *
          (∑ col : Fin 375, (xT1MapCoeff m col : ℝ) * xFull P col)) -
        (6 / 26 : ℝ) * weightAZ P 0 - (2 * 26 : ℝ) * (weightAI P 0 / 676) = 0) := by
  have hT1_her : (T1 P).IsHermitian := (Y0_herm hA).add (Y1_herm hA)
  have htr0 : (T1 P).trace = (52 : ℂ) := T1_trace hA
  have htr2 : (T1 P * T1 P).trace = ((52 * (1 + (pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2) : ℝ) : ℂ) := by
    have h := T1_sq_trace hA; push_cast at h ⊢; convert h using 2
  have htr3 : (T1 P * T1 P * T1 P).trace = ((52 * (1 + 3 * (pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2) : ℝ) : ℂ) := by
    have h := T1_cube_trace hA; push_cast at h ⊢; convert h using 2
  have hsw := trace_sq_mul_trace_eq_rSW hT1_her
  have hcy := trace_cube_eq_rCY hT1_her
  have hAI0 : weightAI P 0 / 676 = 1 := by rw [weightAI_zero hA]; norm_num
  have hAZ0 : weightAZ P 0 = (26 : ℝ) ^ 2 * (pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2 := by
    rw [weightAZ_zero hA]; ring
  simp_rw [normMoment_T1_eq_xT1Map P] at hsw hcy
  constructor
  · rw [← hsw, htr2, htr0, show (((52 * (1 + (pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2) : ℝ) : ℂ) * (52 : ℂ)) =
        (((52 * (1 + (pauliCoeff P (weight1Pauli 0 2) / 26) ^ 2) * 52 : ℝ)) : ℂ) by push_cast; ring,
      Complex.ofReal_re, hAI0, hAZ0]; ring
  · rw [← hcy, htr3, Complex.ofReal_re, hAI0, hAZ0]; ring

/-- Exact `exact_TrTrest_2` and `exact_TrTrest_3` equalities in `xFull P`! -/
theorem eq_exact_TrTrest {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    ((∑ m : Fin 39,
        (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
          (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) *
          (∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col)) -
        (4 / 6 : ℝ) * weightAI P 1 - 4 * (26 : ℝ) ^ 2 * (weightAI P 0 / 676) = 0) ∧
    ((∑ m : Fin 39,
        (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
          (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) *
          (∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col)) -
        (6 / (6 * 26) : ℝ) * weightAI P 1 - (2 * 26 : ℝ) * (weightAI P 0 / 676) = 0) := by
  have hAI0 : weightAI P 0 / 676 = 1 := by rw [weightAI_zero hA]; norm_num
  have hAI1 := weightAI_one hA
  have hT_her : ∀ j : Fin 6, (scaledPartialTrace j.succ P).IsHermitian := fun j => by
    rw [scaledPartialTrace, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (partialTrace_isHermitian j.succ hA.code.hermitian).eq]; simp
  have hT_tr : ∀ j : Fin 6, (scaledPartialTrace j.succ P).trace = (52 : ℂ) := fun j => by
    rw [scaledPartialTrace, Matrix.trace_smul, smul_eq_mul, partialTrace_trace, hA.code.trace_eq]; norm_num
  have hT_sq_cube := fun j : Fin 6 => scaledPartialTrace_sq_and_cube_trace hA.code (by decide) j.succ
  constructor
  · let c : Fin 39 → ℝ := fun m => ∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
        (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)
    have hper : ∀ j : Fin 6,
        (∑ m : Fin 39, c m * normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) =
        52 * 52 * (1 + blochNormSq P 26 j.succ) := fun j => by
      have hsw := trace_sq_mul_trace_eq_rSW (hT_her j)
      change ((scaledPartialTrace j.succ P * scaledPartialTrace j.succ P).trace *
        (scaledPartialTrace j.succ P).trace).re =
        ∑ m : Fin 39, c m * normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m) at hsw
      rw [← hsw, hT_tr j, Complex.mul_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, (hT_sq_cube j).1]; ring
    have hsum : (∑ m : Fin 39, c m * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) =
        (1 / 6 : ℝ) * ∑ j : Fin 6, 52 * 52 * (1 + blochNormSq P 26 j.succ) := by
      have hm : ∀ m : Fin 39, c m * (∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) =
          c m * ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) :=
        fun m => by rw [avg_normMoment_Trest_eq_xTrestMap P m]
      calc (∑ m : Fin 39, c m * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col)
          = ∑ m : Fin 39, c m * ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) :=
            sum_congr_univ _ _ hm
        _ = (1 / 6 : ℝ) * ∑ j : Fin 6, ∑ m : Fin 39, c m * normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m) :=
            sum_mul_avg_eq c (fun (j : Fin 6) (m : Fin 39) => normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) (1 / 6)
        _ = (1 / 6 : ℝ) * ∑ j : Fin 6, 52 * 52 * (1 + blochNormSq P 26 j.succ) :=
            congr_arg ((1 / 6 : ℝ) * ·) (sum_congr_univ _ _ hper)
    change (∑ m : Fin 39, c m * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) - _ - _ = 0
    rw [hsum, hAI0, hAI1]
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast; ring
  · let c : Fin 39 → ℝ := fun m => ∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
        (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)
    have hper : ∀ j : Fin 6,
        (∑ m : Fin 39, c m * normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) =
        52 * (1 + 3 * blochNormSq P 26 j.succ) := fun j => by
      have hcy := trace_cube_eq_rCY (hT_her j)
      change (scaledPartialTrace j.succ P * scaledPartialTrace j.succ P * scaledPartialTrace j.succ P).trace.re =
        ∑ m : Fin 39, c m * normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m) at hcy
      rw [← hcy, (hT_sq_cube j).2]; ring
    have hsum : (∑ m : Fin 39, c m * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) =
        (1 / 6 : ℝ) * ∑ j : Fin 6, 52 * (1 + 3 * blochNormSq P 26 j.succ) := by
      have hm : ∀ m : Fin 39, c m * (∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) =
          c m * ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) :=
        fun m => by rw [avg_normMoment_Trest_eq_xTrestMap P m]
      calc (∑ m : Fin 39, c m * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col)
          = ∑ m : Fin 39, c m * ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) :=
            sum_congr_univ _ _ hm
        _ = (1 / 6 : ℝ) * ∑ j : Fin 6, ∑ m : Fin 39, c m * normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m) :=
            sum_mul_avg_eq c (fun (j : Fin 6) (m : Fin 39) => normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) (1 / 6)
        _ = (1 / 6 : ℝ) * ∑ j : Fin 6, 52 * (1 + 3 * blochNormSq P 26 j.succ) :=
            congr_arg ((1 / 6 : ℝ) * ·) (sum_congr_univ _ _ hper)
    change (∑ m : Fin 39, c m * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) - _ - _ = 0
    rw [hsum, hAI0, hAI1]
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast; ring

/-! ### Part 2: Helper — Kernel Coefficient Factor & Tuple Weight Lemmas -/

/-- Standard Terwilliger kernel scalar `(-1)^{n4/2} / (3^{n1+n2+n3} * 6^{n4})` for even `n4` (else `0`). -/
noncomputable def terwScalar (t : Tuple5) : ℝ :=
  if t.2.2.2.2 % 2 = 0 then
    ((-1 : ℝ) ^ (t.2.2.2.2 / 2)) / ((3 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * (6 : ℝ) ^ t.2.2.2.2)
  else 0

/-- Shadow sign `(-1)^{n2 + n3 + n4}` (or `1` when `isSh = false`). -/
def shadowSign (isSh : Bool) (t : Tuple5) : ℝ :=
  if isSh then (-1 : ℝ) ^ (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) else 1

/-- Helper: `pauliWeight s = 0 ↔ s = 0`. -/
lemma pauliWeight_eq_zero_iff {n : ℕ} (s : PauliStr n) : pauliWeight s = 0 ↔ s = 0 := by
  constructor
  · intro h; funext i; by_contra hne
    have : 0 < pauliWeight s := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    omega
  · rintro rfl; simp [pauliWeight]

private lemma pairProfile_p_ne0 (a b : Fin 4) :
    (if a ≠ 0 then (1 : ℕ) else 0) =
      (if pairType1 a b = 1 then 1 else 0) +
      (if pairType1 a b = 2 then 1 else 0) +
      (if pairType1 a b = 4 then 1 else 0) := by
  revert a b; decide

private lemma pairProfile_q_ne0 (a b : Fin 4) :
    (if b ≠ 0 then (1 : ℕ) else 0) =
      (if pairType1 a b = 1 then 1 else 0) +
      (if pairType1 a b = 3 then 1 else 0) +
      (if pairType1 a b = 4 then 1 else 0) := by
  revert a b; decide

/-- Helper: weights of `(p, q, pauliXor p q)` in terms of `pairTuple p q`. -/
lemma pauliWeights_of_pairTuple {n : ℕ} (p q : PauliStr n) :
    let t := pairTuple p q
    pauliWeight p = t.2.1 + t.2.2.1 + t.2.2.2.2 ∧
    pauliWeight q = t.2.1 + t.2.2.2.1 + t.2.2.2.2 ∧
    pauliWeight (pauliXor p q) = t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 := by
  refine ⟨?_, ?_, pauliWeight_xor_eq_pairTuple p q⟩
  · simp only [pauliWeight, pairTuple, funCounts, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => pairProfile_p_ne0 (p i) (q i)
  · simp only [pauliWeight, pairTuple, funCounts, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => pairProfile_q_ne0 (p i) (q i)

/-- Helper: `(M + δ • 1).PosSemidef` when `M.PosSemidef` and `0 ≤ δ`. -/
lemma posSemidef_add_smul_one {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ} {δ : ℝ}
    (hM : M.PosSemidef) (hδ : 0 ≤ δ) :
    (M + (δ : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ)).PosSemidef := by
  have hsm : ((δ : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ)).PosSemidef := by
    have hsq : ((Real.sqrt δ : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ))ᴴ *
        ((Real.sqrt δ : ℂ) • 1) = (δ : ℂ) • 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hδ]
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact hM.add hsm

/-! ### Part 3: 7-Qubit Block Families (`B7_TERW_P_P_P`, `B7_TERW_P_P_Ptilde`) -/

/-- PSD kernel for `B7_TERW_P_P_P` (`isSh = false`) and `B7_TERW_P_P_Ptilde` (`isSh = true`). -/
theorem b7Kernel_psd {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (isSh : Bool) :
    ∀ w : PauliStr 7 → ℝ,
      0 ≤ ∑ x : PauliStr 7, ∑ y : PauliStr 7,
        w x * (terwScalar (pairTuple x y) * shadowSign isSh (pairTuple x y) *
          ∑ col : Fin 375, (x7MapCoeff (toC7 (pairTuple x y)) col : ℝ) * xFull P col) * w y := by
  intro w
  let B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ := if isSh then shadowMat P else P
  have hB : B.PosSemidef := by
    cases isSh
    · exact hA.code.posSemidef
    · exact shadowMat_posSemidef hA.code.posSemidef
  refine quad_nonneg_of_eq w (gammaAvg_psd P hB w) fun x y => ?_
  have hsum7 : tuple5Sum (pairTuple x y) = 7 := tuple5Sum_funCounts (pairProfile x y)
  have h7eq : (pairTuple x y).2.2.2.2 % 2 = 0 →
      normMoment3 P P P (pairTuple x y) =
        ∑ col : Fin 375, (x7MapCoeff (toC7 (pairTuple x y)) col : ℝ) * xFull P col := fun hev => by
    rw [normMoment3_self_eq_normMoment, ← normMoment_canonize5 P (t := pairTuple x y) hev,
      ← canonTuple7_toC7 hsum7 hev]
    exact canonMoment7_eq_x7Map P (toC7 (pairTuple x y))
  cases isSh
  · simp only [B, Bool.false_eq_true, ↓reduceIte, terwScalar, shadowSign]
    rw [gammaAvg_eq_normMoment3 hA.code.hermitian x y]
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev, h7eq hev]; ring
    · rw [if_neg hev, if_neg hev]; ring
  · simp only [B, ↓reduceIte, terwScalar, shadowSign]
    rw [gammaAvg_shadow_eq_normMoment3 hA.code.posSemidef x y]
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev, h7eq hev]; ring
    · rw [if_neg hev, if_neg hev]; ring

/-! ### Part 4: 6-Qubit Rest-Qubits Block Families (`BREST_TERW6_{TTR, TTRt, RRR, RRRt}`) -/

/-- Exact factor `f_R(wt)` and `f_Rt(wt)` for `R_j = α₂ I - T_j` and `shadowMat R_j`! -/
noncomputable def brestFactor (α2 : ℝ) (isR isSh : Bool) (c0 c1 c2 : ℕ) : ℝ :=
  let fR := fun c : ℕ => (if c = 0 then α2 * (64 / 52 : ℝ) else 0) - 1
  let fRt := fun c : ℕ => (if c = 0 then α2 * (64 / 52 : ℝ) else 0) - (-1 : ℝ) ^ c
  let fa := if isR then fR c0 * fR c1 else 1
  let fb := if isSh then fRt c2 else fR c2
  fa * fb

/-- PSD kernel for all 4 `BREST_TERW6` families (`T_T_R`, `T_T_Rtilde`, `R_R_R`, `R_R_Rtilde`)! -/
theorem brestKernel_psd {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (isR isSh : Bool) :
    let α2 : ℝ := 1 + (bx.d : ℝ) / 3200
    ∀ w : PauliStr 6 → ℝ,
      0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6,
        w x * (terwScalar (pairTuple x y) *
          brestFactor α2 isR isSh
            ((pairTuple x y).2.1 + (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.2)
            ((pairTuple x y).2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2)
            ((pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2) *
          ∑ col : Fin 375, (xTrestMapCoeff (toS3Idx6 (pairTuple x y)) col : ℝ) * xFull P col) * w y := by
  intro α2 w
  let T : Fin 6 → Matrix (QubitIdx 6) (QubitIdx 6) ℂ := fun j => scaledPartialTrace j.succ P
  let R : Fin 6 → Matrix (QubitIdx 6) (QubitIdx 6) ℂ := fun j => (α2 : ℂ) • 1 - T j
  have hR_psd : ∀ j : Fin 6, (R j).PosSemidef := fun j => by
    have hd_nn : (0 : ℝ) ≤ (bx.d : ℝ) / 3200 := by positivity
    have hnn : 0 ≤ blochNormSq P 26 j.succ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hhi : Real.sqrt (blochNormSq P 26 j.succ) ≤ (bx.d : ℝ) / 3200 :=
      hA.r_rest_hi j.succ (Fin.succ_ne_zero j)
    have hr_le : blochNormSq P 26 j.succ ≤ ((bx.d : ℝ) / 3200) ^ 2 := by
      have hmul := mul_le_mul hhi hhi (Real.sqrt_nonneg _) hd_nn
      rw [← sq, ← sq, Real.sq_sqrt hnn] at hmul; exact hmul
    exact scaledComplement_posSemidef hA.code (by decide) j.succ hd_nn hr_le
  let A : Fin 6 → Matrix (QubitIdx 6) (QubitIdx 6) ℂ := fun j => if isR then R j else T j
  let B : Fin 6 → Matrix (QubitIdx 6) (QubitIdx 6) ℂ := fun j => if isSh then shadowMat (R j) else R j
  have hB_psd : ∀ j : Fin 6, (B j).PosSemidef := fun j => by
    cases isSh
    · exact hR_psd j
    · exact shadowMat_posSemidef (hR_psd j)
  have hcoeff_R : ∀ (j : Fin 6) (s : PauliStr 6),
      pauliCoeff (R j) s = ((if pauliWeight s = 0 then α2 * (64 / 52 : ℝ) else 0) - 1) * pauliCoeff (T j) s := by
    intro j s
    have hT0 : pauliCoeff (T j) 0 = 52 := by
      rw [pauliCoeff, pauliMat_zero, Matrix.mul_one]
      change (scaledPartialTrace j.succ P).trace.re = 52
      rw [scaledPartialTrace, Matrix.trace_smul, smul_eq_mul, partialTrace_trace, hA.code.trace_eq]; norm_num
    have hTs : pauliCoeff (T j) s = 2 * pauliCoeff P (j.succ.insertNth 0 s) := pauliCoeff_scaledPartialTrace j.succ P s
    change pauliCoeff ((α2 : ℂ) • 1 - scaledPartialTrace j.succ P) s = _
    rw [pauliCoeff_scaledComplement j.succ P α2 s, ← hTs]
    by_cases hs : s = 0
    · subst hs
      have hw0 : pauliWeight (0 : PauliStr 6) = 0 := by simp [pauliWeight]
      rw [if_pos rfl, if_pos hw0, hT0]; norm_num; ring
    · have hwn : pauliWeight s ≠ 0 := fun h => hs ((pauliWeight_eq_zero_iff s).mp h)
      rw [if_neg hs, if_neg hwn]; ring
  have hcoeff_Rt : ∀ (j : Fin 6) (s : PauliStr 6),
      pauliCoeff (shadowMat (R j)) s =
        ((if pauliWeight s = 0 then α2 * (64 / 52 : ℝ) else 0) - (-1 : ℝ) ^ pauliWeight s) * pauliCoeff (T j) s := by
    intro j s
    rw [pauliCoeff_shadowMat (hR_psd j).isHermitian, hcoeff_R j s]
    by_cases hw : pauliWeight s = 0
    · rw [if_pos hw, hw]; ring
    · rw [if_neg hw]; ring
  have hnorm_eq : ∀ (j : Fin 6) (t : Tuple5),
      normMoment3 (A j) (A j) (B j) t =
        brestFactor α2 isR isSh (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2)
          (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) * normMoment3 (T j) (T j) (T j) t := fun j t =>
    normMoment3_scale_eq fun p q hpq => by
      obtain ⟨hwp, hwq, hwx⟩ := pauliWeights_of_pairTuple p q
      rw [hpq] at hwp hwq hwx
      have hA_p : pauliCoeff (A j) p = (if isR then (if pauliWeight p = 0 then α2 * (64 / 52 : ℝ) else 0) - 1 else 1) * pauliCoeff (T j) p := by
        cases isR <;> simp [A, hcoeff_R]
      have hA_q : pauliCoeff (A j) q = (if isR then (if pauliWeight q = 0 then α2 * (64 / 52 : ℝ) else 0) - 1 else 1) * pauliCoeff (T j) q := by
        cases isR <;> simp [A, hcoeff_R]
      have hB_x : pauliCoeff (B j) (pauliXor p q) =
          (if isSh then (if pauliWeight (pauliXor p q) = 0 then α2 * (64 / 52 : ℝ) else 0) - (-1 : ℝ) ^ pauliWeight (pauliXor p q)
           else (if pauliWeight (pauliXor p q) = 0 then α2 * (64 / 52 : ℝ) else 0) - 1) * pauliCoeff (T j) (pauliXor p q) := by
        cases isSh <;> simp [B, hcoeff_R, hcoeff_Rt]
      rw [hA_p, hA_q, hB_x, hwp, hwq, hwx]
      unfold brestFactor; cases isR <;> cases isSh <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have havg_psd := avg_quad_nonneg (K := fun j => gammaAvg (A j) (B j)) (1 / 6 : ℝ) (by positivity) w
    (fun j => gammaAvg_psd (A j) (hB_psd j) w)
  refine quad_nonneg_of_eq w havg_psd fun x y => ?_
  have hsum6 : tuple5Sum (pairTuple x y) = 6 := tuple5Sum_funCounts (pairProfile x y)
  by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
  · have hper : ∀ j : Fin 6, gammaAvg (A j) (B j) x y =
        terwScalar (pairTuple x y) *
          brestFactor α2 isR isSh
            ((pairTuple x y).2.1 + (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.2)
            ((pairTuple x y).2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2)
            ((pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2) *
          normMoment (T j) (s3Tuple6 (toS3Idx6 (pairTuple x y))) := fun j => by
      rw [gammaAvg_eq_normMoment3 (hB_psd j).isHermitian x y]; dsimp only
      rw [hnorm_eq j, normMoment3_self_eq_normMoment,
        ← normMoment_canonize5 (T j) (t := pairTuple x y) hev,
        ← s3Tuple6_toS3Idx6 hsum6 hev]
      unfold terwScalar; rw [if_pos hev, if_pos hev]; ring
    simp_rw [hper, ← Finset.mul_sum]
    have havg := avg_normMoment_Trest_eq_xTrestMap P (toS3Idx6 (pairTuple x y))
    change (1 / 6 : ℝ) * (terwScalar (pairTuple x y) * _ * ∑ j : Fin 6,
      normMoment (scaledPartialTrace j.succ P) (s3Tuple6 (toS3Idx6 (pairTuple x y)))) = _
    rw [mul_left_comm, havg]
  · have hzero : ∀ j : Fin 6, gammaAvg (A j) (B j) x y = 0 := fun j => by
      rw [gammaAvg_eq_normMoment3 (hB_psd j).isHermitian x y, if_neg hev]
    simp_rw [hzero, Finset.sum_const_zero, mul_zero]
    simp [terwScalar, hev]

/-! ### Part 5: 6-Qubit Base Block Families (`TERW_P0/P1/Pp`) -/

/-- PSD kernel for `TERW_P0_P0_P0`, `TERW_P0_P0_P1`, `TERW_P1_P1_P0`, `TERW_P1_P1_P1`. -/
theorem terw6YKernel_psd {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) (bA bB : Bool) :
    ∀ w : PauliStr 6 → ℝ,
      0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6,
        w x * (terwScalar (pairTuple x y) * xFull P (vTriple bA bA bB (pairTuple x y))) * w y := by
  intro w
  let MA := if bA then Y1 P else Y0 P
  let MB := if bB then Y1 P else Y0 P
  have hMB : MB.PosSemidef := by cases bB <;> [exact Y0_psd hA; exact Y1_psd hA hb]
  refine quad_nonneg_of_eq w (gammaAvg_psd MA hMB w) fun x y => ?_
  rw [gammaAvg_eq_normMoment3 hMB.isHermitian x y]
  unfold terwScalar
  by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
  · rw [if_pos hev, if_pos hev]
    have h6 : tuple5Sum (pairTuple x y) = 6 := tuple5Sum_funCounts (pairProfile x y)
    have hY := normMoment3_Y_eq_xFull P bA bA bB h6 hev
    dsimp only [MA, MB]; rw [hY]
  · rw [if_neg hev, if_neg hev, zero_mul]

/-- PSD kernel for `TERW_Pp_Pp_Pp` (`isSh = false`) and `TERW_Pp_Pp_Ppt` (`isSh = true`). -/
theorem terw6PpKernel_psd {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) (isSh : Bool) :
    ∀ w : PauliStr 6 → ℝ,
      0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6,
        w x * (terwScalar (pairTuple x y) * shadowSign isSh (pairTuple x y) *
          ∑ col : Fin 375, (xT1MapCoeff (toS3Idx6 (pairTuple x y)) col : ℝ) * xFull P col) * w y := by
  intro w
  have hT1_psd : (T1 P).PosSemidef := (Y0_psd hA).add (Y1_psd hA hb)
  let B := if isSh then shadowMat (T1 P) else T1 P
  have hB : B.PosSemidef := by cases isSh <;> [exact hT1_psd; exact shadowMat_posSemidef hT1_psd]
  refine quad_nonneg_of_eq w (gammaAvg_psd (T1 P) hB w) fun x y => ?_
  have h6 : tuple5Sum (pairTuple x y) = 6 := tuple5Sum_funCounts (pairProfile x y)
  have hmap : (pairTuple x y).2.2.2.2 % 2 = 0 →
      normMoment3 (T1 P) (T1 P) (T1 P) (pairTuple x y) =
        ∑ col : Fin 375, (xT1MapCoeff (toS3Idx6 (pairTuple x y)) col : ℝ) * xFull P col := fun hev => by
    rw [normMoment3_self_eq_normMoment, ← normMoment_canonize5 (T1 P) (t := pairTuple x y) hev,
      ← s3Tuple6_toS3Idx6 h6 hev]
    exact normMoment_T1_eq_xT1Map P (toS3Idx6 (pairTuple x y))
  cases isSh
  · simp only [B, Bool.false_eq_true, ↓reduceIte, terwScalar, shadowSign]
    rw [gammaAvg_eq_normMoment3 hT1_psd.isHermitian x y]
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev, hmap hev]; ring
    · rw [if_neg hev, if_neg hev]; ring
  · simp only [B, ↓reduceIte, terwScalar, shadowSign]
    rw [gammaAvg_shadow_eq_normMoment3 hT1_psd x y]
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev, hmap hev]; ring
    · rw [if_neg hev, if_neg hev]; ring

/-! ### Part 6: 6-Qubit `Q̃₁` Block Families (`TERW_QT_*` & `TERW_QtQtQt*`) -/

/-- Exact value of the 4 `TERW_QT` family kernels (`T1_T1_Qt`, `T1_T1_Qt_shad`, `Y0_Y0_Qt`, `Y1_Y1_Qt`)
as a linear combination of `xFull P (vTriple b1 b2 b3 t)`! -/
noncomputable def qtVal (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (knd : Fin 4) (t : Tuple5) : ℝ :=
  let aR : ℝ := (bx.a : ℝ) / 3200
  let bR : ℝ := (bx.b : ℝ) / 3200
  let c0 : ℝ := (1 + bR)⁻¹
  let c1 : ℝ := (1 - aR)⁻¹
  let wc := t.2.2.1 + t.2.2.2.1 + t.2.2.2.2
  match knd with
  | 0 =>
      (if wc = 0 then (64 / 52 : ℝ) *
        (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, xFull P (vTriple b1 b2 b3 t)) else 0) +
      (∑ b1 : Bool, ∑ b2 : Bool,
        ((-c0) * xFull P (vTriple b1 b2 false t) + (-c1) * xFull P (vTriple b1 b2 true t)))
  | 1 =>
      (if wc = 0 then (64 / 52 : ℝ) *
        (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, xFull P (vTriple b1 b2 b3 t)) else 0) +
      ((-1 : ℝ) ^ wc) * (∑ b1 : Bool, ∑ b2 : Bool,
        ((-c0) * xFull P (vTriple b1 b2 false t) + (-c1) * xFull P (vTriple b1 b2 true t)))
  | 2 =>
      ((if wc = 0 then 64 / ((1 + aR) * 26) else 0) - c0) * xFull P (vTriple false false false t) +
      (-c1) * xFull P (vTriple false false true t)
  | 3 =>
      (-c0) * xFull P (vTriple true true false t) +
      ((if wc = 0 then 64 / ((1 - bR) * 26) else 0) - c1) * xFull P (vTriple true true true t)

/-- PSD kernel theorem for all 4 `TERW_QT_*` families! -/
theorem terw6QtKernel_psd {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) (knd : Fin 4) :
    ∀ w : PauliStr 6 → ℝ,
      0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6,
        w x * (terwScalar (pairTuple x y) * qtVal bx P knd (pairTuple x y)) * w y := by
  intro w
  let aR : ℝ := (bx.a : ℝ) / 3200
  let bR : ℝ := (bx.b : ℝ) / 3200
  let c0 : ℝ := (1 + bR)⁻¹
  let c1 : ℝ := (1 - aR)⁻¹
  have ha_nn : 0 ≤ aR := by dsimp only [aR]; positivity
  have hb_le : bR ≤ 1 / 3 := by
    have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    dsimp only [bR]; linarith only [this]
  have hr1_lo : aR ≤ pauliCoeff P (weight1Pauli 0 2) / 26 := hA.r1_lo
  have hr1_hi : pauliCoeff P (weight1Pauli 0 2) / 26 ≤ bR := hA.r1_hi
  have hQ_psd : (Qtilde1 bx P).PosSemidef := Qtilde1_psd hA hb
  have hY0_0 : pauliCoeff (Y0 P) 0 = (1 + pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y0_trace hA, Complex.ofReal_re]
  have hY1_0 : pauliCoeff (Y1 P) 0 = (1 - pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y1_trace hA, Complex.ofReal_re]
  have hT1_0 : pauliCoeff (T1 P) 0 = 52 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, T1_trace hA]; norm_num
  have hpauli_add1 : ∀ (M : Matrix (QubitIdx 6) (QubitIdx 6) ℂ) (δ : ℝ) (s : PauliStr 6),
      pauliCoeff (M + (δ : ℂ) • 1) s = pauliCoeff M s + if s = 0 then δ * 64 else 0 := fun M δ s => by
    unfold pauliCoeff
    rw [add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, pauliMat_trace, Complex.add_re]
    apply congr_arg ((M * pauliMat s).trace.re + ·)
    by_cases hs : s = 0
    · rw [if_pos hs, if_pos hs]
      have h64 : ((2 : ℂ) ^ 6) = (64 : ℂ) := by norm_num
      rw [h64, show (δ : ℂ) * 64 = (((δ * 64 : ℝ)) : ℂ) by push_cast; ring, Complex.ofReal_re]
    · rw [if_neg hs, if_neg hs, mul_zero, Complex.zero_re]
  have hT1_c : ∀ s : PauliStr 6, pauliCoeff (T1 P) s = pauliCoeff (Y0 P) s + pauliCoeff (Y1 P) s := fun s => by
    simp only [pauliCoeff, T1, add_mul, Matrix.trace_add, Complex.add_re]
  have hT1_Y : ∀ (t : Tuple5) (h6 : tuple5Sum t = 6) (hev : t.2.2.2.2 % 2 = 0) (b3 : Bool),
      normMoment3 (T1 P) (T1 P) (if b3 then Y1 P else Y0 P) t =
        ∑ b1 : Bool, ∑ b2 : Bool, xFull P (vTriple b1 b2 b3 t) := fun t h6 hev b3 => by
    have hbil := normMoment3_bilin2_eq (A := T1 P) (B0 := Y0 P) (B1 := Y1 P)
      (C := if b3 then Y1 P else Y0 P) (t := t) (a0 := 1) (a1 := 1)
      (fun p q _ => ⟨by simp [hT1_c], by simp [hT1_c]⟩)
    rw [hbil]
    have h00 := normMoment3_Y_eq_xFull P false false b3 h6 hev
    have h01 := normMoment3_Y_eq_xFull P false true b3 h6 hev
    have h10 := normMoment3_Y_eq_xFull P true false b3 h6 hev
    have h11 := normMoment3_Y_eq_xFull P true true b3 h6 hev
    simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
    rw [h00, h01, h10, h11]; simp only [Fintype.sum_bool]; ring
  have hnm_T1 : ∀ t : Tuple5, normMoment3 (T1 P) (T1 P) (Qtilde1 bx P) t =
      ((if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 then (64 / 52 : ℝ) else 0) - c0) *
        normMoment3 (T1 P) (T1 P) (Y0 P) t +
      ((if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 then (64 / 52 : ℝ) else 0) - c1) *
        normMoment3 (T1 P) (T1 P) (Y1 P) t := fun t =>
    normMoment3_lin2_eq fun p q hpq => by
      rw [pauliCoeff_Qtilde1]
      have hwx := pauliWeight_xor_eq_pairTuple p q; rw [hpq] at hwx
      by_cases h0 : pauliXor p q = 0
      · have hwc0 : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 := by rw [← hwx, h0]; simp [pauliWeight]
        rw [if_pos h0, if_pos hwc0, h0]
        have h64 : (64 : ℝ) = (64 / 52 : ℝ) * (pauliCoeff (Y0 P) 0 + pauliCoeff (Y1 P) 0) := by
          rw [← hT1_c 0, hT1_0]; norm_num
        dsimp only [c0, c1, aR, bR]; linarith only [h64]
      · have hwcne : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 ≠ 0 :=
          fun hc => h0 ((pauliWeight_eq_zero_iff _).mp (hwx.trans hc))
        rw [if_neg h0, if_neg hwcne]; dsimp only [c0, c1, aR, bR]; ring
  fin_cases knd
  · -- knd = 0: T1_T1_Qt
    refine quad_nonneg_of_eq w (gammaAvg_psd (T1 P) hQ_psd w) fun x y => ?_
    rw [gammaAvg_eq_normMoment3 hQ_psd.isHermitian x y]; dsimp only
    unfold terwScalar
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev]
      have h6 : tuple5Sum (pairTuple x y) = 6 := tuple5Sum_funCounts (pairProfile x y)
      rw [hnm_T1]
      have h0 := hT1_Y (pairTuple x y) h6 hev false; have h1 := hT1_Y (pairTuple x y) h6 hev true
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1]; dsimp only [qtVal, c0, c1, aR, bR]; simp only [Fintype.sum_bool]
      split_ifs <;> ring
    · rw [if_neg hev, if_neg hev, zero_mul]
  · -- knd = 1: T1_T1_Qt_shad
    refine quad_nonneg_of_eq w (gammaAvg_psd (T1 P) (shadowMat_posSemidef hQ_psd) w) fun x y => ?_
    rw [gammaAvg_shadow_eq_normMoment3 hQ_psd x y]; dsimp only
    unfold terwScalar
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev]
      have h6 : tuple5Sum (pairTuple x y) = 6 := tuple5Sum_funCounts (pairProfile x y)
      rw [hnm_T1]
      have h0 := hT1_Y (pairTuple x y) h6 hev false; have h1 := hT1_Y (pairTuple x y) h6 hev true
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1]; dsimp only [qtVal, c0, c1, aR, bR]; simp only [Fintype.sum_bool]
      by_cases hwc : (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2 = 0
      · simp only [if_pos hwc, hwc, ↓reduceIte, pow_zero]; ring
      · simp only [if_neg hwc, ↓reduceIte]; ring
    · rw [if_neg hev, if_neg hev, zero_mul]
  · -- knd = 2: Y0_Y0_Qt
    let δ0 : ℝ := (1 + pauliCoeff P (weight1Pauli 0 2) / 26) / (1 + aR) - 1
    have hδ0 : 0 ≤ δ0 := by
      have h1a : 0 < 1 + aR := by linarith only [ha_nn]
      dsimp only [δ0]; rw [sub_nonneg, one_le_div h1a]; linarith only [hr1_lo]
    have hM_psd : (Qtilde1 bx P + (δ0 : ℂ) • 1).PosSemidef := posSemidef_add_smul_one hQ_psd hδ0
    refine quad_nonneg_of_eq w (gammaAvg_psd (Y0 P) hM_psd w) fun x y => ?_
    rw [gammaAvg_eq_normMoment3 hM_psd.isHermitian x y]; dsimp only
    unfold terwScalar
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev]
      have h6 : tuple5Sum (pairTuple x y) = 6 := tuple5Sum_funCounts (pairProfile x y)
      have hnm : normMoment3 (Y0 P) (Y0 P) (Qtilde1 bx P + (δ0 : ℂ) • 1) (pairTuple x y) =
          ((if (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2 = 0
            then 64 / ((1 + aR) * 26) else 0) - c0) * normMoment3 (Y0 P) (Y0 P) (Y0 P) (pairTuple x y) +
          (-c1) * normMoment3 (Y0 P) (Y0 P) (Y1 P) (pairTuple x y) :=
        normMoment3_lin2_eq fun p q hpq => by
          rw [hpauli_add1, pauliCoeff_Qtilde1]
          have hwx := pauliWeight_xor_eq_pairTuple p q; rw [hpq] at hwx
          by_cases h0 : pauliXor p q = 0
          · have hwc0 : (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2 = 0 := by
              rw [← hwx, h0]; simp [pauliWeight]
            rw [if_pos h0, if_pos h0, if_pos hwc0, h0]
            have h64 : 64 + δ0 * 64 = (64 / ((1 + aR) * 26)) * pauliCoeff (Y0 P) 0 := by
              rw [hY0_0]; dsimp only [δ0]
              have h1a : (1 + aR : ℝ) ≠ 0 := ne_of_gt (by linarith only [ha_nn])
              field_simp [h1a]; ring
            dsimp only [c0, c1, aR, bR]; linarith only [h64]
          · have hwcne : (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2 ≠ 0 :=
              fun hc => h0 ((pauliWeight_eq_zero_iff _).mp (hwx.trans hc))
            rw [if_neg h0, if_neg h0, if_neg hwcne]; dsimp only [c0, c1, aR, bR]; ring
      rw [hnm]
      have hy0 := normMoment3_Y_eq_xFull P false false false h6 hev
      have hy1 := normMoment3_Y_eq_xFull P false false true h6 hev
      simp only [Bool.false_eq_true, ↓reduceIte] at hy0 hy1
      rw [hy0, hy1]; dsimp only [qtVal, c0, c1, aR, bR]
    · rw [if_neg hev, if_neg hev, zero_mul]
  · -- knd = 3: Y1_Y1_Qt
    let δ1 : ℝ := (1 - pauliCoeff P (weight1Pauli 0 2) / 26) / (1 - bR) - 1
    have hδ1 : 0 ≤ δ1 := by
      have h1b : 0 < 1 - bR := by linarith only [hb_le]
      dsimp only [δ1]; rw [sub_nonneg, one_le_div h1b]; linarith only [hr1_hi]
    have hM_psd : (Qtilde1 bx P + (δ1 : ℂ) • 1).PosSemidef := posSemidef_add_smul_one hQ_psd hδ1
    refine quad_nonneg_of_eq w (gammaAvg_psd (Y1 P) hM_psd w) fun x y => ?_
    rw [gammaAvg_eq_normMoment3 hM_psd.isHermitian x y]; dsimp only
    unfold terwScalar
    by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
    · rw [if_pos hev, if_pos hev]
      have h6 : tuple5Sum (pairTuple x y) = 6 := tuple5Sum_funCounts (pairProfile x y)
      have hnm : normMoment3 (Y1 P) (Y1 P) (Qtilde1 bx P + (δ1 : ℂ) • 1) (pairTuple x y) =
          (-c0) * normMoment3 (Y1 P) (Y1 P) (Y0 P) (pairTuple x y) +
          ((if (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2 = 0
            then 64 / ((1 - bR) * 26) else 0) - c1) * normMoment3 (Y1 P) (Y1 P) (Y1 P) (pairTuple x y) :=
        normMoment3_lin2_eq fun p q hpq => by
          rw [hpauli_add1, pauliCoeff_Qtilde1]
          have hwx := pauliWeight_xor_eq_pairTuple p q; rw [hpq] at hwx
          by_cases h0 : pauliXor p q = 0
          · have hwc0 : (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2 = 0 := by
              rw [← hwx, h0]; simp [pauliWeight]
            rw [if_pos h0, if_pos h0, if_pos hwc0, h0]
            have h64 : 64 + δ1 * 64 = (64 / ((1 - bR) * 26)) * pauliCoeff (Y1 P) 0 := by
              rw [hY1_0]; dsimp only [δ1]
              have h1b : (1 - bR : ℝ) ≠ 0 := ne_of_gt (by linarith only [hb_le])
              field_simp [h1b]; ring
            dsimp only [c0, c1, aR, bR]; linarith only [h64]
          · have hwcne : (pairTuple x y).2.2.1 + (pairTuple x y).2.2.2.1 + (pairTuple x y).2.2.2.2 ≠ 0 :=
              fun hc => h0 ((pauliWeight_eq_zero_iff _).mp (hwx.trans hc))
            rw [if_neg h0, if_neg h0, if_neg hwcne]; dsimp only [c0, c1, aR, bR]; ring
      rw [hnm]
      have hy0 := normMoment3_Y_eq_xFull P true true false h6 hev
      have hy1 := normMoment3_Y_eq_xFull P true true true h6 hev
      simp only [Bool.false_eq_true, ↓reduceIte] at hy0 hy1
      rw [hy0, hy1]; dsimp only [qtVal, c0, c1, aR, bR]
    · rw [if_neg hev, if_neg hev, zero_mul]

/-- Exact value of the `TERW_QtQtQt` (`isSh = false`) and `TERW_QtQtQt_shad` (`isSh = true`)
kernel on tuples with `n1+n2+n4 > 0` and `n1+n3+n4 > 0`! -/
noncomputable def qt3Val (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (isSh : Bool) (t : Tuple5) : ℝ :=
  let aR : ℝ := (bx.a : ℝ) / 3200
  let bR : ℝ := (bx.b : ℝ) / 3200
  let c0 : ℝ := (1 + bR)⁻¹
  let c1 : ℝ := (1 - aR)⁻¹
  let TrQt_max : ℝ := 64 - 26 * (1 + aR) * c0 - 26 * (1 - bR) * c1
  let wc := t.2.2.1 + t.2.2.2.1 + t.2.2.2.2
  if t.2.1 + t.2.2.1 + t.2.2.2.2 = 0 ∨ t.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 then 0
  else if wc = 0 then
    (TrQt_max / 52) *
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (if b1 then c1 else c0) * (if b2 then c1 else c0) * xFull P (vTriple b1 b2 b3 t)
  else
    -(shadowSign isSh t) *
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (if b1 then c1 else c0) * (if b2 then c1 else c0) * (if b3 then c1 else c0) *
          xFull P (vTriple b1 b2 b3 t)

/-- Exact PSD kernel evaluation for `TERW_QtQtQt` / `TERW_QtQtQt_shad`! -/
theorem terw6Qt3Block_psd {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) (hab : bx.a ≤ bx.b) (isSh : Bool) :
    ∃ f : Tuple5 → ℝ,
      (∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * f (pairTuple x y) * w y) ∧
      (∀ t : Tuple5, t.2.2.2.2 % 2 ≠ 0 → f t = 0) ∧
      (∀ t : Tuple5, tuple5Sum t = 6 → t.2.1 + t.2.2.1 + t.2.2.2.2 ≠ 0 → t.2.1 + t.2.2.2.1 + t.2.2.2.2 ≠ 0 →
        f t = terwScalar t * qt3Val bx P isSh t) := by
  let aR : ℝ := (bx.a : ℝ) / 3200
  let bR : ℝ := (bx.b : ℝ) / 3200
  let c0 : ℝ := (1 + bR)⁻¹
  let c1 : ℝ := (1 - aR)⁻¹
  let TrQt_max : ℝ := 64 - 26 * (1 + aR) * c0 - 26 * (1 - bR) * c1
  have hQ_psd : (Qtilde1 bx P).PosSemidef := Qtilde1_psd hA hb
  have htr_le : (Qtilde1 bx P).trace.re ≤ TrQt_max := by
    have htr : (Qtilde1 bx P).trace.re =
        64 - c0 * ((1 + pauliCoeff P (weight1Pauli 0 2) / 26) * 26) -
             c1 * ((1 - pauliCoeff P (weight1Pauli 0 2) / 26) * 26) := by
      have h0 := pauliCoeff_Qtilde1 bx P 0
      rw [if_pos rfl] at h0
      have hY0_0 : pauliCoeff (Y0 P) 0 = (1 + pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
        rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y0_trace hA, Complex.ofReal_re]
      have hY1_0 : pauliCoeff (Y1 P) 0 = (1 - pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
        rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y1_trace hA, Complex.ofReal_re]
      have hQ0 : pauliCoeff (Qtilde1 bx P) 0 = (Qtilde1 bx P).trace.re := by
        rw [pauliCoeff, pauliMat_zero, Matrix.mul_one]
      rw [← hQ0, h0, hY0_0, hY1_0]
    rw [htr]
    have hr1_lo : aR ≤ pauliCoeff P (weight1Pauli 0 2) / 26 := hA.r1_lo
    have hr1_hi : pauliCoeff P (weight1Pauli 0 2) / 26 ≤ bR := hA.r1_hi
    generalize pauliCoeff P (weight1Pauli 0 2) / 26 = r1 at hr1_lo hr1_hi
    have hbR_le : bR ≤ 1 / 3 := by
      have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
      dsimp only [bR]; linarith only [this]
    have haR_nn : 0 ≤ aR := by dsimp only [aR]; positivity
    have habR : aR ≤ bR := by
      have : (bx.a : ℝ) ≤ (bx.b : ℝ) := by exact_mod_cast hab
      dsimp only [aR, bR]; linarith only [this]
    have hc0_pos : 0 < c0 := inv_pos.mpr (by linarith only [haR_nn, habR])
    have hc1_pos : 0 < c1 := inv_pos.mpr (by linarith only [hbR_le, habR])
    change 64 - c0 * ((1 + r1) * 26) - c1 * ((1 - r1) * 26) ≤ 64 - 26 * (1 + aR) * c0 - 26 * (1 - bR) * c1
    nlinarith only [hr1_lo, hr1_hi, hc0_pos, hc1_pos]
  let δQt : ℝ := (TrQt_max - (Qtilde1 bx P).trace.re) / 64
  have hδQt : 0 ≤ δQt := div_nonneg (sub_nonneg.mpr htr_le) (by norm_num)
  let M : Matrix (QubitIdx 6) (QubitIdx 6) ℂ := Qtilde1 bx P + (δQt : ℂ) • 1
  have hM_psd : M.PosSemidef := posSemidef_add_smul_one hQ_psd hδQt
  let B : Matrix (QubitIdx 6) (QubitIdx 6) ℂ := if isSh then shadowMat M else M
  have hB_psd : B.PosSemidef := by cases isSh <;> [exact hM_psd; exact shadowMat_posSemidef hM_psd]
  refine ⟨fun t => terwScalar t * (if isSh then shadowSign true t else 1) * normMoment3 (Qtilde1 bx P) (Qtilde1 bx P) M t, ?_, fun t hodd => by simp [terwScalar, hodd], ?_⟩
  · intro w
    refine quad_nonneg_of_eq w (gammaAvg_psd (Qtilde1 bx P) hB_psd w) fun x y => ?_
    cases isSh
    · simp only [B, Bool.false_eq_true, ↓reduceIte, terwScalar]
      rw [gammaAvg_eq_normMoment3 hM_psd.isHermitian x y]; dsimp only
      by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
      · rw [if_pos hev, if_pos hev]; ring
      · rw [if_neg hev, if_neg hev]; ring
    · simp only [B, ↓reduceIte, terwScalar, shadowSign]
      rw [gammaAvg_shadow_eq_normMoment3 hM_psd x y]; dsimp only
      by_cases hev : (pairTuple x y).2.2.2.2 % 2 = 0
      · rw [if_pos hev, if_pos hev]; ring
      · rw [if_neg hev, if_neg hev]; ring
  · intro t h6 hne1 hne2
    dsimp only
    by_cases hev : t.2.2.2.2 % 2 = 0
    · have hM0 : pauliCoeff M 0 = TrQt_max := by
        simp only [M, pauliCoeff, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul, pauliMat_zero, Matrix.mul_one, Complex.add_re]
        have h1 : (1 : Matrix (QubitIdx 6) (QubitIdx 6) ℂ).trace = (64 : ℂ) := by
          rw [Matrix.trace_one]; simp [QubitIdx]
        rw [h1, show (δQt : ℂ) * 64 = (((δQt * 64 : ℝ)) : ℂ) by push_cast; ring, Complex.ofReal_re]
        dsimp only [δQt]; ring
      have hM_ne : ∀ s : PauliStr 6, s ≠ 0 →
          pauliCoeff M s = -(c0 * pauliCoeff (Y0 P) s + c1 * pauliCoeff (Y1 P) s) := fun s hs => by
        have hq := pauliCoeff_Qtilde1 bx P s; rw [if_neg hs] at hq
        change ((Qtilde1 bx P + (δQt : ℂ) • 1) * pauliMat s).trace.re = _
        rw [add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, pauliMat_trace, if_neg hs, mul_zero, Complex.add_re, Complex.zero_re, add_zero]
        change pauliCoeff (Qtilde1 bx P) s = _; rw [hq]; dsimp only [c0, c1, aR, bR]; ring
      have hT1_0 : pauliCoeff (Y0 P) 0 + pauliCoeff (Y1 P) 0 = 52 := by
        have h := T1_trace hA; rw [T1, Matrix.trace_add] at h
        have hre := congr_arg Complex.re h
        simpa [pauliCoeff, pauliMat_zero, Matrix.mul_one] using hre
      have hbil := normMoment3_bilin2_eq (A := Qtilde1 bx P) (B0 := Y0 P) (B1 := Y1 P)
        (C := M) (t := t) (a0 := -c0) (a1 := -c1) (fun p q hpq => by
          obtain ⟨hwp, hwq, _⟩ := pauliWeights_of_pairTuple p q
          rw [hpq] at hwp hwq
          have hp0 : p ≠ 0 := fun hp => hne1 (by rw [← hwp, hp]; simp [pauliWeight])
          have hq0 : q ≠ 0 := fun hq => hne2 (by rw [← hwq, hq]; simp [pauliWeight])
          refine ⟨?_, ?_⟩
          · rw [pauliCoeff_Qtilde1 bx P p, if_neg hp0]; dsimp only [c0, c1, aR, bR]; ring
          · rw [pauliCoeff_Qtilde1 bx P q, if_neg hq0]; dsimp only [c0, c1, aR, bR]; ring)
      have hM_lin : ∀ (b1 b2 : Bool),
          normMoment3 (if b1 then Y1 P else Y0 P) (if b2 then Y1 P else Y0 P) M t =
            (if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 then TrQt_max / 52 else -c0) *
              xFull P (vTriple b1 b2 false t) +
            (if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 then TrQt_max / 52 else -c1) *
              xFull P (vTriple b1 b2 true t) := fun b1 b2 => by
        have hlin := normMoment3_lin2_eq
          (A1 := if b1 then Y1 P else Y0 P) (A2 := if b2 then Y1 P else Y0 P)
          (A3 := M) (B3 := Y0 P) (C3 := Y1 P) (t := t)
          (c1 := if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 then TrQt_max / 52 else -c0)
          (c2 := if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 then TrQt_max / 52 else -c1)
          (fun p q hpq => by
            have hwx := pauliWeight_xor_eq_pairTuple p q; rw [hpq] at hwx
            by_cases hwc : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
            · have hx0 : pauliXor p q = 0 := (pauliWeight_eq_zero_iff _).mp (hwx.trans hwc)
              simp only [if_pos hwc, hx0, hM0]
              have hfac : TrQt_max = (TrQt_max / 52) * (pauliCoeff (Y0 P) 0 + pauliCoeff (Y1 P) 0) := by
                rw [hT1_0]; ring
              linarith only [hfac]
            · have hx0 : pauliXor p q ≠ 0 := fun hx => hwc (by rw [← hwx, hx]; simp [pauliWeight])
              simp only [if_neg hwc, hM_ne _ hx0]; ring)
        rw [hlin]
        have hy0 := normMoment3_Y_eq_xFull P b1 b2 false h6 hev
        have hy1 := normMoment3_Y_eq_xFull P b1 b2 true h6 hev
        simp only [Bool.false_eq_true, ↓reduceIte] at hy0 hy1
        rw [hy0, hy1]
      have hm00 := hM_lin false false; have hm01 := hM_lin false true
      have hm10 := hM_lin true false; have hm11 := hM_lin true true
      simp only [Bool.false_eq_true, ↓reduceIte] at hm00 hm01 hm10 hm11
      rw [hbil, hm00, hm01, hm10, hm11]
      dsimp only [qt3Val, c0, c1, aR, bR, TrQt_max]
      rw [if_neg (not_or.mpr ⟨hne1, hne2⟩)]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      by_cases hwc : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
      · simp only [if_pos hwc]
        cases isSh
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [shadowSign, ↓reduceIte]; rw [hwc, pow_zero]; ring
      · simp only [if_neg hwc]
        cases isSh
        · simp only [shadowSign, Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [shadowSign, ↓reduceIte]; ring
    · simp [terwScalar, hev]

/-! ### Part 7: 6-Qubit `{X₁, Y₁}` Block Families (`TERW_XY_{P, Ptilde, I-P}_{sp, sm}`) -/

/-- Exact value of the 6 `TERW_XY` family kernels (`tc = 0: P, 1: Ptilde, 2: I-P`, `sgn ∈ {+1, -1}`). -/
noncomputable def xyVal (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (tc : Fin 3) (sgn : ℝ) (t : Tuple5) : ℝ :=
  let wc := t.2.2.1 + t.2.2.2.1 + t.2.2.2.2
  if t.2.2.2.2 % 2 = 0 then
    (match tc with
     | 0 => 1
     | 1 => (-1 : ℝ) ^ wc
     | 2 => if wc = 0 then (128 / 26 : ℝ) - 1 else -1) * xFull P (vXX t)
  else
    (match tc with
     | 0 => sgn
     | 1 => sgn * (-1 : ℝ) ^ (1 + wc)
     | 2 => -sgn) * xFull P (vXY t)

/-- PSD kernel theorem for all 6 `TERW_XY_*` families! -/
theorem terw6XYKernel_psd {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (tc : Fin 3) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    ∀ w : PauliStr 6 → ℝ,
      0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6,
        w x * xyVal P tc sgn (pairTuple x y) * w y := by
  intro w
  let B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ :=
    match tc with
    | 0 => P
    | 1 => shadowMat P
    | 2 => 1 - P
  have hB : B.PosSemidef := by
    fin_cases tc
    · exact hA.code.posSemidef
    · exact shadowMat_posSemidef hA.code.posSemidef
    · exact one_sub_P_psd hA.code
  refine quad_nonneg_of_eq w (gammaXYAvg_psd P hB hsgn w) fun x y => ?_
  obtain ⟨hP, hSh, h1mP⟩ := gammaXYAvg_eval_all hA sgn x y
  fin_cases tc
  · simpa [B, xyVal] using hP
  · simpa [B, xyVal] using hSh
  · simpa [B, xyVal] using h1mP

end OqpA49
