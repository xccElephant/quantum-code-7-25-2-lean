import OqpA49.Model375Eqs

/-!
# First-Principles Soundness of All 39 Active Inequalities & All 298 Terwilliger PSD Blocks

Proves from first principles for any `AlignedCodeInBox bx P` with valid box `3 * bx.b ≤ 3200`,
`bx.a ≤ bx.b`, `bx.c ≤ bx.d ≤ bx.b`:
1. All **39** active inequalities (`AI_nn`, `AZ_nn`, `A_XY_nn`, `S0_0`, `S6Qt_1`, `box_A0Z_lo`,
   `box_A1I_lo`, `box_tr000_lo`, `box_tr001_lo`, `box_tr110_hi`, `box_tr111_lo`, `box_tr111_hi`,
   `pt_01_lo/hi_w`, `pt_10_lo/hi_w`);
2. Polymorphic `G_n`-symmetrized Terwilliger kernel theorem `gammaAvg3_eq_normMoment3` +
   `gammaXYMat_psd` / `gammaXYAvg_eq_zXX_zXY` covering ALL **298** active Terwilliger PSD blocks
   across all **24** block families via `block_psd_of_gst_kernel` (`TerwilligerBlocks.lean`)!
-/

namespace OqpA49

open scoped Matrix BigOperators ComplexOrder

/-! ### Part 1: All 39 Active Inequalities -/

lemma weightAI_nonneg (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (w : ℕ) : 0 ≤ weightAI P w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma weightAZ_nonneg (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (w : ℕ) : 0 ≤ weightAZ P w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma weightAXY_nonneg (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (w : ℕ) : 0 ≤ weightAXY P w :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `S0_0`: `(1/128) ∑_{i=0}^6 (-1)^i (AI_i - AZ_i - AXY_i) = weightS P 0 ≥ 0`! -/
theorem ineq_S0_0 {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    0 ≤ (1 / 128 : ℝ) * ∑ i ∈ Finset.range 7,
      ((-1 : ℝ) ^ i) * (weightAI P i - weightAZ P i - weightAXY P i) := by
  have hP_psd : P.PosSemidef := by
    have hsq : Pᴴ * P = P := by rw [hA.code.hermitian.eq, hA.code.idempotent]
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self P
  have hS := weightS_nonneg hP_psd 0
  have heq : weightS P 0 = (1 / 128 : ℝ) * ∑ i ∈ Finset.range 7,
      ((-1 : ℝ) ^ i) * (weightAI P i - weightAZ P i - weightAXY P i) := by
    rw [weightS]
    have h27 : ((2 : ℝ) ^ 7)⁻¹ = (1 / 128 : ℝ) := by norm_num
    rw [h27]
    apply congr_arg ((1 / 128 : ℝ) * ·)
    -- `∑ j ∈ range 8, (-1)^j * K_0(j; 7) * weightA P j = ∑ j ∈ range 8, (-1)^j * weightA P j`
    -- `= ∑ s : PauliStr 7, (-1)^{wt(s)} c_s(P)^2`!
    have hk0 : ∀ j : ℕ, krawtchouk 0 j 7 = 1 := fun j => by simp [krawtchouk]
    have hstep1 : (∑ j ∈ Finset.range 8, ((-1 : ℝ) ^ j) * (krawtchouk 0 j 7 : ℝ) * weightA P j) =
        ∑ s : PauliStr 7, ((-1 : ℝ) ^ pauliWeight s) * (pauliCoeff P s) ^ 2 := by
      rw [sum_pauli_by_weight]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hk0, Int.cast_one, mul_one, weightA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
    rw [hstep1]
    let e : Fin 4 × PauliStr 6 ≃ PauliStr 7 :=
      Equiv.mk (fun x => Fin.cons x.1 x.2) (fun s => (s 0, fun i => s i.succ))
        (fun x => by ext <;> simp) (fun s => by funext q; refine Fin.cases ?_ ?_ q <;> simp)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hwt_cons : ∀ (p0 : Fin 4) (s : PauliStr 6),
        pauliWeight (Fin.cons p0 s) = (if p0 = 0 then 0 else 1) + pauliWeight s := fun p0 s => by
      unfold pauliWeight
      let S := Finset.univ.filter fun q : Fin 7 => (Fin.cons (α := fun _ => Fin 4) p0 s) q ≠ 0
      have hc := (Finset.card_filter_add_card_filter_not (s := S) (p := (· = 0))).symm
      have h0 : (S.filter (· = 0)).card = if p0 = 0 then 0 else 1 := by
        by_cases hp : p0 = 0
        · rw [if_pos hp]; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
          intro q hq hq0; subst hq0; exact (Finset.mem_filter.mp hq).2 (by simpa using hp)
        · rw [if_neg hp]
          have : S.filter (· = 0) = {0} := by
            ext q; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rw [h]; simpa using hp, h⟩⟩
          rw [this, Finset.card_singleton]
      have h1 : (S.filter (· ≠ 0)).card = (Finset.univ.filter fun i : Fin 6 => s i ≠ 0).card := by
        symm; refine Finset.card_bij (fun (i : Fin 6) _ => i.succ) ?_ ?_ ?_
        · intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩, Fin.succ_ne_zero i⟩
        · intro _ _ _ _ h; exact Fin.succ_injective _ h
        · intro q hq; obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hq).2
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩, rfl⟩
      exact hc.trans (by rw [h0, h1])
    have hper : ∀ p0 : Fin 4,
        (∑ s : PauliStr 6, ((-1 : ℝ) ^ pauliWeight (Fin.cons p0 s)) * (pauliCoeff P (Fin.cons p0 s)) ^ 2) =
        (if p0 = 0 then (1 : ℝ) else -1) * ∑ i ∈ Finset.range 7, ((-1 : ℝ) ^ i) *
          ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = i), (pauliCoeff P (Fin.cons p0 s)) ^ 2 := by
      intro p0
      rw [sum_pauli_by_weight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hwt_cons, (Finset.mem_filter.mp hs).2, pow_add]
      split_ifs <;> simp <;> ring
    change (∑ p0 : Fin 4, ∑ s : PauliStr 6, ((-1 : ℝ) ^ pauliWeight (Fin.cons p0 s)) * (pauliCoeff P (Fin.cons p0 s)) ^ 2) = _
    rw [Finset.sum_congr rfl fun p0 _ => hper p0, Fin.sum_univ_four]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAI : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = i), (pauliCoeff P (Fin.cons 0 s)) ^ 2) = weightAI P i := rfl
    have hAZ : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = i), (pauliCoeff P (Fin.cons 3 s)) ^ 2) = weightAZ P i := rfl
    have hAXY : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = i), (pauliCoeff P (Fin.cons 1 s)) ^ 2) +
        (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = i), (pauliCoeff P (Fin.cons 2 s)) ^ 2) = weightAXY P i := by
      unfold weightAXY; rw [Finset.sum_add_distrib]
    rw [hAI, hAZ]
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h20, h30]
    linear_combination -((-1 : ℝ) ^ i) * hAXY
  rw [← heq]; exact hS

/-- Exact `pauliCoeff (Qtilde1 bx P) s` for `s ≠ 0` and `s = 0`! -/
lemma pauliCoeff_Qtilde1 (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (s : PauliStr 6) :
    pauliCoeff (Qtilde1 bx P) s =
      (if s = 0 then (64 : ℝ) else 0)
      - (1 + (bx.b : ℝ) / 3200)⁻¹ * pauliCoeff (Y0 P) s
      - (1 - (bx.a : ℝ) / 3200)⁻¹ * pauliCoeff (Y1 P) s := by
  unfold Qtilde1 pauliCoeff
  simp only [sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, pauliMat_trace, Complex.sub_re]
  have h1 : (if s = 0 then (2 : ℂ) ^ 6 else 0).re = if s = 0 then (64 : ℝ) else 0 := by
    by_cases hs : s = 0 <;> simp [hs]; norm_num
  have h2 : ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z).re = c * z.re := fun c z => by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [h1, h2, h2]

/-- Exact `S6Qt_1` inequality: lifted 6-qubit shadow `weightS (Qtilde1 bx P) 1 ≥ 0`! -/
theorem ineq_S6Qt_1 {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) (hab : bx.a ≤ bx.b) :
    let aR : ℝ := (bx.a : ℝ) / 3200
    let bR : ℝ := (bx.b : ℝ) / 3200
    let c0 : ℝ := (1 + bR)⁻¹
    let c1 : ℝ := (1 - aR)⁻¹
    let TrQt_max : ℝ := 64 - 26 * (1 + aR) * c0 - 26 * (1 - bR) * c1
    0 ≤ (1 / 64 : ℝ) *
      ((krawtchouk 1 0 6 : ℝ) * TrQt_max ^ 2 +
       ∑ w ∈ Finset.Ico 1 7, ((-1 : ℝ) ^ w) * (krawtchouk 1 w 6 : ℝ) *
         ((Nat.choose 6 w : ℝ) / 52) *
           (c0 ^ 2 * (xFull P (vTriple false false false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false false true (6 - w, w, 0, 0, 0))) +
            2 * c0 * c1 * (xFull P (vTriple false true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false true true (6 - w, w, 0, 0, 0))) +
            c1 ^ 2 * (xFull P (vTriple true true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple true true true (6 - w, w, 0, 0, 0))))) := by
  intro aR bR c0 c1 TrQt_max
  have hQ_psd := Qtilde1_psd hA hb
  have hS := weightS_nonneg hQ_psd 1
  rw [weightS] at hS
  have h26 : ((2 : ℝ) ^ 6)⁻¹ = (1 / 64 : ℝ) := by norm_num
  rw [h26] at hS
  have hrange : (Finset.range 7) = insert 0 (Finset.Ico 1 7) := by decide
  rw [hrange, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Ico 1 7)] at hS
  have htr_le : (Qtilde1 bx P).trace.re ≤ TrQt_max := by
    have htr0 : (Qtilde1 bx P).trace.re = pauliCoeff (Qtilde1 bx P) 0 := by
      simp [pauliCoeff, pauliMat_zero]
    rw [htr0, pauliCoeff_Qtilde1]
    simp only [↓reduceIte]
    have hy0 : pauliCoeff (Y0 P) 0 = (1 + pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
      rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y0_trace hA, Complex.ofReal_re]
    have hy1 : pauliCoeff (Y1 P) 0 = (1 - pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
      rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y1_trace hA, Complex.ofReal_re]
    rw [hy0, hy1]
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
  have htr_nn : 0 ≤ (Qtilde1 bx P).trace.re := by
    simpa using trace_mul_nonneg_of_posSemidef hQ_psd Matrix.PosSemidef.one
  have hA0 : weightA (Qtilde1 bx P) 0 = ((Qtilde1 bx P).trace.re) ^ 2 := by
    rw [weightA, filter_pauliWeight_zero, Finset.sum_singleton]
    simp [pauliCoeff, pauliMat_zero]
  have hA0_le : weightA (Qtilde1 bx P) 0 ≤ TrQt_max ^ 2 := by
    rw [hA0]; nlinarith only [htr_le, htr_nn]
  have hk10 : (0 : ℝ) ≤ (krawtchouk 1 0 6 : ℝ) := by
    have : krawtchouk 1 0 6 = 18 := by decide
    rw [this]; norm_num
  -- Exact formula for `weightA (Qtilde1 bx P) w` (`1 ≤ w ≤ 6`) in terms of `xFull P`!
  have hAw : ∀ w ∈ Finset.Ico 1 7,
      weightA (Qtilde1 bx P) w = ((Nat.choose 6 w : ℝ) / 52) *
        (c0 ^ 2 * (xFull P (vTriple false false false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false false true (6 - w, w, 0, 0, 0))) +
         2 * c0 * c1 * (xFull P (vTriple false true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false true true (6 - w, w, 0, 0, 0))) +
         c1 ^ 2 * (xFull P (vTriple true true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple true true true (6 - w, w, 0, 0, 0)))) := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Ico.mp hw).1
    have hw6 : w ≤ 6 := Nat.le_of_lt_succ (Finset.mem_Ico.mp hw).2
    have hsum6 : tuple5Sum (6 - w, w, 0, 0, 0) = 6 := by simp [tuple5Sum]; omega
    have hmn : multinom5 (6 - w, w, 0, 0, 0) = Nat.choose 6 w := by
      have hf : ∀ k : Fin 7, multinom5 (6 - k.1, k.1, 0, 0, 0) = Nat.choose 6 k.1 := by decide
      exact hf ⟨w, by omega⟩
    have hcw : (Nat.choose 6 w : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hw6).ne'
    have hdiag_pair : ∀ (b1 b2 : Bool),
        (xFull P (vTriple b1 b2 false (6 - w, w, 0, 0, 0)) + xFull P (vTriple b1 b2 true (6 - w, w, 0, 0, 0))) *
          ((Nat.choose 6 w : ℝ) / 52) =
        ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
          pauliCoeff (if b1 then Y1 P else Y0 P) s * pauliCoeff (if b2 then Y1 P else Y0 P) s := by
      intro b1 b2
      rw [← normMoment3_Y_eq_xFull P b1 b2 false hsum6 rfl, ← normMoment3_Y_eq_xFull P b1 b2 true hsum6 rfl]
      simp only [normMoment3, hmn, ← add_div, Bool.false_eq_true, ↓reduceIte]
      have hsum_raw : rawMoment3 (if b1 then Y1 P else Y0 P) (if b2 then Y1 P else Y0 P) (Y0 P) (6 - w, w, 0, 0, 0) +
          rawMoment3 (if b1 then Y1 P else Y0 P) (if b2 then Y1 P else Y0 P) (Y1 P) (6 - w, w, 0, 0, 0) =
          52 * ∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
            pauliCoeff (if b1 then Y1 P else Y0 P) s * pauliCoeff (if b2 then Y1 P else Y0 P) s := by
        unfold rawMoment3
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        by_cases hwt : pauliWeight p = w
        · rw [if_pos hwt, Finset.sum_eq_single p]
          · have ht := (pairTuple_diag_iff hw6 p p).mpr ⟨rfl, hwt⟩
            simp only [if_pos ht, pairEps_self, pauliXor_self, Int.cast_one, one_mul, mul_assoc]
            have hT0 : pauliCoeff (Y0 P) 0 + pauliCoeff (Y1 P) 0 = 52 := by
              have h := T1_trace hA
              rw [T1, Matrix.trace_add] at h
              have hre := congr_arg Complex.re h
              simpa [pauliCoeff, pauliMat_zero, Matrix.mul_one] using hre
            linear_combination pauliCoeff (if b1 then Y1 P else Y0 P) p *
              (pauliCoeff (if b2 then Y1 P else Y0 P) p * hT0)
          · intro q _ hqp; rw [if_neg (fun h => hqp ((pairTuple_diag_iff hw6 p q).mp h).1.symm), if_neg (fun h => hqp ((pairTuple_diag_iff hw6 p q).mp h).1.symm)]; ring
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hwt]; refine Finset.sum_eq_zero fun q _ => ?_
          rw [if_neg (fun h => hwt ((pairTuple_diag_iff hw6 p q).mp h).2), if_neg (fun h => hwt ((pairTuple_diag_iff hw6 p q).mp h).2)]; ring
      rw [hsum_raw]; field_simp [hcw]
    have h00 := hdiag_pair false false; have h01 := hdiag_pair false true; have h11 := hdiag_pair true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h11
    unfold weightA
    have hexp : ∀ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
        (pauliCoeff (Qtilde1 bx P) s) ^ 2 =
        c0 ^ 2 * (pauliCoeff (Y0 P) s * pauliCoeff (Y0 P) s) +
        2 * c0 * c1 * (pauliCoeff (Y0 P) s * pauliCoeff (Y1 P) s) +
        c1 ^ 2 * (pauliCoeff (Y1 P) s * pauliCoeff (Y1 P) s) := by
      intro s hs
      have hsne : s ≠ 0 := by
        intro h0; subst h0; have : pauliWeight (0 : PauliStr 6) = 0 := by simp [pauliWeight]
        have := (Finset.mem_filter.mp hs).2; omega
      rw [pauliCoeff_Qtilde1, if_neg hsne]; dsimp only [c0, c1, aR, bR]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← h00, ← h01, ← h11]
    ring
  have hsum_eq : (∑ w ∈ Finset.Ico 1 7, ((-1 : ℝ) ^ w) * (krawtchouk 1 w 6 : ℝ) * weightA (Qtilde1 bx P) w) =
      ∑ w ∈ Finset.Ico 1 7, ((-1 : ℝ) ^ w) * (krawtchouk 1 w 6 : ℝ) * ((Nat.choose 6 w : ℝ) / 52) *
        (c0 ^ 2 * (xFull P (vTriple false false false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false false true (6 - w, w, 0, 0, 0))) +
         2 * c0 * c1 * (xFull P (vTriple false true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false true true (6 - w, w, 0, 0, 0))) +
         c1 ^ 2 * (xFull P (vTriple true true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple true true true (6 - w, w, 0, 0, 0)))) :=
    Finset.sum_congr rfl fun w hw => by rw [hAw w hw]; ring
  rw [hsum_eq] at hS
  simp only [pow_zero, one_mul] at hS
  nlinarith only [hS, hA0_le, hk10]

/-- Box bounds `box_A0Z_lo` and `box_A1I_lo`. -/
theorem ineq_box_A0Z_lo {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    (26 : ℝ) ^ 2 * ((bx.a : ℝ) / 3200) ^ 2 ≤ weightAZ P 0 := by
  rw [weightAZ_zero hA]
  have hlo := hA.r1_lo
  have hann : 0 ≤ (bx.a : ℝ) / 3200 := by positivity
  nlinarith only [hlo, hann]

theorem ineq_box_A1I_lo {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    (26 : ℝ) ^ 2 * ((bx.c : ℝ) / 3200) ^ 2 ≤ weightAI P 1 := by
  rw [weightAI_one hA]
  have hnn : ∀ j : Fin 6, 0 ≤ blochNormSq P 26 j.succ := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h01 : (0 : Fin 6).succ = (1 : Fin 7) := rfl
  have h1 : blochNormSq P 26 1 ≤ ∑ j : Fin 6, blochNormSq P 26 j.succ := by
    rw [← h01]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ (0 : Fin 6))
  have hlo := hA.r2_lo
  have hcnn : 0 ≤ (bx.c : ℝ) / 3200 := by positivity
  have hsq : ((bx.c : ℝ) / 3200) ^ 2 ≤ blochNormSq P 26 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ blochNormSq P 26 1 by rw [← h01]; exact hnn 0)
    have hmul := mul_le_mul hlo hlo hcnn (Real.sqrt_nonneg _)
    rw [← sq, ← sq, hs] at hmul; exact hmul
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (by positivity)

/-- Exact trace-cube values at `(6, 0, 0, 0, 0)` and the 5 box trace inequalities
(`box_tr000_lo`, `box_tr001_lo`, `box_tr110_hi`, `box_tr111_lo`, `box_tr111_hi`),
including the explicit `0 ≤ a ≤ b ≤ 1/3` monotonicity domain for `(1+r)²(1-r)`! -/
theorem ineq_box_traces {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) :
    let aR : ℝ := (bx.a : ℝ) / 3200
    let bR : ℝ := (bx.b : ℝ) / 3200
    ((26 : ℝ) ^ 3 * (1 + aR) ^ 3 ≤ xFull P (vTriple false false false (6, 0, 0, 0, 0))) ∧
    ((26 : ℝ) ^ 3 * (1 + aR) ^ 2 * (1 - aR) ≤ xFull P (vTriple false false true (6, 0, 0, 0, 0))) ∧
    (xFull P (vTriple true true false (6, 0, 0, 0, 0)) ≤ (26 : ℝ) ^ 3 * (1 + aR) * (1 - aR) ^ 2) ∧
    ((26 : ℝ) ^ 3 * (1 - bR) ^ 3 ≤ xFull P (vTriple true true true (6, 0, 0, 0, 0))) ∧
    (xFull P (vTriple true true true (6, 0, 0, 0, 0)) ≤ (26 : ℝ) ^ 3 * (1 - aR) ^ 3) := by
  have htr : ∀ b1 b2 b3 : Bool,
      xFull P (vTriple b1 b2 b3 (6, 0, 0, 0, 0)) =
        pauliCoeff (if b1 then Y1 P else Y0 P) 0 *
        pauliCoeff (if b2 then Y1 P else Y0 P) 0 *
        pauliCoeff (if b3 then Y1 P else Y0 P) 0 := fun b1 b2 b3 => by
    rw [← normMoment3_Y_eq_xFull P b1 b2 b3 (by decide) rfl, normMoment3]
    have hmn : multinom5 (6, 0, 0, 0, 0) = 1 := by decide
    rw [hmn, Nat.cast_one, div_one]
    unfold rawMoment3
    rw [Finset.sum_eq_single (0 : PauliStr 6)]
    · rw [Finset.sum_eq_single (0 : PauliStr 6)]
      · have h0 : pairTuple (0 : PauliStr 6) (0 : PauliStr 6) = (6, 0, 0, 0, 0) :=
          (pairTuple_diag_iff (Nat.zero_le 6) 0 0).mpr ⟨rfl, by simp [pauliWeight]⟩
        rw [if_pos h0, pairEps_self, pauliXor_self]; push_cast; ring
      · intro q _ hq; rw [if_neg (fun h => hq ((pairTuple_diag_iff (Nat.zero_le 6) 0 q).mp h).1.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp; refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg (fun h => hp (by
        have hwt := ((pairTuple_diag_iff (Nat.zero_le 6) p q).mp h).2
        funext i; by_contra hne
        have : 0 < pauliWeight p := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hy0 : pauliCoeff (Y0 P) 0 = (1 + pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y0_trace hA, Complex.ofReal_re]
  have hy1 : pauliCoeff (Y1 P) 0 = (1 - pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y1_trace hA, Complex.ofReal_re]
  simp only [htr, Bool.false_eq_true, ↓reduceIte, hy0, hy1]
  have hr1_lo := hA.r1_lo; have hr1_hi := hA.r1_hi
  have hb_le : (bx.b : ℝ) / 3200 ≤ 1 / 3 := by
    have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    linarith only [this]
  have ha_nn : (0 : ℝ) ≤ (bx.a : ℝ) / 3200 := by positivity
  generalize pauliCoeff P (weight1Pauli 0 2) / 26 = r1 at hr1_lo hr1_hi
  generalize (bx.a : ℝ) / 3200 = aR at hr1_lo ha_nn ⊢
  generalize (bx.b : ℝ) / 3200 = bR at hr1_hi hb_le ⊢
  have hcube : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ 3 ≤ y ^ 3 := fun x y hx hxy => by
    have hfac : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
    have hpos : 0 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith only [hx, hxy]
    nlinarith only [hfac, hpos, hxy]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hcube (1 + aR) (1 + r1) (by linarith only [ha_nn]) (by linarith only [hr1_lo])
    nlinarith only [h]
  · have hfac : (1 + r1) ^ 2 * (1 - r1) - (1 + aR) ^ 2 * (1 - aR) =
        (r1 - aR) * (1 - r1 - aR - r1 ^ 2 - r1 * aR - aR ^ 2) := by ring
    have hpos : 0 ≤ 1 - r1 - aR - r1 ^ 2 - r1 * aR - aR ^ 2 := by
      have hr1_le : r1 ≤ 1 / 3 := le_trans hr1_hi hb_le
      have ha_le : aR ≤ 1 / 3 := le_trans hr1_lo hr1_le
      nlinarith only [ha_nn, hr1_lo, hr1_le, ha_le]
    nlinarith only [hfac, hpos, hr1_lo]
  · have hfac : (1 + aR) * (1 - aR) ^ 2 - (1 + r1) * (1 - r1) ^ 2 =
        (r1 - aR) * (1 + r1 + aR - r1 ^ 2 - r1 * aR - aR ^ 2) := by ring
    have hpos : 0 ≤ 1 + r1 + aR - r1 ^ 2 - r1 * aR - aR ^ 2 := by
      have hr1_le : r1 ≤ 1 / 3 := le_trans hr1_hi hb_le
      have ha_le : aR ≤ 1 / 3 := le_trans hr1_lo hr1_le
      nlinarith only [ha_nn, hr1_lo, hr1_le, ha_le]
    nlinarith only [hfac, hpos, hr1_lo]
  · have h := hcube (1 - bR) (1 - r1) (by linarith only [hb_le]) (by linarith only [hr1_hi])
    nlinarith only [h]
  · have hr1_le : r1 ≤ 1 / 3 := le_trans hr1_hi hb_le
    have h := hcube (1 - r1) (1 - aR) (by linarith only [hr1_le]) (by linarith only [hr1_lo])
    nlinarith only [h]

/-- All **21** partial-trace ratio inequalities (`pt_01_lo/hi_w`, `pt_10_lo/hi_w`, `1 ≤ w ≤ 6`)! -/
theorem ineq_pt_ratios {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) {w : ℕ} (hw : w ≤ 6) :
    let aR : ℝ := (bx.a : ℝ) / 3200
    let bR : ℝ := (bx.b : ℝ) / 3200
    let tw := (6 - w, w, 0, 0, 0)
    (((1 - bR) / (1 + bR)) * xFull P (vTriple false false false tw) ≤ xFull P (vTriple false false true tw)) ∧
    (xFull P (vTriple false false true tw) ≤ ((1 - aR) / (1 + aR)) * xFull P (vTriple false false false tw)) ∧
    (((1 + aR) / (1 - aR)) * xFull P (vTriple true true true tw) ≤ xFull P (vTriple true true false tw)) ∧
    (xFull P (vTriple true true false tw) ≤ ((1 + bR) / (1 - bR)) * xFull P (vTriple true true true tw)) := by
  intro aR bR tw
  have hsum6 : tuple5Sum tw = 6 := by simp [tw, tuple5Sum]; omega
  have hy0 : pauliCoeff (Y0 P) 0 = (1 + pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y0_trace hA, Complex.ofReal_re]
  have hy1 : pauliCoeff (Y1 P) 0 = (1 - pauliCoeff P (weight1Pauli 0 2) / 26) * 26 := by
    rw [pauliCoeff, pauliMat_zero, Matrix.mul_one, Y1_trace hA, Complex.ofReal_re]
  have hval : ∀ (bA bC : Bool),
      xFull P (vTriple bA bA bC tw) =
        pauliCoeff (if bC then Y1 P else Y0 P) 0 *
          (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
            (pauliCoeff (if bA then Y1 P else Y0 P) s) ^ 2) / (multinom5 tw : ℝ) := fun bA bC => by
    rw [← normMoment3_Y_eq_xFull P bA bA bC hsum6 rfl, normMoment3, rawMoment3_diag _ _ hw]
  simp only [hval, Bool.false_eq_true, ↓reduceIte, hy0, hy1]
  have hS0 : 0 ≤ (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
      (pauliCoeff (Y0 P) s) ^ 2) / (multinom5 tw : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hS1 : 0 ≤ (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w),
      (pauliCoeff (Y1 P) s) ^ 2) / (multinom5 tw : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hr1_lo : aR ≤ pauliCoeff P (weight1Pauli 0 2) / 26 := hA.r1_lo
  have hr1_hi : pauliCoeff P (weight1Pauli 0 2) / 26 ≤ bR := hA.r1_hi
  have hb_le : bR ≤ 1 / 3 := by
    have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    dsimp only [bR]; linarith only [this]
  have ha_nn : 0 ≤ aR := by dsimp only [aR]; positivity
  generalize pauliCoeff P (weight1Pauli 0 2) / 26 = r1 at hr1_lo hr1_hi
  have h1a : 0 < 1 + aR := by linarith only [ha_nn]
  have h1b : 0 < 1 + bR := by linarith only [ha_nn, hr1_lo, hr1_hi]
  have hm1a : 0 < 1 - aR := by linarith only [hb_le, hr1_lo, hr1_hi]
  have hm1b : 0 < 1 - bR := by linarith only [hb_le]
  have hc1 : (1 - bR) / (1 + bR) * (1 + r1) ≤ 1 - r1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1b]; nlinarith only [hr1_hi]
  have hc2 : 1 - r1 ≤ (1 - aR) / (1 + aR) * (1 + r1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1a]; nlinarith only [hr1_lo]
  have hc3 : (1 + aR) / (1 - aR) * (1 - r1) ≤ 1 + r1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm1a]; nlinarith only [hr1_lo]
  have hc4 : 1 + r1 ≤ (1 + bR) / (1 - bR) * (1 - r1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm1b]; nlinarith only [hr1_hi]
  simp_rw [mul_div_assoc]
  generalize (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w), (pauliCoeff (Y0 P) s) ^ 2) / (multinom5 tw : ℝ) = S0 at hS0 ⊢
  generalize (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = w), (pauliCoeff (Y1 P) s) ^ 2) / (multinom5 tw : ℝ) = S1 at hS1 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hc1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) hS0)
    have hl : (1 - bR) / (1 + bR) * ((1 + r1) * 26 * S0) = (1 - bR) / (1 + bR) * (1 + r1) * (26 * S0) := by ring
    have hr : (1 - r1) * 26 * S0 = (1 - r1) * (26 * S0) := by ring
    rw [hl, hr]; exact h
  · have h := mul_le_mul_of_nonneg_right hc2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) hS0)
    have hl : (1 - r1) * 26 * S0 = (1 - r1) * (26 * S0) := by ring
    have hr : (1 - aR) / (1 + aR) * ((1 + r1) * 26 * S0) = (1 - aR) / (1 + aR) * (1 + r1) * (26 * S0) := by ring
    rw [hl, hr]; exact h
  · have h := mul_le_mul_of_nonneg_right hc3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) hS1)
    have hl : (1 + aR) / (1 - aR) * ((1 - r1) * 26 * S1) = (1 + aR) / (1 - aR) * (1 - r1) * (26 * S1) := by ring
    have hr : (1 + r1) * 26 * S1 = (1 + r1) * (26 * S1) := by ring
    rw [hl, hr]; exact h
  · have h := mul_le_mul_of_nonneg_right hc4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) hS1)
    have hl : (1 + r1) * 26 * S1 = (1 + r1) * (26 * S1) := by ring
    have hr : (1 + bR) / (1 - bR) * ((1 - r1) * 26 * S1) = (1 + bR) / (1 - bR) * (1 - r1) * (26 * S1) := by ring
    rw [hl, hr]; exact h

/-! ### Part 2: General `gammaAvg` Evaluation for ANY `(A, B)` (`n = 6` and `n = 7`) & Shadow/Complement -/

/-- Polymorphic membership extraction for `pairOrbit n t` (avoids unfolding `Finset.univ` at concrete `n`). -/
lemma mem_pairOrbit {n : ℕ} {t : Tuple5} {pq : PauliStr n × PauliStr n}
    (h : pq ∈ pairOrbit n t) : pairTuple pq.1 pq.2 = t :=
  (Finset.mem_filter.mp h).2

/-- Polymorphic `Finset.sum_congr` over `pairOrbit n t` (never triggers `whnf` on `Finset.univ`). -/
lemma sum_pairOrbit_congr {n : ℕ} (t : Tuple5) (f g : PauliStr n × PauliStr n → ℝ)
    (h : ∀ pq : PauliStr n × PauliStr n, pairTuple pq.1 pq.2 = t → f pq = g pq) :
    (∑ pq ∈ pairOrbit n t, f pq) = ∑ pq ∈ pairOrbit n t, g pq :=
  Finset.sum_congr rfl fun pq hpq => h pq (mem_pairOrbit hpq)

lemma inv_mul_sum_pairOrbit {n : ℕ} (t : Tuple5) (g c : ℝ)
    (f1 f2 : PauliStr n × PauliStr n → ℝ)
    (h : ∀ pq : PauliStr n × PauliStr n, pairTuple pq.1 pq.2 = t → f1 pq = c * f2 pq) :
    g⁻¹ * ∑ pq ∈ pairOrbit n t, f1 pq = c * ((∑ pq ∈ pairOrbit n t, f2 pq) / g) := by
  rw [div_eq_inv_mul, mul_left_comm]
  apply congr_arg (g⁻¹ * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun pq hpq => h pq (mem_pairOrbit hpq)

/-- Exact evaluation of `gammaAvg A B x y` for ANY Hermitian `A` and Hermitian `B` on `n` qubits
in terms of `normMoment3 A A B (pairTuple x y)`! -/
theorem gammaAvg_eq_normMoment3 {n : ℕ} {A B : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hB : B.IsHermitian) (x y : PauliStr n) :
    gammaAvg A B x y =
      let t := pairTuple x y
      if t.2.2.2.2 % 2 = 0 then
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) / ((3 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * (6 : ℝ) ^ t.2.2.2.2)) *
          normMoment3 A A B t
      else 0 := by
  rw [gammaAvg_eq_orbitAvg A B x y]
  set t := pairTuple x y
  have hcard : ((pairOrbit n t).card : ℝ) =
      (multinom5 t : ℝ) * ((3 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * (6 : ℝ) ^ t.2.2.2.2) := by
    have hc := card_pairOrbit x y; dsimp only at hc; exact_mod_cast (by rw [← mul_assoc]; exact hc)
  have hsum : (∑ pq ∈ pairOrbit n t, gammaMat A B pq.1 pq.2) =
      if t.2.2.2.2 % 2 = 0 then ((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * rawMoment3 A A B t else 0 := by
    have hper : ∀ pq ∈ pairOrbit n t, gammaMat A B pq.1 pq.2 =
        if t.2.2.2.2 % 2 = 0 then
          ((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * ((pairEps pq.1 pq.2 : ℝ) * pauliCoeff A pq.1 * pauliCoeff A pq.2 * pauliCoeff B (pauliXor pq.1 pq.2))
        else 0 := fun pq hpq => by
      have htp : pairTuple pq.1 pq.2 = t := mem_pairOrbit (t := pairTuple x y) hpq
      rw [gammaMat_eq hB, htp]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hper]
    by_cases hev : t.2.2.2.2 % 2 = 0
    · rw [if_pos hev]
      simp only [if_pos hev, ← Finset.mul_sum]
      congr 1; unfold rawMoment3 pairOrbit
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    · rw [if_neg hev]; exact Finset.sum_eq_zero fun _ _ => if_neg hev
  rw [hsum, hcard]
  by_cases hev : t.2.2.2.2 % 2 = 0
  · rw [if_pos hev, if_pos hev]; unfold normMoment3; field_simp
  · rw [if_neg hev, if_neg hev, mul_zero]

/-- Exact evaluation of `gammaAvg A (shadowMat B) x y`: gains factor `(-1)^{n2 + n3 + n4}`! -/
theorem gammaAvg_shadow_eq_normMoment3 {n : ℕ} {A B : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hB : B.PosSemidef) (x y : PauliStr n) :
    gammaAvg A (shadowMat B) x y =
      let t := pairTuple x y
      if t.2.2.2.2 % 2 = 0 then
        (((-1 : ℝ) ^ (t.2.2.2.2 / 2) * (-1 : ℝ) ^ (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2)) /
          ((3 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * (6 : ℝ) ^ t.2.2.2.2)) *
          normMoment3 A A B t
      else 0 := by
  have hsh : (shadowMat B).IsHermitian := (shadowMat_posSemidef hB).isHermitian
  rw [gammaAvg_eq_normMoment3 hsh x y]
  set t := pairTuple x y
  have hraw : rawMoment3 A A (shadowMat B) t =
      ((-1 : ℝ) ^ (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2)) * rawMoment3 A A B t := by
    unfold rawMoment3; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : pairTuple p q = t
    · rw [if_pos h, if_pos h, pauliCoeff_shadowMat hB.isHermitian, pauliWeight_xor_eq_pairTuple, h]; ring
    · rw [if_neg h, if_neg h, mul_zero]
  by_cases hev : t.2.2.2.2 % 2 = 0
  · rw [if_pos hev, if_pos hev]; unfold normMoment3; rw [hraw]; ring
  · rw [if_neg hev, if_neg hev]

/-! ### Part 3: `{X₁, Y₁}` Terwilliger Kernel `gammaXYMat` (Covering ALL 78 `TERW_XY_*` Blocks!) -/

/-- The `{X₁, Y₁}` 6-qubit Terwilliger kernel for any 7-qubit `B.PosSemidef` and `sgn ∈ {+1, -1}`:
`gammaXYMat P B sgn x y = (1/2) Re(Tr((c_{1::x} X_x + sgn c_{2::x} Y_x) * (c_{1::y} X_y + sgn c_{2::y} Y_y) * B))`! -/
noncomputable def gammaXYMat (P B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (sgn : ℝ)
    (x y : PauliStr 6) : ℝ :=
  (1 / 2 : ℝ) *
    (((pauliCoeff P (Fin.cons 1 x) : ℂ) * (pauliCoeff P (Fin.cons 1 y) : ℂ) +
      (pauliCoeff P (Fin.cons 2 x) : ℂ) * (pauliCoeff P (Fin.cons 2 y) : ℂ)) *
        (pauliMat (Fin.cons 0 x) * pauliMat (Fin.cons 0 y) * B).trace +
     (sgn : ℂ) * ((pauliCoeff P (Fin.cons 1 x) : ℂ) * (pauliCoeff P (Fin.cons 2 y) : ℂ) -
      (pauliCoeff P (Fin.cons 2 x) : ℂ) * (pauliCoeff P (Fin.cons 1 y) : ℂ)) *
        (Complex.I • (pauliMat (Fin.cons 3 x) * pauliMat (Fin.cons 0 y) * B)).trace).re

/-- **Core `{X₁, Y₁}` PSD Theorem**:
For ANY 7-qubit `P`, ANY `B.PosSemidef`, and `sgn ∈ {+1, -1}` (`sgn² = 1`),
`gammaXYMat P B sgn` is PSD on `PauliStr 6 → ℝ`! -/
theorem gammaXYMat_psd (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    {B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ} (hB : B.PosSemidef)
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : PauliStr 6 → ℝ) :
    0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, v x * gammaXYMat P B sgn x y * v y := by
  let W : Matrix (QubitIdx 7) (QubitIdx 7) ℂ :=
    ∑ x : PauliStr 6, ((v x : ℂ) •
      ((pauliCoeff P (Fin.cons 1 x) : ℂ) • pauliMat (Fin.cons 1 x) +
       ((sgn * pauliCoeff P (Fin.cons 2 x) : ℝ) : ℂ) • pauliMat (Fin.cons 2 x)))
  have hWh : Wᴴ = W := by
    simp only [W, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(pauliMat_hermitian _).eq, (pauliMat_hermitian _).eq]; simp
  have hWBW : (W * B * Wᴴ).PosSemidef := hB.mul_mul_conjTranspose_same W
  have htr_nn : 0 ≤ (W * B * Wᴴ).trace.re := by
    simpa using trace_mul_nonneg_of_posSemidef hWBW Matrix.PosSemidef.one
  have hprod : ∀ x y : PauliStr 6,
      (pauliMat (Fin.cons 1 x) * pauliMat (Fin.cons 1 y) = pauliMat (Fin.cons 0 x) * pauliMat (Fin.cons 0 y)) ∧
      (pauliMat (Fin.cons 2 x) * pauliMat (Fin.cons 2 y) = pauliMat (Fin.cons 0 x) * pauliMat (Fin.cons 0 y)) ∧
      (pauliMat (Fin.cons 1 x) * pauliMat (Fin.cons 2 y) = Complex.I • (pauliMat (Fin.cons 3 x) * pauliMat (Fin.cons 0 y))) ∧
      (pauliMat (Fin.cons 2 x) * pauliMat (Fin.cons 1 y) = (-Complex.I) • (pauliMat (Fin.cons 3 x) * pauliMat (Fin.cons 0 y))) := by
    intro x y
    have hk : ∀ a b : Fin 4, pauliMat (Fin.cons a x) * pauliMat (Fin.cons b y) =
        kron0 (pauli1 a * pauli1 b) (pauliMat x * pauliMat y) := fun a b => by
      rw [pauliMat_cons, pauliMat_cons, kron0_mul]
    simp only [hk]
    have h11 : pauli1 1 * pauli1 1 = pauli1 0 * pauli1 0 := by rw [pauli1_mul_self, pauli1_mul_self]
    have h22 : pauli1 2 * pauli1 2 = pauli1 0 * pauli1 0 := by rw [pauli1_mul_self, pauli1_mul_self]
    have h12 : pauli1 1 * pauli1 2 = Complex.I • (pauli1 3 * pauli1 0) := by
      rw [pauli1_mul, pauli1_zero, Matrix.mul_one]; rfl
    have h21 : pauli1 2 * pauli1 1 = (-Complex.I) • (pauli1 3 * pauli1 0) := by
      rw [pauli1_mul, pauli1_zero, Matrix.mul_one]; rfl
    refine ⟨by rw [h11], by rw [h22], by rw [h12, kron0_smul_left], by rw [h21, kron0_smul_left]⟩
  have hquad : (W * B * Wᴴ).trace.re =
      2 * ∑ x : PauliStr 6, ∑ y : PauliStr 6, v x * gammaXYMat P B sgn x y * v y := by
    have htr : (W * B * Wᴴ).trace =
        ∑ x : PauliStr 6, ∑ y : PauliStr 6,
          ((v x : ℂ) * (v y : ℂ)) *
          (((pauliCoeff P (Fin.cons 1 x) : ℂ) * (pauliCoeff P (Fin.cons 1 y) : ℂ) +
            (pauliCoeff P (Fin.cons 2 x) : ℂ) * (pauliCoeff P (Fin.cons 2 y) : ℂ)) *
              (pauliMat (Fin.cons 0 x) * pauliMat (Fin.cons 0 y) * B).trace +
           (sgn : ℂ) * ((pauliCoeff P (Fin.cons 1 x) : ℂ) * (pauliCoeff P (Fin.cons 2 y) : ℂ) -
            (pauliCoeff P (Fin.cons 2 x) : ℂ) * (pauliCoeff P (Fin.cons 1 y) : ℂ)) *
              (Complex.I • (pauliMat (Fin.cons 3 x) * pauliMat (Fin.cons 0 y) * B)).trace) := by
      calc (W * B * Wᴴ).trace = (Wᴴ * (W * B)).trace := Matrix.trace_mul_comm _ _
        _ = (W * W * B).trace := by rw [hWh, Matrix.mul_assoc]
        _ = _ := by
            simp only [W, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have ⟨h11, h22, h12, h21⟩ := hprod x y
            have hs2 : (sgn : ℂ) * (sgn : ℂ) = 1 := by exact_mod_cast (by linarith [sq sgn] : sgn * sgn = 1)
            simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.trace_add,
              Matrix.trace_smul, smul_eq_mul, h11, h22, h12, h21, Complex.ofReal_mul]
            linear_combination
              (v x : ℂ) * (v y : ℂ) * (pauliCoeff P (Fin.cons 2 x) : ℂ) * (pauliCoeff P (Fin.cons 2 y) : ℂ) *
                (pauliMat (Fin.cons 0 x) * pauliMat (Fin.cons 0 y) * B).trace * hs2
    rw [htr, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold gammaXYMat
    have hre_mul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← Complex.ofReal_mul, hre_mul]; ring
  linarith only [htr_nn, hquad]

/-- Exact closed form of `gammaXYMat P B sgn x y` for any Hermitian 7-qubit `B`! -/
lemma gammaXYMat_eq (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    {B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ} (hB : B.IsHermitian) (sgn : ℝ) (x y : PauliStr 6) :
    gammaXYMat P B sgn x y =
      let m := (pairTuple x y).2.2.2.2
      if m % 2 = 0 then
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ (m / 2)) * (pairEps x y : ℝ) *
          (pauliCoeff P (Fin.cons 1 x) * pauliCoeff P (Fin.cons 1 y) +
           pauliCoeff P (Fin.cons 2 x) * pauliCoeff P (Fin.cons 2 y)) *
          pauliCoeff B (Fin.cons 0 (pauliXor x y))
      else
        (1 / 2 : ℝ) * sgn * ((-1 : ℝ) ^ ((m + 1) / 2)) * (pairEps x y : ℝ) *
          (pauliCoeff P (Fin.cons 1 x) * pauliCoeff P (Fin.cons 2 y) -
           pauliCoeff P (Fin.cons 2 x) * pauliCoeff P (Fin.cons 1 y)) *
          pauliCoeff B (Fin.cons 3 (pauliXor x y)) := by
  unfold gammaXYMat
  have htr0 : (pauliMat (Fin.cons 0 x) * pauliMat (Fin.cons 0 y) * B).trace =
      pauliPhase x y * (pauliCoeff B (Fin.cons 0 (pauliXor x y)) : ℂ) := by
    rw [pauliMat_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
      trace_mul_pauliMat_eq_coe hB]
    have hp : pauliPhase (Fin.cons (0 : Fin 4) x) (Fin.cons (0 : Fin 4) y) = pauliPhase x y := by
      simp [pauliPhase, Fin.prod_univ_succ, pauli1Phase]
    have hx : pauliXor (Fin.cons (0 : Fin 4) x) (Fin.cons (0 : Fin 4) y) = Fin.cons 0 (pauliXor x y) := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [pauliXor, pauli1Xor]
    rw [hp, hx]
  have htr3 : (Complex.I • (pauliMat (Fin.cons 3 x) * pauliMat (Fin.cons 0 y) * B)).trace =
      Complex.I * pauliPhase x y * (pauliCoeff B (Fin.cons 3 (pauliXor x y)) : ℂ) := by
    rw [Matrix.trace_smul, smul_eq_mul, pauliMat_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm, trace_mul_pauliMat_eq_coe hB]
    have hp : pauliPhase (Fin.cons (3 : Fin 4) x) (Fin.cons (0 : Fin 4) y) = pauliPhase x y := by
      simp [pauliPhase, Fin.prod_univ_succ, pauli1Phase]
    have hx : pauliXor (Fin.cons (3 : Fin 4) x) (Fin.cons (0 : Fin 4) y) = Fin.cons 3 (pauliXor x y) := by
      funext q; refine Fin.cases ?_ ?_ q <;> simp [pauliXor, pauli1Xor]
    rw [hp, hx]; ring
  rw [htr0, htr3, pauliPhase_eq_pow_I]
  set m := (pairTuple x y).2.2.2.2
  have hm_cnt : pairTypeCount 4 x y = m := rfl
  rw [hm_cnt]
  set r0 : ℝ := (pairEps x y : ℝ) *
      (pauliCoeff P (Fin.cons 1 x) * pauliCoeff P (Fin.cons 1 y) +
       pauliCoeff P (Fin.cons 2 x) * pauliCoeff P (Fin.cons 2 y)) * pauliCoeff B (Fin.cons 0 (pauliXor x y))
  set r3 : ℝ := sgn * (pairEps x y : ℝ) *
      (pauliCoeff P (Fin.cons 1 x) * pauliCoeff P (Fin.cons 2 y) -
       pauliCoeff P (Fin.cons 2 x) * pauliCoeff P (Fin.cons 1 y)) * pauliCoeff B (Fin.cons 3 (pauliXor x y))
  have hpack : ((pauliCoeff P (Fin.cons 1 x) : ℂ) * (pauliCoeff P (Fin.cons 1 y) : ℂ) +
        (pauliCoeff P (Fin.cons 2 x) : ℂ) * (pauliCoeff P (Fin.cons 2 y) : ℂ)) *
        (Complex.I ^ m * (pairEps x y : ℂ) * (pauliCoeff B (Fin.cons 0 (pauliXor x y)) : ℂ)) +
      (sgn : ℂ) * ((pauliCoeff P (Fin.cons 1 x) : ℂ) * (pauliCoeff P (Fin.cons 2 y) : ℂ) -
        (pauliCoeff P (Fin.cons 2 x) : ℂ) * (pauliCoeff P (Fin.cons 1 y) : ℂ)) *
        (Complex.I * (Complex.I ^ m * (pairEps x y : ℂ)) * (pauliCoeff B (Fin.cons 3 (pauliXor x y)) : ℂ)) =
      Complex.I ^ m * (r0 : ℂ) + Complex.I ^ (m + 1) * (r3 : ℂ) := by
    simp only [r0, r3, pow_succ]; push_cast; ring
  rw [hpack, Complex.add_re]
  by_cases hm : m % 2 = 0
  · rw [if_pos hm]
    have hI0 : Complex.I ^ m = (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by
      have hm2 : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm2]
      rw [pow_mul, Complex.I_sq]; push_cast; rfl
    have hI1 : Complex.I ^ (m + 1) = Complex.I * (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by
      rw [pow_succ, hI0]; ring
    rw [hI0, hI1, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re]
    simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, Complex.ofReal_im, neg_zero, add_zero]
    simp only [r0]; ring
  · rw [if_neg hm]
    have hm2 : m = 2 * (m / 2) + 1 := by omega
    have hI0 : Complex.I ^ m = Complex.I * (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hm2]
      rw [pow_succ, pow_mul, Complex.I_sq, mul_comm]; push_cast; rfl
    have hI1 : Complex.I ^ (m + 1) = (((-1 : ℝ) ^ ((m + 1) / 2) : ℝ) : ℂ) := by
      have h2 : m + 1 = 2 * ((m + 1) / 2) := by omega
      conv_lhs => rw [h2]
      rw [pow_mul, Complex.I_sq]; push_cast; rfl
    have hre1 : (Complex.I ^ m * (r0 : ℂ)).re = 0 := by
      rw [hI0, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    have hre2 : (Complex.I ^ (m + 1) * (r3 : ℂ)).re = (-1 : ℝ) ^ ((m + 1) / 2) * r3 := by
      rw [hI1, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre1, hre2, zero_add]; simp only [r3]; ring

/-- Polymorphic `G_n`-symmetrization of any real kernel `K` on `PauliStr n × PauliStr n`. -/
noncomputable def kernelAvg {n : ℕ} (K : PauliStr n → PauliStr n → ℝ) (x y : PauliStr n) : ℝ :=
  ((Fintype.card (SymG n) : ℝ))⁻¹ * ∑ g : SymG n, K (actG g x) (actG g y)

lemma kernelAvg_psd {n : ℕ} (K : PauliStr n → PauliStr n → ℝ)
    (hK : ∀ v : PauliStr n → ℝ, 0 ≤ ∑ x : PauliStr n, ∑ y : PauliStr n, v x * K x y * v y)
    (v : PauliStr n → ℝ) :
    0 ≤ ∑ x : PauliStr n, ∑ y : PauliStr n, v x * kernelAvg K x y * v y := by
  have h1 : (∑ x : PauliStr n, ∑ y : PauliStr n, v x * kernelAvg K x y * v y) =
      ((Fintype.card (SymG n) : ℝ))⁻¹ * ∑ g : SymG n,
        ∑ x : PauliStr n, ∑ y : PauliStr n, v ((actG g).symm x) * K x y * v ((actG g).symm y) := by
    unfold kernelAvg
    have hpull : ∀ x y : PauliStr n,
        v x * (((Fintype.card (SymG n) : ℝ))⁻¹ * ∑ g : SymG n, K (actG g x) (actG g y)) * v y =
        ((Fintype.card (SymG n) : ℝ))⁻¹ * ∑ g : SymG n, v x * K (actG g x) (actG g y) * v y := fun x y => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    apply congr_arg (((Fintype.card (SymG n) : ℝ))⁻¹ * ·)
    have hsw : (∑ x : PauliStr n, ∑ y : PauliStr n, ∑ g : SymG n, v x * K (actG g x) (actG g y) * v y) =
        ∑ g : SymG n, ∑ x : PauliStr n, ∑ y : PauliStr n, v x * K (actG g x) (actG g y) * v y := by
      calc _ = ∑ x, ∑ g, ∑ y, v x * K (actG g x) (actG g y) * v y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Fintype.sum_equiv (actG g) _ _ fun x => ?_
    refine Fintype.sum_equiv (actG g) _ _ fun y => ?_
    simp
  rw [h1]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hK _)

lemma kernelAvg_eq_orbitAvg {n : ℕ} (K : PauliStr n → PauliStr n → ℝ) (x0 y0 : PauliStr n) :
    kernelAvg K x0 y0 =
      ((pairOrbit n (pairTuple x0 y0)).card : ℝ)⁻¹ *
        ∑ pq ∈ pairOrbit n (pairTuple x0 y0), K pq.1 pq.2 := by
  let orb := pairOrbit n (pairTuple x0 y0)
  have hconst : ∀ pq ∈ orb,
      (∑ g : SymG n, K (actG g pq.1) (actG g pq.2)) = ∑ g : SymG n, K (actG g x0) (actG g y0) := by
    intro ⟨x, y⟩ hxy
    have ht : pairTuple x0 y0 = pairTuple x y := (Finset.mem_filter.mp hxy).2.symm
    obtain ⟨g0, hx, hy⟩ := exists_symG_of_pairTuple_eq ht
    rw [← hx, ← hy]
    have hstep : ∀ g : SymG n, K (actG g (actG g0 x0)) (actG g (actG g0 y0)) =
        K (actG (mulG g0 g) x0) (actG (mulG g0 g) y0) := fun g => by rw [actG_mulG, actG_mulG]
    simp_rw [hstep]
    exact Equiv.sum_comp (leftMulGEquiv g0) (fun g => K (actG g x0) (actG g y0))
  have hdouble : (orb.card : ℝ) * ∑ g : SymG n, K (actG g x0) (actG g y0) =
      ∑ pq ∈ orb, ∑ g : SymG n, K (actG g pq.1) (actG g pq.2) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_comm] at hdouble
  have hinner : ∀ g : SymG n,
      (∑ pq ∈ orb, K (actG g pq.1) (actG g pq.2)) = ∑ pq ∈ orb, K pq.1 pq.2 := by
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
  unfold kernelAvg
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (ne_of_gt hG_pos) (ne_of_gt horb_pos)]
  linarith only [hdouble]

noncomputable abbrev gammaXYAvg (P B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (sgn : ℝ)
    (x y : PauliStr 6) : ℝ :=
  kernelAvg (gammaXYMat P B sgn) x y

theorem gammaXYAvg_psd (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    {B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ} (hB : B.PosSemidef)
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : PauliStr 6 → ℝ) :
    0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, v x * gammaXYAvg P B sgn x y * v y :=
  kernelAvg_psd (gammaXYMat P B sgn) (gammaXYMat_psd P hB hsgn) v

theorem gammaXYAvg_eq_orbitAvg (P B : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (sgn : ℝ)
    (x0 y0 : PauliStr 6) :
    gammaXYAvg P B sgn x0 y0 =
      ((pairOrbit 6 (pairTuple x0 y0)).card : ℝ)⁻¹ *
        ∑ pq ∈ pairOrbit 6 (pairTuple x0 y0), gammaXYMat P B sgn pq.1 pq.2 :=
  kernelAvg_eq_orbitAvg (gammaXYMat P B sgn) x0 y0

/-- Exact evaluations of `gammaXYAvg P B sgn x y` for `B ∈ {P, shadowMat P, 1 - P}` in terms of
`xFull P (vXX t)` (even `n4`) and `xFull P (vXY t)` (odd `n4`)! -/
theorem gammaXYAvg_eval_all {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (sgn : ℝ) (x y : PauliStr 6) :
    let t := pairTuple x y
    let wc := t.2.2.1 + t.2.2.2.1 + t.2.2.2.2
    (gammaXYAvg P P sgn x y =
      if t.2.2.2.2 % 2 = 0 then xFull P (vXX t) else sgn * xFull P (vXY t)) ∧
    (gammaXYAvg P (shadowMat P) sgn x y =
      if t.2.2.2.2 % 2 = 0 then ((-1 : ℝ) ^ wc) * xFull P (vXX t)
      else (sgn * (-1 : ℝ) ^ (1 + wc)) * xFull P (vXY t)) ∧
    (gammaXYAvg P (1 - P) sgn x y =
      if t.2.2.2.2 % 2 = 0 then (if wc = 0 then (128 / 26 : ℝ) - 1 else -1) * xFull P (vXX t)
      else (-sgn) * xFull P (vXY t)) := by
  intro t wc
  have h6 : tuple5Sum t = 6 := tuple5Sum_funCounts (pairProfile x y)
  have hcard : ((pairOrbit 6 (pairTuple x y)).card : ℝ) = (gmult t : ℝ) := by
    have hc := card_pairOrbit x y; dsimp only at hc; exact_mod_cast hc
  have hshH : (shadowMat P).IsHermitian := (shadowMat_posSemidef hA.code.posSemidef).isHermitian
  have hsubH : (1 - P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.code.hermitian.eq]
  have hrawXX_eq : t.2.2.2.2 % 2 = 0 →
      rawXX P t = ∑ pq ∈ pairOrbit 6 (pairTuple x y),
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (pairEps pq.1 pq.2 : ℝ) *
          (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 1 pq.2) +
           pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 2 pq.2)) *
          pauliCoeff P (Fin.cons 0 (pauliXor pq.1 pq.2)) := fun _ => by
    unfold rawXX rawXXGen pairOrbit
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hrawXY_eq : t.2.2.2.2 % 2 = 1 →
      rawXY P t = ∑ pq ∈ pairOrbit 6 (pairTuple x y),
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((t.2.2.2.2 + 1) / 2)) * (pairEps pq.1 pq.2 : ℝ) *
          (pauliCoeff P (Fin.cons 1 pq.1) * pauliCoeff P (Fin.cons 2 pq.2) -
           pauliCoeff P (Fin.cons 2 pq.1) * pauliCoeff P (Fin.cons 1 pq.2)) *
          pauliCoeff P (Fin.cons 3 (pauliXor pq.1 pq.2)) := fun _ => by
    unfold rawXY rawXYGen pairOrbit
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hwt0 : ∀ (p q : PauliStr 6), pairTuple p q = t → pauliWeight (Fin.cons (0 : Fin 4) (pauliXor p q)) = wc := fun p q hpq => by
    have h1 : pauliWeight (Fin.cons (0 : Fin 4) (pauliXor p q)) = pauliWeight (pauliXor p q) := by
      simp only [pauliWeight, Finset.card_filter]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [h1, pauliWeight_xor_eq_pairTuple, hpq]
  have hwt3 : ∀ (p q : PauliStr 6), pairTuple p q = t → pauliWeight (Fin.cons (3 : Fin 4) (pauliXor p q)) = 1 + wc := fun p q hpq => by
    have h1 : pauliWeight (Fin.cons (3 : Fin 4) (pauliXor p q)) = 1 + pauliWeight (pauliXor p q) := by
      simp only [pauliWeight, Finset.card_filter]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      rw [if_pos h30]
    rw [h1, pauliWeight_xor_eq_pairTuple, hpq]
  have h1mP : ∀ (a : Fin 4) (s : PauliStr 6),
      pauliCoeff (1 - P) (Fin.cons a s) = (if a = 0 ∧ s = 0 then (128 : ℝ) else 0) - pauliCoeff P (Fin.cons a s) := fun a s => by
    unfold pauliCoeff
    rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, pauliMat_trace]
    congr 1
    have hcons0 : Fin.cons (α := fun _ => Fin 4) a s = 0 ↔ a = 0 ∧ s = 0 := by
      constructor
      · intro h; exact ⟨by simpa using congr_fun h 0, funext fun i => by simpa using congr_fun h i.succ⟩
      · rintro ⟨rfl, rfl⟩; funext q; refine Fin.cases rfl (fun _ => rfl) q
    by_cases h : a = 0 ∧ s = 0
    · rw [if_pos (hcons0.mpr h), if_pos h]; norm_num
    · rw [if_neg (fun h' => h (hcons0.mp h')), if_neg h]; simp
  refine ⟨?_, ?_, ?_⟩
  · -- `B = P`
    rw [gammaXYAvg_eq_orbitAvg P P sgn x y, hcard]
    by_cases hev : t.2.2.2.2 % 2 = 0
    · have hz := zXX_eq_xFull P h6 hev
      rw [if_pos hev, ← hz, zXX, hrawXX_eq hev, div_eq_inv_mul]
      apply congr_arg ((gmult t : ℝ)⁻¹ * ·)
      refine sum_pairOrbit_congr (pairTuple x y) _ _ fun pq htp => ?_
      rw [gammaXYMat_eq P hA.code.hermitian sgn, htp, if_pos hev]
    · have hodd : t.2.2.2.2 % 2 = 1 := by omega
      have hz := zXY_eq_xFull P h6 hodd
      rw [if_neg hev, ← hz, zXY, hrawXY_eq hodd]
      refine inv_mul_sum_pairOrbit (pairTuple x y) (gmult t : ℝ) sgn _ _ fun pq htp => ?_
      rw [gammaXYMat_eq P hA.code.hermitian sgn, htp, if_neg hev]; ring
  · -- `B = shadowMat P`
    rw [gammaXYAvg_eq_orbitAvg P (shadowMat P) sgn x y, hcard]
    by_cases hev : t.2.2.2.2 % 2 = 0
    · have hz := zXX_eq_xFull P h6 hev
      rw [if_pos hev, ← hz, zXX, hrawXX_eq hev]
      refine inv_mul_sum_pairOrbit (pairTuple x y) (gmult t : ℝ) ((-1 : ℝ) ^ wc) _ _ fun pq htp => ?_
      rw [gammaXYMat_eq P hshH sgn, htp, if_pos hev, pauliCoeff_shadowMat hA.code.hermitian, hwt0 _ _ htp]; ring
    · have hodd : t.2.2.2.2 % 2 = 1 := by omega
      have hz := zXY_eq_xFull P h6 hodd
      rw [if_neg hev, ← hz, zXY, hrawXY_eq hodd]
      refine inv_mul_sum_pairOrbit (pairTuple x y) (gmult t : ℝ) (sgn * (-1 : ℝ) ^ (1 + wc)) _ _ fun pq htp => ?_
      rw [gammaXYMat_eq P hshH sgn, htp, if_neg hev, pauliCoeff_shadowMat hA.code.hermitian, hwt3 _ _ htp]; ring
  · -- `B = 1 - P`
    rw [gammaXYAvg_eq_orbitAvg P (1 - P) sgn x y, hcard]
    by_cases hev : t.2.2.2.2 % 2 = 0
    · have hz := zXX_eq_xFull P h6 hev
      rw [if_pos hev, ← hz, zXX, hrawXX_eq hev]
      refine inv_mul_sum_pairOrbit (pairTuple x y) (gmult t : ℝ) (if wc = 0 then (128 / 26 : ℝ) - 1 else -1) _ _ fun pq htp => ?_
      rw [gammaXYMat_eq P hsubH sgn, htp, if_pos hev, h1mP]
      have hxor0 : pauliXor pq.1 pq.2 = 0 ↔ wc = 0 := by
        have hwt := pauliWeight_xor_eq_pairTuple pq.1 pq.2
        rw [htp] at hwt
        constructor
        · intro h0; rw [h0] at hwt; simp [pauliWeight] at hwt; exact hwt.symm
        · intro hwc; funext i; by_contra hne
          have hpos : 0 < pauliWeight (pauliXor pq.1 pq.2) :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
          change pauliWeight (pauliXor pq.1 pq.2) = wc at hwt
          omega
      by_cases hwc : wc = 0
      · have hx0 : pauliXor pq.1 pq.2 = 0 := hxor0.mpr hwc
        have hcP0 : pauliCoeff P (Fin.cons 0 (0 : PauliStr 6)) = 26 := by
          have h0' : Fin.cons (0 : Fin 4) (0 : PauliStr 6) = (0 : PauliStr 7) := by
            funext q; refine Fin.cases rfl (fun _ => rfl) q
          rw [h0', pauliCoeff, pauliMat_zero, Matrix.mul_one, hA.code.trace_eq]; norm_num
        rw [if_pos hwc, hx0, if_pos ⟨rfl, rfl⟩, hcP0]; ring
      · have hxne : pauliXor pq.1 pq.2 ≠ 0 := fun h => hwc (hxor0.mp h)
        rw [if_neg hwc, if_neg (fun h => hxne h.2)]; ring
    · have hodd : t.2.2.2.2 % 2 = 1 := by omega
      have hz := zXY_eq_xFull P h6 hodd
      rw [if_neg hev, ← hz, zXY, hrawXY_eq hodd]
      refine inv_mul_sum_pairOrbit (pairTuple x y) (gmult t : ℝ) (-sgn) _ _ fun pq htp => ?_
      rw [gammaXYMat_eq P hsubH sgn, htp, if_neg hev, h1mP]
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      rw [if_neg (fun h => h30 h.1)]; ring

/-! ### Part 4: Master 6-Qubit & 7-Qubit GST Block PSD Theorems Covering All 24 Families! -/

/-- Master 6-qubit GST block PSD lemma: for ANY `f : Tuple5 → ℝ` coming from a PSD kernel
`∀ w, 0 ≤ ∑ x y, w x * f (pairTuple x y) * w y`, the `(6 + a - 2k + 1) × (6 + a - 2k + 1)`
GST block matrix is PSD! -/
theorem gstBlock6_psd (a k : ℕ) (hak : a ≤ k) (h2k : 2 * k ≤ 6 + a) (f : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * f (pairTuple x y) * w y)
    (v : Fin (6 + a - 2 * k + 1) → ℝ) :
    0 ≤ ∑ ir : Fin (6 + a - 2 * k + 1), ∑ jr : Fin (6 + a - 2 * k + 1),
      v ir *
        (∑ t ∈ Finset.range 7, ∑ p ∈ Finset.range (t + 1),
          if a ≤ t ∧ t ≤ k + ir.1 ∧ t ≤ k + jr.1 ∧ (k + ir.1) + (k + jr.1) ≤ 6 + t then
            ((betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (6 - a) (t - a) * sFn a t p : ℤ) : ℝ) /
              (3 : ℝ) ^ t *
              f (6 - ((k + ir.1) + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p)
          else 0) * v jr :=
  block_psd_of_gst_kernel hak h2k f hK_psd
    (fun i j t p hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp =>
      gstPolyCoeff_eq_6 hak h2k hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp) v

/-- Master 7-qubit GST block PSD lemma! -/
theorem gstBlock7_psd (a k : ℕ) (hak : a ≤ k) (h2k : 2 * k ≤ 7 + a) (f : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr 7 → ℝ, 0 ≤ ∑ x : PauliStr 7, ∑ y : PauliStr 7, w x * f (pairTuple x y) * w y)
    (v : Fin (7 + a - 2 * k + 1) → ℝ) :
    0 ≤ ∑ ir : Fin (7 + a - 2 * k + 1), ∑ jr : Fin (7 + a - 2 * k + 1),
      v ir *
        (∑ t ∈ Finset.range 8, ∑ p ∈ Finset.range (t + 1),
          if a ≤ t ∧ t ≤ k + ir.1 ∧ t ≤ k + jr.1 ∧ (k + ir.1) + (k + jr.1) ≤ 7 + t then
            ((betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (7 - a) (t - a) * sFn a t p : ℤ) : ℝ) /
              (3 : ℝ) ^ t *
              f (7 - ((k + ir.1) + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p)
          else 0) * v jr :=
  block_psd_of_gst_kernel hak h2k f hK_psd
    (fun i j t p hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp =>
      gstPolyCoeff_eq_7 hak h2k hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp) v

/-- Principal-minor restriction (`i, j ≥ 1` at `a = 0, k = 0` for `TERW_QtQtQt` / `TERW_QtQtQt_shad`):
dropping row/col `0` of a PSD matrix preserves PSD (by padding `v` with `0` at index `0`)! -/
theorem gstBlock6_drop0_psd (f : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * f (pairTuple x y) * w y)
    (v : Fin 6 → ℝ) :
    0 ≤ ∑ ir : Fin 6, ∑ jr : Fin 6,
      v ir *
        (∑ t ∈ Finset.range 7, ∑ p ∈ Finset.range (t + 1),
          if 0 ≤ t ∧ t ≤ ir.1 + 1 ∧ t ≤ jr.1 + 1 ∧ (ir.1 + 1) + (jr.1 + 1) ≤ 6 + t then
            ((betaFn (ir.1 + 1) (jr.1 + 1) 0 6 t * sFn 0 t p : ℤ) : ℝ) /
              (3 : ℝ) ^ t *
              f (6 - ((ir.1 + 1) + (jr.1 + 1) - t), p, ir.1 + 1 - t, jr.1 + 1 - t, t - p)
          else 0) * v jr := by
  let v7 : Fin 7 → ℝ := Fin.cons 0 v
  have h := gstBlock6_psd 0 0 (le_refl 0) (by norm_num) f hK_psd v7
  refine le_trans h (le_of_eq ?_)
  rw [Fin.sum_univ_succ]
  simp only [v7, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun ir _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, Fin.val_succ, Nat.zero_add, Nat.sub_zero]

/-- Helper: `1 - P` is PSD for any projector `IsQuantumCode 7 K P`. -/
lemma one_sub_P_psd {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) : (1 - P).PosSemidef := by
  have hsq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.hermitian.eq, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP.idempotent]; abel
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

end OqpA49

