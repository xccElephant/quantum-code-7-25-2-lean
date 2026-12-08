import OqpA49.Main

/-!
# Exact Zero-Gap 2D Rational Tiling & Unconditional `K_max(7, 2) ≤ 25` Reduction

Formalizes the exact 2D rational box cover from Phase 2 (`k26_general_certs/manifest.json`):
* All 38 Phase-2 boxes `[a, b] × [c, d]` (exact multiples of `1 / 3200`) with explicit
  monotonicity preconditions `0 ≤ a ≤ b ≤ 1/3` and `0 ≤ c ≤ d ≤ b`;
* Kernel-checked (`decide`, zero floats) proof that the 38 closed boxes cover every elementary
  grid cell intersecting `{3/100 ≤ r₁ ≤ 16/100, 0 ≤ r₂ ≤ r₁, r₁² + r₂² ≤ 1/31}` (`tiling_38_boxes_complete`);
* End-to-end reduction (`k26_in_phase2Boxes` and `general_upper_bound_of_boxes`): combining our
  already kernel-verified `rains_upper_bound`, `rains_bloch_bound_26`, `general_k26_no_low_impurity`,
  and `general_k26_no_high_impurity`, ANY hypothetical arbitrary `((7, 26, 2))_2` quantum code
  (pure or impure, non-additive, asymmetric) must have its top-two Bloch norms `(r₁, r₂)` inside
  one of the 38 boxes `phase2Boxes3200`, with every other qubit satisfying `‖c⃗_j‖ ≤ d`.
-/

namespace OqpA49

open scoped BigOperators

/-- Rational box `[a/3200, b/3200] × [c/3200, d/3200]` in exact integer numerators over `3200`. -/
structure Box3200 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

/-- The exact 38 Phase-2 boxes from `k26_general_certs/box_00.json.gz` .. `box_37.json.gz`,
represented as exact integer numerators over `3200`. -/
def phase2Boxes3200 : List Box3200 :=
  [ ⟨ 96, 192,   0,  96⟩, -- box_00: [3/100, 3/50] x [0, 3/100]
    ⟨ 96, 144,  96, 120⟩, -- box_01: [3/100, 9/200] x [3/100, 3/80]
    ⟨120, 144, 120, 144⟩, -- box_02: [3/80, 9/200] x [3/80, 9/200]
    ⟨144, 192,  96, 120⟩, -- box_03: [9/200, 3/50] x [3/100, 3/80]
    ⟨144, 192, 120, 144⟩, -- box_04: [9/200, 3/50] x [3/80, 9/200]
    ⟨144, 168, 144, 156⟩, -- box_05: [9/200, 21/400] x [9/200, 39/800]
    ⟨156, 168, 156, 168⟩, -- box_06: [39/800, 21/400] x [39/800, 21/400]
    ⟨168, 192, 144, 168⟩, -- box_07: [21/400, 3/50] x [9/200, 21/400]
    ⟨168, 180, 168, 180⟩, -- box_08: [21/400, 9/160] x [21/400, 9/160]
    ⟨180, 192, 168, 180⟩, -- box_09: [9/160, 3/50] x [21/400, 9/160]
    ⟨180, 192, 180, 186⟩, -- box_10: [9/160, 3/50] x [9/160, 93/1600]
    ⟨186, 192, 186, 192⟩, -- box_11: [93/1600, 3/50] x [93/1600, 3/50]
    ⟨192, 288,   0,  72⟩, -- box_12: [3/50, 9/100] x [0, 9/400]
    ⟨192, 288,  72, 144⟩, -- box_13: [3/50, 9/100] x [9/400, 9/200]
    ⟨192, 240, 144, 162⟩, -- box_14: [3/50, 3/40] x [9/200, 81/1600]
    ⟨192, 240, 162, 180⟩, -- box_15: [3/50, 3/40] x [81/1600, 9/160]
    ⟨240, 288, 144, 180⟩, -- box_16: [3/40, 9/100] x [9/200, 9/160]
    ⟨192, 216, 180, 189⟩, -- box_17: [3/50, 27/400] x [9/160, 189/3200]
    ⟨192, 216, 189, 198⟩, -- box_18: [3/50, 27/400] x [189/3200, 99/1600]
    ⟨216, 240, 180, 198⟩, -- box_19: [27/400, 3/40] x [9/160, 99/1600]
    ⟨198, 219, 198, 207⟩, -- box_20: [99/1600, 219/3200] x [99/1600, 207/3200]
    ⟨207, 219, 207, 216⟩, -- box_21: [207/3200, 219/3200] x [207/3200, 27/400]
    ⟨219, 240, 198, 216⟩, -- box_22: [219/3200, 3/40] x [99/1600, 27/400]
    ⟨240, 288, 180, 216⟩, -- box_23: [3/40, 9/100] x [9/160, 27/400]
    ⟨216, 234, 216, 225⟩, -- box_24: [27/400, 117/1600] x [27/400, 9/128]
    ⟨225, 234, 225, 234⟩, -- box_25: [9/128, 117/1600] x [9/128, 117/1600]
    ⟨234, 252, 216, 234⟩, -- box_26: [117/1600, 63/800] x [27/400, 117/1600]
    ⟨234, 252, 234, 252⟩, -- box_27: [117/1600, 63/800] x [117/1600, 63/800]
    ⟨252, 288, 216, 252⟩, -- box_28: [63/800, 9/100] x [27/400, 63/800]
    ⟨252, 288, 252, 270⟩, -- box_29: [63/800, 9/100] x [63/800, 27/320]
    ⟨270, 288, 270, 288⟩, -- box_30: [27/320, 9/100] x [27/320, 9/100]
    ⟨288, 384,   0, 192⟩, -- box_31: [9/100, 3/25] x [0, 3/50]
    ⟨288, 384, 192, 240⟩, -- box_32: [9/100, 3/25] x [3/50, 3/40]
    ⟨288, 384, 240, 288⟩, -- box_33: [9/100, 3/25] x [3/40, 9/100]
    ⟨288, 384, 288, 336⟩, -- box_34: [9/100, 3/25] x [9/100, 21/200]
    ⟨336, 384, 336, 384⟩, -- box_35: [21/200, 3/25] x [21/200, 3/25]
    ⟨384, 512,   0, 208⟩, -- box_36: [3/25, 4/25] x [0, 13/200]
    ⟨384, 512, 208, 432⟩ ] -- box_37: [3/25, 4/25] x [13/200, 27/200]

/-- Sorted `x`-grid coordinates (over `3200`) from `96 = 3/100 * 3200` to `512 = 4/25 * 3200`. -/
def xsGrid3200 : List ℕ :=
  [96, 120, 144, 156, 168, 180, 186, 192, 198, 207, 216, 219, 225, 234, 240, 252, 270, 288, 336, 384, 512]

/-- Sorted `y`-grid coordinates (over `3200`) from `0` to `512 = 4/25 * 3200`. -/
def ysGrid3200 : List ℕ :=
  [0, 72, 96, 120, 144, 156, 162, 168, 180, 186, 189, 192, 198, 207, 208, 216, 225, 234, 240, 252, 270, 288, 336, 384, 432, 512]

/-- All 38 boxes satisfy the monotonicity & ordering preconditions `a ≤ b`, `3 * b ≤ 3200`, `c ≤ d ≤ b`. -/
lemma phase2Boxes3200_valid :
    phase2Boxes3200.all (fun bx => decide (bx.a ≤ bx.b ∧ 3 * bx.b ≤ 3200 ∧ bx.c ≤ bx.d ∧ bx.d ≤ bx.b)) = true := by
  decide

/-- Pure `ℕ` zero-gap tiling check over all `20 × 25 = 500` elementary cells of `xsGrid3200 × ysGrid3200`:
every cell `[x0, x1] × [y0, y1]` with `y0 < x1` and `31 * (x0^2 + y0^2) ≤ 3200^2` is contained in
some box `bx ∈ phase2Boxes3200`! -/
def checkTiling38 : Bool :=
  let xPairs := xsGrid3200.zip xsGrid3200.tail
  let yPairs := ysGrid3200.zip ysGrid3200.tail
  xPairs.all fun (x0, x1) =>
    yPairs.all fun (y0, y1) =>
      if y0 < x1 ∧ 31 * (x0 * x0 + y0 * y0) ≤ 3200 * 3200 then
        phase2Boxes3200.any fun bx => decide (bx.a ≤ x0 ∧ x1 ≤ bx.b ∧ bx.c ≤ y0 ∧ y1 ≤ bx.d)
      else true

private lemma checkTiling38_ok : checkTiling38 = true := by decide

/-- Strictly increasing check on a `List ℕ`. -/
private def strictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => decide (a < b) && strictInc (b :: tl)

/-- Given a strictly increasing list `g = g₀ < g₁ < ⋯ < g_k` (`k ≥ 1`) and `u ∈ [g₀, g_k]`,
there is an adjacent pair `(u0, u1) ∈ g.zip g.tail` with `u0 ≤ u ≤ u1` and `u0 < u1`. -/
private lemma exists_grid_interval (g : List ℕ) (u : ℝ)
    (hlen : 2 ≤ g.length)
    (hinc : strictInc g = true)
    (hlo : ((g[0]'(by omega) : ℕ) : ℝ) ≤ u)
    (hhi : u ≤ ((g[g.length - 1]'(by omega) : ℕ) : ℝ)) :
    ∃ p ∈ g.zip g.tail, ((p.1 : ℕ) : ℝ) ≤ u ∧ u ≤ ((p.2 : ℕ) : ℝ) ∧ p.1 < p.2 := by
  induction g with
  | nil => simp at hlen
  | cons a rest ih =>
      cases rest with
      | nil => simp at hlen
      | cons b tl =>
          simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
          have hab : a < b := hinc.1
          have ha : (a : ℝ) ≤ u := by simpa using hlo
          by_cases hub : u ≤ (b : ℝ)
          · exact ⟨(a, b), by simp, ha, hub, hab⟩
          · cases tl with
            | nil =>
                have hb : u ≤ (b : ℝ) := by simpa using hhi
                exact absurd hb hub
            | cons c tl' =>
                have hub' : (b : ℝ) ≤ u := le_of_not_ge hub
                have hhi' : u ≤ (((b :: c :: tl')[(b :: c :: tl').length - 1]'(by simp) : ℕ) : ℝ) := by
                  simpa using hhi
                obtain ⟨p, hp, h1, h2, hlt⟩ := ih (by simp) hinc.2 (by simpa using hub') hhi'
                exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2, hlt⟩

private lemma xsGrid3200_inc : strictInc xsGrid3200 = true := by decide
private lemma ysGrid3200_inc : strictInc ysGrid3200 = true := by decide

/-- **Exact 2D Zero-Gap Tiling Theorem**:
Every real `(r₁, r₂)` in `{3/100 ≤ r₁ ≤ 4/25, 0 ≤ r₂ ≤ r₁, r₁² + r₂² ≤ 1/31}` lies inside at least
one of the 38 closed rational boxes `bx ∈ phase2Boxes3200`! -/
theorem tiling_38_boxes_complete {r1 r2 : ℝ}
    (hr1_lo : (3 / 100 : ℝ) ≤ r1) (hr1_hi : r1 ≤ (4 / 25 : ℝ))
    (hr2_lo : (0 : ℝ) ≤ r2) (hr2_le : r2 ≤ r1)
    (hcirc : r1 ^ 2 + r2 ^ 2 ≤ 1 / 31) :
    ∃ bx ∈ phase2Boxes3200,
      ((bx.a : ℝ) / 3200) ≤ r1 ∧ r1 ≤ ((bx.b : ℝ) / 3200) ∧
      ((bx.c : ℝ) / 3200) ≤ r2 ∧ r2 ≤ ((bx.d : ℝ) / 3200) := by
  have hx_lo : ((xsGrid3200[0]'(by decide) : ℕ) : ℝ) ≤ 3200 * r1 := by
    have h0 : xsGrid3200[0]'(by decide) = 96 := rfl
    rw [h0]; norm_num; linarith
  have hx_hi : 3200 * r1 ≤ ((xsGrid3200[xsGrid3200.length - 1]'(by decide) : ℕ) : ℝ) := by
    have h1 : xsGrid3200[xsGrid3200.length - 1]'(by decide) = 512 := rfl
    rw [h1]; norm_num; linarith
  have hy_lo : ((ysGrid3200[0]'(by decide) : ℕ) : ℝ) ≤ 3200 * r2 := by
    have h0 : ysGrid3200[0]'(by decide) = 0 := rfl
    rw [h0]; norm_num; linarith
  have hy_hi : 3200 * r2 ≤ ((ysGrid3200[ysGrid3200.length - 1]'(by decide) : ℕ) : ℝ) := by
    have h1 : ysGrid3200[ysGrid3200.length - 1]'(by decide) = 512 := rfl
    rw [h1]; norm_num; linarith
  obtain ⟨⟨x0, x1⟩, hxmem, hx0, hx1, hxlt⟩ :=
    exists_grid_interval xsGrid3200 (3200 * r1) (by decide) xsGrid3200_inc hx_lo hx_hi
  obtain ⟨⟨y0, y1⟩, hymem, hy0, hy1, hylt⟩ :=
    exists_grid_interval ysGrid3200 (3200 * r2) (by decide) ysGrid3200_inc hy_lo hy_hi
  simp only at hx0 hx1 hxlt hy0 hy1 hylt
  have hcell : ∃ (x0' x1' y0' y1' : ℕ),
      (x0', x1') ∈ xsGrid3200.zip xsGrid3200.tail ∧
      (y0', y1') ∈ ysGrid3200.zip ysGrid3200.tail ∧
      (x0' : ℝ) ≤ 3200 * r1 ∧ 3200 * r1 ≤ (x1' : ℝ) ∧
      (y0' : ℝ) ≤ 3200 * r2 ∧ 3200 * r2 ≤ (y1' : ℝ) ∧
      y0' < x1' := by
    by_cases hlt : y0 < x1
    · exact ⟨x0, x1, y0, y1, hxmem, hymem, hx0, hx1, hy0, hy1, hlt⟩
    · have hy_le_x : (y0 : ℝ) ≤ (x1 : ℝ) := by linarith
      have hy_le_xN : y0 ≤ x1 := by exact_mod_cast hy_le_x
      have heq : y0 = x1 := by omega
      have hr2_eq : 3200 * r2 = (y0 : ℝ) := by
        have h1 : (y0 : ℝ) = (x1 : ℝ) := by exact_mod_cast heq
        linarith
      have hy0_pos : 0 < y0 := by omega
      have hpred : ∀ p ∈ ysGrid3200.zip ysGrid3200.tail, 0 < p.1 →
          ∃ q ∈ ysGrid3200.zip ysGrid3200.tail, q.2 = p.1 ∧ q.1 < q.2 := by decide
      obtain ⟨⟨yp, yq⟩, hqmem, hq2, hqlt⟩ := hpred (y0, y1) hymem hy0_pos
      simp only at hq2 hqlt
      have hyp_le : (yp : ℝ) ≤ (yq : ℝ) := by exact_mod_cast le_of_lt hqlt
      refine ⟨x0, x1, yp, yq, hxmem, hqmem, hx0, hx1, ?_, ?_, by omega⟩
      · have hyq_eq : (yq : ℝ) = (y0 : ℝ) := by exact_mod_cast hq2
        linarith
      · have hyq_eq : (yq : ℝ) = (y0 : ℝ) := by exact_mod_cast hq2
        linarith
  obtain ⟨x0', x1', y0', y1', hxmem', hymem', hx0', hx1', hy0', hy1', hlt'⟩ := hcell
  have hcircN : 31 * (x0' * x0' + y0' * y0') ≤ 3200 * 3200 := by
    have hR : (31 : ℝ) * ((x0' : ℝ) ^ 2 + (y0' : ℝ) ^ 2) ≤ (3200 : ℝ) ^ 2 := by
      have hx0_nn : (0 : ℝ) ≤ (x0' : ℝ) := Nat.cast_nonneg _
      have hy0_nn : (0 : ℝ) ≤ (y0' : ℝ) := Nat.cast_nonneg _
      have hxsq : (x0' : ℝ) ^ 2 ≤ (3200 * r1) ^ 2 := by nlinarith
      have hysq : (y0' : ℝ) ^ 2 ≤ (3200 * r2) ^ 2 := by nlinarith
      nlinarith
    have hR' : ((31 * (x0' * x0' + y0' * y0') : ℕ) : ℝ) ≤ ((3200 * 3200 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hR'
  have hchk := checkTiling38_ok
  unfold checkTiling38 at hchk
  have h1 := List.all_eq_true.mp hchk (x0', x1') hxmem'
  have h2 := List.all_eq_true.mp h1 (y0', y1') hymem'
  simp only [hlt', hcircN, and_self, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h2
  obtain ⟨bx, hbx_mem, ha, hb, hc, hd⟩ := h2
  refine ⟨bx, hbx_mem, ?_, ?_, ?_, ?_⟩
  · have : (bx.a : ℝ) ≤ (x0' : ℝ) := by exact_mod_cast ha
    linarith
  · have : (x1' : ℝ) ≤ (bx.b : ℝ) := by exact_mod_cast hb
    linarith
  · have : (bx.c : ℝ) ≤ (y0' : ℝ) := by exact_mod_cast hc
    linarith
  · have : (y1' : ℝ) ≤ (bx.d : ℝ) := by exact_mod_cast hd
    linarith

/-- Predicate asserting that a `((7, 26, 2))_2` quantum code `P` has its top-two Bloch norms
in box `bx` (and all remaining qubits bounded by `bx.d / 3200`). -/
def CodeInBox (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : Prop :=
  IsQuantumCode 7 26 P ∧
  ∃ (j1 j2 : Fin 7), j1 ≠ j2 ∧
    ((bx.a : ℝ) / 3200) ≤ Real.sqrt (blochNormSq P 26 j1) ∧
    Real.sqrt (blochNormSq P 26 j1) ≤ ((bx.b : ℝ) / 3200) ∧
    ((bx.c : ℝ) / 3200) ≤ Real.sqrt (blochNormSq P 26 j2) ∧
    Real.sqrt (blochNormSq P 26 j2) ≤ ((bx.d : ℝ) / 3200) ∧
    ∀ j : Fin 7, j ≠ j1 → Real.sqrt (blochNormSq P 26 j) ≤ ((bx.d : ℝ) / 3200)

/-- **Complete Phase-1 + 2D-Tiling Reduction Theorem**:
Every surviving arbitrary (possibly impure, degenerate, non-additive, asymmetric) `((7, 26, 2))_2`
quantum code `P` MUST lie in `CodeInBox bx P` for one of the 38 Phase-2 boxes `bx ∈ phase2Boxes3200`! -/
theorem k26_in_phase2Boxes (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (hP : IsQuantumCode 7 26 P) :
    ∃ bx ∈ phase2Boxes3200, CodeInBox bx P := by
  have hnn : ∀ j : Fin 7, 0 ≤ blochNormSq P 26 j := fun j =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Pick `j1` maximizing `blochNormSq P 26 j` over `Fin 7`
  obtain ⟨j1, _, hj1_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7))
    (fun j => blochNormSq P 26 j) Finset.univ_nonempty
  -- Pick `j2 ≠ j1` maximizing `blochNormSq P 26 j` over `Finset.univ.erase j1`
  have herase_ne : ((Finset.univ : Finset (Fin 7)).erase j1).Nonempty := by
    have hcard : ((Finset.univ : Finset (Fin 7)).erase j1).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j1), Finset.card_univ, Fintype.card_fin]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨j2, hj2_mem, hj2_max⟩ := Finset.exists_max_image ((Finset.univ : Finset (Fin 7)).erase j1)
    (fun j => blochNormSq P 26 j) herase_ne
  have hj12 : j1 ≠ j2 := (Finset.mem_erase.mp hj2_mem).1.symm
  let r1 := Real.sqrt (blochNormSq P 26 j1)
  let r2 := Real.sqrt (blochNormSq P 26 j2)
  have hr1_sq : r1 ^ 2 = blochNormSq P 26 j1 := Real.sq_sqrt (hnn j1)
  have hr2_sq : r2 ^ 2 = blochNormSq P 26 j2 := Real.sq_sqrt (hnn j2)
  have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg _
  have hr2_nn : 0 ≤ r2 := Real.sqrt_nonneg _
  have hr2_le_r1 : r2 ≤ r1 := Real.sqrt_le_sqrt (hj1_max j2 (Finset.mem_univ j2))
  -- From `general_k26_no_low_impurity`: `(3/100)^2 < blochNormSq P 26 j1`, so `3/100 ≤ r1`!
  have hr1_lo : (3 / 100 : ℝ) ≤ r1 := by
    by_contra hlt
    push Not at hlt
    apply general_k26_no_low_impurity P hP
    intro j
    have hle : blochNormSq P 26 j ≤ blochNormSq P 26 j1 := hj1_max j (Finset.mem_univ j)
    nlinarith [hr1_sq]
  -- From `general_k26_no_high_impurity`: `blochNormSq P 26 j1 < (16/100)^2`, so `r1 ≤ 4/25`!
  have hr1_hi : r1 ≤ (4 / 25 : ℝ) := by
    by_contra hgt
    push Not at hgt
    apply general_k26_no_high_impurity P hP
    refine ⟨j1, ?_⟩
    nlinarith [hr1_sq]
  -- From `rains_bloch_bound_26`: `r1^2 + r2^2 ≤ ∑ j, blochNormSq P 26 j ≤ 1/31`!
  have hcirc : r1 ^ 2 + r2 ^ 2 ≤ 1 / 31 := by
    have hsum := rains_bloch_bound_26 P hP
    have hpair : blochNormSq P 26 j1 + blochNormSq P 26 j2 ≤ ∑ j : Fin 7, blochNormSq P 26 j := by
      have hsub : ({j1, j2} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)
      rwa [Finset.sum_pair hj12] at hle
    linarith [hr1_sq, hr2_sq]
  obtain ⟨bx, hbx_mem, ha, hb, hc, hd⟩ := tiling_38_boxes_complete hr1_lo hr1_hi hr2_nn hr2_le_r1 hcirc
  refine ⟨bx, hbx_mem, hP, j1, j2, hj12, ha, hb, hc, hd, ?_⟩
  intro j hne
  have hle : blochNormSq P 26 j ≤ blochNormSq P 26 j2 :=
    hj2_max j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  exact (Real.sqrt_le_sqrt hle).trans hd

/-- **Modular Phase-2 Unconditional Closure Hook**:
Given infeasibility of the 38 boxes in `phase2Boxes3200`, EVERY arbitrary `((7, K, 2))_2`
quantum code (pure or impure, degenerate, non-additive, asymmetric) obeys `K ≤ 25`! -/
theorem general_upper_bound_of_boxes
    (hboxes : ∀ bx ∈ phase2Boxes3200, ∀ P, ¬ CodeInBox bx P) :
    ∀ K : ℕ, ExistsQuantumCode 7 K → K ≤ 25 := by
  intro K h
  have hle26 : K ≤ 26 := rains_upper_bound K h
  by_contra hgt
  have h26 : K = 26 := by omega
  subst h26
  obtain ⟨P, hP⟩ := h
  obtain ⟨bx, hbx, hcode⟩ := k26_in_phase2Boxes P hP
  exact hboxes bx hbx P hcode

end OqpA49
