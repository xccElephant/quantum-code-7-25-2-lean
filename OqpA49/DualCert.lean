import OqpA49.TerwilligerBlocks

/-!
# Exact Integer-Cleared Dual SDP Certificate Verifier & Soundness Theorem

Bridges our first-principles theorems (`canonMoment7_trace_K3`, `lifted_kl_equality`,
`canonMoment7_pure_zero`, `weightA_nonneg`, `weightS_nonneg`, `K_mul_weightB_sub_weightA_nonneg`,
`scaledComplement_posSemidef`, `terw7_PPP_block_psd`, `terw6_TTR_block_psd`) to a 100% pure-`ℤ`
kernel certificate checker (`verifyIntDualCert`) using dyadic `L D Lᵀ` + exact symmetric diagonally
dominant remainder `E`.

Zero floats, zero `ℚ` GCDs inside `decide`, zero `native_decide`, zero `sorry`.
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### Part 1: Fast `ℤ`-cleared `swapRow` polynomial product (`128 * swapRowCoeff`) -/

/-- Exact integer polynomial-product accumulator for `2^k * ∏_{s < k} rSW(α_s, f_s)`
keyed by `Tuple5`. Multiplies 7 sparse single-site vectors (≤ 3 nonzero entries each) in `O(128)`
integer ops instead of summing over `5^7 = 78,125` functions! -/
def tuple5Add1 (t : Tuple5) (b : Fin 5) : Tuple5 :=
  match b.1 with
  | 0 => (t.1 + 1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
  | 1 => (t.1, t.2.1 + 1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
  | 2 => (t.1, t.2.1, t.2.2.1 + 1, t.2.2.2.1, t.2.2.2.2)
  | 3 => (t.1, t.2.1, t.2.2.1, t.2.2.2.1 + 1, t.2.2.2.2)
  | _ => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 + 1)

/-- Sparse `ℤ × ℤ` entries of `2 * rSW(a, ·)` for `a : Fin 5`. -/
def rSW2ZEntries (a : Fin 5) : List (Fin 5 × ℤ × ℤ) :=
  match a.1 with
  | 0 => [(0, (1, 0)), (1, (1, 0))]
  | 1 => [(0, (3, 0)), (1, (-1, 0))]
  | 2 => [(2, (1, 0)), (3, (1, 0)), (4, (0, -1))]
  | 3 => [(2, (1, 0)), (3, (1, 0)), (4, (0, 1))]
  | _ => [(2, (0, 2)), (3, (0, -2))]

/-- Insert/combine `(t, z)` into a list of `(Tuple5 × (ℤ × ℤ))`. -/
def insertPoly5 (t : Tuple5) (z : ℤ × ℤ) : List (Tuple5 × (ℤ × ℤ)) → List (Tuple5 × (ℤ × ℤ))
  | [] => if z == (0, 0) then [] else [(t, z)]
  | (t', z') :: rest =>
      if t == t' then
        let s := (z.1 + z'.1, z.2 + z'.2)
        if s == (0, 0) then rest else (t', s) :: rest
      else (t', z') :: insertPoly5 t z rest

def stepPoly5 (a : Fin 5) (poly : List (Tuple5 × (ℤ × ℤ))) : List (Tuple5 × (ℤ × ℤ)) :=
  poly.foldl (fun acc (t, pv) =>
    (rSW2ZEntries a).foldl (fun acc2 (b, w) =>
      insertPoly5 (tuple5Add1 t b) (zPairMul pv w) acc2) acc) []

def polyProd7Z (α : Fin 7 → Fin 5) : List (Tuple5 × (ℤ × ℤ)) :=
  stepPoly5 (α 6) (stepPoly5 (α 5) (stepPoly5 (α 4) (stepPoly5 (α 3)
    (stepPoly5 (α 2) (stepPoly5 (α 1) (stepPoly5 (α 0) [((0, 0, 0, 0, 0), (1, 0))]))))))

/-- Fast integer `128 * swapRowCoeff α c` computed via 7-step sparse polynomial multiplication. -/
def swapRowFast128 (α : Fin 7 → Fin 5) (c : Fin 56) : ℤ :=
  (polyProd7Z α).foldl (fun acc (t, z) =>
    if t.2.2.2.2 % 2 = 0 ∧ toC7 t = c then acc + z.1 else acc) 0

/-- Evaluation of a `Tuple5`-keyed polynomial at any function `F : Tuple5 → ℂ`. -/
def evalPoly5 (F : Tuple5 → ℂ) (poly : List (Tuple5 × (ℤ × ℤ))) : ℂ :=
  (poly.map fun (t, z) => zPairToC z * F t).sum

lemma evalPoly5_insertPoly5 (F : Tuple5 → ℂ) (t : Tuple5) (z : ℤ × ℤ)
    (l : List (Tuple5 × (ℤ × ℤ))) :
    evalPoly5 F (insertPoly5 t z l) = zPairToC z * F t + evalPoly5 F l := by
  induction l with
  | nil =>
      simp only [insertPoly5]
      split_ifs with hz
      · have h0 : z = (0, 0) := beq_iff_eq.mp hz
        subst h0; simp [evalPoly5, zPairToC]
      · simp [evalPoly5]
  | cons hd tl ih =>
      rcases hd with ⟨t', z'⟩
      simp only [insertPoly5]
      split_ifs with ht hs
      · have hteq : t = t' := beq_iff_eq.mp ht
        have hseq : (z.1 + z'.1, z.2 + z'.2) = (0, 0) := beq_iff_eq.mp hs
        subst hteq
        have hzsum : zPairToC z + zPairToC z' = 0 := by
          have h1 : z.1 + z'.1 = 0 := congr_arg Prod.fst hseq
          have h2 : z.2 + z'.2 = 0 := congr_arg Prod.snd hseq
          simp only [zPairToC]
          have h1c : (z.1 : ℂ) + (z'.1 : ℂ) = 0 := by exact_mod_cast h1
          have h2c : (z.2 : ℂ) + (z'.2 : ℂ) = 0 := by exact_mod_cast h2
          linear_combination h1c + Complex.I * h2c
        simp only [evalPoly5, List.map_cons, List.sum_cons]
        calc (List.map (fun x => zPairToC x.2 * F x.1) tl).sum
            = (zPairToC z + zPairToC z') * F t + (List.map (fun x => zPairToC x.2 * F x.1) tl).sum := by
                rw [hzsum, zero_mul, zero_add]
          _ = zPairToC z * F t + (zPairToC z' * F t + (List.map (fun x => zPairToC x.2 * F x.1) tl).sum) := by ring
      · have hteq : t = t' := beq_iff_eq.mp ht
        subst hteq
        simp only [evalPoly5, List.map_cons, List.sum_cons, zPairToC, Int.cast_add]
        ring
      · simp only [evalPoly5, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring

lemma evalPoly5_stepPoly5 (F : Tuple5 → ℂ) (a : Fin 5) (poly : List (Tuple5 × (ℤ × ℤ))) :
    evalPoly5 F (stepPoly5 a poly) =
      evalPoly5 (fun t => ∑ b : Fin 5, zPairToC (rSW2Z a b) * F (tuple5Add1 t b)) poly := by
  have hinner : ∀ (t : Tuple5) (pv : ℤ × ℤ) (acc : List (Tuple5 × (ℤ × ℤ))),
      evalPoly5 F ((rSW2ZEntries a).foldl (fun acc2 (b, w) =>
        insertPoly5 (tuple5Add1 t b) (zPairMul pv w) acc2) acc) =
      zPairToC pv * (∑ b : Fin 5, zPairToC (rSW2Z a b) * F (tuple5Add1 t b)) + evalPoly5 F acc := by
    intro t pv acc
    have hz0 : zPairToC (0, 0) = 0 := by simp [zPairToC]
    fin_cases a <;>
      simp only [rSW2ZEntries, List.foldl_cons, List.foldl_nil, evalPoly5_insertPoly5,
        zPairToC_mul, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
        rSW2Z, hz0, zero_mul, zero_add, add_zero] <;>
      ring
  have hfold : ∀ (l acc : List (Tuple5 × (ℤ × ℤ))),
      evalPoly5 F (l.foldl (fun acc (t, pv) =>
        (rSW2ZEntries a).foldl (fun acc2 (b, w) =>
          insertPoly5 (tuple5Add1 t b) (zPairMul pv w) acc2) acc) acc) =
      evalPoly5 (fun t => ∑ b : Fin 5, zPairToC (rSW2Z a b) * F (tuple5Add1 t b)) l + evalPoly5 F acc := by
    intro l
    induction l with
    | nil => intro acc; simp [evalPoly5]
    | cons hd tl ih =>
        intro acc
        rcases hd with ⟨t, pv⟩
        simp only [List.foldl_cons]
        rw [ih, hinner]
        simp only [evalPoly5, List.map_cons, List.sum_cons]
        ring
  simpa [stepPoly5, evalPoly5] using hfold poly []

/-- Exact bridge: `((swapRowFast128 α c : ℤ) : ℚ) / 128 = swapRowCoeff α c`! -/
theorem swapRowFast128_eq (α : Fin 7 → Fin 5) (c : Fin 56) :
    ((swapRowFast128 α c : ℤ) : ℚ) / 128 = swapRowCoeff α c := by
  let ind : Tuple5 → ℂ := fun t => if t.2.2.2.2 % 2 = 0 ∧ toC7 t = c then 1 else 0
  have heval_fold : ∀ (l : List (Tuple5 × (ℤ × ℤ))) (acc : ℤ),
      ((l.foldl (fun acc (t, z) => if t.2.2.2.2 % 2 = 0 ∧ toC7 t = c then acc + z.1 else acc) acc : ℤ) : ℝ) =
      (evalPoly5 ind l).re + (acc : ℝ) := by
    intro l
    induction l with
    | nil => intro acc; simp [evalPoly5]
    | cons hd tl ih =>
        intro acc
        rcases hd with ⟨t, z⟩
        simp only [List.foldl_cons, ih, evalPoly5, List.map_cons, List.sum_cons, Complex.add_re]
        by_cases h : t.2.2.2.2 % 2 = 0 ∧ toC7 t = c
        · simp only [h, and_self, ↓reduceIte, ind, mul_one, zPairToC, Complex.add_re,
            Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.intCast_im,
            Complex.I_im, zero_mul, sub_zero, add_zero, Int.cast_add]
          ring
        · simp only [h, ↓reduceIte, ind, mul_zero, Complex.zero_re, zero_add]
  have hLHS_re : ((swapRowFast128 α c : ℤ) : ℝ) = (evalPoly5 ind (polyProd7Z α)).re := by
    simpa [swapRowFast128] using heval_fold (polyProd7Z α) 0
  -- Expand `evalPoly5 ind (polyProd7Z α)` via 7 applications of `evalPoly5_stepPoly5`!
  have h7 : evalPoly5 ind (polyProd7Z α) =
      ∑ f : Fin 7 → Fin 5,
        (∏ s : Fin 7, zPairToC (rSW2Z (α s) (f s))) * ind (funCounts f) := by
    have hz1 : zPairToC (1, 0) = 1 := by simp [zPairToC]
    rw [polyProd7Z, evalPoly5_stepPoly5, evalPoly5_stepPoly5, evalPoly5_stepPoly5,
      evalPoly5_stepPoly5, evalPoly5_stepPoly5, evalPoly5_stepPoly5, evalPoly5_stepPoly5]
    simp only [evalPoly5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hz1, one_mul]
    -- Convert 7 nested sums over `Fin 5` into `∑ f : Fin 7 → Fin 5`!
    have hcount7 : ∀ (b0 b1 b2 b3 b4 b5 b6 : Fin 5),
        tuple5Add1 (tuple5Add1 (tuple5Add1 (tuple5Add1 (tuple5Add1 (tuple5Add1
          (tuple5Add1 (0, 0, 0, 0, 0) b0) b1) b2) b3) b4) b5) b6 =
        funCounts ![b0, b1, b2, b3, b4, b5, b6] := by
      intro b0 b1 b2 b3 b4 b5 b6
      have hcnt : ∀ (k : Fin 5),
          (Finset.univ.filter fun q : Fin 7 => (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → Fin 5) q = k).card =
          (if b0 = k then 1 else 0) + (if b1 = k then 1 else 0) + (if b2 = k then 1 else 0) +
          (if b3 = k then 1 else 0) + (if b4 = k then 1 else 0) + (if b5 = k then 1 else 0) +
          (if b6 = k then 1 else 0) := by
        intro k; simp only [Finset.card_filter, Fin.sum_univ_seven]; rfl
      have hadd : ∀ (t : Tuple5) (b : Fin 5),
          tuple5Add1 t b =
            (t.1 + if b = 0 then 1 else 0,
             t.2.1 + if b = 1 then 1 else 0,
             t.2.2.1 + if b = 2 then 1 else 0,
             t.2.2.2.1 + if b = 3 then 1 else 0,
             t.2.2.2.2 + if b = 4 then 1 else 0) := by
        intro t b; fin_cases b <;> simp [tuple5Add1]
      simp only [hadd, funCounts, hcnt, zero_add]
    -- Use `Fin.sum_univ_seven` via `Fintype.sum_pi_type` / explicit 7-tuple equivalence!
    let e7 : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 7 → Fin 5) :=
      { toFun := fun ⟨b0, b1, b2, b3, b4, b5, b6⟩ => ![b0, b1, b2, b3, b4, b5, b6]
        invFun := fun f => (f 0, f 1, f 2, f 3, f 4, f 5, f 6)
        left_inv := fun ⟨b0, b1, b2, b3, b4, b5, b6⟩ => rfl
        right_inv := fun f => by funext q; fin_cases q <;> rfl }
    rw [← Equiv.sum_comp e7]
    simp only [Fintype.sum_prod_type, e7, Equiv.coe_fn_mk, Fin.prod_univ_seven,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpush : ∀ (g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ),
        (∑ b0 : Fin 5, zPairToC (rSW2Z (α 0) b0) *
          ∑ b1 : Fin 5, zPairToC (rSW2Z (α 1) b1) *
            ∑ b2 : Fin 5, zPairToC (rSW2Z (α 2) b2) *
              ∑ b3 : Fin 5, zPairToC (rSW2Z (α 3) b3) *
                ∑ b4 : Fin 5, zPairToC (rSW2Z (α 4) b4) *
                  ∑ b5 : Fin 5, zPairToC (rSW2Z (α 5) b5) *
                    ∑ b6 : Fin 5, zPairToC (rSW2Z (α 6) b6) * g b0 b1 b2 b3 b4 b5 b6) =
        ∑ b0 : Fin 5, ∑ b1 : Fin 5, ∑ b2 : Fin 5, ∑ b3 : Fin 5, ∑ b4 : Fin 5, ∑ b5 : Fin 5, ∑ b6 : Fin 5,
          zPairToC (rSW2Z (α 0) b0) * zPairToC (rSW2Z (α 1) b1) * zPairToC (rSW2Z (α 2) b2) *
          zPairToC (rSW2Z (α 3) b3) * zPairToC (rSW2Z (α 4) b4) * zPairToC (rSW2Z (α 5) b5) *
          zPairToC (rSW2Z (α 6) b6) * g b0 b1 b2 b3 b4 b5 b6 := by
      intro g
      simp only [Finset.mul_sum, mul_assoc]
    rw [hpush]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b3 _ =>
      Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun b5 _ =>
      Finset.sum_congr rfl fun b6 _ => ?_
    rw [hcount7 b0 b1 b2 b3 b4 b5 b6]
  have h128 : ∀ f : Fin 7 → Fin 5,
      (∏ s : Fin 7, zPairToC (rSW2Z (α s) (f s))) = (128 : ℂ) * qPairToC (rSWProd7 α f) := by
    intro f
    rw [qPairToC_rSWProd7]
    simp_rw [zPairToC_rSW2Z, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [h7] at hLHS_re
  simp_rw [h128, Complex.re_sum] at hLHS_re
  have hterm : ∀ f : Fin 7 → Fin 5,
      ((128 : ℂ) * qPairToC (rSWProd7 α f) * ind (funCounts f)).re =
        if (funCounts f).2.2.2.2 % 2 = 0 ∧ toC7 (funCounts f) = c then
          128 * ((rSWProd7 α f).1 : ℝ)
        else 0 := by
    intro f
    by_cases h : (funCounts f).2.2.2.2 % 2 = 0 ∧ toC7 (funCounts f) = c
    · simp only [h, and_self, ↓reduceIte, ind, mul_one, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, qPairToC_re]
    · simp only [h, ↓reduceIte, ind, mul_zero, Complex.zero_re]
  simp_rw [hterm] at hLHS_re
  rw [← Finset.sum_filter, ← Finset.mul_sum] at hLHS_re
  have hEqR : ((((swapRowFast128 α c : ℤ) : ℚ) / 128 : ℚ) : ℝ) = (swapRowCoeff α c : ℝ) := by
    push_cast
    rw [hLHS_re, swapRowCoeff, Rat.cast_sum]
    ring
  exact_mod_cast hEqR

/-! ### Part 2: Exact Integer-Cleared Primal Model Definitions & First-Principles Soundness -/

/-- The 20 `(a, k)` pairs for 7-qubit Terwilliger blocks `TERW_P_P_P` (exact cert order). -/
def terw7BlockSpecs : List (ℕ × ℕ) :=
  [ (0,0), (0,1), (0,2), (0,3),
    (1,1), (1,2), (1,3), (1,4),
    (2,2), (2,3), (2,4),
    (3,3), (3,4), (3,5),
    (4,4), (4,5),
    (5,5), (5,6),
    (6,6),
    (7,7) ]

/-- The 16 `(a, k)` pairs for 6-qubit partial-trace complement blocks `TERW6_T_T_R` (exact cert order). -/
def terw6BlockSpecs : List (ℕ × ℕ) :=
  [ (0,0), (0,1), (0,2), (0,3),
    (1,1), (1,2), (1,3),
    (2,2), (2,3), (2,4),
    (3,3), (3,4),
    (4,4), (4,5),
    (5,5),
    (6,6) ]

lemma terw7BlockSpecs_len : terw7BlockSpecs.length = 20 := by decide
lemma terw6BlockSpecs_len : terw6BlockSpecs.length = 16 := by decide

def terw7Spec (idx : Fin 20) : ℕ × ℕ :=
  terw7BlockSpecs[idx.1]'(by rw [terw7BlockSpecs_len]; exact idx.2)

def terw6Spec (idx : Fin 16) : ℕ × ℕ :=
  terw6BlockSpecs[idx.1]'(by rw [terw6BlockSpecs_len]; exact idx.2)

/-- Site pattern `α : Fin 7 → Fin 5` placing `a0` at site `0`, `3` on the last `w` sites, `0` elsewhere. -/
def klPattern (a0 : Fin 5) (w : ℕ) : Fin 7 → Fin 5 :=
  fun s => if s.1 = 0 then a0 else if 7 - w ≤ s.1 then 3 else 0

/-- Site pattern for `idem_w`: `0` on the first `7 - w` sites, `3` on the last `w` sites. -/
def idemPattern (w : ℕ) : Fin 7 → Fin 5 :=
  fun s => if 7 - w ≤ s.1 then 3 else 0

lemma idemPattern_valid (w : ℕ) :
    (∀ s : Fin 7, idemPattern w s ≠ 4) ∧
    (Finset.univ.filter fun s : Fin 7 => idemPattern w s ≠ 0 ∧ idemPattern w s ≠ 3).card ≤ 1 := by
  constructor
  · intro s; unfold idemPattern; split_ifs <;> decide
  · have hz : (Finset.univ.filter fun s : Fin 7 => idemPattern w s ≠ 0 ∧ idemPattern w s ≠ 3) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro s _; unfold idemPattern; split_ifs <;> simp
    rw [hz]; simp

lemma klPattern_valid {a0 : Fin 5} (ha0 : a0 ≠ 4) (w : ℕ) :
    (∀ s : Fin 7, klPattern a0 w s ≠ 4) ∧
    (Finset.univ.filter fun s : Fin 7 => klPattern a0 w s ≠ 0 ∧ klPattern a0 w s ≠ 3).card ≤ 1 := by
  constructor
  · intro s; unfold klPattern; split_ifs; exact ha0; decide; decide
  · have hsub : (Finset.univ.filter fun s : Fin 7 => klPattern a0 w s ≠ 0 ∧ klPattern a0 w s ≠ 3) ⊆ {0} := by
      intro s hs
      have hne := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_singleton]
      by_contra hs0
      have hs1 : s.1 ≠ 0 := fun h => hs0 (Fin.ext h)
      unfold klPattern at hne
      simp only [hs1, ↓reduceIte] at hne
      split_ifs at hne <;> simp at hne
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Integer-cleared `128 * row` for a lifted KL / idempotency equality (`K * swapRow - e_{id}`). -/
def liftedEqRowZ (K : ℕ) (α : Fin 7 → Fin 5) (c : Fin 56) : ℤ :=
  (K : ℤ) * swapRowFast128 α c - if c = toC7 (funCounts α) then 128 else 0

lemma liftedEqRowZ_sound {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (α : Fin 7 → Fin 5)
    (hα4 : ∀ s : Fin 7, α s ≠ 4)
    (hα1 : (Finset.univ.filter fun s : Fin 7 => α s ≠ 0 ∧ α s ≠ 3).card ≤ 1) :
    ∑ c : Fin 56, (liftedEqRowZ K α c : ℝ) * canonMoment7 P c = 0 := by
  have hkl := lifted_kl_equality hP α hα4 hα1
  have h128 : (∑ c : Fin 56, (liftedEqRowZ K α c : ℝ) * canonMoment7 P c) =
      128 * ((K : ℝ) * (∑ c : Fin 56, (swapRowCoeff α c : ℝ) * canonMoment7 P c) -
        canonMoment7 P (toC7 (funCounts α))) := by
    have hsw : ∀ c : Fin 56, (swapRowFast128 α c : ℝ) = 128 * (swapRowCoeff α c : ℝ) := by
      intro c
      have hq := swapRowFast128_eq α c
      have hr : ((swapRowFast128 α c : ℤ) : ℝ) / 128 = (swapRowCoeff α c : ℝ) := by
        exact_mod_cast hq
      linarith
    simp only [liftedEqRowZ, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, hsw]
    have h1 : (∑ c : Fin 56, (K : ℝ) * (128 * (swapRowCoeff α c : ℝ)) * canonMoment7 P c) =
        128 * ((K : ℝ) * ∑ c : Fin 56, (swapRowCoeff α c : ℝ) * canonMoment7 P c) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have h2 : (∑ c : Fin 56, ((if c = toC7 (funCounts α) then (128 : ℤ) else 0 : ℤ) : ℝ) * canonMoment7 P c) =
        128 * canonMoment7 P (toC7 (funCounts α)) := by
      rw [Finset.sum_eq_single (toC7 (funCounts α))]
      · simp
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; ring
  rw [h128, hkl, mul_zero]

/-- Exact integer-cleared `3^{14} * 6^6 * terw7Coeff a k ir jr c` (ZERO division!). -/
def terw7CoeffZ (a k ir jr : ℕ) (c : Fin 56) : ℤ :=
  let i := k + ir
  let j := k + jr
  ∑ t ∈ Finset.range 8,
    if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 7 + t then
      let bv := betaFn (i - a) (j - a) (k - a) (7 - a) (t - a)
      ∑ p ∈ Finset.range (t + 1),
        if (t - p) % 2 = 0 ∧ toC7 (7 - (i + j - t), p, i - t, j - t, t - p) = c then
          let sv := sFn a t p
          let n1 := p
          let n2 := i - t
          let n3 := j - t
          let n4 := t - p
          let sgn4 : ℤ := if (n4 / 2) % 2 = 1 then -1 else 1
          bv * sv * sgn4 * (3 : ℤ) ^ (7 - t) * (3 : ℤ) ^ (7 - (n1 + n2 + n3)) * (6 : ℤ) ^ (6 - n4)
        else 0
    else 0

lemma terw7CoeffZ_eq (a k ir jr : ℕ) (h2k : 2 * k ≤ 7 + a) (hir : k + ir ≤ 7 + a - k)
    (hjr : k + jr ≤ 7 + a - k) (c : Fin 56) :
    (terw7CoeffZ a k ir jr c : ℝ) = ((3 : ℝ) ^ 14 * (6 : ℝ) ^ 6) * (terw7Coeff a k ir jr c : ℝ) := by
  simp only [terw7CoeffZ, terw7Coeff, Int.cast_sum, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht7 : t ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  by_cases hcond : a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 7 + t
  · simp only [hcond, and_self, ↓reduceIte, Int.cast_sum, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpcond : (t - p) % 2 = 0 ∧ toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) = c
    · simp only [hpcond, and_self, ↓reduceIte]
      have hsum_le : p + (k + ir - t) + (k + jr - t) ≤ 7 := by omega
      have hn4_le : t - p ≤ 6 := by omega
      have h3a : (3 : ℝ) ^ (7 - t) * (3 : ℝ) ^ t = (3 : ℝ) ^ 7 := by rw [← pow_add]; congr 1; omega
      have h3b : (3 : ℝ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) *
          (3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) = (3 : ℝ) ^ 7 := by rw [← pow_add]; congr 1; omega
      have h6 : (6 : ℝ) ^ (6 - (t - p)) * (6 : ℝ) ^ (t - p) = (6 : ℝ) ^ 6 := by rw [← pow_add]; congr 1; omega
      have h3_14 : (3 : ℝ) ^ 14 = (3 : ℝ) ^ 7 * (3 : ℝ) ^ 7 := by norm_num
      have hne1 : (3 : ℝ) ^ t ≠ 0 := by positivity
      have hne2 : (3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) * (6 : ℝ) ^ (t - p) ≠ 0 := by positivity
      have hsgn : (Rat.cast (if (t - p) / 2 % 2 = 1 then (-1 : ℚ) else 1) : ℝ) =
          (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) := by
        split_ifs <;> simp
      have hsgnZ : ((if (t - p) / 2 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) =
          (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) := by
        split_ifs <;> simp
      rw [Rat.cast_mul, Rat.cast_div, Rat.cast_div, hsgn]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hsgnZ]
      push_cast
      have hratio : (3 : ℝ) ^ (7 - t) * (3 : ℝ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) *
            (6 : ℝ) ^ (6 - (t - p)) =
          ((3 : ℝ) ^ 14 * (6 : ℝ) ^ 6) /
            ((3 : ℝ) ^ t * ((3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) * (6 : ℝ) ^ (t - p))) := by
        rw [eq_div_iff (mul_ne_zero hne1 hne2)]
        calc (3 : ℝ) ^ (7 - t) * (3 : ℝ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) *
              (6 : ℝ) ^ (6 - (t - p)) *
              ((3 : ℝ) ^ t * ((3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) * (6 : ℝ) ^ (t - p)))
            = ((3 : ℝ) ^ (7 - t) * (3 : ℝ) ^ t) *
              ((3 : ℝ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) *
                (3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t))) *
              ((6 : ℝ) ^ (6 - (t - p)) * (6 : ℝ) ^ (t - p)) := by ring
          _ = (3 : ℝ) ^ 14 * (6 : ℝ) ^ 6 := by rw [h3a, h3b, h6, h3_14]
      calc (betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) : ℝ) * (sFn a t p : ℝ) *
            (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) *
            (3 : ℝ) ^ (7 - t) * (3 : ℝ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) *
            (6 : ℝ) ^ (6 - (t - p))
          = (betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) : ℝ) * (sFn a t p : ℝ) *
            (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) *
            ((3 : ℝ) ^ (7 - t) * (3 : ℝ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) *
              (6 : ℝ) ^ (6 - (t - p))) := by ring
        _ = _ := by rw [hratio]; ring
    · simp only [hpcond, ↓reduceIte, Int.cast_zero, Rat.cast_zero, mul_zero]
  · simp only [hcond, ↓reduceIte, Int.cast_zero, Rat.cast_zero, mul_zero]

/-- Exact integer-cleared `100 * (2 * K) * 3^{12} * 6^6 * terw6Coeff K ((100 + rhoNum)/100) a k ir jr c`
(ZERO division! Works for all `ρ = rhoNum / 100`, covering `0`, `3/100`, `18/100`!). -/
def terw6CoeffZ (K rhoNum a k ir jr : ℕ) (c : Fin 56) : ℤ :=
  let i := k + ir
  let j := k + jr
  let alpha100 : ℤ := 100 + (rhoNum : ℤ)
  ∑ t ∈ Finset.range 7,
    if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 6 + t then
      let bv := betaFn (i - a) (j - a) (k - a) (6 - a) (t - a)
      ∑ p ∈ Finset.range (t + 1),
        if (t - p) % 2 = 0 ∧ toC7 (6 - (i + j - t) + 1, p, i - t, j - t, t - p) = c then
          let sv := sFn a t p
          let m1 := p
          let m2 := i - t
          let m3 := j - t
          let m4 := t - p
          let sgn4 : ℤ := if (m4 / 2) % 2 = 1 then -1 else 1
          let trFacScaled : ℤ :=
            if m2 = 0 ∧ m3 = 0 ∧ m4 = 0 then alpha100 * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))
          8 * trFacScaled * bv * sv * sgn4 *
            (3 : ℤ) ^ (6 - t) * (3 : ℤ) ^ (6 - (m1 + m2 + m3)) * (6 : ℤ) ^ (6 - m4)
        else 0
    else 0

lemma terw6CoeffZ_eq {K : ℕ} (hK : K ≠ 0) (rhoNum a k ir jr : ℕ) (c : Fin 56) :
    (terw6CoeffZ K rhoNum a k ir jr c : ℝ) =
      (200 * (K : ℝ) * (3 : ℝ) ^ 12 * (6 : ℝ) ^ 6) *
        (terw6Coeff K (1 + (rhoNum : ℚ) / 100) a k ir jr c : ℝ) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  simp only [terw6CoeffZ, terw6Coeff, Int.cast_sum, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht6 : t ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  by_cases hcond : a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 6 + t
  · simp only [hcond, and_self, ↓reduceIte, Int.cast_sum, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpcond : (t - p) % 2 = 0 ∧ toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p) = c
    · simp only [hpcond, and_self, ↓reduceIte]
      have hsum_le : p + (k + ir - t) + (k + jr - t) ≤ 6 := by omega
      have hm4_le : t - p ≤ 6 := by omega
      have h3a : (3 : ℝ) ^ (6 - t) * (3 : ℝ) ^ t = (3 : ℝ) ^ 6 := by rw [← pow_add]; congr 1; omega
      have h3b : (3 : ℝ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) *
          (3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) = (3 : ℝ) ^ 6 := by rw [← pow_add]; congr 1; omega
      have h6 : (6 : ℝ) ^ (6 - (t - p)) * (6 : ℝ) ^ (t - p) = (6 : ℝ) ^ 6 := by rw [← pow_add]; congr 1; omega
      have h3_12 : (3 : ℝ) ^ 12 = (3 : ℝ) ^ 6 * (3 : ℝ) ^ 6 := by norm_num
      have hne1 : (3 : ℝ) ^ t ≠ 0 := by positivity
      have hne2 : (3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) * (6 : ℝ) ^ (t - p) ≠ 0 := by positivity
      have hsgn : (Rat.cast (if (t - p) / 2 % 2 = 1 then (-1 : ℚ) else 1) : ℝ) =
          (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) := by
        split_ifs <;> simp
      have hsgnZ : ((if (t - p) / 2 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) =
          (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) := by
        split_ifs <;> simp
      have hcast_tr : (Rat.cast (if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
          (1 + (rhoNum : ℚ) / 100) * 64 / (2 * (K : ℚ)) - 1 else -1) : ℝ) =
          if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
            (1 + (rhoNum : ℝ) / 100) * 64 / (2 * (K : ℝ)) - 1 else -1 := by
        split_ifs <;> simp
      have hcast_trZ : ((if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
          (100 + (rhoNum : ℤ)) * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ)) : ℤ) : ℝ) =
          if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
            (100 + (rhoNum : ℝ)) * 64 - 200 * (K : ℝ) else -(200 * (K : ℝ)) := by
        split_ifs <;> push_cast <;> ring
      have htr' : 200 * (K : ℝ) *
          (if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
            (1 + (rhoNum : ℝ) / 100) * 64 / (2 * (K : ℝ)) - 1 else -1) =
          if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
            (100 + (rhoNum : ℝ)) * 64 - 200 * (K : ℝ) else -(200 * (K : ℝ)) := by
        split_ifs
        · field_simp [hKne]; ring
        · ring
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_div, hsgn, hcast_tr]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hsgnZ, hcast_trZ]
      push_cast
      have hratio : (3 : ℝ) ^ (6 - t) * (3 : ℝ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) *
            (6 : ℝ) ^ (6 - (t - p)) =
          ((3 : ℝ) ^ 12 * (6 : ℝ) ^ 6) /
            ((3 : ℝ) ^ t * ((3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) * (6 : ℝ) ^ (t - p))) := by
        rw [eq_div_iff (mul_ne_zero hne1 hne2)]
        calc (3 : ℝ) ^ (6 - t) * (3 : ℝ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) *
              (6 : ℝ) ^ (6 - (t - p)) *
              ((3 : ℝ) ^ t * ((3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t)) * (6 : ℝ) ^ (t - p)))
            = ((3 : ℝ) ^ (6 - t) * (3 : ℝ) ^ t) *
              ((3 : ℝ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) *
                (3 : ℝ) ^ (p + (k + ir - t) + (k + jr - t))) *
              ((6 : ℝ) ^ (6 - (t - p)) * (6 : ℝ) ^ (t - p)) := by ring
          _ = (3 : ℝ) ^ 12 * (6 : ℝ) ^ 6 := by rw [h3a, h3b, h6, h3_12]
      calc 8 * (if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
              (100 + (rhoNum : ℝ)) * 64 - 200 * (K : ℝ) else -(200 * (K : ℝ))) *
            (betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) : ℝ) * (sFn a t p : ℝ) *
            (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) *
            (3 : ℝ) ^ (6 - t) * (3 : ℝ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) *
            (6 : ℝ) ^ (6 - (t - p))
          = 8 * (200 * (K : ℝ) * (if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
              (1 + (rhoNum : ℝ) / 100) * 64 / (2 * (K : ℝ)) - 1 else -1)) *
            (betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) : ℝ) * (sFn a t p : ℝ) *
            (if (t - p) / 2 % 2 = 1 then (-1 : ℝ) else 1) *
            ((3 : ℝ) ^ (6 - t) * (3 : ℝ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) *
              (6 : ℝ) ^ (6 - (t - p))) := by rw [htr']; ring
        _ = _ := by rw [hratio]; ring
    · simp only [hpcond, ↓reduceIte, Int.cast_zero, Rat.cast_zero, mul_zero]
  · simp only [hcond, ↓reduceIte, Int.cast_zero, Rat.cast_zero, mul_zero]

/-- Exact integer-cleared inequalities scaled by `S_ineq = 128 * 7 * K^3 * 10000` (ZERO division!). -/
def a7RowZ (K w : ℕ) (c : Fin 56) : ℤ :=
  if c = toC7 (7 - w, 0, 0, w, 0) then (Nat.choose 7 w : ℤ) * (K : ℤ) ^ 2 * (128 * 7 * 10000) else 0

lemma a7RowZ_sound {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) {w : ℕ} (hw : w ≤ 7) :
    ∑ c : Fin 56, (a7RowZ K w c : ℝ) * canonMoment7 P c =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) * weightA P w := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [weightA_eq_canonMoment7 hP hK hw]
  unfold a7RowZ
  rw [Finset.sum_eq_single (toC7 (7 - w, 0, 0, w, 0))]
  · simp only [↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    field_simp [hKne]
  · intro c _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `S_ineq * S7_j` in pure `ℤ`. -/
def s7RowZ (K j : ℕ) (c : Fin 56) : ℤ :=
  ∑ i ∈ Finset.range 8,
    (-1 : ℤ) ^ i * krawtchouk j i 7 *
      (if c = toC7 (7 - i, 0, 0, i, 0) then (Nat.choose 7 i : ℤ) * (K : ℤ) ^ 2 * (7 * 10000) else 0)

lemma s7RowZ_sound {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) (j : ℕ) :
    ∑ c : Fin 56, (s7RowZ K j c : ℝ) * canonMoment7 P c =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) * weightS P j := by
  simp only [s7RowZ, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm, weightS, ← mul_assoc]
  have hc : (128 * 7 * (K : ℝ) ^ 3 * 10000) * ((2 : ℝ) ^ 7)⁻¹ = 7 * (K : ℝ) ^ 3 * 10000 := by ring
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi7 : i ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hwa := a7RowZ_sound hP hK hi7
  have h1 : (∑ c : Fin 56,
        (((-1 : ℤ) ^ i * krawtchouk j i 7 *
          (if c = toC7 (7 - i, 0, 0, i, 0) then (Nat.choose 7 i : ℤ) * (K : ℤ) ^ 2 * (7 * 10000) else 0) : ℤ) : ℝ) *
        canonMoment7 P c) =
      ((-1 : ℝ) ^ i * (krawtchouk j i 7 : ℝ)) *
        ((128 : ℝ)⁻¹ * ∑ c : Fin 56, (a7RowZ K i c : ℝ) * canonMoment7 P c) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold a7RowZ
    split_ifs <;> push_cast <;> ring
  rw [h1, hwa]; ring

/-- `S_ineq * (K * B7_j - A7_j)` in pure `ℤ`. -/
def kba7RowZ (K j : ℕ) (c : Fin 56) : ℤ :=
  (K : ℤ) * (∑ i ∈ Finset.range 8,
    krawtchouk j i 7 *
      (if c = toC7 (7 - i, 0, 0, i, 0) then (Nat.choose 7 i : ℤ) * (K : ℤ) ^ 2 * (7 * 10000) else 0)) -
    a7RowZ K j c

lemma kba7RowZ_sound {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) {j : ℕ} (hj : j ≤ 7) :
    ∑ c : Fin 56, (kba7RowZ K j c : ℝ) * canonMoment7 P c =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) * ((K : ℝ) * weightB P j - weightA P j) := by
  simp only [kba7RowZ, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
    sub_mul, Finset.sum_sub_distrib, a7RowZ_sound hP hK hj]
  have hB : (∑ c : Fin 56, (K : ℝ) *
        (∑ i ∈ Finset.range 8, (krawtchouk j i 7 : ℝ) *
          ((if c = toC7 (7 - i, 0, 0, i, 0) then (Nat.choose 7 i : ℤ) * (K : ℤ) ^ 2 * (7 * 10000) else 0 : ℤ) : ℝ)) *
        canonMoment7 P c) =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) * ((K : ℝ) * weightB P j) := by
    have hpull : (∑ c : Fin 56, (K : ℝ) *
          (∑ i ∈ Finset.range 8, (krawtchouk j i 7 : ℝ) *
            ((if c = toC7 (7 - i, 0, 0, i, 0) then (Nat.choose 7 i : ℤ) * (K : ℤ) ^ 2 * (7 * 10000) else 0 : ℤ) : ℝ)) *
          canonMoment7 P c) =
        (K : ℝ) * ∑ i ∈ Finset.range 8, (krawtchouk j i 7 : ℝ) *
          ((128 : ℝ)⁻¹ * ∑ c : Fin 56, (a7RowZ K i c : ℝ) * canonMoment7 P c) := by
      rw [Finset.mul_sum]
      trans ∑ c : Fin 56, ∑ i ∈ Finset.range 8, (K : ℝ) * (krawtchouk j i 7 : ℝ) *
          ((128 : ℝ)⁻¹ * ((a7RowZ K i c : ℝ) * canonMoment7 P c))
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold a7RowZ; split_ifs <;> push_cast <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
    rw [hpull, weightB]
    have hc : (128 * 7 * (K : ℝ) ^ 3 * 10000) * ((K : ℝ) * (((2 : ℝ) ^ 7)⁻¹ *
        ∑ i ∈ Finset.range 8, (krawtchouk j i 7 : ℝ) * weightA P i)) =
        (K : ℝ) * ∑ i ∈ Finset.range 8, (krawtchouk j i 7 : ℝ) *
          (7 * (K : ℝ) ^ 3 * 10000 * weightA P i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hc]
    apply congr_arg ((K : ℝ) * ·)
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [a7RowZ_sound hP hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    ring
  rw [hB]; ring

/-- `S_ineq * AR_i` (`i = 0..6`, for `α = (100 + rhoNum)/100`) in pure `ℤ`, divided by 64 (`S_ineq / 64 = 2 * 7 * K^3 * 10000`). -/
def ar6Div64RowZ (K rhoNum i : ℕ) (c : Fin 56) : ℤ :=
  if i = 0 then
    let trR100 : ℤ := 64 * (100 + (rhoNum : ℤ)) - 200 * (K : ℤ)
    if c = toC7 (7, 0, 0, 0, 0) then 2 * 7 * trR100 * trR100 else 0
  else
    if c = toC7 (7 - i, 0, 0, i, 0) then
      8 * ((7 - i : ℕ) : ℤ) * (Nat.choose 7 i : ℤ) * (K : ℤ) ^ 2 * 10000
    else 0

def b6rRowZ (K rhoNum j : ℕ) (c : Fin 56) : ℤ :=
  ∑ i ∈ Finset.range 7, krawtchouk j i 6 * ar6Div64RowZ K rhoNum i c

def s6rRowZ (K rhoNum j : ℕ) (c : Fin 56) : ℤ :=
  ∑ i ∈ Finset.range 7, (-1 : ℤ) ^ i * krawtchouk j i 6 * ar6Div64RowZ K rhoNum i c

lemma ar6Div64RowZ_sound {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) (rhoNum : ℕ) {i : ℕ} (hi : i ≤ 6) :
    ∑ c : Fin 56, (ar6Div64RowZ K rhoNum i c : ℝ) * canonMoment7 P c =
      (2 * 7 * (K : ℝ) ^ 3 * 10000) *
        ((7 : ℝ)⁻¹ * ∑ q : Fin 7, weightA (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) i) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  by_cases hi0 : i = 0
  · subst hi0
    unfold ar6Div64RowZ
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (toC7 (7, 0, 0, 0, 0))]
    · simp only [↓reduceIte, canonMoment7_trace_K3 hP]
      have hterm : ∀ q : Fin 7,
          weightA (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) 0 =
            ((1 + (rhoNum : ℝ) / 100) * (2 : ℝ) ^ 6 - 2 * (K : ℝ)) ^ 2 :=
        fun q => weightA_scaledComplement_zero hP q (1 + (rhoNum : ℝ) / 100)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · intro c _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hw1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hi7 : i ≤ 7 := by omega
    unfold ar6Div64RowZ
    simp only [hi0, ↓reduceIte]
    rw [Finset.sum_eq_single (toC7 (7 - i, 0, 0, i, 0))]
    · simp only [↓reduceIte]
      rw [sum_weightA_scaledComplement P (1 + (rhoNum : ℝ) / 100) hw1,
        weightA_eq_canonMoment7 hP hK hi7]
      push_cast
      field_simp [hKne]
      ring
    · intro c _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma b6rRowZ_nonneg {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) (rhoNum : ℕ)
    (hr : ∀ q : Fin 7, blochNormSq P K q ≤ ((rhoNum : ℝ) / 100) ^ 2) (j : ℕ) :
    0 ≤ ∑ c : Fin 56, (b6rRowZ K rhoNum j c : ℝ) * canonMoment7 P c := by
  have hsum : (∑ c : Fin 56, (b6rRowZ K rhoNum j c : ℝ) * canonMoment7 P c) =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) *
        ((7 : ℝ)⁻¹ * ∑ q : Fin 7, weightB (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) j) := by
    simp only [b6rRowZ, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ i ∈ Finset.range 7, (krawtchouk j i 6 : ℝ) *
        ∑ c : Fin 56, (ar6Div64RowZ K rhoNum i c : ℝ) * canonMoment7 P c
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    · simp_rw [weightB, ← Finset.mul_sum]
      have hcomm : (∑ q : Fin 7, ∑ i ∈ Finset.range 7,
            (krawtchouk j i 6 : ℝ) * weightA (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) i) =
          ∑ i ∈ Finset.range 7, (krawtchouk j i 6 : ℝ) *
            ∑ q : Fin 7, weightA (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum Finset.univ _ _).symm
      rw [hcomm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ar6Div64RowZ_sound hP hK rhoNum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      ring
  rw [hsum]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => ?_))
  exact weightB_nonneg (scaledComplement_posSemidef hP hK q (by positivity) (hr q)) j

lemma s6rRowZ_nonneg {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) (rhoNum : ℕ)
    (hr : ∀ q : Fin 7, blochNormSq P K q ≤ ((rhoNum : ℝ) / 100) ^ 2) (j : ℕ) :
    0 ≤ ∑ c : Fin 56, (s6rRowZ K rhoNum j c : ℝ) * canonMoment7 P c := by
  have hsum : (∑ c : Fin 56, (s6rRowZ K rhoNum j c : ℝ) * canonMoment7 P c) =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) *
        ((7 : ℝ)⁻¹ * ∑ q : Fin 7, weightS (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) j) := by
    simp only [s6rRowZ, Int.cast_sum, Int.cast_mul, Int.cast_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ i ∈ Finset.range 7, ((-1 : ℝ) ^ i * (krawtchouk j i 6 : ℝ)) *
        ∑ c : Fin 56, (ar6Div64RowZ K rhoNum i c : ℝ) * canonMoment7 P c
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    · simp_rw [weightS, ← Finset.mul_sum]
      have hcomm : (∑ q : Fin 7, ∑ i ∈ Finset.range 7,
            (-1 : ℝ) ^ i * (krawtchouk j i 6 : ℝ) *
              weightA (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) i) =
          ∑ i ∈ Finset.range 7, ((-1 : ℝ) ^ i * (krawtchouk j i 6 : ℝ)) *
            ∑ q : Fin 7, weightA (((1 + (rhoNum : ℝ) / 100 : ℝ) : ℂ) • 1 - scaledPartialTrace q P) i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum Finset.univ _ _).symm
      rw [hcomm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ar6Div64RowZ_sound hP hK rhoNum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      ring
  rw [hsum]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => ?_))
  exact weightS_nonneg (scaledComplement_posSemidef hP hK q (by positivity) (hr q)) j

/-- `S_ineq * A1_lo` (`A7_1 - (rhoLo^2 / K) * x[c0]`) in pure `ℤ`, where `rhoLo = rhoLoNum / 100`. -/
def a1LoRowZ (K rhoLoNum : ℕ) (c : Fin 56) : ℤ :=
  a7RowZ K 1 c -
    if c = toC7 (7, 0, 0, 0, 0) then 128 * 7 * (K : ℤ) ^ 2 * (rhoLoNum : ℤ) ^ 2 else 0

lemma a1LoRowZ_nonneg {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) (rhoLoNum : ℕ)
    (hlo : ∃ j : Fin 7, ((rhoLoNum : ℝ) / 100) ^ 2 ≤ blochNormSq P K j) :
    0 ≤ ∑ c : Fin 56, (a1LoRowZ K rhoLoNum c : ℝ) * canonMoment7 P c := by
  obtain ⟨j0, hj0⟩ := hlo
  have hsum : ∑ c : Fin 56, (a1LoRowZ K rhoLoNum c : ℝ) * canonMoment7 P c =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) * (weightA P 1 - (K : ℝ) ^ 2 * ((rhoLoNum : ℝ) / 100) ^ 2) := by
    simp only [a1LoRowZ, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
      a7RowZ_sound hP hK (w := 1) (by decide)]
    have h2 : (∑ c : Fin 56,
        ((if c = toC7 (7, 0, 0, 0, 0) then 128 * 7 * (K : ℤ) ^ 2 * (rhoLoNum : ℤ) ^ 2 else 0 : ℤ) : ℝ) *
        canonMoment7 P c) =
        (128 * 7 * (K : ℝ) ^ 3 * 10000) * ((K : ℝ) ^ 2 * ((rhoLoNum : ℝ) / 100) ^ 2) := by
      rw [Finset.sum_eq_single (toC7 (7, 0, 0, 0, 0))]
      · simp only [↓reduceIte, canonMoment7_trace_K3 hP]; push_cast; ring
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2]; ring
  rw [hsum, weightA_one_eq_sum_bloch P hK]
  refine mul_nonneg (by positivity) ?_
  have hnn : ∀ j : Fin 7, 0 ≤ blochNormSq P K j := fun j =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : blochNormSq P K j0 ≤ ∑ j : Fin 7, blochNormSq P K j :=
    Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j0)
  have hKsq : (0 : ℝ) ≤ (K : ℝ) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (le_trans hj0 hle) hKsq
  linarith

/-- `S_ineq * A1_hi` (`(7 * rhoHi^2 / K) * x[c0] - A7_1`) in pure `ℤ`, where `rhoHi = rhoHiNum / 100`. -/
def a1HiRowZ (K rhoHiNum : ℕ) (c : Fin 56) : ℤ :=
  (if c = toC7 (7, 0, 0, 0, 0) then 128 * 7 * 7 * (K : ℤ) ^ 2 * (rhoHiNum : ℤ) ^ 2 else 0) -
    a7RowZ K 1 c

lemma a1HiRowZ_nonneg {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) (rhoHiNum : ℕ)
    (hhi : ∀ j : Fin 7, blochNormSq P K j ≤ ((rhoHiNum : ℝ) / 100) ^ 2) :
    0 ≤ ∑ c : Fin 56, (a1HiRowZ K rhoHiNum c : ℝ) * canonMoment7 P c := by
  have hsum : ∑ c : Fin 56, (a1HiRowZ K rhoHiNum c : ℝ) * canonMoment7 P c =
      (128 * 7 * (K : ℝ) ^ 3 * 10000) * (7 * (K : ℝ) ^ 2 * ((rhoHiNum : ℝ) / 100) ^ 2 - weightA P 1) := by
    simp only [a1HiRowZ, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
      a7RowZ_sound hP hK (w := 1) (by decide)]
    have h1 : (∑ c : Fin 56,
        ((if c = toC7 (7, 0, 0, 0, 0) then 128 * 7 * 7 * (K : ℤ) ^ 2 * (rhoHiNum : ℤ) ^ 2 else 0 : ℤ) : ℝ) *
        canonMoment7 P c) =
        (128 * 7 * (K : ℝ) ^ 3 * 10000) * (7 * (K : ℝ) ^ 2 * ((rhoHiNum : ℝ) / 100) ^ 2) := by
      rw [Finset.sum_eq_single (toC7 (7, 0, 0, 0, 0))]
      · simp only [↓reduceIte, canonMoment7_trace_K3 hP]; push_cast; ring
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]; ring
  rw [hsum, weightA_one_eq_sum_bloch P hK]
  refine mul_nonneg (by positivity) ?_
  have hle : ∑ j : Fin 7, blochNormSq P K j ≤ 7 * ((rhoHiNum : ℝ) / 100) ^ 2 := by
    calc ∑ j : Fin 7, blochNormSq P K j
        ≤ ∑ _j : Fin 7, ((rhoHiNum : ℝ) / 100) ^ 2 := Finset.sum_le_sum fun j _ => hhi j
      _ = 7 * ((rhoHiNum : ℝ) / 100) ^ 2 := by simp
  have hKsq : (0 : ℝ) ≤ (K : ℝ) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hle hKsq
  linarith

/-! ### Part 3: Pure-`ℤ` Dyadic `LDLᵀ` + Diagonally-Dominant Remainder PSD Checker & Soundness -/

/-- A single integer-scaled PSD dual block witness `(Z, L, D)` with scale `Q3 > 0`:
proves `Z` is PSD via `Q3 * Z = L * diag(D) * Lᵀ + E` with `D > 0` and `E` symmetric diagonally dominant! -/
structure IntPsdBlock (sz : ℕ) where
  Z : Fin sz → Fin sz → ℤ
  L : Fin sz → Fin sz → ℤ
  D : Fin sz → ℤ

/-- Check that `b : IntPsdBlock sz` has `D > 0` and symmetric diagonally dominant remainder
`E = Q3 * Z - L * diag(D) * Lᵀ`. -/
def checkIntPsdBlock {sz : ℕ} (Q3 : ℤ) (b : IntPsdBlock sz) : Bool :=
  (0 < Q3) &&
  (List.finRange sz).all (fun r => 0 < b.D r) &&
  (List.finRange sz).all (fun i =>
    let Eij (j : Fin sz) : ℤ :=
      Q3 * b.Z i j - (List.finRange sz).foldl (fun acc r => acc + b.L i r * b.D r * b.L j r) 0
    let Eji (j : Fin sz) : ℤ :=
      Q3 * b.Z j i - (List.finRange sz).foldl (fun acc r => acc + b.L j r * b.D r * b.L i r) 0
    let offSum : ℤ :=
      (List.finRange sz).foldl (fun acc j => if j == i then acc else acc + Int.natAbs (Eij j)) 0
    (List.finRange sz).all (fun j => Eij j == Eji j) &&
    (offSum ≤ Eij i))

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma finRange_sum_eq {sz : ℕ} (f : Fin sz → ℤ) :
    ((List.finRange sz).map f).sum = ∑ i : Fin sz, f i := by
  exact (Fin.sum_univ_def f).symm

/-- **Key Soundness Lemma for Diagonally Dominant Remainder**:
If `checkIntPsdBlock Q3 b = true` and `M : Fin sz → Fin sz → ℝ` is symmetric PSD
(`∀ v, 0 ≤ ∑ i, ∑ j, v i * M i j * v j`), then **`0 ≤ ∑ i, ∑ j, (b.Z i j : ℝ) * M i j`**! -/
theorem trace_intPsdBlock_nonneg {sz : ℕ} {Q3 : ℤ} {b : IntPsdBlock sz}
    (hchk : checkIntPsdBlock Q3 b = true)
    {M : Fin sz → Fin sz → ℝ}
    (hM_psd : ∀ v : Fin sz → ℝ, 0 ≤ ∑ i : Fin sz, ∑ j : Fin sz, v i * M i j * v j) :
    0 ≤ ∑ i : Fin sz, ∑ j : Fin sz, (b.Z i j : ℝ) * M i j := by
  unfold checkIntPsdBlock at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hQ3, hDpos⟩, hrows⟩
  let E : Fin sz → Fin sz → ℤ := fun i j =>
    Q3 * b.Z i j - ∑ r : Fin sz, b.L i r * b.D r * b.L j r
  have hE_eq : ∀ i j : Fin sz,
      Q3 * b.Z i j - (List.finRange sz).foldl (fun acc r => acc + b.L i r * b.D r * b.L j r) 0 = E i j := by
    intro i j
    rw [foldl_add_eq_sum, zero_add, finRange_sum_eq]
  have hE_symm : ∀ i j : Fin sz, E i j = E j i := by
    intro i j
    have hi := (hrows i (List.mem_finRange i)).1 j (List.mem_finRange j)
    have h1 := beq_iff_eq.mp hi
    simpa only [hE_eq] using h1
  have hE_dd : ∀ i : Fin sz,
      (∑ j : Fin sz, if j = i then (0 : ℤ) else (Int.natAbs (E i j) : ℤ)) ≤ E i i := by
    intro i
    have hi := (hrows i (List.mem_finRange i)).2
    have hfold : (List.finRange sz).foldl
        (fun acc j => if j == i then acc else acc + (Int.natAbs (E i j) : ℤ)) 0 =
        ∑ j : Fin sz, if j = i then (0 : ℤ) else (Int.natAbs (E i j) : ℤ) := by
      have h1 : ∀ (l : List (Fin sz)) (init : ℤ),
          l.foldl (fun acc j => if j == i then acc else acc + (Int.natAbs (E i j) : ℤ)) init =
          l.foldl (fun acc j => acc + (if j = i then (0 : ℤ) else (Int.natAbs (E i j) : ℤ))) init := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons hd tl ih =>
            intro init
            simp only [List.foldl_cons]
            by_cases h : hd = i
            · simp only [h, beq_self_eq_true, ↓reduceIte, add_zero]; exact ih init
            · have hbeq : (hd == i) = false := beq_false_of_ne h
              simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte]; exact ih _
      rw [h1, foldl_add_eq_sum, zero_add, finRange_sum_eq]
    simpa only [hE_eq, hfold] using hi
  -- Step 1: `Q3 * ∑ i, ∑ j, Z i j * M i j = ∑ r, D r * (L_rᵀ M L_r) + ∑ i, ∑ j, E i j * M i j`
  have hdecomp : (Q3 : ℝ) * (∑ i : Fin sz, ∑ j : Fin sz, (b.Z i j : ℝ) * M i j) =
      (∑ r : Fin sz, (b.D r : ℝ) * ∑ i : Fin sz, ∑ j : Fin sz, (b.L i r : ℝ) * M i j * (b.L j r : ℝ)) +
      (∑ i : Fin sz, ∑ j : Fin sz, (E i j : ℝ) * M i j) := by
    have hZ : ∀ i j : Fin sz,
        (Q3 : ℝ) * (b.Z i j : ℝ) =
          (∑ r : Fin sz, (b.D r : ℝ) * (b.L i r : ℝ) * (b.L j r : ℝ)) + (E i j : ℝ) := by
      intro i j
      have h : ((Q3 * b.Z i j : ℤ) : ℝ) =
          (((∑ r : Fin sz, b.L i r * b.D r * b.L j r) + E i j : ℤ) : ℝ) := by
        congr 1; simp only [E]; ring
      push_cast at h
      rw [h]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    trans ∑ i : Fin sz, ∑ j : Fin sz, ((Q3 : ℝ) * (b.Z i j : ℝ)) * M i j
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp_rw [hZ, add_mul, Finset.sum_add_distrib]
      congr 1
      trans ∑ i : Fin sz, ∑ j : Fin sz, ∑ r : Fin sz,
          (b.D r : ℝ) * ((b.L i r : ℝ) * M i j * (b.L j r : ℝ))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      · rw [sum_comm3]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum Finset.univ _ _).symm
  -- Step 2: `∑ r, D r * (L_rᵀ M L_r) ≥ 0`
  have hLD_nonneg : 0 ≤ ∑ r : Fin sz, (b.D r : ℝ) *
      ∑ i : Fin sz, ∑ j : Fin sz, (b.L i r : ℝ) * M i j * (b.L j r : ℝ) := by
    refine Finset.sum_nonneg fun r _ => mul_nonneg ?_ (hM_psd fun i => (b.L i r : ℝ))
    have hDp : 0 < b.D r := hDpos r (List.mem_finRange r)
    exact_mod_cast le_of_lt hDp
  -- Step 3: `∑ i, ∑ j, E i j * M i j ≥ 0` by diagonally dominant sum-of-rank-1 decomposition!
  -- Specifically:
  --   2 * ∑_{i, j} E i j * M i j
  --   = 2 * ∑_i (E i i - ∑_{j ≠ i} |E i j|) * (e_iᵀ M e_i)
  --     + ∑_i ∑_{j ≠ i} |E i j| * ((e_i + sgn(E i j) e_j)ᵀ M (e_i + sgn(E i j) e_j)) ≥ 0!!
  have hE_nonneg : 0 ≤ ∑ i : Fin sz, ∑ j : Fin sz, (E i j : ℝ) * M i j := by
    have hdiag_psd : ∀ i : Fin sz, 0 ≤ M i i := by
      intro i
      have h := hM_psd (fun k => if k = i then 1 else 0)
      simpa using h
    have hpair_psd : ∀ (i j : Fin sz) (s : ℝ), s ^ 2 = 1 →
        0 ≤ M i i + s * M i j + s * M j i + M j j := by
      intro i j s hs
      by_cases hij : i = j
      · subst hij
        have h := hM_psd (fun k => if k = i then (1 + s) else 0)
        have h1 : (∑ a : Fin sz, ∑ b : Fin sz,
            (if a = i then 1 + s else 0) * M a b * (if b = i then 1 + s else 0)) =
            (1 + s) ^ 2 * M i i := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp; ring
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1] at h
        have h2 : (1 + s) ^ 2 * M i i = M i i + s * M i i + s * M i i + M i i := by
          linear_combination M i i * hs
        linarith
      · have h := hM_psd (fun k => (if k = i then (1 : ℝ) else 0) + (if k = j then s else 0))
        have h1 : (∑ a : Fin sz, ∑ b : Fin sz,
            ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * M a b *
            ((if b = i then (1 : ℝ) else 0) + (if b = j then s else 0))) =
            M i i + s * M i j + s * M j i + s ^ 2 * M j j := by
          have hexp : ∀ a b : Fin sz,
              ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * M a b *
              ((if b = i then (1 : ℝ) else 0) + (if b = j then s else 0)) =
              (if a = i ∧ b = i then M i i else 0) +
              (if a = i ∧ b = j then s * M i j else 0) +
              (if a = j ∧ b = i then s * M j i else 0) +
              (if a = j ∧ b = j then s ^ 2 * M j j else 0) := by
            intro a b
            by_cases hai : a = i
            · subst hai
              by_cases hbi : b = a
              · subst hbi; simp [hij]
              · by_cases hbj : b = j
                · subst hbj; simp [hij, Ne.symm hij]; ring
                · simp [hbi, hbj, hij]
            · by_cases haj : a = j
              · subst haj
                by_cases hbi : b = i
                · subst hbi; simp [hij, Ne.symm hij]
                · by_cases hbj : b = a
                  · subst hbj; simp [Ne.symm hij]; ring
                  · simp [hbi, hbj, Ne.symm hij]
              · simp [hai, haj]
          simp_rw [hexp, Finset.sum_add_distrib]
          have hpick : ∀ (p q : Fin sz) (val : ℝ),
              (∑ a : Fin sz, ∑ b : Fin sz, if a = p ∧ b = q then val else 0) = val := by
            intro p q val
            rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single q]
              · simp
              · intro b _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hpick i i, hpick i j, hpick j i, hpick j j]
        rw [h1, hs, one_mul] at h
        exact h
    let sgn : Fin sz → Fin sz → ℝ := fun i j => if 0 ≤ E i j then 1 else -1
    have hsgn_sq : ∀ i j : Fin sz, (sgn i j) ^ 2 = 1 := fun i j => by
      unfold sgn; split_ifs <;> norm_num
    have hsgn_mul : ∀ i j : Fin sz, ((Int.natAbs (E i j) : ℤ) : ℝ) * sgn i j = (E i j : ℝ) := by
      intro i j
      unfold sgn
      split_ifs with h
      · have : (Int.natAbs (E i j) : ℤ) = E i j := Int.natAbs_of_nonneg h
        rw [this]; ring
      · have hneg : E i j ≤ 0 := by omega
        have : (Int.natAbs (E i j) : ℤ) = -E i j := Int.ofNat_natAbs_of_nonpos hneg
        rw [this]; push_cast; ring
    have hsgn_symm : ∀ i j : Fin sz, sgn i j = sgn j i := fun i j => by
      simp only [sgn, hE_symm i j]
    have habs_symm : ∀ i j : Fin sz, ((Int.natAbs (E i j) : ℤ) : ℝ) = ((Int.natAbs (E j i) : ℤ) : ℝ) :=
      fun i j => by rw [hE_symm i j]
    have h2E : 2 * (∑ i : Fin sz, ∑ j : Fin sz, (E i j : ℝ) * M i j) =
        2 * (∑ i : Fin sz,
          ((E i i : ℝ) - ∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E i j) : ℤ) : ℝ)) * M i i) +
        ∑ i : Fin sz, ∑ j : Fin sz,
          if j = i then (0 : ℝ) else
            ((Int.natAbs (E i j) : ℤ) : ℝ) * (M i i + sgn i j * M i j + sgn i j * M j i + M j j) := by
      -- Split LHS into diagonal (`j = i`) and off-diagonal (`j ≠ i`)
      have hsplit : (∑ i : Fin sz, ∑ j : Fin sz, (E i j : ℝ) * M i j) =
          (∑ i : Fin sz, (E i i : ℝ) * M i i) +
          (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else (E i j : ℝ) * M i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (∑ j : Fin sz, (E i j : ℝ) * M i j) =
            (∑ j : Fin sz, if j = i then (E i j : ℝ) * M i j else 0) +
            (∑ j : Fin sz, if j = i then 0 else (E i j : ℝ) * M i j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1]; congr 1; simp
      -- Expand the off-diagonal sum on RHS into 4 parts and use symmetry in `(i, j)`!
      have hoff : (∑ i : Fin sz, ∑ j : Fin sz,
            if j = i then (0 : ℝ) else
              ((Int.natAbs (E i j) : ℤ) : ℝ) * (M i i + sgn i j * M i j + sgn i j * M j i + M j j)) =
          (∑ i : Fin sz, (∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E i j) : ℤ) : ℝ)) * M i i) +
          (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else (E i j : ℝ) * M i j) +
          (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else (E i j : ℝ) * M i j) +
          (∑ i : Fin sz, (∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E i j) : ℤ) : ℝ)) * M i i) := by
        have hterm : ∀ i j : Fin sz,
            (if j = i then (0 : ℝ) else
              ((Int.natAbs (E i j) : ℤ) : ℝ) * (M i i + sgn i j * M i j + sgn i j * M j i + M j j)) =
            (if j = i then 0 else ((Int.natAbs (E i j) : ℤ) : ℝ) * M i i) +
            (if j = i then 0 else (E i j : ℝ) * M i j) +
            (if j = i then 0 else (E j i : ℝ) * M j i) +
            (if j = i then 0 else ((Int.natAbs (E j i) : ℤ) : ℝ) * M j j) := by
          intro i j
          by_cases hji : j = i
          · simp [hji]
          · simp only [hji, ↓reduceIte]
            have h1 := hsgn_mul i j
            have h2 : ((Int.natAbs (E i j) : ℤ) : ℝ) * sgn i j = (E j i : ℝ) := by
              rw [h1, hE_symm i j]
            rw [← habs_symm i j]
            linear_combination M i j * h1 + M j i * h2
        simp_rw [hterm, Finset.sum_add_distrib]
        have hMii : (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E i j) : ℤ) : ℝ) * M i i) =
            ∑ i : Fin sz, (∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E i j) : ℤ) : ℝ)) * M i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have hMji : (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else (E j i : ℝ) * M j i) =
            ∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else (E i j : ℝ) * M i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          by_cases h : j = i
          · subst h; simp
          · have h' : i ≠ j := Ne.symm h; simp [h, h']
        have hMjj : (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E j i) : ℤ) : ℝ) * M j j) =
            ∑ i : Fin sz, (∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E i j) : ℤ) : ℝ)) * M i i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : j = i
          · subst h; simp
          · have h' : i ≠ j := Ne.symm h; simp [h, h']
        rw [hMii, hMji, hMjj]
      rw [hsplit, hoff]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have h2_nonneg : 0 ≤ 2 * (∑ i : Fin sz, ∑ j : Fin sz, (E i j : ℝ) * M i j) := by
      rw [h2E]
      refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hdiag_psd i)))
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      · have hdd := hE_dd i
        have hddR : ((∑ j : Fin sz, if j = i then (0 : ℤ) else (Int.natAbs (E i j) : ℤ) : ℤ) : ℝ) ≤ (E i i : ℝ) := by
          exact_mod_cast hdd
        have hcast : ((∑ j : Fin sz, if j = i then (0 : ℤ) else (Int.natAbs (E i j) : ℤ) : ℤ) : ℝ) =
            ∑ j : Fin sz, if j = i then (0 : ℝ) else ((Int.natAbs (E i j) : ℤ) : ℝ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        linarith
      · split_ifs
        · exact le_refl 0
        · exact mul_nonneg (by positivity) (hpair_psd i j (sgn i j) (hsgn_sq i j))
    linarith
  have hQ3_pos : (0 : ℝ) < (Q3 : ℝ) := by exact_mod_cast hQ3
  have htot : 0 ≤ (Q3 : ℝ) * (∑ i : Fin sz, ∑ j : Fin sz, (b.Z i j : ℝ) * M i j) := by
    rw [hdecomp]; linarith
  exact nonneg_of_mul_nonneg_right htot hQ3_pos

/-! ### Part 4: Complete Pure-`ℤ` Dual Certificate Structure & Soundness Contradiction -/

/-- Exact integer-cleared dual certificate for the 56-variable 7-qubit + 6-qubit partial-trace SDP. -/
structure DualCert56 where
  K : ℕ
  rhoLoNum : ℕ   -- rhoLo = rhoLoNum / 100
  rhoHiNum : ℕ   -- rhoHi = rhoHiNum / 100
  isPure : Bool
  Q3 : ℤ         -- dyadic cube scale (e.g. (2^50)^3)
  -- Active equality multipliers:
  nuTrace : ℤ
  nuIdem : Fin 8 → ℤ            -- idem_w0 .. idem_w7
  nuKl1E1 : Fin 7 → ℤ           -- kl1_E1_w0 .. kl1_E1_w6
  nuKl1E2 : Fin 5 → ℤ           -- kl1_E2_w1 .. kl1_E2_w5
  nuPure : Fin 5 → ℤ            -- pure_0_0_1_6_0 .. pure_4_0_1_2_0 (used only when isPure)
  -- Active inequality multipliers (all ≥ 0):
  lamA7 : Fin 8 → ℤ
  lamS7 : Fin 8 → ℤ
  lamKBA7 : Fin 6 → ℤ           -- j = 2..7
  lamB6R : Fin 7 → ℤ
  lamS6R : Fin 7 → ℤ
  lamA1Lo : ℤ                   -- used only when rhoLoNum > 0
  lamA1Hi : ℤ                   -- used only when ¬ isPure
  -- 36 PSD dual blocks (20 of 7q TERW_P_P_P + 16 of 6q TERW6_T_T_R):
  blk7 : (idx : Fin 20) →
    let ak := terw7Spec idx
    IntPsdBlock (7 + ak.1 - 2 * ak.2 + 1)
  blk6 : (idx : Fin 16) →
    let ak := terw6Spec idx
    IntPsdBlock (6 + ak.1 - 2 * ak.2 + 1)

/-- The 5 pure zero-moment canonical indices (`pure_0_0_1_6_0` .. `pure_4_0_1_2_0`). -/
def pureZeroIndices : Fin 5 → Fin 56
  | ⟨0, _⟩ => toC7 (0, 0, 1, 6, 0)
  | ⟨1, _⟩ => toC7 (1, 0, 1, 5, 0)
  | ⟨2, _⟩ => toC7 (2, 0, 1, 4, 0)
  | ⟨3, _⟩ => toC7 (3, 0, 1, 3, 0)
  | ⟨4, _⟩ => toC7 (4, 0, 1, 2, 0)

lemma pureZeroIndices_cond (k : Fin 5) :
    let t := canonTuple7 (pureZeroIndices k)
    t.2.1 + t.2.2.1 + t.2.2.2.2 = 1 ∨
    t.2.1 + t.2.2.2.1 + t.2.2.2.2 = 1 ∨
    t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 1 := by
  fin_cases k <;> decide

/-- Exact integer dual stationarity sum at canonical variable `c : Fin 56` (must equal `0` for all `c`). -/
def dualStationarityZ (cert : DualCert56) (c : Fin 56) : ℤ :=
  let eqPart : ℤ :=
    (if c = toC7 (7, 0, 0, 0, 0) then cert.nuTrace else 0) +
    (∑ w : Fin 8, cert.nuIdem w * liftedEqRowZ cert.K (idemPattern w.1) c) +
    (∑ w : Fin 7, cert.nuKl1E1 w * liftedEqRowZ cert.K (klPattern 1 w.1) c) +
    (∑ w : Fin 5, cert.nuKl1E2 w * liftedEqRowZ cert.K (klPattern 2 (w.1 + 1)) c) +
    (if cert.isPure then
      ∑ k : Fin 5, if c = pureZeroIndices k then cert.nuPure k else 0
     else 0)
  let ineqPart : ℤ :=
    (∑ w : Fin 8, cert.lamA7 w * a7RowZ cert.K w.1 c) +
    (∑ j : Fin 8, cert.lamS7 j * s7RowZ cert.K j.1 c) +
    (∑ j : Fin 6, cert.lamKBA7 j * kba7RowZ cert.K (j.1 + 2) c) +
    (∑ j : Fin 7, cert.lamB6R j * b6rRowZ cert.K cert.rhoHiNum j.1 c) +
    (∑ j : Fin 7, cert.lamS6R j * s6rRowZ cert.K cert.rhoHiNum j.1 c) +
    (if 0 < cert.rhoLoNum then cert.lamA1Lo * a1LoRowZ cert.K cert.rhoLoNum c else 0) +
    (if !cert.isPure then cert.lamA1Hi * a1HiRowZ cert.K cert.rhoHiNum c else 0)
  let blk7Part : ℤ :=
    ∑ idx : Fin 20,
      let ak := terw7Spec idx
      let B := cert.blk7 idx
      ∑ ir : Fin (7 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (7 + ak.1 - 2 * ak.2 + 1),
        B.Z ir jr * terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c
  let blk6Part : ℤ :=
    ∑ idx : Fin 16,
      let ak := terw6Spec idx
      let B := cert.blk6 idx
      ∑ ir : Fin (6 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (6 + ak.1 - 2 * ak.2 + 1),
        B.Z ir jr * terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c
  eqPart + ineqPart + blk7Part + blk6Part

/-- Complete boolean verifier for `DualCert56` (100% pure `ℤ` arithmetic!). -/
def checkDualCert56 (cert : DualCert56) : Bool :=
  (0 < cert.nuTrace * ((cert.K : ℤ) ^ 3)) &&
  (List.finRange 8).all (fun i => 0 ≤ cert.lamA7 i) &&
  (List.finRange 8).all (fun i => 0 ≤ cert.lamS7 i) &&
  (List.finRange 6).all (fun i => 0 ≤ cert.lamKBA7 i) &&
  (List.finRange 7).all (fun i => 0 ≤ cert.lamB6R i) &&
  (List.finRange 7).all (fun i => 0 ≤ cert.lamS6R i) &&
  (if 0 < cert.rhoLoNum then decide (0 ≤ cert.lamA1Lo) else true) &&
  (if !cert.isPure then decide (0 ≤ cert.lamA1Hi) else true) &&
  (List.finRange 20).all (fun idx => checkIntPsdBlock cert.Q3 (cert.blk7 idx)) &&
  (List.finRange 16).all (fun idx => checkIntPsdBlock cert.Q3 (cert.blk6 idx)) &&
  (List.finRange 56).all (fun c => dualStationarityZ cert c == 0)

/-- **Master End-to-End Soundness Theorem**:
If `checkDualCert56 cert = true`, then NO `((7, cert.K, 2))_2` quantum code `P` exists satisfying
the purity / Bloch-vector hypotheses of `cert`! -/
theorem dualCert56_sound (cert : DualCert56) (hK : cert.K ≠ 0)
    (hchk : checkDualCert56 cert = true)
    (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (hP : IsQuantumCode 7 cert.K P)
    (hpure : cert.isPure = true → IsPureQuantumCode 7 cert.K P)
    (hhi : ∀ j : Fin 7, blochNormSq P cert.K j ≤ ((cert.rhoHiNum : ℝ) / 100) ^ 2)
    (hlo : 0 < cert.rhoLoNum → ∃ j : Fin 7, ((cert.rhoLoNum : ℝ) / 100) ^ 2 ≤ blochNormSq P cert.K j) :
    False := by
  -- Unpack all boolean checks
  unfold checkDualCert56 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hobj, hlamA7⟩, hlamS7⟩, hlamKBA7⟩, hlamB6R⟩, hlamS6R⟩,
    hlamA1Lo⟩, hlamA1Hi⟩, hblk7_chk⟩, hblk6_chk⟩, hstat⟩
  let x : Fin 56 → ℝ := canonMoment7 P
  -- 1. Total dual pairing `∑ c, (dualStationarityZ cert c : ℝ) * x c = 0`!
  have hzero : (∑ c : Fin 56, (dualStationarityZ cert c : ℝ) * x c) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc0 : dualStationarityZ cert c = 0 := beq_iff_eq.mp (hstat c (List.mem_finRange c))
    rw [hc0]; simp
  -- 2. Equality part evaluates to `nuTrace * K^3 > 0`!
  have heq_part :
      (∑ c : Fin 56,
        (((if c = toC7 (7, 0, 0, 0, 0) then cert.nuTrace else 0) +
          (∑ w : Fin 8, cert.nuIdem w * liftedEqRowZ cert.K (idemPattern w.1) c) +
          (∑ w : Fin 7, cert.nuKl1E1 w * liftedEqRowZ cert.K (klPattern 1 w.1) c) +
          (∑ w : Fin 5, cert.nuKl1E2 w * liftedEqRowZ cert.K (klPattern 2 (w.1 + 1)) c) +
          (if cert.isPure then ∑ k : Fin 5, if c = pureZeroIndices k then cert.nuPure k else 0 else 0) : ℤ) : ℝ) * x c) =
      ((cert.nuTrace * (cert.K : ℤ) ^ 3 : ℤ) : ℝ) := by
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
    have h0 : (∑ c : Fin 56, ((if c = toC7 (7, 0, 0, 0, 0) then cert.nuTrace else 0 : ℤ) : ℝ) * x c) =
        ((cert.nuTrace * (cert.K : ℤ) ^ 3 : ℤ) : ℝ) := by
      rw [Finset.sum_eq_single (toC7 (7, 0, 0, 0, 0))]
      · simp only [↓reduceIte, x, canonMoment7_trace_K3 hP]; push_cast; ring
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : (∑ c : Fin 56, ((∑ w : Fin 8, cert.nuIdem w * liftedEqRowZ cert.K (idemPattern w.1) c : ℤ) : ℝ) * x c) = 0 := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hv := idemPattern_valid w.1
      have hs := liftedEqRowZ_sound hP (idemPattern w.1) hv.1 hv.2
      calc (∑ c : Fin 56, (cert.nuIdem w : ℝ) * (liftedEqRowZ cert.K (idemPattern w.1) c : ℝ) * x c)
          = (cert.nuIdem w : ℝ) * ∑ c : Fin 56, (liftedEqRowZ cert.K (idemPattern w.1) c : ℝ) * x c := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hs, mul_zero]
    have h2 : (∑ c : Fin 56, ((∑ w : Fin 7, cert.nuKl1E1 w * liftedEqRowZ cert.K (klPattern 1 w.1) c : ℤ) : ℝ) * x c) = 0 := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hv := klPattern_valid (a0 := 1) (by decide) w.1
      have hs := liftedEqRowZ_sound hP (klPattern 1 w.1) hv.1 hv.2
      calc (∑ c : Fin 56, (cert.nuKl1E1 w : ℝ) * (liftedEqRowZ cert.K (klPattern 1 w.1) c : ℝ) * x c)
          = (cert.nuKl1E1 w : ℝ) * ∑ c : Fin 56, (liftedEqRowZ cert.K (klPattern 1 w.1) c : ℝ) * x c := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hs, mul_zero]
    have h3 : (∑ c : Fin 56, ((∑ w : Fin 5, cert.nuKl1E2 w * liftedEqRowZ cert.K (klPattern 2 (w.1 + 1)) c : ℤ) : ℝ) * x c) = 0 := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hv := klPattern_valid (a0 := 2) (by decide) (w.1 + 1)
      have hs := liftedEqRowZ_sound hP (klPattern 2 (w.1 + 1)) hv.1 hv.2
      calc (∑ c : Fin 56, (cert.nuKl1E2 w : ℝ) * (liftedEqRowZ cert.K (klPattern 2 (w.1 + 1)) c : ℝ) * x c)
          = (cert.nuKl1E2 w : ℝ) * ∑ c : Fin 56, (liftedEqRowZ cert.K (klPattern 2 (w.1 + 1)) c : ℝ) * x c := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hs, mul_zero]
    have h4 : (∑ c : Fin 56, ((if cert.isPure then ∑ k : Fin 5, if c = pureZeroIndices k then cert.nuPure k else 0 else 0 : ℤ) : ℝ) * x c) = 0 := by
      cases hpu : cert.isPure
      · simp
      · simp only [↓reduceIte, Int.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Finset.sum_eq_single (pureZeroIndices k)]
        · simp only [↓reduceIte, x, canonMoment7_pure_zero (hpure hpu) (pureZeroIndices k) (pureZeroIndices_cond k), mul_zero]
        · intro c _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, h1, h2, h3, h4]; ring
  -- 3. Inequality part is `≥ 0`!
  have hineq_nonneg :
      0 ≤ ∑ c : Fin 56,
        (((∑ w : Fin 8, cert.lamA7 w * a7RowZ cert.K w.1 c) +
          (∑ j : Fin 8, cert.lamS7 j * s7RowZ cert.K j.1 c) +
          (∑ j : Fin 6, cert.lamKBA7 j * kba7RowZ cert.K (j.1 + 2) c) +
          (∑ j : Fin 7, cert.lamB6R j * b6rRowZ cert.K cert.rhoHiNum j.1 c) +
          (∑ j : Fin 7, cert.lamS6R j * s6rRowZ cert.K cert.rhoHiNum j.1 c) +
          (if 0 < cert.rhoLoNum then cert.lamA1Lo * a1LoRowZ cert.K cert.rhoLoNum c else 0) +
          (if !cert.isPure then cert.lamA1Hi * a1HiRowZ cert.K cert.rhoHiNum c else 0) : ℤ) : ℝ) * x c := by
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
    have hA7 : 0 ≤ ∑ c : Fin 56, ((∑ w : Fin 8, cert.lamA7 w * a7RowZ cert.K w.1 c : ℤ) : ℝ) * x c := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun w _ => ?_
      have hl : (0 : ℝ) ≤ (cert.lamA7 w : ℝ) := by exact_mod_cast hlamA7 w (List.mem_finRange w)
      have hrow : 0 ≤ ∑ c : Fin 56, (a7RowZ cert.K w.1 c : ℝ) * x c := by
        rw [a7RowZ_sound hP hK (by omega)]; exact mul_nonneg (by positivity) (weightA_nonneg P w.1)
      have hmul : (∑ c : Fin 56, (cert.lamA7 w : ℝ) * (a7RowZ cert.K w.1 c : ℝ) * x c) =
          (cert.lamA7 w : ℝ) * ∑ c : Fin 56, (a7RowZ cert.K w.1 c : ℝ) * x c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hmul]; exact mul_nonneg hl hrow
    have hS7 : 0 ≤ ∑ c : Fin 56, ((∑ j : Fin 8, cert.lamS7 j * s7RowZ cert.K j.1 c : ℤ) : ℝ) * x c := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun j _ => ?_
      have hl : (0 : ℝ) ≤ (cert.lamS7 j : ℝ) := by exact_mod_cast hlamS7 j (List.mem_finRange j)
      have hrow : 0 ≤ ∑ c : Fin 56, (s7RowZ cert.K j.1 c : ℝ) * x c := by
        rw [s7RowZ_sound hP hK]; exact mul_nonneg (by positivity) (weightS_nonneg hP.posSemidef j.1)
      have hmul : (∑ c : Fin 56, (cert.lamS7 j : ℝ) * (s7RowZ cert.K j.1 c : ℝ) * x c) =
          (cert.lamS7 j : ℝ) * ∑ c : Fin 56, (s7RowZ cert.K j.1 c : ℝ) * x c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hmul]; exact mul_nonneg hl hrow
    have hKBA : 0 ≤ ∑ c : Fin 56, ((∑ j : Fin 6, cert.lamKBA7 j * kba7RowZ cert.K (j.1 + 2) c : ℤ) : ℝ) * x c := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun j _ => ?_
      have hl : (0 : ℝ) ≤ (cert.lamKBA7 j : ℝ) := by exact_mod_cast hlamKBA7 j (List.mem_finRange j)
      have hrow : 0 ≤ ∑ c : Fin 56, (kba7RowZ cert.K (j.1 + 2) c : ℝ) * x c := by
        rw [kba7RowZ_sound hP hK (by omega)]
        exact mul_nonneg (by positivity) (hP.K_mul_weightB_sub_weightA_nonneg (j.1 + 2))
      have hmul : (∑ c : Fin 56, (cert.lamKBA7 j : ℝ) * (kba7RowZ cert.K (j.1 + 2) c : ℝ) * x c) =
          (cert.lamKBA7 j : ℝ) * ∑ c : Fin 56, (kba7RowZ cert.K (j.1 + 2) c : ℝ) * x c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hmul]; exact mul_nonneg hl hrow
    have hB6 : 0 ≤ ∑ c : Fin 56, ((∑ j : Fin 7, cert.lamB6R j * b6rRowZ cert.K cert.rhoHiNum j.1 c : ℤ) : ℝ) * x c := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun j _ => ?_
      have hl : (0 : ℝ) ≤ (cert.lamB6R j : ℝ) := by exact_mod_cast hlamB6R j (List.mem_finRange j)
      have hrow := b6rRowZ_nonneg hP hK cert.rhoHiNum hhi j.1
      have hmul : (∑ c : Fin 56, (cert.lamB6R j : ℝ) * (b6rRowZ cert.K cert.rhoHiNum j.1 c : ℝ) * x c) =
          (cert.lamB6R j : ℝ) * ∑ c : Fin 56, (b6rRowZ cert.K cert.rhoHiNum j.1 c : ℝ) * x c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hmul]; exact mul_nonneg hl hrow
    have hS6 : 0 ≤ ∑ c : Fin 56, ((∑ j : Fin 7, cert.lamS6R j * s6rRowZ cert.K cert.rhoHiNum j.1 c : ℤ) : ℝ) * x c := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun j _ => ?_
      have hl : (0 : ℝ) ≤ (cert.lamS6R j : ℝ) := by exact_mod_cast hlamS6R j (List.mem_finRange j)
      have hrow := s6rRowZ_nonneg hP hK cert.rhoHiNum hhi j.1
      have hmul : (∑ c : Fin 56, (cert.lamS6R j : ℝ) * (s6rRowZ cert.K cert.rhoHiNum j.1 c : ℝ) * x c) =
          (cert.lamS6R j : ℝ) * ∑ c : Fin 56, (s6rRowZ cert.K cert.rhoHiNum j.1 c : ℝ) * x c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hmul]; exact mul_nonneg hl hrow
    have hLo : 0 ≤ ∑ c : Fin 56, ((if 0 < cert.rhoLoNum then cert.lamA1Lo * a1LoRowZ cert.K cert.rhoLoNum c else 0 : ℤ) : ℝ) * x c := by
      by_cases hrlo : 0 < cert.rhoLoNum
      · simp only [hrlo, ↓reduceIte] at hlamA1Lo ⊢
        have hl : (0 : ℝ) ≤ (cert.lamA1Lo : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hlamA1Lo
        have hrow := a1LoRowZ_nonneg hP hK cert.rhoLoNum (hlo hrlo)
        have hmul : (∑ c : Fin 56, ((cert.lamA1Lo * a1LoRowZ cert.K cert.rhoLoNum c : ℤ) : ℝ) * x c) =
            (cert.lamA1Lo : ℝ) * ∑ c : Fin 56, (a1LoRowZ cert.K cert.rhoLoNum c : ℝ) * x c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
        rw [hmul]; exact mul_nonneg hl hrow
      · simp [hrlo]
    have hHi : 0 ≤ ∑ c : Fin 56, ((if !cert.isPure then cert.lamA1Hi * a1HiRowZ cert.K cert.rhoHiNum c else 0 : ℤ) : ℝ) * x c := by
      cases hpu : cert.isPure
      · simp only [hpu, Bool.not_false, ↓reduceIte] at hlamA1Hi ⊢
        have hl : (0 : ℝ) ≤ (cert.lamA1Hi : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hlamA1Hi
        have hrow := a1HiRowZ_nonneg hP hK cert.rhoHiNum hhi
        have hmul : (∑ c : Fin 56, ((cert.lamA1Hi * a1HiRowZ cert.K cert.rhoHiNum c : ℤ) : ℝ) * x c) =
            (cert.lamA1Hi : ℝ) * ∑ c : Fin 56, (a1HiRowZ cert.K cert.rhoHiNum c : ℝ) * x c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
        rw [hmul]; exact mul_nonneg hl hrow
      · simp
    linarith
  -- 4. 7-qubit Terwilliger PSD blocks part is `≥ 0`!
  have hblk7_nonneg :
      0 ≤ ∑ c : Fin 56,
        ((∑ idx : Fin 20,
          let ak := terw7Spec idx
          let B := cert.blk7 idx
          ∑ ir : Fin (7 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (7 + ak.1 - 2 * ak.2 + 1),
            B.Z ir jr * terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c : ℤ) : ℝ) * x c := by
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun idx _ => ?_
    let ak := terw7Spec idx
    have hspec : ak.1 ≤ ak.2 ∧ 2 * ak.2 ≤ 7 + ak.1 := by
      have h : ∀ i : Fin 20, (terw7Spec i).1 ≤ (terw7Spec i).2 ∧ 2 * (terw7Spec i).2 ≤ 7 + (terw7Spec i).1 := by
        decide
      exact h idx
    let M : Fin (7 + ak.1 - 2 * ak.2 + 1) → Fin (7 + ak.1 - 2 * ak.2 + 1) → ℝ :=
      fun ir jr => ∑ c : Fin 56, (terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c
    have hM_psd : ∀ v : Fin (7 + ak.1 - 2 * ak.2 + 1) → ℝ, 0 ≤ ∑ ir, ∑ jr, v ir * M ir jr * v jr := by
      intro v
      have hbase := terw7_PPP_block_psd hP ak.1 ak.2 hspec.1 hspec.2 v
      have hscale : (∑ ir, ∑ jr, v ir * M ir jr * v jr) =
          ((3 : ℝ) ^ 14 * (6 : ℝ) ^ 6) *
            ∑ ir, ∑ jr, v ir * (∑ c : Fin 56, (terw7Coeff ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c) * v jr := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ir _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jr _ => ?_
        have hir : ak.2 + ir.1 ≤ 7 + ak.1 - ak.2 := by have := ir.2; omega
        have hjr : ak.2 + jr.1 ≤ 7 + ak.1 - ak.2 := by have := jr.2; omega
        have hMeq : M ir jr = ((3 : ℝ) ^ 14 * (6 : ℝ) ^ 6) *
            ∑ c : Fin 56, (terw7Coeff ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c := by
          simp only [M, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [terw7CoeffZ_eq ak.1 ak.2 ir.1 jr.1 hspec.2 hir hjr c]; ring
        rw [hMeq]; ring
      rw [hscale]
      exact mul_nonneg (by positivity) hbase
    have hswap : (∑ c : Fin 56,
          ∑ ir : Fin (7 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (7 + ak.1 - 2 * ak.2 + 1),
            ((cert.blk7 idx).Z ir jr * terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c : ℤ) * x c) =
        ∑ ir, ∑ jr, ((cert.blk7 idx).Z ir jr : ℝ) * M ir jr := by
      simp only [Int.cast_mul, M, Finset.mul_sum]
      trans ∑ c : Fin 56, ∑ ir, ∑ jr,
          ((cert.blk7 idx).Z ir jr : ℝ) * ((terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c)
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ir _ =>
          Finset.sum_congr rfl fun jr _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ir _ => Finset.sum_comm
    rw [hswap]
    exact trace_intPsdBlock_nonneg (hblk7_chk idx (List.mem_finRange idx)) hM_psd
  -- 5. 6-qubit partial-trace complement Terwilliger PSD blocks part is `≥ 0`!
  have hblk6_nonneg :
      0 ≤ ∑ c : Fin 56,
        ((∑ idx : Fin 16,
          let ak := terw6Spec idx
          let B := cert.blk6 idx
          ∑ ir : Fin (6 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (6 + ak.1 - 2 * ak.2 + 1),
            B.Z ir jr * terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c : ℤ) : ℝ) * x c := by
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun idx _ => ?_
    let ak := terw6Spec idx
    have hspec : ak.1 ≤ ak.2 ∧ 2 * ak.2 ≤ 6 + ak.1 := by
      have h : ∀ i : Fin 16, (terw6Spec i).1 ≤ (terw6Spec i).2 ∧ 2 * (terw6Spec i).2 ≤ 6 + (terw6Spec i).1 := by
        decide
      exact h idx
    let M : Fin (6 + ak.1 - 2 * ak.2 + 1) → Fin (6 + ak.1 - 2 * ak.2 + 1) → ℝ :=
      fun ir jr => ∑ c : Fin 56, (terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c
    have hM_psd : ∀ v : Fin (6 + ak.1 - 2 * ak.2 + 1) → ℝ, 0 ≤ ∑ ir, ∑ jr, v ir * M ir jr * v jr := by
      intro v
      have hrho_nn : (0 : ℝ) ≤ (((cert.rhoHiNum : ℚ) / 100 : ℚ) : ℝ) := by positivity
      have hhr' : ∀ j : Fin 7, blochNormSq P cert.K j ≤ ((((cert.rhoHiNum : ℚ) / 100 : ℚ) : ℝ)) ^ 2 := by
        intro j; simpa using hhi j
      have hbase := terw6_TTR_block_psd hP hK hrho_nn hhr' ak.1 ak.2 hspec.1 hspec.2 v
      have hscale : (∑ ir, ∑ jr, v ir * M ir jr * v jr) =
          (200 * (cert.K : ℝ) * (3 : ℝ) ^ 12 * (6 : ℝ) ^ 6) *
            ∑ ir, ∑ jr, v ir * (∑ c : Fin 56, (terw6Coeff cert.K (1 + (cert.rhoHiNum : ℚ) / 100) ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c) * v jr := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ir _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jr _ => ?_
        have hMeq : M ir jr = (200 * (cert.K : ℝ) * (3 : ℝ) ^ 12 * (6 : ℝ) ^ 6) *
            ∑ c : Fin 56, (terw6Coeff cert.K (1 + (cert.rhoHiNum : ℚ) / 100) ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c := by
          simp only [M, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [terw6CoeffZ_eq hK cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c]; ring
        rw [hMeq]; ring
      rw [hscale]
      exact mul_nonneg (by positivity) hbase
    have hswap : (∑ c : Fin 56,
          ∑ ir : Fin (6 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (6 + ak.1 - 2 * ak.2 + 1),
            ((cert.blk6 idx).Z ir jr * terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c : ℤ) * x c) =
        ∑ ir, ∑ jr, ((cert.blk6 idx).Z ir jr : ℝ) * M ir jr := by
      simp only [Int.cast_mul, M, Finset.mul_sum]
      trans ∑ c : Fin 56, ∑ ir, ∑ jr,
          ((cert.blk6 idx).Z ir jr : ℝ) * ((terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c : ℝ) * x c)
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ir _ =>
          Finset.sum_congr rfl fun jr _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ir _ => Finset.sum_comm
    rw [hswap]
    exact trace_intPsdBlock_nonneg (hblk6_chk idx (List.mem_finRange idx)) hM_psd
  -- 6. Combine: `0 = dualObj + ineqPart + blk7Part + blk6Part > 0`, contradiction!
  have hsplit : (∑ c : Fin 56, (dualStationarityZ cert c : ℝ) * x c) =
      ((cert.nuTrace * (cert.K : ℤ) ^ 3 : ℤ) : ℝ) +
      (∑ c : Fin 56,
        (((∑ w : Fin 8, cert.lamA7 w * a7RowZ cert.K w.1 c) +
          (∑ j : Fin 8, cert.lamS7 j * s7RowZ cert.K j.1 c) +
          (∑ j : Fin 6, cert.lamKBA7 j * kba7RowZ cert.K (j.1 + 2) c) +
          (∑ j : Fin 7, cert.lamB6R j * b6rRowZ cert.K cert.rhoHiNum j.1 c) +
          (∑ j : Fin 7, cert.lamS6R j * s6rRowZ cert.K cert.rhoHiNum j.1 c) +
          (if 0 < cert.rhoLoNum then cert.lamA1Lo * a1LoRowZ cert.K cert.rhoLoNum c else 0) +
          (if !cert.isPure then cert.lamA1Hi * a1HiRowZ cert.K cert.rhoHiNum c else 0) : ℤ) : ℝ) * x c) +
      (∑ c : Fin 56,
        ((∑ idx : Fin 20,
          let ak := terw7Spec idx
          let B := cert.blk7 idx
          ∑ ir : Fin (7 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (7 + ak.1 - 2 * ak.2 + 1),
            B.Z ir jr * terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c : ℤ) : ℝ) * x c) +
      (∑ c : Fin 56,
        ((∑ idx : Fin 16,
          let ak := terw6Spec idx
          let B := cert.blk6 idx
          ∑ ir : Fin (6 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (6 + ak.1 - 2 * ak.2 + 1),
            B.Z ir jr * terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c : ℤ) : ℝ) * x c) := by
    rw [← heq_part]
    unfold dualStationarityZ
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  have hobj_pos : (0 : ℝ) < ((cert.nuTrace * (cert.K : ℤ) ^ 3 : ℤ) : ℝ) := by
    exact_mod_cast hobj
  linarith

end OqpA49
