import OqpA49.Model375Tables
import OqpA49.DualCert

set_option maxRecDepth 8000

/-!
# OqpA49.Model375TablesSound — Exact Soundness Proofs for All 13 Precomputed Pure-`ℤ` Tables

Links every precomputed compact integer table in `OqpA49.Model375Tables` directly to its
first-principles mathematical theorem in `Model375Maps`, `Model375RTab`, `Model375Eqs`,
`Model375IneqBlk`, `Model375Blocks`, and `DualCert`.
Uses `canonSparse` (O(k log k) sparse canonicalizer) and `polyProdZ` (6/7-step integer polynomial
product) so ALL table-equivalence `by decide` checks complete in seconds with ZERO `sorry`.
-/

namespace OqpA49

/-- Lift `xFull P : Fin 375 → ℝ` to `ℕ → ℝ` (zero outside `< 375`). -/
noncomputable def xFullNat (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (k : ℕ) : ℝ :=
  if h : k < 375 then xFull P ⟨k, h⟩ else 0

lemma xFullNat_fin (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (col : Fin 375) :
    xFullNat P col.1 = xFull P col := by
  simp [xFullNat, col.2]

lemma xFull_vAXY (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (w : Fin 7) :
    xFull P (vAXY w) = weightAXY P w.1 := by
  have hlt : 238 + w.1 < 245 := by omega
  have hge : ¬ (238 + w.1 < 238) := by omega
  have hge3 : ¬ (238 + w.1 < 199) := by omega
  have hge2 : ¬ (238 + w.1 < 119) := by omega
  have hge1 : ¬ (238 + w.1 < 39) := by omega
  simp [xFull, vAXY, hge1, hge2, hge3, hge, hlt]

/-- Lift `canonMoment7 P : Fin 56 → ℝ` to `ℕ → ℝ`. -/
noncomputable def canonMoment7Nat (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (k : ℕ) : ℝ :=
  if h : k < 56 then canonMoment7 P ⟨k, h⟩ else 0

lemma canonMoment7Nat_fin (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (c : Fin 56) :
    canonMoment7Nat P c.1 = canonMoment7 P c := by
  simp [canonMoment7Nat, c.2]

/-! ### Part 1: Fast `canonSparse` & `evalSparse` Algebra -/

def insertSpTerm (p : SpTerm) : List SpTerm → List SpTerm
  | [] => if p.val == 0 then [] else [p]
  | q :: tl =>
      if p.col < q.col then
        if p.val == 0 then q :: tl else p :: q :: tl
      else if p.col == q.col then
        let s := p.val + q.val
        if s == 0 then tl else ⟨q.col, s⟩ :: tl
      else
        q :: insertSpTerm p tl

def canonSparse (r : List SpTerm) : List SpTerm :=
  r.foldl (fun acc p => insertSpTerm p acc) []

lemma evalSparse_insertSpTerm (p : SpTerm) (l : List SpTerm) (x : ℕ → ℝ) :
    evalSparse (insertSpTerm p l) x = (p.val : ℝ) * x p.col + evalSparse l x := by
  induction l with
  | nil =>
      cases p with
      | mk col val =>
          simp only [insertSpTerm]
          split_ifs with hz
          · have h0 : val = 0 := beq_iff_eq.mp hz; subst h0; simp [evalSparse]
          · simp [evalSparse]
  | cons q tl ih =>
      cases p with | mk pcol pval =>
      cases q with | mk qcol qval =>
      simp only [insertSpTerm]
      split_ifs with hlt h0 heq hs
      · have hp0 : pval = 0 := beq_iff_eq.mp h0; subst hp0; simp [evalSparse]
      · simp [evalSparse]
      · have hceq : pcol = qcol := beq_iff_eq.mp heq
        have hsum : pval + qval = 0 := beq_iff_eq.mp hs
        subst hceq
        have hR : (pval : ℝ) + (qval : ℝ) = 0 := by exact_mod_cast hsum
        simp only [evalSparse]
        calc evalSparse tl x = ((pval : ℝ) + (qval : ℝ)) * x pcol + evalSparse tl x := by rw [hR, zero_mul, zero_add]
          _ = (pval : ℝ) * x pcol + ((qval : ℝ) * x pcol + evalSparse tl x) := by ring
      · have hceq : pcol = qcol := beq_iff_eq.mp heq
        subst hceq; simp only [evalSparse, Int.cast_add]; ring
      · simp only [evalSparse] at ih ⊢; rw [ih]; ring

lemma evalSparse_canonSparse (r : List SpTerm) (x : ℕ → ℝ) :
    evalSparse (canonSparse r) x = evalSparse r x := by
  have hfold : ∀ (l acc : List SpTerm),
      evalSparse (l.foldl (fun acc p => insertSpTerm p acc) acc) x = evalSparse l x + evalSparse acc x := by
    intro l
    induction l with
    | nil => intro acc; simp [evalSparse]
    | cons hd tl ih =>
        intro acc; cases hd
        simp only [List.foldl_cons, evalSparse, ih, evalSparse_insertSpTerm]; ring
  simpa [canonSparse, evalSparse] using hfold r []

lemma evalSparse_eq_of_canonSparse {r1 r2 : List SpTerm}
    (heq : canonSparse r1 = canonSparse r2) (x : ℕ → ℝ) :
    evalSparse r1 x = evalSparse r2 x := by
  rw [← evalSparse_canonSparse r1 x, ← evalSparse_canonSparse r2 x, heq]

lemma evalSparse_append (r1 r2 : List SpTerm) (x : ℕ → ℝ) :
    evalSparse (r1 ++ r2) x = evalSparse r1 x + evalSparse r2 x := by
  induction r1 with
  | nil => simp [evalSparse]
  | cons hd tl ih => cases hd; simp only [List.cons_append, evalSparse, ih]; ring

lemma evalSparse_scale (s : ℤ) (r : List SpTerm) (x : ℕ → ℝ) :
    evalSparse (r.map fun p => ⟨p.col, s * p.val⟩) x = (s : ℝ) * evalSparse r x := by
  induction r with
  | nil => simp [evalSparse]
  | cons hd tl ih => cases hd; simp only [List.map_cons, evalSparse, ih, Int.cast_mul]; ring

lemma evalSparse_flatMap {α : Type*} (l : List α) (f : α → List SpTerm) (x : ℕ → ℝ) :
    evalSparse (l.flatMap f) x = (l.map fun a => evalSparse (f a) x).sum := by
  induction l with
  | nil => simp [evalSparse]
  | cons hd tl ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, evalSparse_append, ih]

lemma evalSparse_map_spTerm {α : Type*} (l : List α) (col : α → ℕ) (val : α → ℤ) (x : ℕ → ℝ) :
    evalSparse (l.map fun a => ⟨col a, val a⟩) x = (l.map fun a => (val a : ℝ) * x (col a)).sum := by
  induction l with
  | nil => simp [evalSparse]
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, evalSparse, ih]

lemma list_sum_map_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup) (f : α → ℝ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

lemma list_sum_map_finRange {N : ℕ} (f : Fin N → ℝ) :
    ((List.finRange N).map f).sum = ∑ i : Fin N, f i := by
  rw [list_sum_map_nodup (List.nodup_finRange N)]
  have h : (List.finRange N).toFinset = Finset.univ := by ext i; simp
  rw [h]

/-- O(N) strict-lexicographic sortedness check on `List Tuple5` (proves `Nodup` in O(N) instead of O(N²)!). -/
def tuple5Lt (a b : Tuple5) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
    (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 &&
      (a.2.2.2.1 < b.2.2.2.1 || (a.2.2.2.1 == b.2.2.2.1 && a.2.2.2.2 < b.2.2.2.2)))))))

/-- Key for O(N) `Nodup` proof: a list whose `tuple5Key` values are strictly increasing is `Nodup`! -/
def tuple5Key (t : Tuple5) : ℕ :=
  t.2.2.2.2 * 10000 + t.1 * 1000 + t.2.1 * 100 + t.2.2.1 * 10 + t.2.2.2.1

def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => decide (a < b) && isStrictInc (b :: tl)

lemma isStrictInc_lt_all {a : ℕ} {l : List ℕ} (h : isStrictInc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b tl ih =>
      simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact h.1
      · exact Nat.lt_trans h.1 (ih h.2 x htl)

lemma nodup_of_key_strictInc {α : Type*} (k : α → ℕ) {l : List α}
    (h : isStrictInc (l.map k) = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro ha
        have hlt := isStrictInc_lt_all h (k a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        exact Nat.lt_irrefl _ hlt
      · cases tl with
        | nil => exact List.nodup_nil
        | cons b tl' =>
            simp only [List.map_cons, isStrictInc, Bool.and_eq_true] at h
            exact ih h.2

lemma allEven6List_nodup : allEven6List.Nodup :=
  nodup_of_key_strictInc tuple5Key (by decide)

lemma s3List6_nodup : s3List6.Nodup :=
  nodup_of_key_strictInc tuple5Key (by decide)

lemma canonList7_nodup : canonList7.Nodup :=
  nodup_of_key_strictInc tuple5Key (by decide)

lemma s3Tuple6_injective : Function.Injective s3Tuple6 := by
  intro i j h
  have h1 : s3List6[i.1]'(by rw [s3List6_length]; exact i.2) =
      s3List6[j.1]'(by rw [s3List6_length]; exact j.2) := h
  exact Fin.ext ((List.Nodup.getElem_inj_iff s3List6_nodup).mp h1)

lemma canonTuple7_injective' : Function.Injective canonTuple7 := by
  intro i j h
  have h1 : canonList7[i.1]'(by rw [canonList7_length]; exact i.2) =
      canonList7[j.1]'(by rw [canonList7_length]; exact j.2) := h
  exact Fin.ext ((List.Nodup.getElem_inj_iff canonList7_nodup).mp h1)

lemma list_sum_map_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma toC7_canonTuple7_eq (c : Fin 56) : toC7 (canonTuple7 c) = c := by
  have h : (List.finRange 56).all (fun c => decide (toC7 (canonTuple7 c) = c)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h c (List.mem_finRange c))

lemma toS3Idx6_s3Tuple6_eq (m : Fin 39) : toS3Idx6 (s3Tuple6 m) = m := by
  have h : (List.finRange 39).all (fun m => decide (toS3Idx6 (s3Tuple6 m) = m)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h m (List.mem_finRange m))

lemma sort3_sorted (a b c : ℕ) :
    (sort3 a b c).1 ≤ (sort3 a b c).2.1 ∧ (sort3 a b c).2.1 ≤ (sort3 a b c).2.2 := by
  unfold sort3; split_ifs <;> dsimp only <;> constructor <;> omega

lemma sort3_of_sorted {x y z : ℕ} (h1 : x ≤ y) (h2 : y ≤ z) : sort3 x y z = (x, y, z) := by
  unfold sort3; rw [if_pos h1, if_pos h2]

lemma sort3_idem (a b c : ℕ) :
    let s := sort3 a b c
    sort3 s.1 s.2.1 s.2.2 = s :=
  sort3_of_sorted (sort3_sorted a b c).1 (sort3_sorted a b c).2

lemma canonize5_idem' (t : Tuple5) : canonize5 (canonize5 t) = canonize5 t := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  unfold canonize5; dsimp only
  rw [sort3_idem]

lemma tuple5Sum_canonize5 (t : Tuple5) : tuple5Sum (canonize5 t) = tuple5Sum t := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  unfold tuple5Sum canonize5 sort3; dsimp only
  split_ifs <;> dsimp only <;> omega

lemma qPairToC_injective' {a b : ℚ × ℚ} (h : qPairToC a = qPairToC b) : a = b := by
  have h1 := congr_arg Complex.re h
  have h2 := congr_arg Complex.im h
  simp only [qPairToC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, ← Complex.ofReal_ratCast, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  have hr : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
  have hi : (a.2 : ℝ) = (b.2 : ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

lemma sum_rat_cast_eq {α : Type*} (S : Finset α) (f : α → ℚ) (q : ℚ) (h : ∑ x ∈ S, f x = q) :
    (∑ x ∈ S, (f x : ℝ)) = (q : ℝ) := by
  rw [← Rat.cast_sum, h]

lemma qProdFun_rSW_odd_zero_ne4 {n : ℕ} (α : Fin n → Fin 5) (hα : ∀ s, α s ≠ 4)
    (f : Fin n → Fin 5) (hodd : (funCounts f).2.2.2.2 % 2 = 1) :
    (qProdFun rSWQ α f).1 = 0 := by
  have hparity : ∀ (k : ℕ) (g : Fin k → Fin 5) (β : Fin k → Fin 5),
      (∀ s, β s ≠ 4) →
      if ((Finset.univ.filter fun s => g s = 4).card % 2 = 0) then (qProdFun rSWQ β g).2 = 0
      else (qProdFun rSWQ β g).1 = 0 := by
    intro k; induction k with
    | zero => intro g β _; simp [qProdFun]
    | succ k ih =>
        intro g β hβ
        have hstep : qProdFun rSWQ β g = qPairMul (rSWQ (β 0) (g 0)) (qProdFun rSWQ (fun i => β i.succ) (fun i => g i.succ)) := by
          have hc := qPairToC_qProdFun rSWQ β g
          have hc2 := qPairToC_qProdFun rSWQ (fun i => β i.succ) (fun i => g i.succ)
          rw [Fin.prod_univ_succ, ← hc2, ← qPairToC_mul] at hc
          exact qPairToC_injective' hc
        have hcard : (Finset.univ.filter fun s : Fin (k + 1) => g s = 4).card =
            (if g 0 = 4 then 1 else 0) + (Finset.univ.filter fun s : Fin k => g s.succ = 4).card := by
          simp only [Finset.card_filter, Fin.sum_univ_succ]
        have ihk := ih (fun i => g i.succ) (fun i => β i.succ) (fun i => hβ i.succ)
        have hsingle : ∀ a b : Fin 5, a ≠ 4 →
            if b = 4 then (rSWQ a b).1 = 0 else (rSWQ a b).2 = 0 := by decide
        have hs0 := hsingle (β 0) (g 0) (hβ 0)
        rw [hstep, hcard]
        by_cases hg0 : g 0 = 4
        · rw [if_pos hg0] at hs0 ⊢
          by_cases hev : (Finset.univ.filter fun s : Fin k => g s.succ = 4).card % 2 = 0
          · rw [if_pos hev] at ihk; rw [if_neg (by omega)]; simp [qPairMul, hs0, ihk]
          · rw [if_neg hev] at ihk; rw [if_pos (by omega)]; simp [qPairMul, hs0, ihk]
        · rw [if_neg hg0] at hs0 ⊢
          by_cases hev : (Finset.univ.filter fun s : Fin k => g s.succ = 4).card % 2 = 0
          · rw [if_pos hev] at ihk; rw [if_pos (by omega)]; simp [qPairMul, hs0, ihk]
          · rw [if_neg hev] at ihk; rw [if_neg (by omega)]; simp [qPairMul, hs0, ihk]
  have hp := hparity n f α hα
  change (Finset.univ.filter fun s => f s = 4).card % 2 = 1 at hodd
  rw [if_neg (by omega)] at hp; exact hp

lemma polyCoeff_biUnion_eq {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (S : Finset Tuple5) (toIdx : Tuple5 → Fin N) (fromIdx : Fin N → Tuple5)
    (g : α → Tuple5) (val : α → ℚ)
    (hinj : Function.Injective fromIdx)
    (hcan : ∀ t ∈ S, fromIdx (toIdx t) = canonize5 t)
    (hS : ∀ f : α, (g f).2.2.2.2 % 2 = 0 → g f ∈ S)
    (hS_ev : ∀ t ∈ S, t.2.2.2.2 % 2 = 0)
    (c : Fin N) :
    (∑ t ∈ S.filter (fun t => canonize5 t = fromIdx c),
      ∑ f ∈ Finset.univ.filter (fun f : α => g f = t), val f) =
    ∑ f ∈ Finset.univ.filter (fun f : α => (g f).2.2.2.2 % 2 = 0 ∧ toIdx (g f) = c), val f := by
  rw [← Finset.sum_biUnion]
  · congr 1; ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨ht, hct⟩, rfl⟩
      exact ⟨hS_ev _ ht, hinj ((hcan _ ht).trans hct)⟩
    · rintro ⟨hev, hto⟩
      refine ⟨g f, ⟨hS f hev, ?_⟩, rfl⟩
      rw [← hto]; exact (hcan _ (hS f hev)).symm
  · intro t1 _ t2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)

lemma allEven6List_len : allEven6List.length = 130 := by decide

lemma col_lt_of_all {rows : List SpTerm} {B : ℕ}
    (h : rows.all (fun p => decide (p.col < B)) = true) :
    ∀ p ∈ rows, p.col < B := fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

/-! ### Part 2: Fast Integer Polynomial Product `polyProdZ` (6/7-step bridge to `polyCoeffRe`) -/

def stepPoly5Tab (tabZ : Fin 5 → Fin 5 → ℤ × ℤ) (a : Fin 5)
    (poly : List (Tuple5 × (ℤ × ℤ))) : List (Tuple5 × (ℤ × ℤ)) :=
  poly.foldl (fun acc (t, pv) =>
    (List.finRange 5).foldl (fun acc2 b =>
      let w := tabZ a b
      if w == (0, 0) then acc2
      else insertPoly5 (tuple5Add1 t b) (zPairMul pv w) acc2) acc) []

def polyProdZ (tabZ : Fin 5 → Fin 5 → ℤ × ℤ) : List (Fin 5) → List (Tuple5 × (ℤ × ℤ))
  | [] => [((0, 0, 0, 0, 0), (1, 0))]
  | a :: tl => stepPoly5Tab tabZ a (polyProdZ tabZ tl)

lemma evalPoly5_stepPoly5Tab (tabZ : Fin 5 → Fin 5 → ℤ × ℤ) (F : Tuple5 → ℂ) (a : Fin 5)
    (poly : List (Tuple5 × (ℤ × ℤ))) :
    evalPoly5 F (stepPoly5Tab tabZ a poly) =
      evalPoly5 (fun t => ∑ b : Fin 5, zPairToC (tabZ a b) * F (tuple5Add1 t b)) poly := by
  have hinner : ∀ (t : Tuple5) (pv : ℤ × ℤ) (acc : List (Tuple5 × (ℤ × ℤ))),
      evalPoly5 F ((List.finRange 5).foldl (fun acc2 b =>
        let w := tabZ a b
        if w == (0, 0) then acc2
        else insertPoly5 (tuple5Add1 t b) (zPairMul pv w) acc2) acc) =
      zPairToC pv * (∑ b : Fin 5, zPairToC (tabZ a b) * F (tuple5Add1 t b)) + evalPoly5 F acc := by
    intro t pv acc
    have hstep : ∀ (b : Fin 5) (a2 : List (Tuple5 × (ℤ × ℤ))),
        evalPoly5 F (if tabZ a b == (0, 0) then a2
          else insertPoly5 (tuple5Add1 t b) (zPairMul pv (tabZ a b)) a2) =
        zPairToC pv * (zPairToC (tabZ a b) * F (tuple5Add1 t b)) + evalPoly5 F a2 := fun b a2 => by
      by_cases hw : tabZ a b = (0, 0)
      · rw [if_pos (beq_iff_eq.mpr hw), hw]; simp [zPairToC]
      · rw [if_neg (by simp [hw]), evalPoly5_insertPoly5, zPairToC_mul]; ring
    have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, hstep, Fin.sum_univ_five]
    ring
  have hfold : ∀ (l acc : List (Tuple5 × (ℤ × ℤ))),
      evalPoly5 F (l.foldl (fun acc (t, pv) =>
        (List.finRange 5).foldl (fun acc2 b =>
          let w := tabZ a b
          if w == (0, 0) then acc2
          else insertPoly5 (tuple5Add1 t b) (zPairMul pv w) acc2) acc) acc) =
      evalPoly5 (fun t => ∑ b : Fin 5, zPairToC (tabZ a b) * F (tuple5Add1 t b)) l + evalPoly5 F acc := by
    intro l
    induction l with
    | nil => intro acc; simp [evalPoly5]
    | cons hd tl ih =>
        intro acc; rcases hd with ⟨t, pv⟩
        simp only [List.foldl_cons]
        rw [ih, hinner]
        simp only [evalPoly5, List.map_cons, List.sum_cons]; ring
  simpa [stepPoly5Tab, evalPoly5] using hfold poly []

/-- Exact polymorphic bridge: `evalPoly5 F (polyProdZ tabZ (List.ofFn α))` equals
`d ^ n * ∑ f : Fin n → Fin 5, qProdFun tabQ α f * F (funCounts f)`! -/
theorem evalPoly5_polyProdZ {n : ℕ} (tabZ : Fin 5 → Fin 5 → ℤ × ℤ)
    (tabQ : Fin 5 → Fin 5 → ℚ × ℚ) (d : ℂ)
    (hscale : ∀ a b : Fin 5, zPairToC (tabZ a b) = d * qPairToC (tabQ a b))
    (α : Fin n → Fin 5) (F : Tuple5 → ℂ) :
    evalPoly5 F (polyProdZ tabZ (List.ofFn α)) =
      d ^ n * ∑ f : Fin n → Fin 5, qPairToC (qProdFun tabQ α f) * F (funCounts f) := by
  induction n generalizing F with
  | zero =>
      simp only [List.ofFn_zero, polyProdZ, evalPoly5, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, pow_zero, one_mul]
      have hz1 : zPairToC (1, 0) = 1 := by simp [zPairToC]
      rw [hz1, one_mul, Fintype.sum_unique]
      have hq : ∀ f : Fin 0 → Fin 5, qPairToC (qProdFun tabQ α f) = 1 := fun f => by
        rw [qPairToC_qProdFun]; simp
      have hfc : ∀ f : Fin 0 → Fin 5, funCounts f = (0, 0, 0, 0, 0) := fun f => by
        simp [funCounts]
      rw [hq, hfc, one_mul]
  | succ n ih =>
      rw [List.ofFn_succ, polyProdZ, evalPoly5_stepPoly5Tab]
      rw [ih (fun i => α i.succ) (fun t => ∑ b : Fin 5, zPairToC (tabZ (α 0) b) * F (tuple5Add1 t b))]
      let e : (Fin 5 × (Fin n → Fin 5)) ≃ (Fin (n + 1) → Fin 5) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨b, g⟩ => by ext <;> simp
          right_inv := fun f => by funext i; refine Fin.cases (by simp) (fun j => by simp) i }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      rw [pow_succ, mul_assoc]; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfc : funCounts (Fin.cons b g) = tuple5Add1 (funCounts g) b := by
        have hcnt : ∀ k : Fin 5,
            (Finset.univ.filter fun s : Fin (n + 1) => Fin.cons (α := fun _ => Fin 5) b g s = k).card =
            (Finset.univ.filter fun s : Fin n => g s = k).card + if b = k then 1 else 0 := fun k => by
          simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          exact Nat.add_comm _ _
        simp only [funCounts, tuple5Add1, hcnt]
        fin_cases b <;> simp
      have hqp : qPairToC (qProdFun tabQ α (Fin.cons b g)) =
          qPairToC (tabQ (α 0) b) * qPairToC (qProdFun tabQ (fun i => α i.succ) g) := by
        rw [qPairToC_qProdFun, qPairToC_qProdFun, Fin.prod_univ_succ]
        simp [e]
      change qPairToC (qProdFun tabQ (fun i => α i.succ) g) * (zPairToC (tabZ (α 0) b) * F (tuple5Add1 (funCounts g) b)) =
        d * (qPairToC (qProdFun tabQ α (Fin.cons b g)) * F (funCounts (Fin.cons b g)))
      rw [hscale, hfc, hqp]; ring

/-- Real-part specialization of `evalPoly5_polyProdZ` over a covering `Finset Tuple5` `S`! -/
theorem evalPoly5_polyProdZ_re {n : ℕ} (tabZ : Fin 5 → Fin 5 → ℤ × ℤ)
    (tabQ : Fin 5 → Fin 5 → ℚ × ℚ) (d : ℝ)
    (hscale : ∀ a b : Fin 5, zPairToC (tabZ a b) = (d : ℂ) * qPairToC (tabQ a b))
    (α : Fin n → Fin 5) (S : Finset Tuple5)
    (hS : ∀ f : Fin n → Fin 5, (funCounts f).2.2.2.2 % 2 = 0 → funCounts f ∈ S)
    (hodd : ∀ f : Fin n → Fin 5, (funCounts f).2.2.2.2 % 2 = 1 → (qProdFun tabQ α f).1 = 0)
    (F : Tuple5 → ℝ) :
    ((polyProdZ tabZ (List.ofFn α)).map fun p => (p.2.1 : ℝ) * F p.1).sum =
      d ^ n * ∑ t ∈ S, (polyCoeffRe tabQ α t : ℝ) * F t := by
  have hre := congr_arg Complex.re (evalPoly5_polyProdZ tabZ tabQ (d : ℂ) hscale α (fun t => (F t : ℂ)))
  have hlhs : (evalPoly5 (fun t => (F t : ℂ)) (polyProdZ tabZ (List.ofFn α))).re =
      ((polyProdZ tabZ (List.ofFn α)).map fun p => (p.2.1 : ℝ) * F p.1).sum := by
    unfold evalPoly5
    generalize polyProdZ tabZ (List.ofFn α) = l
    induction l with
    | nil => simp
    | cons hd tl ih =>
        rcases hd with ⟨t, z⟩
        simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]
        congr 1
        simp only [zPairToC, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]; ring
  rw [hlhs] at hre
  have hrhs : ((d : ℂ) ^ n * ∑ f : Fin n → Fin 5, qPairToC (qProdFun tabQ α f) * (F (funCounts f) : ℂ)).re =
      d ^ n * ∑ t ∈ S, (polyCoeffRe tabQ α t : ℝ) * F t := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [Complex.re_sum]
    have hterm : ∀ f : Fin n → Fin 5,
        (qPairToC (qProdFun tabQ α f) * (F (funCounts f) : ℂ)).re =
        ((qProdFun tabQ α f).1 : ℝ) * F (funCounts f) := fun f => by
      have hre_q : (qPairToC (qProdFun tabQ α f)).re = ((qProdFun tabQ α f).1 : ℝ) := by
        simp only [qPairToC, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          ← Complex.ofReal_ratCast, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_q]
    simp_rw [hterm]
    -- Group `∑ f : Fin n → Fin 5` by `funCounts f ∈ S`!
    have hfib : (∑ t ∈ S, (polyCoeffRe tabQ α t : ℝ) * F t) =
        ∑ t ∈ S, ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin 5 => funCounts f = t),
          ((qProdFun tabQ α f).1 : ℝ) * F (funCounts f) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [polyCoeffRe, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [hfib, ← Finset.sum_biUnion]
    · symm; refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot => ?_
      have hodd_f : (funCounts f).2.2.2.2 % 2 = 1 := by
        by_contra hne
        have hev : (funCounts f).2.2.2.2 % 2 = 0 := by omega
        exact hnot (Finset.mem_biUnion.mpr ⟨funCounts f, hS f hev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      rw [hodd f hodd_f, Rat.cast_zero, zero_mul]
    · intro t1 _ t2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  rw [hre, hrhs]

/-! ### Part 3: Exact `yIZSparse`, `all6MetaTable`, `diagTriplesTable` -/

def yIZSparse (s1 s2 s3 : Bool) (t : Tuple5) (scale : ℤ) : List SpTerm :=
  [false, true].flatMap fun b1 =>
    [false, true].flatMap fun b2 =>
      [false, true].map fun b3 =>
        let sg : ℤ :=
          (if s1 && b1 then -1 else 1) *
          (if s2 && b2 then -1 else 1) *
          (if s3 && b3 then -1 else 1)
        ⟨(vTriple b1 b2 b3 t).1, scale * sg⟩

lemma evalSparse_yIZSparse (s1 s2 s3 : Bool) (t : Tuple5) (scale : ℤ)
    (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) :
    evalSparse (yIZSparse s1 s2 s3 t scale) (xFullNat P) =
      (scale : ℝ) * ∑ col : Fin 375, (yIZCoeff s1 s2 s3 t col : ℝ) * xFull P col := by
  have hsum_yIZ : (∑ col : Fin 375, (yIZCoeff s1 s2 s3 t col : ℝ) * xFull P col) =
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (((if s1 && b1 then (-1 : ℤ) else 1) *
          (if s2 && b2 then (-1 : ℤ) else 1) *
          (if s3 && b3 then (-1 : ℤ) else 1) : ℤ) : ℝ) * xFull P (vTriple b1 b2 b3 t) := by
    unfold yIZCoeff
    have hpush : ∀ col : Fin 375,
        ((∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          if vTriple b1 b2 b3 t = col then
            (if s1 && b1 then (-1 : ℚ) else 1) * (if s2 && b2 then -1 else 1) * (if s3 && b3 then -1 else 1)
          else 0 : ℚ) : ℝ) * xFull P col =
        ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          if vTriple b1 b2 b3 t = col then
            (((if s1 && b1 then (-1 : ℤ) else 1) *
              (if s2 && b2 then (-1 : ℤ) else 1) *
              (if s3 && b3 then (-1 : ℤ) else 1) : ℤ) : ℝ) * xFull P col
          else 0 := fun col => by
      simp only [Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b3 _ => ?_
      split_ifs <;> simp
    trans (∑ col : Fin 375, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        if vTriple b1 b2 b3 t = col then
          (((if s1 && b1 then (-1 : ℤ) else 1) *
            (if s2 && b2 then (-1 : ℤ) else 1) *
            (if s3 && b3 then (-1 : ℤ) else 1) : ℤ) : ℝ) * xFull P col
        else 0)
    · exact sum_congr_univ _ _ hpush
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b3 _ => ?_
    rw [Finset.sum_eq_single (vTriple b1 b2 b3 t)]
    · rw [if_pos rfl]
    · intro col _ hne; exact if_neg (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_yIZ]
  simp only [yIZSparse, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, evalSparse, xFullNat_fin,
    Fintype.sum_bool, Int.cast_mul, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  ring

def computeAll6Meta (t : Tuple5) : All6Meta :=
  ⟨(toS3Idx6 t).1,
   (vTriple false false false t).1, (vTriple false false true t).1,
   (vTriple false true false t).1, (vTriple true false false t).1,
   (vTriple false true true t).1, (vTriple true false true t).1,
   (vTriple true true false t).1, (vTriple true true true t).1,
   t.2.1 + t.2.2.1 + t.2.2.2.2, t.2.1 + t.2.2.2.1 + t.2.2.2.2, t.2.2.1 + t.2.2.2.1 + t.2.2.2.2⟩

theorem all6MetaTable_eq : all6MetaTable = allEven6List.map computeAll6Meta := by decide

def computeDiagTriple (w : ℕ) : DiagTriple :=
  let tw := (6 - w, w, 0, 0, 0)
  ⟨(vTriple false false false tw).1, (vTriple false false true tw).1,
   (vTriple false true false tw).1, (vTriple false true true tw).1,
   (vTriple true true false tw).1, (vTriple true true true tw).1⟩

theorem diagTriplesTable_eq : diagTriplesTable = (List.range 7).map computeDiagTriple := by decide

/-! ### Part 4: `x7MapTable`, `xT1MapTable`, `xTrestMapTable`, `aiTable`, `azTable`, `s0_0Table` -/

def computeX7RowRaw (c : Fin 56) : List SpTerm :=
  let t := canonTuple7 c
  let (n0, n1, n2, n3, n4) := t
  let den := multinom5 t
  let r0 : List SpTerm :=
    if n0 ≥ 1 then yIZSparse false false false (n0 - 1, n1, n2, n3, n4) (n0 : ℤ) else []
  let r1 : List SpTerm :=
    if n1 ≥ 1 then
      let m := (n0, n1 - 1, n2, n3, n4)
      let sgn : ℤ := if (n4 / 2) % 2 = 1 then -1 else 1
      let gcf : ℤ := (56 * 2 * (gmult m : ℤ) / (den : ℤ)) * sgn
      yIZSparse true true false m (n1 : ℤ) ++ [⟨(vXX m).1, gcf⟩]
    else []
  let r2 : List SpTerm :=
    if n2 ≥ 1 then
      let m := (n0, n1, n2 - 1, n3, n4)
      let msw := (m.1, m.2.2.1, m.2.1, m.2.2.2.1, m.2.2.2.2)
      let sgn : ℤ := if (n4 / 2) % 2 = 1 then -1 else 1
      let gcf : ℤ := (56 * 2 * (gmult msw : ℤ) / (den : ℤ)) * sgn
      yIZSparse true false true m (n2 : ℤ) ++ [⟨(vXX msw).1, gcf⟩]
    else []
  let r3 : List SpTerm :=
    if n3 ≥ 1 then
      let m := (n0, n1, n2, n3 - 1, n4)
      let msw := (m.1, m.2.2.2.1, m.2.2.1, m.2.1, m.2.2.2.2)
      let sgn : ℤ := if (n4 / 2) % 2 = 1 then -1 else 1
      let gcf : ℤ := (56 * 2 * (gmult msw : ℤ) / (den : ℤ)) * sgn
      yIZSparse false true true m (n3 : ℤ) ++ [⟨(vXX msw).1, gcf⟩]
    else []
  let r4 : List SpTerm :=
    if n4 ≥ 1 then
      let m4 := n4 - 1
      let sgn : ℤ := if ((m4 + 1) / 2) % 2 = 1 then -1 else 1
      let mA := (n0, n1, n2, n3, m4)
      let mB := (n0, n3, n1, n2, m4)
      let mC := (n0, n2, n3, n1, m4)
      [⟨(vXY mA).1, (56 * 2 * (gmult mA : ℤ) / (den : ℤ)) * sgn⟩,
       ⟨(vXY mB).1, (56 * 2 * (gmult mB : ℤ) / (den : ℤ)) * sgn⟩,
       ⟨(vXY mC).1, (56 * 2 * (gmult mC : ℤ) / (den : ℤ)) * sgn⟩]
    else []
  r0 ++ r1 ++ r2 ++ r3 ++ r4

lemma computeX7RowRaw_exact_div :
    (List.finRange 56).all (fun c =>
      let (n0, n1, n2, n3, n4) := canonTuple7 c
      let den := multinom5 (n0, n1, n2, n3, n4)
      let ok0 := decide (n0 = 0) || decide (56 * multinom5 (n0 - 1, n1, n2, n3, n4) = 8 * den * n0)
      let ok1 := decide (n1 = 0) || decide (56 * multinom5 (n0, n1 - 1, n2, n3, n4) = 8 * den * n1 ∧
          (56 * 2 * gmult (n0, n1 - 1, n2, n3, n4)) % den = 0)
      let ok2 := decide (n2 = 0) || decide (56 * multinom5 (n0, n1, n2 - 1, n3, n4) = 8 * den * n2 ∧
          (56 * 2 * gmult (n0, n2 - 1, n1, n3, n4)) % den = 0)
      let ok3 := decide (n3 = 0) || decide (56 * multinom5 (n0, n1, n2, n3 - 1, n4) = 8 * den * n3 ∧
          (56 * 2 * gmult (n0, n3 - 1, n2, n1, n4)) % den = 0)
      let ok4 := decide (n4 = 0) || decide (
          (56 * 2 * gmult (n0, n1, n2, n3, n4 - 1)) % den = 0 ∧
          (56 * 2 * gmult (n0, n3, n1, n2, n4 - 1)) % den = 0 ∧
          (56 * 2 * gmult (n0, n2, n3, n1, n4 - 1)) % den = 0)
      decide (den ≠ 0) && ok0 && ok1 && ok2 && ok3 && ok4) = true := by decide

lemma x7MapTable_equiv :
    (List.finRange 56).all (fun c =>
      let r1 := x7MapTable.getD c.1 []
      r1.all (fun p => decide (p.col < 375)) &&
      decide (canonSparse r1 = canonSparse (computeX7RowRaw c))) = true := by decide

theorem evalSparse_x7MapTable (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (c : Fin 56) :
    evalSparse (x7MapTable.getD c.1 []) (xFullNat P) = 56 * canonMoment7 P c := by
  have heq := List.all_eq_true.mp x7MapTable_equiv c (List.mem_finRange c)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  rw [evalSparse_eq_of_canonSparse heq.2, canonMoment7_eq_x7Map P c]
  have hdiv := List.all_eq_true.mp computeX7RowRaw_exact_div c (List.mem_finRange c)
  rcases ht : canonTuple7 c with ⟨n0, n1, n2, n3, n4⟩
  rw [ht] at hdiv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdiv
  rcases hdiv with ⟨⟨⟨⟨⟨hden0, hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩
  set den := multinom5 (n0, n1, n2, n3, n4)
  have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
  have hcast_div : ∀ a : ℕ, a % den = 0 → (((a : ℤ) / (den : ℤ) : ℤ) : ℝ) = (a : ℝ) / (den : ℝ) := by
    intro a ha
    have hmul : den * (a / den) = a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)
    have hzq : ((a : ℤ) / (den : ℤ)) = ((a / den : ℕ) : ℤ) := by
      have h1 : (a : ℤ) = (den : ℤ) * ((a / den : ℕ) : ℤ) := by exact_mod_cast hmul.symm
      rw [h1, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hden0)]
    rw [hzq, Int.cast_natCast, eq_div_iff hdenR, mul_comm]; exact_mod_cast hmul
  have hcast_m : ∀ (m : Tuple5) (ni : ℕ), 56 * multinom5 m = 8 * den * ni →
      (ni : ℝ) = 56 * ((multinom5 m : ℝ) / 8) / (den : ℝ) := fun m ni hm => by
    rw [eq_div_iff hdenR]
    have hR : (56 : ℝ) * (multinom5 m : ℝ) = 8 * (den : ℝ) * (ni : ℝ) := by exact_mod_cast hm
    linarith only [hR]
  have hsum_single : ∀ (idx : Fin 375) (v : ℝ),
      (∑ col : Fin 375, (if idx = col then v else 0) * xFull P col) = v * xFull P idx := fun idx v => by
    rw [Finset.sum_eq_single idx]
    · simp
    · intro col _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold computeX7RowRaw x7MapCoeff
  simp only [ht, evalSparse_append, Finset.mul_sum]
  have hrhs_split : ∀ (f0 f1 f2 f3 f4 : Fin 375 → ℚ),
      (∑ col : Fin 375, 56 * ((((f0 col + f1 col + f2 col + f3 col + f4 col) / (den : ℚ) : ℚ) : ℝ) * xFull P col)) =
      (56 / (den : ℝ)) * (∑ col : Fin 375, (f0 col : ℝ) * xFull P col) +
      (56 / (den : ℝ)) * (∑ col : Fin 375, (f1 col : ℝ) * xFull P col) +
      (56 / (den : ℝ)) * (∑ col : Fin 375, (f2 col : ℝ) * xFull P col) +
      (56 / (den : ℝ)) * (∑ col : Fin 375, (f3 col : ℝ) * xFull P col) +
      (56 / (den : ℝ)) * (∑ col : Fin 375, (f4 col : ℝ) * xFull P col) := fun f0 f1 f2 f3 f4 => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun col _ => ?_
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast]; ring
  rw [hrhs_split]
  have he0 : evalSparse (if 1 ≤ n0 then yIZSparse false false false (n0 - 1, n1, n2, n3, n4) ↑n0 else []) (xFullNat P) =
      56 / (den : ℝ) * ∑ col : Fin 375, ((if 1 ≤ n0 then (multinom5 (n0 - 1, n1, n2, n3, n4) : ℚ) / 8 *
        yIZCoeff false false false (n0 - 1, n1, n2, n3, n4) col else 0 : ℚ) : ℝ) * xFull P col := by
    by_cases h : 1 ≤ n0
    · rw [if_pos h, evalSparse_yIZSparse, Int.cast_natCast]
      have hm := hd0.resolve_left (by omega)
      simp only [if_pos h, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc, ← Finset.mul_sum]
      rw [hcast_m _ n0 hm]; ring
    · simp [if_neg h, evalSparse]
  have he1 : evalSparse (if 1 ≤ n1 then
        yIZSparse true true false (n0, n1 - 1, n2, n3, n4) ↑n1 ++
        [⟨(vXX (n0, n1 - 1, n2, n3, n4)).1,
          56 * 2 * ↑(gmult (n0, n1 - 1, n2, n3, n4)) / ↑den * if n4 / 2 % 2 = 1 then -1 else 1⟩]
      else []) (xFullNat P) =
      56 / (den : ℝ) * ∑ col : Fin 375, ((if 1 ≤ n1 then
        (multinom5 (n0, n1 - 1, n2, n3, n4) : ℚ) / 8 * yIZCoeff true true false (n0, n1 - 1, n2, n3, n4) col +
        if vXX (n0, n1 - 1, n2, n3, n4) = col then
          2 * (if n4 / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n1 - 1, n2, n3, n4) : ℚ)
        else 0 else 0 : ℚ) : ℝ) * xFull P col := by
    by_cases h : 1 ≤ n1
    · obtain ⟨hm, hgm⟩ := hd1.resolve_left (by omega)
      rw [if_pos h, evalSparse_append, evalSparse_yIZSparse, evalSparse, evalSparse, add_zero,
        xFullNat_fin, Int.cast_natCast, Int.cast_mul]
      have hgm' : ((56 * 2 * (gmult (n0, n1 - 1, n2, n3, n4) : ℤ) / (den : ℤ) : ℤ) : ℝ) =
          ((56 * 2 * gmult (n0, n1 - 1, n2, n3, n4) : ℕ) : ℝ) / (den : ℝ) := by
        simpa [Nat.cast_mul] using hcast_div (56 * 2 * gmult (n0, n1 - 1, n2, n3, n4)) hgm
      rw [hgm']
      simp only [if_pos h, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [mul_add]; apply congr_arg₂ (· + ·)
      · simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc, ← Finset.mul_sum]
        rw [hcast_m _ n1 hm]; ring
      · have hs : ∀ col : Fin 375,
            ((if vXX (n0, n1 - 1, n2, n3, n4) = col then
              2 * (if n4 / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n1 - 1, n2, n3, n4) : ℚ) else 0 : ℚ) : ℝ) * xFull P col =
            (if vXX (n0, n1 - 1, n2, n3, n4) = col then
              2 * (if n4 / 2 % 2 = 1 then (-1 : ℝ) else 1) * (gmult (n0, n1 - 1, n2, n3, n4) : ℝ) else 0) * xFull P col :=
          fun col => by split_ifs <;> simp
        rw [sum_congr_univ _ _ hs, hsum_single]
        push_cast; split_ifs <;> ring
    · simp [if_neg h, evalSparse]
  have he2 : evalSparse (if 1 ≤ n2 then
        yIZSparse true false true (n0, n1, n2 - 1, n3, n4) ↑n2 ++
        [⟨(vXX (n0, n2 - 1, n1, n3, n4)).1,
          56 * 2 * ↑(gmult (n0, n2 - 1, n1, n3, n4)) / ↑den * if n4 / 2 % 2 = 1 then -1 else 1⟩]
      else []) (xFullNat P) =
      56 / (den : ℝ) * ∑ col : Fin 375, ((if 1 ≤ n2 then
        (multinom5 (n0, n1, n2 - 1, n3, n4) : ℚ) / 8 * yIZCoeff true false true (n0, n1, n2 - 1, n3, n4) col +
        if vXX (n0, n2 - 1, n1, n3, n4) = col then
          2 * (if n4 / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n2 - 1, n1, n3, n4) : ℚ)
        else 0 else 0 : ℚ) : ℝ) * xFull P col := by
    by_cases h : 1 ≤ n2
    · obtain ⟨hm, hgm⟩ := hd2.resolve_left (by omega)
      rw [if_pos h, evalSparse_append, evalSparse_yIZSparse, evalSparse, evalSparse, add_zero,
        xFullNat_fin, Int.cast_natCast, Int.cast_mul]
      have hgm' : ((56 * 2 * (gmult (n0, n2 - 1, n1, n3, n4) : ℤ) / (den : ℤ) : ℤ) : ℝ) =
          ((56 * 2 * gmult (n0, n2 - 1, n1, n3, n4) : ℕ) : ℝ) / (den : ℝ) := by
        simpa [Nat.cast_mul] using hcast_div (56 * 2 * gmult (n0, n2 - 1, n1, n3, n4)) hgm
      rw [hgm']
      simp only [if_pos h, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [mul_add]; apply congr_arg₂ (· + ·)
      · simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc, ← Finset.mul_sum]
        rw [hcast_m _ n2 hm]; ring
      · have hs : ∀ col : Fin 375,
            ((if vXX (n0, n2 - 1, n1, n3, n4) = col then
              2 * (if n4 / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n2 - 1, n1, n3, n4) : ℚ) else 0 : ℚ) : ℝ) * xFull P col =
            (if vXX (n0, n2 - 1, n1, n3, n4) = col then
              2 * (if n4 / 2 % 2 = 1 then (-1 : ℝ) else 1) * (gmult (n0, n2 - 1, n1, n3, n4) : ℝ) else 0) * xFull P col :=
          fun col => by split_ifs <;> simp
        rw [sum_congr_univ _ _ hs, hsum_single]
        push_cast; split_ifs <;> ring
    · simp [if_neg h, evalSparse]
  have he3 : evalSparse (if 1 ≤ n3 then
        yIZSparse false true true (n0, n1, n2, n3 - 1, n4) ↑n3 ++
        [⟨(vXX (n0, n3 - 1, n2, n1, n4)).1,
          56 * 2 * ↑(gmult (n0, n3 - 1, n2, n1, n4)) / ↑den * if n4 / 2 % 2 = 1 then -1 else 1⟩]
      else []) (xFullNat P) =
      56 / (den : ℝ) * ∑ col : Fin 375, ((if 1 ≤ n3 then
        (multinom5 (n0, n1, n2, n3 - 1, n4) : ℚ) / 8 * yIZCoeff false true true (n0, n1, n2, n3 - 1, n4) col +
        if vXX (n0, n3 - 1, n2, n1, n4) = col then
          2 * (if n4 / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n3 - 1, n2, n1, n4) : ℚ)
        else 0 else 0 : ℚ) : ℝ) * xFull P col := by
    by_cases h : 1 ≤ n3
    · obtain ⟨hm, hgm⟩ := hd3.resolve_left (by omega)
      rw [if_pos h, evalSparse_append, evalSparse_yIZSparse, evalSparse, evalSparse, add_zero,
        xFullNat_fin, Int.cast_natCast, Int.cast_mul]
      have hgm' : ((56 * 2 * (gmult (n0, n3 - 1, n2, n1, n4) : ℤ) / (den : ℤ) : ℤ) : ℝ) =
          ((56 * 2 * gmult (n0, n3 - 1, n2, n1, n4) : ℕ) : ℝ) / (den : ℝ) := by
        simpa [Nat.cast_mul] using hcast_div (56 * 2 * gmult (n0, n3 - 1, n2, n1, n4)) hgm
      rw [hgm']
      simp only [if_pos h, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [mul_add]; apply congr_arg₂ (· + ·)
      · simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc, ← Finset.mul_sum]
        rw [hcast_m _ n3 hm]; ring
      · have hs : ∀ col : Fin 375,
            ((if vXX (n0, n3 - 1, n2, n1, n4) = col then
              2 * (if n4 / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n3 - 1, n2, n1, n4) : ℚ) else 0 : ℚ) : ℝ) * xFull P col =
            (if vXX (n0, n3 - 1, n2, n1, n4) = col then
              2 * (if n4 / 2 % 2 = 1 then (-1 : ℝ) else 1) * (gmult (n0, n3 - 1, n2, n1, n4) : ℝ) else 0) * xFull P col :=
          fun col => by split_ifs <;> simp
        rw [sum_congr_univ _ _ hs, hsum_single]
        push_cast; split_ifs <;> ring
    · simp [if_neg h, evalSparse]
  have he4 : evalSparse (if 1 ≤ n4 then
        [⟨(vXY (n0, n1, n2, n3, n4 - 1)).1,
          56 * 2 * ↑(gmult (n0, n1, n2, n3, n4 - 1)) / ↑den * if (n4 - 1 + 1) / 2 % 2 = 1 then -1 else 1⟩,
         ⟨(vXY (n0, n3, n1, n2, n4 - 1)).1,
          56 * 2 * ↑(gmult (n0, n3, n1, n2, n4 - 1)) / ↑den * if (n4 - 1 + 1) / 2 % 2 = 1 then -1 else 1⟩,
         ⟨(vXY (n0, n2, n3, n1, n4 - 1)).1,
          56 * 2 * ↑(gmult (n0, n2, n3, n1, n4 - 1)) / ↑den * if (n4 - 1 + 1) / 2 % 2 = 1 then -1 else 1⟩]
      else []) (xFullNat P) =
      56 / (den : ℝ) * ∑ col : Fin 375, ((if 1 ≤ n4 then
        (if vXY (n0, n1, n2, n3, n4 - 1) = col then
          2 * (if (n4 - 1 + 1) / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n1, n2, n3, n4 - 1) : ℚ) else 0) +
        (if vXY (n0, n3, n1, n2, n4 - 1) = col then
          2 * (if (n4 - 1 + 1) / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n3, n1, n2, n4 - 1) : ℚ) else 0) +
        (if vXY (n0, n2, n3, n1, n4 - 1) = col then
          2 * (if (n4 - 1 + 1) / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult (n0, n2, n3, n1, n4 - 1) : ℚ) else 0)
        else 0 : ℚ) : ℝ) * xFull P col := by
    by_cases h : 1 ≤ n4
    · obtain ⟨hgA, hgB, hgC⟩ := hd4.resolve_left (by omega)
      rw [if_pos h, evalSparse, evalSparse, evalSparse, evalSparse, add_zero,
        xFullNat_fin, xFullNat_fin, xFullNat_fin, Int.cast_mul, Int.cast_mul, Int.cast_mul]
      have hA : ((56 * 2 * (gmult (n0, n1, n2, n3, n4 - 1) : ℤ) / (den : ℤ) : ℤ) : ℝ) =
          ((56 * 2 * gmult (n0, n1, n2, n3, n4 - 1) : ℕ) : ℝ) / (den : ℝ) := by
        simpa [Nat.cast_mul] using hcast_div (56 * 2 * gmult (n0, n1, n2, n3, n4 - 1)) hgA
      have hB : ((56 * 2 * (gmult (n0, n3, n1, n2, n4 - 1) : ℤ) / (den : ℤ) : ℤ) : ℝ) =
          ((56 * 2 * gmult (n0, n3, n1, n2, n4 - 1) : ℕ) : ℝ) / (den : ℝ) := by
        simpa [Nat.cast_mul] using hcast_div (56 * 2 * gmult (n0, n3, n1, n2, n4 - 1)) hgB
      have hC : ((56 * 2 * (gmult (n0, n2, n3, n1, n4 - 1) : ℤ) / (den : ℤ) : ℤ) : ℝ) =
          ((56 * 2 * gmult (n0, n2, n3, n1, n4 - 1) : ℕ) : ℝ) / (den : ℝ) := by
        simpa [Nat.cast_mul] using hcast_div (56 * 2 * gmult (n0, n2, n3, n1, n4 - 1)) hgC
      rw [hA, hB, hC]
      simp only [if_pos h, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      have h1 : ∀ (m : Tuple5),
          (∑ col : Fin 375, ((if vXY m = col then
            2 * (if (n4 - 1 + 1) / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult m : ℚ) else 0 : ℚ) : ℝ) * xFull P col) =
          2 * (if (n4 - 1 + 1) / 2 % 2 = 1 then (-1 : ℝ) else 1) * (gmult m : ℝ) * xFull P (vXY m) := fun m => by
        have hs : ∀ col : Fin 375,
            ((if vXY m = col then 2 * (if (n4 - 1 + 1) / 2 % 2 = 1 then (-1 : ℚ) else 1) * (gmult m : ℚ) else 0 : ℚ) : ℝ) * xFull P col =
            (if vXY m = col then 2 * (if (n4 - 1 + 1) / 2 % 2 = 1 then (-1 : ℝ) else 1) * (gmult m : ℝ) else 0) * xFull P col :=
          fun col => by split_ifs <;> simp
        simp_rw [hs]; exact hsum_single (vXY m) _
      rw [h1, h1, h1]; push_cast; split_ifs <;> ring
    · simp [if_neg h, evalSparse]
  rw [he0, he1, he2, he3, he4]

lemma xT1MapTable_equiv :
    (List.finRange 39).all (fun m =>
      let r1 := xT1MapTable.getD m.1 []
      r1.all (fun p => decide (p.col < 375)) &&
      decide (canonSparse r1 = canonSparse (yIZSparse false false false (s3Tuple6 m) 1))) = true := by decide

theorem evalSparse_xT1MapTable (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (m : Fin 39) :
    evalSparse (xT1MapTable.getD m.1 []) (xFullNat P) = normMoment (T1 P) (s3Tuple6 m) := by
  have heq := List.all_eq_true.mp xT1MapTable_equiv m (List.mem_finRange m)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  rw [evalSparse_eq_of_canonSparse heq.2, evalSparse_yIZSparse, normMoment_T1_eq_xT1Map P m]
  simp [xT1MapCoeff]

lemma xTrestMapTable_equiv :
    (List.finRange 39).all (fun m =>
      let (m0, m1, m2, m3, m4) := s3Tuple6 m
      let c7 := toC7 (m0 + 1, m1, m2, m3, m4)
      let r1 := xTrestMapTable.getD m.1 []
      let r2 := (x7MapTable.getD c7.1 []) ++ ((xT1MapTable.getD m.1 []).map fun p => ⟨p.col, -p.val⟩)
      r1.all (fun p => decide (p.col < 375)) &&
      decide (canonSparse r1 = canonSparse r2)) = true := by decide

theorem evalSparse_xTrestMapTable (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (m : Fin 39) :
    evalSparse (xTrestMapTable.getD m.1 []) (xFullNat P) =
      6 * ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) := by
  have heq := List.all_eq_true.mp xTrestMapTable_equiv m (List.mem_finRange m)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  rcases hm : s3Tuple6 m with ⟨m0, m1, m2, m3, m4⟩
  set c7 := toC7 (m0 + 1, m1, m2, m3, m4)
  rw [hm] at heq
  rw [evalSparse_eq_of_canonSparse heq.2, evalSparse_append]
  have hneg : evalSparse ((xT1MapTable.getD m.1 []).map fun p => ⟨p.col, -p.val⟩) (xFullNat P) =
      -evalSparse (xT1MapTable.getD m.1 []) (xFullNat P) := by
    have hs := evalSparse_scale (-1) (xT1MapTable.getD m.1 []) (xFullNat P)
    simpa using hs
  rw [hneg, evalSparse_x7MapTable P c7, evalSparse_xT1MapTable P m,
    ← hm, avg_normMoment_Trest_eq_xTrestMap P m, canonMoment7_eq_x7Map P c7, normMoment_T1_eq_xT1Map P m]
  simp only [xTrestMapCoeff, hm, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
    sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

lemma aiAzTable_equiv :
    (List.finRange 7).all (fun w =>
      let ti := (6 - w.1, w.1, 0, 0, 0)
      let c := (Nat.choose 6 w.1 : ℤ)
      let ri := aiTable.getD w.1 []
      let rz := azTable.getD w.1 []
      ri.all (fun p => decide (p.col < 375)) &&
      rz.all (fun p => decide (p.col < 375)) &&
      decide (canonSparse ri = canonSparse (yIZSparse false false false ti c)) &&
      decide (canonSparse rz = canonSparse (yIZSparse true true false ti c))) = true := by decide

theorem evalSparse_aiTable {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (w : Fin 7) :
    evalSparse (aiTable.getD w.1 []) (xFullNat P) = 208 * weightAI P w.1 := by
  have heq := List.all_eq_true.mp aiAzTable_equiv w (List.mem_finRange w)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  rw [evalSparse_eq_of_canonSparse heq.1.2, evalSparse_yIZSparse,
    weightAI_eq_xFull hA (Nat.le_of_lt_succ w.2)]
  simp only [aiRowCoeff, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc,
    ← Finset.mul_sum, Int.cast_natCast]
  ring

theorem evalSparse_azTable {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (w : Fin 7) :
    evalSparse (azTable.getD w.1 []) (xFullNat P) = 208 * weightAZ P w.1 := by
  have heq := List.all_eq_true.mp aiAzTable_equiv w (List.mem_finRange w)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  rw [evalSparse_eq_of_canonSparse heq.2, evalSparse_yIZSparse,
    weightAZ_eq_xFull hA (Nat.le_of_lt_succ w.2)]
  simp only [azRowCoeff, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc,
    ← Finset.mul_sum, Int.cast_natCast]
  ring

def computeS0_0Raw : List SpTerm :=
  (List.finRange 7).flatMap fun i =>
    let sg : ℤ := if i.1 % 2 = 1 then -1 else 1
    let sc : ℤ := sg * krawtchouk 0 i.1 6
    ((aiTable.getD i.1 []).map fun p => ⟨p.col, sc * p.val⟩) ++
    ((azTable.getD i.1 []).map fun p => ⟨p.col, (-sc) * p.val⟩) ++
    [⟨(vAXY i).1, (-sc) * 208⟩]

lemma s0_0Table_equiv :
    s0_0Table.all (fun p => decide (p.col < 375)) &&
    decide (canonSparse s0_0Table = canonSparse computeS0_0Raw) = true := by decide

theorem evalSparse_s0_0Table_nonneg {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    0 ≤ evalSparse s0_0Table (xFullNat P) := by
  have heq := s0_0Table_equiv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  rw [evalSparse_eq_of_canonSparse heq.2]
  unfold computeS0_0Raw
  rw [evalSparse_flatMap, list_sum_map_finRange]
  have hk0 : ∀ i : Fin 7, krawtchouk 0 i.1 6 = 1 := by decide
  have hterm : ∀ i : Fin 7,
      evalSparse (((aiTable.getD i.1 []).map fun p => ⟨p.col, (if i.1 % 2 = 1 then -1 else 1) * krawtchouk 0 i.1 6 * p.val⟩) ++
        ((azTable.getD i.1 []).map fun p => ⟨p.col, -((if i.1 % 2 = 1 then -1 else 1) * krawtchouk 0 i.1 6) * p.val⟩) ++
        [⟨(vAXY i).1, -((if i.1 % 2 = 1 then -1 else 1) * krawtchouk 0 i.1 6) * 208⟩]) (xFullNat P) =
      208 * (((-1 : ℝ) ^ i.1) * (weightAI P i.1 - weightAZ P i.1 - weightAXY P i.1)) := fun i => by
    rw [evalSparse_append, evalSparse_append, evalSparse_scale, evalSparse_scale, evalSparse, evalSparse,
      add_zero, evalSparse_aiTable hA i, evalSparse_azTable hA i, xFullNat_fin, xFull_vAXY P i, hk0 i]
    have hsg : ((if i.1 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = (-1 : ℝ) ^ i.1 := by
      rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hm : i.1 % 2 ≠ 1 := by omega
        rw [if_neg hm, hk, show k + k = 2 * k by omega, pow_mul]; norm_num
      · have hm : i.1 % 2 = 1 := by omega
        rw [if_pos hm, hk, pow_succ, pow_mul]; norm_num
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one, hsg]; ring
  have hsum_all : (∑ i : Fin 7,
      evalSparse (((aiTable.getD i.1 []).map fun p => ⟨p.col, (if i.1 % 2 = 1 then -1 else 1) * krawtchouk 0 i.1 6 * p.val⟩) ++
        ((azTable.getD i.1 []).map fun p => ⟨p.col, -((if i.1 % 2 = 1 then -1 else 1) * krawtchouk 0 i.1 6) * p.val⟩) ++
        [⟨(vAXY i).1, -((if i.1 % 2 = 1 then -1 else 1) * krawtchouk 0 i.1 6) * 208⟩]) (xFullNat P)) =
      208 * ∑ i ∈ Finset.range 7, ((-1 : ℝ) ^ i) * (weightAI P i - weightAZ P i - weightAXY P i) := by
    rw [sum_congr_univ _ _ hterm, ← Finset.mul_sum]
    exact congr_arg (208 * ·)
      (Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℝ) ^ i) * (weightAI P i - weightAZ P i - weightAXY P i)) 7)
  rw [hsum_all]
  have hS0 := ineq_S0_0 hA
  generalize (∑ i ∈ Finset.range 7, ((-1 : ℝ) ^ i) * (weightAI P i - weightAZ P i - weightAXY P i)) = S at hS0 ⊢
  linarith only [hS0]

/-! ### Part 5: `eq7Table56` (23 56-var Equalities) & `rt6Table39` (2 39-var Trace Rows) -/

private lemma zPairToC_rSW2Z_eq (a b : Fin 5) :
    zPairToC (rSW2Z a b) = ((2 : ℝ) : ℂ) * qPairToC (rSWQ a b) := by
  fin_cases a <;> fin_cases b <;> simp [rSW2Z, rSWQ, zPairToC, qPairToC] <;> ring

def computeEq7Row56Raw (e : Fin 23) : List SpTerm :=
  if e.1 < 8 then
    ((polyProdZ rSW2Z (List.ofFn (idemPattern e.1))).map fun p => ⟨(toC7 p.1).1, 832 * p.2.1⟩) ++
    [⟨(toC7 (funCounts (idemPattern e.1))).1, -4096⟩]
  else if e.1 < 15 then
    let α := klPattern 1 (e.1 - 8)
    ((polyProdZ rSW2Z (List.ofFn α)).map fun p => ⟨(toC7 p.1).1, 832 * p.2.1⟩) ++
    [⟨(toC7 (funCounts α)).1, -4096⟩]
  else if e.1 < 22 then
    let α := klPattern 2 (e.1 - 15)
    ((polyProdZ rSW2Z (List.ofFn α)).map fun p => ⟨(toC7 p.1).1, 832 * p.2.1⟩) ++
    [⟨(toC7 (funCounts α)).1, -4096⟩]
  else
    ((polyProdZ rCY4Z (List.ofFn alpha7_kl2)).map fun p => ⟨(toC7 p.1).1, 676 * p.2.1⟩) ++
    [⟨(toC7 (5, 0, 1, 1, 0)).1, -16384⟩]

set_option maxHeartbeats 800000 in
lemma eq7Table56_equiv :
    (List.finRange 23).all (fun e =>
      let r1 := eq7Table56.getD e.1 []
      let sc : ℤ := if e.1 = 22 then 4 else 1
      r1.all (fun p => decide (p.col < 56)) &&
      decide (canonSparse (r1.map fun p => ⟨p.col, sc * p.val⟩) = canonSparse (computeEq7Row56Raw e))) = true := by decide

private lemma eval_lifted_rSW_eq7 {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 26 P) (α : Fin 7 → Fin 5)
    (hα4 : ∀ s : Fin 7, α s ≠ 4)
    (hα1 : (Finset.univ.filter fun s : Fin 7 => α s ≠ 0 ∧ α s ≠ 3).card ≤ 1) :
    evalSparse (((polyProdZ rSW2Z (List.ofFn α)).map fun p => ⟨(toC7 p.1).1, 832 * p.2.1⟩) ++
      [⟨(toC7 (funCounts α)).1, -4096⟩]) (canonMoment7Nat P) = 0 := by
  rw [evalSparse_append, evalSparse_map_spTerm, evalSparse, evalSparse, add_zero, canonMoment7Nat_fin]
  have hodd : ∀ f : Fin 7 → Fin 5, (funCounts f).2.2.2.2 % 2 = 1 → (qProdFun rSWQ α f).1 = 0 :=
    qProdFun_rSW_odd_zero_ne4 α hα4
  have hpoly := evalPoly5_polyProdZ_re rSW2Z rSWQ 2 zPairToC_rSW2Z_eq α allEven7
    (fun f hf => mem_allEven7_of_sum7 (tuple5Sum_funCounts f) hf) hodd
    (fun t => canonMoment7 P (toC7 t))
  have hmap : ((polyProdZ rSW2Z (List.ofFn α)).map fun a => ((832 * a.2.1 : ℤ) : ℝ) * canonMoment7Nat P (toC7 a.1).1).sum =
      832 * ((polyProdZ rSW2Z (List.ofFn α)).map fun p => (p.2.1 : ℝ) * canonMoment7 P (toC7 p.1)).sum := by
    have he : (fun a : Tuple5 × ℤ × ℤ => ((832 * a.2.1 : ℤ) : ℝ) * canonMoment7Nat P (toC7 a.1).1) =
        fun a => 832 * ((a.2.1 : ℝ) * canonMoment7 P (toC7 a.1)) :=
      funext fun a => by rw [canonMoment7Nat_fin, Int.cast_mul]; norm_num; ring
    rw [he, list_sum_map_mul]
  rw [hmap, hpoly]
  have hgrp := sum_group_by_canon allEven7 toC7 canonTuple7 canonTuple7_injective'
    (fun t ht => let ⟨h7, hev⟩ := allEven7_props ht; canonTuple7_toC7 h7 hev)
    (fun t => (polyCoeffRe rSWQ α t : ℝ))
    (fun t => canonMoment7 P (toC7 t))
    (fun t ht => by
      have h7 := (allEven7_props ht).1; have hev := (allEven7_props ht).2
      have h1 := canonTuple7_toC7 h7 hev
      have h2 := canonTuple7_toC7 (t := canonize5 t) (by rw [tuple5Sum_canonize5]; exact h7) hev
      rw [canonize5_idem'] at h2
      rw [canonTuple7_injective' (h2.trans h1.symm)])
  rw [hgrp]
  have hrsw_eq : ∀ f : Fin 7 → Fin 5, rSWProd7 α f = qProdFun rSWQ α f := fun f => by
    apply qPairToC_injective'
    rw [qPairToC_qProdFun]
    unfold rSWProd7
    have h7 : ∀ (g : Fin 7 → ℚ × ℚ),
        qPairToC (qPairMul (qPairMul (qPairMul (qPairMul (qPairMul (qPairMul (g 0) (g 1)) (g 2)) (g 3)) (g 4)) (g 5)) (g 6)) =
        ∏ s : Fin 7, qPairToC (g s) := fun g => by
      simp only [qPairToC_mul, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 6).succ = (3 : Fin 7) from rfl,
        show (2 : Fin 5).succ = (3 : Fin 6) from rfl,
        show (3 : Fin 6).succ = (4 : Fin 7) from rfl,
        show (2 : Fin 4).succ = (3 : Fin 5) from rfl,
        show (3 : Fin 5).succ = (4 : Fin 6) from rfl,
        show (4 : Fin 6).succ = (5 : Fin 7) from rfl,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
        show (3 : Fin 4).succ = (4 : Fin 5) from rfl,
        show (4 : Fin 5).succ = (5 : Fin 6) from rfl,
        show (5 : Fin 6).succ = (6 : Fin 7) from rfl]
      ring
    exact h7 (fun s => rSWQ (α s) (f s))
  have hsw_eq : ∀ c : Fin 56,
      (∑ t ∈ allEven7.filter (fun t => canonize5 t = canonTuple7 c), (polyCoeffRe rSWQ α t : ℝ)) *
        canonMoment7 P (toC7 (canonTuple7 c)) =
      (swapRowCoeff α c : ℝ) * canonMoment7 P c := fun c => by
    rw [toC7_canonTuple7_eq c]
    apply congr_arg (· * canonMoment7 P c)
    unfold swapRowCoeff polyCoeffRe
    have hq := polyCoeff_biUnion_eq allEven7 toC7 canonTuple7 funCounts (fun f => (qProdFun rSWQ α f).1)
      canonTuple7_injective'
      (fun t ht => let ⟨h7, hev⟩ := allEven7_props ht; canonTuple7_toC7 h7 hev)
      (fun f hev => mem_allEven7_of_sum7 (tuple5Sum_funCounts f) hev)
      (fun t ht => (allEven7_props ht).2) c
    have hq_rsw : (∑ f ∈ Finset.univ.filter (fun f : Fin 7 → Fin 5 => (funCounts f).2.2.2.2 % 2 = 0 ∧ toC7 (funCounts f) = c),
        (qProdFun rSWQ α f).1) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin 7 → Fin 5 => (funCounts f).2.2.2.2 % 2 = 0 ∧ toC7 (funCounts f) = c),
          (rSWProd7 α f).1 :=
      Finset.sum_congr rfl fun f _ => by rw [hrsw_eq f]
    exact sum_rat_cast_eq (allEven7.filter (fun t => canonize5 t = canonTuple7 c))
      (fun t => ∑ f ∈ Finset.univ.filter (fun f : Fin 7 → Fin 5 => funCounts f = t), (qProdFun rSWQ α f).1)
      (∑ f ∈ Finset.univ.filter (fun f : Fin 7 → Fin 5 => (funCounts f).2.2.2.2 % 2 = 0 ∧ toC7 (funCounts f) = c),
        (rSWProd7 α f).1) (hq.trans hq_rsw)
  rw [sum_congr_univ _ _ hsw_eq]
  have hkl := lifted_kl_equality hP α hα4 hα1
  norm_num at hkl ⊢; linarith only [hkl]

theorem evalSparse_eq7Table56 {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (e : Fin 23) :
    evalSparse (eq7Table56.getD e.1 []) (canonMoment7Nat P) = 0 := by
  have heq := List.all_eq_true.mp eq7Table56_equiv e (List.mem_finRange e)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  set sc : ℤ := if e.1 = 22 then 4 else 1
  have hsc_ne : (sc : ℝ) ≠ 0 := by dsimp only [sc]; split_ifs <;> norm_num
  have hmain := evalSparse_eq_of_canonSparse heq.2 (canonMoment7Nat P)
  rw [evalSparse_scale] at hmain
  suffices hraw : evalSparse (computeEq7Row56Raw e) (canonMoment7Nat P) = 0 by
    rw [hraw] at hmain; exact (mul_eq_zero.mp hmain).resolve_left hsc_ne
  unfold computeEq7Row56Raw
  by_cases h8 : e.1 < 8
  · rw [if_pos h8]
    have ⟨ha4, ha1⟩ := idemPattern_valid e.1
    exact eval_lifted_rSW_eq7 hA.code _ ha4 ha1
  rw [if_neg h8]
  by_cases h15 : e.1 < 15
  · rw [if_pos h15]
    have ⟨ha4, ha1⟩ := klPattern_valid (a0 := 1) (by decide) (e.1 - 8)
    exact eval_lifted_rSW_eq7 hA.code _ ha4 ha1
  rw [if_neg h15]
  by_cases h22 : e.1 < 22
  · rw [if_pos h22]
    have ⟨ha4, ha1⟩ := klPattern_valid (a0 := 2) (by decide) (e.1 - 15)
    exact eval_lifted_rSW_eq7 hA.code _ ha4 ha1
  rw [if_neg h22, evalSparse_append, evalSparse_map_spTerm, evalSparse, evalSparse, add_zero,
    canonMoment7Nat_fin]
  have hscale : ∀ a b : Fin 5, zPairToC (rCY4Z a b) = ((4 : ℝ) : ℂ) * qPairToC (rCYQ a b) := by
    intro a b; simpa using zPairToC_rCY4Z a b
  have hpoly := evalPoly5_polyProdZ_re rCY4Z rCYQ 4 hscale alpha7_kl2 allEven7
    (fun f hf => mem_allEven7_of_sum7 (tuple5Sum_funCounts f) hf)
    (qProdFun_rCY_odd_zero alpha7_kl2 (fun s => by unfold alpha7_kl2; split_ifs <;> decide))
    (fun t => canonMoment7 P (toC7 t))
  have hmap_eq : ((polyProdZ rCY4Z (List.ofFn alpha7_kl2)).map fun a => ((676 * a.2.1 : ℤ) : ℝ) * canonMoment7Nat P (toC7 a.1).1).sum =
      676 * ((polyProdZ rCY4Z (List.ofFn alpha7_kl2)).map fun p => (p.2.1 : ℝ) * canonMoment7 P (toC7 p.1)).sum := by
    have he : (fun a : Tuple5 × ℤ × ℤ => ((676 * a.2.1 : ℤ) : ℝ) * canonMoment7Nat P (toC7 a.1).1) =
        fun a => 676 * ((a.2.1 : ℝ) * canonMoment7 P (toC7 a.1)) :=
      funext fun a => by rw [canonMoment7Nat_fin, Int.cast_mul]; norm_num; ring
    rw [he, list_sum_map_mul]
  rw [hmap_eq, hpoly]
  have hgrp := sum_group_by_canon allEven7 toC7 canonTuple7 canonTuple7_injective'
    (fun t ht => let ⟨h7, hev⟩ := allEven7_props ht; canonTuple7_toC7 h7 hev)
    (fun t => (polyCoeffRe rCYQ alpha7_kl2 t : ℝ))
    (fun t => canonMoment7 P (toC7 t))
    (fun t ht => by
      have h7 := (allEven7_props ht).1; have hev := (allEven7_props ht).2
      have h1 := canonTuple7_toC7 h7 hev
      have h2 := canonTuple7_toC7 (t := canonize5 t) (by rw [tuple5Sum_canonize5]; exact h7) hev
      rw [canonize5_idem'] at h2
      rw [canonTuple7_injective' (h2.trans h1.symm)])
  rw [hgrp]
  simp_rw [toC7_canonTuple7_eq]
  have hkl2 := eq_kl2_diff_re hA.code (by decide)
  norm_num at hkl2 ⊢; linarith only [hkl2]

def computeRt6RowRaw (idx : Fin 2) : List SpTerm :=
  if idx.1 = 0 then
    (polyProdZ rSW2Z (List.ofFn (fun _ : Fin 6 => (0 : Fin 5)))).map fun p => ⟨(toS3Idx6 p.1).1, 64 * p.2.1⟩
  else
    (polyProdZ rCY4Z (List.ofFn (fun _ : Fin 6 => (0 : Fin 5)))).map fun p => ⟨(toS3Idx6 p.1).1, p.2.1⟩

lemma rt6Table39_equiv :
    (List.finRange 2).all (fun idx =>
      let r1 := rt6Table39.getD idx.1 []
      r1.all (fun p => decide (p.col < 39)) &&
      decide (canonSparse r1 = canonSparse (computeRt6RowRaw idx))) = true := by decide

noncomputable def y39Nat (y : Fin 39 → ℝ) (k : ℕ) : ℝ :=
  if h : k < 39 then y ⟨k, h⟩ else 0

lemma y39Nat_fin (y : Fin 39 → ℝ) (m : Fin 39) : y39Nat y m.1 = y m := by
  simp [y39Nat, m.2]

theorem evalSparse_rt6Table39 (idx : Fin 2) (y : Fin 39 → ℝ) :
    evalSparse (rt6Table39.getD idx.1 []) (y39Nat y) =
      4096 * ∑ m : Fin 39,
        (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
          (polyCoeffRe (if idx.1 = 0 then rSWQ else rCYQ) (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * y m := by
  have heq := List.all_eq_true.mp rt6Table39_equiv idx (List.mem_finRange idx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  rw [evalSparse_eq_of_canonSparse heq.2]
  have hgrp : ∀ tab : Fin 5 → Fin 5 → ℚ × ℚ,
      (∑ t ∈ allEven6, (polyCoeffRe tab (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ) * y (toS3Idx6 t)) =
      ∑ m : Fin 39, (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
        (polyCoeffRe tab (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * y m := fun tab => by
    have h := sum_group_by_canon allEven6 toS3Idx6 s3Tuple6 s3Tuple6_injective
      (fun t ht => let ⟨h6, hev⟩ := allEven6_props ht; s3Tuple6_toS3Idx6 h6 hev)
      (fun t => (polyCoeffRe tab (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ))
      (fun t => y (toS3Idx6 t))
      (fun t ht => by
        have h6 := (allEven6_props ht).1; have hev := (allEven6_props ht).2
        have h1 := s3Tuple6_toS3Idx6 h6 hev
        have h2 := s3Tuple6_toS3Idx6 (t := canonize5 t) (by rw [tuple5Sum_canonize5]; exact h6) hev
        rw [canonize5_idem'] at h2
        rw [s3Tuple6_injective (h2.trans h1.symm)])
    exact h.trans (sum_congr_univ _ _ fun m => by rw [toS3Idx6_s3Tuple6_eq m])
  unfold computeRt6RowRaw
  by_cases h0 : idx.1 = 0
  · rw [if_pos h0, if_pos h0, evalSparse_map_spTerm]
    have hpoly := evalPoly5_polyProdZ_re rSW2Z rSWQ 2 zPairToC_rSW2Z_eq
      (fun _ : Fin 6 => (0 : Fin 5)) allEven6
      (fun f hf => mem_allEven6_of_sum6 (tuple5Sum_funCounts f) hf)
      (qProdFun_rSW_odd_zero _ (fun _ => Or.inl rfl)) (fun t => y (toS3Idx6 t))
    have hmap : ∀ l : List (Tuple5 × ℤ × ℤ),
        (l.map fun a => ((64 * a.2.1 : ℤ) : ℝ) * y39Nat y (toS3Idx6 a.1).1).sum =
        64 * (l.map fun p => (p.2.1 : ℝ) * y (toS3Idx6 p.1)).sum := fun l => by
      have he : (fun a : Tuple5 × ℤ × ℤ => ((64 * a.2.1 : ℤ) : ℝ) * y39Nat y (toS3Idx6 a.1).1) =
          fun a => 64 * ((a.2.1 : ℝ) * y (toS3Idx6 a.1)) :=
        funext fun a => by rw [y39Nat_fin, Int.cast_mul]; norm_num; ring
      rw [he, list_sum_map_mul]
    rw [hmap, hpoly, hgrp rSWQ]; ring
  · rw [if_neg h0, if_neg h0, evalSparse_map_spTerm]
    have hscale : ∀ a b : Fin 5, zPairToC (rCY4Z a b) = ((4 : ℝ) : ℂ) * qPairToC (rCYQ a b) := by
      intro a b; simpa using zPairToC_rCY4Z a b
    have hpoly := evalPoly5_polyProdZ_re rCY4Z rCYQ 4 hscale
      (fun _ : Fin 6 => (0 : Fin 5)) allEven6
      (fun f hf => mem_allEven6_of_sum6 (tuple5Sum_funCounts f) hf)
      (qProdFun_rCY_odd_zero _ (fun _ => by decide)) (fun t => y (toS3Idx6 t))
    have hmap : ∀ l : List (Tuple5 × ℤ × ℤ),
        (l.map fun a => (a.2.1 : ℝ) * y39Nat y (toS3Idx6 a.1).1).sum =
        (l.map fun p => (p.2.1 : ℝ) * y (toS3Idx6 p.1)).sum := fun l => by
      have he : (fun a : Tuple5 × ℤ × ℤ => (a.2.1 : ℝ) * y39Nat y (toS3Idx6 a.1).1) =
          fun a => (a.2.1 : ℝ) * y (toS3Idx6 a.1) :=
        funext fun a => by rw [y39Nat_fin]
      rw [he]
    rw [hmap, hpoly, hgrp rCYQ]; ring

/-! ### Part 6: `eqDirTable` (All 55 Direct Equalities, Denom `6656`) -/

def computeEqDirRaw (e : Fin 55) : List SpTerm :=
  if e.1 = 0 then
    (aiTable.getD 0 []).map fun p => ⟨p.col, 32 * p.val⟩
  else if e.1 = 1 then
    [⟨238, 6656⟩]
  else if e.1 < 9 then
    -- `polyProdZ rSW2Z` has factor `64`, multiply by `104` -> `6656`!
    let w := e.1 - 2
    (polyProdZ rSW2Z (List.ofFn (alpha6_03 w))).map fun p => ⟨(vTriple false true false p.1).1, 104 * p.2.1⟩
  else if e.1 < 16 then
    let w := e.1 - 9
    (polyProdZ rSW2Z (List.ofFn (alpha6_03 w))).map fun p => ⟨(vTriple false true true p.1).1, 104 * p.2.1⟩
  else if e.1 = 16 then
    ((List.finRange 7).flatMap fun i =>
      let kj : ℤ := krawtchouk 0 i.1 6
      ((aiTable.getD i.1 []).map fun p => ⟨p.col, 13 * kj * p.val⟩) ++
      ((azTable.getD i.1 []).map fun p => ⟨p.col, 13 * kj * p.val⟩) ++
      [⟨(vAXY i).1, 13 * 208 * kj⟩]) ++
    ((aiTable.getD 0 []).map fun p => ⟨p.col, -64 * p.val⟩)
  else if e.1 = 17 then
    ((List.finRange 7).flatMap fun i =>
      let kj : ℤ := krawtchouk 1 i.1 6
      ((aiTable.getD i.1 []).map fun p => ⟨p.col, 13 * kj * p.val⟩) ++
      ((azTable.getD i.1 []).map fun p => ⟨p.col, 13 * kj * p.val⟩) ++
      [⟨(vAXY i).1, 13 * 208 * kj⟩]) ++
    ((aiTable.getD 1 []).map fun p => ⟨p.col, -64 * p.val⟩)
  else if e.1 = 18 then
    ((List.finRange 7).flatMap fun i =>
      let kj : ℤ := krawtchouk 0 i.1 6
      ((aiTable.getD i.1 []).map fun p => ⟨p.col, 13 * kj * p.val⟩) ++
      ((azTable.getD i.1 []).map fun p => ⟨p.col, 13 * kj * p.val⟩) ++
      [⟨(vAXY i).1, -13 * 208 * kj⟩]) ++
    ((azTable.getD 0 []).map fun p => ⟨p.col, -64 * p.val⟩)
  else if e.1 = 19 then
    ((List.finRange 7).flatMap fun i =>
      let kj : ℤ := krawtchouk 0 i.1 6
      ((aiTable.getD i.1 []).map fun p => ⟨p.col, 26 * kj * p.val⟩) ++
      ((azTable.getD i.1 []).map fun p => ⟨p.col, -26 * kj * p.val⟩)) ++
    [⟨(vAXY 0).1, -13312⟩]
  else if e.1 < 27 then
    let w := e.1 - 20
    let tw := (6 - w, w, 0, 0, 0)
    [⟨(vXX tw).1, 6656 * (gmult tw : ℤ)⟩, ⟨238 + w, -6656 * 13⟩]
  else if e.1 < 34 then
    let w := e.1 - 27
    [⟨(vXX (6 - w, 0, 0, w, 0)).1, 6656⟩]
  else if e.1 < 41 then
    let w := e.1 - 34
    ((aiTable.getD w []).map fun p => ⟨p.col, -128 * 32 * p.val⟩) ++
    (allEven6List.flatMap fun t =>
      if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then
        let sgn4 : ℤ := if (t.2.2.2.2 / 2) % 2 = 1 then -1 else 1
        let cf : ℤ := sgn4 * (multinom5 t : ℤ) * 832
        yIZSparse false false false t cf ++ yIZSparse false true true t cf
      else []) ++
    ((List.finRange 80).flatMap fun i =>
      let t := s12Tuple6 i
      if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then
        let ms : ℤ := if t.2.2.1 < t.2.2.2.1 then 2 else 1
        [⟨(vXX t).1, 6656 * 2 * ms * (gmult t : ℤ)⟩]
      else [])
  else if e.1 < 48 then
    let w := e.1 - 41
    ((azTable.getD w []).map fun p => ⟨p.col, -128 * 32 * p.val⟩) ++
    (allEven6List.flatMap fun t =>
      if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then
        let sgn4 : ℤ := if (t.2.2.2.2 / 2) % 2 = 1 then -1 else 1
        let cf : ℤ := sgn4 * (multinom5 t : ℤ) * 832
        yIZSparse true false true t cf ++ yIZSparse true true false t cf
      else []) ++
    ((List.finRange 50).flatMap fun i =>
      let t := mxyTuple6 i
      if t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then
        let ms : ℤ := if t.2.2.1 < t.2.2.2.1 then 2 else 1
        [⟨(vXY t).1, 6656 * 2 * ms * (gmult t : ℤ)⟩]
      else [])
  else
    let w := e.1 - 48
    [⟨238 + w, -64 * 6656⟩] ++
    ((List.finRange 80).flatMap fun i =>
      let t := s12Tuple6 i
      let c1 : ℤ := if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then 2 * (gmult t : ℤ) else 0
      let c2 : ℤ := if t.2.2.1 < t.2.2.2.1 ∧ t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then 2 * (gmult t : ℤ) else 0
      [⟨(vXX t).1, 6656 * (c1 + c2)⟩]) ++
    ((List.finRange 50).flatMap fun i =>
      let t := mxyTuple6 i
      let c1 : ℤ := if t.2.1 + t.2.2.1 + t.2.2.2.2 = w then 2 * (gmult t : ℤ) else 0
      let c2 : ℤ := if t.2.2.1 < t.2.2.2.1 ∧ t.2.1 + t.2.2.2.1 + t.2.2.2.2 = w then 2 * (gmult t : ℤ) else 0
      [⟨(vXY t).1, 6656 * (c1 + c2)⟩])

set_option maxHeartbeats 800000 in
lemma eqDirTable_equiv :
    (List.finRange 55).all (fun e =>
      let r1 := eqDirTable.getD e.1 []
      let sc : ℤ := if 16 ≤ e.1 ∧ e.1 ≤ 19 then 2 else 1
      r1.all (fun p => decide (p.col < 375)) &&
      decide (canonSparse (r1.map fun p => ⟨p.col, sc * p.val⟩) = canonSparse (computeEqDirRaw e))) = true := by decide

private lemma eq_biv_KL_4 {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) :
    ((26 / 128 : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk 0 i 6 : ℝ) * (weightAI P i + weightAZ P i + weightAXY P i) = weightAI P 0) ∧
    ((26 / 128 : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk 1 i 6 : ℝ) * (weightAI P i + weightAZ P i + weightAXY P i) = weightAI P 1) ∧
    ((26 / 128 : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk 0 i 6 : ℝ) * (weightAI P i + weightAZ P i - weightAXY P i) = weightAZ P 0) ∧
    ((26 / 64 : ℝ) * ∑ i ∈ Finset.range 7, (krawtchouk 0 i 6 : ℝ) * (weightAI P i - weightAZ P i) = weightAXY P 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hkl := eq_biv_KL hA (p0 := 0) (j := 0) (Or.inr rfl)
    have hB := (biv_weightB_eq_kraw P hA.code.hermitian 0).1
    rw [hB] at hkl; exact (by ring : (26 / 128 : ℝ) * _ = 26 * (1 / 128 * _)).trans hkl
  · have hkl := eq_biv_KL hA (p0 := 0) (j := 1) (Or.inl ⟨rfl, le_refl 1⟩)
    have hB := (biv_weightB_eq_kraw P hA.code.hermitian 1).1
    rw [hB] at hkl; exact (by ring : (26 / 128 : ℝ) * _ = 26 * (1 / 128 * _)).trans hkl
  · have hkl := eq_biv_KL hA (p0 := 3) (j := 0) (Or.inr rfl)
    have hB := (biv_weightB_eq_kraw P hA.code.hermitian 0).2.1
    rw [hB] at hkl; exact (by ring : (26 / 128 : ℝ) * _ = 26 * (1 / 128 * _)).trans hkl
  · have hkl1 := eq_biv_KL hA (p0 := 1) (j := 0) (Or.inr rfl)
    have hkl2 := eq_biv_KL hA (p0 := 2) (j := 0) (Or.inr rfl)
    have hB := (biv_weightB_eq_kraw P hA.code.hermitian 0).2.2
    have hAXY0 : (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = 0),
        (pauliCoeff P (Fin.cons 1 s)) ^ 2) +
        (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = 0),
        (pauliCoeff P (Fin.cons 2 s)) ^ 2) = weightAXY P 0 := by
      unfold weightAXY; rw [← Finset.sum_add_distrib]
    have hadd : (26 : ℝ) * (∑ s ∈ Finset.univ.filter (fun s : PauliStr 6 => pauliWeight s = 0),
          (((P * pauliMat (Fin.cons 1 s) * P * pauliMat (Fin.cons 1 s)).trace).re +
           ((P * pauliMat (Fin.cons 2 s) * P * pauliMat (Fin.cons 2 s)).trace).re)) = weightAXY P 0 := by
      rw [Finset.sum_add_distrib]; linarith only [hkl1, hkl2, hAXY0]
    rw [hB] at hadd; exact (by ring : (26 / 64 : ℝ) * _ = 26 * (1 / 64 * _)).trans hadd

set_option maxHeartbeats 600000 in
theorem evalSparse_eqDirTable {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (e : Fin 55) :
    evalSparse (eqDirTable.getD e.1 []) (xFullNat P) = if e.1 = 0 then 676 * 6656 else 0 := by
  have heq := List.all_eq_true.mp eqDirTable_equiv e (List.mem_finRange e)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
  set sc : ℤ := if 16 ≤ e.1 ∧ e.1 ≤ 19 then 2 else 1
  have hsc_ne : (sc : ℝ) ≠ 0 := by dsimp only [sc]; split_ifs <;> norm_num
  have hmain := evalSparse_eq_of_canonSparse heq.2 (xFullNat P)
  rw [evalSparse_scale] at hmain
  suffices hraw : evalSparse (computeEqDirRaw e) (xFullNat P) = if e.1 = 0 then 676 * 6656 else 0 by
    rw [hraw] at hmain
    by_cases h0 : e.1 = 0
    · rw [if_pos h0] at hmain ⊢
      have hsc1 : (sc : ℝ) = 1 := by dsimp only [sc]; rw [if_neg (by omega)]; norm_num
      rw [hsc1, one_mul] at hmain; exact hmain
    · rw [if_neg h0] at hmain ⊢
      exact (mul_eq_zero.mp hmain).resolve_left hsc_ne
  unfold computeEqDirRaw
  by_cases h0 : e.1 = 0
  · rw [if_pos h0, if_pos h0, evalSparse_scale]
    have hai0 : evalSparse (aiTable.getD 0 []) (xFullNat P) = 208 * weightAI P 0 := evalSparse_aiTable hA 0
    rw [hai0, weightAI_zero hA]; norm_num
  rw [if_neg h0, if_neg h0]
  by_cases h1e : e.1 = 1
  · rw [if_pos h1e, evalSparse, evalSparse, add_zero]
    have hxy0 : xFullNat P 238 = weightAXY P 0 := (xFullNat_fin P (vAXY 0)).trans (xFull_vAXY P 0)
    rw [hxy0, weightAXY_zero hA]; ring
  rw [if_neg h1e]
  by_cases h9 : e.1 < 9
  · rw [if_pos h9, evalSparse_map_spTerm]
    have hpoly := evalPoly5_polyProdZ_re rSW2Z rSWQ 2 zPairToC_rSW2Z_eq (alpha6_03 (e.1 - 2)) allEven6
      (fun f hf => mem_allEven6_of_sum6 (tuple5Sum_funCounts f) hf)
      (qProdFun_rSW_odd_zero (alpha6_03 (e.1 - 2)) (fun s => by unfold alpha6_03; split_ifs <;> simp))
      (fun t => xFull P (vTriple false true false t))
    have hmap : ((polyProdZ rSW2Z (List.ofFn (alpha6_03 (e.1 - 2)))).map fun a =>
        ((104 * a.2.1 : ℤ) : ℝ) * xFullNat P (vTriple false true false a.1).1).sum =
        104 * ((polyProdZ rSW2Z (List.ofFn (alpha6_03 (e.1 - 2)))).map fun p => (p.2.1 : ℝ) * xFull P (vTriple false true false p.1)).sum := by
      have he : (fun a : Tuple5 × ℤ × ℤ => ((104 * a.2.1 : ℤ) : ℝ) * xFullNat P (vTriple false true false a.1).1) =
          fun a => 104 * ((a.2.1 : ℝ) * xFull P (vTriple false true false a.1)) :=
        funext fun a => by rw [xFullNat_fin, Int.cast_mul]; norm_num; ring
      rw [he, list_sum_map_mul]
    rw [hmap, hpoly, eq_ortho_01 hA false (e.1 - 2)]; ring
  rw [if_neg h9]
  by_cases h16 : e.1 < 16
  · rw [if_pos h16, evalSparse_map_spTerm]
    have hpoly := evalPoly5_polyProdZ_re rSW2Z rSWQ 2 zPairToC_rSW2Z_eq (alpha6_03 (e.1 - 9)) allEven6
      (fun f hf => mem_allEven6_of_sum6 (tuple5Sum_funCounts f) hf)
      (qProdFun_rSW_odd_zero (alpha6_03 (e.1 - 9)) (fun s => by unfold alpha6_03; split_ifs <;> simp))
      (fun t => xFull P (vTriple false true true t))
    have hmap : ((polyProdZ rSW2Z (List.ofFn (alpha6_03 (e.1 - 9)))).map fun a =>
        ((104 * a.2.1 : ℤ) : ℝ) * xFullNat P (vTriple false true true a.1).1).sum =
        104 * ((polyProdZ rSW2Z (List.ofFn (alpha6_03 (e.1 - 9)))).map fun p => (p.2.1 : ℝ) * xFull P (vTriple false true true p.1)).sum := by
      have he : (fun a : Tuple5 × ℤ × ℤ => ((104 * a.2.1 : ℤ) : ℝ) * xFullNat P (vTriple false true true a.1).1) =
          fun a => 104 * ((a.2.1 : ℝ) * xFull P (vTriple false true true a.1)) :=
        funext fun a => by rw [xFullNat_fin, Int.cast_mul]; norm_num; ring
      rw [he, list_sum_map_mul]
    rw [hmap, hpoly, eq_ortho_01 hA true (e.1 - 9)]; ring
  rw [if_neg h16]
  by_cases h16e : e.1 = 16
  · rw [if_pos h16e, evalSparse_append, evalSparse_flatMap, list_sum_map_finRange, evalSparse_scale]
    have hai0 : evalSparse (aiTable.getD 0 []) (xFullNat P) = 208 * weightAI P 0 := evalSparse_aiTable hA 0
    rw [hai0]
    have hterm : ∀ i : Fin 7,
        evalSparse (((aiTable.getD i.1 []).map fun p => ⟨p.col, 13 * krawtchouk 0 i.1 6 * p.val⟩) ++
          ((azTable.getD i.1 []).map fun p => ⟨p.col, 13 * krawtchouk 0 i.1 6 * p.val⟩) ++
          [⟨(vAXY i).1, 13 * 208 * krawtchouk 0 i.1 6⟩]) (xFullNat P) =
        13 * 208 * ((krawtchouk 0 i.1 6 : ℝ) * (weightAI P i.1 + weightAZ P i.1 + weightAXY P i.1)) := fun i => by
      rw [evalSparse_append, evalSparse_append, evalSparse_scale, evalSparse_scale, evalSparse, evalSparse,
        add_zero, evalSparse_aiTable hA i, evalSparse_azTable hA i, xFullNat_fin, xFull_vAXY P i]
      push_cast; ring
    rw [sum_congr_univ _ _ hterm, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => (krawtchouk 0 i 6 : ℝ) * (weightAI P i + weightAZ P i + weightAXY P i)) 7]
    have hkl := (eq_biv_KL_4 hA).1
    generalize (∑ i ∈ Finset.range 7, (krawtchouk 0 i 6 : ℝ) * (weightAI P i + weightAZ P i + weightAXY P i)) = S at hkl ⊢
    norm_num; linarith only [hkl]
  rw [if_neg h16e]
  by_cases h17e : e.1 = 17
  · rw [if_pos h17e, evalSparse_append, evalSparse_flatMap, list_sum_map_finRange, evalSparse_scale]
    have hai1 : evalSparse (aiTable.getD 1 []) (xFullNat P) = 208 * weightAI P 1 := evalSparse_aiTable hA 1
    rw [hai1]
    have hterm : ∀ i : Fin 7,
        evalSparse (((aiTable.getD i.1 []).map fun p => ⟨p.col, 13 * krawtchouk 1 i.1 6 * p.val⟩) ++
          ((azTable.getD i.1 []).map fun p => ⟨p.col, 13 * krawtchouk 1 i.1 6 * p.val⟩) ++
          [⟨(vAXY i).1, 13 * 208 * krawtchouk 1 i.1 6⟩]) (xFullNat P) =
        13 * 208 * ((krawtchouk 1 i.1 6 : ℝ) * (weightAI P i.1 + weightAZ P i.1 + weightAXY P i.1)) := fun i => by
      rw [evalSparse_append, evalSparse_append, evalSparse_scale, evalSparse_scale, evalSparse, evalSparse,
        add_zero, evalSparse_aiTable hA i, evalSparse_azTable hA i, xFullNat_fin, xFull_vAXY P i]
      push_cast; ring
    rw [sum_congr_univ _ _ hterm, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => (krawtchouk 1 i 6 : ℝ) * (weightAI P i + weightAZ P i + weightAXY P i)) 7]
    have hkl := (eq_biv_KL_4 hA).2.1
    generalize (∑ i ∈ Finset.range 7, (krawtchouk 1 i 6 : ℝ) * (weightAI P i + weightAZ P i + weightAXY P i)) = S at hkl ⊢
    norm_num; linarith only [hkl]
  rw [if_neg h17e]
  by_cases h18e : e.1 = 18
  · rw [if_pos h18e, evalSparse_append, evalSparse_flatMap, list_sum_map_finRange, evalSparse_scale]
    have haz0 : evalSparse (azTable.getD 0 []) (xFullNat P) = 208 * weightAZ P 0 := evalSparse_azTable hA 0
    rw [haz0]
    have hterm : ∀ i : Fin 7,
        evalSparse (((aiTable.getD i.1 []).map fun p => ⟨p.col, 13 * krawtchouk 0 i.1 6 * p.val⟩) ++
          ((azTable.getD i.1 []).map fun p => ⟨p.col, 13 * krawtchouk 0 i.1 6 * p.val⟩) ++
          [⟨(vAXY i).1, -13 * 208 * krawtchouk 0 i.1 6⟩]) (xFullNat P) =
        13 * 208 * ((krawtchouk 0 i.1 6 : ℝ) * (weightAI P i.1 + weightAZ P i.1 - weightAXY P i.1)) := fun i => by
      rw [evalSparse_append, evalSparse_append, evalSparse_scale, evalSparse_scale, evalSparse, evalSparse,
        add_zero, evalSparse_aiTable hA i, evalSparse_azTable hA i, xFullNat_fin, xFull_vAXY P i]
      push_cast; ring
    rw [sum_congr_univ _ _ hterm, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => (krawtchouk 0 i 6 : ℝ) * (weightAI P i + weightAZ P i - weightAXY P i)) 7]
    have hkl := (eq_biv_KL_4 hA).2.2.1
    generalize (∑ i ∈ Finset.range 7, (krawtchouk 0 i 6 : ℝ) * (weightAI P i + weightAZ P i - weightAXY P i)) = S at hkl ⊢
    norm_num; linarith only [hkl]
  rw [if_neg h18e]
  by_cases h19e : e.1 = 19
  · rw [if_pos h19e, evalSparse_append, evalSparse_flatMap, list_sum_map_finRange, evalSparse, evalSparse,
      add_zero, xFullNat_fin, xFull_vAXY P 0]
    have hterm : ∀ i : Fin 7,
        evalSparse (((aiTable.getD i.1 []).map fun p => ⟨p.col, 26 * krawtchouk 0 i.1 6 * p.val⟩) ++
          ((azTable.getD i.1 []).map fun p => ⟨p.col, -26 * krawtchouk 0 i.1 6 * p.val⟩)) (xFullNat P) =
        26 * 208 * ((krawtchouk 0 i.1 6 : ℝ) * (weightAI P i.1 - weightAZ P i.1)) := fun i => by
      rw [evalSparse_append, evalSparse_scale, evalSparse_scale, evalSparse_aiTable hA i, evalSparse_azTable hA i]
      push_cast; ring
    rw [sum_congr_univ _ _ hterm, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => (krawtchouk 0 i 6 : ℝ) * (weightAI P i - weightAZ P i)) 7]
    have hkl := (eq_biv_KL_4 hA).2.2.2
    generalize (∑ i ∈ Finset.range 7, (krawtchouk 0 i 6 : ℝ) * (weightAI P i - weightAZ P i)) = S at hkl ⊢
    norm_num; linarith only [hkl]
  rw [if_neg h19e]
  by_cases h27 : e.1 < 27
  · rw [if_pos h27, evalSparse, evalSparse, evalSparse, add_zero, xFullNat_fin]
    have hw : e.1 - 20 < 7 := by omega
    have hxy : xFullNat P (238 + (e.1 - 20)) = weightAXY P (e.1 - 20) := by
      have hfin : (⟨238 + (e.1 - 20), by omega⟩ : Fin 375) = vAXY ⟨e.1 - 20, hw⟩ := rfl
      rw [← xFull_vAXY P ⟨e.1 - 20, hw⟩, ← xFullNat_fin]; rfl
    have hd := eq_xy_diag hA (w := e.1 - 20) (by omega)
    rw [hxy]; push_cast; linarith only [hd]
  rw [if_neg h27]
  by_cases h34 : e.1 < 34
  · rw [if_pos h34, evalSparse, evalSparse, add_zero, xFullNat_fin, eq_xy_wt0_xx hA (by omega), mul_zero]
  rw [if_neg h34]
  by_cases h41 : e.1 < 41
  · rw [if_pos h41, evalSparse_append, evalSparse_append, evalSparse_scale,
      evalSparse_flatMap, evalSparse_flatMap, list_sum_map_nodup allEven6List_nodup, list_sum_map_finRange]
    have hw : e.1 - 34 < 7 := by omega
    have hai := evalSparse_aiTable hA ⟨e.1 - 34, hw⟩
    dsimp only at hai; rw [hai]
    have hpart1 : (∑ t ∈ allEven6,
        evalSparse (if t.2.1 + t.2.2.1 + t.2.2.2.2 = e.1 - 34 then
          yIZSparse false false false t ((if t.2.2.2.2 / 2 % 2 = 1 then -1 else 1) * ↑(multinom5 t) * 832) ++
          yIZSparse false true true t ((if t.2.2.2.2 / 2 % 2 = 1 then -1 else 1) * ↑(multinom5 t) * 832)
        else []) (xFullNat P)) =
        6656 * ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = e.1 - 34),
          (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            (∑ col : Fin 375, ((yIZCoeff false false false t col + yIZCoeff false true true t col : ℚ) : ℝ) * xFull P col) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases htw : t.2.1 + t.2.2.1 + t.2.2.2.2 = e.1 - 34
      · rw [if_pos htw, if_pos htw, evalSparse_append, evalSparse_yIZSparse, evalSparse_yIZSparse]
        have hsg : ((if t.2.2.2.2 / 2 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = (-1 : ℝ) ^ (t.2.2.2.2 / 2) := by
          rcases Nat.even_or_odd (t.2.2.2.2 / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hm : t.2.2.2.2 / 2 % 2 ≠ 1 := by omega
            rw [if_neg hm, hk, show k + k = 2 * k by omega, pow_mul]; norm_num
          · have hm : t.2.2.2.2 / 2 % 2 = 1 := by omega
            rw [if_pos hm, hk, pow_succ, pow_mul]; norm_num
        simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, hsg]
        ring
      · rw [if_neg htw, if_neg htw, evalSparse, mul_zero]
    have hpart2 : (∑ i : Fin 80,
        evalSparse (if (s12Tuple6 i).2.2.1 + (s12Tuple6 i).2.2.2.1 + (s12Tuple6 i).2.2.2.2 = e.1 - 34 then
          [⟨(vXX (s12Tuple6 i)).1, 6656 * 2 * (if (s12Tuple6 i).2.2.1 < (s12Tuple6 i).2.2.2.1 then 2 else 1) * ↑(gmult (s12Tuple6 i))⟩]
        else []) (xFullNat P)) =
        6656 * ∑ i : Fin 80,
          if (s12Tuple6 i).2.2.1 + (s12Tuple6 i).2.2.2.1 + (s12Tuple6 i).2.2.2.2 = e.1 - 34 then
            (2 * (if (s12Tuple6 i).2.2.1 < (s12Tuple6 i).2.2.2.1 then (2 : ℝ) else 1) * (gmult (s12Tuple6 i) : ℝ)) *
              xFull P (vXX (s12Tuple6 i))
          else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [evalSparse, xFullNat_fin] <;> ring
    change _ + (∑ t ∈ allEven6, _) + _ = 0
    rw [hpart1, hpart2]
    have hid := eq_idem7_I hA (e.1 - 34)
    norm_num at hid ⊢; linarith only [hid]
  rw [if_neg h41]
  by_cases h48 : e.1 < 48
  · rw [if_pos h48, evalSparse_append, evalSparse_append, evalSparse_scale,
      evalSparse_flatMap, evalSparse_flatMap, list_sum_map_nodup allEven6List_nodup, list_sum_map_finRange]
    have hw : e.1 - 41 < 7 := by omega
    have haz := evalSparse_azTable hA ⟨e.1 - 41, hw⟩
    dsimp only at haz; rw [haz]
    have hpart1 : (∑ t ∈ allEven6,
        evalSparse (if t.2.1 + t.2.2.1 + t.2.2.2.2 = e.1 - 41 then
          yIZSparse true false true t ((if t.2.2.2.2 / 2 % 2 = 1 then -1 else 1) * ↑(multinom5 t) * 832) ++
          yIZSparse true true false t ((if t.2.2.2.2 / 2 % 2 = 1 then -1 else 1) * ↑(multinom5 t) * 832)
        else []) (xFullNat P)) =
        6656 * ∑ t ∈ allEven6.filter (fun t => t.2.1 + t.2.2.1 + t.2.2.2.2 = e.1 - 41),
          (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (multinom5 t : ℝ) / 8) *
            (∑ col : Fin 375, ((yIZCoeff true false true t col + yIZCoeff true true false t col : ℚ) : ℝ) * xFull P col) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases htw : t.2.1 + t.2.2.1 + t.2.2.2.2 = e.1 - 41
      · rw [if_pos htw, if_pos htw, evalSparse_append, evalSparse_yIZSparse, evalSparse_yIZSparse]
        have hsg : ((if t.2.2.2.2 / 2 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = (-1 : ℝ) ^ (t.2.2.2.2 / 2) := by
          rcases Nat.even_or_odd (t.2.2.2.2 / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hm : t.2.2.2.2 / 2 % 2 ≠ 1 := by omega
            rw [if_neg hm, hk, show k + k = 2 * k by omega, pow_mul]; norm_num
          · have hm : t.2.2.2.2 / 2 % 2 = 1 := by omega
            rw [if_pos hm, hk, pow_succ, pow_mul]; norm_num
        simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, hsg]
        ring
      · rw [if_neg htw, if_neg htw, evalSparse, mul_zero]
    have hpart2 : (∑ i : Fin 50,
        evalSparse (if (mxyTuple6 i).2.2.1 + (mxyTuple6 i).2.2.2.1 + (mxyTuple6 i).2.2.2.2 = e.1 - 41 then
          [⟨(vXY (mxyTuple6 i)).1, 6656 * 2 * (if (mxyTuple6 i).2.2.1 < (mxyTuple6 i).2.2.2.1 then 2 else 1) * ↑(gmult (mxyTuple6 i))⟩]
        else []) (xFullNat P)) =
        6656 * ∑ i : Fin 50,
          if (mxyTuple6 i).2.2.1 + (mxyTuple6 i).2.2.2.1 + (mxyTuple6 i).2.2.2.2 = e.1 - 41 then
            (2 * (if (mxyTuple6 i).2.2.1 < (mxyTuple6 i).2.2.2.1 then (2 : ℝ) else 1) * (gmult (mxyTuple6 i) : ℝ)) *
              xFull P (vXY (mxyTuple6 i))
          else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [evalSparse, xFullNat_fin] <;> ring
    change _ + (∑ t ∈ allEven6, _) + _ = 0
    rw [hpart1, hpart2]
    have hid := eq_idem7_Z hA (e.1 - 41)
    norm_num at hid ⊢; linarith only [hid]
  rw [if_neg h48]
  rw [evalSparse_append, evalSparse_append, evalSparse, evalSparse, add_zero,
    evalSparse_flatMap, evalSparse_flatMap, list_sum_map_finRange, list_sum_map_finRange]
  have hw : e.1 - 48 < 7 := by omega
  have hxy : xFullNat P (238 + (e.1 - 48)) = weightAXY P (e.1 - 48) := by
    rw [← xFull_vAXY P ⟨e.1 - 48, hw⟩, ← xFullNat_fin]; rfl
  rw [hxy]
  have hp1 : (∑ i : Fin 80,
      evalSparse [⟨(vXX (s12Tuple6 i)).1,
        6656 * ((if (s12Tuple6 i).2.1 + (s12Tuple6 i).2.2.1 + (s12Tuple6 i).2.2.2.2 = e.1 - 48 then (2 : ℤ) * (gmult (s12Tuple6 i) : ℤ) else 0) +
                (if (s12Tuple6 i).2.2.1 < (s12Tuple6 i).2.2.2.1 ∧ (s12Tuple6 i).2.1 + (s12Tuple6 i).2.2.2.1 + (s12Tuple6 i).2.2.2.2 = e.1 - 48 then (2 : ℤ) * (gmult (s12Tuple6 i) : ℤ) else 0))⟩]
        (xFullNat P)) =
      6656 * ∑ i : Fin 80,
        ((if (s12Tuple6 i).2.1 + (s12Tuple6 i).2.2.1 + (s12Tuple6 i).2.2.2.2 = e.1 - 48 then 2 * (gmult (s12Tuple6 i) : ℝ) else 0) +
         (if (s12Tuple6 i).2.2.1 < (s12Tuple6 i).2.2.2.1 ∧ (s12Tuple6 i).2.1 + (s12Tuple6 i).2.2.2.1 + (s12Tuple6 i).2.2.2.2 = e.1 - 48 then 2 * (gmult (s12Tuple6 i) : ℝ) else 0)) *
        xFull P (vXX (s12Tuple6 i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [evalSparse, add_zero, xFullNat_fin, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
    split_ifs <;> push_cast <;> ring
  have hp2 : (∑ i : Fin 50,
      evalSparse [⟨(vXY (mxyTuple6 i)).1,
        6656 * ((if (mxyTuple6 i).2.1 + (mxyTuple6 i).2.2.1 + (mxyTuple6 i).2.2.2.2 = e.1 - 48 then (2 : ℤ) * (gmult (mxyTuple6 i) : ℤ) else 0) +
                (if (mxyTuple6 i).2.2.1 < (mxyTuple6 i).2.2.2.1 ∧ (mxyTuple6 i).2.1 + (mxyTuple6 i).2.2.2.1 + (mxyTuple6 i).2.2.2.2 = e.1 - 48 then (2 : ℤ) * (gmult (mxyTuple6 i) : ℤ) else 0))⟩]
        (xFullNat P)) =
      6656 * ∑ i : Fin 50,
        ((if (mxyTuple6 i).2.1 + (mxyTuple6 i).2.2.1 + (mxyTuple6 i).2.2.2.2 = e.1 - 48 then 2 * (gmult (mxyTuple6 i) : ℝ) else 0) +
         (if (mxyTuple6 i).2.2.1 < (mxyTuple6 i).2.2.2.1 ∧ (mxyTuple6 i).2.1 + (mxyTuple6 i).2.2.2.1 + (mxyTuple6 i).2.2.2.2 = e.1 - 48 then 2 * (gmult (mxyTuple6 i) : ℝ) else 0)) *
        xFull P (vXY (mxyTuple6 i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [evalSparse, add_zero, xFullNat_fin, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
    split_ifs <;> push_cast <;> ring
  rw [hp1, hp2]
  have hid := eq_idem7_X hA (e.1 - 48)
  norm_num at hid ⊢; linarith only [hid]

/-! ### Part 7: Exactness of `terw7Table`, `terw6Table`, `terw6XYTable` via `by decide`! -/

def toAll6Idx (t : Tuple5) : ℕ :=
  allEven6List.findIdx (· == t)

def computeTerw7Blk (a k : ℕ) : List Terw7Entry :=
  let sz := 7 + a - 2 * k + 1
  (List.range sz).flatMap fun ir =>
    (List.range sz).flatMap fun jr =>
      let i := k + ir; let j := k + jr
      (List.range 8).flatMap fun t =>
        if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 7 + t then
          let bv := betaFn (i - a) (j - a) (k - a) (7 - a) (t - a)
          if bv = 0 then []
          else
            (List.range (t + 1)).flatMap fun p =>
              if (t - p) % 2 ≠ 0 then []
              else
                let sv := sFn a t p
                if sv = 0 then []
                else
                  let tup : Tuple5 := (7 - (i + j - t), p, i - t, j - t, t - p)
                  let n4 := tup.2.2.2.2
                  let sgn4 : ℤ := if (n4 / 2) % 2 = 1 then -1 else 1
                  let denom : ℤ := (3 ^ t) * (3 ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1)) * (6 ^ n4)
                  let cf : ℤ := bv * sv * sgn4 * (D_t7 / denom)
                  let sh : ℤ := if (tup.2.2.1 + tup.2.2.2.1 + n4) % 2 = 1 then -1 else 1
                  [⟨ir, jr, (toC7 tup).1, cf, sh⟩]
        else []

def computeTerw6Blk (a k : ℕ) : List Terw6Entry :=
  let sz := 6 + a - 2 * k + 1
  (List.range sz).flatMap fun ir =>
    (List.range sz).flatMap fun jr =>
      let i := k + ir; let j := k + jr
      (List.range 7).flatMap fun t =>
        if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 6 + t then
          let bv := betaFn (i - a) (j - a) (k - a) (6 - a) (t - a)
          if bv = 0 then []
          else
            (List.range (t + 1)).flatMap fun p =>
              if (t - p) % 2 ≠ 0 then []
              else
                let sv := sFn a t p
                if sv = 0 then []
                else
                  let tup : Tuple5 := (6 - (i + j - t), p, i - t, j - t, t - p)
                  let n4 := tup.2.2.2.2
                  let sgn4 : ℤ := if (n4 / 2) % 2 = 1 then -1 else 1
                  let denom : ℤ := (3 ^ t) * (3 ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1)) * (6 ^ n4)
                  let cf : ℤ := bv * sv * sgn4 * (D_t6 / denom)
                  [⟨ir, jr, toAll6Idx tup, cf⟩]
        else []

def computeTerw6XYBlk (a k : ℕ) : List Terw6XYEntry :=
  let sz := 6 + a - 2 * k + 1
  (List.range sz).flatMap fun ir =>
    (List.range sz).flatMap fun jr =>
      let i := k + ir; let j := k + jr
      (List.range 7).flatMap fun t =>
        if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 6 + t then
          let bv := betaFn (i - a) (j - a) (k - a) (6 - a) (t - a)
          if bv = 0 then []
          else
            (List.range (t + 1)).flatMap fun p =>
              let sv := sFn a t p
              if sv = 0 then []
              else
                let tup : Tuple5 := (6 - (i + j - t), p, i - t, j - t, t - p)
                let isOdd := (t - p) % 2 == 1
                let col := if isOdd then (vXY tup).1 else (vXX tup).1
                let wc := tup.2.2.1 + tup.2.2.2.1 + tup.2.2.2.2
                let cf : ℤ := bv * sv * (3 ^ (6 - t))
                [⟨ir, jr, isOdd, col, wc, cf⟩]
        else []

theorem terw7Table_eq : terw7Table = ak7List.map (fun ak => computeTerw7Blk ak.1 ak.2) := by decide
theorem terw6Table_eq : terw6Table = ak6List.map (fun ak => computeTerw6Blk ak.1 ak.2) := by decide
theorem terw6XYTable_eq : terw6XYTable = ak6List.map (fun ak => computeTerw6XYBlk ak.1 ak.2) := by decide

theorem ak7List_valid : ak7List.all (fun ak => decide (ak.1 ≤ ak.2 ∧ 2 * ak.2 ≤ 7 + ak.1)) = true := by decide
theorem ak6List_valid : ak6List.all (fun ak => decide (ak.1 ≤ ak.2 ∧ 2 * ak.2 ≤ 6 + ak.1)) = true := by decide

theorem terw7_div_exact :
    ak7List.all (fun ak =>
      let a := ak.1; let k := ak.2; let sz := 7 + a - 2 * k + 1
      (List.range sz).all fun ir =>
        (List.range sz).all fun jr =>
          let i := k + ir; let j := k + jr
          (List.range 8).all fun t =>
            if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 7 + t then
              (List.range (t + 1)).all fun p =>
                if (t - p) % 2 = 0 then
                  let tup : Tuple5 := (7 - (i + j - t), p, i - t, j - t, t - p)
                  let denom : ℤ := (3 ^ t) * (3 ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1)) * (6 ^ tup.2.2.2.2)
                  decide (denom ≠ 0 ∧ D_t7 % denom = 0)
                else true
            else true) = true := by decide

theorem terw6_div_exact :
    ak6List.all (fun ak =>
      let a := ak.1; let k := ak.2; let sz := 6 + a - 2 * k + 1
      (List.range sz).all fun ir =>
        (List.range sz).all fun jr =>
          let i := k + ir; let j := k + jr
          (List.range 7).all fun t =>
            if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 6 + t then
              (List.range (t + 1)).all fun p =>
                if (t - p) % 2 = 0 then
                  let tup : Tuple5 := (6 - (i + j - t), p, i - t, j - t, t - p)
                  let denom : ℤ := (3 ^ t) * (3 ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1)) * (6 ^ tup.2.2.2.2)
                  decide (denom ≠ 0 ∧ D_t6 % denom = 0 ∧ toAll6Idx tup < 130 ∧ allEven6List.getD (toAll6Idx tup) (0,0,0,0,0) = tup)
                else true
            else true) = true := by decide

end OqpA49
