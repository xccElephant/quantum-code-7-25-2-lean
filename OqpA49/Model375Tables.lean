import OqpA49.Model375Blocks

/-!
# OqpA49.Model375Tables — Precomputed Pure-`ℤ` Factored Tables & `VecTree` Kernel Data Structures
-/

namespace OqpA49

/-! ### Part 1: Compact Flat Structures & Binary-Tree Accumulator `VecTree` -/

structure SpTerm where
  col : ℕ
  val : ℤ
  deriving Repr, DecidableEq

structure Terw7Entry where
  ir : ℕ
  jr : ℕ
  c7 : ℕ
  cf : ℤ
  sh : ℤ
  deriving Repr, DecidableEq

structure Terw6Entry where
  ir : ℕ
  jr : ℕ
  a6 : ℕ
  cf : ℤ
  deriving Repr, DecidableEq

structure Terw6XYEntry where
  ir : ℕ
  jr : ℕ
  isOdd : Bool
  col : ℕ
  wc : ℕ
  cf : ℤ
  deriving Repr, DecidableEq

structure All6Meta where
  s3Idx : ℕ
  v000 : ℕ
  v001 : ℕ
  v010 : ℕ
  v100 : ℕ
  v011 : ℕ
  v101 : ℕ
  v110 : ℕ
  v111 : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  deriving Repr, DecidableEq

structure DiagTriple where
  v000 : ℕ
  v001 : ℕ
  v010 : ℕ
  v011 : ℕ
  v110 : ℕ
  v111 : ℕ
  deriving Repr, DecidableEq

inductive VecTree
  | leaf (v : ℤ)
  | node (l r : VecTree)
  deriving Repr, DecidableEq

def treeZero : ℕ → VecTree
  | 0 => .leaf 0
  | d + 1 => let z := treeZero d; .node z z

def treeAdd : ℕ → VecTree → ℕ → ℤ → VecTree
  | 0, .leaf v, _, val => .leaf (v + val)
  | d + 1, .node l r, idx, val =>
      if idx % 2 = 0 then .node (treeAdd d l (idx / 2) val) r
      else .node l (treeAdd d r (idx / 2) val)
  | _, t, _, _ => t

def treeScale (c : ℤ) : VecTree → VecTree
  | .leaf v => .leaf (c * v)
  | .node l r => .node (treeScale c l) (treeScale c r)

def treeZipAdd : VecTree → VecTree → VecTree
  | .leaf v1, .leaf v2 => .leaf (v1 + v2)
  | .node l1 r1, .node l2 r2 => .node (treeZipAdd l1 l2) (treeZipAdd r1 r2)
  | t, _ => t

def treeL1 : VecTree → ℤ
  | .leaf v => if v < 0 then -v else v
  | .node l r => treeL1 l + treeL1 r

def treeFold {α : Type} : ℕ → ℕ → ℕ → VecTree → α → (ℕ → ℤ → α → α) → α
  | 0, off, _, .leaf v, acc, f => if v == 0 then acc else f off v acc
  | d + 1, off, step, .node l r, acc, f =>
      let acc1 := treeFold d off (2 * step) l acc f
      treeFold d (off + step) (2 * step) r acc1 f
  | _, _, _, _, acc, _ => acc

def treeOfSparse (d : ℕ) (rows : List SpTerm) : VecTree :=
  rows.foldl (fun acc p => treeAdd d acc p.col p.val) (treeZero d)

def treeAddSparse (d : ℕ) (scale : ℤ) (rows : List SpTerm) (t : VecTree) : VecTree :=
  if scale == 0 then t
  else rows.foldl (fun acc p => treeAdd d acc p.col (scale * p.val)) t

def VecTree.IsDepth : ℕ → VecTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.IsDepth d ∧ r.IsDepth d
  | _, _ => False

noncomputable def treeEval : ℕ → VecTree → (ℕ → ℝ) → ℝ
  | 0, .leaf v, x => (v : ℝ) * x 0
  | d + 1, .node l r, x =>
      treeEval d l (fun k => x (2 * k)) + treeEval d r (fun k => x (2 * k + 1))
  | _, _, _ => 0

noncomputable def evalSparse : List SpTerm → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | ⟨i, c⟩ :: tl, x => (c : ℝ) * x i + evalSparse tl x

lemma treeZero_isDepth (d : ℕ) : (treeZero d).IsDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

lemma treeEval_treeZero (d : ℕ) (x : ℕ → ℝ) : treeEval d (treeZero d) x = 0 := by
  induction d generalizing x with
  | zero => simp [treeZero, treeEval]
  | succ d ih => simp [treeZero, treeEval, ih]

lemma treeAdd_isDepth {d : ℕ} {t : VecTree} (ht : t.IsDepth d) (idx : ℕ) (val : ℤ) :
    (treeAdd d t idx val).IsDepth d := by
  induction d generalizing t idx with
  | zero => cases t <;> simpa [VecTree.IsDepth, treeAdd] using ht
  | succ d ih =>
      cases t with
      | leaf _ => exact ht.elim
      | node l r =>
          obtain ⟨hl, hr⟩ := ht
          unfold treeAdd; split_ifs
          · exact ⟨ih hl _, hr⟩
          · exact ⟨hl, ih hr _⟩

lemma treeEval_treeAdd {d : ℕ} {t : VecTree} (ht : t.IsDepth d) {idx : ℕ} (hidx : idx < 2 ^ d)
    (val : ℤ) (x : ℕ → ℝ) :
    treeEval d (treeAdd d t idx val) x = treeEval d t x + (val : ℝ) * x idx := by
  induction d generalizing t idx x with
  | zero =>
      cases t with
      | leaf v =>
          have h0 : idx = 0 := by omega
          subst h0; simp only [treeAdd, treeEval, Int.cast_add]; ring
      | node _ _ => exact ht.elim
  | succ d ih =>
      cases t with
      | leaf _ => exact ht.elim
      | node l r =>
          obtain ⟨hl, hr⟩ := ht
          have hdiv : idx / 2 < 2 ^ d := by omega
          unfold treeAdd; split_ifs with hmod
          · simp only [treeEval, ih hl hdiv]
            have heq : 2 * (idx / 2) = idx := by omega
            rw [heq]; ring
          · simp only [treeEval, ih hr hdiv]
            have heq : 2 * (idx / 2) + 1 = idx := by omega
            rw [heq]; ring

lemma treeScale_isDepth {d : ℕ} {t : VecTree} (ht : t.IsDepth d) (c : ℤ) :
    (treeScale c t).IsDepth d := by
  induction d generalizing t with
  | zero => cases t <;> simpa [VecTree.IsDepth, treeScale] using ht
  | succ d ih =>
      cases t with
      | leaf _ => exact ht.elim
      | node l r => exact ⟨ih ht.1, ih ht.2⟩

lemma treeEval_treeScale {d : ℕ} {t : VecTree} (ht : t.IsDepth d) (c : ℤ) (x : ℕ → ℝ) :
    treeEval d (treeScale c t) x = (c : ℝ) * treeEval d t x := by
  induction d generalizing t x with
  | zero =>
      cases t with
      | leaf v => simp only [treeScale, treeEval, Int.cast_mul]; ring
      | node _ _ => exact ht.elim
  | succ d ih =>
      cases t with
      | leaf _ => exact ht.elim
      | node l r => simp only [treeScale, treeEval, ih ht.1, ih ht.2]; ring

lemma treeZipAdd_isDepth {d : ℕ} {t1 t2 : VecTree} (h1 : t1.IsDepth d) (h2 : t2.IsDepth d) :
    (treeZipAdd t1 t2).IsDepth d := by
  induction d generalizing t1 t2 with
  | zero => cases t1 <;> cases t2 <;> simpa [VecTree.IsDepth, treeZipAdd] using h1
  | succ d ih =>
      cases t1 with
      | leaf _ => exact h1.elim
      | node l1 r1 =>
          cases t2 with
          | leaf _ => exact h2.elim
          | node l2 r2 => exact ⟨ih h1.1 h2.1, ih h1.2 h2.2⟩

lemma treeEval_treeZipAdd {d : ℕ} {t1 t2 : VecTree} (h1 : t1.IsDepth d) (h2 : t2.IsDepth d)
    (x : ℕ → ℝ) :
    treeEval d (treeZipAdd t1 t2) x = treeEval d t1 x + treeEval d t2 x := by
  induction d generalizing t1 t2 x with
  | zero =>
      cases t1 with
      | leaf v1 =>
          cases t2 with
          | leaf v2 => simp only [treeZipAdd, treeEval, Int.cast_add]; ring
          | node _ _ => exact h2.elim
      | node _ _ => exact h1.elim
  | succ d ih =>
      cases t1 with
      | leaf _ => exact h1.elim
      | node l1 r1 =>
          cases t2 with
          | leaf _ => exact h2.elim
          | node l2 r2 => simp only [treeZipAdd, treeEval, ih h1.1 h2.1, ih h1.2 h2.2]; ring

lemma abs_treeEval_le {d : ℕ} {t : VecTree} (ht : t.IsDepth d) {x : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ k < 2 ^ d, |x k| ≤ B) :
    |treeEval d t x| ≤ B * (treeL1 t : ℝ) := by
  induction d generalizing t x with
  | zero =>
      cases t with
      | leaf v =>
          simp only [treeEval, treeL1, abs_mul]
          have hv : |(v : ℝ)| = ((if v < 0 then -v else v : ℤ) : ℝ) := by
            split_ifs with h
            · rw [abs_of_neg (by exact_mod_cast h)]; push_cast; rfl
            · rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ v))]
          have hnn : (0 : ℝ) ≤ ((if v < 0 then -v else v : ℤ) : ℝ) := by
            have h0 : (0 : ℤ) ≤ if v < 0 then -v else v := by split_ifs <;> omega
            exact_mod_cast h0
          rw [hv, mul_comm]
          exact mul_le_mul_of_nonneg_right (hx 0 (by norm_num)) hnn
      | node _ _ => exact ht.elim
  | succ d ih =>
      cases t with
      | leaf _ => exact ht.elim
      | node l r =>
          simp only [treeEval, treeL1, Int.cast_add]
          have hl := ih ht.1 (fun k hk => hx (2 * k) (by omega))
          have hr := ih ht.2 (fun k hk => hx (2 * k + 1) (by omega))
          calc |treeEval d l (fun k => x (2 * k)) + treeEval d r (fun k => x (2 * k + 1))|
              ≤ |treeEval d l (fun k => x (2 * k))| + |treeEval d r (fun k => x (2 * k + 1))| := abs_add_le _ _
            _ ≤ B * (treeL1 l : ℝ) + B * (treeL1 r : ℝ) := add_le_add hl hr
            _ = B * ((treeL1 l : ℝ) + (treeL1 r : ℝ)) := by ring

lemma treeAddSparse_isDepth {d : ℕ} (scale : ℤ) (rows : List SpTerm) {t : VecTree} (ht : t.IsDepth d) :
    (treeAddSparse d scale rows t).IsDepth d := by
  unfold treeAddSparse
  split_ifs
  · exact ht
  · induction rows generalizing t with
    | nil => exact ht
    | cons hd tl ih => exact ih (treeAdd_isDepth ht hd.col (scale * hd.val))

lemma treeEval_treeAddSparse {d : ℕ} (scale : ℤ) (rows : List SpTerm) {t : VecTree} (ht : t.IsDepth d)
    (hbound : ∀ p ∈ rows, p.col < 2 ^ d) (x : ℕ → ℝ) :
    treeEval d (treeAddSparse d scale rows t) x = treeEval d t x + (scale : ℝ) * evalSparse rows x := by
  unfold treeAddSparse
  by_cases hs : scale = 0
  · subst hs; simp
  · have hs' : (scale == 0) = false := beq_false_of_ne hs
    rw [if_neg (by simp [hs'])]
    induction rows generalizing t with
    | nil => simp [evalSparse]
    | cons hd tl ih =>
        cases hd with
        | mk col val =>
            simp only [List.foldl_cons, evalSparse]
            have hhd : col < 2 ^ d := hbound ⟨col, val⟩ (List.mem_cons_self ..)
            have htl : ∀ p ∈ tl, p.col < 2 ^ d := fun p hp => hbound p (List.mem_cons_of_mem _ hp)
            rw [ih (treeAdd_isDepth ht _ _) htl, treeEval_treeAdd ht hhd, Int.cast_mul]; ring

lemma treeEval_treeOfSparse {d : ℕ} (rows : List SpTerm)
    (hbound : ∀ p ∈ rows, p.col < 2 ^ d) (x : ℕ → ℝ) :
    treeEval d (treeOfSparse d rows) x = evalSparse rows x := by
  have h1 := treeEval_treeAddSparse (d := d) 1 rows (treeZero_isDepth d) hbound x
  unfold treeAddSparse at h1
  simp only [show ((1 : ℤ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, one_mul,
    treeEval_treeZero, zero_add, Int.cast_one] at h1
  exact h1

lemma evalSparse_eq_of_treeOfSparse {d : ℕ} (r1 r2 : List SpTerm)
    (h1 : ∀ p ∈ r1, p.col < 2 ^ d) (h2 : ∀ p ∈ r2, p.col < 2 ^ d)
    (heq : treeOfSparse d r1 = treeOfSparse d r2) (x : ℕ → ℝ) :
    evalSparse r1 x = evalSparse r2 x := by
  rw [← treeEval_treeOfSparse r1 h1 x, ← treeEval_treeOfSparse r2 h2 x, heq]

lemma treeFold_ind {α : Type} {d : ℕ} {t : VecTree} (ht : t.IsDepth d)
    (off step : ℕ) (acc0 : α) (f : ℕ → ℤ → α → α)
    (P_inv : α → Prop) (Φ : α → ℝ) (y : ℕ → ℝ)
    (h0 : P_inv acc0)
    (hf : ∀ (k : ℕ) (v : ℤ) (a : α), P_inv a →
      P_inv (f k v a) ∧ Φ (f k v a) = Φ a + (v : ℝ) * y k) :
    P_inv (treeFold d off step t acc0 f) ∧
    Φ (treeFold d off step t acc0 f) = Φ acc0 + treeEval d t (fun j => y (off + step * j)) := by
  induction d generalizing t off step acc0 with
  | zero =>
      cases t with
      | leaf v =>
          simp only [treeFold, treeEval, mul_zero, add_zero]
          by_cases hv : v = 0
          · subst hv; simp [h0]
          · have hv' : (v == 0) = false := beq_false_of_ne hv
            rw [if_neg (by simp [hv'])]
            exact hf off v acc0 h0
      | node _ _ => exact ht.elim
  | succ d ih =>
      cases t with
      | leaf _ => exact ht.elim
      | node l r =>
          obtain ⟨hl, hr⟩ := ht
          simp only [treeFold, treeEval]
          obtain ⟨h1, hΦ1⟩ := ih hl off (2 * step) acc0 h0
          obtain ⟨h2, hΦ2⟩ := ih hr (off + step) (2 * step) _ h1
          refine ⟨h2, ?_⟩
          rw [hΦ2, hΦ1]
          have hL : (fun j => y (off + 2 * step * j)) = (fun j => y (off + step * (2 * j))) :=
            funext fun j => by congr 1; ring
          have hR : (fun j => y (off + step + 2 * step * j)) = (fun j => y (off + step * (2 * j + 1))) :=
            funext fun j => by congr 1; ring
          rw [hL, hR]; ring

lemma treeFold_sound {α : Type} {d : ℕ} {t : VecTree} (ht : t.IsDepth d)
    (acc0 : α) (f : ℕ → ℤ → α → α)
    (P_inv : α → Prop) (Φ : α → ℝ) (y : ℕ → ℝ)
    (h0 : P_inv acc0)
    (hf : ∀ (k : ℕ) (v : ℤ) (a : α), P_inv a →
      P_inv (f k v a) ∧ Φ (f k v a) = Φ a + (v : ℝ) * y k) :
    P_inv (treeFold d 0 1 t acc0 f) ∧
    Φ (treeFold d 0 1 t acc0 f) = Φ acc0 + treeEval d t y := by
  have h := treeFold_ind ht 0 1 acc0 f P_inv Φ y h0 hf
  simpa using h

/-! ### Part 2: Exact Precomputed Integer Tables -/

def D_t7 : ℤ := 306110016
def D_t6 : ℤ := 34012224

def ak7List : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6), (7, 7)]

def ak6List : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (6, 6)]

def all6MetaTable : List All6Meta := [
  ⟨0, 0, 39, 39, 54, 134, 119, 119, 199, 0, 6, 6⟩,
  ⟨1, 1, 40, 43, 53, 133, 123, 120, 200, 1, 5, 6⟩,
  ⟨2, 2, 41, 46, 51, 131, 126, 121, 201, 2, 4, 6⟩,
  ⟨3, 3, 42, 49, 49, 129, 129, 122, 202, 3, 3, 6⟩,
  ⟨2, 2, 41, 51, 46, 126, 131, 121, 201, 4, 2, 6⟩,
  ⟨1, 1, 40, 53, 43, 123, 133, 120, 200, 5, 1, 6⟩,
  ⟨0, 0, 39, 54, 39, 119, 134, 119, 199, 6, 0, 6⟩,
  ⟨1, 1, 43, 40, 53, 133, 120, 123, 200, 1, 6, 5⟩,
  ⟨4, 4, 44, 44, 52, 132, 124, 124, 203, 2, 5, 5⟩,
  ⟨5, 5, 45, 47, 50, 130, 127, 125, 204, 3, 4, 5⟩,
  ⟨5, 5, 45, 50, 47, 127, 130, 125, 204, 4, 3, 5⟩,
  ⟨4, 4, 44, 52, 44, 124, 132, 124, 203, 5, 2, 5⟩,
  ⟨1, 1, 43, 53, 40, 120, 133, 123, 200, 6, 1, 5⟩,
  ⟨2, 2, 46, 41, 51, 131, 121, 126, 201, 2, 6, 4⟩,
  ⟨5, 5, 47, 45, 50, 130, 125, 127, 204, 3, 5, 4⟩,
  ⟨6, 6, 48, 48, 48, 128, 128, 128, 205, 4, 4, 4⟩,
  ⟨5, 5, 47, 50, 45, 125, 130, 127, 204, 5, 3, 4⟩,
  ⟨2, 2, 46, 51, 41, 121, 131, 126, 201, 6, 2, 4⟩,
  ⟨3, 3, 49, 42, 49, 129, 122, 129, 202, 3, 6, 3⟩,
  ⟨5, 5, 50, 45, 47, 127, 125, 130, 204, 4, 5, 3⟩,
  ⟨5, 5, 50, 47, 45, 125, 127, 130, 204, 5, 4, 3⟩,
  ⟨3, 3, 49, 49, 42, 122, 129, 129, 202, 6, 3, 3⟩,
  ⟨2, 2, 51, 41, 46, 126, 121, 131, 201, 4, 6, 2⟩,
  ⟨4, 4, 52, 44, 44, 124, 124, 132, 203, 5, 5, 2⟩,
  ⟨2, 2, 51, 46, 41, 121, 126, 131, 201, 6, 4, 2⟩,
  ⟨1, 1, 53, 40, 43, 123, 120, 133, 200, 5, 6, 1⟩,
  ⟨1, 1, 53, 43, 40, 120, 123, 133, 200, 6, 5, 1⟩,
  ⟨0, 0, 54, 39, 39, 119, 119, 134, 199, 6, 6, 0⟩,
  ⟨7, 7, 55, 55, 66, 146, 135, 135, 206, 0, 5, 5⟩,
  ⟨8, 8, 56, 58, 65, 145, 138, 136, 207, 1, 4, 5⟩,
  ⟨9, 9, 57, 61, 63, 143, 141, 137, 208, 2, 3, 5⟩,
  ⟨9, 9, 57, 63, 61, 141, 143, 137, 208, 3, 2, 5⟩,
  ⟨8, 8, 56, 65, 58, 138, 145, 136, 207, 4, 1, 5⟩,
  ⟨7, 7, 55, 66, 55, 135, 146, 135, 206, 5, 0, 5⟩,
  ⟨8, 8, 58, 56, 65, 145, 136, 138, 207, 1, 5, 4⟩,
  ⟨10, 10, 59, 59, 64, 144, 139, 139, 209, 2, 4, 4⟩,
  ⟨11, 11, 60, 62, 62, 142, 142, 140, 210, 3, 3, 4⟩,
  ⟨10, 10, 59, 64, 59, 139, 144, 139, 209, 4, 2, 4⟩,
  ⟨8, 8, 58, 65, 56, 136, 145, 138, 207, 5, 1, 4⟩,
  ⟨9, 9, 61, 57, 63, 143, 137, 141, 208, 2, 5, 3⟩,
  ⟨11, 11, 62, 60, 62, 142, 140, 142, 210, 3, 4, 3⟩,
  ⟨11, 11, 62, 62, 60, 140, 142, 142, 210, 4, 3, 3⟩,
  ⟨9, 9, 61, 63, 57, 137, 143, 141, 208, 5, 2, 3⟩,
  ⟨9, 9, 63, 57, 61, 141, 137, 143, 208, 3, 5, 2⟩,
  ⟨10, 10, 64, 59, 59, 139, 139, 144, 209, 4, 4, 2⟩,
  ⟨9, 9, 63, 61, 57, 137, 141, 143, 208, 5, 3, 2⟩,
  ⟨8, 8, 65, 56, 58, 138, 136, 145, 207, 4, 5, 1⟩,
  ⟨8, 8, 65, 58, 56, 136, 138, 145, 207, 5, 4, 1⟩,
  ⟨7, 7, 66, 55, 55, 135, 135, 146, 206, 5, 5, 0⟩,
  ⟨12, 12, 67, 67, 75, 155, 147, 147, 211, 0, 4, 4⟩,
  ⟨13, 13, 68, 70, 74, 154, 150, 148, 212, 1, 3, 4⟩,
  ⟨14, 14, 69, 72, 72, 152, 152, 149, 213, 2, 2, 4⟩,
  ⟨13, 13, 68, 74, 70, 150, 154, 148, 212, 3, 1, 4⟩,
  ⟨12, 12, 67, 75, 67, 147, 155, 147, 211, 4, 0, 4⟩,
  ⟨13, 13, 70, 68, 74, 154, 148, 150, 212, 1, 4, 3⟩,
  ⟨15, 15, 71, 71, 73, 153, 151, 151, 214, 2, 3, 3⟩,
  ⟨15, 15, 71, 73, 71, 151, 153, 151, 214, 3, 2, 3⟩,
  ⟨13, 13, 70, 74, 68, 148, 154, 150, 212, 4, 1, 3⟩,
  ⟨14, 14, 72, 69, 72, 152, 149, 152, 213, 2, 4, 2⟩,
  ⟨15, 15, 73, 71, 71, 151, 151, 153, 214, 3, 3, 2⟩,
  ⟨14, 14, 72, 72, 69, 149, 152, 152, 213, 4, 2, 2⟩,
  ⟨13, 13, 74, 68, 70, 150, 148, 154, 212, 3, 4, 1⟩,
  ⟨13, 13, 74, 70, 68, 148, 150, 154, 212, 4, 3, 1⟩,
  ⟨12, 12, 75, 67, 67, 147, 147, 155, 211, 4, 4, 0⟩,
  ⟨16, 16, 76, 76, 81, 161, 156, 156, 215, 0, 3, 3⟩,
  ⟨17, 17, 77, 78, 80, 160, 158, 157, 216, 1, 2, 3⟩,
  ⟨17, 17, 77, 80, 78, 158, 160, 157, 216, 2, 1, 3⟩,
  ⟨16, 16, 76, 81, 76, 156, 161, 156, 215, 3, 0, 3⟩,
  ⟨17, 17, 78, 77, 80, 160, 157, 158, 216, 1, 3, 2⟩,
  ⟨18, 18, 79, 79, 79, 159, 159, 159, 217, 2, 2, 2⟩,
  ⟨17, 17, 78, 80, 77, 157, 160, 158, 216, 3, 1, 2⟩,
  ⟨17, 17, 80, 77, 78, 158, 157, 160, 216, 2, 3, 1⟩,
  ⟨17, 17, 80, 78, 77, 157, 158, 160, 216, 3, 2, 1⟩,
  ⟨16, 16, 81, 76, 76, 156, 156, 161, 215, 3, 3, 0⟩,
  ⟨19, 19, 82, 82, 85, 165, 162, 162, 218, 0, 2, 2⟩,
  ⟨20, 20, 83, 84, 84, 164, 164, 163, 219, 1, 1, 2⟩,
  ⟨19, 19, 82, 85, 82, 162, 165, 162, 218, 2, 0, 2⟩,
  ⟨20, 20, 84, 83, 84, 164, 163, 164, 219, 1, 2, 1⟩,
  ⟨20, 20, 84, 84, 83, 163, 164, 164, 219, 2, 1, 1⟩,
  ⟨19, 19, 85, 82, 82, 162, 162, 165, 218, 2, 2, 0⟩,
  ⟨21, 21, 86, 86, 87, 167, 166, 166, 220, 0, 1, 1⟩,
  ⟨21, 21, 86, 87, 86, 166, 167, 166, 220, 1, 0, 1⟩,
  ⟨21, 21, 87, 86, 86, 166, 166, 167, 220, 1, 1, 0⟩,
  ⟨22, 22, 88, 88, 88, 168, 168, 168, 221, 0, 0, 0⟩,
  ⟨23, 23, 89, 89, 97, 177, 169, 169, 222, 2, 6, 6⟩,
  ⟨24, 24, 90, 92, 96, 176, 172, 170, 223, 3, 5, 6⟩,
  ⟨25, 25, 91, 94, 94, 174, 174, 171, 224, 4, 4, 6⟩,
  ⟨24, 24, 90, 96, 92, 172, 176, 170, 223, 5, 3, 6⟩,
  ⟨23, 23, 89, 97, 89, 169, 177, 169, 222, 6, 2, 6⟩,
  ⟨24, 24, 92, 90, 96, 176, 170, 172, 223, 3, 6, 5⟩,
  ⟨26, 26, 93, 93, 95, 175, 173, 173, 225, 4, 5, 5⟩,
  ⟨26, 26, 93, 95, 93, 173, 175, 173, 225, 5, 4, 5⟩,
  ⟨24, 24, 92, 96, 90, 170, 176, 172, 223, 6, 3, 5⟩,
  ⟨25, 25, 94, 91, 94, 174, 171, 174, 224, 4, 6, 4⟩,
  ⟨26, 26, 95, 93, 93, 173, 173, 175, 225, 5, 5, 4⟩,
  ⟨25, 25, 94, 94, 91, 171, 174, 174, 224, 6, 4, 4⟩,
  ⟨24, 24, 96, 90, 92, 172, 170, 176, 223, 5, 6, 3⟩,
  ⟨24, 24, 96, 92, 90, 170, 172, 176, 223, 6, 5, 3⟩,
  ⟨23, 23, 97, 89, 89, 169, 169, 177, 222, 6, 6, 2⟩,
  ⟨27, 27, 98, 98, 103, 183, 178, 178, 226, 2, 5, 5⟩,
  ⟨28, 28, 99, 100, 102, 182, 180, 179, 227, 3, 4, 5⟩,
  ⟨28, 28, 99, 102, 100, 180, 182, 179, 227, 4, 3, 5⟩,
  ⟨27, 27, 98, 103, 98, 178, 183, 178, 226, 5, 2, 5⟩,
  ⟨28, 28, 100, 99, 102, 182, 179, 180, 227, 3, 5, 4⟩,
  ⟨29, 29, 101, 101, 101, 181, 181, 181, 228, 4, 4, 4⟩,
  ⟨28, 28, 100, 102, 99, 179, 182, 180, 227, 5, 3, 4⟩,
  ⟨28, 28, 102, 99, 100, 180, 179, 182, 227, 4, 5, 3⟩,
  ⟨28, 28, 102, 100, 99, 179, 180, 182, 227, 5, 4, 3⟩,
  ⟨27, 27, 103, 98, 98, 178, 178, 183, 226, 5, 5, 2⟩,
  ⟨30, 30, 104, 104, 107, 187, 184, 184, 229, 2, 4, 4⟩,
  ⟨31, 31, 105, 106, 106, 186, 186, 185, 230, 3, 3, 4⟩,
  ⟨30, 30, 104, 107, 104, 184, 187, 184, 229, 4, 2, 4⟩,
  ⟨31, 31, 106, 105, 106, 186, 185, 186, 230, 3, 4, 3⟩,
  ⟨31, 31, 106, 106, 105, 185, 186, 186, 230, 4, 3, 3⟩,
  ⟨30, 30, 107, 104, 104, 184, 184, 187, 229, 4, 4, 2⟩,
  ⟨32, 32, 108, 108, 109, 189, 188, 188, 231, 2, 3, 3⟩,
  ⟨32, 32, 108, 109, 108, 188, 189, 188, 231, 3, 2, 3⟩,
  ⟨32, 32, 109, 108, 108, 188, 188, 189, 231, 3, 3, 2⟩,
  ⟨33, 33, 110, 110, 110, 190, 190, 190, 232, 2, 2, 2⟩,
  ⟨34, 34, 111, 111, 114, 194, 191, 191, 233, 4, 6, 6⟩,
  ⟨35, 35, 112, 113, 113, 193, 193, 192, 234, 5, 5, 6⟩,
  ⟨34, 34, 111, 114, 111, 191, 194, 191, 233, 6, 4, 6⟩,
  ⟨35, 35, 113, 112, 113, 193, 192, 193, 234, 5, 6, 5⟩,
  ⟨35, 35, 113, 113, 112, 192, 193, 193, 234, 6, 5, 5⟩,
  ⟨34, 34, 114, 111, 111, 191, 191, 194, 233, 6, 6, 4⟩,
  ⟨36, 36, 115, 115, 116, 196, 195, 195, 235, 4, 5, 5⟩,
  ⟨36, 36, 115, 116, 115, 195, 196, 195, 235, 5, 4, 5⟩,
  ⟨36, 36, 116, 115, 115, 195, 195, 196, 235, 5, 5, 4⟩,
  ⟨37, 37, 117, 117, 117, 197, 197, 197, 236, 4, 4, 4⟩,
  ⟨38, 38, 118, 118, 118, 198, 198, 198, 237, 6, 6, 6⟩
]

private def x7Row_0 : List SpTerm := [⟨0, 7⟩, ⟨39, -14⟩, ⟨54, 7⟩, ⟨119, -14⟩, ⟨134, 7⟩, ⟨199, 7⟩, ⟨260, 81648⟩]
private def x7Row_1 : List SpTerm := [⟨0, 1⟩, ⟨1, 6⟩, ⟨40, -6⟩, ⟨43, -6⟩, ⟨53, 6⟩, ⟨54, -1⟩, ⟨120, -6⟩, ⟨123, -6⟩, ⟨133, 6⟩, ⟨134, -1⟩, ⟨199, 1⟩, ⟨200, 6⟩, ⟨245, 11664⟩, ⟨259, 69984⟩]
private def x7Row_2 : List SpTerm := [⟨1, 2⟩, ⟨2, 5⟩, ⟨40, -2⟩, ⟨41, -5⟩, ⟨43, 2⟩, ⟨46, -5⟩, ⟨51, 5⟩, ⟨53, -2⟩, ⟨120, -2⟩, ⟨121, -5⟩, ⟨123, 2⟩, ⟨126, -5⟩, ⟨131, 5⟩, ⟨133, -2⟩, ⟨200, 2⟩, ⟨201, 5⟩, ⟨249, 23328⟩, ⟨257, 58320⟩]
private def x7Row_3 : List SpTerm := [⟨2, 3⟩, ⟨3, 4⟩, ⟨41, -3⟩, ⟨42, -4⟩, ⟨46, 3⟩, ⟨51, -3⟩, ⟨121, -3⟩, ⟨122, -4⟩, ⟨126, 3⟩, ⟨131, -3⟩, ⟨201, 3⟩, ⟨202, 4⟩, ⟨252, 34992⟩, ⟨255, 46656⟩]
private def x7Row_4 : List SpTerm := [⟨1, 2⟩, ⟨4, 5⟩, ⟨40, 2⟩, ⟨43, -2⟩, ⟨44, -10⟩, ⟨52, 5⟩, ⟨53, -2⟩, ⟨120, 2⟩, ⟨123, -2⟩, ⟨124, -10⟩, ⟨132, 5⟩, ⟨133, -2⟩, ⟨200, 2⟩, ⟨203, 5⟩, ⟨246, 23328⟩, ⟨258, 58320⟩]
private def x7Row_5 : List SpTerm := [⟨2, 1⟩, ⟨4, 2⟩, ⟨5, 4⟩, ⟨41, 1⟩, ⟨45, -4⟩, ⟨46, -1⟩, ⟨47, -4⟩, ⟨50, 4⟩, ⟨51, -1⟩, ⟨52, -2⟩, ⟨121, 1⟩, ⟨125, -4⟩, ⟨126, -1⟩, ⟨127, -4⟩, ⟨130, 4⟩, ⟨131, -1⟩, ⟨132, -2⟩, ⟨201, 1⟩, ⟨203, 2⟩, ⟨204, 4⟩, ⟨247, 11664⟩, ⟨250, 23328⟩, ⟨256, 46656⟩]
private def x7Row_6 : List SpTerm := [⟨3, 1⟩, ⟨5, 6⟩, ⟨42, 1⟩, ⟨45, -6⟩, ⟨47, 6⟩, ⟨49, -2⟩, ⟨50, -6⟩, ⟨122, 1⟩, ⟨125, -6⟩, ⟨127, 6⟩, ⟨129, -2⟩, ⟨130, -6⟩, ⟨202, 1⟩, ⟨204, 6⟩, ⟨248, 11664⟩, ⟨253, 69984⟩]
private def x7Row_7 : List SpTerm := [⟨5, 4⟩, ⟨6, 3⟩, ⟨45, 4⟩, ⟨47, -4⟩, ⟨48, -3⟩, ⟨50, -4⟩, ⟨125, 4⟩, ⟨127, -4⟩, ⟨128, -3⟩, ⟨130, -4⟩, ⟨204, 4⟩, ⟨205, 3⟩, ⟨251, 46656⟩, ⟨254, 34992⟩]
private def x7Row_8 : List SpTerm := [⟨0, 1⟩, ⟨7, 6⟩, ⟨39, 2⟩, ⟨54, 1⟩, ⟨55, -12⟩, ⟨66, 6⟩, ⟨119, 2⟩, ⟨134, 1⟩, ⟨135, -12⟩, ⟨146, 6⟩, ⟨199, 1⟩, ⟨206, 6⟩, ⟨272, 23328⟩]
private def x7Row_9 : List SpTerm := [⟨1, 1⟩, ⟨7, 1⟩, ⟨8, 5⟩, ⟨40, 1⟩, ⟨43, 1⟩, ⟨53, 1⟩, ⟨56, -5⟩, ⟨58, -5⟩, ⟨65, 5⟩, ⟨66, -1⟩, ⟨120, 1⟩, ⟨123, 1⟩, ⟨133, 1⟩, ⟨136, -5⟩, ⟨138, -5⟩, ⟨145, 5⟩, ⟨146, -1⟩, ⟨200, 1⟩, ⟨206, 1⟩, ⟨207, 5⟩, ⟨261, 3888⟩, ⟨271, 19440⟩]
private def x7Row_10 : List SpTerm := [⟨2, 1⟩, ⟨8, 2⟩, ⟨9, 4⟩, ⟨41, 1⟩, ⟨46, 1⟩, ⟨51, 1⟩, ⟨56, -2⟩, ⟨57, -4⟩, ⟨58, 2⟩, ⟨61, -4⟩, ⟨63, 4⟩, ⟨65, -2⟩, ⟨121, 1⟩, ⟨126, 1⟩, ⟨131, 1⟩, ⟨136, -2⟩, ⟨137, -4⟩, ⟨138, 2⟩, ⟨141, -4⟩, ⟨143, 4⟩, ⟨145, -2⟩, ⟨201, 1⟩, ⟨207, 2⟩, ⟨208, 4⟩, ⟨264, 7776⟩, ⟨269, 15552⟩]
private def x7Row_11 : List SpTerm := [⟨3, 1⟩, ⟨9, 6⟩, ⟨42, 1⟩, ⟨49, 2⟩, ⟨57, -6⟩, ⟨61, 6⟩, ⟨63, -6⟩, ⟨122, 1⟩, ⟨129, 2⟩, ⟨137, -6⟩, ⟨141, 6⟩, ⟨143, -6⟩, ⟨202, 1⟩, ⟨208, 6⟩, ⟨267, 23328⟩]
private def x7Row_12 : List SpTerm := [⟨4, 1⟩, ⟨8, 2⟩, ⟨10, 4⟩, ⟨44, 2⟩, ⟨52, 1⟩, ⟨56, 2⟩, ⟨58, -2⟩, ⟨59, -8⟩, ⟨64, 4⟩, ⟨65, -2⟩, ⟨124, 2⟩, ⟨132, 1⟩, ⟨136, 2⟩, ⟨138, -2⟩, ⟨139, -8⟩, ⟨144, 4⟩, ⟨145, -2⟩, ⟨203, 1⟩, ⟨207, 2⟩, ⟨209, 4⟩, ⟨262, 7776⟩, ⟨270, 15552⟩]
private def x7Row_13 : List SpTerm := [⟨5, 1⟩, ⟨9, 1⟩, ⟨10, 2⟩, ⟨11, 3⟩, ⟨45, 1⟩, ⟨47, 1⟩, ⟨50, 1⟩, ⟨57, 1⟩, ⟨60, -3⟩, ⟨61, -1⟩, ⟨63, -1⟩, ⟨64, -2⟩, ⟨125, 1⟩, ⟨127, 1⟩, ⟨130, 1⟩, ⟨137, 1⟩, ⟨140, -3⟩, ⟨141, -1⟩, ⟨143, -1⟩, ⟨144, -2⟩, ⟨204, 1⟩, ⟨208, 1⟩, ⟨209, 2⟩, ⟨210, 3⟩, ⟨263, 3888⟩, ⟨265, 7776⟩, ⟨268, 11664⟩]
private def x7Row_14 : List SpTerm := [⟨6, 1⟩, ⟨11, 6⟩, ⟨48, 3⟩, ⟨60, 6⟩, ⟨62, -12⟩, ⟨128, 3⟩, ⟨140, 6⟩, ⟨142, -12⟩, ⟨205, 1⟩, ⟨210, 6⟩, ⟨266, 23328⟩]
private def x7Row_15 : List SpTerm := [⟨7, 2⟩, ⟨12, 5⟩, ⟨55, 4⟩, ⟨66, 2⟩, ⟨67, -10⟩, ⟨75, 5⟩, ⟨135, 4⟩, ⟨146, 2⟩, ⟨147, -10⟩, ⟨155, 5⟩, ⟨206, 2⟩, ⟨211, 5⟩, ⟨281, 6480⟩]
private def x7Row_16 : List SpTerm := [⟨8, 2⟩, ⟨12, 1⟩, ⟨13, 4⟩, ⟨56, 2⟩, ⟨58, 2⟩, ⟨65, 2⟩, ⟨68, -4⟩, ⟨70, -4⟩, ⟨74, 4⟩, ⟨75, -1⟩, ⟨136, 2⟩, ⟨138, 2⟩, ⟨145, 2⟩, ⟨148, -4⟩, ⟨150, -4⟩, ⟨154, 4⟩, ⟨155, -1⟩, ⟨207, 2⟩, ⟨211, 1⟩, ⟨212, 4⟩, ⟨273, 1296⟩, ⟨280, 5184⟩]
private def x7Row_17 : List SpTerm := [⟨9, 2⟩, ⟨13, 2⟩, ⟨14, 3⟩, ⟨57, 2⟩, ⟨61, 2⟩, ⟨63, 2⟩, ⟨68, -2⟩, ⟨69, -3⟩, ⟨70, 2⟩, ⟨74, -2⟩, ⟨137, 2⟩, ⟨141, 2⟩, ⟨143, 2⟩, ⟨148, -2⟩, ⟨149, -3⟩, ⟨150, 2⟩, ⟨154, -2⟩, ⟨208, 2⟩, ⟨212, 2⟩, ⟨213, 3⟩, ⟨276, 2592⟩, ⟨278, 3888⟩]
private def x7Row_18 : List SpTerm := [⟨10, 2⟩, ⟨13, 2⟩, ⟨15, 3⟩, ⟨59, 4⟩, ⟨64, 2⟩, ⟨68, 2⟩, ⟨70, -2⟩, ⟨71, -6⟩, ⟨73, 3⟩, ⟨74, -2⟩, ⟨139, 4⟩, ⟨144, 2⟩, ⟨148, 2⟩, ⟨150, -2⟩, ⟨151, -6⟩, ⟨153, 3⟩, ⟨154, -2⟩, ⟨209, 2⟩, ⟨212, 2⟩, ⟨214, 3⟩, ⟨274, 2592⟩, ⟨279, 3888⟩]
private def x7Row_19 : List SpTerm := [⟨11, 2⟩, ⟨14, 1⟩, ⟨15, 4⟩, ⟨60, 2⟩, ⟨62, 4⟩, ⟨69, 1⟩, ⟨72, -2⟩, ⟨73, -4⟩, ⟨140, 2⟩, ⟨142, 4⟩, ⟨149, 1⟩, ⟨152, -2⟩, ⟨153, -4⟩, ⟨210, 2⟩, ⟨213, 1⟩, ⟨214, 4⟩, ⟨275, 1296⟩, ⟨277, 5184⟩]
private def x7Row_20 : List SpTerm := [⟨12, 3⟩, ⟨16, 4⟩, ⟨67, 6⟩, ⟨75, 3⟩, ⟨76, -8⟩, ⟨81, 4⟩, ⟨147, 6⟩, ⟨155, 3⟩, ⟨156, -8⟩, ⟨161, 4⟩, ⟨211, 3⟩, ⟨215, 4⟩, ⟨287, 1728⟩]
private def x7Row_21 : List SpTerm := [⟨13, 3⟩, ⟨16, 1⟩, ⟨17, 3⟩, ⟨68, 3⟩, ⟨70, 3⟩, ⟨74, 3⟩, ⟨77, -3⟩, ⟨78, -3⟩, ⟨80, 3⟩, ⟨81, -1⟩, ⟨148, 3⟩, ⟨150, 3⟩, ⟨154, 3⟩, ⟨157, -3⟩, ⟨158, -3⟩, ⟨160, 3⟩, ⟨161, -1⟩, ⟨212, 3⟩, ⟨215, 1⟩, ⟨216, 3⟩, ⟨282, 432⟩, ⟨286, 1296⟩]
private def x7Row_22 : List SpTerm := [⟨14, 3⟩, ⟨17, 4⟩, ⟨69, 3⟩, ⟨72, 6⟩, ⟨77, -4⟩, ⟨78, 4⟩, ⟨80, -4⟩, ⟨149, 3⟩, ⟨152, 6⟩, ⟨157, -4⟩, ⟨158, 4⟩, ⟨160, -4⟩, ⟨213, 3⟩, ⟨216, 4⟩, ⟨284, 1728⟩]
private def x7Row_23 : List SpTerm := [⟨15, 3⟩, ⟨17, 2⟩, ⟨18, 2⟩, ⟨71, 6⟩, ⟨73, 3⟩, ⟨77, 2⟩, ⟨78, -2⟩, ⟨79, -2⟩, ⟨80, -2⟩, ⟨151, 6⟩, ⟨153, 3⟩, ⟨157, 2⟩, ⟨158, -2⟩, ⟨159, -2⟩, ⟨160, -2⟩, ⟨214, 3⟩, ⟨216, 2⟩, ⟨217, 2⟩, ⟨283, 864⟩, ⟨285, 864⟩]
private def x7Row_24 : List SpTerm := [⟨16, 4⟩, ⟨19, 3⟩, ⟨76, 8⟩, ⟨81, 4⟩, ⟨82, -6⟩, ⟨85, 3⟩, ⟨156, 8⟩, ⟨161, 4⟩, ⟨162, -6⟩, ⟨165, 3⟩, ⟨215, 4⟩, ⟨218, 3⟩, ⟨291, 432⟩]
private def x7Row_25 : List SpTerm := [⟨17, 4⟩, ⟨19, 1⟩, ⟨20, 2⟩, ⟨77, 4⟩, ⟨78, 4⟩, ⟨80, 4⟩, ⟨83, -2⟩, ⟨85, -1⟩, ⟨157, 4⟩, ⟨158, 4⟩, ⟨160, 4⟩, ⟨163, -2⟩, ⟨165, -1⟩, ⟨216, 4⟩, ⟨218, 1⟩, ⟨219, 2⟩, ⟨288, 144⟩, ⟨290, 288⟩]
private def x7Row_26 : List SpTerm := [⟨18, 4⟩, ⟨20, 3⟩, ⟨79, 12⟩, ⟨83, 3⟩, ⟨84, -6⟩, ⟨159, 12⟩, ⟨163, 3⟩, ⟨164, -6⟩, ⟨217, 4⟩, ⟨219, 3⟩, ⟨289, 432⟩]
private def x7Row_27 : List SpTerm := [⟨19, 5⟩, ⟨21, 2⟩, ⟨82, 10⟩, ⟨85, 5⟩, ⟨86, -4⟩, ⟨87, 2⟩, ⟨162, 10⟩, ⟨165, 5⟩, ⟨166, -4⟩, ⟨167, 2⟩, ⟨218, 5⟩, ⟨220, 2⟩, ⟨293, 96⟩]
private def x7Row_28 : List SpTerm := [⟨20, 5⟩, ⟨21, 2⟩, ⟨83, 5⟩, ⟨84, 10⟩, ⟨87, -2⟩, ⟨163, 5⟩, ⟨164, 10⟩, ⟨167, -2⟩, ⟨219, 5⟩, ⟨220, 2⟩, ⟨292, 96⟩]
private def x7Row_29 : List SpTerm := [⟨21, 6⟩, ⟨22, 1⟩, ⟨86, 12⟩, ⟨87, 6⟩, ⟨88, -1⟩, ⟨166, 12⟩, ⟨167, 6⟩, ⟨168, -1⟩, ⟨220, 6⟩, ⟨221, 1⟩, ⟨294, 16⟩]
private def x7Row_30 : List SpTerm := [⟨22, 7⟩, ⟨88, 21⟩, ⟨168, 21⟩, ⟨221, 7⟩]
private def x7Row_31 : List SpTerm := [⟨23, 5⟩, ⟨89, -10⟩, ⟨97, 5⟩, ⟨169, -10⟩, ⟨177, 5⟩, ⟨222, 5⟩, ⟨303, -233280⟩, ⟨325, -93312⟩, ⟨336, -46656⟩]
private def x7Row_32 : List SpTerm := [⟨23, 1⟩, ⟨24, 4⟩, ⟨90, -4⟩, ⟨92, -4⟩, ⟨96, 4⟩, ⟨97, -1⟩, ⟨170, -4⟩, ⟨172, -4⟩, ⟨176, 4⟩, ⟨177, -1⟩, ⟨222, 1⟩, ⟨223, 4⟩, ⟨295, -46656⟩, ⟨302, -186624⟩, ⟨326, -46656⟩, ⟨328, -46656⟩, ⟨335, -46656⟩]
private def x7Row_33 : List SpTerm := [⟨24, 2⟩, ⟨25, 3⟩, ⟨90, -2⟩, ⟨91, -3⟩, ⟨92, 2⟩, ⟨96, -2⟩, ⟨170, -2⟩, ⟨171, -3⟩, ⟨172, 2⟩, ⟨176, -2⟩, ⟨223, 2⟩, ⟨224, 3⟩, ⟨298, -93312⟩, ⟨300, -139968⟩, ⟨327, -46656⟩, ⟨331, -46656⟩, ⟨333, -46656⟩]
private def x7Row_34 : List SpTerm := [⟨24, 2⟩, ⟨26, 3⟩, ⟨90, 2⟩, ⟨92, -2⟩, ⟨93, -6⟩, ⟨95, 3⟩, ⟨96, -2⟩, ⟨170, 2⟩, ⟨172, -2⟩, ⟨173, -6⟩, ⟨175, 3⟩, ⟨176, -2⟩, ⟨223, 2⟩, ⟨225, 3⟩, ⟨296, -93312⟩, ⟨301, -139968⟩, ⟨329, -93312⟩, ⟨334, -46656⟩]
private def x7Row_35 : List SpTerm := [⟨25, 1⟩, ⟨26, 4⟩, ⟨91, 1⟩, ⟨94, -2⟩, ⟨95, -4⟩, ⟨171, 1⟩, ⟨174, -2⟩, ⟨175, -4⟩, ⟨224, 1⟩, ⟨225, 4⟩, ⟨297, -46656⟩, ⟨299, -186624⟩, ⟨330, -46656⟩, ⟨332, -93312⟩]
private def x7Row_36 : List SpTerm := [⟨23, 1⟩, ⟨27, 4⟩, ⟨89, 2⟩, ⟨97, 1⟩, ⟨98, -8⟩, ⟨103, 4⟩, ⟨169, 2⟩, ⟨177, 1⟩, ⟨178, -8⟩, ⟨183, 4⟩, ⟨222, 1⟩, ⟨226, 4⟩, ⟨309, -62208⟩, ⟨337, -31104⟩, ⟨345, -15552⟩]
private def x7Row_37 : List SpTerm := [⟨24, 1⟩, ⟨27, 1⟩, ⟨28, 3⟩, ⟨90, 1⟩, ⟨92, 1⟩, ⟨96, 1⟩, ⟨99, -3⟩, ⟨100, -3⟩, ⟨102, 3⟩, ⟨103, -1⟩, ⟨170, 1⟩, ⟨172, 1⟩, ⟨176, 1⟩, ⟨179, -3⟩, ⟨180, -3⟩, ⟨182, 3⟩, ⟨183, -1⟩, ⟨223, 1⟩, ⟨226, 1⟩, ⟨227, 3⟩, ⟨304, -15552⟩, ⟨308, -46656⟩, ⟨338, -15552⟩, ⟨340, -15552⟩, ⟨344, -15552⟩]
private def x7Row_38 : List SpTerm := [⟨25, 1⟩, ⟨28, 4⟩, ⟨91, 1⟩, ⟨94, 2⟩, ⟨99, -4⟩, ⟨100, 4⟩, ⟨102, -4⟩, ⟨171, 1⟩, ⟨174, 2⟩, ⟨179, -4⟩, ⟨180, 4⟩, ⟨182, -4⟩, ⟨224, 1⟩, ⟨227, 4⟩, ⟨306, -62208⟩, ⟨339, -15552⟩, ⟨342, -31104⟩]
private def x7Row_39 : List SpTerm := [⟨26, 1⟩, ⟨28, 2⟩, ⟨29, 2⟩, ⟨93, 2⟩, ⟨95, 1⟩, ⟨99, 2⟩, ⟨100, -2⟩, ⟨101, -2⟩, ⟨102, -2⟩, ⟨173, 2⟩, ⟨175, 1⟩, ⟨179, 2⟩, ⟨180, -2⟩, ⟨181, -2⟩, ⟨182, -2⟩, ⟨225, 1⟩, ⟨227, 2⟩, ⟨228, 2⟩, ⟨305, -31104⟩, ⟨307, -31104⟩, ⟨341, -31104⟩, ⟨343, -15552⟩]
private def x7Row_40 : List SpTerm := [⟨27, 2⟩, ⟨30, 3⟩, ⟨98, 4⟩, ⟨103, 2⟩, ⟨104, -6⟩, ⟨107, 3⟩, ⟨178, 4⟩, ⟨183, 2⟩, ⟨184, -6⟩, ⟨187, 3⟩, ⟨226, 2⟩, ⟨229, 3⟩, ⟨313, -15552⟩, ⟨346, -10368⟩, ⟨351, -5184⟩]
private def x7Row_41 : List SpTerm := [⟨28, 2⟩, ⟨30, 1⟩, ⟨31, 2⟩, ⟨99, 2⟩, ⟨100, 2⟩, ⟨102, 2⟩, ⟨105, -2⟩, ⟨107, -1⟩, ⟨179, 2⟩, ⟨180, 2⟩, ⟨182, 2⟩, ⟨185, -2⟩, ⟨187, -1⟩, ⟨227, 2⟩, ⟨229, 1⟩, ⟨230, 2⟩, ⟨310, -5184⟩, ⟨312, -10368⟩, ⟨347, -5184⟩, ⟨348, -5184⟩, ⟨350, -5184⟩]
private def x7Row_42 : List SpTerm := [⟨29, 2⟩, ⟨31, 3⟩, ⟨101, 6⟩, ⟨105, 3⟩, ⟨106, -6⟩, ⟨181, 6⟩, ⟨185, 3⟩, ⟨186, -6⟩, ⟨228, 2⟩, ⟨230, 3⟩, ⟨311, -15552⟩, ⟨349, -15552⟩]
private def x7Row_43 : List SpTerm := [⟨30, 3⟩, ⟨32, 2⟩, ⟨104, 6⟩, ⟨107, 3⟩, ⟨108, -4⟩, ⟨109, 2⟩, ⟨184, 6⟩, ⟨187, 3⟩, ⟨188, -4⟩, ⟨189, 2⟩, ⟨229, 3⟩, ⟨231, 2⟩, ⟨315, -3456⟩, ⟨352, -3456⟩, ⟨355, -1728⟩]
private def x7Row_44 : List SpTerm := [⟨31, 3⟩, ⟨32, 2⟩, ⟨105, 3⟩, ⟨106, 6⟩, ⟨109, -2⟩, ⟨185, 3⟩, ⟨186, 6⟩, ⟨189, -2⟩, ⟨230, 3⟩, ⟨231, 2⟩, ⟨314, -3456⟩, ⟨353, -1728⟩, ⟨354, -3456⟩]
private def x7Row_45 : List SpTerm := [⟨32, 4⟩, ⟨33, 1⟩, ⟨108, 8⟩, ⟨109, 4⟩, ⟨110, -1⟩, ⟨188, 8⟩, ⟨189, 4⟩, ⟨190, -1⟩, ⟨231, 4⟩, ⟨232, 1⟩, ⟨316, -576⟩, ⟨356, -1152⟩, ⟨357, -576⟩]
private def x7Row_46 : List SpTerm := [⟨33, 5⟩, ⟨110, 15⟩, ⟨190, 15⟩, ⟨232, 5⟩, ⟨358, -576⟩]
private def x7Row_47 : List SpTerm := [⟨34, 3⟩, ⟨111, -6⟩, ⟨114, 3⟩, ⟨191, -6⟩, ⟨194, 3⟩, ⟨233, 3⟩, ⟨320, 559872⟩, ⟨359, 746496⟩, ⟨364, 373248⟩]
private def x7Row_48 : List SpTerm := [⟨34, 1⟩, ⟨35, 2⟩, ⟨112, -2⟩, ⟨114, -1⟩, ⟨192, -2⟩, ⟨194, -1⟩, ⟨233, 1⟩, ⟨234, 2⟩, ⟨317, 186624⟩, ⟨319, 373248⟩, ⟨360, 373248⟩, ⟨361, 373248⟩, ⟨363, 373248⟩]
private def x7Row_49 : List SpTerm := [⟨35, 3⟩, ⟨112, 3⟩, ⟨113, -6⟩, ⟨192, 3⟩, ⟨193, -6⟩, ⟨234, 3⟩, ⟨318, 559872⟩, ⟨362, 1119744⟩]
private def x7Row_50 : List SpTerm := [⟨34, 1⟩, ⟨36, 2⟩, ⟨111, 2⟩, ⟨114, 1⟩, ⟨115, -4⟩, ⟨116, 2⟩, ⟨191, 2⟩, ⟨194, 1⟩, ⟨195, -4⟩, ⟨196, 2⟩, ⟨233, 1⟩, ⟨235, 2⟩, ⟨322, 124416⟩, ⟨365, 248832⟩, ⟨368, 124416⟩]
private def x7Row_51 : List SpTerm := [⟨35, 1⟩, ⟨36, 2⟩, ⟨112, 1⟩, ⟨113, 2⟩, ⟨116, -2⟩, ⟨192, 1⟩, ⟨193, 2⟩, ⟨196, -2⟩, ⟨234, 1⟩, ⟨235, 2⟩, ⟨321, 124416⟩, ⟨366, 124416⟩, ⟨367, 248832⟩]
private def x7Row_52 : List SpTerm := [⟨36, 2⟩, ⟨37, 1⟩, ⟨115, 4⟩, ⟨116, 2⟩, ⟨117, -1⟩, ⟨195, 4⟩, ⟨196, 2⟩, ⟨197, -1⟩, ⟨235, 2⟩, ⟨236, 1⟩, ⟨323, 20736⟩, ⟨369, 82944⟩, ⟨370, 41472⟩]
private def x7Row_53 : List SpTerm := [⟨37, 3⟩, ⟨117, 9⟩, ⟨197, 9⟩, ⟨236, 3⟩, ⟨371, 41472⟩]
private def x7Row_54 : List SpTerm := [⟨38, 1⟩, ⟨118, -1⟩, ⟨198, -1⟩, ⟨237, 1⟩, ⟨324, -746496⟩, ⟨372, -4478976⟩, ⟨373, -2239488⟩]
private def x7Row_55 : List SpTerm := [⟨38, 1⟩, ⟨118, 3⟩, ⟨198, 3⟩, ⟨237, 1⟩, ⟨374, -2239488⟩]
def x7MapTable : List (List SpTerm) := [x7Row_0, x7Row_1, x7Row_2, x7Row_3, x7Row_4, x7Row_5, x7Row_6, x7Row_7, x7Row_8, x7Row_9, x7Row_10, x7Row_11, x7Row_12, x7Row_13, x7Row_14, x7Row_15, x7Row_16, x7Row_17, x7Row_18, x7Row_19, x7Row_20, x7Row_21, x7Row_22, x7Row_23, x7Row_24, x7Row_25, x7Row_26, x7Row_27, x7Row_28, x7Row_29, x7Row_30, x7Row_31, x7Row_32, x7Row_33, x7Row_34, x7Row_35, x7Row_36, x7Row_37, x7Row_38, x7Row_39, x7Row_40, x7Row_41, x7Row_42, x7Row_43, x7Row_44, x7Row_45, x7Row_46, x7Row_47, x7Row_48, x7Row_49, x7Row_50, x7Row_51, x7Row_52, x7Row_53, x7Row_54, x7Row_55]

private def xT1Row_0 : List SpTerm := [⟨0, 1⟩, ⟨39, 2⟩, ⟨54, 1⟩, ⟨119, 2⟩, ⟨134, 1⟩, ⟨199, 1⟩]
private def xT1Row_1 : List SpTerm := [⟨1, 1⟩, ⟨40, 1⟩, ⟨43, 1⟩, ⟨53, 1⟩, ⟨120, 1⟩, ⟨123, 1⟩, ⟨133, 1⟩, ⟨200, 1⟩]
private def xT1Row_2 : List SpTerm := [⟨2, 1⟩, ⟨41, 1⟩, ⟨46, 1⟩, ⟨51, 1⟩, ⟨121, 1⟩, ⟨126, 1⟩, ⟨131, 1⟩, ⟨201, 1⟩]
private def xT1Row_3 : List SpTerm := [⟨3, 1⟩, ⟨42, 1⟩, ⟨49, 2⟩, ⟨122, 1⟩, ⟨129, 2⟩, ⟨202, 1⟩]
private def xT1Row_4 : List SpTerm := [⟨4, 1⟩, ⟨44, 2⟩, ⟨52, 1⟩, ⟨124, 2⟩, ⟨132, 1⟩, ⟨203, 1⟩]
private def xT1Row_5 : List SpTerm := [⟨5, 1⟩, ⟨45, 1⟩, ⟨47, 1⟩, ⟨50, 1⟩, ⟨125, 1⟩, ⟨127, 1⟩, ⟨130, 1⟩, ⟨204, 1⟩]
private def xT1Row_6 : List SpTerm := [⟨6, 1⟩, ⟨48, 3⟩, ⟨128, 3⟩, ⟨205, 1⟩]
private def xT1Row_7 : List SpTerm := [⟨7, 1⟩, ⟨55, 2⟩, ⟨66, 1⟩, ⟨135, 2⟩, ⟨146, 1⟩, ⟨206, 1⟩]
private def xT1Row_8 : List SpTerm := [⟨8, 1⟩, ⟨56, 1⟩, ⟨58, 1⟩, ⟨65, 1⟩, ⟨136, 1⟩, ⟨138, 1⟩, ⟨145, 1⟩, ⟨207, 1⟩]
private def xT1Row_9 : List SpTerm := [⟨9, 1⟩, ⟨57, 1⟩, ⟨61, 1⟩, ⟨63, 1⟩, ⟨137, 1⟩, ⟨141, 1⟩, ⟨143, 1⟩, ⟨208, 1⟩]
private def xT1Row_10 : List SpTerm := [⟨10, 1⟩, ⟨59, 2⟩, ⟨64, 1⟩, ⟨139, 2⟩, ⟨144, 1⟩, ⟨209, 1⟩]
private def xT1Row_11 : List SpTerm := [⟨11, 1⟩, ⟨60, 1⟩, ⟨62, 2⟩, ⟨140, 1⟩, ⟨142, 2⟩, ⟨210, 1⟩]
private def xT1Row_12 : List SpTerm := [⟨12, 1⟩, ⟨67, 2⟩, ⟨75, 1⟩, ⟨147, 2⟩, ⟨155, 1⟩, ⟨211, 1⟩]
private def xT1Row_13 : List SpTerm := [⟨13, 1⟩, ⟨68, 1⟩, ⟨70, 1⟩, ⟨74, 1⟩, ⟨148, 1⟩, ⟨150, 1⟩, ⟨154, 1⟩, ⟨212, 1⟩]
private def xT1Row_14 : List SpTerm := [⟨14, 1⟩, ⟨69, 1⟩, ⟨72, 2⟩, ⟨149, 1⟩, ⟨152, 2⟩, ⟨213, 1⟩]
private def xT1Row_15 : List SpTerm := [⟨15, 1⟩, ⟨71, 2⟩, ⟨73, 1⟩, ⟨151, 2⟩, ⟨153, 1⟩, ⟨214, 1⟩]
private def xT1Row_16 : List SpTerm := [⟨16, 1⟩, ⟨76, 2⟩, ⟨81, 1⟩, ⟨156, 2⟩, ⟨161, 1⟩, ⟨215, 1⟩]
private def xT1Row_17 : List SpTerm := [⟨17, 1⟩, ⟨77, 1⟩, ⟨78, 1⟩, ⟨80, 1⟩, ⟨157, 1⟩, ⟨158, 1⟩, ⟨160, 1⟩, ⟨216, 1⟩]
private def xT1Row_18 : List SpTerm := [⟨18, 1⟩, ⟨79, 3⟩, ⟨159, 3⟩, ⟨217, 1⟩]
private def xT1Row_19 : List SpTerm := [⟨19, 1⟩, ⟨82, 2⟩, ⟨85, 1⟩, ⟨162, 2⟩, ⟨165, 1⟩, ⟨218, 1⟩]
private def xT1Row_20 : List SpTerm := [⟨20, 1⟩, ⟨83, 1⟩, ⟨84, 2⟩, ⟨163, 1⟩, ⟨164, 2⟩, ⟨219, 1⟩]
private def xT1Row_21 : List SpTerm := [⟨21, 1⟩, ⟨86, 2⟩, ⟨87, 1⟩, ⟨166, 2⟩, ⟨167, 1⟩, ⟨220, 1⟩]
private def xT1Row_22 : List SpTerm := [⟨22, 1⟩, ⟨88, 3⟩, ⟨168, 3⟩, ⟨221, 1⟩]
private def xT1Row_23 : List SpTerm := [⟨23, 1⟩, ⟨89, 2⟩, ⟨97, 1⟩, ⟨169, 2⟩, ⟨177, 1⟩, ⟨222, 1⟩]
private def xT1Row_24 : List SpTerm := [⟨24, 1⟩, ⟨90, 1⟩, ⟨92, 1⟩, ⟨96, 1⟩, ⟨170, 1⟩, ⟨172, 1⟩, ⟨176, 1⟩, ⟨223, 1⟩]
private def xT1Row_25 : List SpTerm := [⟨25, 1⟩, ⟨91, 1⟩, ⟨94, 2⟩, ⟨171, 1⟩, ⟨174, 2⟩, ⟨224, 1⟩]
private def xT1Row_26 : List SpTerm := [⟨26, 1⟩, ⟨93, 2⟩, ⟨95, 1⟩, ⟨173, 2⟩, ⟨175, 1⟩, ⟨225, 1⟩]
private def xT1Row_27 : List SpTerm := [⟨27, 1⟩, ⟨98, 2⟩, ⟨103, 1⟩, ⟨178, 2⟩, ⟨183, 1⟩, ⟨226, 1⟩]
private def xT1Row_28 : List SpTerm := [⟨28, 1⟩, ⟨99, 1⟩, ⟨100, 1⟩, ⟨102, 1⟩, ⟨179, 1⟩, ⟨180, 1⟩, ⟨182, 1⟩, ⟨227, 1⟩]
private def xT1Row_29 : List SpTerm := [⟨29, 1⟩, ⟨101, 3⟩, ⟨181, 3⟩, ⟨228, 1⟩]
private def xT1Row_30 : List SpTerm := [⟨30, 1⟩, ⟨104, 2⟩, ⟨107, 1⟩, ⟨184, 2⟩, ⟨187, 1⟩, ⟨229, 1⟩]
private def xT1Row_31 : List SpTerm := [⟨31, 1⟩, ⟨105, 1⟩, ⟨106, 2⟩, ⟨185, 1⟩, ⟨186, 2⟩, ⟨230, 1⟩]
private def xT1Row_32 : List SpTerm := [⟨32, 1⟩, ⟨108, 2⟩, ⟨109, 1⟩, ⟨188, 2⟩, ⟨189, 1⟩, ⟨231, 1⟩]
private def xT1Row_33 : List SpTerm := [⟨33, 1⟩, ⟨110, 3⟩, ⟨190, 3⟩, ⟨232, 1⟩]
private def xT1Row_34 : List SpTerm := [⟨34, 1⟩, ⟨111, 2⟩, ⟨114, 1⟩, ⟨191, 2⟩, ⟨194, 1⟩, ⟨233, 1⟩]
private def xT1Row_35 : List SpTerm := [⟨35, 1⟩, ⟨112, 1⟩, ⟨113, 2⟩, ⟨192, 1⟩, ⟨193, 2⟩, ⟨234, 1⟩]
private def xT1Row_36 : List SpTerm := [⟨36, 1⟩, ⟨115, 2⟩, ⟨116, 1⟩, ⟨195, 2⟩, ⟨196, 1⟩, ⟨235, 1⟩]
private def xT1Row_37 : List SpTerm := [⟨37, 1⟩, ⟨117, 3⟩, ⟨197, 3⟩, ⟨236, 1⟩]
private def xT1Row_38 : List SpTerm := [⟨38, 1⟩, ⟨118, 3⟩, ⟨198, 3⟩, ⟨237, 1⟩]
def xT1MapTable : List (List SpTerm) := [xT1Row_0, xT1Row_1, xT1Row_2, xT1Row_3, xT1Row_4, xT1Row_5, xT1Row_6, xT1Row_7, xT1Row_8, xT1Row_9, xT1Row_10, xT1Row_11, xT1Row_12, xT1Row_13, xT1Row_14, xT1Row_15, xT1Row_16, xT1Row_17, xT1Row_18, xT1Row_19, xT1Row_20, xT1Row_21, xT1Row_22, xT1Row_23, xT1Row_24, xT1Row_25, xT1Row_26, xT1Row_27, xT1Row_28, xT1Row_29, xT1Row_30, xT1Row_31, xT1Row_32, xT1Row_33, xT1Row_34, xT1Row_35, xT1Row_36, xT1Row_37, xT1Row_38]

private def xTrRow_0 : List SpTerm := [⟨7, 6⟩, ⟨55, -12⟩, ⟨66, 6⟩, ⟨135, -12⟩, ⟨146, 6⟩, ⟨206, 6⟩, ⟨272, 23328⟩]
private def xTrRow_1 : List SpTerm := [⟨7, 1⟩, ⟨8, 5⟩, ⟨56, -5⟩, ⟨58, -5⟩, ⟨65, 5⟩, ⟨66, -1⟩, ⟨136, -5⟩, ⟨138, -5⟩, ⟨145, 5⟩, ⟨146, -1⟩, ⟨206, 1⟩, ⟨207, 5⟩, ⟨261, 3888⟩, ⟨271, 19440⟩]
private def xTrRow_2 : List SpTerm := [⟨8, 2⟩, ⟨9, 4⟩, ⟨56, -2⟩, ⟨57, -4⟩, ⟨58, 2⟩, ⟨61, -4⟩, ⟨63, 4⟩, ⟨65, -2⟩, ⟨136, -2⟩, ⟨137, -4⟩, ⟨138, 2⟩, ⟨141, -4⟩, ⟨143, 4⟩, ⟨145, -2⟩, ⟨207, 2⟩, ⟨208, 4⟩, ⟨264, 7776⟩, ⟨269, 15552⟩]
private def xTrRow_3 : List SpTerm := [⟨9, 6⟩, ⟨57, -6⟩, ⟨61, 6⟩, ⟨63, -6⟩, ⟨137, -6⟩, ⟨141, 6⟩, ⟨143, -6⟩, ⟨208, 6⟩, ⟨267, 23328⟩]
private def xTrRow_4 : List SpTerm := [⟨8, 2⟩, ⟨10, 4⟩, ⟨56, 2⟩, ⟨58, -2⟩, ⟨59, -8⟩, ⟨64, 4⟩, ⟨65, -2⟩, ⟨136, 2⟩, ⟨138, -2⟩, ⟨139, -8⟩, ⟨144, 4⟩, ⟨145, -2⟩, ⟨207, 2⟩, ⟨209, 4⟩, ⟨262, 7776⟩, ⟨270, 15552⟩]
private def xTrRow_5 : List SpTerm := [⟨9, 1⟩, ⟨10, 2⟩, ⟨11, 3⟩, ⟨57, 1⟩, ⟨60, -3⟩, ⟨61, -1⟩, ⟨63, -1⟩, ⟨64, -2⟩, ⟨137, 1⟩, ⟨140, -3⟩, ⟨141, -1⟩, ⟨143, -1⟩, ⟨144, -2⟩, ⟨208, 1⟩, ⟨209, 2⟩, ⟨210, 3⟩, ⟨263, 3888⟩, ⟨265, 7776⟩, ⟨268, 11664⟩]
private def xTrRow_6 : List SpTerm := [⟨11, 6⟩, ⟨60, 6⟩, ⟨62, -12⟩, ⟨140, 6⟩, ⟨142, -12⟩, ⟨210, 6⟩, ⟨266, 23328⟩]
private def xTrRow_7 : List SpTerm := [⟨7, 1⟩, ⟨12, 5⟩, ⟨55, 2⟩, ⟨66, 1⟩, ⟨67, -10⟩, ⟨75, 5⟩, ⟨135, 2⟩, ⟨146, 1⟩, ⟨147, -10⟩, ⟨155, 5⟩, ⟨206, 1⟩, ⟨211, 5⟩, ⟨281, 6480⟩]
private def xTrRow_8 : List SpTerm := [⟨8, 1⟩, ⟨12, 1⟩, ⟨13, 4⟩, ⟨56, 1⟩, ⟨58, 1⟩, ⟨65, 1⟩, ⟨68, -4⟩, ⟨70, -4⟩, ⟨74, 4⟩, ⟨75, -1⟩, ⟨136, 1⟩, ⟨138, 1⟩, ⟨145, 1⟩, ⟨148, -4⟩, ⟨150, -4⟩, ⟨154, 4⟩, ⟨155, -1⟩, ⟨207, 1⟩, ⟨211, 1⟩, ⟨212, 4⟩, ⟨273, 1296⟩, ⟨280, 5184⟩]
private def xTrRow_9 : List SpTerm := [⟨9, 1⟩, ⟨13, 2⟩, ⟨14, 3⟩, ⟨57, 1⟩, ⟨61, 1⟩, ⟨63, 1⟩, ⟨68, -2⟩, ⟨69, -3⟩, ⟨70, 2⟩, ⟨74, -2⟩, ⟨137, 1⟩, ⟨141, 1⟩, ⟨143, 1⟩, ⟨148, -2⟩, ⟨149, -3⟩, ⟨150, 2⟩, ⟨154, -2⟩, ⟨208, 1⟩, ⟨212, 2⟩, ⟨213, 3⟩, ⟨276, 2592⟩, ⟨278, 3888⟩]
private def xTrRow_10 : List SpTerm := [⟨10, 1⟩, ⟨13, 2⟩, ⟨15, 3⟩, ⟨59, 2⟩, ⟨64, 1⟩, ⟨68, 2⟩, ⟨70, -2⟩, ⟨71, -6⟩, ⟨73, 3⟩, ⟨74, -2⟩, ⟨139, 2⟩, ⟨144, 1⟩, ⟨148, 2⟩, ⟨150, -2⟩, ⟨151, -6⟩, ⟨153, 3⟩, ⟨154, -2⟩, ⟨209, 1⟩, ⟨212, 2⟩, ⟨214, 3⟩, ⟨274, 2592⟩, ⟨279, 3888⟩]
private def xTrRow_11 : List SpTerm := [⟨11, 1⟩, ⟨14, 1⟩, ⟨15, 4⟩, ⟨60, 1⟩, ⟨62, 2⟩, ⟨69, 1⟩, ⟨72, -2⟩, ⟨73, -4⟩, ⟨140, 1⟩, ⟨142, 2⟩, ⟨149, 1⟩, ⟨152, -2⟩, ⟨153, -4⟩, ⟨210, 1⟩, ⟨213, 1⟩, ⟨214, 4⟩, ⟨275, 1296⟩, ⟨277, 5184⟩]
private def xTrRow_12 : List SpTerm := [⟨12, 2⟩, ⟨16, 4⟩, ⟨67, 4⟩, ⟨75, 2⟩, ⟨76, -8⟩, ⟨81, 4⟩, ⟨147, 4⟩, ⟨155, 2⟩, ⟨156, -8⟩, ⟨161, 4⟩, ⟨211, 2⟩, ⟨215, 4⟩, ⟨287, 1728⟩]
private def xTrRow_13 : List SpTerm := [⟨13, 2⟩, ⟨16, 1⟩, ⟨17, 3⟩, ⟨68, 2⟩, ⟨70, 2⟩, ⟨74, 2⟩, ⟨77, -3⟩, ⟨78, -3⟩, ⟨80, 3⟩, ⟨81, -1⟩, ⟨148, 2⟩, ⟨150, 2⟩, ⟨154, 2⟩, ⟨157, -3⟩, ⟨158, -3⟩, ⟨160, 3⟩, ⟨161, -1⟩, ⟨212, 2⟩, ⟨215, 1⟩, ⟨216, 3⟩, ⟨282, 432⟩, ⟨286, 1296⟩]
private def xTrRow_14 : List SpTerm := [⟨14, 2⟩, ⟨17, 4⟩, ⟨69, 2⟩, ⟨72, 4⟩, ⟨77, -4⟩, ⟨78, 4⟩, ⟨80, -4⟩, ⟨149, 2⟩, ⟨152, 4⟩, ⟨157, -4⟩, ⟨158, 4⟩, ⟨160, -4⟩, ⟨213, 2⟩, ⟨216, 4⟩, ⟨284, 1728⟩]
private def xTrRow_15 : List SpTerm := [⟨15, 2⟩, ⟨17, 2⟩, ⟨18, 2⟩, ⟨71, 4⟩, ⟨73, 2⟩, ⟨77, 2⟩, ⟨78, -2⟩, ⟨79, -2⟩, ⟨80, -2⟩, ⟨151, 4⟩, ⟨153, 2⟩, ⟨157, 2⟩, ⟨158, -2⟩, ⟨159, -2⟩, ⟨160, -2⟩, ⟨214, 2⟩, ⟨216, 2⟩, ⟨217, 2⟩, ⟨283, 864⟩, ⟨285, 864⟩]
private def xTrRow_16 : List SpTerm := [⟨16, 3⟩, ⟨19, 3⟩, ⟨76, 6⟩, ⟨81, 3⟩, ⟨82, -6⟩, ⟨85, 3⟩, ⟨156, 6⟩, ⟨161, 3⟩, ⟨162, -6⟩, ⟨165, 3⟩, ⟨215, 3⟩, ⟨218, 3⟩, ⟨291, 432⟩]
private def xTrRow_17 : List SpTerm := [⟨17, 3⟩, ⟨19, 1⟩, ⟨20, 2⟩, ⟨77, 3⟩, ⟨78, 3⟩, ⟨80, 3⟩, ⟨83, -2⟩, ⟨85, -1⟩, ⟨157, 3⟩, ⟨158, 3⟩, ⟨160, 3⟩, ⟨163, -2⟩, ⟨165, -1⟩, ⟨216, 3⟩, ⟨218, 1⟩, ⟨219, 2⟩, ⟨288, 144⟩, ⟨290, 288⟩]
private def xTrRow_18 : List SpTerm := [⟨18, 3⟩, ⟨20, 3⟩, ⟨79, 9⟩, ⟨83, 3⟩, ⟨84, -6⟩, ⟨159, 9⟩, ⟨163, 3⟩, ⟨164, -6⟩, ⟨217, 3⟩, ⟨219, 3⟩, ⟨289, 432⟩]
private def xTrRow_19 : List SpTerm := [⟨19, 4⟩, ⟨21, 2⟩, ⟨82, 8⟩, ⟨85, 4⟩, ⟨86, -4⟩, ⟨87, 2⟩, ⟨162, 8⟩, ⟨165, 4⟩, ⟨166, -4⟩, ⟨167, 2⟩, ⟨218, 4⟩, ⟨220, 2⟩, ⟨293, 96⟩]
private def xTrRow_20 : List SpTerm := [⟨20, 4⟩, ⟨21, 2⟩, ⟨83, 4⟩, ⟨84, 8⟩, ⟨87, -2⟩, ⟨163, 4⟩, ⟨164, 8⟩, ⟨167, -2⟩, ⟨219, 4⟩, ⟨220, 2⟩, ⟨292, 96⟩]
private def xTrRow_21 : List SpTerm := [⟨21, 5⟩, ⟨22, 1⟩, ⟨86, 10⟩, ⟨87, 5⟩, ⟨88, -1⟩, ⟨166, 10⟩, ⟨167, 5⟩, ⟨168, -1⟩, ⟨220, 5⟩, ⟨221, 1⟩, ⟨294, 16⟩]
private def xTrRow_22 : List SpTerm := [⟨22, 6⟩, ⟨88, 18⟩, ⟨168, 18⟩, ⟨221, 6⟩]
private def xTrRow_23 : List SpTerm := [⟨27, 4⟩, ⟨98, -8⟩, ⟨103, 4⟩, ⟨178, -8⟩, ⟨183, 4⟩, ⟨226, 4⟩, ⟨309, -62208⟩, ⟨337, -31104⟩, ⟨345, -15552⟩]
private def xTrRow_24 : List SpTerm := [⟨27, 1⟩, ⟨28, 3⟩, ⟨99, -3⟩, ⟨100, -3⟩, ⟨102, 3⟩, ⟨103, -1⟩, ⟨179, -3⟩, ⟨180, -3⟩, ⟨182, 3⟩, ⟨183, -1⟩, ⟨226, 1⟩, ⟨227, 3⟩, ⟨304, -15552⟩, ⟨308, -46656⟩, ⟨338, -15552⟩, ⟨340, -15552⟩, ⟨344, -15552⟩]
private def xTrRow_25 : List SpTerm := [⟨28, 4⟩, ⟨99, -4⟩, ⟨100, 4⟩, ⟨102, -4⟩, ⟨179, -4⟩, ⟨180, 4⟩, ⟨182, -4⟩, ⟨227, 4⟩, ⟨306, -62208⟩, ⟨339, -15552⟩, ⟨342, -31104⟩]
private def xTrRow_26 : List SpTerm := [⟨28, 2⟩, ⟨29, 2⟩, ⟨99, 2⟩, ⟨100, -2⟩, ⟨101, -2⟩, ⟨102, -2⟩, ⟨179, 2⟩, ⟨180, -2⟩, ⟨181, -2⟩, ⟨182, -2⟩, ⟨227, 2⟩, ⟨228, 2⟩, ⟨305, -31104⟩, ⟨307, -31104⟩, ⟨341, -31104⟩, ⟨343, -15552⟩]
private def xTrRow_27 : List SpTerm := [⟨27, 1⟩, ⟨30, 3⟩, ⟨98, 2⟩, ⟨103, 1⟩, ⟨104, -6⟩, ⟨107, 3⟩, ⟨178, 2⟩, ⟨183, 1⟩, ⟨184, -6⟩, ⟨187, 3⟩, ⟨226, 1⟩, ⟨229, 3⟩, ⟨313, -15552⟩, ⟨346, -10368⟩, ⟨351, -5184⟩]
private def xTrRow_28 : List SpTerm := [⟨28, 1⟩, ⟨30, 1⟩, ⟨31, 2⟩, ⟨99, 1⟩, ⟨100, 1⟩, ⟨102, 1⟩, ⟨105, -2⟩, ⟨107, -1⟩, ⟨179, 1⟩, ⟨180, 1⟩, ⟨182, 1⟩, ⟨185, -2⟩, ⟨187, -1⟩, ⟨227, 1⟩, ⟨229, 1⟩, ⟨230, 2⟩, ⟨310, -5184⟩, ⟨312, -10368⟩, ⟨347, -5184⟩, ⟨348, -5184⟩, ⟨350, -5184⟩]
private def xTrRow_29 : List SpTerm := [⟨29, 1⟩, ⟨31, 3⟩, ⟨101, 3⟩, ⟨105, 3⟩, ⟨106, -6⟩, ⟨181, 3⟩, ⟨185, 3⟩, ⟨186, -6⟩, ⟨228, 1⟩, ⟨230, 3⟩, ⟨311, -15552⟩, ⟨349, -15552⟩]
private def xTrRow_30 : List SpTerm := [⟨30, 2⟩, ⟨32, 2⟩, ⟨104, 4⟩, ⟨107, 2⟩, ⟨108, -4⟩, ⟨109, 2⟩, ⟨184, 4⟩, ⟨187, 2⟩, ⟨188, -4⟩, ⟨189, 2⟩, ⟨229, 2⟩, ⟨231, 2⟩, ⟨315, -3456⟩, ⟨352, -3456⟩, ⟨355, -1728⟩]
private def xTrRow_31 : List SpTerm := [⟨31, 2⟩, ⟨32, 2⟩, ⟨105, 2⟩, ⟨106, 4⟩, ⟨109, -2⟩, ⟨185, 2⟩, ⟨186, 4⟩, ⟨189, -2⟩, ⟨230, 2⟩, ⟨231, 2⟩, ⟨314, -3456⟩, ⟨353, -1728⟩, ⟨354, -3456⟩]
private def xTrRow_32 : List SpTerm := [⟨32, 3⟩, ⟨33, 1⟩, ⟨108, 6⟩, ⟨109, 3⟩, ⟨110, -1⟩, ⟨188, 6⟩, ⟨189, 3⟩, ⟨190, -1⟩, ⟨231, 3⟩, ⟨232, 1⟩, ⟨316, -576⟩, ⟨356, -1152⟩, ⟨357, -576⟩]
private def xTrRow_33 : List SpTerm := [⟨33, 4⟩, ⟨110, 12⟩, ⟨190, 12⟩, ⟨232, 4⟩, ⟨358, -576⟩]
private def xTrRow_34 : List SpTerm := [⟨36, 2⟩, ⟨115, -4⟩, ⟨116, 2⟩, ⟨195, -4⟩, ⟨196, 2⟩, ⟨235, 2⟩, ⟨322, 124416⟩, ⟨365, 248832⟩, ⟨368, 124416⟩]
private def xTrRow_35 : List SpTerm := [⟨36, 2⟩, ⟨116, -2⟩, ⟨196, -2⟩, ⟨235, 2⟩, ⟨321, 124416⟩, ⟨366, 124416⟩, ⟨367, 248832⟩]
private def xTrRow_36 : List SpTerm := [⟨36, 1⟩, ⟨37, 1⟩, ⟨115, 2⟩, ⟨116, 1⟩, ⟨117, -1⟩, ⟨195, 2⟩, ⟨196, 1⟩, ⟨197, -1⟩, ⟨235, 1⟩, ⟨236, 1⟩, ⟨323, 20736⟩, ⟨369, 82944⟩, ⟨370, 41472⟩]
private def xTrRow_37 : List SpTerm := [⟨37, 2⟩, ⟨117, 6⟩, ⟨197, 6⟩, ⟨236, 2⟩, ⟨371, 41472⟩]
private def xTrRow_38 : List SpTerm := [⟨374, -2239488⟩]
def xTrestMapTable : List (List SpTerm) := [xTrRow_0, xTrRow_1, xTrRow_2, xTrRow_3, xTrRow_4, xTrRow_5, xTrRow_6, xTrRow_7, xTrRow_8, xTrRow_9, xTrRow_10, xTrRow_11, xTrRow_12, xTrRow_13, xTrRow_14, xTrRow_15, xTrRow_16, xTrRow_17, xTrRow_18, xTrRow_19, xTrRow_20, xTrRow_21, xTrRow_22, xTrRow_23, xTrRow_24, xTrRow_25, xTrRow_26, xTrRow_27, xTrRow_28, xTrRow_29, xTrRow_30, xTrRow_31, xTrRow_32, xTrRow_33, xTrRow_34, xTrRow_35, xTrRow_36, xTrRow_37, xTrRow_38]

private def eq7Row_0 : List SpTerm := [⟨0, 832⟩, ⟨8, 5824⟩, ⟨15, 17472⟩, ⟨20, 29120⟩, ⟨24, 29120⟩, ⟨27, 17472⟩, ⟨29, 5824⟩, ⟨30, -3264⟩]
private def eq7Row_1 : List SpTerm := [⟨1, 1664⟩, ⟨9, 9984⟩, ⟨16, 24960⟩, ⟨21, 33280⟩, ⟨25, 24960⟩, ⟨28, 9984⟩, ⟨29, -2432⟩]
private def eq7Row_2 : List SpTerm := [⟨2, 1664⟩, ⟨4, 1664⟩, ⟨10, 8320⟩, ⟨12, 8320⟩, ⟨17, 16640⟩, ⟨18, 16640⟩, ⟨22, 16640⟩, ⟨23, 16640⟩, ⟨25, 8320⟩, ⟨26, 8320⟩, ⟨27, -2432⟩, ⟨28, 1664⟩, ⟨31, -832⟩, ⟨36, -4160⟩, ⟨40, -8320⟩, ⟨43, -8320⟩, ⟨45, -4160⟩, ⟨46, -832⟩]
private def eq7Row_3 : List SpTerm := [⟨3, 1664⟩, ⟨5, 4992⟩, ⟨11, 6656⟩, ⟨13, 19968⟩, ⟨17, 9984⟩, ⟨19, 29952⟩, ⟨21, 6656⟩, ⟨23, 19968⟩, ⟨24, -2432⟩, ⟨25, 4992⟩, ⟨32, -4992⟩, ⟨37, -19968⟩, ⟨41, -29952⟩, ⟨44, -19968⟩, ⟨45, -4992⟩]
private def eq7Row_4 : List SpTerm := [⟨3, 1664⟩, ⟨6, 6656⟩, ⟨7, 4992⟩, ⟨10, 4992⟩, ⟨13, 19968⟩, ⟨14, 14976⟩, ⟨16, 4992⟩, ⟨18, 19968⟩, ⟨19, 14976⟩, ⟨20, -2432⟩, ⟨21, 6656⟩, ⟨22, 4992⟩, ⟨33, -9984⟩, ⟨34, -9984⟩, ⟨38, -29952⟩, ⟨39, -29952⟩, ⟨41, -29952⟩, ⟨42, -29952⟩, ⟨43, -9984⟩, ⟨44, -9984⟩, ⟨47, 832⟩, ⟨50, 2496⟩, ⟨52, 2496⟩, ⟨53, 832⟩]
private def eq7Row_5 : List SpTerm := [⟨2, 1664⟩, ⟨5, 8320⟩, ⟨7, 16640⟩, ⟨9, 3328⟩, ⟨12, 16640⟩, ⟨13, 33280⟩, ⟨15, -2432⟩, ⟨16, 8320⟩, ⟨17, 16640⟩, ⟨33, -16640⟩, ⟨35, -49920⟩, ⟨37, -33280⟩, ⟨39, -99840⟩, ⟨40, -16640⟩, ⟨41, -49920⟩, ⟨48, 8320⟩, ⟨51, 16640⟩, ⟨52, 8320⟩]
private def eq7Row_6 : List SpTerm := [⟨1, 1664⟩, ⟨4, 9984⟩, ⟨5, 24960⟩, ⟨6, 16640⟩, ⟨8, -2432⟩, ⟨9, 9984⟩, ⟨10, 24960⟩, ⟨11, 16640⟩, ⟨32, -24960⟩, ⟨34, -99840⟩, ⟨35, -74880⟩, ⟨36, -24960⟩, ⟨37, -99840⟩, ⟨38, -74880⟩, ⟨48, 24960⟩, ⟨49, 24960⟩, ⟨50, 24960⟩, ⟨51, 24960⟩, ⟨54, -832⟩, ⟨55, -832⟩]
private def eq7Row_7 : List SpTerm := [⟨0, -2432⟩, ⟨1, 11648⟩, ⟨2, 34944⟩, ⟨3, 58240⟩, ⟨31, -34944⟩, ⟨32, -174720⟩, ⟨33, -349440⟩, ⟨47, 58240⟩, ⟨48, 174720⟩, ⟨54, -11648⟩]
private def eq7Row_8 : List SpTerm := [⟨0, -832⟩, ⟨8, -2496⟩, ⟨15, 2496⟩, ⟨20, 20800⟩, ⟨24, 37440⟩, ⟨27, 32448⟩, ⟨29, 10048⟩, ⟨30, 2496⟩]
private def eq7Row_9 : List SpTerm := [⟨1, -1664⟩, ⟨9, -3328⟩, ⟨16, 8320⟩, ⟨21, 33280⟩, ⟨25, 41600⟩, ⟨28, 19200⟩, ⟨29, 4992⟩]
private def eq7Row_10 : List SpTerm := [⟨2, -1664⟩, ⟨4, -1664⟩, ⟨10, -1664⟩, ⟨12, -1664⟩, ⟨17, 9984⟩, ⟨18, 9984⟩, ⟨22, 23296⟩, ⟨23, 23296⟩, ⟨25, 14208⟩, ⟨26, 18304⟩, ⟨27, 4992⟩, ⟨28, 4992⟩, ⟨31, 832⟩, ⟨36, 832⟩, ⟨40, -4992⟩, ⟨43, -11648⟩, ⟨45, -9152⟩, ⟨46, -2496⟩]
private def eq7Row_11 : List SpTerm := [⟨3, -1664⟩, ⟨5, -4992⟩, ⟨17, 9984⟩, ⟨19, 29952⟩, ⟨21, 9216⟩, ⟨23, 39936⟩, ⟨24, 4992⟩, ⟨25, 14976⟩, ⟨32, 4992⟩, ⟨41, -29952⟩, ⟨44, -39936⟩, ⟨45, -14976⟩]
private def eq7Row_12 : List SpTerm := [⟨3, -1664⟩, ⟨6, -6656⟩, ⟨7, -4992⟩, ⟨10, 1664⟩, ⟨13, 6656⟩, ⟨14, 4992⟩, ⟨16, 4224⟩, ⟨18, 33280⟩, ⟨19, 24960⟩, ⟨20, 4992⟩, ⟨21, 19968⟩, ⟨22, 14976⟩, ⟨33, 9984⟩, ⟨34, 9984⟩, ⟨38, -9984⟩, ⟨39, -9984⟩, ⟨41, -49920⟩, ⟨42, -49920⟩, ⟨43, -29952⟩, ⟨44, -29952⟩, ⟨47, -832⟩, ⟨50, 832⟩, ⟨52, 4160⟩, ⟨53, 2496⟩]
private def eq7Row_13 : List SpTerm := [⟨2, -1664⟩, ⟨5, -8320⟩, ⟨7, -16640⟩, ⟨9, -768⟩, ⟨12, 16640⟩, ⟨13, 33280⟩, ⟨15, 4992⟩, ⟨16, 24960⟩, ⟨17, 49920⟩, ⟨33, 16640⟩, ⟨35, 49920⟩, ⟨37, -33280⟩, ⟨39, -99840⟩, ⟨40, -49920⟩, ⟨41, -149760⟩, ⟨48, -8320⟩, ⟨51, 16640⟩, ⟨52, 24960⟩]
private def eq7Row_14 : List SpTerm := [⟨1, -5760⟩, ⟨4, -9984⟩, ⟨5, -24960⟩, ⟨6, -16640⟩, ⟨8, 4992⟩, ⟨9, 29952⟩, ⟨10, 74880⟩, ⟨11, 49920⟩, ⟨32, 24960⟩, ⟨34, 99840⟩, ⟨35, 74880⟩, ⟨36, -74880⟩, ⟨37, -299520⟩, ⟨38, -224640⟩, ⟨48, -24960⟩, ⟨49, -24960⟩, ⟨50, 74880⟩, ⟨51, 74880⟩, ⟨54, 832⟩, ⟨55, -2496⟩]
private def eq7Row_15 : List SpTerm := [⟨1, 1664⟩, ⟨9, 9984⟩, ⟨16, 24960⟩, ⟨21, 33280⟩, ⟨25, 24960⟩, ⟨28, 9984⟩, ⟨29, -2432⟩]
private def eq7Row_16 : List SpTerm := [⟨2, 1664⟩, ⟨4, 1664⟩, ⟨10, 8320⟩, ⟨12, 8320⟩, ⟨17, 16640⟩, ⟨18, 16640⟩, ⟨22, 16640⟩, ⟨23, 16640⟩, ⟨25, 8320⟩, ⟨26, 8320⟩, ⟨27, 1664⟩, ⟨28, -2432⟩, ⟨31, 832⟩, ⟨36, 4160⟩, ⟨40, 8320⟩, ⟨43, 8320⟩, ⟨45, 4160⟩, ⟨46, 832⟩]
private def eq7Row_17 : List SpTerm := [⟨3, 1664⟩, ⟨5, 4992⟩, ⟨11, 6656⟩, ⟨13, 19968⟩, ⟨17, 9984⟩, ⟨19, 29952⟩, ⟨21, 6656⟩, ⟨23, 19968⟩, ⟨24, 1664⟩, ⟨25, 896⟩, ⟨32, 1664⟩, ⟨37, 6656⟩, ⟨41, 9984⟩, ⟨44, 6656⟩, ⟨45, 1664⟩]
private def eq7Row_18 : List SpTerm := [⟨3, 1664⟩, ⟨6, 6656⟩, ⟨7, 4992⟩, ⟨10, 4992⟩, ⟨13, 19968⟩, ⟨14, 14976⟩, ⟨16, 4992⟩, ⟨18, 19968⟩, ⟨19, 14976⟩, ⟨20, 1664⟩, ⟨21, 2560⟩, ⟨22, 4992⟩, ⟨47, -832⟩, ⟨50, -2496⟩, ⟨52, -2496⟩, ⟨53, -832⟩]
private def eq7Row_19 : List SpTerm := [⟨2, 1664⟩, ⟨5, 8320⟩, ⟨7, 16640⟩, ⟨9, 3328⟩, ⟨12, 16640⟩, ⟨13, 33280⟩, ⟨15, 1664⟩, ⟨16, 4224⟩, ⟨17, 16640⟩, ⟨33, -3328⟩, ⟨35, -9984⟩, ⟨37, -6656⟩, ⟨39, -19968⟩, ⟨40, -3328⟩, ⟨41, -9984⟩, ⟨48, -4992⟩, ⟨51, -9984⟩, ⟨52, -4992⟩]
private def eq7Row_20 : List SpTerm := [⟨1, 1664⟩, ⟨4, 9984⟩, ⟨5, 24960⟩, ⟨6, 16640⟩, ⟨8, 1664⟩, ⟨9, 5888⟩, ⟨10, 24960⟩, ⟨11, 16640⟩, ⟨32, -8320⟩, ⟨34, -33280⟩, ⟨35, -24960⟩, ⟨36, -8320⟩, ⟨37, -33280⟩, ⟨38, -24960⟩, ⟨48, -8320⟩, ⟨49, -8320⟩, ⟨50, -8320⟩, ⟨51, -8320⟩, ⟨54, 832⟩, ⟨55, 832⟩]
private def eq7Row_21 : List SpTerm := [⟨0, 1664⟩, ⟨1, 7552⟩, ⟨2, 34944⟩, ⟨3, 58240⟩, ⟨31, -14976⟩, ⟨32, -74880⟩, ⟨33, -149760⟩, ⟨47, -8320⟩, ⟨48, -24960⟩, ⟨54, 8320⟩]
private def eq7Row_22 : List SpTerm := [⟨0, -845⟩, ⟨1, -6422⟩, ⟨2, -8450⟩, ⟨3, -5070⟩, ⟨4, -5746⟩, ⟨5, 11830⟩, ⟨6, 16900⟩, ⟨7, 38870⟩, ⟨8, -3211⟩, ⟨9, -11492⟩, ⟨10, 11830⟩, ⟨11, 16900⟩, ⟨12, 25350⟩, ⟨13, 209560⟩, ⟨14, 65910⟩, ⟨15, 1183⟩, ⟨16, 65910⟩, ⟨17, 185900⟩, ⟨18, 212940⟩, ⟨19, 359970⟩, ⟨20, 24505⟩, ⟨21, 250120⟩, ⟨22, 201110⟩, ⟨23, 429260⟩, ⟨24, 51545⟩, ⟨25, 336310⟩, ⟨26, 116610⟩, ⟨27, 49855⟩, ⟨28, 98318⟩, ⟨29, 23829⟩, ⟨30, 1521⟩, ⟨31, 9633⟩, ⟨32, 42250⟩, ⟨33, 30420⟩, ⟨34, 3380⟩, ⟨35, -35490⟩, ⟨36, 34645⟩, ⟨37, 114920⟩, ⟨38, 45630⟩, ⟨39, 10140⟩, ⟨40, 15210⟩, ⟨41, -70980⟩, ⟨42, -50700⟩, ⟨43, -65910⟩, ⟨44, -158860⟩, ⟨45, -87035⟩, ⟨46, -10309⟩, ⟨47, -2535⟩, ⟨48, 11830⟩, ⟨49, 8450⟩, ⟨50, -21125⟩, ⟨51, -28730⟩, ⟨52, -21125⟩, ⟨53, -845⟩, ⟨54, -2197⟩, ⟨55, 169⟩]
def eq7Table56 : List (List SpTerm) := [eq7Row_0, eq7Row_1, eq7Row_2, eq7Row_3, eq7Row_4, eq7Row_5, eq7Row_6, eq7Row_7, eq7Row_8, eq7Row_9, eq7Row_10, eq7Row_11, eq7Row_12, eq7Row_13, eq7Row_14, eq7Row_15, eq7Row_16, eq7Row_17, eq7Row_18, eq7Row_19, eq7Row_20, eq7Row_21, eq7Row_22]

private def rt6Row_0 : List SpTerm := [⟨0, 64⟩, ⟨7, 384⟩, ⟨12, 960⟩, ⟨16, 1280⟩, ⟨19, 960⟩, ⟨21, 384⟩, ⟨22, 64⟩]
private def rt6Row_1 : List SpTerm := [⟨0, 3⟩, ⟨1, 36⟩, ⟨2, 90⟩, ⟨3, 60⟩, ⟨4, 90⟩, ⟨5, 360⟩, ⟨6, 90⟩, ⟨7, 18⟩, ⟨8, 180⟩, ⟨9, 360⟩, ⟨10, 360⟩, ⟨11, 540⟩, ⟨12, 45⟩, ⟨13, 360⟩, ⟨14, 270⟩, ⟨15, 540⟩, ⟨16, 60⟩, ⟨17, 360⟩, ⟨18, 120⟩, ⟨19, 45⟩, ⟨20, 90⟩, ⟨21, 18⟩, ⟨22, 1⟩, ⟨23, -45⟩, ⟨24, -360⟩, ⟨25, -270⟩, ⟨26, -540⟩, ⟨27, -180⟩, ⟨28, -1080⟩, ⟨29, -360⟩, ⟨30, -270⟩, ⟨31, -540⟩, ⟨32, -180⟩, ⟨33, -15⟩, ⟨34, 45⟩, ⟨35, 90⟩, ⟨36, 90⟩, ⟨37, 15⟩, ⟨38, -1⟩]
def rt6Table39 : List (List SpTerm) := [rt6Row_0, rt6Row_1]

private def eqDirRow_0 : List SpTerm := [⟨22, 32⟩, ⟨88, 96⟩, ⟨168, 96⟩, ⟨221, 32⟩]
private def eqDirRow_1 : List SpTerm := [⟨238, 6656⟩]
private def eqDirRow_2 : List SpTerm := [⟨39, 104⟩, ⟨55, 624⟩, ⟨67, 1560⟩, ⟨76, 2080⟩, ⟨82, 1560⟩, ⟨86, 624⟩, ⟨88, 104⟩]
private def eqDirRow_3 : List SpTerm := [⟨40, 104⟩, ⟨43, 104⟩, ⟨56, 520⟩, ⟨58, 520⟩, ⟨68, 1040⟩, ⟨70, 1040⟩, ⟨77, 1040⟩, ⟨78, 1040⟩, ⟨83, 520⟩, ⟨84, 520⟩, ⟨86, 104⟩, ⟨87, 104⟩]
private def eqDirRow_4 : List SpTerm := [⟨41, 104⟩, ⟨44, 208⟩, ⟨46, 104⟩, ⟨57, 416⟩, ⟨59, 832⟩, ⟨61, 416⟩, ⟨69, 624⟩, ⟨71, 1248⟩, ⟨72, 624⟩, ⟨77, 416⟩, ⟨79, 832⟩, ⟨80, 416⟩, ⟨82, 104⟩, ⟨84, 208⟩, ⟨85, 104⟩, ⟨89, -104⟩, ⟨98, -416⟩, ⟨104, -624⟩, ⟨108, -416⟩, ⟨110, -104⟩]
private def eqDirRow_5 : List SpTerm := [⟨42, 104⟩, ⟨45, 312⟩, ⟨47, 312⟩, ⟨49, 104⟩, ⟨57, 312⟩, ⟨60, 936⟩, ⟨62, 936⟩, ⟨63, 312⟩, ⟨68, 312⟩, ⟨71, 936⟩, ⟨73, 936⟩, ⟨74, 312⟩, ⟨76, 104⟩, ⟨78, 312⟩, ⟨80, 312⟩, ⟨81, 104⟩, ⟨90, -312⟩, ⟨92, -312⟩, ⟨99, -936⟩, ⟨100, -936⟩, ⟨105, -936⟩, ⟨106, -936⟩, ⟨108, -312⟩, ⟨109, -312⟩]
private def eqDirRow_6 : List SpTerm := [⟨41, 104⟩, ⟨45, 416⟩, ⟨48, 624⟩, ⟨50, 416⟩, ⟨51, 104⟩, ⟨56, 208⟩, ⟨59, 832⟩, ⟨62, 1248⟩, ⟨64, 832⟩, ⟨65, 208⟩, ⟨67, 104⟩, ⟨70, 416⟩, ⟨72, 624⟩, ⟨74, 416⟩, ⟨75, 104⟩, ⟨91, -624⟩, ⟨93, -1248⟩, ⟨94, -624⟩, ⟨99, -1248⟩, ⟨101, -2496⟩, ⟨102, -1248⟩, ⟨104, -624⟩, ⟨106, -1248⟩, ⟨107, -624⟩, ⟨111, 104⟩, ⟨115, 208⟩, ⟨117, 104⟩]
private def eqDirRow_7 : List SpTerm := [⟨40, 104⟩, ⟨44, 520⟩, ⟨47, 1040⟩, ⟨50, 1040⟩, ⟨52, 520⟩, ⟨53, 104⟩, ⟨55, 104⟩, ⟨58, 520⟩, ⟨61, 1040⟩, ⟨63, 1040⟩, ⟨65, 520⟩, ⟨66, 104⟩, ⟨90, -1040⟩, ⟨93, -3120⟩, ⟨95, -3120⟩, ⟨96, -1040⟩, ⟨98, -1040⟩, ⟨100, -3120⟩, ⟨102, -3120⟩, ⟨103, -1040⟩, ⟨112, 520⟩, ⟨113, 520⟩, ⟨115, 520⟩, ⟨116, 520⟩]
private def eqDirRow_8 : List SpTerm := [⟨39, 104⟩, ⟨43, 624⟩, ⟨46, 1560⟩, ⟨49, 2080⟩, ⟨51, 1560⟩, ⟨53, 624⟩, ⟨54, 104⟩, ⟨89, -1560⟩, ⟨92, -6240⟩, ⟨94, -9360⟩, ⟨96, -6240⟩, ⟨97, -1560⟩, ⟨111, 1560⟩, ⟨113, 3120⟩, ⟨114, 1560⟩, ⟨118, -104⟩]
private def eqDirRow_9 : List SpTerm := [⟨119, 104⟩, ⟨135, 624⟩, ⟨147, 1560⟩, ⟨156, 2080⟩, ⟨162, 1560⟩, ⟨166, 624⟩, ⟨168, 104⟩]
private def eqDirRow_10 : List SpTerm := [⟨120, 104⟩, ⟨123, 104⟩, ⟨136, 520⟩, ⟨138, 520⟩, ⟨148, 1040⟩, ⟨150, 1040⟩, ⟨157, 1040⟩, ⟨158, 1040⟩, ⟨163, 520⟩, ⟨164, 520⟩, ⟨166, 104⟩, ⟨167, 104⟩]
private def eqDirRow_11 : List SpTerm := [⟨121, 104⟩, ⟨124, 208⟩, ⟨126, 104⟩, ⟨137, 416⟩, ⟨139, 832⟩, ⟨141, 416⟩, ⟨149, 624⟩, ⟨151, 1248⟩, ⟨152, 624⟩, ⟨157, 416⟩, ⟨159, 832⟩, ⟨160, 416⟩, ⟨162, 104⟩, ⟨164, 208⟩, ⟨165, 104⟩, ⟨169, -104⟩, ⟨178, -416⟩, ⟨184, -624⟩, ⟨188, -416⟩, ⟨190, -104⟩]
private def eqDirRow_12 : List SpTerm := [⟨122, 104⟩, ⟨125, 312⟩, ⟨127, 312⟩, ⟨129, 104⟩, ⟨137, 312⟩, ⟨140, 936⟩, ⟨142, 936⟩, ⟨143, 312⟩, ⟨148, 312⟩, ⟨151, 936⟩, ⟨153, 936⟩, ⟨154, 312⟩, ⟨156, 104⟩, ⟨158, 312⟩, ⟨160, 312⟩, ⟨161, 104⟩, ⟨170, -312⟩, ⟨172, -312⟩, ⟨179, -936⟩, ⟨180, -936⟩, ⟨185, -936⟩, ⟨186, -936⟩, ⟨188, -312⟩, ⟨189, -312⟩]
private def eqDirRow_13 : List SpTerm := [⟨121, 104⟩, ⟨125, 416⟩, ⟨128, 624⟩, ⟨130, 416⟩, ⟨131, 104⟩, ⟨136, 208⟩, ⟨139, 832⟩, ⟨142, 1248⟩, ⟨144, 832⟩, ⟨145, 208⟩, ⟨147, 104⟩, ⟨150, 416⟩, ⟨152, 624⟩, ⟨154, 416⟩, ⟨155, 104⟩, ⟨171, -624⟩, ⟨173, -1248⟩, ⟨174, -624⟩, ⟨179, -1248⟩, ⟨181, -2496⟩, ⟨182, -1248⟩, ⟨184, -624⟩, ⟨186, -1248⟩, ⟨187, -624⟩, ⟨191, 104⟩, ⟨195, 208⟩, ⟨197, 104⟩]
private def eqDirRow_14 : List SpTerm := [⟨120, 104⟩, ⟨124, 520⟩, ⟨127, 1040⟩, ⟨130, 1040⟩, ⟨132, 520⟩, ⟨133, 104⟩, ⟨135, 104⟩, ⟨138, 520⟩, ⟨141, 1040⟩, ⟨143, 1040⟩, ⟨145, 520⟩, ⟨146, 104⟩, ⟨170, -1040⟩, ⟨173, -3120⟩, ⟨175, -3120⟩, ⟨176, -1040⟩, ⟨178, -1040⟩, ⟨180, -3120⟩, ⟨182, -3120⟩, ⟨183, -1040⟩, ⟨192, 520⟩, ⟨193, 520⟩, ⟨195, 520⟩, ⟨196, 520⟩]
private def eqDirRow_15 : List SpTerm := [⟨119, 104⟩, ⟨123, 624⟩, ⟨126, 1560⟩, ⟨129, 2080⟩, ⟨131, 1560⟩, ⟨133, 624⟩, ⟨134, 104⟩, ⟨169, -1560⟩, ⟨172, -6240⟩, ⟨174, -9360⟩, ⟨176, -6240⟩, ⟨177, -1560⟩, ⟨191, 1560⟩, ⟨193, 3120⟩, ⟨194, 1560⟩, ⟨198, -104⟩]
private def eqDirRow_16 : List SpTerm := [⟨0, 13⟩, ⟨7, 78⟩, ⟨12, 195⟩, ⟨16, 260⟩, ⟨19, 195⟩, ⟨21, 78⟩, ⟨22, -19⟩, ⟨54, 13⟩, ⟨66, 78⟩, ⟨75, 195⟩, ⟨81, 260⟩, ⟨85, 195⟩, ⟨87, 78⟩, ⟨88, -83⟩, ⟨134, 13⟩, ⟨146, 78⟩, ⟨155, 195⟩, ⟨161, 260⟩, ⟨165, 195⟩, ⟨167, 78⟩, ⟨168, -83⟩, ⟨199, 13⟩, ⟨206, 78⟩, ⟨211, 195⟩, ⟨215, 260⟩, ⟨218, 195⟩, ⟨220, 78⟩, ⟨221, -19⟩, ⟨238, 1352⟩, ⟨239, 1352⟩, ⟨240, 1352⟩, ⟨241, 1352⟩, ⟨242, 1352⟩, ⟨243, 1352⟩, ⟨244, 1352⟩]
private def eqDirRow_17 : List SpTerm := [⟨0, -78⟩, ⟨7, -156⟩, ⟨12, 390⟩, ⟨16, 1560⟩, ⟨19, 1950⟩, ⟨21, 900⟩, ⟨22, 234⟩, ⟨54, -78⟩, ⟨66, -156⟩, ⟨75, 390⟩, ⟨81, 1560⟩, ⟨85, 1950⟩, ⟨86, -384⟩, ⟨87, 900⟩, ⟨88, 234⟩, ⟨134, -78⟩, ⟨146, -156⟩, ⟨155, 390⟩, ⟨161, 1560⟩, ⟨165, 1950⟩, ⟨166, -384⟩, ⟨167, 900⟩, ⟨168, 234⟩, ⟨199, -78⟩, ⟨206, -156⟩, ⟨211, 390⟩, ⟨215, 1560⟩, ⟨218, 1950⟩, ⟨220, 900⟩, ⟨221, 234⟩, ⟨238, 24336⟩, ⟨239, 18928⟩, ⟨240, 13520⟩, ⟨241, 8112⟩, ⟨242, 2704⟩, ⟨243, -2704⟩, ⟨244, -8112⟩]
private def eqDirRow_18 : List SpTerm := [⟨0, 13⟩, ⟨7, 78⟩, ⟨12, 195⟩, ⟨16, 260⟩, ⟨19, 195⟩, ⟨21, 78⟩, ⟨22, -19⟩, ⟨54, 13⟩, ⟨66, 78⟩, ⟨75, 195⟩, ⟨81, 260⟩, ⟨85, 195⟩, ⟨87, 78⟩, ⟨88, 45⟩, ⟨134, 13⟩, ⟨146, 78⟩, ⟨155, 195⟩, ⟨161, 260⟩, ⟨165, 195⟩, ⟨167, 78⟩, ⟨168, 45⟩, ⟨199, 13⟩, ⟨206, 78⟩, ⟨211, 195⟩, ⟨215, 260⟩, ⟨218, 195⟩, ⟨220, 78⟩, ⟨221, -19⟩, ⟨238, -1352⟩, ⟨239, -1352⟩, ⟨240, -1352⟩, ⟨241, -1352⟩, ⟨242, -1352⟩, ⟨243, -1352⟩, ⟨244, -1352⟩]
private def eqDirRow_19 : List SpTerm := [⟨39, 52⟩, ⟨55, 312⟩, ⟨67, 780⟩, ⟨76, 1040⟩, ⟨82, 780⟩, ⟨86, 312⟩, ⟨88, 52⟩, ⟨119, 52⟩, ⟨135, 312⟩, ⟨147, 780⟩, ⟨156, 1040⟩, ⟨162, 780⟩, ⟨166, 312⟩, ⟨168, 52⟩, ⟨238, -6656⟩]
private def eqDirRow_20 : List SpTerm := [⟨238, -86528⟩, ⟨294, 6656⟩]
private def eqDirRow_21 : List SpTerm := [⟨239, -86528⟩, ⟨293, 119808⟩]
private def eqDirRow_22 : List SpTerm := [⟨240, -86528⟩, ⟨291, 898560⟩]
private def eqDirRow_23 : List SpTerm := [⟨241, -86528⟩, ⟨287, 3594240⟩]
private def eqDirRow_24 : List SpTerm := [⟨242, -86528⟩, ⟨281, 8087040⟩]
private def eqDirRow_25 : List SpTerm := [⟨243, -86528⟩, ⟨272, 9704448⟩]
private def eqDirRow_26 : List SpTerm := [⟨244, -86528⟩, ⟨260, 4852224⟩]
private def eqDirRow_27 : List SpTerm := [⟨294, 6656⟩]
private def eqDirRow_28 : List SpTerm := [⟨292, 6656⟩]
private def eqDirRow_29 : List SpTerm := [⟨288, 6656⟩]
private def eqDirRow_30 : List SpTerm := [⟨282, 6656⟩]
private def eqDirRow_31 : List SpTerm := [⟨273, 6656⟩]
private def eqDirRow_32 : List SpTerm := [⟨261, 6656⟩]
private def eqDirRow_33 : List SpTerm := [⟨245, 6656⟩]
private def eqDirRow_34 : List SpTerm := [⟨0, 1664⟩, ⟨7, 9984⟩, ⟨12, 24960⟩, ⟨16, 33280⟩, ⟨19, 24960⟩, ⟨21, 9984⟩, ⟨22, -2432⟩, ⟨54, 1664⟩, ⟨66, 9984⟩, ⟨75, 24960⟩, ⟨81, 33280⟩, ⟨85, 24960⟩, ⟨87, 9984⟩, ⟨88, -10624⟩, ⟨134, 1664⟩, ⟨146, 9984⟩, ⟨155, 24960⟩, ⟨161, 33280⟩, ⟨165, 24960⟩, ⟨167, 9984⟩, ⟨168, -10624⟩, ⟨199, 1664⟩, ⟨206, 9984⟩, ⟨211, 24960⟩, ⟨215, 33280⟩, ⟨218, 24960⟩, ⟨220, 9984⟩, ⟨221, -2432⟩, ⟨260, 9704448⟩, ⟨272, 19408896⟩, ⟨281, 16174080⟩, ⟨287, 7188480⟩, ⟨291, 1797120⟩, ⟨293, 239616⟩, ⟨294, 13312⟩]
private def eqDirRow_35 : List SpTerm := [⟨1, 19968⟩, ⟨8, 99840⟩, ⟨13, 199680⟩, ⟨17, 199680⟩, ⟨20, 99840⟩, ⟨21, -4608⟩, ⟨53, 19968⟩, ⟨65, 99840⟩, ⟨74, 199680⟩, ⟨80, 199680⟩, ⟨84, 99840⟩, ⟨86, -29184⟩, ⟨87, -24576⟩, ⟨133, 19968⟩, ⟨145, 99840⟩, ⟨154, 199680⟩, ⟨160, 199680⟩, ⟨164, 99840⟩, ⟨166, -29184⟩, ⟨167, -24576⟩, ⟨200, 19968⟩, ⟨207, 99840⟩, ⟨212, 199680⟩, ⟨216, 199680⟩, ⟨219, 99840⟩, ⟨220, -4608⟩, ⟨259, 116453376⟩, ⟨271, 194088960⟩, ⟨280, 129392640⟩, ⟨286, 43130880⟩, ⟨290, 7188480⟩, ⟨292, 479232⟩]
private def eqDirRow_36 : List SpTerm := [⟨2, 49920⟩, ⟨4, 49920⟩, ⟨9, 199680⟩, ⟨10, 199680⟩, ⟨14, 299520⟩, ⟨15, 299520⟩, ⟨17, 199680⟩, ⟨18, 199680⟩, ⟨19, -11520⟩, ⟨20, 49920⟩, ⟨23, -24960⟩, ⟨27, -99840⟩, ⟨30, -149760⟩, ⟨32, -99840⟩, ⟨33, -24960⟩, ⟨51, 49920⟩, ⟨52, 49920⟩, ⟨63, 199680⟩, ⟨64, 199680⟩, ⟨72, 299520⟩, ⟨73, 299520⟩, ⟨78, 199680⟩, ⟨79, 199680⟩, ⟨82, -72960⟩, ⟨83, 49920⟩, ⟨85, -61440⟩, ⟨97, -24960⟩, ⟨103, -99840⟩, ⟨107, -149760⟩, ⟨109, -99840⟩, ⟨110, -24960⟩, ⟨131, 49920⟩, ⟨132, 49920⟩, ⟨143, 199680⟩, ⟨144, 199680⟩, ⟨152, 299520⟩, ⟨153, 299520⟩, ⟨158, 199680⟩, ⟨159, 199680⟩, ⟨162, -72960⟩, ⟨163, 49920⟩, ⟨165, -61440⟩, ⟨177, -24960⟩, ⟨183, -99840⟩, ⟨187, -149760⟩, ⟨189, -99840⟩, ⟨190, -24960⟩, ⟨201, 49920⟩, ⟨203, 49920⟩, ⟨208, 199680⟩, ⟨209, 199680⟩, ⟨213, 299520⟩, ⟨214, 299520⟩, ⟨216, 199680⟩, ⟨217, 199680⟩, ⟨218, -11520⟩, ⟨219, 49920⟩, ⟨222, -24960⟩, ⟨226, -99840⟩, ⟨229, -149760⟩, ⟨231, -99840⟩, ⟨232, -24960⟩, ⟨257, 291133440⟩, ⟨258, 291133440⟩, ⟨269, 388177920⟩, ⟨270, 388177920⟩, ⟨278, 194088960⟩, ⟨279, 194088960⟩, ⟨284, 43130880⟩, ⟨285, 43130880⟩, ⟨288, 3594240⟩, ⟨289, 3594240⟩, ⟨303, 582266880⟩, ⟨309, 776355840⟩, ⟨313, 388177920⟩, ⟨315, 86261760⟩, ⟨316, 7188480⟩]
private def eqDirRow_37 : List SpTerm := [⟨3, 66560⟩, ⟨5, 199680⟩, ⟨9, 199680⟩, ⟨11, 599040⟩, ⟨13, 199680⟩, ⟨15, 599040⟩, ⟨16, -15360⟩, ⟨17, 199680⟩, ⟨24, -199680⟩, ⟨28, -599040⟩, ⟨31, -599040⟩, ⟨32, -199680⟩, ⟨49, 66560⟩, ⟨50, 199680⟩, ⟨61, 199680⟩, ⟨62, 599040⟩, ⟨70, 199680⟩, ⟨71, 599040⟩, ⟨76, -97280⟩, ⟨77, 199680⟩, ⟨81, -81920⟩, ⟨96, -199680⟩, ⟨102, -599040⟩, ⟨106, -599040⟩, ⟨108, -199680⟩, ⟨129, 66560⟩, ⟨130, 199680⟩, ⟨141, 199680⟩, ⟨142, 599040⟩, ⟨150, 199680⟩, ⟨151, 599040⟩, ⟨156, -97280⟩, ⟨157, 199680⟩, ⟨161, -81920⟩, ⟨176, -199680⟩, ⟨182, -599040⟩, ⟨186, -599040⟩, ⟨188, -199680⟩, ⟨202, 66560⟩, ⟨204, 199680⟩, ⟨208, 199680⟩, ⟨210, 599040⟩, ⟨212, 199680⟩, ⟨214, 599040⟩, ⟨215, -15360⟩, ⟨216, 199680⟩, ⟨223, -199680⟩, ⟨227, -599040⟩, ⟨230, -599040⟩, ⟨231, -199680⟩, ⟨255, 388177920⟩, ⟨256, 1164533760⟩, ⟨267, 388177920⟩, ⟨268, 1164533760⟩, ⟨276, 129392640⟩, ⟨277, 388177920⟩, ⟨282, 14376960⟩, ⟨283, 43130880⟩, ⟨302, 4658135040⟩, ⟨308, 4658135040⟩, ⟨312, 1552711680⟩, ⟨314, 172523520⟩]
private def eqDirRow_38 : List SpTerm := [⟨2, 49920⟩, ⟨5, 199680⟩, ⟨6, 149760⟩, ⟨8, 99840⟩, ⟨10, 399360⟩, ⟨11, 299520⟩, ⟨12, -11520⟩, ⟨13, 199680⟩, ⟨14, 149760⟩, ⟨25, -299520⟩, ⟨26, -299520⟩, ⟨28, -599040⟩, ⟨29, -599040⟩, ⟨30, -299520⟩, ⟨31, -299520⟩, ⟨34, 24960⟩, ⟨36, 49920⟩, ⟨37, 24960⟩, ⟨46, 49920⟩, ⟨47, 199680⟩, ⟨48, 149760⟩, ⟨58, 99840⟩, ⟨59, 399360⟩, ⟨60, 299520⟩, ⟨67, -72960⟩, ⟨68, 199680⟩, ⟨69, 149760⟩, ⟨75, -61440⟩, ⟨94, -299520⟩, ⟨95, -299520⟩, ⟨100, -599040⟩, ⟨101, -599040⟩, ⟨104, -299520⟩, ⟨105, -299520⟩, ⟨114, 24960⟩, ⟨116, 49920⟩, ⟨117, 24960⟩, ⟨126, 49920⟩, ⟨127, 199680⟩, ⟨128, 149760⟩, ⟨138, 99840⟩, ⟨139, 399360⟩, ⟨140, 299520⟩, ⟨147, -72960⟩, ⟨148, 199680⟩, ⟨149, 149760⟩, ⟨155, -61440⟩, ⟨174, -299520⟩, ⟨175, -299520⟩, ⟨180, -599040⟩, ⟨181, -599040⟩, ⟨184, -299520⟩, ⟨185, -299520⟩, ⟨194, 24960⟩, ⟨196, 49920⟩, ⟨197, 24960⟩, ⟨201, 49920⟩, ⟨204, 199680⟩, ⟨205, 149760⟩, ⟨207, 99840⟩, ⟨209, 399360⟩, ⟨210, 299520⟩, ⟨211, -11520⟩, ⟨212, 199680⟩, ⟨213, 149760⟩, ⟨224, -299520⟩, ⟨225, -299520⟩, ⟨227, -599040⟩, ⟨228, -599040⟩, ⟨229, -299520⟩, ⟨230, -299520⟩, ⟨233, 24960⟩, ⟨235, 49920⟩, ⟨236, 24960⟩, ⟨252, 291133440⟩, ⟨253, 1164533760⟩, ⟨254, 873400320⟩, ⟨264, 194088960⟩, ⟨265, 776355840⟩, ⟨266, 582266880⟩, ⟨273, 32348160⟩, ⟨274, 129392640⟩, ⟨275, 97044480⟩, ⟨300, 6987202560⟩, ⟨301, 6987202560⟩, ⟨306, 4658135040⟩, ⟨307, 4658135040⟩, ⟨310, 776355840⟩, ⟨311, 776355840⟩, ⟨320, 2329067520⟩, ⟨322, 1552711680⟩, ⟨323, 258785280⟩]
private def eqDirRow_39 : List SpTerm := [⟨1, 19968⟩, ⟨4, 99840⟩, ⟨5, 199680⟩, ⟨7, -4608⟩, ⟨8, 99840⟩, ⟨9, 199680⟩, ⟨24, -199680⟩, ⟨26, -599040⟩, ⟨27, -199680⟩, ⟨28, -599040⟩, ⟨35, 99840⟩, ⟨36, 99840⟩, ⟨43, 19968⟩, ⟨44, 99840⟩, ⟨45, 199680⟩, ⟨55, -29184⟩, ⟨56, 99840⟩, ⟨57, 199680⟩, ⟨66, -24576⟩, ⟨92, -199680⟩, ⟨93, -599040⟩, ⟨98, -199680⟩, ⟨99, -599040⟩, ⟨113, 99840⟩, ⟨115, 99840⟩, ⟨123, 19968⟩, ⟨124, 99840⟩, ⟨125, 199680⟩, ⟨135, -29184⟩, ⟨136, 99840⟩, ⟨137, 199680⟩, ⟨146, -24576⟩, ⟨172, -199680⟩, ⟨173, -599040⟩, ⟨178, -199680⟩, ⟨179, -599040⟩, ⟨193, 99840⟩, ⟨195, 99840⟩, ⟨200, 19968⟩, ⟨203, 99840⟩, ⟨204, 199680⟩, ⟨206, -4608⟩, ⟨207, 99840⟩, ⟨208, 199680⟩, ⟨223, -199680⟩, ⟨225, -599040⟩, ⟨226, -199680⟩, ⟨227, -599040⟩, ⟨234, 99840⟩, ⟨235, 99840⟩, ⟨249, 116453376⟩, ⟨250, 582266880⟩, ⟨251, 1164533760⟩, ⟨261, 38817792⟩, ⟨262, 194088960⟩, ⟨263, 388177920⟩, ⟨298, 4658135040⟩, ⟨299, 13974405120⟩, ⟨304, 1552711680⟩, ⟨305, 4658135040⟩, ⟨319, 9316270080⟩, ⟨321, 3105423360⟩]
private def eqDirRow_40 : List SpTerm := [⟨0, -768⟩, ⟨1, 19968⟩, ⟨2, 49920⟩, ⟨3, 33280⟩, ⟨23, -49920⟩, ⟨24, -199680⟩, ⟨25, -149760⟩, ⟨34, 49920⟩, ⟨35, 49920⟩, ⟨38, -1664⟩, ⟨39, -4864⟩, ⟨40, 19968⟩, ⟨41, 49920⟩, ⟨42, 33280⟩, ⟨54, -4096⟩, ⟨89, -49920⟩, ⟨90, -199680⟩, ⟨91, -149760⟩, ⟨111, 49920⟩, ⟨112, 49920⟩, ⟨118, -1664⟩, ⟨119, -4864⟩, ⟨120, 19968⟩, ⟨121, 49920⟩, ⟨122, 33280⟩, ⟨134, -4096⟩, ⟨169, -49920⟩, ⟨170, -199680⟩, ⟨171, -149760⟩, ⟨191, 49920⟩, ⟨192, 49920⟩, ⟨198, -1664⟩, ⟨199, -768⟩, ⟨200, 19968⟩, ⟨201, 49920⟩, ⟨202, 33280⟩, ⟨222, -49920⟩, ⟨223, -199680⟩, ⟨224, -149760⟩, ⟨233, 49920⟩, ⟨234, 49920⟩, ⟨237, -1664⟩, ⟨245, 19408896⟩, ⟨246, 116453376⟩, ⟨247, 291133440⟩, ⟨248, 194088960⟩, ⟨295, 1164533760⟩, ⟨296, 4658135040⟩, ⟨297, 3493601280⟩, ⟨317, 4658135040⟩, ⟨318, 4658135040⟩, ⟨324, 621084672⟩]
private def eqDirRow_41 : List SpTerm := [⟨0, 1664⟩, ⟨7, 9984⟩, ⟨12, 24960⟩, ⟨16, 33280⟩, ⟨19, 24960⟩, ⟨21, 9984⟩, ⟨22, -2432⟩, ⟨54, -1664⟩, ⟨66, -9984⟩, ⟨75, -24960⟩, ⟨81, -33280⟩, ⟨85, -24960⟩, ⟨87, -9984⟩, ⟨88, 2432⟩, ⟨134, -1664⟩, ⟨146, -9984⟩, ⟨155, -24960⟩, ⟨161, -33280⟩, ⟨165, -24960⟩, ⟨167, -9984⟩, ⟨168, 2432⟩, ⟨199, 1664⟩, ⟨206, 9984⟩, ⟨211, 24960⟩, ⟨215, 33280⟩, ⟨218, 24960⟩, ⟨220, 9984⟩, ⟨221, -2432⟩]
private def eqDirRow_42 : List SpTerm := [⟨1, 19968⟩, ⟨8, 99840⟩, ⟨13, 199680⟩, ⟨17, 199680⟩, ⟨20, 99840⟩, ⟨21, -4608⟩, ⟨53, -19968⟩, ⟨65, -99840⟩, ⟨74, -199680⟩, ⟨80, -199680⟩, ⟨84, -99840⟩, ⟨86, 29184⟩, ⟨87, -24576⟩, ⟨133, -19968⟩, ⟨145, -99840⟩, ⟨154, -199680⟩, ⟨160, -199680⟩, ⟨164, -99840⟩, ⟨166, 29184⟩, ⟨167, -24576⟩, ⟨200, 19968⟩, ⟨207, 99840⟩, ⟨212, 199680⟩, ⟨216, 199680⟩, ⟨219, 99840⟩, ⟨220, -4608⟩, ⟨336, 116453376⟩, ⟨345, 194088960⟩, ⟨351, 129392640⟩, ⟨355, 43130880⟩, ⟨357, 7188480⟩, ⟨358, 479232⟩]
private def eqDirRow_43 : List SpTerm := [⟨2, 49920⟩, ⟨4, 49920⟩, ⟨9, 199680⟩, ⟨10, 199680⟩, ⟨14, 299520⟩, ⟨15, 299520⟩, ⟨17, 199680⟩, ⟨18, 199680⟩, ⟨19, -11520⟩, ⟨20, 49920⟩, ⟨23, -24960⟩, ⟨27, -99840⟩, ⟨30, -149760⟩, ⟨32, -99840⟩, ⟨33, -24960⟩, ⟨51, -49920⟩, ⟨52, -49920⟩, ⟨63, -199680⟩, ⟨64, -199680⟩, ⟨72, -299520⟩, ⟨73, -299520⟩, ⟨78, -199680⟩, ⟨79, -199680⟩, ⟨82, 72960⟩, ⟨83, -49920⟩, ⟨85, -61440⟩, ⟨97, 24960⟩, ⟨103, 99840⟩, ⟨107, 149760⟩, ⟨109, 99840⟩, ⟨110, 24960⟩, ⟨131, -49920⟩, ⟨132, -49920⟩, ⟨143, -199680⟩, ⟨144, -199680⟩, ⟨152, -299520⟩, ⟨153, -299520⟩, ⟨158, -199680⟩, ⟨159, -199680⟩, ⟨162, 72960⟩, ⟨163, -49920⟩, ⟨165, -61440⟩, ⟨177, 24960⟩, ⟨183, 99840⟩, ⟨187, 149760⟩, ⟨189, 99840⟩, ⟨190, 24960⟩, ⟨201, 49920⟩, ⟨203, 49920⟩, ⟨208, 199680⟩, ⟨209, 199680⟩, ⟨213, 299520⟩, ⟨214, 299520⟩, ⟨216, 199680⟩, ⟨217, 199680⟩, ⟨218, -11520⟩, ⟨219, 49920⟩, ⟨222, -24960⟩, ⟨226, -99840⟩, ⟨229, -149760⟩, ⟨231, -99840⟩, ⟨232, -24960⟩, ⟨335, 1164533760⟩, ⟨344, 1552711680⟩, ⟨350, 776355840⟩, ⟨354, 172523520⟩, ⟨356, 14376960⟩]
private def eqDirRow_44 : List SpTerm := [⟨3, 66560⟩, ⟨5, 199680⟩, ⟨9, 199680⟩, ⟨11, 599040⟩, ⟨13, 199680⟩, ⟨15, 599040⟩, ⟨16, -15360⟩, ⟨17, 199680⟩, ⟨24, -199680⟩, ⟨28, -599040⟩, ⟨31, -599040⟩, ⟨32, -199680⟩, ⟨49, -66560⟩, ⟨50, -199680⟩, ⟨61, -199680⟩, ⟨62, -599040⟩, ⟨70, -199680⟩, ⟨71, -599040⟩, ⟨76, 97280⟩, ⟨77, -199680⟩, ⟨81, -81920⟩, ⟨96, 199680⟩, ⟨102, 599040⟩, ⟨106, 599040⟩, ⟨108, 199680⟩, ⟨129, -66560⟩, ⟨130, -199680⟩, ⟨141, -199680⟩, ⟨142, -599040⟩, ⟨150, -199680⟩, ⟨151, -599040⟩, ⟨156, 97280⟩, ⟨157, -199680⟩, ⟨161, -81920⟩, ⟨176, 199680⟩, ⟨182, 599040⟩, ⟨186, 599040⟩, ⟨188, 199680⟩, ⟨202, 66560⟩, ⟨204, 199680⟩, ⟨208, 199680⟩, ⟨210, 599040⟩, ⟨212, 199680⟩, ⟨214, 599040⟩, ⟨215, -15360⟩, ⟨216, 199680⟩, ⟨223, -199680⟩, ⟨227, -599040⟩, ⟨230, -599040⟩, ⟨231, -199680⟩, ⟨333, 2329067520⟩, ⟨334, 2329067520⟩, ⟨342, 2329067520⟩, ⟨343, 2329067520⟩, ⟨348, 776355840⟩, ⟨349, 776355840⟩, ⟨352, 86261760⟩, ⟨353, 86261760⟩, ⟨364, 1552711680⟩, ⟨368, 1552711680⟩, ⟨370, 517570560⟩, ⟨371, 57507840⟩]
private def eqDirRow_45 : List SpTerm := [⟨2, 49920⟩, ⟨5, 199680⟩, ⟨6, 149760⟩, ⟨8, 99840⟩, ⟨10, 399360⟩, ⟨11, 299520⟩, ⟨12, -11520⟩, ⟨13, 199680⟩, ⟨14, 149760⟩, ⟨25, -299520⟩, ⟨26, -299520⟩, ⟨28, -599040⟩, ⟨29, -599040⟩, ⟨30, -299520⟩, ⟨31, -299520⟩, ⟨34, 24960⟩, ⟨36, 49920⟩, ⟨37, 24960⟩, ⟨46, -49920⟩, ⟨47, -199680⟩, ⟨48, -149760⟩, ⟨58, -99840⟩, ⟨59, -399360⟩, ⟨60, -299520⟩, ⟨67, 72960⟩, ⟨68, -199680⟩, ⟨69, -149760⟩, ⟨75, -61440⟩, ⟨94, 299520⟩, ⟨95, 299520⟩, ⟨100, 599040⟩, ⟨101, 599040⟩, ⟨104, 299520⟩, ⟨105, 299520⟩, ⟨114, -24960⟩, ⟨116, -49920⟩, ⟨117, -24960⟩, ⟨126, -49920⟩, ⟨127, -199680⟩, ⟨128, -149760⟩, ⟨138, -99840⟩, ⟨139, -399360⟩, ⟨140, -299520⟩, ⟨147, 72960⟩, ⟨148, -199680⟩, ⟨149, -149760⟩, ⟨155, -61440⟩, ⟨174, 299520⟩, ⟨175, 299520⟩, ⟨180, 599040⟩, ⟨181, 599040⟩, ⟨184, 299520⟩, ⟨185, 299520⟩, ⟨194, -24960⟩, ⟨196, -49920⟩, ⟨197, -24960⟩, ⟨201, 49920⟩, ⟨204, 199680⟩, ⟨205, 149760⟩, ⟨207, 99840⟩, ⟨209, 399360⟩, ⟨210, 299520⟩, ⟨211, -11520⟩, ⟨212, 199680⟩, ⟨213, 149760⟩, ⟨224, -299520⟩, ⟨225, -299520⟩, ⟨227, -599040⟩, ⟨228, -599040⟩, ⟨229, -299520⟩, ⟨230, -299520⟩, ⟨233, 24960⟩, ⟨235, 49920⟩, ⟨236, 24960⟩, ⟨331, 2329067520⟩, ⟨332, 6987202560⟩, ⟨340, 1552711680⟩, ⟨341, 4658135040⟩, ⟨346, 258785280⟩, ⟨347, 776355840⟩, ⟨363, 9316270080⟩, ⟨367, 6210846720⟩, ⟨369, 1035141120⟩]
private def eqDirRow_46 : List SpTerm := [⟨1, 19968⟩, ⟨4, 99840⟩, ⟨5, 199680⟩, ⟨7, -4608⟩, ⟨8, 99840⟩, ⟨9, 199680⟩, ⟨24, -199680⟩, ⟨26, -599040⟩, ⟨27, -199680⟩, ⟨28, -599040⟩, ⟨35, 99840⟩, ⟨36, 99840⟩, ⟨43, -19968⟩, ⟨44, -99840⟩, ⟨45, -199680⟩, ⟨55, 29184⟩, ⟨56, -99840⟩, ⟨57, -199680⟩, ⟨66, -24576⟩, ⟨92, 199680⟩, ⟨93, 599040⟩, ⟨98, 199680⟩, ⟨99, 599040⟩, ⟨113, -99840⟩, ⟨115, -99840⟩, ⟨123, -19968⟩, ⟨124, -99840⟩, ⟨125, -199680⟩, ⟨135, 29184⟩, ⟨136, -99840⟩, ⟨137, -199680⟩, ⟨146, -24576⟩, ⟨172, 199680⟩, ⟨173, 599040⟩, ⟨178, 199680⟩, ⟨179, 599040⟩, ⟨193, -99840⟩, ⟨195, -99840⟩, ⟨200, 19968⟩, ⟨203, 99840⟩, ⟨204, 199680⟩, ⟨206, -4608⟩, ⟨207, 99840⟩, ⟨208, 199680⟩, ⟨223, -199680⟩, ⟨225, -599040⟩, ⟨226, -199680⟩, ⟨227, -599040⟩, ⟨234, 99840⟩, ⟨235, 99840⟩, ⟨328, 1164533760⟩, ⟨329, 4658135040⟩, ⟨330, 3493601280⟩, ⟨337, 388177920⟩, ⟨338, 1552711680⟩, ⟨339, 1164533760⟩, ⟨361, 9316270080⟩, ⟨362, 9316270080⟩, ⟨365, 3105423360⟩, ⟨366, 3105423360⟩, ⟨373, 1863254016⟩, ⟨374, 621084672⟩]
private def eqDirRow_47 : List SpTerm := [⟨0, -768⟩, ⟨1, 19968⟩, ⟨2, 49920⟩, ⟨3, 33280⟩, ⟨23, -49920⟩, ⟨24, -199680⟩, ⟨25, -149760⟩, ⟨34, 49920⟩, ⟨35, 49920⟩, ⟨38, -1664⟩, ⟨39, 4864⟩, ⟨40, -19968⟩, ⟨41, -49920⟩, ⟨42, -33280⟩, ⟨54, -4096⟩, ⟨89, 49920⟩, ⟨90, 199680⟩, ⟨91, 149760⟩, ⟨111, -49920⟩, ⟨112, -49920⟩, ⟨118, 1664⟩, ⟨119, 4864⟩, ⟨120, -19968⟩, ⟨121, -49920⟩, ⟨122, -33280⟩, ⟨134, -4096⟩, ⟨169, 49920⟩, ⟨170, 199680⟩, ⟨171, 149760⟩, ⟨191, -49920⟩, ⟨192, -49920⟩, ⟨198, 1664⟩, ⟨199, -768⟩, ⟨200, 19968⟩, ⟨201, 49920⟩, ⟨202, 33280⟩, ⟨222, -49920⟩, ⟨223, -199680⟩, ⟨224, -149760⟩, ⟨233, 49920⟩, ⟨234, 49920⟩, ⟨237, -1664⟩, ⟨325, 232906752⟩, ⟨326, 1164533760⟩, ⟨327, 2329067520⟩, ⟨359, 3105423360⟩, ⟨360, 9316270080⟩, ⟨372, 3726508032⟩]
private def eqDirRow_48 : List SpTerm := [⟨238, -425984⟩, ⟨245, 9704448⟩, ⟨261, 19408896⟩, ⟨273, 16174080⟩, ⟨282, 7188480⟩, ⟨288, 1797120⟩, ⟨292, 239616⟩, ⟨294, 13312⟩]
private def eqDirRow_49 : List SpTerm := [⟨239, -425984⟩, ⟨246, 58226688⟩, ⟨249, 58226688⟩, ⟨262, 97044480⟩, ⟨264, 97044480⟩, ⟨274, 64696320⟩, ⟨276, 64696320⟩, ⟨283, 21565440⟩, ⟨284, 21565440⟩, ⟨289, 3594240⟩, ⟨290, 3594240⟩, ⟨292, 239616⟩, ⟨293, 239616⟩, ⟨325, 116453376⟩, ⟨337, 194088960⟩, ⟨346, 129392640⟩, ⟨352, 43130880⟩, ⟨356, 7188480⟩, ⟨358, 479232⟩]
private def eqDirRow_50 : List SpTerm := [⟨240, -425984⟩, ⟨247, 145566720⟩, ⟨250, 291133440⟩, ⟨252, 145566720⟩, ⟨263, 194088960⟩, ⟨265, 388177920⟩, ⟨267, 194088960⟩, ⟨275, 97044480⟩, ⟨277, 194088960⟩, ⟨278, 97044480⟩, ⟨283, 21565440⟩, ⟨285, 43130880⟩, ⟨286, 21565440⟩, ⟨288, 1797120⟩, ⟨290, 3594240⟩, ⟨291, 1797120⟩, ⟨295, 582266880⟩, ⟨304, 776355840⟩, ⟨310, 388177920⟩, ⟨314, 86261760⟩, ⟨316, 7188480⟩, ⟨326, 582266880⟩, ⟨328, 582266880⟩, ⟨338, 776355840⟩, ⟨340, 776355840⟩, ⟨347, 388177920⟩, ⟨348, 388177920⟩, ⟨353, 86261760⟩, ⟨354, 86261760⟩, ⟨356, 7188480⟩, ⟨357, 7188480⟩]
private def eqDirRow_51 : List SpTerm := [⟨241, -425984⟩, ⟨248, 194088960⟩, ⟨251, 582266880⟩, ⟨253, 582266880⟩, ⟨255, 194088960⟩, ⟨263, 194088960⟩, ⟨266, 582266880⟩, ⟨268, 582266880⟩, ⟨269, 194088960⟩, ⟨274, 64696320⟩, ⟨277, 194088960⟩, ⟨279, 194088960⟩, ⟨280, 64696320⟩, ⟨282, 7188480⟩, ⟨284, 21565440⟩, ⟨286, 21565440⟩, ⟨287, 7188480⟩, ⟨296, 2329067520⟩, ⟨298, 2329067520⟩, ⟨305, 2329067520⟩, ⟨306, 2329067520⟩, ⟨311, 776355840⟩, ⟨312, 776355840⟩, ⟨314, 86261760⟩, ⟨315, 86261760⟩, ⟨327, 1164533760⟩, ⟨329, 2329067520⟩, ⟨331, 1164533760⟩, ⟨339, 1164533760⟩, ⟨341, 2329067520⟩, ⟨342, 1164533760⟩, ⟨347, 388177920⟩, ⟨349, 776355840⟩, ⟨350, 388177920⟩, ⟨352, 43130880⟩, ⟨354, 86261760⟩, ⟨355, 43130880⟩, ⟨359, 1552711680⟩, ⟨365, 1552711680⟩, ⟨369, 517570560⟩, ⟨371, 57507840⟩]
private def eqDirRow_52 : List SpTerm := [⟨242, -425984⟩, ⟨247, 145566720⟩, ⟨251, 582266880⟩, ⟨254, 873400320⟩, ⟨256, 582266880⟩, ⟨257, 145566720⟩, ⟨262, 97044480⟩, ⟨265, 388177920⟩, ⟨268, 582266880⟩, ⟨270, 388177920⟩, ⟨271, 97044480⟩, ⟨273, 16174080⟩, ⟨276, 64696320⟩, ⟨278, 97044480⟩, ⟨280, 64696320⟩, ⟨281, 16174080⟩, ⟨297, 3493601280⟩, ⟨299, 6987202560⟩, ⟨300, 3493601280⟩, ⟨305, 2329067520⟩, ⟨307, 4658135040⟩, ⟨308, 2329067520⟩, ⟨310, 388177920⟩, ⟨312, 776355840⟩, ⟨313, 388177920⟩, ⟨317, 2329067520⟩, ⟨321, 1552711680⟩, ⟨323, 258785280⟩, ⟨327, 1164533760⟩, ⟨330, 3493601280⟩, ⟨332, 3493601280⟩, ⟨333, 1164533760⟩, ⟨338, 776355840⟩, ⟨341, 2329067520⟩, ⟨343, 2329067520⟩, ⟨344, 776355840⟩, ⟨346, 129392640⟩, ⟨348, 388177920⟩, ⟨350, 388177920⟩, ⟨351, 129392640⟩, ⟨360, 4658135040⟩, ⟨361, 4658135040⟩, ⟨366, 3105423360⟩, ⟨367, 3105423360⟩, ⟨369, 517570560⟩, ⟨370, 517570560⟩]
private def eqDirRow_53 : List SpTerm := [⟨243, -425984⟩, ⟨246, 58226688⟩, ⟨250, 291133440⟩, ⟨253, 582266880⟩, ⟨256, 582266880⟩, ⟨258, 291133440⟩, ⟨259, 58226688⟩, ⟨261, 19408896⟩, ⟨264, 97044480⟩, ⟨267, 194088960⟩, ⟨269, 194088960⟩, ⟨271, 97044480⟩, ⟨272, 19408896⟩, ⟨296, 2329067520⟩, ⟨299, 6987202560⟩, ⟨301, 6987202560⟩, ⟨302, 2329067520⟩, ⟨304, 776355840⟩, ⟨306, 2329067520⟩, ⟨308, 2329067520⟩, ⟨309, 776355840⟩, ⟨318, 4658135040⟩, ⟨319, 4658135040⟩, ⟨321, 1552711680⟩, ⟨322, 1552711680⟩, ⟨326, 582266880⟩, ⟨329, 2329067520⟩, ⟨332, 3493601280⟩, ⟨334, 2329067520⟩, ⟨335, 582266880⟩, ⟨337, 194088960⟩, ⟨340, 776355840⟩, ⟨342, 1164533760⟩, ⟨344, 776355840⟩, ⟨345, 194088960⟩, ⟨360, 4658135040⟩, ⟨362, 9316270080⟩, ⟨363, 4658135040⟩, ⟨365, 1552711680⟩, ⟨367, 3105423360⟩, ⟨368, 1552711680⟩, ⟨372, 1863254016⟩, ⟨374, 621084672⟩]
private def eqDirRow_54 : List SpTerm := [⟨244, -425984⟩, ⟨245, 9704448⟩, ⟨249, 58226688⟩, ⟨252, 145566720⟩, ⟨255, 194088960⟩, ⟨257, 145566720⟩, ⟨259, 58226688⟩, ⟨260, 9704448⟩, ⟨295, 582266880⟩, ⟨298, 2329067520⟩, ⟨300, 3493601280⟩, ⟨302, 2329067520⟩, ⟨303, 582266880⟩, ⟨317, 2329067520⟩, ⟨319, 4658135040⟩, ⟨320, 2329067520⟩, ⟨324, 621084672⟩, ⟨325, 116453376⟩, ⟨328, 582266880⟩, ⟨331, 1164533760⟩, ⟨333, 1164533760⟩, ⟨335, 582266880⟩, ⟨336, 116453376⟩, ⟨359, 1552711680⟩, ⟨361, 4658135040⟩, ⟨363, 4658135040⟩, ⟨364, 1552711680⟩, ⟨372, 1863254016⟩, ⟨373, 1863254016⟩]
def eqDirTable : List (List SpTerm) := [eqDirRow_0, eqDirRow_1, eqDirRow_2, eqDirRow_3, eqDirRow_4, eqDirRow_5, eqDirRow_6, eqDirRow_7, eqDirRow_8, eqDirRow_9, eqDirRow_10, eqDirRow_11, eqDirRow_12, eqDirRow_13, eqDirRow_14, eqDirRow_15, eqDirRow_16, eqDirRow_17, eqDirRow_18, eqDirRow_19, eqDirRow_20, eqDirRow_21, eqDirRow_22, eqDirRow_23, eqDirRow_24, eqDirRow_25, eqDirRow_26, eqDirRow_27, eqDirRow_28, eqDirRow_29, eqDirRow_30, eqDirRow_31, eqDirRow_32, eqDirRow_33, eqDirRow_34, eqDirRow_35, eqDirRow_36, eqDirRow_37, eqDirRow_38, eqDirRow_39, eqDirRow_40, eqDirRow_41, eqDirRow_42, eqDirRow_43, eqDirRow_44, eqDirRow_45, eqDirRow_46, eqDirRow_47, eqDirRow_48, eqDirRow_49, eqDirRow_50, eqDirRow_51, eqDirRow_52, eqDirRow_53, eqDirRow_54]

private def aiRow_0 : List SpTerm := [⟨22, 1⟩, ⟨88, 3⟩, ⟨168, 3⟩, ⟨221, 1⟩]
private def aiRow_1 : List SpTerm := [⟨21, 6⟩, ⟨86, 12⟩, ⟨87, 6⟩, ⟨166, 12⟩, ⟨167, 6⟩, ⟨220, 6⟩]
private def aiRow_2 : List SpTerm := [⟨19, 15⟩, ⟨82, 30⟩, ⟨85, 15⟩, ⟨162, 30⟩, ⟨165, 15⟩, ⟨218, 15⟩]
private def aiRow_3 : List SpTerm := [⟨16, 20⟩, ⟨76, 40⟩, ⟨81, 20⟩, ⟨156, 40⟩, ⟨161, 20⟩, ⟨215, 20⟩]
private def aiRow_4 : List SpTerm := [⟨12, 15⟩, ⟨67, 30⟩, ⟨75, 15⟩, ⟨147, 30⟩, ⟨155, 15⟩, ⟨211, 15⟩]
private def aiRow_5 : List SpTerm := [⟨7, 6⟩, ⟨55, 12⟩, ⟨66, 6⟩, ⟨135, 12⟩, ⟨146, 6⟩, ⟨206, 6⟩]
private def aiRow_6 : List SpTerm := [⟨0, 1⟩, ⟨39, 2⟩, ⟨54, 1⟩, ⟨119, 2⟩, ⟨134, 1⟩, ⟨199, 1⟩]
def aiTable : List (List SpTerm) := [aiRow_0, aiRow_1, aiRow_2, aiRow_3, aiRow_4, aiRow_5, aiRow_6]

private def azRow_0 : List SpTerm := [⟨22, 1⟩, ⟨88, -1⟩, ⟨168, -1⟩, ⟨221, 1⟩]
private def azRow_1 : List SpTerm := [⟨21, 6⟩, ⟨86, -12⟩, ⟨87, 6⟩, ⟨166, -12⟩, ⟨167, 6⟩, ⟨220, 6⟩]
private def azRow_2 : List SpTerm := [⟨19, 15⟩, ⟨82, -30⟩, ⟨85, 15⟩, ⟨162, -30⟩, ⟨165, 15⟩, ⟨218, 15⟩]
private def azRow_3 : List SpTerm := [⟨16, 20⟩, ⟨76, -40⟩, ⟨81, 20⟩, ⟨156, -40⟩, ⟨161, 20⟩, ⟨215, 20⟩]
private def azRow_4 : List SpTerm := [⟨12, 15⟩, ⟨67, -30⟩, ⟨75, 15⟩, ⟨147, -30⟩, ⟨155, 15⟩, ⟨211, 15⟩]
private def azRow_5 : List SpTerm := [⟨7, 6⟩, ⟨55, -12⟩, ⟨66, 6⟩, ⟨135, -12⟩, ⟨146, 6⟩, ⟨206, 6⟩]
private def azRow_6 : List SpTerm := [⟨0, 1⟩, ⟨39, -2⟩, ⟨54, 1⟩, ⟨119, -2⟩, ⟨134, 1⟩, ⟨199, 1⟩]
def azTable : List (List SpTerm) := [azRow_0, azRow_1, azRow_2, azRow_3, azRow_4, azRow_5, azRow_6]

def s0_0Table : List SpTerm := [⟨39, 4⟩, ⟨55, -24⟩, ⟨67, 60⟩, ⟨76, -80⟩, ⟨82, 60⟩, ⟨86, -24⟩, ⟨88, 4⟩, ⟨119, 4⟩, ⟨135, -24⟩, ⟨147, 60⟩, ⟨156, -80⟩, ⟨162, 60⟩, ⟨166, -24⟩, ⟨168, 4⟩, ⟨238, -208⟩, ⟨239, 208⟩, ⟨240, -208⟩, ⟨241, 208⟩, ⟨242, -208⟩, ⟨243, 208⟩, ⟨244, -208⟩]

def diagTriplesTable : List DiagTriple := [
  ⟨22, 88, 88, 168, 168, 221⟩,
  ⟨21, 87, 86, 166, 167, 220⟩,
  ⟨19, 85, 82, 162, 165, 218⟩,
  ⟨16, 81, 76, 156, 161, 215⟩,
  ⟨12, 75, 67, 147, 155, 211⟩,
  ⟨7, 66, 55, 135, 146, 206⟩,
  ⟨0, 54, 39, 119, 134, 199⟩
]

private def t7Blk_0 : List Terw7Entry := [⟨0, 0, 30, 306110016, 1⟩, ⟨0, 1, 29, 714256704, -1⟩, ⟨0, 2, 27, 714256704, 1⟩, ⟨0, 3, 24, 396809280, -1⟩, ⟨0, 4, 20, 132269760, 1⟩, ⟨0, 5, 15, 26453952, -1⟩, ⟨0, 6, 8, 2939328, 1⟩, ⟨0, 7, 0, 139968, -1⟩, ⟨1, 0, 29, 714256704, -1⟩, ⟨1, 1, 28, 1428513408, 1⟩, ⟨1, 1, 29, 238085568, 1⟩, ⟨1, 2, 25, 1190427840, -1⟩, ⟨1, 2, 28, 476171136, -1⟩, ⟨1, 3, 21, 529079040, 1⟩, ⟨1, 3, 25, 396809280, 1⟩, ⟨1, 4, 16, 132269760, -1⟩, ⟨1, 4, 21, 176359680, -1⟩, ⟨1, 5, 9, 17635968, 1⟩, ⟨1, 5, 16, 44089920, 1⟩, ⟨1, 6, 1, 979776, -1⟩, ⟨1, 6, 9, 5878656, -1⟩, ⟨1, 7, 1, 326592, 1⟩, ⟨2, 0, 27, 714256704, 1⟩, ⟨2, 1, 25, 1190427840, -1⟩, ⟨2, 1, 28, 476171136, -1⟩, ⟨2, 2, 22, 793618560, 1⟩, ⟨2, 2, 26, 793618560, 1⟩, ⟨2, 2, 46, -79361856, 1⟩, ⟨2, 2, 27, 79361856, 1⟩, ⟨2, 3, 17, 264539520, -1⟩, ⟨2, 3, 23, 529079040, -1⟩, ⟨2, 3, 45, -132269760, -1⟩, ⟨2, 3, 25, 132269760, -1⟩, ⟨2, 4, 10, 44089920, 1⟩, ⟨2, 4, 18, 176359680, 1⟩, ⟨2, 4, 43, -88179840, 1⟩, ⟨2, 4, 22, 88179840, 1⟩, ⟨2, 5, 2, 2939328, -1⟩, ⟨2, 5, 12, 29393280, -1⟩, ⟨2, 5, 40, -29393280, -1⟩, ⟨2, 5, 17, 29393280, -1⟩, ⟨2, 6, 4, 1959552, 1⟩, ⟨2, 6, 36, -4898880, 1⟩, ⟨2, 6, 10, 4898880, 1⟩, ⟨2, 7, 31, -326592, -1⟩, ⟨2, 7, 2, 326592, -1⟩, ⟨3, 0, 24, 396809280, -1⟩, ⟨3, 1, 21, 529079040, 1⟩, ⟨3, 1, 25, 396809280, 1⟩, ⟨3, 2, 17, 264539520, -1⟩, ⟨3, 2, 23, 529079040, -1⟩, ⟨3, 2, 45, -132269760, -1⟩, ⟨3, 2, 25, 132269760, -1⟩, ⟨3, 3, 11, 58786560, 1⟩, ⟨3, 3, 19, 264539520, 1⟩, ⟨3, 3, 44, -176359680, 1⟩, ⟨3, 3, 23, 176359680, 1⟩, ⟨3, 3, 45, -44089920, 1⟩, ⟨3, 3, 24, 14696640, 1⟩, ⟨3, 4, 3, 4898880, -1⟩, ⟨3, 4, 13, 58786560, -1⟩, ⟨3, 4, 41, -88179840, -1⟩, ⟨3, 4, 19, 88179840, -1⟩, ⟨3, 4, 44, -58786560, -1⟩, ⟨3, 4, 21, 19595520, -1⟩, ⟨3, 5, 5, 4898880, 1⟩, ⟨3, 5, 37, -19595520, 1⟩, ⟨3, 5, 13, 19595520, 1⟩, ⟨3, 5, 41, -29393280, 1⟩, ⟨3, 5, 17, 9797760, 1⟩, ⟨3, 6, 32, -1632960, -1⟩, ⟨3, 6, 5, 1632960, -1⟩, ⟨3, 6, 37, -6531840, -1⟩, ⟨3, 6, 11, 2177280, -1⟩, ⟨3, 7, 32, -544320, 1⟩, ⟨3, 7, 3, 181440, 1⟩, ⟨4, 0, 20, 132269760, 1⟩, ⟨4, 1, 16, 132269760, -1⟩, ⟨4, 1, 21, 176359680, -1⟩, ⟨4, 2, 10, 44089920, 1⟩, ⟨4, 2, 18, 176359680, 1⟩, ⟨4, 2, 43, -88179840, 1⟩, ⟨4, 2, 22, 88179840, 1⟩, ⟨4, 3, 3, 4898880, -1⟩, ⟨4, 3, 13, 58786560, -1⟩, ⟨4, 3, 41, -88179840, -1⟩, ⟨4, 3, 19, 88179840, -1⟩, ⟨4, 3, 44, -58786560, -1⟩, ⟨4, 3, 21, 19595520, -1⟩, ⟨4, 4, 6, 6531840, 1⟩, ⟨4, 4, 38, -29393280, 1⟩, ⟨4, 4, 14, 29393280, 1⟩, ⟨4, 4, 42, -58786560, 1⟩, ⟨4, 4, 18, 19595520, 1⟩, ⟨4, 4, 53, 1632960, 1⟩, ⟨4, 4, 43, -9797760, 1⟩, ⟨4, 4, 20, 1632960, 1⟩, ⟨4, 5, 33, -3265920, -1⟩, ⟨4, 5, 7, 3265920, -1⟩, ⟨4, 5, 39, -19595520, -1⟩, ⟨4, 5, 13, 6531840, -1⟩, ⟨4, 5, 52, 1632960, -1⟩, ⟨4, 5, 41, -9797760, -1⟩, ⟨4, 5, 16, 1632960, -1⟩, ⟨4, 6, 34, -2177280, 1⟩, ⟨4, 6, 6, 725760, 1⟩, ⟨4, 6, 50, 544320, 1⟩, ⟨4, 6, 38, -3265920, 1⟩, ⟨4, 6, 10, 544320, 1⟩, ⟨4, 7, 47, 60480, -1⟩, ⟨4, 7, 33, -362880, -1⟩, ⟨4, 7, 3, 60480, -1⟩, ⟨5, 0, 15, 26453952, -1⟩, ⟨5, 1, 9, 17635968, 1⟩, ⟨5, 1, 16, 44089920, 1⟩, ⟨5, 2, 2, 2939328, -1⟩, ⟨5, 2, 12, 29393280, -1⟩, ⟨5, 2, 40, -29393280, -1⟩, ⟨5, 2, 17, 29393280, -1⟩, ⟨5, 3, 5, 4898880, 1⟩, ⟨5, 3, 37, -19595520, 1⟩, ⟨5, 3, 13, 19595520, 1⟩, ⟨5, 3, 41, -29393280, 1⟩, ⟨5, 3, 17, 9797760, 1⟩, ⟨5, 4, 33, -3265920, -1⟩, ⟨5, 4, 7, 3265920, -1⟩, ⟨5, 4, 39, -19595520, -1⟩, ⟨5, 4, 13, 6531840, -1⟩, ⟨5, 4, 52, 1632960, -1⟩, ⟨5, 4, 41, -9797760, -1⟩, ⟨5, 4, 16, 1632960, -1⟩, ⟨5, 5, 35, -3265920, 1⟩, ⟨5, 5, 7, 1088640, 1⟩, ⟨5, 5, 51, 1088640, 1⟩, ⟨5, 5, 39, -6531840, 1⟩, ⟨5, 5, 12, 1088640, 1⟩, ⟨5, 5, 52, 544320, 1⟩, ⟨5, 5, 40, -1088640, 1⟩, ⟨5, 5, 15, 108864, 1⟩, ⟨5, 6, 48, 181440, -1⟩, ⟨5, 6, 35, -1088640, -1⟩, ⟨5, 6, 5, 181440, -1⟩, ⟨5, 6, 51, 362880, -1⟩, ⟨5, 6, 37, -725760, -1⟩, ⟨5, 6, 9, 72576, -1⟩, ⟨5, 7, 48, 60480, 1⟩, ⟨5, 7, 33, -120960, 1⟩, ⟨5, 7, 2, 12096, 1⟩, ⟨6, 0, 8, 2939328, 1⟩, ⟨6, 1, 1, 979776, -1⟩, ⟨6, 1, 9, 5878656, -1⟩, ⟨6, 2, 4, 1959552, 1⟩, ⟨6, 2, 36, -4898880, 1⟩, ⟨6, 2, 10, 4898880, 1⟩, ⟨6, 3, 32, -1632960, -1⟩, ⟨6, 3, 5, 1632960, -1⟩, ⟨6, 3, 37, -6531840, -1⟩, ⟨6, 3, 11, 2177280, -1⟩, ⟨6, 4, 34, -2177280, 1⟩, ⟨6, 4, 6, 725760, 1⟩, ⟨6, 4, 50, 544320, 1⟩, ⟨6, 4, 38, -3265920, 1⟩, ⟨6, 4, 10, 544320, 1⟩, ⟨6, 5, 48, 181440, -1⟩, ⟨6, 5, 35, -1088640, -1⟩, ⟨6, 5, 5, 181440, -1⟩, ⟨6, 5, 51, 362880, -1⟩, ⟨6, 5, 37, -725760, -1⟩, ⟨6, 5, 9, 72576, -1⟩, ⟨6, 6, 49, 120960, 1⟩, ⟨6, 6, 34, -241920, 1⟩, ⟨6, 6, 4, 24192, 1⟩, ⟨6, 6, 55, -4032, 1⟩, ⟨6, 6, 50, 60480, 1⟩, ⟨6, 6, 36, -60480, 1⟩, ⟨6, 6, 8, 4032, 1⟩, ⟨6, 7, 54, -1344, -1⟩, ⟨6, 7, 48, 20160, -1⟩, ⟨6, 7, 32, -20160, -1⟩, ⟨6, 7, 1, 1344, -1⟩, ⟨7, 0, 0, 139968, -1⟩, ⟨7, 1, 1, 326592, 1⟩, ⟨7, 2, 31, -326592, -1⟩, ⟨7, 2, 2, 326592, -1⟩, ⟨7, 3, 32, -544320, 1⟩, ⟨7, 3, 3, 181440, 1⟩, ⟨7, 4, 47, 60480, -1⟩, ⟨7, 4, 33, -362880, -1⟩, ⟨7, 4, 3, 60480, -1⟩, ⟨7, 5, 48, 60480, 1⟩, ⟨7, 5, 33, -120960, 1⟩, ⟨7, 5, 2, 12096, 1⟩, ⟨7, 6, 54, -1344, -1⟩, ⟨7, 6, 48, 20160, -1⟩, ⟨7, 6, 32, -20160, -1⟩, ⟨7, 6, 1, 1344, -1⟩, ⟨7, 7, 54, -448, 1⟩, ⟨7, 7, 47, 2240, 1⟩, ⟨7, 7, 31, -1344, 1⟩, ⟨7, 7, 0, 64, 1⟩]
private def t7Blk_1 : List Terw7Entry := [⟨0, 0, 28, -34012224, 1⟩, ⟨0, 0, 29, 34012224, 1⟩, ⟨0, 1, 25, -56687040, -1⟩, ⟨0, 1, 28, 56687040, -1⟩, ⟨0, 2, 21, -37791360, 1⟩, ⟨0, 2, 25, 37791360, 1⟩, ⟨0, 3, 16, -12597120, -1⟩, ⟨0, 3, 21, 12597120, -1⟩, ⟨0, 4, 9, -2099520, 1⟩, ⟨0, 4, 16, 2099520, 1⟩, ⟨0, 5, 1, -139968, -1⟩, ⟨0, 5, 9, 139968, -1⟩, ⟨1, 0, 25, -56687040, -1⟩, ⟨1, 0, 28, 56687040, -1⟩, ⟨1, 1, 22, -75582720, 1⟩, ⟨1, 1, 26, 56687040, 1⟩, ⟨1, 1, 46, -18895680, 1⟩, ⟨1, 1, 27, 18895680, 1⟩, ⟨1, 2, 17, -37791360, -1⟩, ⟨1, 2, 23, 12597120, -1⟩, ⟨1, 2, 45, -25194240, -1⟩, ⟨1, 2, 25, 25194240, -1⟩, ⟨1, 3, 10, -8398080, 1⟩, ⟨1, 3, 18, -4199040, 1⟩, ⟨1, 3, 43, -12597120, 1⟩, ⟨1, 3, 22, 12597120, 1⟩, ⟨1, 4, 2, -699840, -1⟩, ⟨1, 4, 12, -2099520, -1⟩, ⟨1, 4, 40, -2799360, -1⟩, ⟨1, 4, 17, 2799360, -1⟩, ⟨1, 5, 4, -233280, 1⟩, ⟨1, 5, 36, -233280, 1⟩, ⟨1, 5, 10, 233280, 1⟩, ⟨2, 0, 21, -37791360, 1⟩, ⟨2, 0, 25, 37791360, 1⟩, ⟨2, 1, 17, -37791360, -1⟩, ⟨2, 1, 23, 12597120, -1⟩, ⟨2, 1, 45, -25194240, -1⟩, ⟨2, 1, 25, 25194240, -1⟩, ⟨2, 2, 11, -12597120, 1⟩, ⟨2, 2, 19, -12597120, 1⟩, ⟨2, 2, 44, -20995200, 1⟩, ⟨2, 2, 23, 20995200, 1⟩, ⟨2, 2, 45, -12597120, 1⟩, ⟨2, 2, 24, 4199040, 1⟩, ⟨2, 3, 3, -1399680, -1⟩, ⟨2, 3, 13, -6998400, -1⟩, ⟨2, 3, 41, -4199040, -1⟩, ⟨2, 3, 19, 4199040, -1⟩, ⟨2, 3, 44, -12597120, -1⟩, ⟨2, 3, 21, 4199040, -1⟩, ⟨2, 4, 5, -933120, 1⟩, ⟨2, 4, 37, 466560, 1⟩, ⟨2, 4, 13, -466560, 1⟩, ⟨2, 4, 41, -4199040, 1⟩, ⟨2, 4, 17, 1399680, 1⟩, ⟨2, 5, 32, 155520, -1⟩, ⟨2, 5, 5, -155520, -1⟩, ⟨2, 5, 37, -466560, -1⟩, ⟨2, 5, 11, 155520, -1⟩, ⟨3, 0, 16, -12597120, -1⟩, ⟨3, 0, 21, 12597120, -1⟩, ⟨3, 1, 10, -8398080, 1⟩, ⟨3, 1, 18, -4199040, 1⟩, ⟨3, 1, 43, -12597120, 1⟩, ⟨3, 1, 22, 12597120, 1⟩, ⟨3, 2, 3, -1399680, -1⟩, ⟨3, 2, 13, -6998400, -1⟩, ⟨3, 2, 41, -4199040, -1⟩, ⟨3, 2, 19, 4199040, -1⟩, ⟨3, 2, 44, -12597120, -1⟩, ⟨3, 2, 21, 4199040, -1⟩, ⟨3, 3, 6, -1399680, 1⟩, ⟨3, 3, 38, 1399680, 1⟩, ⟨3, 3, 14, -1399680, 1⟩, ⟨3, 3, 42, -6998400, 1⟩, ⟨3, 3, 18, 2332800, 1⟩, ⟨3, 3, 53, 466560, 1⟩, ⟨3, 3, 43, -2799360, 1⟩, ⟨3, 3, 20, 466560, 1⟩, ⟨3, 4, 33, 466560, -1⟩, ⟨3, 4, 7, -466560, -1⟩, ⟨3, 4, 39, -466560, -1⟩, ⟨3, 4, 13, 155520, -1⟩, ⟨3, 4, 52, 311040, -1⟩, ⟨3, 4, 41, -1866240, -1⟩, ⟨3, 4, 16, 311040, -1⟩, ⟨3, 5, 34, 155520, 1⟩, ⟨3, 5, 6, -51840, 1⟩, ⟨3, 5, 50, 51840, 1⟩, ⟨3, 5, 38, -311040, 1⟩, ⟨3, 5, 10, 51840, 1⟩, ⟨4, 0, 9, -2099520, 1⟩, ⟨4, 0, 16, 2099520, 1⟩, ⟨4, 1, 2, -699840, -1⟩, ⟨4, 1, 12, -2099520, -1⟩, ⟨4, 1, 40, -2799360, -1⟩, ⟨4, 1, 17, 2799360, -1⟩, ⟨4, 2, 5, -933120, 1⟩, ⟨4, 2, 37, 466560, 1⟩, ⟨4, 2, 13, -466560, 1⟩, ⟨4, 2, 41, -4199040, 1⟩, ⟨4, 2, 17, 1399680, 1⟩, ⟨4, 3, 33, 466560, -1⟩, ⟨4, 3, 7, -466560, -1⟩, ⟨4, 3, 39, -466560, -1⟩, ⟨4, 3, 13, 155520, -1⟩, ⟨4, 3, 52, 311040, -1⟩, ⟨4, 3, 41, -1866240, -1⟩, ⟨4, 3, 16, 311040, -1⟩, ⟨4, 4, 35, 311040, 1⟩, ⟨4, 4, 7, -103680, 1⟩, ⟨4, 4, 51, 77760, 1⟩, ⟨4, 4, 39, -466560, 1⟩, ⟨4, 4, 12, 77760, 1⟩, ⟨4, 4, 52, 129600, 1⟩, ⟨4, 4, 40, -259200, 1⟩, ⟨4, 4, 15, 25920, 1⟩, ⟨4, 5, 48, -8640, -1⟩, ⟨4, 5, 35, 51840, -1⟩, ⟨4, 5, 5, -8640, -1⟩, ⟨4, 5, 51, 43200, -1⟩, ⟨4, 5, 37, -86400, -1⟩, ⟨4, 5, 9, 8640, -1⟩, ⟨5, 0, 1, -139968, -1⟩, ⟨5, 0, 9, 139968, -1⟩, ⟨5, 1, 4, -233280, 1⟩, ⟨5, 1, 36, -233280, 1⟩, ⟨5, 1, 10, 233280, 1⟩, ⟨5, 2, 32, 155520, -1⟩, ⟨5, 2, 5, -155520, -1⟩, ⟨5, 2, 37, -466560, -1⟩, ⟨5, 2, 11, 155520, -1⟩, ⟨5, 3, 34, 155520, 1⟩, ⟨5, 3, 6, -51840, 1⟩, ⟨5, 3, 50, 51840, 1⟩, ⟨5, 3, 38, -311040, 1⟩, ⟨5, 3, 10, 51840, 1⟩, ⟨5, 4, 48, -8640, -1⟩, ⟨5, 4, 35, 51840, -1⟩, ⟨5, 4, 5, -8640, -1⟩, ⟨5, 4, 51, 43200, -1⟩, ⟨5, 4, 37, -86400, -1⟩, ⟨5, 4, 9, 8640, -1⟩, ⟨5, 5, 49, -2880, 1⟩, ⟨5, 5, 34, 5760, 1⟩, ⟨5, 5, 4, -576, 1⟩, ⟨5, 5, 55, -576, 1⟩, ⟨5, 5, 50, 8640, 1⟩, ⟨5, 5, 36, -8640, 1⟩, ⟨5, 5, 8, 576, 1⟩]
private def t7Blk_2 : List Terw7Entry := [⟨0, 0, 22, 3779136, 1⟩, ⟨0, 0, 26, -7558272, 1⟩, ⟨0, 0, 46, -3779136, 1⟩, ⟨0, 0, 27, 3779136, 1⟩, ⟨0, 1, 17, 3779136, -1⟩, ⟨0, 1, 23, -7558272, -1⟩, ⟨0, 1, 45, -3779136, -1⟩, ⟨0, 1, 25, 3779136, -1⟩, ⟨0, 2, 10, 1259712, 1⟩, ⟨0, 2, 18, -2519424, 1⟩, ⟨0, 2, 43, -1259712, 1⟩, ⟨0, 2, 22, 1259712, 1⟩, ⟨0, 3, 2, 139968, -1⟩, ⟨0, 3, 12, -279936, -1⟩, ⟨0, 3, 40, -139968, -1⟩, ⟨0, 3, 17, 139968, -1⟩, ⟨1, 0, 17, 3779136, -1⟩, ⟨1, 0, 23, -7558272, -1⟩, ⟨1, 0, 45, -3779136, -1⟩, ⟨1, 0, 25, 3779136, -1⟩, ⟨1, 1, 11, 2519424, 1⟩, ⟨1, 1, 19, -3779136, 1⟩, ⟨1, 1, 45, -3779136, 1⟩, ⟨1, 1, 24, 1259712, 1⟩, ⟨1, 2, 3, 419904, -1⟩, ⟨1, 2, 41, 1259712, -1⟩, ⟨1, 2, 19, -1259712, -1⟩, ⟨1, 2, 44, -2519424, -1⟩, ⟨1, 2, 21, 839808, -1⟩, ⟨1, 3, 5, 139968, 1⟩, ⟨1, 3, 37, 279936, 1⟩, ⟨1, 3, 13, -279936, 1⟩, ⟨1, 3, 41, -419904, 1⟩, ⟨1, 3, 17, 139968, 1⟩, ⟨2, 0, 10, 1259712, 1⟩, ⟨2, 0, 18, -2519424, 1⟩, ⟨2, 0, 43, -1259712, 1⟩, ⟨2, 0, 22, 1259712, 1⟩, ⟨2, 1, 3, 419904, -1⟩, ⟨2, 1, 41, 1259712, -1⟩, ⟨2, 1, 19, -1259712, -1⟩, ⟨2, 1, 44, -2519424, -1⟩, ⟨2, 1, 21, 839808, -1⟩, ⟨2, 2, 6, 279936, 1⟩, ⟨2, 2, 38, 419904, 1⟩, ⟨2, 2, 14, -419904, 1⟩, ⟨2, 2, 53, 139968, 1⟩, ⟨2, 2, 43, -839808, 1⟩, ⟨2, 2, 20, 139968, 1⟩, ⟨2, 3, 33, -46656, -1⟩, ⟨2, 3, 7, 46656, -1⟩, ⟨2, 3, 39, 279936, -1⟩, ⟨2, 3, 13, -93312, -1⟩, ⟨2, 3, 52, 46656, -1⟩, ⟨2, 3, 41, -279936, -1⟩, ⟨2, 3, 16, 46656, -1⟩, ⟨3, 0, 2, 139968, -1⟩, ⟨3, 0, 12, -279936, -1⟩, ⟨3, 0, 40, -139968, -1⟩, ⟨3, 0, 17, 139968, -1⟩, ⟨3, 1, 5, 139968, 1⟩, ⟨3, 1, 37, 279936, 1⟩, ⟨3, 1, 13, -279936, 1⟩, ⟨3, 1, 41, -419904, 1⟩, ⟨3, 1, 17, 139968, 1⟩, ⟨3, 2, 33, -46656, -1⟩, ⟨3, 2, 7, 46656, -1⟩, ⟨3, 2, 39, 279936, -1⟩, ⟨3, 2, 13, -93312, -1⟩, ⟨3, 2, 52, 46656, -1⟩, ⟨3, 2, 41, -279936, -1⟩, ⟨3, 2, 16, 46656, -1⟩, ⟨3, 3, 35, -15552, 1⟩, ⟨3, 3, 7, 5184, 1⟩, ⟨3, 3, 51, -10368, 1⟩, ⟨3, 3, 39, 62208, 1⟩, ⟨3, 3, 12, -10368, 1⟩, ⟨3, 3, 52, 25920, 1⟩, ⟨3, 3, 40, -51840, 1⟩, ⟨3, 3, 15, 5184, 1⟩]
private def t7Blk_3 : List Terw7Entry := [⟨0, 0, 11, -419904, 1⟩, ⟨0, 0, 19, 1259712, 1⟩, ⟨0, 0, 44, 1259712, 1⟩, ⟨0, 0, 23, -1259712, 1⟩, ⟨0, 0, 45, -1259712, 1⟩, ⟨0, 0, 24, 419904, 1⟩, ⟨0, 1, 3, -139968, -1⟩, ⟨0, 1, 13, 419904, -1⟩, ⟨0, 1, 41, 419904, -1⟩, ⟨0, 1, 19, -419904, -1⟩, ⟨0, 1, 44, -419904, -1⟩, ⟨0, 1, 21, 139968, -1⟩, ⟨1, 0, 3, -139968, -1⟩, ⟨1, 0, 13, 419904, -1⟩, ⟨1, 0, 41, 419904, -1⟩, ⟨1, 0, 19, -419904, -1⟩, ⟨1, 0, 44, -419904, -1⟩, ⟨1, 0, 21, 139968, -1⟩, ⟨1, 1, 6, -46656, 1⟩, ⟨1, 1, 38, -139968, 1⟩, ⟨1, 1, 14, 139968, 1⟩, ⟨1, 1, 42, 419904, 1⟩, ⟨1, 1, 18, -139968, 1⟩, ⟨1, 1, 53, 46656, 1⟩, ⟨1, 1, 43, -279936, 1⟩, ⟨1, 1, 20, 46656, 1⟩]
private def t7Blk_4 : List Terw7Entry := [⟨0, 0, 29, 34012224, 1⟩, ⟨0, 1, 28, 68024448, -1⟩, ⟨0, 2, 25, 56687040, 1⟩, ⟨0, 3, 21, 25194240, -1⟩, ⟨0, 4, 16, 6298560, 1⟩, ⟨0, 5, 9, 839808, -1⟩, ⟨0, 6, 1, 46656, 1⟩, ⟨1, 0, 28, 68024448, -1⟩, ⟨1, 1, 26, 113374080, 1⟩, ⟨1, 1, 46, 11337408, 1⟩, ⟨1, 1, 27, 22674816, 1⟩, ⟨1, 2, 23, 75582720, -1⟩, ⟨1, 2, 45, 18895680, -1⟩, ⟨1, 2, 25, 37791360, -1⟩, ⟨1, 3, 18, 25194240, 1⟩, ⟨1, 3, 43, 12597120, 1⟩, ⟨1, 3, 22, 25194240, 1⟩, ⟨1, 4, 12, 4199040, -1⟩, ⟨1, 4, 40, 4199040, -1⟩, ⟨1, 4, 17, 8398080, -1⟩, ⟨1, 5, 4, 279936, 1⟩, ⟨1, 5, 36, 699840, 1⟩, ⟨1, 5, 10, 1399680, 1⟩, ⟨1, 6, 31, 46656, -1⟩, ⟨1, 6, 2, 93312, -1⟩, ⟨2, 0, 25, 56687040, 1⟩, ⟨2, 1, 23, 75582720, -1⟩, ⟨2, 1, 45, 18895680, -1⟩, ⟨2, 1, 25, 37791360, -1⟩, ⟨2, 2, 19, 37791360, 1⟩, ⟨2, 2, 44, 25194240, 1⟩, ⟨2, 2, 23, 50388480, 1⟩, ⟨2, 2, 24, 6298560, 1⟩, ⟨2, 3, 13, 8398080, -1⟩, ⟨2, 3, 41, 12597120, -1⟩, ⟨2, 3, 19, 25194240, -1⟩, ⟨2, 3, 21, 8398080, -1⟩, ⟨2, 4, 5, 699840, 1⟩, ⟨2, 4, 37, 2799360, 1⟩, ⟨2, 4, 13, 5598720, 1⟩, ⟨2, 4, 17, 4199040, 1⟩, ⟨2, 5, 32, 233280, -1⟩, ⟨2, 5, 5, 466560, -1⟩, ⟨2, 5, 11, 933120, -1⟩, ⟨2, 6, 3, 77760, 1⟩, ⟨3, 0, 21, 25194240, -1⟩, ⟨3, 1, 18, 25194240, 1⟩, ⟨3, 1, 43, 12597120, 1⟩, ⟨3, 1, 22, 25194240, 1⟩, ⟨3, 2, 13, 8398080, -1⟩, ⟨3, 2, 41, 12597120, -1⟩, ⟨3, 2, 19, 25194240, -1⟩, ⟨3, 2, 21, 8398080, -1⟩, ⟨3, 3, 6, 933120, 1⟩, ⟨3, 3, 38, 4199040, 1⟩, ⟨3, 3, 14, 8398080, 1⟩, ⟨3, 3, 18, 8398080, 1⟩, ⟨3, 3, 53, -466560, 1⟩, ⟨3, 3, 43, -1399680, 1⟩, ⟨3, 3, 20, 933120, 1⟩, ⟨3, 4, 33, 466560, -1⟩, ⟨3, 4, 7, 933120, -1⟩, ⟨3, 4, 13, 2799360, -1⟩, ⟨3, 4, 52, -466560, -1⟩, ⟨3, 4, 41, -1399680, -1⟩, ⟨3, 4, 16, 933120, -1⟩, ⟨3, 5, 6, 311040, 1⟩, ⟨3, 5, 50, -155520, 1⟩, ⟨3, 5, 38, -466560, 1⟩, ⟨3, 5, 10, 311040, 1⟩, ⟨3, 6, 47, -17280, -1⟩, ⟨3, 6, 33, -51840, -1⟩, ⟨3, 6, 3, 34560, -1⟩, ⟨4, 0, 16, 6298560, 1⟩, ⟨4, 1, 12, 4199040, -1⟩, ⟨4, 1, 40, 4199040, -1⟩, ⟨4, 1, 17, 8398080, -1⟩, ⟨4, 2, 5, 699840, 1⟩, ⟨4, 2, 37, 2799360, 1⟩, ⟨4, 2, 13, 5598720, 1⟩, ⟨4, 2, 17, 4199040, 1⟩, ⟨4, 3, 33, 466560, -1⟩, ⟨4, 3, 7, 933120, -1⟩, ⟨4, 3, 13, 2799360, -1⟩, ⟨4, 3, 52, -466560, -1⟩, ⟨4, 3, 41, -1399680, -1⟩, ⟨4, 3, 16, 933120, -1⟩, ⟨4, 4, 7, 466560, 1⟩, ⟨4, 4, 51, -311040, 1⟩, ⟨4, 4, 39, -933120, 1⟩, ⟨4, 4, 12, 622080, 1⟩, ⟨4, 4, 52, -77760, 1⟩, ⟨4, 4, 40, -311040, 1⟩, ⟨4, 4, 15, 77760, 1⟩, ⟨4, 5, 48, -51840, -1⟩, ⟨4, 5, 35, -155520, -1⟩, ⟨4, 5, 5, 103680, -1⟩, ⟨4, 5, 51, -51840, -1⟩, ⟨4, 5, 37, -207360, -1⟩, ⟨4, 5, 9, 51840, -1⟩, ⟨4, 6, 48, -8640, 1⟩, ⟨4, 6, 33, -34560, 1⟩, ⟨4, 6, 2, 8640, 1⟩, ⟨5, 0, 9, 839808, -1⟩, ⟨5, 1, 4, 279936, 1⟩, ⟨5, 1, 36, 699840, 1⟩, ⟨5, 1, 10, 1399680, 1⟩, ⟨5, 2, 32, 233280, -1⟩, ⟨5, 2, 5, 466560, -1⟩, ⟨5, 2, 11, 933120, -1⟩, ⟨5, 3, 6, 311040, 1⟩, ⟨5, 3, 50, -155520, 1⟩, ⟨5, 3, 38, -466560, 1⟩, ⟨5, 3, 10, 311040, 1⟩, ⟨5, 4, 48, -51840, -1⟩, ⟨5, 4, 35, -155520, -1⟩, ⟨5, 4, 5, 103680, -1⟩, ⟨5, 4, 51, -51840, -1⟩, ⟨5, 4, 37, -207360, -1⟩, ⟨5, 4, 9, 51840, -1⟩, ⟨5, 5, 49, -17280, 1⟩, ⟨5, 5, 34, -69120, 1⟩, ⟨5, 5, 4, 17280, 1⟩, ⟨5, 5, 55, 1728, 1⟩, ⟨5, 5, 36, -25920, 1⟩, ⟨5, 5, 8, 3456, 1⟩, ⟨5, 6, 54, 576, -1⟩, ⟨5, 6, 32, -8640, -1⟩, ⟨5, 6, 1, 1152, -1⟩, ⟨6, 0, 1, 46656, 1⟩, ⟨6, 1, 31, 46656, -1⟩, ⟨6, 1, 2, 93312, -1⟩, ⟨6, 2, 3, 77760, 1⟩, ⟨6, 3, 47, -17280, -1⟩, ⟨6, 3, 33, -51840, -1⟩, ⟨6, 3, 3, 34560, -1⟩, ⟨6, 4, 48, -8640, 1⟩, ⟨6, 4, 33, -34560, 1⟩, ⟨6, 4, 2, 8640, 1⟩, ⟨6, 5, 54, 576, -1⟩, ⟨6, 5, 32, -8640, -1⟩, ⟨6, 5, 1, 1152, -1⟩, ⟨6, 6, 54, 128, 1⟩, ⟨6, 6, 47, 320, 1⟩, ⟨6, 6, 31, -768, 1⟩, ⟨6, 6, 0, 64, 1⟩]
private def t7Blk_5 : List Terw7Entry := [⟨0, 0, 26, -3779136, 1⟩, ⟨0, 0, 46, 1889568, 1⟩, ⟨0, 0, 27, 3779136, 1⟩, ⟨0, 1, 23, -5038848, -1⟩, ⟨0, 1, 45, 2519424, -1⟩, ⟨0, 1, 25, 5038848, -1⟩, ⟨0, 2, 18, -2519424, 1⟩, ⟨0, 2, 43, 1259712, 1⟩, ⟨0, 2, 22, 2519424, 1⟩, ⟨0, 3, 12, -559872, -1⟩, ⟨0, 3, 40, 279936, -1⟩, ⟨0, 3, 17, 559872, -1⟩, ⟨0, 4, 4, -46656, 1⟩, ⟨0, 4, 36, 23328, 1⟩, ⟨0, 4, 10, 46656, 1⟩, ⟨1, 0, 23, -5038848, -1⟩, ⟨1, 0, 45, 2519424, -1⟩, ⟨1, 0, 25, 5038848, -1⟩, ⟨1, 1, 19, -5038848, 1⟩, ⟨1, 1, 44, 1679616, 1⟩, ⟨1, 1, 23, 3359232, 1⟩, ⟨1, 1, 24, 1679616, 1⟩, ⟨1, 2, 13, -1679616, -1⟩, ⟨1, 2, 21, 1679616, -1⟩, ⟨1, 3, 5, -186624, 1⟩, ⟨1, 3, 37, -186624, 1⟩, ⟨1, 3, 13, -373248, 1⟩, ⟨1, 3, 17, 559872, 1⟩, ⟨1, 4, 32, -31104, -1⟩, ⟨1, 4, 5, -62208, -1⟩, ⟨1, 4, 11, 62208, -1⟩, ⟨2, 0, 18, -2519424, 1⟩, ⟨2, 0, 43, 1259712, 1⟩, ⟨2, 0, 22, 2519424, 1⟩, ⟨2, 1, 13, -1679616, -1⟩, ⟨2, 1, 21, 1679616, -1⟩, ⟨2, 2, 6, -279936, 1⟩, ⟨2, 2, 38, -419904, 1⟩, ⟨2, 2, 14, -839808, 1⟩, ⟨2, 2, 18, 839808, 1⟩, ⟨2, 2, 53, -139968, 1⟩, ⟨2, 2, 43, -419904, 1⟩, ⟨2, 2, 20, 279936, 1⟩, ⟨2, 3, 33, -93312, -1⟩, ⟨2, 3, 7, -186624, -1⟩, ⟨2, 3, 52, -93312, -1⟩, ⟨2, 3, 41, -279936, -1⟩, ⟨2, 3, 16, 186624, -1⟩, ⟨2, 4, 6, -31104, 1⟩, ⟨2, 4, 50, -15552, 1⟩, ⟨2, 4, 38, -46656, 1⟩, ⟨2, 4, 10, 31104, 1⟩, ⟨3, 0, 12, -559872, -1⟩, ⟨3, 0, 40, 279936, -1⟩, ⟨3, 0, 17, 559872, -1⟩, ⟨3, 1, 5, -186624, 1⟩, ⟨3, 1, 37, -186624, 1⟩, ⟨3, 1, 13, -373248, 1⟩, ⟨3, 1, 17, 559872, 1⟩, ⟨3, 2, 33, -93312, -1⟩, ⟨3, 2, 7, -186624, -1⟩, ⟨3, 2, 52, -93312, -1⟩, ⟨3, 2, 41, -279936, -1⟩, ⟨3, 2, 16, 186624, -1⟩, ⟨3, 3, 7, -62208, 1⟩, ⟨3, 3, 51, -20736, 1⟩, ⟨3, 3, 39, -62208, 1⟩, ⟨3, 3, 12, 41472, 1⟩, ⟨3, 3, 52, -20736, 1⟩, ⟨3, 3, 40, -82944, 1⟩, ⟨3, 3, 15, 20736, 1⟩, ⟨3, 4, 48, 3456, -1⟩, ⟨3, 4, 35, 10368, -1⟩, ⟨3, 4, 5, -6912, -1⟩, ⟨3, 4, 51, -6912, -1⟩, ⟨3, 4, 37, -27648, -1⟩, ⟨3, 4, 9, 6912, -1⟩, ⟨4, 0, 4, -46656, 1⟩, ⟨4, 0, 36, 23328, 1⟩, ⟨4, 0, 10, 46656, 1⟩, ⟨4, 1, 32, -31104, -1⟩, ⟨4, 1, 5, -62208, -1⟩, ⟨4, 1, 11, 62208, -1⟩, ⟨4, 2, 6, -31104, 1⟩, ⟨4, 2, 50, -15552, 1⟩, ⟨4, 2, 38, -46656, 1⟩, ⟨4, 2, 10, 31104, 1⟩, ⟨4, 3, 48, 3456, -1⟩, ⟨4, 3, 35, 10368, -1⟩, ⟨4, 3, 5, -6912, -1⟩, ⟨4, 3, 51, -6912, -1⟩, ⟨4, 3, 37, -27648, -1⟩, ⟨4, 3, 9, 6912, -1⟩, ⟨4, 4, 49, 576, 1⟩, ⟨4, 4, 34, 2304, 1⟩, ⟨4, 4, 4, -576, 1⟩, ⟨4, 4, 55, 288, 1⟩, ⟨4, 4, 36, -4320, 1⟩, ⟨4, 4, 8, 576, 1⟩]
private def t7Blk_6 : List Terw7Entry := [⟨0, 0, 19, 419904, 1⟩, ⟨0, 0, 44, -419904, 1⟩, ⟨0, 0, 23, -839808, 1⟩, ⟨0, 0, 24, 419904, 1⟩, ⟨0, 1, 13, 279936, -1⟩, ⟨0, 1, 41, -279936, -1⟩, ⟨0, 1, 19, -559872, -1⟩, ⟨0, 1, 21, 279936, -1⟩, ⟨0, 2, 5, 46656, 1⟩, ⟨0, 2, 37, -46656, 1⟩, ⟨0, 2, 13, -93312, 1⟩, ⟨0, 2, 17, 46656, 1⟩, ⟨1, 0, 13, 279936, -1⟩, ⟨1, 0, 41, -279936, -1⟩, ⟨1, 0, 19, -559872, -1⟩, ⟨1, 0, 21, 279936, -1⟩, ⟨1, 1, 6, 93312, 1⟩, ⟨1, 1, 38, -46656, 1⟩, ⟨1, 1, 14, -93312, 1⟩, ⟨1, 1, 18, -93312, 1⟩, ⟨1, 1, 53, -46656, 1⟩, ⟨1, 1, 43, -139968, 1⟩, ⟨1, 1, 20, 93312, 1⟩, ⟨1, 2, 33, 15552, -1⟩, ⟨1, 2, 7, 31104, -1⟩, ⟨1, 2, 13, -62208, -1⟩, ⟨1, 2, 52, -15552, -1⟩, ⟨1, 2, 41, -46656, -1⟩, ⟨1, 2, 16, 31104, -1⟩, ⟨2, 0, 5, 46656, 1⟩, ⟨2, 0, 37, -46656, 1⟩, ⟨2, 0, 13, -93312, 1⟩, ⟨2, 0, 17, 46656, 1⟩, ⟨2, 1, 33, 15552, -1⟩, ⟨2, 1, 7, 31104, -1⟩, ⟨2, 1, 13, -62208, -1⟩, ⟨2, 1, 52, -15552, -1⟩, ⟨2, 1, 41, -46656, -1⟩, ⟨2, 1, 16, 31104, -1⟩, ⟨2, 2, 7, 5184, 1⟩, ⟨2, 2, 51, 5184, 1⟩, ⟨2, 2, 39, 15552, 1⟩, ⟨2, 2, 12, -10368, 1⟩, ⟨2, 2, 52, -5184, 1⟩, ⟨2, 2, 40, -20736, 1⟩, ⟨2, 2, 15, 5184, 1⟩]
private def t7Blk_7 : List Terw7Entry := [⟨0, 0, 6, -46656, 1⟩, ⟨0, 0, 38, 69984, 1⟩, ⟨0, 0, 14, 139968, 1⟩, ⟨0, 0, 18, -139968, 1⟩, ⟨0, 0, 53, -23328, 1⟩, ⟨0, 0, 43, -69984, 1⟩, ⟨0, 0, 20, 46656, 1⟩]
private def t7Blk_8 : List Terw7Entry := [⟨0, 0, 46, -944784, 1⟩, ⟨0, 0, 27, 3779136, 1⟩, ⟨0, 1, 45, -1574640, -1⟩, ⟨0, 1, 25, 6298560, -1⟩, ⟨0, 2, 43, -1049760, 1⟩, ⟨0, 2, 22, 4199040, 1⟩, ⟨0, 3, 40, -349920, -1⟩, ⟨0, 3, 17, 1399680, -1⟩, ⟨0, 4, 36, -58320, 1⟩, ⟨0, 4, 10, 233280, 1⟩, ⟨0, 5, 31, -3888, -1⟩, ⟨0, 5, 2, 15552, -1⟩, ⟨1, 0, 45, -1574640, -1⟩, ⟨1, 0, 25, 6298560, -1⟩, ⟨1, 1, 44, -2099520, 1⟩, ⟨1, 1, 23, 8398080, 1⟩, ⟨1, 1, 45, 1574640, 1⟩, ⟨1, 1, 24, 2099520, 1⟩, ⟨1, 2, 41, -1049760, -1⟩, ⟨1, 2, 19, 4199040, -1⟩, ⟨1, 2, 44, 2099520, -1⟩, ⟨1, 2, 21, 2799360, -1⟩, ⟨1, 3, 37, -233280, 1⟩, ⟨1, 3, 13, 933120, 1⟩, ⟨1, 3, 41, 1049760, 1⟩, ⟨1, 3, 17, 1399680, 1⟩, ⟨1, 4, 32, -19440, -1⟩, ⟨1, 4, 5, 77760, -1⟩, ⟨1, 4, 37, 233280, -1⟩, ⟨1, 4, 11, 311040, -1⟩, ⟨1, 5, 32, 19440, 1⟩, ⟨1, 5, 3, 25920, 1⟩, ⟨2, 0, 43, -1049760, 1⟩, ⟨2, 0, 22, 4199040, 1⟩, ⟨2, 1, 41, -1049760, -1⟩, ⟨2, 1, 19, 4199040, -1⟩, ⟨2, 1, 44, 2099520, -1⟩, ⟨2, 1, 21, 2799360, -1⟩, ⟨2, 2, 38, -349920, 1⟩, ⟨2, 2, 14, 1399680, 1⟩, ⟨2, 2, 42, 2099520, 1⟩, ⟨2, 2, 18, 2799360, 1⟩, ⟨2, 2, 53, 116640, 1⟩, ⟨2, 2, 43, 349920, 1⟩, ⟨2, 2, 20, 466560, 1⟩, ⟨2, 3, 33, -38880, -1⟩, ⟨2, 3, 7, 155520, -1⟩, ⟨2, 3, 39, 699840, -1⟩, ⟨2, 3, 13, 933120, -1⟩, ⟨2, 3, 52, 116640, -1⟩, ⟨2, 3, 41, 349920, -1⟩, ⟨2, 3, 16, 466560, -1⟩, ⟨2, 4, 34, 77760, 1⟩, ⟨2, 4, 6, 103680, 1⟩, ⟨2, 4, 50, 38880, 1⟩, ⟨2, 4, 38, 116640, 1⟩, ⟨2, 4, 10, 155520, 1⟩, ⟨2, 5, 47, 4320, -1⟩, ⟨2, 5, 33, 12960, -1⟩, ⟨2, 5, 3, 17280, -1⟩, ⟨3, 0, 40, -349920, -1⟩, ⟨3, 0, 17, 1399680, -1⟩, ⟨3, 1, 37, -233280, 1⟩, ⟨3, 1, 13, 933120, 1⟩, ⟨3, 1, 41, 1049760, 1⟩, ⟨3, 1, 17, 1399680, 1⟩, ⟨3, 2, 33, -38880, -1⟩, ⟨3, 2, 7, 155520, -1⟩, ⟨3, 2, 39, 699840, -1⟩, ⟨3, 2, 13, 933120, -1⟩, ⟨3, 2, 52, 116640, -1⟩, ⟨3, 2, 41, 349920, -1⟩, ⟨3, 2, 16, 466560, -1⟩, ⟨3, 3, 35, 116640, 1⟩, ⟨3, 3, 7, 155520, 1⟩, ⟨3, 3, 51, 77760, 1⟩, ⟨3, 3, 39, 233280, 1⟩, ⟨3, 3, 12, 311040, 1⟩, ⟨3, 3, 52, -12960, 1⟩, ⟨3, 3, 40, -12960, 1⟩, ⟨3, 3, 15, 51840, 1⟩, ⟨3, 4, 48, 12960, -1⟩, ⟨3, 4, 35, 38880, -1⟩, ⟨3, 4, 5, 51840, -1⟩, ⟨3, 4, 51, -8640, -1⟩, ⟨3, 4, 37, -8640, -1⟩, ⟨3, 4, 9, 34560, -1⟩, ⟨3, 5, 48, -1440, 1⟩, ⟨3, 5, 33, -1440, 1⟩, ⟨3, 5, 2, 5760, 1⟩, ⟨4, 0, 36, -58320, 1⟩, ⟨4, 0, 10, 233280, 1⟩, ⟨4, 1, 32, -19440, -1⟩, ⟨4, 1, 5, 77760, -1⟩, ⟨4, 1, 37, 233280, -1⟩, ⟨4, 1, 11, 311040, -1⟩, ⟨4, 2, 34, 77760, 1⟩, ⟨4, 2, 6, 103680, 1⟩, ⟨4, 2, 50, 38880, 1⟩, ⟨4, 2, 38, 116640, 1⟩, ⟨4, 2, 10, 155520, 1⟩, ⟨4, 3, 48, 12960, -1⟩, ⟨4, 3, 35, 38880, -1⟩, ⟨4, 3, 5, 51840, -1⟩, ⟨4, 3, 51, -8640, -1⟩, ⟨4, 3, 37, -8640, -1⟩, ⟨4, 3, 9, 34560, -1⟩, ⟨4, 4, 49, -2880, 1⟩, ⟨4, 4, 34, -2880, 1⟩, ⟨4, 4, 4, 11520, 1⟩, ⟨4, 4, 55, -720, 1⟩, ⟨4, 4, 50, -4320, 1⟩, ⟨4, 4, 36, -6480, 1⟩, ⟨4, 4, 8, 2880, 1⟩, ⟨4, 5, 54, -240, -1⟩, ⟨4, 5, 48, -1440, -1⟩, ⟨4, 5, 32, -2160, -1⟩, ⟨4, 5, 1, 960, -1⟩, ⟨5, 0, 31, -3888, -1⟩, ⟨5, 0, 2, 15552, -1⟩, ⟨5, 1, 32, 19440, 1⟩, ⟨5, 1, 3, 25920, 1⟩, ⟨5, 2, 47, 4320, -1⟩, ⟨5, 2, 33, 12960, -1⟩, ⟨5, 2, 3, 17280, -1⟩, ⟨5, 3, 48, -1440, 1⟩, ⟨5, 3, 33, -1440, 1⟩, ⟨5, 3, 2, 5760, 1⟩, ⟨5, 4, 54, -240, -1⟩, ⟨5, 4, 48, -1440, -1⟩, ⟨5, 4, 32, -2160, -1⟩, ⟨5, 4, 1, 960, -1⟩, ⟨5, 5, 54, -16, 1⟩, ⟨5, 5, 47, -160, 1⟩, ⟨5, 5, 31, -336, 1⟩, ⟨5, 5, 0, 64, 1⟩]
private def t7Blk_9 : List Terw7Entry := [⟨0, 0, 44, 104976, 1⟩, ⟨0, 0, 23, -419904, 1⟩, ⟨0, 0, 45, 314928, 1⟩, ⟨0, 0, 24, 419904, 1⟩, ⟨0, 1, 41, 104976, -1⟩, ⟨0, 1, 19, -419904, -1⟩, ⟨0, 1, 44, 314928, -1⟩, ⟨0, 1, 21, 419904, -1⟩, ⟨0, 2, 37, 34992, 1⟩, ⟨0, 2, 13, -139968, 1⟩, ⟨0, 2, 41, 104976, 1⟩, ⟨0, 2, 17, 139968, 1⟩, ⟨0, 3, 32, 3888, -1⟩, ⟨0, 3, 5, -15552, -1⟩, ⟨0, 3, 37, 11664, -1⟩, ⟨0, 3, 11, 15552, -1⟩, ⟨1, 0, 41, 104976, -1⟩, ⟨1, 0, 19, -419904, -1⟩, ⟨1, 0, 44, 314928, -1⟩, ⟨1, 0, 21, 419904, -1⟩, ⟨1, 1, 38, 69984, 1⟩, ⟨1, 1, 14, -279936, 1⟩, ⟨1, 1, 42, 104976, 1⟩, ⟨1, 1, 18, 139968, 1⟩, ⟨1, 1, 53, 34992, 1⟩, ⟨1, 1, 43, 104976, 1⟩, ⟨1, 1, 20, 139968, 1⟩, ⟨1, 2, 33, 11664, -1⟩, ⟨1, 2, 7, -46656, -1⟩, ⟨1, 2, 39, -34992, -1⟩, ⟨1, 2, 13, -46656, -1⟩, ⟨1, 2, 52, 23328, -1⟩, ⟨1, 2, 41, 69984, -1⟩, ⟨1, 2, 16, 93312, -1⟩, ⟨1, 3, 34, -11664, 1⟩, ⟨1, 3, 6, -15552, 1⟩, ⟨1, 3, 50, 3888, 1⟩, ⟨1, 3, 38, 11664, 1⟩, ⟨1, 3, 10, 15552, 1⟩, ⟨2, 0, 37, 34992, 1⟩, ⟨2, 0, 13, -139968, 1⟩, ⟨2, 0, 41, 104976, 1⟩, ⟨2, 0, 17, 139968, 1⟩, ⟨2, 1, 33, 11664, -1⟩, ⟨2, 1, 7, -46656, -1⟩, ⟨2, 1, 39, -34992, -1⟩, ⟨2, 1, 13, -46656, -1⟩, ⟨2, 1, 52, 23328, -1⟩, ⟨2, 1, 41, 69984, -1⟩, ⟨2, 1, 16, 93312, -1⟩, ⟨2, 2, 35, -23328, 1⟩, ⟨2, 2, 7, -31104, 1⟩, ⟨2, 2, 51, 3888, 1⟩, ⟨2, 2, 39, 11664, 1⟩, ⟨2, 2, 12, 15552, 1⟩, ⟨2, 2, 52, -3888, 1⟩, ⟨2, 2, 40, -3888, 1⟩, ⟨2, 2, 15, 15552, 1⟩, ⟨2, 3, 48, -1296, -1⟩, ⟨2, 3, 35, -3888, -1⟩, ⟨2, 3, 5, -5184, -1⟩, ⟨2, 3, 51, -1296, -1⟩, ⟨2, 3, 37, -1296, -1⟩, ⟨2, 3, 9, 5184, -1⟩, ⟨3, 0, 32, 3888, -1⟩, ⟨3, 0, 5, -15552, -1⟩, ⟨3, 0, 37, 11664, -1⟩, ⟨3, 0, 11, 15552, -1⟩, ⟨3, 1, 34, -11664, 1⟩, ⟨3, 1, 6, -15552, 1⟩, ⟨3, 1, 50, 3888, 1⟩, ⟨3, 1, 38, 11664, 1⟩, ⟨3, 1, 10, 15552, 1⟩, ⟨3, 2, 48, -1296, -1⟩, ⟨3, 2, 35, -3888, -1⟩, ⟨3, 2, 5, -5184, -1⟩, ⟨3, 2, 51, -1296, -1⟩, ⟨3, 2, 37, -1296, -1⟩, ⟨3, 2, 9, 5184, -1⟩, ⟨3, 3, 49, 144, 1⟩, ⟨3, 3, 34, 144, 1⟩, ⟨3, 3, 4, -576, 1⟩, ⟨3, 3, 55, -144, 1⟩, ⟨3, 3, 50, -864, 1⟩, ⟨3, 3, 36, -1296, 1⟩, ⟨3, 3, 8, 576, 1⟩]
private def t7Blk_10 : List Terw7Entry := [⟨0, 0, 38, -11664, 1⟩, ⟨0, 0, 14, 46656, 1⟩, ⟨0, 0, 42, -69984, 1⟩, ⟨0, 0, 18, -93312, 1⟩, ⟨0, 0, 53, 11664, 1⟩, ⟨0, 0, 43, 34992, 1⟩, ⟨0, 0, 20, 46656, 1⟩, ⟨0, 1, 33, -3888, -1⟩, ⟨0, 1, 7, 15552, -1⟩, ⟨0, 1, 39, -23328, -1⟩, ⟨0, 1, 13, -31104, -1⟩, ⟨0, 1, 52, 3888, -1⟩, ⟨0, 1, 41, 11664, -1⟩, ⟨0, 1, 16, 15552, -1⟩, ⟨1, 0, 33, -3888, -1⟩, ⟨1, 0, 7, 15552, -1⟩, ⟨1, 0, 39, -23328, -1⟩, ⟨1, 0, 13, -31104, -1⟩, ⟨1, 0, 52, 3888, -1⟩, ⟨1, 0, 41, 11664, -1⟩, ⟨1, 0, 16, 15552, -1⟩, ⟨1, 1, 35, 3888, 1⟩, ⟨1, 1, 7, 5184, 1⟩, ⟨1, 1, 51, -2592, 1⟩, ⟨1, 1, 39, -7776, 1⟩, ⟨1, 1, 12, -10368, 1⟩, ⟨1, 1, 52, -1296, 1⟩, ⟨1, 1, 40, -1296, 1⟩, ⟨1, 1, 15, 5184, 1⟩]
private def t7Blk_11 : List Terw7Entry := [⟨0, 0, 45, -314928, 1⟩, ⟨0, 0, 24, 419904, 1⟩, ⟨0, 1, 44, -419904, -1⟩, ⟨0, 1, 21, 559872, -1⟩, ⟨0, 2, 41, -209952, 1⟩, ⟨0, 2, 17, 279936, 1⟩, ⟨0, 3, 37, -46656, -1⟩, ⟨0, 3, 11, 62208, -1⟩, ⟨0, 4, 32, -3888, 1⟩, ⟨0, 4, 3, 5184, 1⟩, ⟨1, 0, 44, -419904, -1⟩, ⟨1, 0, 21, 559872, -1⟩, ⟨1, 1, 42, -419904, 1⟩, ⟨1, 1, 18, 559872, 1⟩, ⟨1, 1, 53, -23328, 1⟩, ⟨1, 1, 43, 139968, 1⟩, ⟨1, 1, 20, 186624, 1⟩, ⟨1, 2, 39, -139968, -1⟩, ⟨1, 2, 13, 186624, -1⟩, ⟨1, 2, 52, -23328, -1⟩, ⟨1, 2, 41, 139968, -1⟩, ⟨1, 2, 16, 186624, -1⟩, ⟨1, 3, 34, -15552, 1⟩, ⟨1, 3, 6, 20736, 1⟩, ⟨1, 3, 50, -7776, 1⟩, ⟨1, 3, 38, 46656, 1⟩, ⟨1, 3, 10, 62208, 1⟩, ⟨1, 4, 47, -864, -1⟩, ⟨1, 4, 33, 5184, -1⟩, ⟨1, 4, 3, 6912, -1⟩, ⟨2, 0, 41, -209952, 1⟩, ⟨2, 0, 17, 279936, 1⟩, ⟨2, 1, 39, -139968, -1⟩, ⟨2, 1, 13, 186624, -1⟩, ⟨2, 1, 52, -23328, -1⟩, ⟨2, 1, 41, 139968, -1⟩, ⟨2, 1, 16, 186624, -1⟩, ⟨2, 2, 35, -23328, 1⟩, ⟨2, 2, 7, 31104, 1⟩, ⟨2, 2, 51, -15552, 1⟩, ⟨2, 2, 39, 93312, 1⟩, ⟨2, 2, 12, 124416, 1⟩, ⟨2, 2, 52, 15552, 1⟩, ⟨2, 2, 40, 38880, 1⟩, ⟨2, 2, 15, 31104, 1⟩, ⟨2, 3, 48, -2592, -1⟩, ⟨2, 3, 35, 15552, -1⟩, ⟨2, 3, 5, 20736, -1⟩, ⟨2, 3, 51, 10368, -1⟩, ⟨2, 3, 37, 25920, -1⟩, ⟨2, 3, 9, 20736, -1⟩, ⟨2, 4, 48, 1728, 1⟩, ⟨2, 4, 33, 4320, 1⟩, ⟨2, 4, 2, 3456, 1⟩, ⟨3, 0, 37, -46656, -1⟩, ⟨3, 0, 11, 62208, -1⟩, ⟨3, 1, 34, -15552, 1⟩, ⟨3, 1, 6, 20736, 1⟩, ⟨3, 1, 50, -7776, 1⟩, ⟨3, 1, 38, 46656, 1⟩, ⟨3, 1, 10, 62208, 1⟩, ⟨3, 2, 48, -2592, -1⟩, ⟨3, 2, 35, 15552, -1⟩, ⟨3, 2, 5, 20736, -1⟩, ⟨3, 2, 51, 10368, -1⟩, ⟨3, 2, 37, 25920, -1⟩, ⟨3, 2, 9, 20736, -1⟩, ⟨3, 3, 49, 3456, 1⟩, ⟨3, 3, 34, 8640, 1⟩, ⟨3, 3, 4, 6912, 1⟩, ⟨3, 3, 55, 288, 1⟩, ⟨3, 3, 50, 864, 1⟩, ⟨3, 3, 36, 1728, 1⟩, ⟨3, 3, 8, 2304, 1⟩, ⟨3, 4, 54, 96, -1⟩, ⟨3, 4, 48, 288, -1⟩, ⟨3, 4, 32, 576, -1⟩, ⟨3, 4, 1, 768, -1⟩, ⟨4, 0, 32, -3888, 1⟩, ⟨4, 0, 3, 5184, 1⟩, ⟨4, 1, 47, -864, -1⟩, ⟨4, 1, 33, 5184, -1⟩, ⟨4, 1, 3, 6912, -1⟩, ⟨4, 2, 48, 1728, 1⟩, ⟨4, 2, 33, 4320, 1⟩, ⟨4, 2, 2, 3456, 1⟩, ⟨4, 3, 54, 96, -1⟩, ⟨4, 3, 48, 288, -1⟩, ⟨4, 3, 32, 576, -1⟩, ⟨4, 3, 1, 768, -1⟩, ⟨4, 4, 54, -16, 1⟩, ⟨4, 4, 47, -64, 1⟩, ⟨4, 4, 31, -48, 1⟩, ⟨4, 4, 0, 64, 1⟩]
private def t7Blk_12 : List Terw7Entry := [⟨0, 0, 42, 34992, 1⟩, ⟨0, 0, 18, -46656, 1⟩, ⟨0, 0, 53, -5832, 1⟩, ⟨0, 0, 43, 34992, 1⟩, ⟨0, 0, 20, 46656, 1⟩, ⟨0, 1, 39, 23328, -1⟩, ⟨0, 1, 13, -31104, -1⟩, ⟨0, 1, 52, -3888, -1⟩, ⟨0, 1, 41, 23328, -1⟩, ⟨0, 1, 16, 31104, -1⟩, ⟨0, 2, 34, 3888, 1⟩, ⟨0, 2, 6, -5184, 1⟩, ⟨0, 2, 50, -648, 1⟩, ⟨0, 2, 38, 3888, 1⟩, ⟨0, 2, 10, 5184, 1⟩, ⟨1, 0, 39, 23328, -1⟩, ⟨1, 0, 13, -31104, -1⟩, ⟨1, 0, 52, -3888, -1⟩, ⟨1, 0, 41, 23328, -1⟩, ⟨1, 0, 16, 31104, -1⟩, ⟨1, 1, 35, 7776, 1⟩, ⟨1, 1, 7, -10368, 1⟩, ⟨1, 1, 52, 5184, 1⟩, ⟨1, 1, 40, 12960, 1⟩, ⟨1, 1, 15, 10368, 1⟩, ⟨1, 2, 48, 432, -1⟩, ⟨1, 2, 35, -2592, -1⟩, ⟨1, 2, 5, -3456, -1⟩, ⟨1, 2, 51, 1728, -1⟩, ⟨1, 2, 37, 4320, -1⟩, ⟨1, 2, 9, 3456, -1⟩, ⟨2, 0, 34, 3888, 1⟩, ⟨2, 0, 6, -5184, 1⟩, ⟨2, 0, 50, -648, 1⟩, ⟨2, 0, 38, 3888, 1⟩, ⟨2, 0, 10, 5184, 1⟩, ⟨2, 1, 48, 432, -1⟩, ⟨2, 1, 35, -2592, -1⟩, ⟨2, 1, 5, -3456, -1⟩, ⟨2, 1, 51, 1728, -1⟩, ⟨2, 1, 37, 4320, -1⟩, ⟨2, 1, 9, 3456, -1⟩, ⟨2, 2, 49, -288, 1⟩, ⟨2, 2, 34, -720, 1⟩, ⟨2, 2, 4, -576, 1⟩, ⟨2, 2, 55, 72, 1⟩, ⟨2, 2, 50, 216, 1⟩, ⟨2, 2, 36, 432, 1⟩, ⟨2, 2, 8, 576, 1⟩]
private def t7Blk_13 : List Terw7Entry := [⟨0, 0, 35, -3888, 1⟩, ⟨0, 0, 7, 5184, 1⟩, ⟨0, 0, 51, 1296, 1⟩, ⟨0, 0, 39, -7776, 1⟩, ⟨0, 0, 12, -10368, 1⟩, ⟨0, 0, 52, 2592, 1⟩, ⟨0, 0, 40, 6480, 1⟩, ⟨0, 0, 15, 5184, 1⟩]
private def t7Blk_14 : List Terw7Entry := [⟨0, 0, 53, 2916, 1⟩, ⟨0, 0, 43, -69984, 1⟩, ⟨0, 0, 20, 46656, 1⟩, ⟨0, 1, 52, 2916, -1⟩, ⟨0, 1, 41, -69984, -1⟩, ⟨0, 1, 16, 46656, -1⟩, ⟨0, 2, 50, 972, 1⟩, ⟨0, 2, 38, -23328, 1⟩, ⟨0, 2, 10, 15552, 1⟩, ⟨0, 3, 47, 108, -1⟩, ⟨0, 3, 33, -2592, -1⟩, ⟨0, 3, 3, 1728, -1⟩, ⟨1, 0, 52, 2916, -1⟩, ⟨1, 0, 41, -69984, -1⟩, ⟨1, 0, 16, 46656, -1⟩, ⟨1, 1, 51, 1944, 1⟩, ⟨1, 1, 39, -46656, 1⟩, ⟨1, 1, 12, 31104, 1⟩, ⟨1, 1, 52, -6804, 1⟩, ⟨1, 1, 40, 7776, 1⟩, ⟨1, 1, 15, 15552, 1⟩, ⟨1, 2, 48, 324, -1⟩, ⟨1, 2, 35, -7776, -1⟩, ⟨1, 2, 5, 5184, -1⟩, ⟨1, 2, 51, -4536, -1⟩, ⟨1, 2, 37, 5184, -1⟩, ⟨1, 2, 9, 10368, -1⟩, ⟨1, 3, 48, -756, 1⟩, ⟨1, 3, 33, 864, 1⟩, ⟨1, 3, 2, 1728, 1⟩, ⟨2, 0, 50, 972, 1⟩, ⟨2, 0, 38, -23328, 1⟩, ⟨2, 0, 10, 15552, 1⟩, ⟨2, 1, 48, 324, -1⟩, ⟨2, 1, 35, -7776, -1⟩, ⟨2, 1, 5, 5184, -1⟩, ⟨2, 1, 51, -4536, -1⟩, ⟨2, 1, 37, 5184, -1⟩, ⟨2, 1, 9, 10368, -1⟩, ⟨2, 2, 49, -1512, 1⟩, ⟨2, 2, 34, 1728, 1⟩, ⟨2, 2, 4, 3456, 1⟩, ⟨2, 2, 55, -108, 1⟩, ⟨2, 2, 50, 972, 1⟩, ⟨2, 2, 36, 2592, 1⟩, ⟨2, 2, 8, 1728, 1⟩, ⟨2, 3, 54, -36, -1⟩, ⟨2, 3, 48, 324, -1⟩, ⟨2, 3, 32, 864, -1⟩, ⟨2, 3, 1, 576, -1⟩, ⟨3, 0, 47, 108, -1⟩, ⟨3, 0, 33, -2592, -1⟩, ⟨3, 0, 3, 1728, -1⟩, ⟨3, 1, 48, -756, 1⟩, ⟨3, 1, 33, 864, 1⟩, ⟨3, 1, 2, 1728, 1⟩, ⟨3, 2, 54, -36, -1⟩, ⟨3, 2, 48, 324, -1⟩, ⟨3, 2, 32, 864, -1⟩, ⟨3, 2, 1, 576, -1⟩, ⟨3, 3, 54, 20, 1⟩, ⟨3, 3, 47, 68, 1⟩, ⟨3, 3, 31, 96, 1⟩, ⟨3, 3, 0, 64, 1⟩]
private def t7Blk_15 : List Terw7Entry := [⟨0, 0, 51, -324, 1⟩, ⟨0, 0, 39, 7776, 1⟩, ⟨0, 0, 12, -5184, 1⟩, ⟨0, 0, 52, -2268, 1⟩, ⟨0, 0, 40, 2592, 1⟩, ⟨0, 0, 15, 5184, 1⟩, ⟨0, 1, 48, -108, -1⟩, ⟨0, 1, 35, 2592, -1⟩, ⟨0, 1, 5, -1728, -1⟩, ⟨0, 1, 51, -756, -1⟩, ⟨0, 1, 37, 864, -1⟩, ⟨0, 1, 9, 1728, -1⟩, ⟨1, 0, 48, -108, -1⟩, ⟨1, 0, 35, 2592, -1⟩, ⟨1, 0, 5, -1728, -1⟩, ⟨1, 0, 51, -756, -1⟩, ⟨1, 0, 37, 864, -1⟩, ⟨1, 0, 9, 1728, -1⟩, ⟨1, 1, 49, 252, 1⟩, ⟨1, 1, 34, -288, 1⟩, ⟨1, 1, 4, -576, 1⟩, ⟨1, 1, 55, -36, 1⟩, ⟨1, 1, 50, 324, 1⟩, ⟨1, 1, 36, 864, 1⟩, ⟨1, 1, 8, 576, 1⟩]
private def t7Blk_16 : List Terw7Entry := [⟨0, 0, 52, 1620, 1⟩, ⟨0, 0, 40, -12960, 1⟩, ⟨0, 0, 15, 5184, 1⟩, ⟨0, 1, 51, 1080, -1⟩, ⟨0, 1, 37, -8640, -1⟩, ⟨0, 1, 9, 3456, -1⟩, ⟨0, 2, 48, 180, 1⟩, ⟨0, 2, 33, -1440, 1⟩, ⟨0, 2, 2, 576, 1⟩, ⟨1, 0, 51, 1080, -1⟩, ⟨1, 0, 37, -8640, -1⟩, ⟨1, 0, 9, 3456, -1⟩, ⟨1, 1, 49, 360, 1⟩, ⟨1, 1, 34, -2880, 1⟩, ⟨1, 1, 4, 1152, 1⟩, ⟨1, 1, 55, 36, 1⟩, ⟨1, 1, 50, -1080, 1⟩, ⟨1, 1, 8, 1152, 1⟩, ⟨1, 2, 54, 12, -1⟩, ⟨1, 2, 48, -360, -1⟩, ⟨1, 2, 1, 384, -1⟩, ⟨2, 0, 48, 180, 1⟩, ⟨2, 0, 33, -1440, 1⟩, ⟨2, 0, 2, 576, 1⟩, ⟨2, 1, 54, 12, -1⟩, ⟨2, 1, 48, -360, -1⟩, ⟨2, 1, 1, 384, -1⟩, ⟨2, 2, 54, -16, 1⟩, ⟨2, 2, 47, 20, 1⟩, ⟨2, 2, 31, 96, 1⟩, ⟨2, 2, 0, 64, 1⟩]
private def t7Blk_17 : List Terw7Entry := [⟨0, 0, 49, -180, 1⟩, ⟨0, 0, 34, 1440, 1⟩, ⟨0, 0, 4, -576, 1⟩, ⟨0, 0, 55, 18, 1⟩, ⟨0, 0, 50, -540, 1⟩, ⟨0, 0, 8, 576, 1⟩]
private def t7Blk_18 : List Terw7Entry := [⟨0, 0, 55, -9, 1⟩, ⟨0, 0, 50, 540, 1⟩, ⟨0, 0, 36, -2160, 1⟩, ⟨0, 0, 8, 576, 1⟩, ⟨0, 1, 54, -3, -1⟩, ⟨0, 1, 48, 180, -1⟩, ⟨0, 1, 32, -720, -1⟩, ⟨0, 1, 1, 192, -1⟩, ⟨1, 0, 54, -3, -1⟩, ⟨1, 0, 48, 180, -1⟩, ⟨1, 0, 32, -720, -1⟩, ⟨1, 0, 1, 192, -1⟩, ⟨1, 1, 54, 11, 1⟩, ⟨1, 1, 47, -100, 1⟩, ⟨1, 1, 31, -48, 1⟩, ⟨1, 1, 0, 64, 1⟩]
private def t7Blk_19 : List Terw7Entry := [⟨0, 0, 54, -7, 1⟩, ⟨0, 0, 47, 140, 1⟩, ⟨0, 0, 31, -336, 1⟩, ⟨0, 0, 0, 64, 1⟩]
def terw7Table : List (List Terw7Entry) := [t7Blk_0, t7Blk_1, t7Blk_2, t7Blk_3, t7Blk_4, t7Blk_5, t7Blk_6, t7Blk_7, t7Blk_8, t7Blk_9, t7Blk_10, t7Blk_11, t7Blk_12, t7Blk_13, t7Blk_14, t7Blk_15, t7Blk_16, t7Blk_17, t7Blk_18, t7Blk_19]

private def t6Blk_0 : List Terw6Entry := [⟨0, 0, 83, 34012224⟩, ⟨0, 1, 80, 68024448⟩, ⟨0, 2, 74, 56687040⟩, ⟨0, 3, 64, 25194240⟩, ⟨0, 4, 49, 6298560⟩, ⟨0, 5, 28, 839808⟩, ⟨0, 6, 0, 46656⟩, ⟨1, 0, 81, 68024448⟩, ⟨1, 1, 75, 113374080⟩, ⟨1, 1, 82, 22674816⟩, ⟨1, 2, 65, 75582720⟩, ⟨1, 2, 77, 37791360⟩, ⟨1, 3, 50, 25194240⟩, ⟨1, 3, 68, 25194240⟩, ⟨1, 4, 29, 4199040⟩, ⟨1, 4, 54, 8398080⟩, ⟨1, 5, 1, 279936⟩, ⟨1, 5, 34, 1399680⟩, ⟨1, 6, 7, 93312⟩, ⟨2, 0, 76, 56687040⟩, ⟨2, 1, 66, 75582720⟩, ⟨2, 1, 78, 37791360⟩, ⟨2, 2, 51, 37791360⟩, ⟨2, 2, 69, 50388480⟩, ⟨2, 2, 118, -6298560⟩, ⟨2, 2, 79, 6298560⟩, ⟨2, 3, 30, 8398080⟩, ⟨2, 3, 55, 25194240⟩, ⟨2, 3, 115, -8398080⟩, ⟨2, 3, 71, 8398080⟩, ⟨2, 4, 2, 699840⟩, ⟨2, 4, 35, 5598720⟩, ⟨2, 4, 109, -4199040⟩, ⟨2, 4, 58, 4199040⟩, ⟨2, 5, 8, 466560⟩, ⟨2, 5, 99, -933120⟩, ⟨2, 5, 39, 933120⟩, ⟨2, 6, 84, -77760⟩, ⟨2, 6, 13, 77760⟩, ⟨3, 0, 67, 25194240⟩, ⟨3, 1, 52, 25194240⟩, ⟨3, 1, 70, 25194240⟩, ⟨3, 2, 31, 8398080⟩, ⟨3, 2, 56, 25194240⟩, ⟨3, 2, 116, -8398080⟩, ⟨3, 2, 72, 8398080⟩, ⟨3, 3, 3, 933120⟩, ⟨3, 3, 36, 8398080⟩, ⟨3, 3, 110, -8398080⟩, ⟨3, 3, 59, 8398080⟩, ⟨3, 3, 117, -2799360⟩, ⟨3, 3, 73, 933120⟩, ⟨3, 4, 9, 933120⟩, ⟨3, 4, 100, -2799360⟩, ⟨3, 4, 40, 2799360⟩, ⟨3, 4, 112, -2799360⟩, ⟨3, 4, 61, 933120⟩, ⟨3, 5, 85, -311040⟩, ⟨3, 5, 14, 311040⟩, ⟨3, 5, 103, -933120⟩, ⟨3, 5, 43, 311040⟩, ⟨3, 6, 89, -103680⟩, ⟨3, 6, 18, 34560⟩, ⟨4, 0, 53, 6298560⟩, ⟨4, 1, 32, 4199040⟩, ⟨4, 1, 57, 8398080⟩, ⟨4, 2, 4, 699840⟩, ⟨4, 2, 37, 5598720⟩, ⟨4, 2, 111, -4199040⟩, ⟨4, 2, 60, 4199040⟩, ⟨4, 3, 10, 933120⟩, ⟨4, 3, 101, -2799360⟩, ⟨4, 3, 41, 2799360⟩, ⟨4, 3, 113, -2799360⟩, ⟨4, 3, 62, 933120⟩, ⟨4, 4, 86, -466560⟩, ⟨4, 4, 15, 466560⟩, ⟨4, 4, 104, -1866240⟩, ⟨4, 4, 44, 622080⟩, ⟨4, 4, 128, 77760⟩, ⟨4, 4, 114, -466560⟩, ⟨4, 4, 63, 77760⟩, ⟨4, 5, 90, -311040⟩, ⟨4, 5, 19, 103680⟩, ⟨4, 5, 125, 51840⟩, ⟨4, 5, 106, -311040⟩, ⟨4, 5, 46, 51840⟩, ⟨4, 6, 119, 8640⟩, ⟨4, 6, 93, -51840⟩, ⟨4, 6, 22, 8640⟩, ⟨5, 0, 33, 839808⟩, ⟨5, 1, 5, 279936⟩, ⟨5, 1, 38, 1399680⟩, ⟨5, 2, 11, 466560⟩, ⟨5, 2, 102, -933120⟩, ⟨5, 2, 42, 933120⟩, ⟨5, 3, 87, -311040⟩, ⟨5, 3, 16, 311040⟩, ⟨5, 3, 105, -933120⟩, ⟨5, 3, 45, 311040⟩, ⟨5, 4, 91, -311040⟩, ⟨5, 4, 20, 103680⟩, ⟨5, 4, 126, 51840⟩, ⟨5, 4, 107, -311040⟩, ⟨5, 4, 47, 51840⟩, ⟨5, 5, 120, 17280⟩, ⟨5, 5, 94, -103680⟩, ⟨5, 5, 23, 17280⟩, ⟨5, 5, 127, 17280⟩, ⟨5, 5, 108, -34560⟩, ⟨5, 5, 48, 3456⟩, ⟨5, 6, 122, 5760⟩, ⟨5, 6, 96, -11520⟩, ⟨5, 6, 25, 1152⟩, ⟨6, 0, 6, 46656⟩, ⟨6, 1, 12, 93312⟩, ⟨6, 2, 88, -77760⟩, ⟨6, 2, 17, 77760⟩, ⟨6, 3, 92, -103680⟩, ⟨6, 3, 21, 34560⟩, ⟨6, 4, 121, 8640⟩, ⟨6, 4, 95, -51840⟩, ⟨6, 4, 24, 8640⟩, ⟨6, 5, 123, 5760⟩, ⟨6, 5, 97, -11520⟩, ⟨6, 5, 26, 1152⟩, ⟨6, 6, 129, -64⟩, ⟨6, 6, 124, 960⟩, ⟨6, 6, 98, -960⟩, ⟨6, 6, 27, 64⟩]
private def t6Blk_1 : List Terw6Entry := [⟨0, 0, 75, -3779136⟩, ⟨0, 0, 82, 3779136⟩, ⟨0, 1, 65, -5038848⟩, ⟨0, 1, 77, 5038848⟩, ⟨0, 2, 50, -2519424⟩, ⟨0, 2, 68, 2519424⟩, ⟨0, 3, 29, -559872⟩, ⟨0, 3, 54, 559872⟩, ⟨0, 4, 1, -46656⟩, ⟨0, 4, 34, 46656⟩, ⟨1, 0, 66, -5038848⟩, ⟨1, 0, 78, 5038848⟩, ⟨1, 1, 51, -5038848⟩, ⟨1, 1, 69, 3359232⟩, ⟨1, 1, 118, -1679616⟩, ⟨1, 1, 79, 1679616⟩, ⟨1, 2, 30, -1679616⟩, ⟨1, 2, 115, -1679616⟩, ⟨1, 2, 71, 1679616⟩, ⟨1, 3, 2, -186624⟩, ⟨1, 3, 35, -373248⟩, ⟨1, 3, 109, -559872⟩, ⟨1, 3, 58, 559872⟩, ⟨1, 4, 8, -62208⟩, ⟨1, 4, 99, -62208⟩, ⟨1, 4, 39, 62208⟩, ⟨2, 0, 52, -2519424⟩, ⟨2, 0, 70, 2519424⟩, ⟨2, 1, 31, -1679616⟩, ⟨2, 1, 116, -1679616⟩, ⟨2, 1, 72, 1679616⟩, ⟨2, 2, 3, -279936⟩, ⟨2, 2, 36, -839808⟩, ⟨2, 2, 110, -839808⟩, ⟨2, 2, 59, 839808⟩, ⟨2, 2, 117, -839808⟩, ⟨2, 2, 73, 279936⟩, ⟨2, 3, 9, -186624⟩, ⟨2, 3, 112, -559872⟩, ⟨2, 3, 61, 186624⟩, ⟨2, 4, 85, 31104⟩, ⟨2, 4, 14, -31104⟩, ⟨2, 4, 103, -93312⟩, ⟨2, 4, 43, 31104⟩, ⟨3, 0, 32, -559872⟩, ⟨3, 0, 57, 559872⟩, ⟨3, 1, 4, -186624⟩, ⟨3, 1, 37, -373248⟩, ⟨3, 1, 111, -559872⟩, ⟨3, 1, 60, 559872⟩, ⟨3, 2, 10, -186624⟩, ⟨3, 2, 113, -559872⟩, ⟨3, 2, 62, 186624⟩, ⟨3, 3, 86, 62208⟩, ⟨3, 3, 15, -62208⟩, ⟨3, 3, 104, -124416⟩, ⟨3, 3, 44, 41472⟩, ⟨3, 3, 128, 20736⟩, ⟨3, 3, 114, -124416⟩, ⟨3, 3, 63, 20736⟩, ⟨3, 4, 90, 20736⟩, ⟨3, 4, 19, -6912⟩, ⟨3, 4, 125, 6912⟩, ⟨3, 4, 106, -41472⟩, ⟨3, 4, 46, 6912⟩, ⟨4, 0, 5, -46656⟩, ⟨4, 0, 38, 46656⟩, ⟨4, 1, 11, -62208⟩, ⟨4, 1, 102, -62208⟩, ⟨4, 1, 42, 62208⟩, ⟨4, 2, 87, 31104⟩, ⟨4, 2, 16, -31104⟩, ⟨4, 2, 105, -93312⟩, ⟨4, 2, 45, 31104⟩, ⟨4, 3, 91, 20736⟩, ⟨4, 3, 20, -6912⟩, ⟨4, 3, 126, 6912⟩, ⟨4, 3, 107, -41472⟩, ⟨4, 3, 47, 6912⟩, ⟨4, 4, 120, -576⟩, ⟨4, 4, 94, 3456⟩, ⟨4, 4, 23, -576⟩, ⟨4, 4, 127, 2880⟩, ⟨4, 4, 108, -5760⟩, ⟨4, 4, 48, 576⟩]
private def t6Blk_2 : List Terw6Entry := [⟨0, 0, 51, 419904⟩, ⟨0, 0, 69, -839808⟩, ⟨0, 0, 118, -419904⟩, ⟨0, 0, 79, 419904⟩, ⟨0, 1, 30, 279936⟩, ⟨0, 1, 55, -559872⟩, ⟨0, 1, 115, -279936⟩, ⟨0, 1, 71, 279936⟩, ⟨0, 2, 2, 46656⟩, ⟨0, 2, 35, -93312⟩, ⟨0, 2, 109, -46656⟩, ⟨0, 2, 58, 46656⟩, ⟨1, 0, 31, 279936⟩, ⟨1, 0, 56, -559872⟩, ⟨1, 0, 116, -279936⟩, ⟨1, 0, 72, 279936⟩, ⟨1, 1, 3, 93312⟩, ⟨1, 1, 36, -93312⟩, ⟨1, 1, 110, 93312⟩, ⟨1, 1, 59, -93312⟩, ⟨1, 1, 117, -279936⟩, ⟨1, 1, 73, 93312⟩, ⟨1, 2, 9, 31104⟩, ⟨1, 2, 100, 62208⟩, ⟨1, 2, 40, -62208⟩, ⟨1, 2, 112, -93312⟩, ⟨1, 2, 61, 31104⟩, ⟨2, 0, 4, 46656⟩, ⟨2, 0, 37, -93312⟩, ⟨2, 0, 111, -46656⟩, ⟨2, 0, 60, 46656⟩, ⟨2, 1, 10, 31104⟩, ⟨2, 1, 101, 62208⟩, ⟨2, 1, 41, -62208⟩, ⟨2, 1, 113, -93312⟩, ⟨2, 1, 62, 31104⟩, ⟨2, 2, 86, -5184⟩, ⟨2, 2, 15, 5184⟩, ⟨2, 2, 104, 31104⟩, ⟨2, 2, 44, -10368⟩, ⟨2, 2, 128, 5184⟩, ⟨2, 2, 114, -31104⟩, ⟨2, 2, 63, 5184⟩]
private def t6Blk_3 : List Terw6Entry := [⟨0, 0, 3, -46656⟩, ⟨0, 0, 36, 139968⟩, ⟨0, 0, 110, 139968⟩, ⟨0, 0, 59, -139968⟩, ⟨0, 0, 117, -139968⟩, ⟨0, 0, 73, 46656⟩]
private def t6Blk_4 : List Terw6Entry := [⟨0, 0, 82, 3779136⟩, ⟨0, 1, 77, 6298560⟩, ⟨0, 2, 68, 4199040⟩, ⟨0, 3, 54, 1399680⟩, ⟨0, 4, 34, 233280⟩, ⟨0, 5, 7, 15552⟩, ⟨1, 0, 78, 6298560⟩, ⟨1, 1, 69, 8398080⟩, ⟨1, 1, 118, 1049760⟩, ⟨1, 1, 79, 2099520⟩, ⟨1, 2, 55, 4199040⟩, ⟨1, 2, 115, 1399680⟩, ⟨1, 2, 71, 2799360⟩, ⟨1, 3, 35, 933120⟩, ⟨1, 3, 109, 699840⟩, ⟨1, 3, 58, 1399680⟩, ⟨1, 4, 8, 77760⟩, ⟨1, 4, 99, 155520⟩, ⟨1, 4, 39, 311040⟩, ⟨1, 5, 84, 12960⟩, ⟨1, 5, 13, 25920⟩, ⟨2, 0, 70, 4199040⟩, ⟨2, 1, 56, 4199040⟩, ⟨2, 1, 116, 1399680⟩, ⟨2, 1, 72, 2799360⟩, ⟨2, 2, 36, 1399680⟩, ⟨2, 2, 110, 1399680⟩, ⟨2, 2, 59, 2799360⟩, ⟨2, 2, 73, 466560⟩, ⟨2, 3, 9, 155520⟩, ⟨2, 3, 100, 466560⟩, ⟨2, 3, 40, 933120⟩, ⟨2, 3, 61, 466560⟩, ⟨2, 4, 85, 51840⟩, ⟨2, 4, 14, 103680⟩, ⟨2, 4, 43, 155520⟩, ⟨2, 5, 18, 17280⟩, ⟨3, 0, 57, 1399680⟩, ⟨3, 1, 37, 933120⟩, ⟨3, 1, 111, 699840⟩, ⟨3, 1, 60, 1399680⟩, ⟨3, 2, 10, 155520⟩, ⟨3, 2, 101, 466560⟩, ⟨3, 2, 41, 933120⟩, ⟨3, 2, 62, 466560⟩, ⟨3, 3, 86, 77760⟩, ⟨3, 3, 15, 155520⟩, ⟨3, 3, 44, 311040⟩, ⟨3, 3, 128, -25920⟩, ⟨3, 3, 114, -77760⟩, ⟨3, 3, 63, 51840⟩, ⟨3, 4, 19, 51840⟩, ⟨3, 4, 125, -17280⟩, ⟨3, 4, 106, -51840⟩, ⟨3, 4, 46, 34560⟩, ⟨3, 5, 119, -2880⟩, ⟨3, 5, 93, -8640⟩, ⟨3, 5, 22, 5760⟩, ⟨4, 0, 38, 233280⟩, ⟨4, 1, 11, 77760⟩, ⟨4, 1, 102, 155520⟩, ⟨4, 1, 42, 311040⟩, ⟨4, 2, 87, 51840⟩, ⟨4, 2, 16, 103680⟩, ⟨4, 2, 45, 155520⟩, ⟨4, 3, 20, 51840⟩, ⟨4, 3, 126, -17280⟩, ⟨4, 3, 107, -51840⟩, ⟨4, 3, 47, 34560⟩, ⟨4, 4, 120, -5760⟩, ⟨4, 4, 94, -17280⟩, ⟨4, 4, 23, 11520⟩, ⟨4, 4, 127, -2880⟩, ⟨4, 4, 108, -11520⟩, ⟨4, 4, 48, 2880⟩, ⟨4, 5, 122, -960⟩, ⟨4, 5, 96, -3840⟩, ⟨4, 5, 25, 960⟩, ⟨5, 0, 12, 15552⟩, ⟨5, 1, 88, 12960⟩, ⟨5, 1, 17, 25920⟩, ⟨5, 2, 21, 17280⟩, ⟨5, 3, 121, -2880⟩, ⟨5, 3, 95, -8640⟩, ⟨5, 3, 24, 5760⟩, ⟨5, 4, 123, -960⟩, ⟨5, 4, 97, -3840⟩, ⟨5, 4, 26, 960⟩, ⟨5, 5, 129, 32⟩, ⟨5, 5, 98, -480⟩, ⟨5, 5, 27, 64⟩]
private def t6Blk_5 : List Terw6Entry := [⟨0, 0, 69, -419904⟩, ⟨0, 0, 118, 209952⟩, ⟨0, 0, 79, 419904⟩, ⟨0, 1, 55, -419904⟩, ⟨0, 1, 115, 209952⟩, ⟨0, 1, 71, 419904⟩, ⟨0, 2, 35, -139968⟩, ⟨0, 2, 109, 69984⟩, ⟨0, 2, 58, 139968⟩, ⟨0, 3, 8, -15552⟩, ⟨0, 3, 99, 7776⟩, ⟨0, 3, 39, 15552⟩, ⟨1, 0, 56, -419904⟩, ⟨1, 0, 116, 209952⟩, ⟨1, 0, 72, 419904⟩, ⟨1, 1, 36, -279936⟩, ⟨1, 1, 110, 69984⟩, ⟨1, 1, 59, 139968⟩, ⟨1, 1, 73, 139968⟩, ⟨1, 2, 9, -46656⟩, ⟨1, 2, 100, -23328⟩, ⟨1, 2, 40, -46656⟩, ⟨1, 2, 61, 93312⟩, ⟨1, 3, 85, -7776⟩, ⟨1, 3, 14, -15552⟩, ⟨1, 3, 43, 15552⟩, ⟨2, 0, 37, -139968⟩, ⟨2, 0, 111, 69984⟩, ⟨2, 0, 60, 139968⟩, ⟨2, 1, 10, -46656⟩, ⟨2, 1, 101, -23328⟩, ⟨2, 1, 41, -46656⟩, ⟨2, 1, 62, 93312⟩, ⟨2, 2, 86, -15552⟩, ⟨2, 2, 15, -31104⟩, ⟨2, 2, 44, 15552⟩, ⟨2, 2, 128, -7776⟩, ⟨2, 2, 114, -23328⟩, ⟨2, 2, 63, 15552⟩, ⟨2, 3, 19, -5184⟩, ⟨2, 3, 125, -2592⟩, ⟨2, 3, 106, -7776⟩, ⟨2, 3, 46, 5184⟩, ⟨3, 0, 11, -15552⟩, ⟨3, 0, 102, 7776⟩, ⟨3, 0, 42, 15552⟩, ⟨3, 1, 87, -7776⟩, ⟨3, 1, 16, -15552⟩, ⟨3, 1, 45, 15552⟩, ⟨3, 2, 20, -5184⟩, ⟨3, 2, 126, -2592⟩, ⟨3, 2, 107, -7776⟩, ⟨3, 2, 47, 5184⟩, ⟨3, 3, 120, 288⟩, ⟨3, 3, 94, 864⟩, ⟨3, 3, 23, -576⟩, ⟨3, 3, 127, -576⟩, ⟨3, 3, 108, -2304⟩, ⟨3, 3, 48, 576⟩]
private def t6Blk_6 : List Terw6Entry := [⟨0, 0, 36, 46656⟩, ⟨0, 0, 110, -46656⟩, ⟨0, 0, 59, -93312⟩, ⟨0, 0, 73, 46656⟩, ⟨0, 1, 9, 15552⟩, ⟨0, 1, 100, -15552⟩, ⟨0, 1, 40, -31104⟩, ⟨0, 1, 61, 15552⟩, ⟨1, 0, 10, 15552⟩, ⟨1, 0, 101, -15552⟩, ⟨1, 0, 41, -31104⟩, ⟨1, 0, 62, 15552⟩, ⟨1, 1, 86, 2592⟩, ⟨1, 1, 15, 5184⟩, ⟨1, 1, 44, -10368⟩, ⟨1, 1, 128, -2592⟩, ⟨1, 1, 114, -7776⟩, ⟨1, 1, 63, 5184⟩]
private def t6Blk_7 : List Terw6Entry := [⟨0, 0, 118, -104976⟩, ⟨0, 0, 79, 419904⟩, ⟨0, 1, 115, -139968⟩, ⟨0, 1, 71, 559872⟩, ⟨0, 2, 109, -69984⟩, ⟨0, 2, 58, 279936⟩, ⟨0, 3, 99, -15552⟩, ⟨0, 3, 39, 62208⟩, ⟨0, 4, 84, -1296⟩, ⟨0, 4, 13, 5184⟩, ⟨1, 0, 116, -139968⟩, ⟨1, 0, 72, 559872⟩, ⟨1, 1, 110, -139968⟩, ⟨1, 1, 59, 559872⟩, ⟨1, 1, 117, 139968⟩, ⟨1, 1, 73, 186624⟩, ⟨1, 2, 100, -46656⟩, ⟨1, 2, 40, 186624⟩, ⟨1, 2, 112, 139968⟩, ⟨1, 2, 61, 186624⟩, ⟨1, 3, 85, -5184⟩, ⟨1, 3, 14, 20736⟩, ⟨1, 3, 103, 46656⟩, ⟨1, 3, 43, 62208⟩, ⟨1, 4, 89, 5184⟩, ⟨1, 4, 18, 6912⟩, ⟨2, 0, 111, -69984⟩, ⟨2, 0, 60, 279936⟩, ⟨2, 1, 101, -46656⟩, ⟨2, 1, 41, 186624⟩, ⟨2, 1, 113, 139968⟩, ⟨2, 1, 62, 186624⟩, ⟨2, 2, 86, -7776⟩, ⟨2, 2, 15, 31104⟩, ⟨2, 2, 104, 93312⟩, ⟨2, 2, 44, 124416⟩, ⟨2, 2, 128, 7776⟩, ⟨2, 2, 114, 23328⟩, ⟨2, 2, 63, 31104⟩, ⟨2, 3, 90, 15552⟩, ⟨2, 3, 19, 20736⟩, ⟨2, 3, 125, 5184⟩, ⟨2, 3, 106, 15552⟩, ⟨2, 3, 46, 20736⟩, ⟨2, 4, 119, 864⟩, ⟨2, 4, 93, 2592⟩, ⟨2, 4, 22, 3456⟩, ⟨3, 0, 102, -15552⟩, ⟨3, 0, 42, 62208⟩, ⟨3, 1, 87, -5184⟩, ⟨3, 1, 16, 20736⟩, ⟨3, 1, 105, 46656⟩, ⟨3, 1, 45, 62208⟩, ⟨3, 2, 91, 15552⟩, ⟨3, 2, 20, 20736⟩, ⟨3, 2, 126, 5184⟩, ⟨3, 2, 107, 15552⟩, ⟨3, 2, 47, 20736⟩, ⟨3, 3, 120, 1728⟩, ⟨3, 3, 94, 5184⟩, ⟨3, 3, 23, 6912⟩, ⟨3, 3, 127, -576⟩, ⟨3, 3, 108, -576⟩, ⟨3, 3, 48, 2304⟩, ⟨3, 4, 122, -192⟩, ⟨3, 4, 96, -192⟩, ⟨3, 4, 25, 768⟩, ⟨4, 0, 88, -1296⟩, ⟨4, 0, 17, 5184⟩, ⟨4, 1, 92, 5184⟩, ⟨4, 1, 21, 6912⟩, ⟨4, 2, 121, 864⟩, ⟨4, 2, 95, 2592⟩, ⟨4, 2, 24, 3456⟩, ⟨4, 3, 123, -192⟩, ⟨4, 3, 97, -192⟩, ⟨4, 3, 26, 768⟩, ⟨4, 4, 129, -16⟩, ⟨4, 4, 124, -96⟩, ⟨4, 4, 98, -144⟩, ⟨4, 4, 27, 64⟩]
private def t6Blk_8 : List Terw6Entry := [⟨0, 0, 110, 11664⟩, ⟨0, 0, 59, -46656⟩, ⟨0, 0, 117, 34992⟩, ⟨0, 0, 73, 46656⟩, ⟨0, 1, 100, 7776⟩, ⟨0, 1, 40, -31104⟩, ⟨0, 1, 112, 23328⟩, ⟨0, 1, 61, 31104⟩, ⟨0, 2, 85, 1296⟩, ⟨0, 2, 14, -5184⟩, ⟨0, 2, 103, 3888⟩, ⟨0, 2, 43, 5184⟩, ⟨1, 0, 101, 7776⟩, ⟨1, 0, 41, -31104⟩, ⟨1, 0, 113, 23328⟩, ⟨1, 0, 62, 31104⟩, ⟨1, 1, 86, 2592⟩, ⟨1, 1, 15, -10368⟩, ⟨1, 1, 128, 2592⟩, ⟨1, 1, 114, 7776⟩, ⟨1, 1, 63, 10368⟩, ⟨1, 2, 90, -2592⟩, ⟨1, 2, 19, -3456⟩, ⟨1, 2, 125, 864⟩, ⟨1, 2, 106, 2592⟩, ⟨1, 2, 46, 3456⟩, ⟨2, 0, 87, 1296⟩, ⟨2, 0, 16, -5184⟩, ⟨2, 0, 105, 3888⟩, ⟨2, 0, 45, 5184⟩, ⟨2, 1, 91, -2592⟩, ⟨2, 1, 20, -3456⟩, ⟨2, 1, 126, 864⟩, ⟨2, 1, 107, 2592⟩, ⟨2, 1, 47, 3456⟩, ⟨2, 2, 120, -144⟩, ⟨2, 2, 94, -432⟩, ⟨2, 2, 23, -576⟩, ⟨2, 2, 127, -144⟩, ⟨2, 2, 108, -144⟩, ⟨2, 2, 48, 576⟩]
private def t6Blk_9 : List Terw6Entry := [⟨0, 0, 86, -1296⟩, ⟨0, 0, 15, 5184⟩, ⟨0, 0, 104, -7776⟩, ⟨0, 0, 44, -10368⟩, ⟨0, 0, 128, 1296⟩, ⟨0, 0, 114, 3888⟩, ⟨0, 0, 63, 5184⟩]
private def t6Blk_10 : List Terw6Entry := [⟨0, 0, 117, -34992⟩, ⟨0, 0, 73, 46656⟩, ⟨0, 1, 112, -34992⟩, ⟨0, 1, 61, 46656⟩, ⟨0, 2, 103, -11664⟩, ⟨0, 2, 43, 15552⟩, ⟨0, 3, 89, -1296⟩, ⟨0, 3, 18, 1728⟩, ⟨1, 0, 113, -34992⟩, ⟨1, 0, 62, 46656⟩, ⟨1, 1, 104, -23328⟩, ⟨1, 1, 44, 31104⟩, ⟨1, 1, 128, -1944⟩, ⟨1, 1, 114, 11664⟩, ⟨1, 1, 63, 15552⟩, ⟨1, 2, 90, -3888⟩, ⟨1, 2, 19, 5184⟩, ⟨1, 2, 125, -1296⟩, ⟨1, 2, 106, 7776⟩, ⟨1, 2, 46, 10368⟩, ⟨1, 3, 119, -216⟩, ⟨1, 3, 93, 1296⟩, ⟨1, 3, 22, 1728⟩, ⟨2, 0, 105, -11664⟩, ⟨2, 0, 45, 15552⟩, ⟨2, 1, 91, -3888⟩, ⟨2, 1, 20, 5184⟩, ⟨2, 1, 126, -1296⟩, ⟨2, 1, 107, 7776⟩, ⟨2, 1, 47, 10368⟩, ⟨2, 2, 120, -432⟩, ⟨2, 2, 94, 2592⟩, ⟨2, 2, 23, 3456⟩, ⟨2, 2, 127, 864⟩, ⟨2, 2, 108, 2160⟩, ⟨2, 2, 48, 1728⟩, ⟨2, 3, 122, 288⟩, ⟨2, 3, 96, 720⟩, ⟨2, 3, 25, 576⟩, ⟨3, 0, 92, -1296⟩, ⟨3, 0, 21, 1728⟩, ⟨3, 1, 121, -216⟩, ⟨3, 1, 95, 1296⟩, ⟨3, 1, 24, 1728⟩, ⟨3, 2, 123, 288⟩, ⟨3, 2, 97, 720⟩, ⟨3, 2, 26, 576⟩, ⟨3, 3, 129, 8⟩, ⟨3, 3, 124, 24⟩, ⟨3, 3, 98, 48⟩, ⟨3, 3, 27, 64⟩]
private def t6Blk_11 : List Terw6Entry := [⟨0, 0, 104, 3888⟩, ⟨0, 0, 44, -5184⟩, ⟨0, 0, 128, -648⟩, ⟨0, 0, 114, 3888⟩, ⟨0, 0, 63, 5184⟩, ⟨0, 1, 90, 1296⟩, ⟨0, 1, 19, -1728⟩, ⟨0, 1, 125, -216⟩, ⟨0, 1, 106, 1296⟩, ⟨0, 1, 46, 1728⟩, ⟨1, 0, 91, 1296⟩, ⟨1, 0, 20, -1728⟩, ⟨1, 0, 126, -216⟩, ⟨1, 0, 107, 1296⟩, ⟨1, 0, 47, 1728⟩, ⟨1, 1, 120, 72⟩, ⟨1, 1, 94, -432⟩, ⟨1, 1, 23, -576⟩, ⟨1, 1, 127, 288⟩, ⟨1, 1, 108, 720⟩, ⟨1, 1, 48, 576⟩]
private def t6Blk_12 : List Terw6Entry := [⟨0, 0, 128, 324⟩, ⟨0, 0, 114, -7776⟩, ⟨0, 0, 63, 5184⟩, ⟨0, 1, 125, 216⟩, ⟨0, 1, 106, -5184⟩, ⟨0, 1, 46, 3456⟩, ⟨0, 2, 119, 36⟩, ⟨0, 2, 93, -864⟩, ⟨0, 2, 22, 576⟩, ⟨1, 0, 126, 216⟩, ⟨1, 0, 107, -5184⟩, ⟨1, 0, 47, 3456⟩, ⟨1, 1, 120, 72⟩, ⟨1, 1, 94, -1728⟩, ⟨1, 1, 23, 1152⟩, ⟨1, 1, 127, -504⟩, ⟨1, 1, 108, 576⟩, ⟨1, 1, 48, 1152⟩, ⟨1, 2, 122, -168⟩, ⟨1, 2, 96, 192⟩, ⟨1, 2, 25, 384⟩, ⟨2, 0, 121, 36⟩, ⟨2, 0, 95, -864⟩, ⟨2, 0, 24, 576⟩, ⟨2, 1, 123, -168⟩, ⟨2, 1, 97, 192⟩, ⟨2, 1, 26, 384⟩, ⟨2, 2, 129, -4⟩, ⟨2, 2, 124, 36⟩, ⟨2, 2, 98, 96⟩, ⟨2, 2, 27, 64⟩]
private def t6Blk_13 : List Terw6Entry := [⟨0, 0, 120, -36⟩, ⟨0, 0, 94, 864⟩, ⟨0, 0, 23, -576⟩, ⟨0, 0, 127, -252⟩, ⟨0, 0, 108, 288⟩, ⟨0, 0, 48, 576⟩]
private def t6Blk_14 : List Terw6Entry := [⟨0, 0, 127, 180⟩, ⟨0, 0, 108, -1440⟩, ⟨0, 0, 48, 576⟩, ⟨0, 1, 122, 60⟩, ⟨0, 1, 96, -480⟩, ⟨0, 1, 25, 192⟩, ⟨1, 0, 123, 60⟩, ⟨1, 0, 97, -480⟩, ⟨1, 0, 26, 192⟩, ⟨1, 1, 129, 2⟩, ⟨1, 1, 124, -60⟩, ⟨1, 1, 27, 64⟩]
private def t6Blk_15 : List Terw6Entry := [⟨0, 0, 129, -1⟩, ⟨0, 0, 124, 60⟩, ⟨0, 0, 98, -240⟩, ⟨0, 0, 27, 64⟩]
def terw6Table : List (List Terw6Entry) := [t6Blk_0, t6Blk_1, t6Blk_2, t6Blk_3, t6Blk_4, t6Blk_5, t6Blk_6, t6Blk_7, t6Blk_8, t6Blk_9, t6Blk_10, t6Blk_11, t6Blk_12, t6Blk_13, t6Blk_14, t6Blk_15]

private def t6xyBlk_0 : List Terw6XYEntry := [⟨0, 0, false, 294, 0, 729⟩, ⟨0, 1, false, 292, 1, 4374⟩, ⟨0, 2, false, 288, 2, 10935⟩, ⟨0, 3, false, 282, 3, 14580⟩, ⟨0, 4, false, 273, 4, 10935⟩, ⟨0, 5, false, 261, 5, 4374⟩, ⟨0, 6, false, 245, 6, 729⟩, ⟨1, 0, false, 292, 1, 4374⟩, ⟨1, 1, false, 289, 2, 21870⟩, ⟨1, 1, true, 358, 1, 2916⟩, ⟨1, 1, false, 293, 0, 1458⟩, ⟨1, 2, false, 283, 3, 43740⟩, ⟨1, 2, true, 356, 2, 14580⟩, ⟨1, 2, false, 290, 1, 7290⟩, ⟨1, 3, false, 274, 4, 43740⟩, ⟨1, 3, true, 352, 3, 29160⟩, ⟨1, 3, false, 284, 2, 14580⟩, ⟨1, 4, false, 262, 5, 21870⟩, ⟨1, 4, true, 346, 4, 29160⟩, ⟨1, 4, false, 276, 3, 14580⟩, ⟨1, 5, false, 246, 6, 4374⟩, ⟨1, 5, true, 337, 5, 14580⟩, ⟨1, 5, false, 264, 4, 7290⟩, ⟨1, 6, true, 325, 6, 2916⟩, ⟨1, 6, false, 249, 5, 1458⟩, ⟨2, 0, false, 288, 2, 10935⟩, ⟨2, 1, false, 283, 3, 43740⟩, ⟨2, 1, true, 356, 2, 14580⟩, ⟨2, 1, false, 290, 1, 7290⟩, ⟨2, 2, false, 275, 4, 65610⟩, ⟨2, 2, true, 353, 3, 58320⟩, ⟨2, 2, false, 285, 2, 29160⟩, ⟨2, 2, false, 316, 2, 4860⟩, ⟨2, 2, true, 357, 1, 4860⟩, ⟨2, 2, false, 291, 0, 1215⟩, ⟨2, 3, false, 263, 5, 43740⟩, ⟨2, 3, true, 347, 4, 87480⟩, ⟨2, 3, false, 277, 3, 43740⟩, ⟨2, 3, false, 314, 3, 19440⟩, ⟨2, 3, true, 354, 2, 19440⟩, ⟨2, 3, false, 286, 1, 4860⟩, ⟨2, 4, false, 247, 6, 10935⟩, ⟨2, 4, true, 338, 5, 58320⟩, ⟨2, 4, false, 265, 4, 29160⟩, ⟨2, 4, false, 310, 4, 29160⟩, ⟨2, 4, true, 348, 3, 29160⟩, ⟨2, 4, false, 278, 2, 7290⟩, ⟨2, 5, true, 326, 6, 14580⟩, ⟨2, 5, false, 250, 5, 7290⟩, ⟨2, 5, false, 304, 5, 19440⟩, ⟨2, 5, true, 340, 4, 19440⟩, ⟨2, 5, false, 267, 3, 4860⟩, ⟨2, 6, false, 295, 6, 4860⟩, ⟨2, 6, true, 328, 5, 4860⟩, ⟨2, 6, false, 252, 4, 1215⟩, ⟨3, 0, false, 282, 3, 14580⟩, ⟨3, 1, false, 274, 4, 43740⟩, ⟨3, 1, true, 352, 3, 29160⟩, ⟨3, 1, false, 284, 2, 14580⟩, ⟨3, 2, false, 263, 5, 43740⟩, ⟨3, 2, true, 347, 4, 87480⟩, ⟨3, 2, false, 277, 3, 43740⟩, ⟨3, 2, false, 314, 3, 19440⟩, ⟨3, 2, true, 354, 2, 19440⟩, ⟨3, 2, false, 286, 1, 4860⟩, ⟨3, 3, false, 248, 6, 14580⟩, ⟨3, 3, true, 339, 5, 87480⟩, ⟨3, 3, false, 266, 4, 43740⟩, ⟨3, 3, false, 311, 4, 58320⟩, ⟨3, 3, true, 349, 3, 58320⟩, ⟨3, 3, false, 279, 2, 14580⟩, ⟨3, 3, true, 371, 3, 4320⟩, ⟨3, 3, false, 315, 2, 6480⟩, ⟨3, 3, true, 355, 1, 3240⟩, ⟨3, 3, false, 287, 0, 540⟩, ⟨3, 4, true, 327, 6, 29160⟩, ⟨3, 4, false, 251, 5, 14580⟩, ⟨3, 4, false, 305, 5, 58320⟩, ⟨3, 4, true, 341, 4, 58320⟩, ⟨3, 4, false, 268, 3, 14580⟩, ⟨3, 4, true, 369, 4, 12960⟩, ⟨3, 4, false, 312, 3, 19440⟩, ⟨3, 4, true, 350, 2, 9720⟩, ⟨3, 4, false, 280, 1, 1620⟩, ⟨3, 5, false, 296, 6, 19440⟩, ⟨3, 5, true, 329, 5, 19440⟩, ⟨3, 5, false, 253, 4, 4860⟩, ⟨3, 5, true, 365, 5, 12960⟩, ⟨3, 5, false, 306, 4, 19440⟩, ⟨3, 5, true, 342, 3, 9720⟩, ⟨3, 5, false, 269, 2, 1620⟩, ⟨3, 6, true, 359, 6, 4320⟩, ⟨3, 6, false, 298, 5, 6480⟩, ⟨3, 6, true, 331, 4, 3240⟩, ⟨3, 6, false, 255, 3, 540⟩, ⟨4, 0, false, 273, 4, 10935⟩, ⟨4, 1, false, 262, 5, 21870⟩, ⟨4, 1, true, 346, 4, 29160⟩, ⟨4, 1, false, 276, 3, 14580⟩, ⟨4, 2, false, 247, 6, 10935⟩, ⟨4, 2, true, 338, 5, 58320⟩, ⟨4, 2, false, 265, 4, 29160⟩, ⟨4, 2, false, 310, 4, 29160⟩, ⟨4, 2, true, 348, 3, 29160⟩, ⟨4, 2, false, 278, 2, 7290⟩, ⟨4, 3, true, 327, 6, 29160⟩, ⟨4, 3, false, 251, 5, 14580⟩, ⟨4, 3, false, 305, 5, 58320⟩, ⟨4, 3, true, 341, 4, 58320⟩, ⟨4, 3, false, 268, 3, 14580⟩, ⟨4, 3, true, 369, 4, 12960⟩, ⟨4, 3, false, 312, 3, 19440⟩, ⟨4, 3, true, 350, 2, 9720⟩, ⟨4, 3, false, 280, 1, 1620⟩, ⟨4, 4, false, 297, 6, 29160⟩, ⟨4, 4, true, 330, 5, 29160⟩, ⟨4, 4, false, 254, 4, 7290⟩, ⟨4, 4, true, 366, 5, 25920⟩, ⟨4, 4, false, 307, 4, 38880⟩, ⟨4, 4, true, 343, 3, 19440⟩, ⟨4, 4, false, 270, 2, 3240⟩, ⟨4, 4, false, 323, 4, 2160⟩, ⟨4, 4, true, 370, 3, 4320⟩, ⟨4, 4, false, 313, 2, 3240⟩, ⟨4, 4, true, 351, 1, 1080⟩, ⟨4, 4, false, 281, 0, 135⟩, ⟨4, 5, true, 360, 6, 12960⟩, ⟨4, 5, false, 299, 5, 19440⟩, ⟨4, 5, true, 332, 4, 9720⟩, ⟨4, 5, false, 256, 3, 1620⟩, ⟨4, 5, false, 321, 5, 4320⟩, ⟨4, 5, true, 367, 4, 8640⟩, ⟨4, 5, false, 308, 3, 6480⟩, ⟨4, 5, true, 344, 2, 2160⟩, ⟨4, 5, false, 271, 1, 270⟩, ⟨4, 6, false, 317, 6, 2160⟩, ⟨4, 6, true, 361, 5, 4320⟩, ⟨4, 6, false, 300, 4, 3240⟩, ⟨4, 6, true, 333, 3, 1080⟩, ⟨4, 6, false, 257, 2, 135⟩, ⟨5, 0, false, 261, 5, 4374⟩, ⟨5, 1, false, 246, 6, 4374⟩, ⟨5, 1, true, 337, 5, 14580⟩, ⟨5, 1, false, 264, 4, 7290⟩, ⟨5, 2, true, 326, 6, 14580⟩, ⟨5, 2, false, 250, 5, 7290⟩, ⟨5, 2, false, 304, 5, 19440⟩, ⟨5, 2, true, 340, 4, 19440⟩, ⟨5, 2, false, 267, 3, 4860⟩, ⟨5, 3, false, 296, 6, 19440⟩, ⟨5, 3, true, 329, 5, 19440⟩, ⟨5, 3, false, 253, 4, 4860⟩, ⟨5, 3, true, 365, 5, 12960⟩, ⟨5, 3, false, 306, 4, 19440⟩, ⟨5, 3, true, 342, 3, 9720⟩, ⟨5, 3, false, 269, 2, 1620⟩, ⟨5, 4, true, 360, 6, 12960⟩, ⟨5, 4, false, 299, 5, 19440⟩, ⟨5, 4, true, 332, 4, 9720⟩, ⟨5, 4, false, 256, 3, 1620⟩, ⟨5, 4, false, 321, 5, 4320⟩, ⟨5, 4, true, 367, 4, 8640⟩, ⟨5, 4, false, 308, 3, 6480⟩, ⟨5, 4, true, 344, 2, 2160⟩, ⟨5, 4, false, 271, 1, 270⟩, ⟨5, 5, false, 318, 6, 4320⟩, ⟨5, 5, true, 362, 5, 8640⟩, ⟨5, 5, false, 301, 4, 6480⟩, ⟨5, 5, true, 334, 3, 2160⟩, ⟨5, 5, false, 258, 2, 270⟩, ⟨5, 5, true, 374, 5, 576⟩, ⟨5, 5, false, 322, 4, 1440⟩, ⟨5, 5, true, 368, 3, 1440⟩, ⟨5, 5, false, 309, 2, 720⟩, ⟨5, 5, true, 345, 1, 180⟩, ⟨5, 5, false, 272, 0, 18⟩, ⟨5, 6, true, 372, 6, 576⟩, ⟨5, 6, false, 319, 5, 1440⟩, ⟨5, 6, true, 363, 4, 1440⟩, ⟨5, 6, false, 302, 3, 720⟩, ⟨5, 6, true, 335, 2, 180⟩, ⟨5, 6, false, 259, 1, 18⟩, ⟨6, 0, false, 245, 6, 729⟩, ⟨6, 1, true, 325, 6, 2916⟩, ⟨6, 1, false, 249, 5, 1458⟩, ⟨6, 2, false, 295, 6, 4860⟩, ⟨6, 2, true, 328, 5, 4860⟩, ⟨6, 2, false, 252, 4, 1215⟩, ⟨6, 3, true, 359, 6, 4320⟩, ⟨6, 3, false, 298, 5, 6480⟩, ⟨6, 3, true, 331, 4, 3240⟩, ⟨6, 3, false, 255, 3, 540⟩, ⟨6, 4, false, 317, 6, 2160⟩, ⟨6, 4, true, 361, 5, 4320⟩, ⟨6, 4, false, 300, 4, 3240⟩, ⟨6, 4, true, 333, 3, 1080⟩, ⟨6, 4, false, 257, 2, 135⟩, ⟨6, 5, true, 372, 6, 576⟩, ⟨6, 5, false, 319, 5, 1440⟩, ⟨6, 5, true, 363, 4, 1440⟩, ⟨6, 5, false, 302, 3, 720⟩, ⟨6, 5, true, 335, 2, 180⟩, ⟨6, 5, false, 259, 1, 18⟩, ⟨6, 6, false, 324, 6, 64⟩, ⟨6, 6, true, 373, 5, 192⟩, ⟨6, 6, false, 320, 4, 240⟩, ⟨6, 6, true, 364, 3, 160⟩, ⟨6, 6, false, 303, 2, 60⟩, ⟨6, 6, true, 336, 1, 12⟩, ⟨6, 6, false, 260, 0, 1⟩]
private def t6xyBlk_1 : List Terw6XYEntry := [⟨0, 0, false, 289, 2, -729⟩, ⟨0, 0, true, 358, 1, 486⟩, ⟨0, 0, false, 293, 0, 243⟩, ⟨0, 1, false, 283, 3, -2916⟩, ⟨0, 1, true, 356, 2, 1944⟩, ⟨0, 1, false, 290, 1, 972⟩, ⟨0, 2, false, 274, 4, -4374⟩, ⟨0, 2, true, 352, 3, 2916⟩, ⟨0, 2, false, 284, 2, 1458⟩, ⟨0, 3, false, 262, 5, -2916⟩, ⟨0, 3, true, 346, 4, 1944⟩, ⟨0, 3, false, 276, 3, 972⟩, ⟨0, 4, false, 246, 6, -729⟩, ⟨0, 4, true, 337, 5, 486⟩, ⟨0, 4, false, 264, 4, 243⟩, ⟨1, 0, false, 283, 3, -2916⟩, ⟨1, 0, true, 356, 2, 1944⟩, ⟨1, 0, false, 290, 1, 972⟩, ⟨1, 1, false, 275, 4, -8748⟩, ⟨1, 1, true, 353, 3, 3888⟩, ⟨1, 1, false, 285, 2, 1944⟩, ⟨1, 1, false, 316, 2, 1296⟩, ⟨1, 1, true, 357, 1, 1296⟩, ⟨1, 1, false, 291, 0, 324⟩, ⟨1, 2, false, 263, 5, -8748⟩, ⟨1, 2, false, 314, 3, 3888⟩, ⟨1, 2, true, 354, 2, 3888⟩, ⟨1, 2, false, 286, 1, 972⟩, ⟨1, 3, false, 247, 6, -2916⟩, ⟨1, 3, true, 338, 5, -3888⟩, ⟨1, 3, false, 265, 4, -1944⟩, ⟨1, 3, false, 310, 4, 3888⟩, ⟨1, 3, true, 348, 3, 3888⟩, ⟨1, 3, false, 278, 2, 972⟩, ⟨1, 4, true, 326, 6, -1944⟩, ⟨1, 4, false, 250, 5, -972⟩, ⟨1, 4, false, 304, 5, 1296⟩, ⟨1, 4, true, 340, 4, 1296⟩, ⟨1, 4, false, 267, 3, 324⟩, ⟨2, 0, false, 274, 4, -4374⟩, ⟨2, 0, true, 352, 3, 2916⟩, ⟨2, 0, false, 284, 2, 1458⟩, ⟨2, 1, false, 263, 5, -8748⟩, ⟨2, 1, false, 314, 3, 3888⟩, ⟨2, 1, true, 354, 2, 3888⟩, ⟨2, 1, false, 286, 1, 972⟩, ⟨2, 2, false, 248, 6, -4374⟩, ⟨2, 2, true, 339, 5, -8748⟩, ⟨2, 2, false, 266, 4, -4374⟩, ⟨2, 2, false, 311, 4, 5832⟩, ⟨2, 2, true, 349, 3, 5832⟩, ⟨2, 2, false, 279, 2, 1458⟩, ⟨2, 2, true, 371, 3, 1296⟩, ⟨2, 2, false, 315, 2, 1944⟩, ⟨2, 2, true, 355, 1, 972⟩, ⟨2, 2, false, 287, 0, 162⟩, ⟨2, 3, true, 327, 6, -5832⟩, ⟨2, 3, false, 251, 5, -2916⟩, ⟨2, 3, true, 369, 4, 2592⟩, ⟨2, 3, false, 312, 3, 3888⟩, ⟨2, 3, true, 350, 2, 1944⟩, ⟨2, 3, false, 280, 1, 324⟩, ⟨2, 4, false, 296, 6, -1944⟩, ⟨2, 4, true, 329, 5, -1944⟩, ⟨2, 4, false, 253, 4, -486⟩, ⟨2, 4, true, 365, 5, 1296⟩, ⟨2, 4, false, 306, 4, 1944⟩, ⟨2, 4, true, 342, 3, 972⟩, ⟨2, 4, false, 269, 2, 162⟩, ⟨3, 0, false, 262, 5, -2916⟩, ⟨3, 0, true, 346, 4, 1944⟩, ⟨3, 0, false, 276, 3, 972⟩, ⟨3, 1, false, 247, 6, -2916⟩, ⟨3, 1, true, 338, 5, -3888⟩, ⟨3, 1, false, 265, 4, -1944⟩, ⟨3, 1, false, 310, 4, 3888⟩, ⟨3, 1, true, 348, 3, 3888⟩, ⟨3, 1, false, 278, 2, 972⟩, ⟨3, 2, true, 327, 6, -5832⟩, ⟨3, 2, false, 251, 5, -2916⟩, ⟨3, 2, true, 369, 4, 2592⟩, ⟨3, 2, false, 312, 3, 3888⟩, ⟨3, 2, true, 350, 2, 1944⟩, ⟨3, 2, false, 280, 1, 324⟩, ⟨3, 3, false, 297, 6, -3888⟩, ⟨3, 3, true, 330, 5, -3888⟩, ⟨3, 3, false, 254, 4, -972⟩, ⟨3, 3, true, 366, 5, 1728⟩, ⟨3, 3, false, 307, 4, 2592⟩, ⟨3, 3, true, 343, 3, 1296⟩, ⟨3, 3, false, 270, 2, 216⟩, ⟨3, 3, false, 323, 4, 576⟩, ⟨3, 3, true, 370, 3, 1152⟩, ⟨3, 3, false, 313, 2, 864⟩, ⟨3, 3, true, 351, 1, 288⟩, ⟨3, 3, false, 281, 0, 36⟩, ⟨3, 4, true, 360, 6, -864⟩, ⟨3, 4, false, 299, 5, -1296⟩, ⟨3, 4, true, 332, 4, -648⟩, ⟨3, 4, false, 256, 3, -108⟩, ⟨3, 4, false, 321, 5, 576⟩, ⟨3, 4, true, 367, 4, 1152⟩, ⟨3, 4, false, 308, 3, 864⟩, ⟨3, 4, true, 344, 2, 288⟩, ⟨3, 4, false, 271, 1, 36⟩, ⟨4, 0, false, 246, 6, -729⟩, ⟨4, 0, true, 337, 5, 486⟩, ⟨4, 0, false, 264, 4, 243⟩, ⟨4, 1, true, 326, 6, -1944⟩, ⟨4, 1, false, 250, 5, -972⟩, ⟨4, 1, false, 304, 5, 1296⟩, ⟨4, 1, true, 340, 4, 1296⟩, ⟨4, 1, false, 267, 3, 324⟩, ⟨4, 2, false, 296, 6, -1944⟩, ⟨4, 2, true, 329, 5, -1944⟩, ⟨4, 2, false, 253, 4, -486⟩, ⟨4, 2, true, 365, 5, 1296⟩, ⟨4, 2, false, 306, 4, 1944⟩, ⟨4, 2, true, 342, 3, 972⟩, ⟨4, 2, false, 269, 2, 162⟩, ⟨4, 3, true, 360, 6, -864⟩, ⟨4, 3, false, 299, 5, -1296⟩, ⟨4, 3, true, 332, 4, -648⟩, ⟨4, 3, false, 256, 3, -108⟩, ⟨4, 3, false, 321, 5, 576⟩, ⟨4, 3, true, 367, 4, 1152⟩, ⟨4, 3, false, 308, 3, 864⟩, ⟨4, 3, true, 344, 2, 288⟩, ⟨4, 3, false, 271, 1, 36⟩, ⟨4, 4, false, 318, 6, -144⟩, ⟨4, 4, true, 362, 5, -288⟩, ⟨4, 4, false, 301, 4, -216⟩, ⟨4, 4, true, 334, 3, -72⟩, ⟨4, 4, false, 258, 2, -9⟩, ⟨4, 4, true, 374, 5, 96⟩, ⟨4, 4, false, 322, 4, 240⟩, ⟨4, 4, true, 368, 3, 240⟩, ⟨4, 4, false, 309, 2, 120⟩, ⟨4, 4, true, 345, 1, 30⟩, ⟨4, 4, false, 272, 0, 3⟩]
private def t6xyBlk_2 : List Terw6XYEntry := [⟨0, 0, false, 275, 4, 729⟩, ⟨0, 0, true, 353, 3, -972⟩, ⟨0, 0, false, 285, 2, -486⟩, ⟨0, 0, false, 316, 2, 324⟩, ⟨0, 0, true, 357, 1, 324⟩, ⟨0, 0, false, 291, 0, 81⟩, ⟨0, 1, false, 263, 5, 1458⟩, ⟨0, 1, true, 347, 4, -1944⟩, ⟨0, 1, false, 277, 3, -972⟩, ⟨0, 1, false, 314, 3, 648⟩, ⟨0, 1, true, 354, 2, 648⟩, ⟨0, 1, false, 286, 1, 162⟩, ⟨0, 2, false, 247, 6, 729⟩, ⟨0, 2, true, 338, 5, -972⟩, ⟨0, 2, false, 265, 4, -486⟩, ⟨0, 2, false, 310, 4, 324⟩, ⟨0, 2, true, 348, 3, 324⟩, ⟨0, 2, false, 278, 2, 81⟩, ⟨1, 0, false, 263, 5, 1458⟩, ⟨1, 0, true, 347, 4, -1944⟩, ⟨1, 0, false, 277, 3, -972⟩, ⟨1, 0, false, 314, 3, 648⟩, ⟨1, 0, true, 354, 2, 648⟩, ⟨1, 0, false, 286, 1, 162⟩, ⟨1, 1, false, 248, 6, 1458⟩, ⟨1, 1, true, 339, 5, -972⟩, ⟨1, 1, false, 266, 4, -486⟩, ⟨1, 1, false, 311, 4, -648⟩, ⟨1, 1, true, 349, 3, -648⟩, ⟨1, 1, false, 279, 2, -162⟩, ⟨1, 1, true, 371, 3, 432⟩, ⟨1, 1, false, 315, 2, 648⟩, ⟨1, 1, true, 355, 1, 324⟩, ⟨1, 1, false, 287, 0, 54⟩, ⟨1, 2, true, 327, 6, 972⟩, ⟨1, 2, false, 251, 5, 486⟩, ⟨1, 2, false, 305, 5, -1296⟩, ⟨1, 2, true, 341, 4, -1296⟩, ⟨1, 2, false, 268, 3, -324⟩, ⟨1, 2, true, 369, 4, 432⟩, ⟨1, 2, false, 312, 3, 648⟩, ⟨1, 2, true, 350, 2, 324⟩, ⟨1, 2, false, 280, 1, 54⟩, ⟨2, 0, false, 247, 6, 729⟩, ⟨2, 0, true, 338, 5, -972⟩, ⟨2, 0, false, 265, 4, -486⟩, ⟨2, 0, false, 310, 4, 324⟩, ⟨2, 0, true, 348, 3, 324⟩, ⟨2, 0, false, 278, 2, 81⟩, ⟨2, 1, true, 327, 6, 972⟩, ⟨2, 1, false, 251, 5, 486⟩, ⟨2, 1, false, 305, 5, -1296⟩, ⟨2, 1, true, 341, 4, -1296⟩, ⟨2, 1, false, 268, 3, -324⟩, ⟨2, 1, true, 369, 4, 432⟩, ⟨2, 1, false, 312, 3, 648⟩, ⟨2, 1, true, 350, 2, 324⟩, ⟨2, 1, false, 280, 1, 54⟩, ⟨2, 2, false, 297, 6, 324⟩, ⟨2, 2, true, 330, 5, 324⟩, ⟨2, 2, false, 254, 4, 81⟩, ⟨2, 2, true, 366, 5, -432⟩, ⟨2, 2, false, 307, 4, -648⟩, ⟨2, 2, true, 343, 3, -324⟩, ⟨2, 2, false, 270, 2, -54⟩, ⟨2, 2, false, 323, 4, 144⟩, ⟨2, 2, true, 370, 3, 288⟩, ⟨2, 2, false, 313, 2, 216⟩, ⟨2, 2, true, 351, 1, 72⟩, ⟨2, 2, false, 281, 0, 9⟩]
private def t6xyBlk_3 : List Terw6XYEntry := [⟨0, 0, false, 248, 6, -729⟩, ⟨0, 0, true, 339, 5, 1458⟩, ⟨0, 0, false, 266, 4, 729⟩, ⟨0, 0, false, 311, 4, -972⟩, ⟨0, 0, true, 349, 3, -972⟩, ⟨0, 0, false, 279, 2, -243⟩, ⟨0, 0, true, 371, 3, 216⟩, ⟨0, 0, false, 315, 2, 324⟩, ⟨0, 0, true, 355, 1, 162⟩, ⟨0, 0, false, 287, 0, 27⟩]
private def t6xyBlk_4 : List Terw6XYEntry := [⟨0, 0, true, 358, 1, -243⟩, ⟨0, 0, false, 293, 0, 243⟩, ⟨0, 1, true, 356, 2, -1215⟩, ⟨0, 1, false, 290, 1, 1215⟩, ⟨0, 2, true, 352, 3, -2430⟩, ⟨0, 2, false, 284, 2, 2430⟩, ⟨0, 3, true, 346, 4, -2430⟩, ⟨0, 3, false, 276, 3, 2430⟩, ⟨0, 4, true, 337, 5, -1215⟩, ⟨0, 4, false, 264, 4, 1215⟩, ⟨0, 5, true, 325, 6, -243⟩, ⟨0, 5, false, 249, 5, 243⟩, ⟨1, 0, true, 356, 2, -1215⟩, ⟨1, 0, false, 290, 1, 1215⟩, ⟨1, 1, true, 353, 3, -4860⟩, ⟨1, 1, false, 285, 2, 4860⟩, ⟨1, 1, false, 316, 2, -810⟩, ⟨1, 1, true, 357, 1, 405⟩, ⟨1, 1, false, 291, 0, 405⟩, ⟨1, 2, true, 347, 4, -7290⟩, ⟨1, 2, false, 277, 3, 7290⟩, ⟨1, 2, false, 314, 3, -3240⟩, ⟨1, 2, true, 354, 2, 1620⟩, ⟨1, 2, false, 286, 1, 1620⟩, ⟨1, 3, true, 338, 5, -4860⟩, ⟨1, 3, false, 265, 4, 4860⟩, ⟨1, 3, false, 310, 4, -4860⟩, ⟨1, 3, true, 348, 3, 2430⟩, ⟨1, 3, false, 278, 2, 2430⟩, ⟨1, 4, true, 326, 6, -1215⟩, ⟨1, 4, false, 250, 5, 1215⟩, ⟨1, 4, false, 304, 5, -3240⟩, ⟨1, 4, true, 340, 4, 1620⟩, ⟨1, 4, false, 267, 3, 1620⟩, ⟨1, 5, false, 295, 6, -810⟩, ⟨1, 5, true, 328, 5, 405⟩, ⟨1, 5, false, 252, 4, 405⟩, ⟨2, 0, true, 352, 3, -2430⟩, ⟨2, 0, false, 284, 2, 2430⟩, ⟨2, 1, true, 347, 4, -7290⟩, ⟨2, 1, false, 277, 3, 7290⟩, ⟨2, 1, false, 314, 3, -3240⟩, ⟨2, 1, true, 354, 2, 1620⟩, ⟨2, 1, false, 286, 1, 1620⟩, ⟨2, 2, true, 339, 5, -7290⟩, ⟨2, 2, false, 266, 4, 7290⟩, ⟨2, 2, false, 311, 4, -9720⟩, ⟨2, 2, true, 349, 3, 4860⟩, ⟨2, 2, false, 279, 2, 4860⟩, ⟨2, 2, true, 371, 3, -1080⟩, ⟨2, 2, true, 355, 1, 810⟩, ⟨2, 2, false, 287, 0, 270⟩, ⟨2, 3, true, 327, 6, -2430⟩, ⟨2, 3, false, 251, 5, 2430⟩, ⟨2, 3, false, 305, 5, -9720⟩, ⟨2, 3, true, 341, 4, 4860⟩, ⟨2, 3, false, 268, 3, 4860⟩, ⟨2, 3, true, 369, 4, -3240⟩, ⟨2, 3, true, 350, 2, 2430⟩, ⟨2, 3, false, 280, 1, 810⟩, ⟨2, 4, false, 296, 6, -3240⟩, ⟨2, 4, true, 329, 5, 1620⟩, ⟨2, 4, false, 253, 4, 1620⟩, ⟨2, 4, true, 365, 5, -3240⟩, ⟨2, 4, true, 342, 3, 2430⟩, ⟨2, 4, false, 269, 2, 810⟩, ⟨2, 5, true, 359, 6, -1080⟩, ⟨2, 5, true, 331, 4, 810⟩, ⟨2, 5, false, 255, 3, 270⟩, ⟨3, 0, true, 346, 4, -2430⟩, ⟨3, 0, false, 276, 3, 2430⟩, ⟨3, 1, true, 338, 5, -4860⟩, ⟨3, 1, false, 265, 4, 4860⟩, ⟨3, 1, false, 310, 4, -4860⟩, ⟨3, 1, true, 348, 3, 2430⟩, ⟨3, 1, false, 278, 2, 2430⟩, ⟨3, 2, true, 327, 6, -2430⟩, ⟨3, 2, false, 251, 5, 2430⟩, ⟨3, 2, false, 305, 5, -9720⟩, ⟨3, 2, true, 341, 4, 4860⟩, ⟨3, 2, false, 268, 3, 4860⟩, ⟨3, 2, true, 369, 4, -3240⟩, ⟨3, 2, true, 350, 2, 2430⟩, ⟨3, 2, false, 280, 1, 810⟩, ⟨3, 3, false, 297, 6, -4860⟩, ⟨3, 3, true, 330, 5, 2430⟩, ⟨3, 3, false, 254, 4, 2430⟩, ⟨3, 3, true, 366, 5, -6480⟩, ⟨3, 3, true, 343, 3, 4860⟩, ⟨3, 3, false, 270, 2, 1620⟩, ⟨3, 3, false, 323, 4, -720⟩, ⟨3, 3, true, 370, 3, -360⟩, ⟨3, 3, false, 313, 2, 540⟩, ⟨3, 3, true, 351, 1, 450⟩, ⟨3, 3, false, 281, 0, 90⟩, ⟨3, 4, true, 360, 6, -3240⟩, ⟨3, 4, true, 332, 4, 2430⟩, ⟨3, 4, false, 256, 3, 810⟩, ⟨3, 4, false, 321, 5, -1440⟩, ⟨3, 4, true, 367, 4, -720⟩, ⟨3, 4, false, 308, 3, 1080⟩, ⟨3, 4, true, 344, 2, 900⟩, ⟨3, 4, false, 271, 1, 180⟩, ⟨3, 5, false, 317, 6, -720⟩, ⟨3, 5, true, 361, 5, -360⟩, ⟨3, 5, false, 300, 4, 540⟩, ⟨3, 5, true, 333, 3, 450⟩, ⟨3, 5, false, 257, 2, 90⟩, ⟨4, 0, true, 337, 5, -1215⟩, ⟨4, 0, false, 264, 4, 1215⟩, ⟨4, 1, true, 326, 6, -1215⟩, ⟨4, 1, false, 250, 5, 1215⟩, ⟨4, 1, false, 304, 5, -3240⟩, ⟨4, 1, true, 340, 4, 1620⟩, ⟨4, 1, false, 267, 3, 1620⟩, ⟨4, 2, false, 296, 6, -3240⟩, ⟨4, 2, true, 329, 5, 1620⟩, ⟨4, 2, false, 253, 4, 1620⟩, ⟨4, 2, true, 365, 5, -3240⟩, ⟨4, 2, true, 342, 3, 2430⟩, ⟨4, 2, false, 269, 2, 810⟩, ⟨4, 3, true, 360, 6, -3240⟩, ⟨4, 3, true, 332, 4, 2430⟩, ⟨4, 3, false, 256, 3, 810⟩, ⟨4, 3, false, 321, 5, -1440⟩, ⟨4, 3, true, 367, 4, -720⟩, ⟨4, 3, false, 308, 3, 1080⟩, ⟨4, 3, true, 344, 2, 900⟩, ⟨4, 3, false, 271, 1, 180⟩, ⟨4, 4, false, 318, 6, -1440⟩, ⟨4, 4, true, 362, 5, -720⟩, ⟨4, 4, false, 301, 4, 1080⟩, ⟨4, 4, true, 334, 3, 900⟩, ⟨4, 4, false, 258, 2, 180⟩, ⟨4, 4, true, 374, 5, -240⟩, ⟨4, 4, false, 322, 4, -240⟩, ⟨4, 4, true, 368, 3, 120⟩, ⟨4, 4, false, 309, 2, 240⟩, ⟨4, 4, true, 345, 1, 105⟩, ⟨4, 4, false, 272, 0, 15⟩, ⟨4, 5, true, 372, 6, -240⟩, ⟨4, 5, false, 319, 5, -240⟩, ⟨4, 5, true, 363, 4, 120⟩, ⟨4, 5, false, 302, 3, 240⟩, ⟨4, 5, true, 335, 2, 105⟩, ⟨4, 5, false, 259, 1, 15⟩, ⟨5, 0, true, 325, 6, -243⟩, ⟨5, 0, false, 249, 5, 243⟩, ⟨5, 1, false, 295, 6, -810⟩, ⟨5, 1, true, 328, 5, 405⟩, ⟨5, 1, false, 252, 4, 405⟩, ⟨5, 2, true, 359, 6, -1080⟩, ⟨5, 2, true, 331, 4, 810⟩, ⟨5, 2, false, 255, 3, 270⟩, ⟨5, 3, false, 317, 6, -720⟩, ⟨5, 3, true, 361, 5, -360⟩, ⟨5, 3, false, 300, 4, 540⟩, ⟨5, 3, true, 333, 3, 450⟩, ⟨5, 3, false, 257, 2, 90⟩, ⟨5, 4, true, 372, 6, -240⟩, ⟨5, 4, false, 319, 5, -240⟩, ⟨5, 4, true, 363, 4, 120⟩, ⟨5, 4, false, 302, 3, 240⟩, ⟨5, 4, true, 335, 2, 105⟩, ⟨5, 4, false, 259, 1, 15⟩, ⟨5, 5, false, 324, 6, -32⟩, ⟨5, 5, true, 373, 5, -48⟩, ⟨5, 5, true, 364, 3, 40⟩, ⟨5, 5, false, 303, 2, 30⟩, ⟨5, 5, true, 336, 1, 9⟩, ⟨5, 5, false, 260, 0, 1⟩]
private def t6xyBlk_5 : List Terw6XYEntry := [⟨0, 0, true, 353, 3, 243⟩, ⟨0, 0, false, 285, 2, -243⟩, ⟨0, 0, false, 316, 2, -162⟩, ⟨0, 0, true, 357, 1, 81⟩, ⟨0, 0, false, 291, 0, 81⟩, ⟨0, 1, true, 347, 4, 729⟩, ⟨0, 1, false, 277, 3, -729⟩, ⟨0, 1, false, 314, 3, -486⟩, ⟨0, 1, true, 354, 2, 243⟩, ⟨0, 1, false, 286, 1, 243⟩, ⟨0, 2, true, 338, 5, 729⟩, ⟨0, 2, false, 265, 4, -729⟩, ⟨0, 2, false, 310, 4, -486⟩, ⟨0, 2, true, 348, 3, 243⟩, ⟨0, 2, false, 278, 2, 243⟩, ⟨0, 3, true, 326, 6, 243⟩, ⟨0, 3, false, 250, 5, -243⟩, ⟨0, 3, false, 304, 5, -162⟩, ⟨0, 3, true, 340, 4, 81⟩, ⟨0, 3, false, 267, 3, 81⟩, ⟨1, 0, true, 347, 4, 729⟩, ⟨1, 0, false, 277, 3, -729⟩, ⟨1, 0, false, 314, 3, -486⟩, ⟨1, 0, true, 354, 2, 243⟩, ⟨1, 0, false, 286, 1, 243⟩, ⟨1, 1, true, 339, 5, 1458⟩, ⟨1, 1, false, 266, 4, -1458⟩, ⟨1, 1, false, 311, 4, -486⟩, ⟨1, 1, true, 349, 3, 243⟩, ⟨1, 1, false, 279, 2, 243⟩, ⟨1, 1, true, 371, 3, -324⟩, ⟨1, 1, true, 355, 1, 243⟩, ⟨1, 1, false, 287, 0, 81⟩, ⟨1, 2, true, 327, 6, 729⟩, ⟨1, 2, false, 251, 5, -729⟩, ⟨1, 2, false, 305, 5, 486⟩, ⟨1, 2, true, 341, 4, -243⟩, ⟨1, 2, false, 268, 3, -243⟩, ⟨1, 2, true, 369, 4, -648⟩, ⟨1, 2, true, 350, 2, 486⟩, ⟨1, 2, false, 280, 1, 162⟩, ⟨1, 3, false, 296, 6, 486⟩, ⟨1, 3, true, 329, 5, -243⟩, ⟨1, 3, false, 253, 4, -243⟩, ⟨1, 3, true, 365, 5, -324⟩, ⟨1, 3, true, 342, 3, 243⟩, ⟨1, 3, false, 269, 2, 81⟩, ⟨2, 0, true, 338, 5, 729⟩, ⟨2, 0, false, 265, 4, -729⟩, ⟨2, 0, false, 310, 4, -486⟩, ⟨2, 0, true, 348, 3, 243⟩, ⟨2, 0, false, 278, 2, 243⟩, ⟨2, 1, true, 327, 6, 729⟩, ⟨2, 1, false, 251, 5, -729⟩, ⟨2, 1, false, 305, 5, 486⟩, ⟨2, 1, true, 341, 4, -243⟩, ⟨2, 1, false, 268, 3, -243⟩, ⟨2, 1, true, 369, 4, -648⟩, ⟨2, 1, true, 350, 2, 486⟩, ⟨2, 1, false, 280, 1, 162⟩, ⟨2, 2, false, 297, 6, 972⟩, ⟨2, 2, true, 330, 5, -486⟩, ⟨2, 2, false, 254, 4, -486⟩, ⟨2, 2, true, 366, 5, -324⟩, ⟨2, 2, true, 343, 3, 243⟩, ⟨2, 2, false, 270, 2, 81⟩, ⟨2, 2, false, 323, 4, -216⟩, ⟨2, 2, true, 370, 3, -108⟩, ⟨2, 2, false, 313, 2, 162⟩, ⟨2, 2, true, 351, 1, 135⟩, ⟨2, 2, false, 281, 0, 27⟩, ⟨2, 3, true, 360, 6, 324⟩, ⟨2, 3, true, 332, 4, -243⟩, ⟨2, 3, false, 256, 3, -81⟩, ⟨2, 3, false, 321, 5, -216⟩, ⟨2, 3, true, 367, 4, -108⟩, ⟨2, 3, false, 308, 3, 162⟩, ⟨2, 3, true, 344, 2, 135⟩, ⟨2, 3, false, 271, 1, 27⟩, ⟨3, 0, true, 326, 6, 243⟩, ⟨3, 0, false, 250, 5, -243⟩, ⟨3, 0, false, 304, 5, -162⟩, ⟨3, 0, true, 340, 4, 81⟩, ⟨3, 0, false, 267, 3, 81⟩, ⟨3, 1, false, 296, 6, 486⟩, ⟨3, 1, true, 329, 5, -243⟩, ⟨3, 1, false, 253, 4, -243⟩, ⟨3, 1, true, 365, 5, -324⟩, ⟨3, 1, true, 342, 3, 243⟩, ⟨3, 1, false, 269, 2, 81⟩, ⟨3, 2, true, 360, 6, 324⟩, ⟨3, 2, true, 332, 4, -243⟩, ⟨3, 2, false, 256, 3, -81⟩, ⟨3, 2, false, 321, 5, -216⟩, ⟨3, 2, true, 367, 4, -108⟩, ⟨3, 2, false, 308, 3, 162⟩, ⟨3, 2, true, 344, 2, 135⟩, ⟨3, 2, false, 271, 1, 27⟩, ⟨3, 3, false, 318, 6, 72⟩, ⟨3, 3, true, 362, 5, 36⟩, ⟨3, 3, false, 301, 4, -54⟩, ⟨3, 3, true, 334, 3, -45⟩, ⟨3, 3, false, 258, 2, -9⟩, ⟨3, 3, true, 374, 5, -48⟩, ⟨3, 3, false, 322, 4, -48⟩, ⟨3, 3, true, 368, 3, 24⟩, ⟨3, 3, false, 309, 2, 48⟩, ⟨3, 3, true, 345, 1, 21⟩, ⟨3, 3, false, 272, 0, 3⟩]
private def t6xyBlk_6 : List Terw6XYEntry := [⟨0, 0, true, 339, 5, -243⟩, ⟨0, 0, false, 266, 4, 243⟩, ⟨0, 0, false, 311, 4, 324⟩, ⟨0, 0, true, 349, 3, -162⟩, ⟨0, 0, false, 279, 2, -162⟩, ⟨0, 0, true, 371, 3, -108⟩, ⟨0, 0, true, 355, 1, 81⟩, ⟨0, 0, false, 287, 0, 27⟩, ⟨0, 1, true, 327, 6, -243⟩, ⟨0, 1, false, 251, 5, 243⟩, ⟨0, 1, false, 305, 5, 324⟩, ⟨0, 1, true, 341, 4, -162⟩, ⟨0, 1, false, 268, 3, -162⟩, ⟨0, 1, true, 369, 4, -108⟩, ⟨0, 1, true, 350, 2, 81⟩, ⟨0, 1, false, 280, 1, 27⟩, ⟨1, 0, true, 327, 6, -243⟩, ⟨1, 0, false, 251, 5, 243⟩, ⟨1, 0, false, 305, 5, 324⟩, ⟨1, 0, true, 341, 4, -162⟩, ⟨1, 0, false, 268, 3, -162⟩, ⟨1, 0, true, 369, 4, -108⟩, ⟨1, 0, true, 350, 2, 81⟩, ⟨1, 0, false, 280, 1, 27⟩, ⟨1, 1, false, 297, 6, -162⟩, ⟨1, 1, true, 330, 5, 81⟩, ⟨1, 1, false, 254, 4, 81⟩, ⟨1, 1, true, 366, 5, 216⟩, ⟨1, 1, true, 343, 3, -162⟩, ⟨1, 1, false, 270, 2, -54⟩, ⟨1, 1, false, 323, 4, -72⟩, ⟨1, 1, true, 370, 3, -36⟩, ⟨1, 1, false, 313, 2, 54⟩, ⟨1, 1, true, 351, 1, 45⟩, ⟨1, 1, false, 281, 0, 9⟩]
private def t6xyBlk_7 : List Terw6XYEntry := [⟨0, 0, false, 316, 2, 81⟩, ⟨0, 0, true, 357, 1, -162⟩, ⟨0, 0, false, 291, 0, 81⟩, ⟨0, 1, false, 314, 3, 324⟩, ⟨0, 1, true, 354, 2, -648⟩, ⟨0, 1, false, 286, 1, 324⟩, ⟨0, 2, false, 310, 4, 486⟩, ⟨0, 2, true, 348, 3, -972⟩, ⟨0, 2, false, 278, 2, 486⟩, ⟨0, 3, false, 304, 5, 324⟩, ⟨0, 3, true, 340, 4, -648⟩, ⟨0, 3, false, 267, 3, 324⟩, ⟨0, 4, false, 295, 6, 81⟩, ⟨0, 4, true, 328, 5, -162⟩, ⟨0, 4, false, 252, 4, 81⟩, ⟨1, 0, false, 314, 3, 324⟩, ⟨1, 0, true, 354, 2, -648⟩, ⟨1, 0, false, 286, 1, 324⟩, ⟨1, 1, false, 311, 4, 972⟩, ⟨1, 1, true, 349, 3, -1944⟩, ⟨1, 1, false, 279, 2, 972⟩, ⟨1, 1, true, 371, 3, 216⟩, ⟨1, 1, false, 315, 2, -324⟩, ⟨1, 1, false, 287, 0, 108⟩, ⟨1, 2, false, 305, 5, 972⟩, ⟨1, 2, true, 341, 4, -1944⟩, ⟨1, 2, false, 268, 3, 972⟩, ⟨1, 2, true, 369, 4, 648⟩, ⟨1, 2, false, 312, 3, -972⟩, ⟨1, 2, false, 280, 1, 324⟩, ⟨1, 3, false, 296, 6, 324⟩, ⟨1, 3, true, 329, 5, -648⟩, ⟨1, 3, false, 253, 4, 324⟩, ⟨1, 3, true, 365, 5, 648⟩, ⟨1, 3, false, 306, 4, -972⟩, ⟨1, 3, false, 269, 2, 324⟩, ⟨1, 4, true, 359, 6, 216⟩, ⟨1, 4, false, 298, 5, -324⟩, ⟨1, 4, false, 255, 3, 108⟩, ⟨2, 0, false, 310, 4, 486⟩, ⟨2, 0, true, 348, 3, -972⟩, ⟨2, 0, false, 278, 2, 486⟩, ⟨2, 1, false, 305, 5, 972⟩, ⟨2, 1, true, 341, 4, -1944⟩, ⟨2, 1, false, 268, 3, 972⟩, ⟨2, 1, true, 369, 4, 648⟩, ⟨2, 1, false, 312, 3, -972⟩, ⟨2, 1, false, 280, 1, 324⟩, ⟨2, 2, false, 297, 6, 486⟩, ⟨2, 2, true, 330, 5, -972⟩, ⟨2, 2, false, 254, 4, 486⟩, ⟨2, 2, true, 366, 5, 1296⟩, ⟨2, 2, false, 307, 4, -1944⟩, ⟨2, 2, false, 270, 2, 648⟩, ⟨2, 2, false, 323, 4, 216⟩, ⟨2, 2, true, 370, 3, -216⟩, ⟨2, 2, false, 313, 2, -162⟩, ⟨2, 2, true, 351, 1, 108⟩, ⟨2, 2, false, 281, 0, 54⟩, ⟨2, 3, true, 360, 6, 648⟩, ⟨2, 3, false, 299, 5, -972⟩, ⟨2, 3, false, 256, 3, 324⟩, ⟨2, 3, false, 321, 5, 432⟩, ⟨2, 3, true, 367, 4, -432⟩, ⟨2, 3, false, 308, 3, -324⟩, ⟨2, 3, true, 344, 2, 216⟩, ⟨2, 3, false, 271, 1, 108⟩, ⟨2, 4, false, 317, 6, 216⟩, ⟨2, 4, true, 361, 5, -216⟩, ⟨2, 4, false, 300, 4, -162⟩, ⟨2, 4, true, 333, 3, 108⟩, ⟨2, 4, false, 257, 2, 54⟩, ⟨3, 0, false, 304, 5, 324⟩, ⟨3, 0, true, 340, 4, -648⟩, ⟨3, 0, false, 267, 3, 324⟩, ⟨3, 1, false, 296, 6, 324⟩, ⟨3, 1, true, 329, 5, -648⟩, ⟨3, 1, false, 253, 4, 324⟩, ⟨3, 1, true, 365, 5, 648⟩, ⟨3, 1, false, 306, 4, -972⟩, ⟨3, 1, false, 269, 2, 324⟩, ⟨3, 2, true, 360, 6, 648⟩, ⟨3, 2, false, 299, 5, -972⟩, ⟨3, 2, false, 256, 3, 324⟩, ⟨3, 2, false, 321, 5, 432⟩, ⟨3, 2, true, 367, 4, -432⟩, ⟨3, 2, false, 308, 3, -324⟩, ⟨3, 2, true, 344, 2, 216⟩, ⟨3, 2, false, 271, 1, 108⟩, ⟨3, 3, false, 318, 6, 432⟩, ⟨3, 3, true, 362, 5, -432⟩, ⟨3, 3, false, 301, 4, -324⟩, ⟨3, 3, true, 334, 3, 216⟩, ⟨3, 3, false, 258, 2, 108⟩, ⟨3, 3, true, 374, 5, 96⟩, ⟨3, 3, false, 322, 4, -48⟩, ⟨3, 3, true, 368, 3, -120⟩, ⟨3, 3, false, 309, 2, 12⟩, ⟨3, 3, true, 345, 1, 48⟩, ⟨3, 3, false, 272, 0, 12⟩, ⟨3, 4, true, 372, 6, 96⟩, ⟨3, 4, false, 319, 5, -48⟩, ⟨3, 4, true, 363, 4, -120⟩, ⟨3, 4, false, 302, 3, 12⟩, ⟨3, 4, true, 335, 2, 48⟩, ⟨3, 4, false, 259, 1, 12⟩, ⟨4, 0, false, 295, 6, 81⟩, ⟨4, 0, true, 328, 5, -162⟩, ⟨4, 0, false, 252, 4, 81⟩, ⟨4, 1, true, 359, 6, 216⟩, ⟨4, 1, false, 298, 5, -324⟩, ⟨4, 1, false, 255, 3, 108⟩, ⟨4, 2, false, 317, 6, 216⟩, ⟨4, 2, true, 361, 5, -216⟩, ⟨4, 2, false, 300, 4, -162⟩, ⟨4, 2, true, 333, 3, 108⟩, ⟨4, 2, false, 257, 2, 54⟩, ⟨4, 3, true, 372, 6, 96⟩, ⟨4, 3, false, 319, 5, -48⟩, ⟨4, 3, true, 363, 4, -120⟩, ⟨4, 3, false, 302, 3, 12⟩, ⟨4, 3, true, 335, 2, 48⟩, ⟨4, 3, false, 259, 1, 12⟩, ⟨4, 4, false, 324, 6, 16⟩, ⟨4, 4, false, 320, 4, -24⟩, ⟨4, 4, true, 364, 3, -8⟩, ⟨4, 4, false, 303, 2, 9⟩, ⟨4, 4, true, 336, 1, 6⟩, ⟨4, 4, false, 260, 0, 1⟩]
private def t6xyBlk_8 : List Terw6XYEntry := [⟨0, 0, false, 311, 4, -81⟩, ⟨0, 0, true, 349, 3, 162⟩, ⟨0, 0, false, 279, 2, -81⟩, ⟨0, 0, true, 371, 3, 54⟩, ⟨0, 0, false, 315, 2, -81⟩, ⟨0, 0, false, 287, 0, 27⟩, ⟨0, 1, false, 305, 5, -162⟩, ⟨0, 1, true, 341, 4, 324⟩, ⟨0, 1, false, 268, 3, -162⟩, ⟨0, 1, true, 369, 4, 108⟩, ⟨0, 1, false, 312, 3, -162⟩, ⟨0, 1, false, 280, 1, 54⟩, ⟨0, 2, false, 296, 6, -81⟩, ⟨0, 2, true, 329, 5, 162⟩, ⟨0, 2, false, 253, 4, -81⟩, ⟨0, 2, true, 365, 5, 54⟩, ⟨0, 2, false, 306, 4, -81⟩, ⟨0, 2, false, 269, 2, 27⟩, ⟨1, 0, false, 305, 5, -162⟩, ⟨1, 0, true, 341, 4, 324⟩, ⟨1, 0, false, 268, 3, -162⟩, ⟨1, 0, true, 369, 4, 108⟩, ⟨1, 0, false, 312, 3, -162⟩, ⟨1, 0, false, 280, 1, 54⟩, ⟨1, 1, false, 297, 6, -162⟩, ⟨1, 1, true, 330, 5, 324⟩, ⟨1, 1, false, 254, 4, -162⟩, ⟨1, 1, false, 323, 4, 72⟩, ⟨1, 1, true, 370, 3, -72⟩, ⟨1, 1, false, 313, 2, -54⟩, ⟨1, 1, true, 351, 1, 36⟩, ⟨1, 1, false, 281, 0, 18⟩, ⟨1, 2, true, 360, 6, -108⟩, ⟨1, 2, false, 299, 5, 162⟩, ⟨1, 2, false, 256, 3, -54⟩, ⟨1, 2, false, 321, 5, 72⟩, ⟨1, 2, true, 367, 4, -72⟩, ⟨1, 2, false, 308, 3, -54⟩, ⟨1, 2, true, 344, 2, 36⟩, ⟨1, 2, false, 271, 1, 18⟩, ⟨2, 0, false, 296, 6, -81⟩, ⟨2, 0, true, 329, 5, 162⟩, ⟨2, 0, false, 253, 4, -81⟩, ⟨2, 0, true, 365, 5, 54⟩, ⟨2, 0, false, 306, 4, -81⟩, ⟨2, 0, false, 269, 2, 27⟩, ⟨2, 1, true, 360, 6, -108⟩, ⟨2, 1, false, 299, 5, 162⟩, ⟨2, 1, false, 256, 3, -54⟩, ⟨2, 1, false, 321, 5, 72⟩, ⟨2, 1, true, 367, 4, -72⟩, ⟨2, 1, false, 308, 3, -54⟩, ⟨2, 1, true, 344, 2, 36⟩, ⟨2, 1, false, 271, 1, 18⟩, ⟨2, 2, false, 318, 6, -36⟩, ⟨2, 2, true, 362, 5, 36⟩, ⟨2, 2, false, 301, 4, 27⟩, ⟨2, 2, true, 334, 3, -18⟩, ⟨2, 2, false, 258, 2, -9⟩, ⟨2, 2, true, 374, 5, 24⟩, ⟨2, 2, false, 322, 4, -12⟩, ⟨2, 2, true, 368, 3, -30⟩, ⟨2, 2, false, 309, 2, 3⟩, ⟨2, 2, true, 345, 1, 12⟩, ⟨2, 2, false, 272, 0, 3⟩]
private def t6xyBlk_9 : List Terw6XYEntry := [⟨0, 0, false, 297, 6, 81⟩, ⟨0, 0, true, 330, 5, -162⟩, ⟨0, 0, false, 254, 4, 81⟩, ⟨0, 0, true, 366, 5, -108⟩, ⟨0, 0, false, 307, 4, 162⟩, ⟨0, 0, false, 270, 2, -54⟩, ⟨0, 0, false, 323, 4, 36⟩, ⟨0, 0, true, 370, 3, -36⟩, ⟨0, 0, false, 313, 2, -27⟩, ⟨0, 0, true, 351, 1, 18⟩, ⟨0, 0, false, 281, 0, 9⟩]
private def t6xyBlk_10 : List Terw6XYEntry := [⟨0, 0, true, 371, 3, -27⟩, ⟨0, 0, false, 315, 2, 81⟩, ⟨0, 0, true, 355, 1, -81⟩, ⟨0, 0, false, 287, 0, 27⟩, ⟨0, 1, true, 369, 4, -81⟩, ⟨0, 1, false, 312, 3, 243⟩, ⟨0, 1, true, 350, 2, -243⟩, ⟨0, 1, false, 280, 1, 81⟩, ⟨0, 2, true, 365, 5, -81⟩, ⟨0, 2, false, 306, 4, 243⟩, ⟨0, 2, true, 342, 3, -243⟩, ⟨0, 2, false, 269, 2, 81⟩, ⟨0, 3, true, 359, 6, -27⟩, ⟨0, 3, false, 298, 5, 81⟩, ⟨0, 3, true, 331, 4, -81⟩, ⟨0, 3, false, 255, 3, 27⟩, ⟨1, 0, true, 369, 4, -81⟩, ⟨1, 0, false, 312, 3, 243⟩, ⟨1, 0, true, 350, 2, -243⟩, ⟨1, 0, false, 280, 1, 81⟩, ⟨1, 1, true, 366, 5, -162⟩, ⟨1, 1, false, 307, 4, 486⟩, ⟨1, 1, true, 343, 3, -486⟩, ⟨1, 1, false, 270, 2, 162⟩, ⟨1, 1, false, 323, 4, -54⟩, ⟨1, 1, true, 370, 3, 135⟩, ⟨1, 1, false, 313, 2, -81⟩, ⟨1, 1, true, 351, 1, -27⟩, ⟨1, 1, false, 281, 0, 27⟩, ⟨1, 2, true, 360, 6, -81⟩, ⟨1, 2, false, 299, 5, 243⟩, ⟨1, 2, true, 332, 4, -243⟩, ⟨1, 2, false, 256, 3, 81⟩, ⟨1, 2, false, 321, 5, -108⟩, ⟨1, 2, true, 367, 4, 270⟩, ⟨1, 2, false, 308, 3, -162⟩, ⟨1, 2, true, 344, 2, -54⟩, ⟨1, 2, false, 271, 1, 54⟩, ⟨1, 3, false, 317, 6, -54⟩, ⟨1, 3, true, 361, 5, 135⟩, ⟨1, 3, false, 300, 4, -81⟩, ⟨1, 3, true, 333, 3, -27⟩, ⟨1, 3, false, 257, 2, 27⟩, ⟨2, 0, true, 365, 5, -81⟩, ⟨2, 0, false, 306, 4, 243⟩, ⟨2, 0, true, 342, 3, -243⟩, ⟨2, 0, false, 269, 2, 81⟩, ⟨2, 1, true, 360, 6, -81⟩, ⟨2, 1, false, 299, 5, 243⟩, ⟨2, 1, true, 332, 4, -243⟩, ⟨2, 1, false, 256, 3, 81⟩, ⟨2, 1, false, 321, 5, -108⟩, ⟨2, 1, true, 367, 4, 270⟩, ⟨2, 1, false, 308, 3, -162⟩, ⟨2, 1, true, 344, 2, -54⟩, ⟨2, 1, false, 271, 1, 54⟩, ⟨2, 2, false, 318, 6, -108⟩, ⟨2, 2, true, 362, 5, 270⟩, ⟨2, 2, false, 301, 4, -162⟩, ⟨2, 2, true, 334, 3, -54⟩, ⟨2, 2, false, 258, 2, 54⟩, ⟨2, 2, true, 374, 5, -36⟩, ⟨2, 2, false, 322, 4, 72⟩, ⟨2, 2, true, 368, 3, -9⟩, ⟨2, 2, false, 309, 2, -45⟩, ⟨2, 2, true, 345, 1, 9⟩, ⟨2, 2, false, 272, 0, 9⟩, ⟨2, 3, true, 372, 6, -36⟩, ⟨2, 3, false, 319, 5, 72⟩, ⟨2, 3, true, 363, 4, -9⟩, ⟨2, 3, false, 302, 3, -45⟩, ⟨2, 3, true, 335, 2, 9⟩, ⟨2, 3, false, 259, 1, 9⟩, ⟨3, 0, true, 359, 6, -27⟩, ⟨3, 0, false, 298, 5, 81⟩, ⟨3, 0, true, 331, 4, -81⟩, ⟨3, 0, false, 255, 3, 27⟩, ⟨3, 1, false, 317, 6, -54⟩, ⟨3, 1, true, 361, 5, 135⟩, ⟨3, 1, false, 300, 4, -81⟩, ⟨3, 1, true, 333, 3, -27⟩, ⟨3, 1, false, 257, 2, 27⟩, ⟨3, 2, true, 372, 6, -36⟩, ⟨3, 2, false, 319, 5, 72⟩, ⟨3, 2, true, 363, 4, -9⟩, ⟨3, 2, false, 302, 3, -45⟩, ⟨3, 2, true, 335, 2, 9⟩, ⟨3, 2, false, 259, 1, 9⟩, ⟨3, 3, false, 324, 6, -8⟩, ⟨3, 3, true, 373, 5, 12⟩, ⟨3, 3, false, 320, 4, 6⟩, ⟨3, 3, true, 364, 3, -11⟩, ⟨3, 3, false, 303, 2, -3⟩, ⟨3, 3, true, 336, 1, 3⟩, ⟨3, 3, false, 260, 0, 1⟩]
private def t6xyBlk_11 : List Terw6XYEntry := [⟨0, 0, true, 366, 5, 27⟩, ⟨0, 0, false, 307, 4, -81⟩, ⟨0, 0, true, 343, 3, 81⟩, ⟨0, 0, false, 270, 2, -27⟩, ⟨0, 0, false, 323, 4, -18⟩, ⟨0, 0, true, 370, 3, 45⟩, ⟨0, 0, false, 313, 2, -27⟩, ⟨0, 0, true, 351, 1, -9⟩, ⟨0, 0, false, 281, 0, 9⟩, ⟨0, 1, true, 360, 6, 27⟩, ⟨0, 1, false, 299, 5, -81⟩, ⟨0, 1, true, 332, 4, 81⟩, ⟨0, 1, false, 256, 3, -27⟩, ⟨0, 1, false, 321, 5, -18⟩, ⟨0, 1, true, 367, 4, 45⟩, ⟨0, 1, false, 308, 3, -27⟩, ⟨0, 1, true, 344, 2, -9⟩, ⟨0, 1, false, 271, 1, 9⟩, ⟨1, 0, true, 360, 6, 27⟩, ⟨1, 0, false, 299, 5, -81⟩, ⟨1, 0, true, 332, 4, 81⟩, ⟨1, 0, false, 256, 3, -27⟩, ⟨1, 0, false, 321, 5, -18⟩, ⟨1, 0, true, 367, 4, 45⟩, ⟨1, 0, false, 308, 3, -27⟩, ⟨1, 0, true, 344, 2, -9⟩, ⟨1, 0, false, 271, 1, 9⟩, ⟨1, 1, false, 318, 6, 18⟩, ⟨1, 1, true, 362, 5, -45⟩, ⟨1, 1, false, 301, 4, 27⟩, ⟨1, 1, true, 334, 3, 9⟩, ⟨1, 1, false, 258, 2, -9⟩, ⟨1, 1, true, 374, 5, -12⟩, ⟨1, 1, false, 322, 4, 24⟩, ⟨1, 1, true, 368, 3, -3⟩, ⟨1, 1, false, 309, 2, -15⟩, ⟨1, 1, true, 345, 1, 3⟩, ⟨1, 1, false, 272, 0, 3⟩]
private def t6xyBlk_12 : List Terw6XYEntry := [⟨0, 0, false, 323, 4, 9⟩, ⟨0, 0, true, 370, 3, -36⟩, ⟨0, 0, false, 313, 2, 54⟩, ⟨0, 0, true, 351, 1, -36⟩, ⟨0, 0, false, 281, 0, 9⟩, ⟨0, 1, false, 321, 5, 18⟩, ⟨0, 1, true, 367, 4, -72⟩, ⟨0, 1, false, 308, 3, 108⟩, ⟨0, 1, true, 344, 2, -72⟩, ⟨0, 1, false, 271, 1, 18⟩, ⟨0, 2, false, 317, 6, 9⟩, ⟨0, 2, true, 361, 5, -36⟩, ⟨0, 2, false, 300, 4, 54⟩, ⟨0, 2, true, 333, 3, -36⟩, ⟨0, 2, false, 257, 2, 9⟩, ⟨1, 0, false, 321, 5, 18⟩, ⟨1, 0, true, 367, 4, -72⟩, ⟨1, 0, false, 308, 3, 108⟩, ⟨1, 0, true, 344, 2, -72⟩, ⟨1, 0, false, 271, 1, 18⟩, ⟨1, 1, false, 318, 6, 18⟩, ⟨1, 1, true, 362, 5, -72⟩, ⟨1, 1, false, 301, 4, 108⟩, ⟨1, 1, true, 334, 3, -72⟩, ⟨1, 1, false, 258, 2, 18⟩, ⟨1, 1, true, 374, 5, 12⟩, ⟨1, 1, false, 322, 4, -42⟩, ⟨1, 1, true, 368, 3, 48⟩, ⟨1, 1, false, 309, 2, -12⟩, ⟨1, 1, true, 345, 1, -12⟩, ⟨1, 1, false, 272, 0, 6⟩, ⟨1, 2, true, 372, 6, 12⟩, ⟨1, 2, false, 319, 5, -42⟩, ⟨1, 2, true, 363, 4, 48⟩, ⟨1, 2, false, 302, 3, -12⟩, ⟨1, 2, true, 335, 2, -12⟩, ⟨1, 2, false, 259, 1, 6⟩, ⟨2, 0, false, 317, 6, 9⟩, ⟨2, 0, true, 361, 5, -36⟩, ⟨2, 0, false, 300, 4, 54⟩, ⟨2, 0, true, 333, 3, -36⟩, ⟨2, 0, false, 257, 2, 9⟩, ⟨2, 1, true, 372, 6, 12⟩, ⟨2, 1, false, 319, 5, -42⟩, ⟨2, 1, true, 363, 4, 48⟩, ⟨2, 1, false, 302, 3, -12⟩, ⟨2, 1, true, 335, 2, -12⟩, ⟨2, 1, false, 259, 1, 6⟩, ⟨2, 2, false, 324, 6, 4⟩, ⟨2, 2, true, 373, 5, -12⟩, ⟨2, 2, false, 320, 4, 9⟩, ⟨2, 2, true, 364, 3, 4⟩, ⟨2, 2, false, 303, 2, -6⟩, ⟨2, 2, false, 260, 0, 1⟩]
private def t6xyBlk_13 : List Terw6XYEntry := [⟨0, 0, false, 318, 6, -9⟩, ⟨0, 0, true, 362, 5, 36⟩, ⟨0, 0, false, 301, 4, -54⟩, ⟨0, 0, true, 334, 3, 36⟩, ⟨0, 0, false, 258, 2, -9⟩, ⟨0, 0, true, 374, 5, 6⟩, ⟨0, 0, false, 322, 4, -21⟩, ⟨0, 0, true, 368, 3, 24⟩, ⟨0, 0, false, 309, 2, -6⟩, ⟨0, 0, true, 345, 1, -6⟩, ⟨0, 0, false, 272, 0, 3⟩]
private def t6xyBlk_14 : List Terw6XYEntry := [⟨0, 0, true, 374, 5, -3⟩, ⟨0, 0, false, 322, 4, 15⟩, ⟨0, 0, true, 368, 3, -30⟩, ⟨0, 0, false, 309, 2, 30⟩, ⟨0, 0, true, 345, 1, -15⟩, ⟨0, 0, false, 272, 0, 3⟩, ⟨0, 1, true, 372, 6, -3⟩, ⟨0, 1, false, 319, 5, 15⟩, ⟨0, 1, true, 363, 4, -30⟩, ⟨0, 1, false, 302, 3, 30⟩, ⟨0, 1, true, 335, 2, -15⟩, ⟨0, 1, false, 259, 1, 3⟩, ⟨1, 0, true, 372, 6, -3⟩, ⟨1, 0, false, 319, 5, 15⟩, ⟨1, 0, true, 363, 4, -30⟩, ⟨1, 0, false, 302, 3, 30⟩, ⟨1, 0, true, 335, 2, -15⟩, ⟨1, 0, false, 259, 1, 3⟩, ⟨1, 1, false, 324, 6, -2⟩, ⟨1, 1, true, 373, 5, 9⟩, ⟨1, 1, false, 320, 4, -15⟩, ⟨1, 1, true, 364, 3, 10⟩, ⟨1, 1, true, 336, 1, -3⟩, ⟨1, 1, false, 260, 0, 1⟩]
private def t6xyBlk_15 : List Terw6XYEntry := [⟨0, 0, false, 324, 6, 1⟩, ⟨0, 0, true, 373, 5, -6⟩, ⟨0, 0, false, 320, 4, 15⟩, ⟨0, 0, true, 364, 3, -20⟩, ⟨0, 0, false, 303, 2, 15⟩, ⟨0, 0, true, 336, 1, -6⟩, ⟨0, 0, false, 260, 0, 1⟩]
def terw6XYTable : List (List Terw6XYEntry) := [t6xyBlk_0, t6xyBlk_1, t6xyBlk_2, t6xyBlk_3, t6xyBlk_4, t6xyBlk_5, t6xyBlk_6, t6xyBlk_7, t6xyBlk_8, t6xyBlk_9, t6xyBlk_10, t6xyBlk_11, t6xyBlk_12, t6xyBlk_13, t6xyBlk_14, t6xyBlk_15]

end OqpA49
