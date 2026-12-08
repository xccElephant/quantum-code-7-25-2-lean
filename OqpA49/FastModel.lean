import OqpA49.DualCert

/-!
# Single-Pass Proof-Free `List ℤ` Kernel Evaluator for `DualCert56`

Computes all 56 exact integer dual stationarity residuals in ONE pass using a plain,
proof-free `List ℤ` accumulator (`list56Add` via structural recursion — zero `Subtype`,
zero `Array`, zero `Finset.sum`, zero `Quot.lift`, zero `ℚ` GCDs, zero `native_decide`).

Proves `dualStatList56_getD : (dualStatList56 cert).getD c.1 0 = dualStationarityZ cert c`,
so a single fast kernel `decide` check `checkDualStatFast cert = true` rigorously proves
`checkDualCert56 cert = true` and hence `False` via `dualCert56_sound`!
-/

namespace OqpA49

open scoped BigOperators

/-! ### Part 1: Pure `List.foldl` versions of `betaFn`, `sFn`, `krawtchouk` -/

private lemma range_sum_eq_foldl (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, f i) = (List.range n).foldl (fun acc i => acc + f i) 0 := by
  have h1 : ∀ (l : List ℕ) (init : ℤ),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [h1, zero_add]
  have h2 : (Finset.range n).val = (List.range n : Multiset ℕ) := rfl
  rw [Finset.sum, h2]
  simp

def betaFnL (i j k m t : ℕ) : ℤ :=
  (List.range (m + 1)).foldl (fun acc u =>
    if t ≤ u ∧ k + u ≤ m ∧ u ≤ i ∧ u ≤ j then
      acc + (-1 : ℤ) ^ (u - t) * (Nat.choose u t : ℤ) *
        (Nat.choose (m - 2 * k) (m - k - u) : ℤ) *
        (Nat.choose (m - k - u) (i - u) : ℤ) *
        (Nat.choose (m - k - u) (j - u) : ℤ)
    else acc) 0

lemma betaFnL_eq (i j k m t : ℕ) : betaFnL i j k m t = betaFn i j k m t := by
  unfold betaFnL betaFn
  rw [range_sum_eq_foldl]
  have h : ∀ (l : List ℕ) (init : ℤ),
      l.foldl (fun acc u => if t ≤ u ∧ k + u ≤ m ∧ u ≤ i ∧ u ≤ j then
        acc + (-1 : ℤ) ^ (u - t) * (Nat.choose u t : ℤ) *
          (Nat.choose (m - 2 * k) (m - k - u) : ℤ) *
          (Nat.choose (m - k - u) (i - u) : ℤ) *
          (Nat.choose (m - k - u) (j - u) : ℤ) else acc) init =
      l.foldl (fun acc u => acc + if t ≤ u ∧ k + u ≤ m ∧ u ≤ i ∧ u ≤ j then
        (-1 : ℤ) ^ (u - t) * (Nat.choose u t : ℤ) *
          (Nat.choose (m - 2 * k) (m - k - u) : ℤ) *
          (Nat.choose (m - k - u) (i - u) : ℤ) *
          (Nat.choose (m - k - u) (j - u) : ℤ) else 0) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro init; simp only [List.foldl_cons]
        by_cases hc : t ≤ hd ∧ k + hd ≤ m ∧ hd ≤ i ∧ hd ≤ j
        · simp only [hc, and_self, ↓reduceIte]; exact ih _
        · simp only [hc, ↓reduceIte, add_zero]; exact ih _
  exact h _ 0

def sFnL (a t p : ℕ) : ℤ :=
  (List.range (p + 1)).foldl (fun acc g =>
    if g ≤ a ∧ p - g ≤ t - a then
      acc + (-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) *
        (Nat.choose (t - a) (p - g) : ℤ) * (2 : ℤ) ^ (t - a - (p - g))
    else acc) 0

lemma sFnL_eq (a t p : ℕ) : sFnL a t p = sFn a t p := by
  unfold sFnL sFn
  rw [range_sum_eq_foldl]
  have h : ∀ (l : List ℕ) (init : ℤ),
      l.foldl (fun acc g => if g ≤ a ∧ p - g ≤ t - a then
        acc + (-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) *
          (Nat.choose (t - a) (p - g) : ℤ) * (2 : ℤ) ^ (t - a - (p - g)) else acc) init =
      l.foldl (fun acc g => acc + if g ≤ a ∧ p - g ≤ t - a then
        (-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) *
          (Nat.choose (t - a) (p - g) : ℤ) * (2 : ℤ) ^ (t - a - (p - g)) else 0) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro init; simp only [List.foldl_cons]
        by_cases hc : hd ≤ a ∧ p - hd ≤ t - a
        · simp only [hc, and_self, ↓reduceIte]; exact ih _
        · simp only [hc, ↓reduceIte, add_zero]; exact ih _
  exact h _ 0

def krawtchoukL (j i n : ℕ) : ℤ :=
  (List.range (j + 1)).foldl (fun acc a =>
    acc + (-1 : ℤ) ^ a * (3 : ℤ) ^ (j - a) * (Nat.choose i a : ℤ) * (Nat.choose (n - i) (j - a) : ℤ)) 0

lemma krawtchoukL_eq (j i n : ℕ) : krawtchoukL j i n = krawtchouk j i n := by
  unfold krawtchoukL krawtchouk
  exact (range_sum_eq_foldl _ _).symm

/-! ### Part 2: Proof-Free `List ℤ` 56-Slot Accumulator (ZERO `Subtype`, ZERO `Array`!) -/

/-- Structurally recursive add at index `i` of a plain `List ℤ` (zero proof terms!). -/
def listAddAt : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | a :: t, 0, δ => (a + δ) :: t
  | a :: t, i + 1, δ => a :: listAddAt t i δ

def list56Zero : List ℤ := List.replicate 56 0

lemma listAddAt_length (v : List ℤ) (i : ℕ) (δ : ℤ) : (listAddAt v i δ).length = v.length := by
  induction v generalizing i with
  | nil => rfl
  | cons a t ih =>
      cases i with
      | zero => rfl
      | succ i' => simp [listAddAt, ih]

lemma listAddAt_getD (v : List ℤ) (i j : ℕ) (δ : ℤ) (hi : i < v.length) :
    (listAddAt v i δ).getD j 0 = v.getD j 0 + if j = i then δ else 0 := by
  induction v generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
      cases i with
      | zero =>
          cases j with
          | zero => simp [listAddAt]
          | succ j' => simp [listAddAt]
      | succ i' =>
          cases j with
          | zero => simp [listAddAt]
          | succ j' =>
              have hi' : i' < t.length := by simp at hi; omega
              simp only [listAddAt, List.getD_cons_succ, Nat.succ.injEq]
              exact ih i' j' hi'

/-- Convenience wrapper for `listAddAt` at a `Fin 56` index. -/
def vec56Add (v : List ℤ) (c : Fin 56) (δ : ℤ) : List ℤ :=
  listAddAt v c.1 δ

def vec56Get (v : List ℤ) (c : Fin 56) : ℤ :=
  v.getD c.1 0

lemma vec56Add_len (v : List ℤ) (c : Fin 56) (δ : ℤ) :
    (vec56Add v c δ).length = v.length :=
  listAddAt_length v c.1 δ

lemma vec56Get_zero (c : Fin 56) : vec56Get list56Zero c = 0 := by
  simp only [vec56Get, list56Zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, c.2, ↓reduceIte]
  rfl

lemma vec56Get_add {v : List ℤ} (hv : v.length = 56) (c c' : Fin 56) (δ : ℤ) :
    vec56Get (vec56Add v c δ) c' = vec56Get v c' + if c' = c then δ else 0 := by
  unfold vec56Get vec56Add
  rw [listAddAt_getD v c.1 c'.1 δ (by omega)]
  by_cases h : c'.1 = c.1
  · have heq : c' = c := Fin.ext h
    simp [h, heq]
  · have hne : c' ≠ c := fun he => h (congr_arg Fin.val he)
    simp [h, hne]

/-! ### Part 3: Single-Pass Proof-Free Accumulators -/

/-- Accumulate `mult * liftedEqRowZ K α` across all 56 columns in ONE pass over `polyProd7Z α`! -/
def accLiftedEq (K : ℕ) (α : Fin 7 → Fin 5) (mult : ℤ) (v : List ℤ) : List ℤ :=
  let v1 := (polyProd7Z α).foldl (fun acc (t, z) =>
    if t.2.2.2.2 % 2 = 0 then vec56Add acc (toC7 t) (mult * (K : ℤ) * z.1) else acc) v
  vec56Add v1 (toC7 (funCounts α)) (-(mult * 128))

lemma accLiftedEq_len (K : ℕ) (α : Fin 7 → Fin 5) (mult : ℤ) (v : List ℤ) :
    (accLiftedEq K α mult v).length = v.length := by
  unfold accLiftedEq
  rw [vec56Add_len]
  have h : ∀ (l : List (Tuple5 × (ℤ × ℤ))) (v0 : List ℤ),
      (l.foldl (fun acc (t, z) =>
        if t.2.2.2.2 % 2 = 0 then vec56Add acc (toC7 t) (mult * (K : ℤ) * z.1) else acc) v0).length = v0.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro v0; rcases hd with ⟨t, z⟩; simp only [List.foldl_cons]
        split_ifs <;> simp [ih, vec56Add_len]
  exact h _ v

lemma vec56Get_accLiftedEq (K : ℕ) (α : Fin 7 → Fin 5) (mult : ℤ)
    {v : List ℤ} (hv : v.length = 56) (c : Fin 56) :
    vec56Get (accLiftedEq K α mult v) c =
      vec56Get v c + mult * liftedEqRowZ K α c := by
  have hlen1 : ∀ (l : List (Tuple5 × (ℤ × ℤ))) (v0 : List ℤ),
      (l.foldl (fun acc (t, z) =>
        if t.2.2.2.2 % 2 = 0 then vec56Add acc (toC7 t) (mult * (K : ℤ) * z.1) else acc) v0).length = v0.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro v0; rcases hd with ⟨t, z⟩; simp only [List.foldl_cons]
        split_ifs <;> simp [ih, vec56Add_len]
  unfold accLiftedEq
  rw [vec56Get_add (by rw [hlen1, hv])]
  have hfold : ∀ (l : List (Tuple5 × (ℤ × ℤ))) (v0 : List ℤ), v0.length = 56 →
      vec56Get (l.foldl (fun acc (t, z) =>
        if t.2.2.2.2 % 2 = 0 then vec56Add acc (toC7 t) (mult * (K : ℤ) * z.1) else acc) v0) c =
      vec56Get v0 c + mult * (K : ℤ) *
        l.foldl (fun acc (t, z) => if t.2.2.2.2 % 2 = 0 ∧ toC7 t = c then acc + z.1 else acc) 0 := by
    have hshift : ∀ (l : List (Tuple5 × (ℤ × ℤ))) (init : ℤ),
        l.foldl (fun acc (t, z) => if t.2.2.2.2 % 2 = 0 ∧ toC7 t = c then acc + z.1 else acc) init =
        init + l.foldl (fun acc (t, z) => if t.2.2.2.2 % 2 = 0 ∧ toC7 t = c then acc + z.1 else acc) 0 := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons hd tl ih =>
          intro init; rcases hd with ⟨t, z⟩
          simp only [List.foldl_cons]
          split_ifs
          · rw [ih (init + z.1), ih (0 + z.1)]; ring
          · rw [ih init]
    intro l
    induction l with
    | nil => intro v0 _; simp
    | cons hd tl ih =>
        intro v0 hv0; rcases hd with ⟨t, z⟩
        simp only [List.foldl_cons]
        by_cases he : t.2.2.2.2 % 2 = 0
        · simp only [he, true_and, ↓reduceIte]
          rw [ih _ (by rw [vec56Add_len, hv0]), vec56Get_add hv0]
          by_cases hc : toC7 t = c
          · have hc' : c = toC7 t := hc.symm
            rw [ite_eq_left_iff.mpr (fun h => absurd hc' h), ite_eq_left_iff.mpr (fun h => absurd hc h),
              hshift tl (0 + z.1)]; ring
          · have hc' : c ≠ toC7 t := Ne.symm hc
            rw [ite_eq_right_iff.mpr (fun h => absurd h hc'), ite_eq_right_iff.mpr (fun h => absurd h hc)]; ring
        · simp only [he, false_and, ↓reduceIte]
          exact ih v0 hv0
  rw [hfold _ v hv]
  unfold liftedEqRowZ swapRowFast128
  split_ifs <;> ring

/-- Weight-`w` canonical index `toC7 (7 - w, 0, 0, w, 0)` (precomputed `Fin 56` table). -/
def weightIdx7 : Fin 8 → Fin 56
  | ⟨0, _⟩ => toC7 (7, 0, 0, 0, 0)
  | ⟨1, _⟩ => toC7 (6, 0, 0, 1, 0)
  | ⟨2, _⟩ => toC7 (5, 0, 0, 2, 0)
  | ⟨3, _⟩ => toC7 (4, 0, 0, 3, 0)
  | ⟨4, _⟩ => toC7 (3, 0, 0, 4, 0)
  | ⟨5, _⟩ => toC7 (2, 0, 0, 5, 0)
  | ⟨6, _⟩ => toC7 (1, 0, 0, 6, 0)
  | ⟨7, _⟩ => toC7 (0, 0, 0, 7, 0)

lemma weightIdx7_eq (w : Fin 8) : weightIdx7 w = toC7 (7 - w.1, 0, 0, w.1, 0) := by
  fin_cases w <;> rfl

/-- Accumulate `mult * terw7CoeffZ a k ir jr` across all 56 columns in ONE pass over `(t, p)`. -/
def accTerw7Entry (a k ir jr : ℕ) (mult : ℤ) (v : List ℤ) : List ℤ :=
  let i := k + ir
  let j := k + jr
  (List.range 8).foldl (fun v1 t =>
    if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 7 + t then
      let bv := betaFnL (i - a) (j - a) (k - a) (7 - a) (t - a)
      if bv == 0 then v1
      else
        (List.range (t + 1)).foldl (fun v2 p =>
          if (t - p) % 2 = 0 then
            let sv := sFnL a t p
            if sv == 0 then v2
            else
              let n1 := p; let n2 := i - t; let n3 := j - t; let n4 := t - p
              let sgn4 : ℤ := if (n4 / 2) % 2 = 1 then -1 else 1
              let val := mult * (bv * sv * sgn4 * (3 : ℤ) ^ (7 - t) *
                (3 : ℤ) ^ (7 - (n1 + n2 + n3)) * (6 : ℤ) ^ (6 - n4))
              vec56Add v2 (toC7 (7 - (i + j - t), p, i - t, j - t, t - p)) val
          else v2) v1
    else v1) v

private lemma foldl_len_preserve {α : Type*} (l : List α) (f : List ℤ → α → List ℤ)
    (hf : ∀ v x, (f v x).length = v.length) (v0 : List ℤ) :
    (l.foldl f v0).length = v0.length := by
  induction l generalizing v0 with
  | nil => rfl
  | cons hd tl ih => simp only [List.foldl_cons, ih, hf]

lemma accTerw7Entry_len (a k ir jr : ℕ) (mult : ℤ) (v : List ℤ) :
    (accTerw7Entry a k ir jr mult v).length = v.length := by
  unfold accTerw7Entry
  apply foldl_len_preserve
  intro v1 t
  dsimp only
  split_ifs
  · rfl
  · exact foldl_len_preserve _ _ (fun v2 p => by simp only [apply_ite List.length, vec56Add_len, ite_self]) v1
  · rfl

lemma vec56Get_accTerw7Entry (a k ir jr : ℕ) (mult : ℤ) {v : List ℤ} (hv : v.length = 56) (c : Fin 56) :
    vec56Get (accTerw7Entry a k ir jr mult v) c =
      vec56Get v c + mult * terw7CoeffZ a k ir jr c := by
  unfold accTerw7Entry terw7CoeffZ
  simp only [Finset.mul_sum]
  rw [range_sum_eq_foldl]
  have hshift_sum : ∀ (l : List ℕ) (g : ℕ → ℤ) (init : ℤ),
      l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
    intro l g
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
        intro init; simp only [List.foldl_cons]
        rw [ih (init + g hd), ih (0 + g hd)]; ring
  have houter : ∀ (lt : List ℕ) (v0 : List ℤ), v0.length = 56 →
      vec56Get (lt.foldl (fun v1 t =>
        if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 7 + t then
          let bv := betaFnL (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a)
          if bv == 0 then v1
          else
            (List.range (t + 1)).foldl (fun v2 p =>
              if (t - p) % 2 = 0 then
                let sv := sFnL a t p
                if sv == 0 then v2
                else
                  let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                  let val := mult * (bv * sv * sgn4 * (3 : ℤ) ^ (7 - t) *
                    (3 : ℤ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                  vec56Add v2 (toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)) val
              else v2) v1
        else v1) v0) c =
      vec56Get v0 c + lt.foldl (fun acc t =>
        acc + mult * (if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 7 + t then
          ∑ p ∈ Finset.range (t + 1),
            if (t - p) % 2 = 0 ∧ toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) = c then
              betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) * sFn a t p *
                (if (t - p) / 2 % 2 = 1 then (-1 : ℤ) else 1) * (3 : ℤ) ^ (7 - t) *
                (3 : ℤ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p))
            else 0
        else 0)) 0 := by
    intro lt
    induction lt with
    | nil => intro v0 _; simp
    | cons t tl ih =>
        intro v0 hv0
        simp only [List.foldl_cons]
        have hstep_len : (if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 7 + t then
          let bv := betaFnL (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a)
          if bv == 0 then v0
          else
            (List.range (t + 1)).foldl (fun v2 p =>
              if (t - p) % 2 = 0 then
                let sv := sFnL a t p
                if sv == 0 then v2
                else
                  let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                  let val := mult * (bv * sv * sgn4 * (3 : ℤ) ^ (7 - t) *
                    (3 : ℤ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                  vec56Add v2 (toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)) val
              else v2) v0
        else v0).length = 56 := by
          dsimp only; split_ifs
          · exact hv0
          · rw [foldl_len_preserve _ _ (fun v2 p => by simp only [apply_ite List.length, vec56Add_len, ite_self]), hv0]
          · exact hv0
        rw [ih _ hstep_len, hshift_sum tl _ (0 + _)]
        by_cases hcond : a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 7 + t
        · simp only [hcond, and_self, ↓reduceIte]
          rw [betaFnL_eq]
          by_cases hbv : betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) = 0
          · simp only [hbv, beq_self_eq_true, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero,
              mul_zero, zero_add]
          · have hbv_b : (betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) == 0) = false :=
              beq_false_of_ne hbv
            simp only [hbv_b, Bool.false_eq_true, ↓reduceIte]
            have hinner : ∀ (lp : List ℕ) (v1 : List ℤ), v1.length = 56 →
                vec56Get (lp.foldl (fun v2 p =>
                  if (t - p) % 2 = 0 then
                    let sv := sFnL a t p
                    if sv == 0 then v2
                    else
                      let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                      let val := mult * (betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) *
                        sv * sgn4 * (3 : ℤ) ^ (7 - t) *
                        (3 : ℤ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                      vec56Add v2 (toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)) val
                  else v2) v1) c =
                vec56Get v1 c + lp.foldl (fun acc p =>
                  acc + mult * (if (t - p) % 2 = 0 ∧ toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) = c then
                    betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) * sFn a t p *
                      (if (t - p) / 2 % 2 = 1 then (-1 : ℤ) else 1) * (3 : ℤ) ^ (7 - t) *
                      (3 : ℤ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p))
                  else 0)) 0 := by
              intro lp
              induction lp with
              | nil => intro v1 _; simp
              | cons p tlp ihp =>
                  intro v1 hv1; simp only [List.foldl_cons]
                  have hplen : (if (t - p) % 2 = 0 then
                    let sv := sFnL a t p
                    if sv == 0 then v1
                    else
                      let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                      let val := mult * (betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) *
                        sv * sgn4 * (3 : ℤ) ^ (7 - t) *
                        (3 : ℤ) ^ (7 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                      vec56Add v1 (toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)) val
                  else v1).length = 56 := by simp only [apply_ite List.length, vec56Add_len, hv1, ite_self]
                  rw [ihp _ hplen, hshift_sum tlp _ (0 + _)]
                  by_cases he : (t - p) % 2 = 0
                  · simp only [he, true_and, ↓reduceIte, sFnL_eq]
                    by_cases hsv : sFn a t p = 0
                    · simp only [hsv, beq_self_eq_true, ↓reduceIte, mul_zero, zero_mul, ite_self, zero_add]
                    · have hsv_b : (sFn a t p == 0) = false := beq_false_of_ne hsv
                      simp only [hsv_b, Bool.false_eq_true, ↓reduceIte, vec56Get_add hv1]
                      by_cases hc : toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) = c
                      · have hc' : c = toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) := hc.symm
                        rw [ite_eq_left_iff.mpr (fun h => absurd hc' h), ite_eq_left_iff.mpr (fun h => absurd hc h)]; ring
                      · have hc' : c ≠ toC7 (7 - (k + ir + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) := Ne.symm hc
                        rw [ite_eq_right_iff.mpr (fun h => absurd h hc'), ite_eq_right_iff.mpr (fun h => absurd h hc)]; ring
                  · simp only [he, false_and, ↓reduceIte, mul_zero, zero_add]
            rw [hinner _ v0 hv0, Finset.mul_sum, range_sum_eq_foldl]; ring
        · simp only [hcond, ↓reduceIte, mul_zero, zero_add]
  exact houter (List.range 8) v hv

/-- Accumulate `mult * terw6CoeffZ K rhoNum a k ir jr` across all 56 columns in ONE pass over `(t, p)`. -/
def accTerw6Entry (K rhoNum a k ir jr : ℕ) (mult : ℤ) (v : List ℤ) : List ℤ :=
  let i := k + ir
  let j := k + jr
  let alpha100 : ℤ := 100 + (rhoNum : ℤ)
  (List.range 7).foldl (fun v1 t =>
    if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ 6 + t then
      let bv := betaFnL (i - a) (j - a) (k - a) (6 - a) (t - a)
      if bv == 0 then v1
      else
        (List.range (t + 1)).foldl (fun v2 p =>
          if (t - p) % 2 = 0 then
            let sv := sFnL a t p
            if sv == 0 then v2
            else
              let m1 := p; let m2 := i - t; let m3 := j - t; let m4 := t - p
              let sgn4 : ℤ := if (m4 / 2) % 2 = 1 then -1 else 1
              let trFacScaled : ℤ :=
                if m2 = 0 ∧ m3 = 0 ∧ m4 = 0 then alpha100 * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))
              let val := mult * (8 * trFacScaled * bv * sv * sgn4 * (3 : ℤ) ^ (6 - t) *
                (3 : ℤ) ^ (6 - (m1 + m2 + m3)) * (6 : ℤ) ^ (6 - m4))
              vec56Add v2 (toC7 (6 - (i + j - t) + 1, p, i - t, j - t, t - p)) val
          else v2) v1
    else v1) v

lemma accTerw6Entry_len (K rhoNum a k ir jr : ℕ) (mult : ℤ) (v : List ℤ) :
    (accTerw6Entry K rhoNum a k ir jr mult v).length = v.length := by
  unfold accTerw6Entry
  apply foldl_len_preserve
  intro v1 t
  dsimp only
  split_ifs
  · rfl
  · exact foldl_len_preserve _ _ (fun v2 p => by simp only [apply_ite List.length, vec56Add_len, ite_self]) v1
  · rfl

lemma vec56Get_accTerw6Entry (K rhoNum a k ir jr : ℕ) (mult : ℤ) {v : List ℤ} (hv : v.length = 56) (c : Fin 56) :
    vec56Get (accTerw6Entry K rhoNum a k ir jr mult v) c =
      vec56Get v c + mult * terw6CoeffZ K rhoNum a k ir jr c := by
  unfold accTerw6Entry terw6CoeffZ
  simp only [Finset.mul_sum]
  rw [range_sum_eq_foldl]
  have hshift_sum : ∀ (l : List ℕ) (g : ℕ → ℤ) (init : ℤ),
      l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
    intro l g
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
        intro init; simp only [List.foldl_cons]
        rw [ih (init + g hd), ih (0 + g hd)]; ring
  have houter : ∀ (lt : List ℕ) (v0 : List ℤ), v0.length = 56 →
      vec56Get (lt.foldl (fun v1 t =>
        if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 6 + t then
          let bv := betaFnL (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a)
          if bv == 0 then v1
          else
            (List.range (t + 1)).foldl (fun v2 p =>
              if (t - p) % 2 = 0 then
                let sv := sFnL a t p
                if sv == 0 then v2
                else
                  let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                  let trFacScaled : ℤ :=
                    if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
                      (100 + (rhoNum : ℤ)) * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))
                  let val := mult * (8 * trFacScaled * bv * sv * sgn4 * (3 : ℤ) ^ (6 - t) *
                    (3 : ℤ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                  vec56Add v2 (toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p)) val
              else v2) v1
        else v1) v0) c =
      vec56Get v0 c + lt.foldl (fun acc t =>
        acc + mult * (if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 6 + t then
          ∑ p ∈ Finset.range (t + 1),
            if (t - p) % 2 = 0 ∧ toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p) = c then
              8 * (if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
                    (100 + (rhoNum : ℤ)) * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))) *
                betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) * sFn a t p *
                (if (t - p) / 2 % 2 = 1 then (-1 : ℤ) else 1) * (3 : ℤ) ^ (6 - t) *
                (3 : ℤ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p))
            else 0
        else 0)) 0 := by
    intro lt
    induction lt with
    | nil => intro v0 _; simp
    | cons t tl ih =>
        intro v0 hv0
        simp only [List.foldl_cons]
        have hstep_len : (if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 6 + t then
          let bv := betaFnL (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a)
          if bv == 0 then v0
          else
            (List.range (t + 1)).foldl (fun v2 p =>
              if (t - p) % 2 = 0 then
                let sv := sFnL a t p
                if sv == 0 then v2
                else
                  let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                  let trFacScaled : ℤ :=
                    if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
                      (100 + (rhoNum : ℤ)) * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))
                  let val := mult * (8 * trFacScaled * bv * sv * sgn4 * (3 : ℤ) ^ (6 - t) *
                    (3 : ℤ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                  vec56Add v2 (toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p)) val
              else v2) v0
        else v0).length = 56 := by
          dsimp only; split_ifs
          · exact hv0
          · rw [foldl_len_preserve _ _ (fun v2 p => by simp only [apply_ite List.length, vec56Add_len, ite_self]), hv0]
          · exact hv0
        rw [ih _ hstep_len, hshift_sum tl _ (0 + _)]
        by_cases hcond : a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ k + ir + (k + jr) ≤ 6 + t
        · simp only [hcond, and_self, ↓reduceIte]
          rw [betaFnL_eq]
          by_cases hbv : betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) = 0
          · simp only [hbv, beq_self_eq_true, ↓reduceIte, mul_zero, zero_mul, ite_self,
              Finset.sum_const_zero, zero_add]
          · have hbv_b : (betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) == 0) = false :=
              beq_false_of_ne hbv
            simp only [hbv_b, Bool.false_eq_true, ↓reduceIte]
            have hinner : ∀ (lp : List ℕ) (v1 : List ℤ), v1.length = 56 →
                vec56Get (lp.foldl (fun v2 p =>
                  if (t - p) % 2 = 0 then
                    let sv := sFnL a t p
                    if sv == 0 then v2
                    else
                      let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                      let trFacScaled : ℤ :=
                        if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
                          (100 + (rhoNum : ℤ)) * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))
                      let val := mult * (8 * trFacScaled *
                        betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) *
                        sv * sgn4 * (3 : ℤ) ^ (6 - t) *
                        (3 : ℤ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                      vec56Add v2 (toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p)) val
                  else v2) v1) c =
                vec56Get v1 c + lp.foldl (fun acc p =>
                  acc + mult * (if (t - p) % 2 = 0 ∧ toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p) = c then
                    8 * (if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
                          (100 + (rhoNum : ℤ)) * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))) *
                      betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) * sFn a t p *
                      (if (t - p) / 2 % 2 = 1 then (-1 : ℤ) else 1) * (3 : ℤ) ^ (6 - t) *
                      (3 : ℤ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p))
                  else 0)) 0 := by
              intro lp
              induction lp with
              | nil => intro v1 _; simp
              | cons p tlp ihp =>
                  intro v1 hv1; simp only [List.foldl_cons]
                  have hplen : (if (t - p) % 2 = 0 then
                    let sv := sFnL a t p
                    if sv == 0 then v1
                    else
                      let sgn4 : ℤ := if (t - p) / 2 % 2 = 1 then -1 else 1
                      let trFacScaled : ℤ :=
                        if k + ir - t = 0 ∧ k + jr - t = 0 ∧ t - p = 0 then
                          (100 + (rhoNum : ℤ)) * 64 - 200 * (K : ℤ) else -(200 * (K : ℤ))
                      let val := mult * (8 * trFacScaled *
                        betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) *
                        sv * sgn4 * (3 : ℤ) ^ (6 - t) *
                        (3 : ℤ) ^ (6 - (p + (k + ir - t) + (k + jr - t))) * (6 : ℤ) ^ (6 - (t - p)))
                      vec56Add v1 (toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p)) val
                  else v1).length = 56 := by simp only [apply_ite List.length, vec56Add_len, hv1, ite_self]
                  rw [ihp _ hplen, hshift_sum tlp _ (0 + _)]
                  by_cases he : (t - p) % 2 = 0
                  · simp only [he, true_and, ↓reduceIte, sFnL_eq]
                    by_cases hsv : sFn a t p = 0
                    · simp only [hsv, beq_self_eq_true, ↓reduceIte, mul_zero, zero_mul, ite_self, zero_add]
                    · have hsv_b : (sFn a t p == 0) = false := beq_false_of_ne hsv
                      simp only [hsv_b, Bool.false_eq_true, ↓reduceIte, vec56Get_add hv1]
                      by_cases hc : toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p) = c
                      · have hc' : c = toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p) := hc.symm
                        rw [ite_eq_left_iff.mpr (fun h => absurd hc' h), ite_eq_left_iff.mpr (fun h => absurd hc h)]; ring
                      · have hc' : c ≠ toC7 (6 - (k + ir + (k + jr) - t) + 1, p, k + ir - t, k + jr - t, t - p) := Ne.symm hc
                        rw [ite_eq_right_iff.mpr (fun h => absurd h hc'), ite_eq_right_iff.mpr (fun h => absurd h hc)]; ring
                  · simp only [he, false_and, ↓reduceIte, mul_zero, zero_add]
            rw [hinner _ v0 hv0, Finset.mul_sum, range_sum_eq_foldl]; ring
        · simp only [hcond, ↓reduceIte, mul_zero, zero_add]
  exact houter (List.range 7) v hv

/-- Single-pass proof-free `List ℤ` accumulator for the entire dual stationarity vector of `DualCert56`! -/
def dualStatList56 (cert : DualCert56) : List ℤ :=
  let v0 := vec56Add list56Zero (toC7 (7, 0, 0, 0, 0)) cert.nuTrace
  let v1 := (List.finRange 8).foldl (fun acc w => accLiftedEq cert.K (idemPattern w.1) (cert.nuIdem w) acc) v0
  let v2 := (List.finRange 7).foldl (fun acc w => accLiftedEq cert.K (klPattern 1 w.1) (cert.nuKl1E1 w) acc) v1
  let v3 := (List.finRange 5).foldl (fun acc w => accLiftedEq cert.K (klPattern 2 (w.1 + 1)) (cert.nuKl1E2 w) acc) v2
  let v4 := if cert.isPure then
      (List.finRange 5).foldl (fun acc k => vec56Add acc (pureZeroIndices k) (cert.nuPure k)) v3
    else v3
  let Kz : ℤ := (cert.K : ℤ)
  let trR100 : ℤ := 64 * (100 + (cert.rhoHiNum : ℤ)) - 200 * Kz
  let v5 := (List.finRange 8).foldl (fun acc w =>
    vec56Add acc (weightIdx7 w) (cert.lamA7 w * ((Nat.choose 7 w.1 : ℤ) * Kz ^ 2 * (128 * 7 * 10000)))) v4
  let v6 := (List.finRange 8).foldl (fun acc j =>
    (List.finRange 8).foldl (fun acc2 i =>
      vec56Add acc2 (weightIdx7 i) (cert.lamS7 j * ((-1 : ℤ) ^ i.1 * krawtchoukL j.1 i.1 7 *
        ((Nat.choose 7 i.1 : ℤ) * Kz ^ 2 * (7 * 10000))))) acc) v5
  let v7 := (List.finRange 6).foldl (fun acc j =>
    let j2 := j.1 + 2
    let acc1 := (List.finRange 8).foldl (fun acc2 i =>
      vec56Add acc2 (weightIdx7 i) (cert.lamKBA7 j * (Kz * (krawtchoukL j2 i.1 7 *
        ((Nat.choose 7 i.1 : ℤ) * Kz ^ 2 * (7 * 10000)))))) acc
    vec56Add acc1 (weightIdx7 ⟨j2, by omega⟩) (-(cert.lamKBA7 j * ((Nat.choose 7 j2 : ℤ) * Kz ^ 2 * (128 * 7 * 10000))))) v6
  let v8 := (List.finRange 7).foldl (fun acc j =>
    let acc0 := vec56Add acc (toC7 (7, 0, 0, 0, 0)) (cert.lamB6R j * (krawtchoukL j.1 0 6 * (2 * 7 * trR100 * trR100)))
    (List.finRange 6).foldl (fun acc2 i0 =>
      let i := i0.1 + 1
      vec56Add acc2 (weightIdx7 ⟨i, by omega⟩) (cert.lamB6R j * (krawtchoukL j.1 i 6 *
        (8 * ((7 - i : ℕ) : ℤ) * (Nat.choose 7 i : ℤ) * Kz ^ 2 * 10000)))) acc0) v7
  let v9 := (List.finRange 7).foldl (fun acc j =>
    let acc0 := vec56Add acc (toC7 (7, 0, 0, 0, 0)) (cert.lamS6R j * (krawtchoukL j.1 0 6 * (2 * 7 * trR100 * trR100)))
    (List.finRange 6).foldl (fun acc2 i0 =>
      let i := i0.1 + 1
      vec56Add acc2 (weightIdx7 ⟨i, by omega⟩) (cert.lamS6R j * ((-1 : ℤ) ^ i * krawtchoukL j.1 i 6 *
        (8 * ((7 - i : ℕ) : ℤ) * (Nat.choose 7 i : ℤ) * Kz ^ 2 * 10000)))) acc0) v8
  let v10 := if 0 < cert.rhoLoNum then
      let acc1 := vec56Add v9 (weightIdx7 ⟨1, by decide⟩) (cert.lamA1Lo * ((Nat.choose 7 1 : ℤ) * Kz ^ 2 * (128 * 7 * 10000)))
      vec56Add acc1 (toC7 (7, 0, 0, 0, 0)) (-(cert.lamA1Lo * (128 * 7 * Kz ^ 2 * (cert.rhoLoNum : ℤ) ^ 2)))
    else v9
  let v11 := if !cert.isPure then
      let acc1 := vec56Add v10 (toC7 (7, 0, 0, 0, 0)) (cert.lamA1Hi * (128 * 7 * 7 * Kz ^ 2 * (cert.rhoHiNum : ℤ) ^ 2))
      vec56Add acc1 (weightIdx7 ⟨1, by decide⟩) (-(cert.lamA1Hi * ((Nat.choose 7 1 : ℤ) * Kz ^ 2 * (128 * 7 * 10000))))
    else v10
  let v12 := (List.finRange 20).foldl (fun acc idx =>
    let ak := terw7Spec idx
    let sz := 7 + ak.1 - 2 * ak.2 + 1
    let B := cert.blk7 idx
    (List.finRange sz).foldl (fun acc1 ir =>
      (List.finRange sz).foldl (fun acc2 jr =>
        let z := B.Z ir jr
        if z == 0 then acc2 else accTerw7Entry ak.1 ak.2 ir.1 jr.1 z acc2) acc1) acc) v11
  (List.finRange 16).foldl (fun acc idx =>
    let ak := terw6Spec idx
    let sz := 6 + ak.1 - 2 * ak.2 + 1
    let B := cert.blk6 idx
    (List.finRange sz).foldl (fun acc1 ir =>
      (List.finRange sz).foldl (fun acc2 jr =>
        let z := B.Z ir jr
        if z == 0 then acc2 else accTerw6Entry cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 z acc2) acc1) acc) v12

/-- Generic foldl helper for plain `List ℤ` with length preservation! -/
private lemma vec56Get_foldl_finRange {m : ℕ} (step : List ℤ → Fin m → List ℤ) (g : Fin m → ℤ)
    (c : Fin 56)
    (hlen : ∀ v x, (step v x).length = v.length)
    (hstep : ∀ v x, v.length = 56 → vec56Get (step v x) c = vec56Get v c + g x)
    {v0 : List ℤ} (hv0 : v0.length = 56) :
    vec56Get ((List.finRange m).foldl step v0) c = vec56Get v0 c + ∑ x : Fin m, g x := by
  have hgen : ∀ (l : List (Fin m)) (v : List ℤ), v.length = 56 →
      vec56Get (l.foldl step v) c = vec56Get v c + (l.map g).sum := by
    intro l
    induction l with
    | nil => intro v _; simp
    | cons hd tl ih =>
        intro v hv
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih _ (by rw [hlen, hv]), hstep v hd hv]; ring
  rw [hgen _ v0 hv0, ← Fin.sum_univ_def]

lemma dualStatList56_len (cert : DualCert56) : (dualStatList56 cert).length = 56 := by
  unfold dualStatList56
  have hl0 : (vec56Add list56Zero (toC7 (7, 0, 0, 0, 0)) cert.nuTrace).length = 56 := by
    simp [vec56Add_len, list56Zero]
  rw [foldl_len_preserve _ _ (fun _ idx => foldl_len_preserve _ _ (fun _ _ =>
    foldl_len_preserve _ _ (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self]) _) _)]
  rw [foldl_len_preserve _ _ (fun _ idx => foldl_len_preserve _ _ (fun _ _ =>
    foldl_len_preserve _ _ (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self]) _) _)]
  have hl11 : ∀ v : List ℤ, (if !cert.isPure then
      vec56Add (vec56Add v (toC7 (7, 0, 0, 0, 0)) (cert.lamA1Hi * (128 * 7 * 7 * (cert.K : ℤ) ^ 2 * (cert.rhoHiNum : ℤ) ^ 2)))
        (weightIdx7 ⟨1, by decide⟩) (-(cert.lamA1Hi * ((Nat.choose 7 1 : ℤ) * (cert.K : ℤ) ^ 2 * (128 * 7 * 10000))))
    else v).length = v.length := fun v => by split_ifs <;> simp [vec56Add_len]
  have hl10 : ∀ v : List ℤ, (if 0 < cert.rhoLoNum then
      vec56Add (vec56Add v (weightIdx7 ⟨1, by decide⟩) (cert.lamA1Lo * ((Nat.choose 7 1 : ℤ) * (cert.K : ℤ) ^ 2 * (128 * 7 * 10000))))
        (toC7 (7, 0, 0, 0, 0)) (-(cert.lamA1Lo * (128 * 7 * (cert.K : ℤ) ^ 2 * (cert.rhoLoNum : ℤ) ^ 2)))
    else v).length = v.length := fun v => by split_ifs <;> simp [vec56Add_len]
  have hl4 : ∀ v : List ℤ, (if cert.isPure then
      (List.finRange 5).foldl (fun acc k => vec56Add acc (pureZeroIndices k) (cert.nuPure k)) v
    else v).length = v.length := fun v => by
      split_ifs
      · exact foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..) v
      · rfl
  dsimp only
  rw [hl11, hl10]
  rw [foldl_len_preserve _ _ (fun _ _ => by rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), vec56Add_len])]
  rw [foldl_len_preserve _ _ (fun _ _ => by rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), vec56Add_len])]
  rw [foldl_len_preserve _ _ (fun _ _ => by rw [vec56Add_len, foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..)])]
  rw [foldl_len_preserve _ _ (fun _ _ => foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..) _)]
  rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..)]
  rw [hl4]
  rw [foldl_len_preserve _ _ (fun _ _ => accLiftedEq_len ..)]
  rw [foldl_len_preserve _ _ (fun _ _ => accLiftedEq_len ..)]
  rw [foldl_len_preserve _ _ (fun _ _ => accLiftedEq_len ..)]
  exact hl0

/-- **Exact Bridge Theorem**: `vec56Get (dualStatList56 cert) c = dualStationarityZ cert c`! -/
theorem vec56Get_dualStatList56 (cert : DualCert56) (c : Fin 56) :
    vec56Get (dualStatList56 cert) c = dualStationarityZ cert c := by
  -- Pre-establish the length-56 invariants for every stage `v0 .. v12`
  let v0 := vec56Add list56Zero (toC7 (7, 0, 0, 0, 0)) cert.nuTrace
  let v1 := (List.finRange 8).foldl (fun acc w => accLiftedEq cert.K (idemPattern w.1) (cert.nuIdem w) acc) v0
  let v2 := (List.finRange 7).foldl (fun acc w => accLiftedEq cert.K (klPattern 1 w.1) (cert.nuKl1E1 w) acc) v1
  let v3 := (List.finRange 5).foldl (fun acc w => accLiftedEq cert.K (klPattern 2 (w.1 + 1)) (cert.nuKl1E2 w) acc) v2
  let v4 := if cert.isPure then
      (List.finRange 5).foldl (fun acc k => vec56Add acc (pureZeroIndices k) (cert.nuPure k)) v3
    else v3
  let Kz : ℤ := (cert.K : ℤ)
  let trR100 : ℤ := 64 * (100 + (cert.rhoHiNum : ℤ)) - 200 * Kz
  let v5 := (List.finRange 8).foldl (fun acc w =>
    vec56Add acc (weightIdx7 w) (cert.lamA7 w * ((Nat.choose 7 w.1 : ℤ) * Kz ^ 2 * (128 * 7 * 10000)))) v4
  let v6 := (List.finRange 8).foldl (fun acc j =>
    (List.finRange 8).foldl (fun acc2 i =>
      vec56Add acc2 (weightIdx7 i) (cert.lamS7 j * ((-1 : ℤ) ^ i.1 * krawtchoukL j.1 i.1 7 *
        ((Nat.choose 7 i.1 : ℤ) * Kz ^ 2 * (7 * 10000))))) acc) v5
  let v7 := (List.finRange 6).foldl (fun acc j =>
    let j2 := j.1 + 2
    let acc1 := (List.finRange 8).foldl (fun acc2 i =>
      vec56Add acc2 (weightIdx7 i) (cert.lamKBA7 j * (Kz * (krawtchoukL j2 i.1 7 *
        ((Nat.choose 7 i.1 : ℤ) * Kz ^ 2 * (7 * 10000)))))) acc
    vec56Add acc1 (weightIdx7 ⟨j2, by omega⟩) (-(cert.lamKBA7 j * ((Nat.choose 7 j2 : ℤ) * Kz ^ 2 * (128 * 7 * 10000))))) v6
  let v8 := (List.finRange 7).foldl (fun acc j =>
    let acc0 := vec56Add acc (toC7 (7, 0, 0, 0, 0)) (cert.lamB6R j * (krawtchoukL j.1 0 6 * (2 * 7 * trR100 * trR100)))
    (List.finRange 6).foldl (fun acc2 i0 =>
      let i := i0.1 + 1
      vec56Add acc2 (weightIdx7 ⟨i, by omega⟩) (cert.lamB6R j * (krawtchoukL j.1 i 6 *
        (8 * ((7 - i : ℕ) : ℤ) * (Nat.choose 7 i : ℤ) * Kz ^ 2 * 10000)))) acc0) v7
  let v9 := (List.finRange 7).foldl (fun acc j =>
    let acc0 := vec56Add acc (toC7 (7, 0, 0, 0, 0)) (cert.lamS6R j * (krawtchoukL j.1 0 6 * (2 * 7 * trR100 * trR100)))
    (List.finRange 6).foldl (fun acc2 i0 =>
      let i := i0.1 + 1
      vec56Add acc2 (weightIdx7 ⟨i, by omega⟩) (cert.lamS6R j * ((-1 : ℤ) ^ i * krawtchoukL j.1 i 6 *
        (8 * ((7 - i : ℕ) : ℤ) * (Nat.choose 7 i : ℤ) * Kz ^ 2 * 10000)))) acc0) v8
  let v10 := if 0 < cert.rhoLoNum then
      let acc1 := vec56Add v9 (weightIdx7 ⟨1, by decide⟩) (cert.lamA1Lo * ((Nat.choose 7 1 : ℤ) * Kz ^ 2 * (128 * 7 * 10000)))
      vec56Add acc1 (toC7 (7, 0, 0, 0, 0)) (-(cert.lamA1Lo * (128 * 7 * Kz ^ 2 * (cert.rhoLoNum : ℤ) ^ 2)))
    else v9
  let v11 := if !cert.isPure then
      let acc1 := vec56Add v10 (toC7 (7, 0, 0, 0, 0)) (cert.lamA1Hi * (128 * 7 * 7 * Kz ^ 2 * (cert.rhoHiNum : ℤ) ^ 2))
      vec56Add acc1 (weightIdx7 ⟨1, by decide⟩) (-(cert.lamA1Hi * ((Nat.choose 7 1 : ℤ) * Kz ^ 2 * (128 * 7 * 10000))))
    else v10
  let v12 := (List.finRange 20).foldl (fun acc idx =>
    let ak := terw7Spec idx
    let sz := 7 + ak.1 - 2 * ak.2 + 1
    let B := cert.blk7 idx
    (List.finRange sz).foldl (fun acc1 ir =>
      (List.finRange sz).foldl (fun acc2 jr =>
        let z := B.Z ir jr
        if z == 0 then acc2 else accTerw7Entry ak.1 ak.2 ir.1 jr.1 z acc2) acc1) acc) v11
  have hl0 : v0.length = 56 := by simp [v0, vec56Add_len, list56Zero]
  have hl1 : v1.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => accLiftedEq_len ..), hl0]
  have hl2 : v2.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => accLiftedEq_len ..), hl1]
  have hl3 : v3.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => accLiftedEq_len ..), hl2]
  have hl4 : v4.length = 56 := by
    simp only [v4]; split_ifs
    · rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), hl3]
    · exact hl3
  have hl5 : v5.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), hl4]
  have hl6 : v6.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..) _), hl5]
  have hl7 : v7.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => by rw [vec56Add_len, foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..)]), hl6]
  have hl8 : v8.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => by rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), vec56Add_len]), hl7]
  have hl9 : v9.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ _ => by rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), vec56Add_len]), hl8]
  have hl10 : v10.length = 56 := by
    simp only [v10]; split_ifs
    · rw [vec56Add_len, vec56Add_len, hl9]
    · exact hl9
  have hl11 : v11.length = 56 := by
    simp only [v11]; split_ifs
    · rw [vec56Add_len, vec56Add_len, hl10]
    · exact hl10
  have hl12 : v12.length = 56 := by
    rw [foldl_len_preserve _ _ (fun _ idx =>
      foldl_len_preserve _ _ (fun _ _ =>
        foldl_len_preserve _ _ (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self]) _) _), hl11]
  -- Now unwind `dualStatList56 cert` step by step!
  change vec56Get ((List.finRange 16).foldl (fun acc idx =>
    let ak := terw6Spec idx
    let sz := 6 + ak.1 - 2 * ak.2 + 1
    let B := cert.blk6 idx
    (List.finRange sz).foldl (fun acc1 ir =>
      (List.finRange sz).foldl (fun acc2 jr =>
        let z := B.Z ir jr
        if z == 0 then acc2 else accTerw6Entry cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 z acc2) acc1) acc) v12) c = _
  rw [vec56Get_foldl_finRange _ (fun idx : Fin 16 =>
    let ak := terw6Spec idx
    ∑ ir : Fin (6 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (6 + ak.1 - 2 * ak.2 + 1),
      (cert.blk6 idx).Z ir jr * terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c) c
    (fun _ idx => foldl_len_preserve _ _ (fun _ _ =>
      foldl_len_preserve _ _ (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self]) _) _)
    (fun v idx hv => by
      let ak := terw6Spec idx
      let sz := 6 + ak.1 - 2 * ak.2 + 1
      exact vec56Get_foldl_finRange _ (fun ir : Fin sz =>
        ∑ jr : Fin sz, (cert.blk6 idx).Z ir jr * terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c) c
        (fun _ _ => foldl_len_preserve _ _ (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self]) _)
        (fun v1 ir hv1 =>
          vec56Get_foldl_finRange _ (fun jr : Fin sz =>
            (cert.blk6 idx).Z ir jr * terw6CoeffZ cert.K cert.rhoHiNum ak.1 ak.2 ir.1 jr.1 c) c
            (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self])
            (fun v2 jr hv2 => by
              by_cases hz : (cert.blk6 idx).Z ir jr = 0
              · rw [hz]; simp
              · have hzb : ((cert.blk6 idx).Z ir jr == 0) = false := beq_false_of_ne hz
                simp only [hzb, Bool.false_eq_true, ↓reduceIte, vec56Get_accTerw6Entry _ _ _ _ _ _ _ hv2]; rfl) hv1) hv) hl12]
  simp only [v12]
  rw [vec56Get_foldl_finRange _ (fun idx : Fin 20 =>
    let ak := terw7Spec idx
    ∑ ir : Fin (7 + ak.1 - 2 * ak.2 + 1), ∑ jr : Fin (7 + ak.1 - 2 * ak.2 + 1),
      (cert.blk7 idx).Z ir jr * terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c) c
    (fun _ idx => foldl_len_preserve _ _ (fun _ _ =>
      foldl_len_preserve _ _ (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self]) _) _)
    (fun v idx hv => by
      let ak := terw7Spec idx
      let sz := 7 + ak.1 - 2 * ak.2 + 1
      exact vec56Get_foldl_finRange _ (fun ir : Fin sz =>
        ∑ jr : Fin sz, (cert.blk7 idx).Z ir jr * terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c) c
        (fun _ _ => foldl_len_preserve _ _ (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self]) _)
        (fun v1 ir hv1 =>
          vec56Get_foldl_finRange _ (fun jr : Fin sz =>
            (cert.blk7 idx).Z ir jr * terw7CoeffZ ak.1 ak.2 ir.1 jr.1 c) c
            (fun _ _ => by simp only [apply_ite List.length, vec56Add_len, accTerw7Entry_len, accTerw6Entry_len, ite_self])
            (fun v2 jr hv2 => by
              by_cases hz : (cert.blk7 idx).Z ir jr = 0
              · rw [hz]; simp
              · have hzb : ((cert.blk7 idx).Z ir jr == 0) = false := beq_false_of_ne hz
                simp only [hzb, Bool.false_eq_true, ↓reduceIte, vec56Get_accTerw7Entry _ _ _ _ _ hv2]; rfl) hv1) hv) hl11]
  have hv11_get : vec56Get v11 c = vec56Get v10 c +
      if !cert.isPure then cert.lamA1Hi * a1HiRowZ cert.K cert.rhoHiNum c else 0 := by
    simp only [v11]
    cases cert.isPure
    · simp only [Bool.not_false, ↓reduceIte]
      rw [vec56Get_add (by rw [vec56Add_len, hl10]), vec56Get_add hl10, weightIdx7_eq]
      unfold a1HiRowZ a7RowZ; split_ifs <;> ring
    · simp
  have hv10_get : vec56Get v10 c = vec56Get v9 c +
      if 0 < cert.rhoLoNum then cert.lamA1Lo * a1LoRowZ cert.K cert.rhoLoNum c else 0 := by
    simp only [v10]
    by_cases h : 0 < cert.rhoLoNum
    · simp only [h, ↓reduceIte]
      rw [vec56Get_add (by rw [vec56Add_len, hl9]), vec56Get_add hl9, weightIdx7_eq]
      unfold a1LoRowZ a7RowZ; split_ifs <;> ring
    · simp [h]
  rw [hv11_get, hv10_get]
  simp only [v9]
  rw [vec56Get_foldl_finRange _ (fun j : Fin 7 => cert.lamS6R j * s6rRowZ cert.K cert.rhoHiNum j.1 c) c
    (fun _ _ => by rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), vec56Add_len])
    (fun v j hv => by
      rw [vec56Get_foldl_finRange _ (fun i0 : Fin 6 =>
        cert.lamS6R j * ((-1 : ℤ) ^ (i0.1 + 1) * krawtchouk j.1 (i0.1 + 1) 6 *
          ar6Div64RowZ cert.K cert.rhoHiNum (i0.1 + 1) c)) c
        (fun _ _ => vec56Add_len ..)
        (fun v1 i0 hv1 => by
          rw [vec56Get_add hv1, weightIdx7_eq, krawtchoukL_eq]
          unfold ar6Div64RowZ
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          split_ifs <;> ring) (by rw [vec56Add_len, hv])]
      rw [vec56Get_add hv, krawtchoukL_eq]
      unfold s6rRowZ
      rw [Finset.sum_range_succ']
      have hfin6 : (∑ x ∈ Finset.range 6, (-1 : ℤ) ^ (x + 1) * krawtchouk j.1 (x + 1) 6 *
          ar6Div64RowZ cert.K cert.rhoHiNum (x + 1) c) =
          ∑ i0 : Fin 6, (-1 : ℤ) ^ (i0.1 + 1) * krawtchouk j.1 (i0.1 + 1) 6 *
            ar6Div64RowZ cert.K cert.rhoHiNum (i0.1 + 1) c := (Fin.sum_univ_eq_sum_range _ 6).symm
      rw [hfin6, mul_add (cert.lamS6R j), Finset.mul_sum]
      unfold ar6Div64RowZ
      simp only [↓reduceIte, pow_zero, one_mul]
      split_ifs <;> ring) hl8]
  simp only [v8]
  rw [vec56Get_foldl_finRange _ (fun j : Fin 7 => cert.lamB6R j * b6rRowZ cert.K cert.rhoHiNum j.1 c) c
    (fun _ _ => by rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), vec56Add_len])
    (fun v j hv => by
      rw [vec56Get_foldl_finRange _ (fun i0 : Fin 6 =>
        cert.lamB6R j * (krawtchouk j.1 (i0.1 + 1) 6 *
          ar6Div64RowZ cert.K cert.rhoHiNum (i0.1 + 1) c)) c
        (fun _ _ => vec56Add_len ..)
        (fun v1 i0 hv1 => by
          rw [vec56Get_add hv1, weightIdx7_eq, krawtchoukL_eq]
          unfold ar6Div64RowZ
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          split_ifs <;> ring) (by rw [vec56Add_len, hv])]
      rw [vec56Get_add hv, krawtchoukL_eq]
      unfold b6rRowZ
      rw [Finset.sum_range_succ']
      have hfin6 : (∑ x ∈ Finset.range 6, krawtchouk j.1 (x + 1) 6 *
          ar6Div64RowZ cert.K cert.rhoHiNum (x + 1) c) =
          ∑ i0 : Fin 6, krawtchouk j.1 (i0.1 + 1) 6 *
            ar6Div64RowZ cert.K cert.rhoHiNum (i0.1 + 1) c := (Fin.sum_univ_eq_sum_range _ 6).symm
      rw [hfin6, mul_add (cert.lamB6R j), Finset.mul_sum]
      unfold ar6Div64RowZ
      simp only [↓reduceIte]
      split_ifs <;> ring) hl7]
  simp only [v7]
  rw [vec56Get_foldl_finRange _ (fun j : Fin 6 => cert.lamKBA7 j * kba7RowZ cert.K (j.1 + 2) c) c
    (fun _ _ => by rw [vec56Add_len, foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..)])
    (fun v j hv => by
      rw [vec56Get_add (by rw [foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..), hv]), weightIdx7_eq]
      rw [vec56Get_foldl_finRange _ (fun i : Fin 8 =>
        cert.lamKBA7 j * ((cert.K : ℤ) * (krawtchouk (j.1 + 2) i.1 7 *
          (if c = toC7 (7 - i.1, 0, 0, i.1, 0) then (Nat.choose 7 i.1 : ℤ) * (cert.K : ℤ) ^ 2 * (7 * 10000) else 0)))) c
        (fun _ _ => vec56Add_len ..)
        (fun v1 i hv1 => by
          rw [vec56Get_add hv1, weightIdx7_eq, krawtchoukL_eq]
          split_ifs <;> ring) hv]
      unfold kba7RowZ a7RowZ
      have hfin8 : (∑ i ∈ Finset.range 8, krawtchouk (j.1 + 2) i 7 *
          (if c = toC7 (7 - i, 0, 0, i, 0) then (Nat.choose 7 i : ℤ) * (cert.K : ℤ) ^ 2 * (7 * 10000) else 0)) =
          ∑ i : Fin 8, krawtchouk (j.1 + 2) i.1 7 *
            (if c = toC7 (7 - i.1, 0, 0, i.1, 0) then (Nat.choose 7 i.1 : ℤ) * (cert.K : ℤ) ^ 2 * (7 * 10000) else 0) :=
        (Fin.sum_univ_eq_sum_range _ 8).symm
      rw [hfin8, mul_sub, Finset.mul_sum, Finset.mul_sum]
      split_ifs <;> ring) hl6]
  simp only [v6]
  rw [vec56Get_foldl_finRange _ (fun j : Fin 8 => cert.lamS7 j * s7RowZ cert.K j.1 c) c
    (fun _ _ => foldl_len_preserve _ _ (fun _ _ => vec56Add_len ..) _)
    (fun v j hv => by
      rw [vec56Get_foldl_finRange _ (fun i : Fin 8 =>
        cert.lamS7 j * ((-1 : ℤ) ^ i.1 * krawtchouk j.1 i.1 7 *
          (if c = toC7 (7 - i.1, 0, 0, i.1, 0) then (Nat.choose 7 i.1 : ℤ) * (cert.K : ℤ) ^ 2 * (7 * 10000) else 0))) c
        (fun _ _ => vec56Add_len ..)
        (fun v1 i hv1 => by
          rw [vec56Get_add hv1, weightIdx7_eq, krawtchoukL_eq]
          split_ifs <;> ring) hv]
      unfold s7RowZ
      have hfin8 : (∑ i ∈ Finset.range 8, (-1 : ℤ) ^ i * krawtchouk j.1 i 7 *
          (if c = toC7 (7 - i, 0, 0, i, 0) then (Nat.choose 7 i : ℤ) * (cert.K : ℤ) ^ 2 * (7 * 10000) else 0)) =
          ∑ i : Fin 8, (-1 : ℤ) ^ i.1 * krawtchouk j.1 i.1 7 *
            (if c = toC7 (7 - i.1, 0, 0, i.1, 0) then (Nat.choose 7 i.1 : ℤ) * (cert.K : ℤ) ^ 2 * (7 * 10000) else 0) :=
        (Fin.sum_univ_eq_sum_range _ 8).symm
      rw [hfin8, Finset.mul_sum]) hl5]
  simp only [v5]
  rw [vec56Get_foldl_finRange _ (fun w : Fin 8 => cert.lamA7 w * a7RowZ cert.K w.1 c) c
    (fun _ _ => vec56Add_len ..)
    (fun v w hv => by rw [vec56Get_add hv, weightIdx7_eq]; unfold a7RowZ; split_ifs <;> ring) hl4]
  have hv4_get : vec56Get v4 c = vec56Get v3 c +
      if cert.isPure then ∑ k : Fin 5, if c = pureZeroIndices k then cert.nuPure k else 0 else 0 := by
    simp only [v4]
    cases cert.isPure
    · simp
    · simp only [↓reduceIte]
      exact vec56Get_foldl_finRange _ (fun k : Fin 5 => if c = pureZeroIndices k then cert.nuPure k else 0) c
        (fun _ _ => vec56Add_len ..)
        (fun acc k hacc => vec56Get_add hacc (pureZeroIndices k) c (cert.nuPure k)) hl3
  rw [hv4_get]
  simp only [v3]
  rw [vec56Get_foldl_finRange _ (fun w : Fin 5 => cert.nuKl1E2 w * liftedEqRowZ cert.K (klPattern 2 (w.1 + 1)) c) c
    (fun _ _ => accLiftedEq_len ..)
    (fun acc w hacc => vec56Get_accLiftedEq cert.K (klPattern 2 (w.1 + 1)) (cert.nuKl1E2 w) hacc c) hl2]
  simp only [v2]
  rw [vec56Get_foldl_finRange _ (fun w : Fin 7 => cert.nuKl1E1 w * liftedEqRowZ cert.K (klPattern 1 w.1) c) c
    (fun _ _ => accLiftedEq_len ..)
    (fun acc w hacc => vec56Get_accLiftedEq cert.K (klPattern 1 w.1) (cert.nuKl1E1 w) hacc c) hl1]
  simp only [v1]
  rw [vec56Get_foldl_finRange _ (fun w : Fin 8 => cert.nuIdem w * liftedEqRowZ cert.K (idemPattern w.1) c) c
    (fun _ _ => accLiftedEq_len ..)
    (fun acc w hacc => vec56Get_accLiftedEq cert.K (idemPattern w.1) (cert.nuIdem w) hacc c) hl0]
  simp only [v0]
  rw [vec56Get_add (by simp [list56Zero]), vec56Get_zero]
  unfold dualStationarityZ
  ring

/-- Fast single-pass proof-free boolean check that all 56 stationarity residuals equal `0`. -/
def checkDualStatFast (cert : DualCert56) : Bool :=
  (dualStatList56 cert).all (fun x => x == 0)

theorem checkDualStatFast_sound {cert : DualCert56} (h : checkDualStatFast cert = true) :
    (List.finRange 56).all (fun c => dualStationarityZ cert c == 0) = true := by
  rw [List.all_eq_true]
  intro c _
  rw [← vec56Get_dualStatList56 cert c, beq_iff_eq]
  unfold checkDualStatFast at h
  have hall := List.all_eq_true.mp h
  have hlen : c.1 < (dualStatList56 cert).length := by rw [dualStatList56_len]; exact c.2
  have hget : vec56Get (dualStatList56 cert) c = (dualStatList56 cert)[c.1]'hlen := by
    unfold vec56Get
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rw [hget]
  exact beq_iff_eq.mp (hall _ (List.getElem_mem hlen))

end OqpA49
