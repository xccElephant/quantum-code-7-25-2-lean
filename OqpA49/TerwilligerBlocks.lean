import OqpA49.TerwilligerKernel

/-!
# First-Principles Proof of Positive Semidefiniteness for All 36 Terwilliger Blocks

Constructs the explicit `{0, 1, -1}` Gijswijt–Schrijver–Tanaka highest-weight vectors
`gstVec n a k i = e_-^{⊗ a} ⊗ ψ^{⊗ (k - a)} ⊗ d_{i - k}` on `PauliStr n` and proves:
* Exact combinatorial factorization of `⟨gstVec i, K gstVec j⟩` for any orbit-constant kernel `K`
  into `∑_{t, p} gstPolyCoeff(n, a, k, i, j, t, p) * f(n - (i+j-t), p, i-t, j-t, t-p)`;
* Exact kernel-checked integer identity
  `3^a * gstPolyCoeff(n, a, k, i, j, t, p) = 2^k * 3^{i+j-t} * betaFn * sFn` for all valid
  parameters at `n = 6` and `n = 7`;
* Positive semidefiniteness of all 20 7-qubit Terwilliger blocks `TERW_P_P_P_a{a}_k{k}`
  (`terw7_PPP_block_psd`) and all 16 6-qubit partial-trace complement blocks `TERW6_T_T_R_a{a}_k{k}`
  (`terw6_TTR_block_psd`) for every `IsQuantumCode 7 K P`.
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### Part 1: Exact Combinatorial Formulas `betaFn`, `sFn`, `gstPolyCoeff` -/

/-- Gijswijt–Schrijver–Tanaka `β_{i, j, k}^{m, t}` integer coefficient. -/
def betaFn (i j k m t : ℕ) : ℤ :=
  ∑ u ∈ Finset.range (m + 1),
    if t ≤ u ∧ k + u ≤ m ∧ u ≤ i ∧ u ≤ j then
      (-1 : ℤ) ^ (u - t) * (Nat.choose u t : ℤ) *
        (Nat.choose (m - 2 * k) (m - k - u) : ℤ) *
        (Nat.choose (m - k - u) (i - u) : ℤ) *
        (Nat.choose (m - k - u) (j - u) : ℤ)
    else 0

/-- Gijswijt–Schrijver–Tanaka `S(a, t, p)` integer coefficient. -/
def sFn (a t p : ℕ) : ℤ :=
  ∑ g ∈ Finset.range (p + 1),
    if g ≤ a ∧ p - g ≤ t - a then
      (-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) *
        (Nat.choose (t - a) (p - g) : ℤ) * (2 : ℤ) ^ (t - a - (p - g))
    else 0

/-- Explicit combinatorial coefficient arising from the 3-block `S_1 ⊕ S_2 ⊕ S_3` GST vector inner product. -/
def gstPolyCoeff (n a k i j t p : ℕ) : ℤ :=
  let d := k - a
  let m := n + a - 2 * k
  let r := i - k
  let s := j - k
  ∑ v ∈ Finset.range (m + 1),
    if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v ∧ a + v ≤ t ∧ t - a - v ≤ d then
      let l := t - a - v
      let cS3 : ℤ := (Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
        (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v)
      let cS2 : ℤ := (Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l
      let inner : ℤ :=
        ∑ g ∈ Finset.range (a + 1),
          ∑ h ∈ Finset.range (l + 1),
            if g + h ≤ p ∧ p - g - h ≤ v then
              let q := p - g - h
              ((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a) *
                ((Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h)) *
                ((Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q))
            else 0
      cS3 * cS2 * inner
    else 0

/-- Fast recursive-list checker for `3^a * gstPolyCoeff == 2^k * 3^{i+j-t} * betaFn * sFn` for fixed `n`. -/
def checkGstIdentity (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun a =>
    (List.range (n + 1)).all fun k =>
      if a ≤ k ∧ 2 * k ≤ n + a then
        (List.range (n + 1)).all fun i =>
          if k ≤ i ∧ i ≤ n + a - k then
            (List.range (n + 1)).all fun j =>
              if k ≤ j ∧ j ≤ n + a - k then
                (List.range (n + 1)).all fun t =>
                  if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ n + t then
                    (List.range (t + 1)).all fun p =>
                      (3 : ℤ) ^ a * gstPolyCoeff n a k i j t p ==
                        (2 : ℤ) ^ k * (3 : ℤ) ^ (i + j - t) *
                          betaFn (i - a) (j - a) (k - a) (n - a) (t - a) *
                          sFn a t p
                  else true
              else true
          else true
      else true

lemma checkGstIdentity_sound {n : ℕ} (hcheck : checkGstIdentity n = true)
    {a k i j t p : ℕ} (hak : a ≤ k) (h2k : 2 * k ≤ n + a)
    (hi1 : k ≤ i) (hi2 : i ≤ n + a - k) (hj1 : k ≤ j) (hj2 : j ≤ n + a - k)
    (ht1 : a ≤ t) (ht2 : t ≤ i) (ht3 : t ≤ j) (ht4 : i + j ≤ n + t) (hp : p ≤ t) :
    (3 : ℤ) ^ a * gstPolyCoeff n a k i j t p =
      (2 : ℤ) ^ k * (3 : ℤ) ^ (i + j - t) *
        betaFn (i - a) (j - a) (k - a) (n - a) (t - a) * sFn a t p := by
  unfold checkGstIdentity at hcheck
  have ha_mem : a ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  have hk_mem : k ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  have hi_mem : i ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  have hj_mem : j ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  have ht_mem : t ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  have hp_mem : p ∈ List.range (t + 1) := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hcheck a ha_mem
  have h2 := List.all_eq_true.mp h1 k hk_mem
  rw [if_pos ⟨hak, h2k⟩] at h2
  have h3 := List.all_eq_true.mp h2 i hi_mem
  rw [if_pos ⟨hi1, hi2⟩] at h3
  have h4 := List.all_eq_true.mp h3 j hj_mem
  rw [if_pos ⟨hj1, hj2⟩] at h4
  have h5 := List.all_eq_true.mp h4 t ht_mem
  rw [if_pos ⟨ht1, ht2, ht3, ht4⟩] at h5
  have h6 := List.all_eq_true.mp h5 p hp_mem
  exact beq_iff_eq.mp h6

set_option maxHeartbeats 2000000 in
private lemma checkGstIdentity_6 : checkGstIdentity 6 = true := by decide

set_option maxHeartbeats 4000000 in
private lemma checkGstIdentity_7 : checkGstIdentity 7 = true := by decide

lemma gstPolyCoeff_eq_6 {a k i j t p : ℕ} (hak : a ≤ k) (h2k : 2 * k ≤ 6 + a)
    (hi1 : k ≤ i) (hi2 : i ≤ 6 + a - k) (hj1 : k ≤ j) (hj2 : j ≤ 6 + a - k)
    (ht1 : a ≤ t) (ht2 : t ≤ i) (ht3 : t ≤ j) (ht4 : i + j ≤ 6 + t) (hp : p ≤ t) :
    (3 : ℤ) ^ a * gstPolyCoeff 6 a k i j t p =
      (2 : ℤ) ^ k * (3 : ℤ) ^ (i + j - t) *
        betaFn (i - a) (j - a) (k - a) (6 - a) (t - a) * sFn a t p :=
  checkGstIdentity_sound checkGstIdentity_6 hak h2k hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp

lemma gstPolyCoeff_eq_7 {a k i j t p : ℕ} (hak : a ≤ k) (h2k : 2 * k ≤ 7 + a)
    (hi1 : k ≤ i) (hi2 : i ≤ 7 + a - k) (hj1 : k ≤ j) (hj2 : j ≤ 7 + a - k)
    (ht1 : a ≤ t) (ht2 : t ≤ i) (ht3 : t ≤ j) (ht4 : i + j ≤ 7 + t) (hp : p ≤ t) :
    (3 : ℤ) ^ a * gstPolyCoeff 7 a k i j t p =
      (2 : ℤ) ^ k * (3 : ℤ) ^ (i + j - t) *
        betaFn (i - a) (j - a) (k - a) (7 - a) (t - a) * sFn a t p :=
  checkGstIdentity_sound checkGstIdentity_7 hak h2k hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp

/-! ### Part 2: Explicit 3-Block Decomposition `S_1 ⊕ S_2 ⊕ S_3` and GST Vectors -/

/-- Single-site antisymmetric vector `e_- = e_1 - e_2`. -/
def eMinus (x : Fin 4) : ℤ :=
  if x = 1 then 1 else if x = 2 then -1 else 0

/-- 2-site singlet vector `ψ = e_0 ⊗ e_+ - e_+ ⊗ e_0`. -/
def psiPair (x0 x1 : Fin 4) : ℤ :=
  if x0 = 0 ∧ x1 ≠ 0 then 1 else if x0 ≠ 0 ∧ x1 = 0 then -1 else 0

/-- Block `S_1` vector `e_-^{⊗ a}`. -/
def vecS1 {a : ℕ} (x : PauliStr a) : ℤ :=
  ∏ q : Fin a, eMinus (x q)

/-- Block `S_2` vector `ψ^{⊗ d}` on `d` pairs of qubits. -/
def vecS2 {d : ℕ} (x : Fin d → Fin 4 × Fin 4) : ℤ :=
  ∏ b : Fin d, psiPair (x b).1 (x b).2

/-- Block `S_3` Dicke indicator of weight `r` on `m` qubits. -/
def vecS3 {m : ℕ} (r : ℕ) (x : PauliStr m) : ℤ :=
  if pauliWeight x = r then 1 else 0

/-- Overlap and match counts for two `n`-qubit Pauli strings. -/
def overlapCount {n : ℕ} (x y : PauliStr n) : ℕ :=
  (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0).card

def matchCount {n : ℕ} (x y : PauliStr n) : ℕ :=
  (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ x q = y q).card

/-- Pair-block overlap and match counts on `d` pairs of qubits. -/
def pairOverlap1 (a b : Fin 4 × Fin 4) : ℕ :=
  (if a.1 ≠ 0 ∧ b.1 ≠ 0 then 1 else 0) + (if a.2 ≠ 0 ∧ b.2 ≠ 0 then 1 else 0)

def pairMatch1 (a b : Fin 4 × Fin 4) : ℕ :=
  (if a.1 ≠ 0 ∧ a.1 = b.1 then 1 else 0) + (if a.2 ≠ 0 ∧ a.2 = b.2 then 1 else 0)

def pairWeight1 (a : Fin 4 × Fin 4) : ℕ :=
  (if a.1 ≠ 0 then 1 else 0) + (if a.2 ≠ 0 then 1 else 0)

def overlapCount2 {d : ℕ} (x y : Fin d → Fin 4 × Fin 4) : ℕ :=
  ∑ b : Fin d, pairOverlap1 (x b) (y b)

def matchCount2 {d : ℕ} (x y : Fin d → Fin 4 × Fin 4) : ℕ :=
  ∑ b : Fin d, pairMatch1 (x b) (y b)

/-- `pairTuple x y` is completely determined by `(wt x, wt y, overlapCount x y, matchCount x y)`! -/
lemma pairTuple_of_counts {n : ℕ} (x y : PauliStr n) :
    let i := pauliWeight x
    let j := pauliWeight y
    let t := overlapCount x y
    let p := matchCount x y
    pairTuple x y = (n - (i + j - t), p, i - t, j - t, t - p) := by
  have h1 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 1) =
      Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ x q = y q :=
    Finset.filter_congr fun q _ => by
      simp only [pairProfile]; generalize x q = a; generalize y q = b; fin_cases a <;> fin_cases b <;> decide
  have h2 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 2) =
      Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q = 0 :=
    Finset.filter_congr fun q _ => by
      simp only [pairProfile]; generalize x q = a; generalize y q = b; fin_cases a <;> fin_cases b <;> decide
  have h3 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 3) =
      Finset.univ.filter fun q : Fin n => x q = 0 ∧ y q ≠ 0 :=
    Finset.filter_congr fun q _ => by
      simp only [pairProfile]; generalize x q = a; generalize y q = b; fin_cases a <;> fin_cases b <;> decide
  have h4 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 4) =
      Finset.univ.filter fun q : Fin n => (x q ≠ 0 ∧ y q ≠ 0) ∧ x q ≠ y q :=
    Finset.filter_congr fun q _ => by
      simp only [pairProfile]; generalize x q = a; generalize y q = b; fin_cases a <;> fin_cases b <;> decide
  have hc1 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 1).card = matchCount x y := by
    rw [h1]; rfl
  have hc2 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 2).card = pauliWeight x - overlapCount x y := by
    have hsub : (Finset.univ.filter fun q : Fin n => x q ≠ 0) =
        (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0) ∪
        (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q = 0) := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : y q = 0 <;> simp [hy]
    have hdisj : Disjoint (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0)
        (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q = 0) := by
      rw [Finset.disjoint_left]; intro q ha hb
      exact (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [← hsub] at hcard
    rw [h2]; change _ = (Finset.univ.filter fun q : Fin n => x q ≠ 0).card -
      (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0).card
    omega
  have hc3 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 3).card = pauliWeight y - overlapCount x y := by
    have hsub : (Finset.univ.filter fun q : Fin n => y q ≠ 0) =
        (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0) ∪
        (Finset.univ.filter fun q : Fin n => x q = 0 ∧ y q ≠ 0) := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x q = 0 <;> simp [hx]
    have hdisj : Disjoint (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0)
        (Finset.univ.filter fun q : Fin n => x q = 0 ∧ y q ≠ 0) := by
      rw [Finset.disjoint_left]; intro q ha hb
      exact (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [← hsub] at hcard
    rw [h3]; change _ = (Finset.univ.filter fun q : Fin n => y q ≠ 0).card -
      (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0).card
    omega
  have hc4 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 4).card = overlapCount x y - matchCount x y := by
    have hsub : (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0) =
        (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ x q = y q) ∪
        (Finset.univ.filter fun q : Fin n => (x q ≠ 0 ∧ y q ≠ 0) ∧ x q ≠ y q) := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxy : x q = y q <;> simp [hxy]
    have hdisj : Disjoint (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ x q = y q)
        (Finset.univ.filter fun q : Fin n => (x q ≠ 0 ∧ y q ≠ 0) ∧ x q ≠ y q) := by
      rw [Finset.disjoint_left]; intro q ha hb
      exact (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp ha).2.2
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [← hsub] at hcard
    rw [h4]; change _ = (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ y q ≠ 0).card -
      (Finset.univ.filter fun q : Fin n => x q ≠ 0 ∧ x q = y q).card
    omega
  have hsum := tuple5Sum_funCounts (pairProfile x y)
  simp only [tuple5Sum, funCounts] at hsum
  have hle_i : overlapCount x y ≤ pauliWeight x :=
    Finset.card_le_card fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2.1⟩
  have hle_j : overlapCount x y ≤ pauliWeight y :=
    Finset.card_le_card fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2.2⟩
  have hle_p : matchCount x y ≤ overlapCount x y :=
    Finset.card_le_card fun q hq =>
      let h := (Finset.mem_filter.mp hq).2
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.1, h.2 ▸ h.1⟩
  have hc0 : (Finset.univ.filter fun q : Fin n => pairProfile x y q = 0).card =
      n - (pauliWeight x + pauliWeight y - overlapCount x y) := by
    omega
  exact Prod.ext hc0 (Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 hc4)))

/-! ### Part 3: The Three Block-Sum Lemmas (`S_1`, `S_2`, `S_3`) -/

/-- **Block `S_1` Lemma**: `∑_{match = g} vecS1 x * vecS1 y = (-1)^{a - g} * C(a, g) * 2^a`,
and every nonzero term has `wt x = a`, `wt y = a`, `overlap x y = a`. -/
lemma sum_vecS1_match (a g : ℕ) (hg : g ≤ a) :
    ∑ xy ∈ (Finset.univ.filter fun xy : PauliStr a × PauliStr a => matchCount xy.1 xy.2 = g),
      vecS1 xy.1 * vecS1 xy.2 = (-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a := by
  have h1_match : (∑ p ∈ (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.1 = p.2),
      eMinus p.1 * eMinus p.2) = 2 := by decide
  have h1_mis : (∑ p ∈ (Finset.univ.filter fun p : Fin 4 × Fin 4 => ¬ (p.1 ≠ 0 ∧ p.1 = p.2)),
      eMinus p.1 * eMinus p.2) = -2 := by decide
  -- Group `(x, y)` by `G = {q | x q ≠ 0 ∧ x q = y q}` of size `g`!
  let matchSet : PauliStr a × PauliStr a → Finset (Fin a) :=
    fun xy => Finset.univ.filter fun q => xy.1 q ≠ 0 ∧ xy.1 q = xy.2 q
  have hbi : (Finset.univ.filter fun xy : PauliStr a × PauliStr a => matchCount xy.1 xy.2 = g) =
      (Finset.powersetCard g (Finset.univ : Finset (Fin a))).biUnion
        (fun G => Finset.univ.filter fun xy : PauliStr a × PauliStr a => matchSet xy = G) := by
    ext xy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨matchSet xy, h, rfl⟩, fun ⟨G, hG, hEq⟩ => by
      change (matchSet xy).card = g; rw [hEq, hG]⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.powersetCard g (Finset.univ : Finset (Fin a)) : Set (Finset (Fin a)))
      (fun G => Finset.univ.filter fun xy : PauliStr a × PauliStr a => matchSet xy = G) := by
    intro G1 _ G2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro xy h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hbi, Finset.sum_biUnion hdisj]
  have hperG : ∀ G ∈ Finset.powersetCard g (Finset.univ : Finset (Fin a)),
      (∑ xy ∈ (Finset.univ.filter fun xy : PauliStr a × PauliStr a => matchSet xy = G),
        vecS1 xy.1 * vecS1 xy.2) = (-1 : ℤ) ^ (a - g) * (2 : ℤ) ^ a := by
    intro G hG
    have hGc : G.card = g := (Finset.mem_powersetCard.mp hG).2
    let choice : Fin a → Finset (Fin 4 × Fin 4) := fun q =>
      if q ∈ G then Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.1 = p.2
      else Finset.univ.filter fun p : Fin 4 × Fin 4 => ¬ (p.1 ≠ 0 ∧ p.1 = p.2)
    have hbij : (∑ xy ∈ (Finset.univ.filter fun xy : PauliStr a × PauliStr a => matchSet xy = G),
          vecS1 xy.1 * vecS1 xy.2) =
        ∑ f ∈ Fintype.piFinset choice, ∏ q : Fin a, (eMinus (f q).1 * eMinus (f q).2) := by
      refine Finset.sum_bij (fun xy _ q => (xy.1 q, xy.2 q)) ?_ ?_ ?_ ?_
      · intro ⟨x, y⟩ h
        rw [Fintype.mem_piFinset]; intro q
        have hEq : matchSet (x, y) = G := (Finset.mem_filter.mp h).2
        by_cases hq : q ∈ G
        · simp only [choice, hq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hEq] at hq; exact (Finset.mem_filter.mp hq).2
        · simp only [choice, hq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hc; apply hq; rw [← hEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hc⟩
      · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
        exact Prod.ext (funext fun q => congr_arg Prod.fst (congr_fun h q))
          (funext fun q => congr_arg Prod.snd (congr_fun h q))
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        refine ⟨(fun q => (f q).1, fun q => (f q).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        ext q
        simp only [matchSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hq := hf q
        by_cases hm : q ∈ G
        · simp only [choice, hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [hm, iff_true]; exact hq
        · simp only [choice, hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [hm, iff_false]; exact hq
      · intro ⟨x, y⟩ _; simp [vecS1, Finset.prod_mul_distrib]
    rw [hbij]
    have hps := (Finset.prod_univ_sum (t := choice) (f := fun _ p => eMinus p.1 * eMinus p.2)).symm
    rw [hps]
    have hsite : ∀ q : Fin a, (∑ p ∈ choice q, eMinus p.1 * eMinus p.2) = if q ∈ G then (2 : ℤ) else -2 := by
      intro q
      by_cases hq : q ∈ G
      · simp only [choice, hq, ↓reduceIte]; exact h1_match
      · simp only [choice, hq, ↓reduceIte]; exact h1_mis
    simp_rw [hsite]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hG_f : (Finset.univ.filter fun q : Fin a => q ∈ G) = G := by ext q; simp
    have hGc_f : (Finset.univ.filter fun q : Fin a => ¬ q ∈ G) = Gᶜ := by ext q; simp
    rw [hG_f, hGc_f, hGc, Finset.card_compl, Fintype.card_fin, hGc]
    have hneg2 : (-2 : ℤ) ^ (a - g) = (-1 : ℤ) ^ (a - g) * (2 : ℤ) ^ (a - g) := by
      rw [← mul_pow]; norm_num
    rw [hneg2]
    have hpow : (2 : ℤ) ^ g * (2 : ℤ) ^ (a - g) = (2 : ℤ) ^ a := by
      rw [← pow_add, Nat.add_sub_of_le hg]
    calc (2 : ℤ) ^ g * ((-1 : ℤ) ^ (a - g) * (2 : ℤ) ^ (a - g))
        = (-1 : ℤ) ^ (a - g) * ((2 : ℤ) ^ g * (2 : ℤ) ^ (a - g)) := by ring
      _ = (-1 : ℤ) ^ (a - g) * (2 : ℤ) ^ a := by rw [hpow]
  rw [Finset.sum_congr rfl hperG, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma vecS1_support_props {a : ℕ} {x y : PauliStr a} (h : vecS1 x * vecS1 y ≠ 0) :
    pauliWeight x = a ∧ pauliWeight y = a ∧ overlapCount x y = a := by
  have hx : ∀ q : Fin a, x q ≠ 0 := by
    intro q h0; apply h
    have : vecS1 x = 0 := Finset.prod_eq_zero (Finset.mem_univ q) (by simp [eMinus, h0])
    simp [this]
  have hy : ∀ q : Fin a, y q ≠ 0 := by
    intro q h0; apply h
    have : vecS1 y = 0 := Finset.prod_eq_zero (Finset.mem_univ q) (by simp [eMinus, h0])
    simp [this]
  refine ⟨?_, ?_, ?_⟩
  · simp [pauliWeight, hx]
  · simp [pauliWeight, hy]
  · simp [overlapCount, hx, hy]

set_option maxRecDepth 2048 in
/-- Single-pair sums for `psiPair` (all 3 cases verified instantaneously by `decide`). -/
private lemma psiPair_sum_00 :
    (∑ ab ∈ (Finset.univ.filter fun ab : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
      pairOverlap1 ab.1 ab.2 = 0 ∧ pairMatch1 ab.1 ab.2 = 0),
      psiPair ab.1.1 ab.1.2 * psiPair ab.2.1 ab.2.2) = -18 := by decide

set_option maxRecDepth 2048 in
private lemma psiPair_sum_10 :
    (∑ ab ∈ (Finset.univ.filter fun ab : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
      pairOverlap1 ab.1 ab.2 = 1 ∧ pairMatch1 ab.1 ab.2 = 0),
      psiPair ab.1.1 ab.1.2 * psiPair ab.2.1 ab.2.2) = 12 := by decide

set_option maxRecDepth 2048 in
private lemma psiPair_sum_11 :
    (∑ ab ∈ (Finset.univ.filter fun ab : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
      pairOverlap1 ab.1 ab.2 = 1 ∧ pairMatch1 ab.1 ab.2 = 1),
      psiPair ab.1.1 ab.1.2 * psiPair ab.2.1 ab.2.2) = 6 := by decide

private lemma psiPair_nonzero_props (a b : Fin 4 × Fin 4)
    (h : psiPair a.1 a.2 * psiPair b.1 b.2 ≠ 0) :
    pairWeight1 a = 1 ∧ pairWeight1 b = 1 ∧
      ((pairOverlap1 a b = 0 ∧ pairMatch1 a b = 0) ∨
       (pairOverlap1 a b = 1 ∧ pairMatch1 a b = 0) ∨
       (pairOverlap1 a b = 1 ∧ pairMatch1 a b = 1)) := by
  have ha : (a.1 = 0 ∧ a.2 ≠ 0) ∨ (a.1 ≠ 0 ∧ a.2 = 0) := by
    by_contra hna; apply h
    have : psiPair a.1 a.2 = 0 := by
      unfold psiPair
      split_ifs with h1 h2
      · exact absurd (Or.inl h1) hna
      · exact absurd (Or.inr h2) hna
      · rfl
    simp [this]
  have hb : (b.1 = 0 ∧ b.2 ≠ 0) ∨ (b.1 ≠ 0 ∧ b.2 = 0) := by
    by_contra hnb; apply h
    have : psiPair b.1 b.2 = 0 := by
      unfold psiPair
      split_ifs with h1 h2
      · exact absurd (Or.inl h1) hnb
      · exact absurd (Or.inr h2) hnb
      · rfl
    simp [this]
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · by_cases heq : a.2 = b.2 <;> simp [pairWeight1, pairOverlap1, pairMatch1, ha1, ha2, hb1, hb2, heq]
  · simp [pairWeight1, pairOverlap1, pairMatch1, ha1, ha2, hb1, hb2]
  · simp [pairWeight1, pairOverlap1, pairMatch1, ha1, ha2, hb1, hb2]
  · by_cases heq : a.1 = b.1 <;> simp [pairWeight1, pairOverlap1, pairMatch1, ha1, ha2, hb1, hb2, heq]

/-- **Block `S_2` Lemma**: exact sum of `vecS2 x * vecS2 y` over pairs with `overlapCount2 = l` and `matchCount2 = h`. -/
lemma sum_vecS2_overlap_match (d l h : ℕ) (hl : l ≤ d) (hh : h ≤ l) :
    ∑ xy ∈ (Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
        overlapCount2 xy.1 xy.2 = l ∧ matchCount2 xy.1 xy.2 = h),
      vecS2 xy.1 * vecS2 xy.2 =
    (Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
      (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) := by
  -- Restrict to the valid support `V` where every coordinate pair has `psiPair ≠ 0` (so `pairOverlap1 ≤ 1` and `pairMatch1 ≤ pairOverlap1`)
  let valid : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) → Prop :=
    fun xy => ∀ b : Fin d, psiPair (xy.1 b).1 (xy.1 b).2 * psiPair (xy.2 b).1 (xy.2 b).2 ≠ 0
  have hkill : ∀ xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4),
      ¬ valid xy → vecS2 xy.1 * vecS2 xy.2 = 0 := by
    intro xy hnv
    have ⟨b, hb⟩ : ∃ b, psiPair (xy.1 b).1 (xy.1 b).2 * psiPair (xy.2 b).1 (xy.2 b).2 = 0 := by
      by_contra hall
      exact hnv fun b hb0 => hall ⟨b, hb0⟩
    simp only [vecS2, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ b) hb
  -- On valid `xy`, `overlapCount2 = |L|` and `matchCount2 = |H|` with `H ⊆ L ⊆ univ`!
  let setL : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) → Finset (Fin d) :=
    fun xy => Finset.univ.filter fun b => pairOverlap1 (xy.1 b) (xy.2 b) = 1
  let setH : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) → Finset (Fin d) :=
    fun xy => Finset.univ.filter fun b => pairMatch1 (xy.1 b) (xy.2 b) = 1
  have hvalid_counts : ∀ xy, valid xy →
      overlapCount2 xy.1 xy.2 = (setL xy).card ∧ matchCount2 xy.1 xy.2 = (setH xy).card ∧
      setH xy ⊆ setL xy := by
    intro xy hv
    have hov : overlapCount2 xy.1 xy.2 = (setL xy).card := by
      rw [overlapCount2, Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases (psiPair_nonzero_props _ _ (hv b)).2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · simp [h0]
      · simp [h1]
      · simp [h1]
    have hma : matchCount2 xy.1 xy.2 = (setH xy).card := by
      rw [matchCount2, Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases (psiPair_nonzero_props _ _ (hv b)).2.2 with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
      · simp [h0]
      · simp [h0]
      · simp [h1]
    have hsub : setH xy ⊆ setL xy := by
      intro b hb
      have hm1 : pairMatch1 (xy.1 b) (xy.2 b) = 1 := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
      rcases (psiPair_nonzero_props _ _ (hv b)).2.2 with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h1, _⟩
      · omega
      · omega
      · exact h1
    exact ⟨hov, hma, hsub⟩
  -- Replace sum by sum over valid pairs, grouped by `(L, H)` with `|L| = l`, `H ⊆ L`, `|H| = h`!
  let pairsLH : Finset (Finset (Fin d) × Finset (Fin d)) :=
    (Finset.powersetCard l (Finset.univ : Finset (Fin d))).biUnion fun L =>
      (Finset.powersetCard h L).map ⟨fun H => (L, H), fun _ _ he => (Prod.mk.inj he).2⟩
  have hsum_valid : (∑ xy ∈ (Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
        overlapCount2 xy.1 xy.2 = l ∧ matchCount2 xy.1 xy.2 = h),
        vecS2 xy.1 * vecS2 xy.2) =
      ∑ LH ∈ pairsLH,
        ∑ xy ∈ (Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
          (∀ b, (b ∈ LH.2 → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 1) ∧
                (b ∈ LH.1 \ LH.2 → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0) ∧
                (b ∉ LH.1 → pairOverlap1 (xy.1 b) (xy.2 b) = 0 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0))),
          vecS2 xy.1 * vecS2 xy.2 := by
    -- Filter BOTH sides to `valid xy`, where the two index sets are identical!
    let P_lhs := Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
      (overlapCount2 xy.1 xy.2 = l ∧ matchCount2 xy.1 xy.2 = h) ∧ valid xy
    let cell := fun LH : Finset (Fin d) × Finset (Fin d) =>
      Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
        ∀ b, (b ∈ LH.2 → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 1) ∧
             (b ∈ LH.1 \ LH.2 → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0) ∧
             (b ∉ LH.1 → pairOverlap1 (xy.1 b) (xy.2 b) = 0 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0)
    have hL : (∑ xy ∈ (Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
          overlapCount2 xy.1 xy.2 = l ∧ matchCount2 xy.1 xy.2 = h), vecS2 xy.1 * vecS2 xy.2) =
        ∑ xy ∈ P_lhs, vecS2 xy.1 * vecS2 xy.2 := by
      symm
      refine Finset.sum_subset (fun xy hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩) ?_
      intro xy hmem hnmem
      apply hkill xy
      intro hv; exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2, hv⟩)
    have hR : (∑ LH ∈ pairsLH, ∑ xy ∈ cell LH, vecS2 xy.1 * vecS2 xy.2) =
        ∑ LH ∈ pairsLH, ∑ xy ∈ (cell LH).filter valid, vecS2 xy.1 * vecS2 xy.2 := by
      refine Finset.sum_congr rfl fun LH _ => ?_
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro xy hmem hnmem
      apply hkill xy
      intro hv; exact hnmem (Finset.mem_filter.mpr ⟨hmem, hv⟩)
    rw [hL, hR, ← Finset.sum_biUnion]
    · congr 1
      ext xy
      simp only [P_lhs, pairsLH, cell, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hov, hma⟩, hv⟩
        obtain ⟨hL_eq, hH_eq, hsub⟩ := hvalid_counts xy hv
        refine ⟨(setL xy, setH xy), ⟨setL xy, by omega, setH xy, ⟨hsub, by omega⟩, rfl⟩, ?_, hv⟩
        intro b
        rcases (psiPair_nonzero_props _ _ (hv b)).2.2 with ⟨ho0, hm0⟩ | ⟨ho1, hm0⟩ | ⟨ho1, hm1⟩
        · refine ⟨fun hbH => ?_, fun hbLH => ?_, fun _ => ⟨ho0, hm0⟩⟩
          · have := (Finset.mem_filter.mp hbH).2; omega
          · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbLH).1).2; omega
        · refine ⟨fun hbH => ?_, fun _ => ⟨ho1, hm0⟩, fun hbL => ?_⟩
          · have := (Finset.mem_filter.mp hbH).2; omega
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ho1⟩) hbL
        · refine ⟨fun _ => ⟨ho1, hm1⟩, fun hbLH => ?_, fun hbL => ?_⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hm1⟩) (Finset.mem_sdiff.mp hbLH).2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ho1⟩) hbL
      · rintro ⟨⟨L, H⟩, ⟨L', hL'c, H', ⟨hH'sub, hH'c⟩, hEq⟩, hcell, hv⟩
        rcases Prod.mk.inj hEq with ⟨hL_eq', hH_eq'⟩
        subst hL_eq'; subst hH_eq'
        obtain ⟨hL_eq, hH_eq, _⟩ := hvalid_counts xy hv
        have hLeq : setL xy = L' := by
          ext b; simp only [setL, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hbL : b ∈ L'
          · by_cases hbH : b ∈ H'
            · simp [hbL, (hcell b).1 hbH]
            · simp [hbL, (hcell b).2.1 (Finset.mem_sdiff.mpr ⟨hbL, hbH⟩)]
          · simp [hbL, (hcell b).2.2 hbL]
        have hHeq : setH xy = H' := by
          ext b; simp only [setH, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hbH : b ∈ H'
          · simp [hbH, (hcell b).1 hbH]
          · by_cases hbL : b ∈ L'
            · have := ((hcell b).2.1 (Finset.mem_sdiff.mpr ⟨hbL, hbH⟩)).2; simp [hbH, this]
            · have := ((hcell b).2.2 hbL).2; simp [hbH, this]
        exact ⟨⟨by rw [hL_eq, hLeq, hL'c], by rw [hH_eq, hHeq, hH'c]⟩, hv⟩
    · intro LH1 h1 LH2 h2 hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro xy hm1 hm2
      have hv : valid xy := (Finset.mem_filter.mp hm1).2
      have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm1).1).2
      have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).2
      have hL12 : LH1.1 = LH2.1 := by
        ext b
        by_cases h1b : b ∈ LH1.1 <;> by_cases h2b : b ∈ LH2.1 <;> simp only [h1b, h2b]
        · have ho1 : pairOverlap1 (xy.1 b) (xy.2 b) = 1 := by
            by_cases hh1 : b ∈ LH1.2
            · exact ((hc1 b).1 hh1).1
            · exact ((hc1 b).2.1 (Finset.mem_sdiff.mpr ⟨h1b, hh1⟩)).1
          have ho2 := ((hc2 b).2.2 h2b).1
          omega
        · have ho2 : pairOverlap1 (xy.1 b) (xy.2 b) = 1 := by
            by_cases hh2 : b ∈ LH2.2
            · exact ((hc2 b).1 hh2).1
            · exact ((hc2 b).2.1 (Finset.mem_sdiff.mpr ⟨h2b, hh2⟩)).1
          have ho1 := ((hc1 b).2.2 h1b).1
          omega
      have hH12 : LH1.2 = LH2.2 := by
        ext b
        by_cases h1b : b ∈ LH1.2 <;> by_cases h2b : b ∈ LH2.2 <;> simp only [h1b, h2b]
        · have hm1' := ((hc1 b).1 h1b).2
          have hm2' : pairMatch1 (xy.1 b) (xy.2 b) = 0 := by
            by_cases hl2 : b ∈ LH2.1
            · exact ((hc2 b).2.1 (Finset.mem_sdiff.mpr ⟨hl2, h2b⟩)).2
            · exact ((hc2 b).2.2 hl2).2
          omega
        · have hm2' := ((hc2 b).1 h2b).2
          have hm1' : pairMatch1 (xy.1 b) (xy.2 b) = 0 := by
            by_cases hl1 : b ∈ LH1.1
            · exact ((hc1 b).2.1 (Finset.mem_sdiff.mpr ⟨hl1, h1b⟩)).2
            · exact ((hc1 b).2.2 hl1).2
          omega
      exact hne (Prod.ext hL12 hH12)
  rw [hsum_valid]
  -- Evaluate each `(L, H)` cell by site factorization `Finset.prod_univ_sum`!
  have hperLH : ∀ LH ∈ pairsLH,
      (∑ xy ∈ (Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
        ∀ b, (b ∈ LH.2 → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 1) ∧
             (b ∈ LH.1 \ LH.2 → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0) ∧
             (b ∉ LH.1 → pairOverlap1 (xy.1 b) (xy.2 b) = 0 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0)),
        vecS2 xy.1 * vecS2 xy.2) = (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l * (2 : ℤ) ^ (l - h) := by
    intro ⟨L, H⟩ hLH
    simp only [pairsLH, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at hLH
    rcases hLH with ⟨L', ⟨_, hL'c⟩, H', ⟨hH'sub, hH'c⟩, rfl, rfl⟩
    let choice : Fin d → Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) := fun b =>
      if b ∈ H then Finset.univ.filter fun ab => pairOverlap1 ab.1 ab.2 = 1 ∧ pairMatch1 ab.1 ab.2 = 1
      else if b ∈ L then Finset.univ.filter fun ab => pairOverlap1 ab.1 ab.2 = 1 ∧ pairMatch1 ab.1 ab.2 = 0
      else Finset.univ.filter fun ab => pairOverlap1 ab.1 ab.2 = 0 ∧ pairMatch1 ab.1 ab.2 = 0
    have hbij : (∑ xy ∈ (Finset.univ.filter fun xy : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
          ∀ b, (b ∈ H → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 1) ∧
               (b ∈ L \ H → pairOverlap1 (xy.1 b) (xy.2 b) = 1 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0) ∧
               (b ∉ L → pairOverlap1 (xy.1 b) (xy.2 b) = 0 ∧ pairMatch1 (xy.1 b) (xy.2 b) = 0)),
          vecS2 xy.1 * vecS2 xy.2) =
        ∑ f ∈ Fintype.piFinset choice, ∏ b : Fin d, (psiPair (f b).1.1 (f b).1.2 * psiPair (f b).2.1 (f b).2.2) := by
      refine Finset.sum_bij (fun xy _ b => (xy.1 b, xy.2 b)) ?_ ?_ ?_ ?_
      · intro ⟨x, y⟩ hm
        rw [Fintype.mem_piFinset]; intro b
        have hc := (Finset.mem_filter.mp hm).2 b
        by_cases hbH : b ∈ H
        · simp only [choice, hbH, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hc.1 hbH
        · by_cases hbL : b ∈ L
          · simp only [choice, hbH, hbL, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hc.2.1 (Finset.mem_sdiff.mpr ⟨hbL, hbH⟩)
          · simp only [choice, hbH, hbL, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hc.2.2 hbL
      · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
        exact Prod.ext (funext fun b => congr_arg Prod.fst (congr_fun heq b))
          (funext fun b => congr_arg Prod.snd (congr_fun heq b))
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        refine ⟨(fun b => (f b).1, fun b => (f b).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩, rfl⟩
        have hfb := hf b
        refine ⟨fun hbH => ?_, fun hbLH => ?_, fun hbL => ?_⟩
        · simpa [choice, hbH] using hfb
        · rcases Finset.mem_sdiff.mp hbLH with ⟨hbL, hbH⟩
          simpa [choice, hbH, hbL] using hfb
        · have hbH : b ∉ H := fun hh => hbL (hH'sub hh)
          simpa [choice, hbH, hbL] using hfb
      · intro ⟨x, y⟩ _; simp [vecS2, Finset.prod_mul_distrib]
    rw [hbij]
    have hps := (Finset.prod_univ_sum (t := choice)
      (f := fun _ ab => psiPair ab.1.1 ab.1.2 * psiPair ab.2.1 ab.2.2)).symm
    rw [hps]
    have hsite : ∀ b : Fin d,
        (∑ ab ∈ choice b, psiPair ab.1.1 ab.1.2 * psiPair ab.2.1 ab.2.2) =
          if b ∈ H then (6 : ℤ) else if b ∈ L then 12 else -18 := by
      intro b
      by_cases hbH : b ∈ H
      · simp [choice, hbH, psiPair_sum_11]
      · by_cases hbL : b ∈ L
        · simp [choice, hbH, hbL, psiPair_sum_10]
        · simp [choice, hbH, hbL, psiPair_sum_00]
    simp_rw [hsite]
    rw [Finset.prod_ite, Finset.prod_const]
    have hHf : (Finset.univ.filter fun b : Fin d => b ∈ H) = H := by ext b; simp
    rw [hHf, hH'c, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : ((Finset.univ.filter fun b : Fin d => ¬ b ∈ H).filter fun b => b ∈ L) = L \ H := by
      ext b; simp [and_comm]
    have h2 : ((Finset.univ.filter fun b : Fin d => ¬ b ∈ H).filter fun b => ¬ b ∈ L) = Lᶜ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      exact ⟨fun h => h.2, fun h => ⟨fun hh => h (hH'sub hh), h⟩⟩
    rw [h1, h2, Finset.card_sdiff_of_subset hH'sub, Finset.card_compl, Fintype.card_fin, hL'c, hH'c]
    have h12 : (12 : ℤ) ^ (l - h) = (6 : ℤ) ^ (l - h) * (2 : ℤ) ^ (l - h) := by
      rw [← mul_pow]; norm_num
    rw [h12]
    have h6pow : (6 : ℤ) ^ h * (6 : ℤ) ^ (l - h) = (6 : ℤ) ^ l := by
      rw [← pow_add, Nat.add_sub_of_le hh]
    calc (6 : ℤ) ^ h * ((6 : ℤ) ^ (l - h) * (2 : ℤ) ^ (l - h) * (-18 : ℤ) ^ (d - l))
        = (-18 : ℤ) ^ (d - l) * ((6 : ℤ) ^ h * (6 : ℤ) ^ (l - h)) * (2 : ℤ) ^ (l - h) := by ring
      _ = (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l * (2 : ℤ) ^ (l - h) := by rw [h6pow]
  rw [Finset.sum_congr rfl hperLH, Finset.sum_const, nsmul_eq_mul]
  have hcardLH : pairsLH.card = Nat.choose d l * Nat.choose l h := by
    rw [Finset.card_biUnion]
    · have hper : ∀ L ∈ Finset.powersetCard l (Finset.univ : Finset (Fin d)),
          ((Finset.powersetCard h L).map ⟨fun H => (L, H), fun _ _ he => (Prod.mk.inj he).2⟩).card =
            Nat.choose l h := by
        intro L hL
        rw [Finset.card_map, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hL).2]
      rw [Finset.sum_congr rfl hper, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro L1 _ L2 _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨L, H⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩
      exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  rw [hcardLH]
  push_cast; ring

/-- **Block `S_3` Lemma**: exact count of pairs `(x, y) : PauliStr m × PauliStr m` with
`wt x = r`, `wt y = s`, `overlap x y = v`, `match x y = q`. -/
lemma card_S3_counts (m r s v q : ℕ) (hv1 : v ≤ r) (hv2 : v ≤ s) (hvm : r + s ≤ m + v) (hq : q ≤ v) :
    ((Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
      pauliWeight xy.1 = r ∧ pauliWeight xy.2 = s ∧
      overlapCount xy.1 xy.2 = v ∧ matchCount xy.1 xy.2 = q).card : ℤ) =
    (Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
      (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
      (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) := by
  -- Group by `(V = supp x ∩ supp y, A' = supp x \ supp y, B' = supp y \ supp x, Q = {u ∈ V | x u = y u})`!
  -- First group by `(A = supp x, B = supp y)` with `|A| = r, |B| = s, |A ∩ B| = v`:
  let pairsAB : Finset (Finset (Fin m) × Finset (Fin m)) :=
    (Finset.powersetCard r (Finset.univ : Finset (Fin m)) ×ˢ
      Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter fun AB => (AB.1 ∩ AB.2).card = v
  have hbi : (Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
        pauliWeight xy.1 = r ∧ pauliWeight xy.2 = s ∧
        overlapCount xy.1 xy.2 = v ∧ matchCount xy.1 xy.2 = q) =
      pairsAB.biUnion fun AB =>
        Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
          pauliSupp xy.1 = AB.1 ∧ pauliSupp xy.2 = AB.2 ∧ matchCount xy.1 xy.2 = q := by
    ext ⟨x, y⟩
    simp only [pairsAB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ]
    have hov : overlapCount x y = (pauliSupp x ∩ pauliSupp y).card :=
      congr_arg Finset.card (by ext u; simp [pauliSupp])
    constructor
    · rintro ⟨hr, hs, hv, hq'⟩
      exact ⟨(pauliSupp x, pauliSupp y), ⟨⟨hr, hs⟩, hov ▸ hv⟩, rfl, rfl, hq'⟩
    · rintro ⟨⟨A, B⟩, ⟨⟨hA, hB⟩, hABv⟩, rfl, rfl, hq'⟩
      exact ⟨hA, hB, hov.trans hABv, hq'⟩
  have hdisj : Set.PairwiseDisjoint (pairsAB : Set (Finset (Fin m) × Finset (Fin m)))
      (fun AB => Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
        pauliSupp xy.1 = AB.1 ∧ pauliSupp xy.2 = AB.2 ∧ matchCount xy.1 xy.2 = q) := by
    intro AB1 _ AB2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro xy h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    exact hne (Prod.ext (hm1.1.symm.trans hm2.1) (hm1.2.1.symm.trans hm2.2.1))
  rw [hbi, Finset.card_biUnion hdisj]
  -- For each `(A, B) ∈ pairsAB`, count `(x, y)` with `supp x = A`, `supp y = B`, `match = q`:
  have hperAB : ∀ AB ∈ pairsAB,
      (Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
        pauliSupp xy.1 = AB.1 ∧ pauliSupp xy.2 = AB.2 ∧ matchCount xy.1 xy.2 = q).card =
      Nat.choose v q * 3 ^ (r + s - v) * 2 ^ (v - q) := by
    intro ⟨A, B⟩ hAB
    rcases Finset.mem_filter.mp hAB with ⟨hABp, hABv⟩
    rcases Finset.mem_product.mp hABp with ⟨hA, hB⟩
    have hAc : A.card = r := (Finset.mem_powersetCard.mp hA).2
    have hBc : B.card = s := (Finset.mem_powersetCard.mp hB).2
    let V := A ∩ B
    have hbiQ : (Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
          pauliSupp xy.1 = A ∧ pauliSupp xy.2 = B ∧ matchCount xy.1 xy.2 = q) =
        (Finset.powersetCard q V).biUnion fun Q =>
          Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
            pauliSupp xy.1 = A ∧ pauliSupp xy.2 = B ∧
              (Finset.univ.filter fun u : Fin m => xy.1 u ≠ 0 ∧ xy.1 u = xy.2 u) = Q := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, V]
      constructor
      · rintro ⟨rfl, rfl, hmq⟩
        refine ⟨Finset.univ.filter fun u : Fin m => x u ≠ 0 ∧ x u = y u, ⟨?_, hmq⟩, rfl, rfl, rfl⟩
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨hx, hxy⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxy ▸ hx⟩⟩
      · rintro ⟨Q, ⟨_, hQc⟩, rfl, rfl, hQeq⟩
        exact ⟨rfl, rfl, by rw [matchCount, hQeq, hQc]⟩
    have hdisjQ : Set.PairwiseDisjoint (Finset.powersetCard q V : Set (Finset (Fin m)))
        (fun Q => Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
          pauliSupp xy.1 = A ∧ pauliSupp xy.2 = B ∧
            (Finset.univ.filter fun u : Fin m => xy.1 u ≠ 0 ∧ xy.1 u = xy.2 u) = Q) := by
      intro Q1 _ Q2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro xy h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
    rw [hbiQ, Finset.card_biUnion hdisjQ]
    have hperQ : ∀ Q ∈ Finset.powersetCard q V,
        (Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
          pauliSupp xy.1 = A ∧ pauliSupp xy.2 = B ∧
            (Finset.univ.filter fun u : Fin m => xy.1 u ≠ 0 ∧ xy.1 u = xy.2 u) = Q).card =
        3 ^ (r + s - v) * 2 ^ (v - q) := by
      intro Q hQ
      rcases Finset.mem_powersetCard.mp hQ with ⟨hQV, hQc⟩
      let choice : Fin m → Finset (Fin 4 × Fin 4) := fun u =>
        if u ∈ Q then Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.1 = p.2
        else if u ∈ V then Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2
        else if u ∈ A then Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.2 = 0
        else if u ∈ B then Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 = 0 ∧ p.2 ≠ 0
        else {(0, 0)}
      have hbij : (Finset.univ.filter fun xy : PauliStr m × PauliStr m =>
            pauliSupp xy.1 = A ∧ pauliSupp xy.2 = B ∧
              (Finset.univ.filter fun u : Fin m => xy.1 u ≠ 0 ∧ xy.1 u = xy.2 u) = Q).card =
          (Fintype.piFinset choice).card := by
        refine Finset.card_bij (fun xy _ u => (xy.1 u, xy.2 u)) ?_ ?_ ?_
        · intro ⟨x, y⟩ hm
          rcases (Finset.mem_filter.mp hm).2 with ⟨hxA, hyB, hQeq⟩
          rw [Fintype.mem_piFinset]; intro u
          have huA : u ∈ A ↔ x u ≠ 0 := by rw [← hxA]; simp [pauliSupp]
          have huB : u ∈ B ↔ y u ≠ 0 := by rw [← hyB]; simp [pauliSupp]
          have huQ : u ∈ Q ↔ x u ≠ 0 ∧ x u = y u := by rw [← hQeq]; simp
          by_cases h1 : u ∈ Q
          · simp only [choice, h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact huQ.mp h1
          · by_cases h2 : u ∈ V
            · simp only [choice, h1, h2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases Finset.mem_inter.mp h2 with ⟨ha, hb⟩
              exact ⟨huA.mp ha, huB.mp hb, fun heq => h1 (huQ.mpr ⟨huA.mp ha, heq⟩)⟩
            · by_cases h3 : u ∈ A
              · have hnb : u ∉ B := fun hb => h2 (Finset.mem_inter.mpr ⟨h3, hb⟩)
                simp only [choice, h1, h2, h3, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨huA.mp h3, by by_contra hne; exact hnb (huB.mpr hne)⟩
              · by_cases h4 : u ∈ B
                · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨by by_contra hne; exact h3 (huA.mpr hne), huB.mp h4⟩
                · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
                  exact ⟨by by_contra hne; exact h3 (huA.mpr hne), by by_contra hne; exact h4 (huB.mpr hne)⟩
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
          exact Prod.ext (funext fun u => congr_arg Prod.fst (congr_fun h u))
            (funext fun u => congr_arg Prod.snd (congr_fun h u))
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          refine ⟨(fun u => (f u).1, fun u => (f u).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl⟩
          · ext u; simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            have hfu := hf u
            by_cases h1 : u ∈ Q
            · have hV := hQV h1; have hA' := (Finset.mem_inter.mp hV).1
              simp only [choice, h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
              simp [hA', hfu.1]
            · by_cases h2 : u ∈ V
              · have hA' := (Finset.mem_inter.mp h2).1
                simp only [choice, h1, h2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                simp [hA', hfu.1]
              · by_cases h3 : u ∈ A
                · simp only [choice, h1, h2, h3, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                  simp [h3, hfu.1]
                · by_cases h4 : u ∈ B
                  · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                    simp [h3, hfu.1]
                  · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_singleton] at hfu
                    simp [h3, hfu]
          · ext u; simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            have hfu := hf u
            by_cases h1 : u ∈ Q
            · have hV := hQV h1; have hB' := (Finset.mem_inter.mp hV).2
              simp only [choice, h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
              simp [hB', ← hfu.2, hfu.1]
            · by_cases h2 : u ∈ V
              · have hB' := (Finset.mem_inter.mp h2).2
                simp only [choice, h1, h2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                simp [hB', hfu.2.1]
              · by_cases h3 : u ∈ A
                · have hnb : u ∉ B := fun hb => h2 (Finset.mem_inter.mpr ⟨h3, hb⟩)
                  simp only [choice, h1, h2, h3, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                  simp [hnb, hfu.2]
                · by_cases h4 : u ∈ B
                  · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                    simp [h4, hfu.2]
                  · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_singleton] at hfu
                    simp [h4, hfu]
          · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfu := hf u
            by_cases h1 : u ∈ Q
            · simp only [choice, h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
              simp only [h1, iff_true]; exact hfu
            · by_cases h2 : u ∈ V
              · simp only [choice, h1, h2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                simp [h1, hfu.2.2]
              · by_cases h3 : u ∈ A
                · simp only [choice, h1, h2, h3, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                  simp [h1, hfu.1, hfu.2]
                · by_cases h4 : u ∈ B
                  · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
                    simp [h1, hfu.1]
                  · simp only [choice, h1, h2, h3, h4, ↓reduceIte, Finset.mem_singleton] at hfu
                    simp [h1, hfu]
      rw [hbij, Fintype.card_piFinset]
      have hc_eq : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.1 = p.2).card = 3 := by decide
      have hc_ne : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2).card = 6 := by decide
      have hc_a : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ 0 ∧ p.2 = 0).card = 3 := by decide
      have hc_b : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 = 0 ∧ p.2 ≠ 0).card = 3 := by decide
      have hsite : ∀ u : Fin m, (choice u).card =
          (if u ∈ A ∪ B then 3 else 1) * (if u ∈ V \ Q then 2 else 1) := by
        intro u
        by_cases h1 : u ∈ Q
        · have hV := hQV h1; have hAB' : u ∈ A ∪ B := Finset.mem_union_left B (Finset.mem_inter.mp hV).1
          simp [choice, h1, hAB', hc_eq]
        · by_cases h2 : u ∈ V
          · have hAB' : u ∈ A ∪ B := Finset.mem_union_left B (Finset.mem_inter.mp h2).1
            simp [choice, h1, h2, hAB', hc_ne]
          · by_cases h3 : u ∈ A
            · simp [choice, h1, h2, h3, hc_a]
            · by_cases h4 : u ∈ B
              · simp [choice, h1, h2, h3, h4, hc_b]
              · simp [choice, h1, h2, h3, h4]
      simp_rw [hsite, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      have hf1 : (Finset.univ.filter fun u : Fin m => u ∈ A ∪ B) = A ∪ B := by ext u; simp
      have hf2 : (Finset.univ.filter fun u : Fin m => u ∈ V \ Q) = V \ Q := by ext u; simp
      rw [hf1, hf2, Finset.card_sdiff_of_subset hQV, hABv, hQc]
      have hu_card : (A ∪ B).card = r + s - v := by
        have h1 := Finset.card_union_add_card_inter A B
        change (A ∩ B).card = v at hABv
        omega
      rw [hu_card]
    rw [Finset.sum_congr rfl hperQ, Finset.sum_const, Finset.card_powersetCard, hABv, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hperAB, Finset.sum_const, smul_eq_mul]
  -- Now count `pairsAB.card = C(m, v) * C(m - v, r - v) * C(m - r, s - v)`!
  have hcardAB : pairsAB.card = Nat.choose m v * Nat.choose (m - v) (r - v) * Nat.choose (m - r) (s - v) := by
    let S := (Finset.powersetCard v (Finset.univ : Finset (Fin m))).sigma fun V =>
      (Finset.powersetCard (r - v) Vᶜ).sigma fun A' =>
        Finset.powersetCard (s - v) (V ∪ A')ᶜ
    have hbij : pairsAB.card = S.card := by
      refine Finset.card_bij (fun AB _ => ⟨AB.1 ∩ AB.2, ⟨AB.1 \ AB.2, AB.2 \ AB.1⟩⟩) ?_ ?_ ?_
      · intro ⟨A, B⟩ hAB
        rcases Finset.mem_filter.mp hAB with ⟨hABp, hABv⟩
        rcases Finset.mem_product.mp hABp with ⟨hA, hB⟩
        have hAc : A.card = r := (Finset.mem_powersetCard.mp hA).2
        have hBc : B.card = s := (Finset.mem_powersetCard.mp hB).2
        change (A ∩ B).card = v at hABv
        simp only [S, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨hABv, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro u hu; exact Finset.mem_compl.mpr fun hi => (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp hi).2
        · have h1 := Finset.card_sdiff_add_card_inter A B; omega
        · intro u hu
          refine Finset.mem_compl.mpr fun huUA => ?_
          rcases Finset.mem_union.mp huUA with hi | hs'
          · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp hi).1
          · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hs').1
        · have h1 := Finset.card_sdiff_add_card_inter B A
          rw [Finset.inter_comm] at h1; omega
      · intro ⟨A1, B1⟩ _ ⟨A2, B2⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hV, hA', hB'⟩
        have hAeq : A1 = A2 := by rw [← Finset.sdiff_union_inter A1 B1, ← Finset.sdiff_union_inter A2 B2, hA', hV]
        have hBeq : B1 = B2 := by
          rw [← Finset.sdiff_union_inter B1 A1, ← Finset.sdiff_union_inter B2 A2, hB',
            Finset.inter_comm B1 A1, Finset.inter_comm B2 A2, hV]
        exact Prod.ext hAeq hBeq
      · intro ⟨V, ⟨A', B'⟩⟩ hS
        simp only [S, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        rcases hS with ⟨hVc, ⟨hA'c_sub, hA'c⟩, ⟨hB'c_sub, hB'c⟩⟩
        have hdisVA : Disjoint V A' := Finset.disjoint_left.mpr fun u huV huA => Finset.mem_compl.mp (hA'c_sub huA) huV
        have hdisVB : Disjoint V B' := Finset.disjoint_left.mpr fun u huV huB =>
          Finset.mem_compl.mp (hB'c_sub huB) (Finset.mem_union_left A' huV)
        have hdisAB : Disjoint A' B' := Finset.disjoint_left.mpr fun u huA huB =>
          Finset.mem_compl.mp (hB'c_sub huB) (Finset.mem_union_right V huA)
        have hinter : (V ∪ A') ∩ (V ∪ B') = V := by
          ext u; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨huV | huA, huV' | huB⟩
            · exact huV
            · exact huV
            · exact huV'
            · exact absurd huB (Finset.disjoint_left.mp hdisAB huA)
          · intro huV; exact ⟨Or.inl huV, Or.inl huV⟩
        have hsdA : (V ∪ A') \ (V ∪ B') = A' := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨huV | huA, hn⟩
            · exact absurd (Or.inl huV) hn
            · exact huA
          · intro huA; refine ⟨Or.inr huA, fun h => ?_⟩
            rcases h with huV | huB
            · exact Finset.disjoint_left.mp hdisVA huV huA
            · exact Finset.disjoint_left.mp hdisAB huA huB
        have hsdB : (V ∪ B') \ (V ∪ A') = B' := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨huV | huB, hn⟩
            · exact absurd (Or.inl huV) hn
            · exact huB
          · intro huB; refine ⟨Or.inr huB, fun h => ?_⟩
            rcases h with huV | huA
            · exact Finset.disjoint_left.mp hdisVB huV huB
            · exact Finset.disjoint_left.mp hdisAB huA huB
        refine ⟨(V ∪ A', V ∪ B'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisVA, hVc, hA'c]; omega
        · rw [Finset.card_union_of_disjoint hdisVB, hVc, hB'c]; omega
        · rw [hinter, hVc]
        · simp only [hinter, hsdA, hsdB]
    rw [hbij]
    simp only [S, Finset.card_sigma]
    have hinner : ∀ V ∈ Finset.powersetCard v (Finset.univ : Finset (Fin m)),
        (∑ A' ∈ Finset.powersetCard (r - v) Vᶜ, (Finset.powersetCard (s - v) (V ∪ A')ᶜ).card) =
          Nat.choose (m - v) (r - v) * Nat.choose (m - r) (s - v) := by
      intro V hV
      have hVc : V.card = v := (Finset.mem_powersetCard.mp hV).2
      have hperA : ∀ A' ∈ Finset.powersetCard (r - v) Vᶜ,
          (Finset.powersetCard (s - v) (V ∪ A')ᶜ).card = Nat.choose (m - r) (s - v) := by
        intro A' hA'
        rcases Finset.mem_powersetCard.mp hA' with ⟨hA'sub, hA'c⟩
        have hdis : Disjoint V A' := Finset.disjoint_left.mpr fun u huV huA => Finset.mem_compl.mp (hA'sub huA) huV
        rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          Finset.card_union_of_disjoint hdis, hVc, hA'c]
        congr 1; omega
      rw [Finset.sum_congr rfl hperA, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin, hVc, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  rw [hcardAB]
  push_cast; ring

/-! ### Part 4: 3-Block Equivalence `PauliStr n ≃ S_1 × S_2 × S_3` & GST Factorization -/

/-- Explicit index bijection `(Fin a ⊕ (Fin d × Bool) ⊕ Fin m) ≃ Fin n` for `a + (d + d) + m = n`. -/
def splitIdx {n a d m : ℕ} (h : a + (d + d) + m = n) :
    (Fin a ⊕ (Fin d × Bool) ⊕ Fin m) ≃ Fin n where
  toFun
    | .inl q => ⟨q.1, by omega⟩
    | .inr (.inl (b, false)) => ⟨a + 2 * b.1, by omega⟩
    | .inr (.inl (b, true))  => ⟨a + 2 * b.1 + 1, by omega⟩
    | .inr (.inr s) => ⟨a + 2 * d + s.1, by omega⟩
  invFun q :=
    if h1 : q.1 < a then .inl ⟨q.1, h1⟩
    else if h2 : q.1 < a + 2 * d then
      .inr (.inl (⟨(q.1 - a) / 2, by omega⟩, (q.1 - a) % 2 = 1))
    else .inr (.inr ⟨q.1 - (a + 2 * d), by omega⟩)
  left_inv x := by
    rcases x with q | ⟨⟨b, c⟩ | s⟩
    · simp [q.2]
    · cases c
      · have h1 : ¬ (a + 2 * b.1 < a) := by omega
        have h2 : a + 2 * b.1 < a + 2 * d := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hd : (a + 2 * b.1 - a) / 2 = b.1 := by omega
        have hm : (a + 2 * b.1 - a) % 2 = 0 := by omega
        simp [hd, hm]
      · have h1 : ¬ (a + 2 * b.1 + 1 < a) := by omega
        have h2 : a + 2 * b.1 + 1 < a + 2 * d := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hd : (a + 2 * b.1 + 1 - a) / 2 = b.1 := by omega
        have hm : (a + 2 * b.1 + 1 - a) % 2 = 1 := by omega
        simp [hd, hm]
    · have h1 : ¬ (a + 2 * d + s.1 < a) := by omega
      have h2 : ¬ (a + 2 * d + s.1 < a + 2 * d) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hs : a + 2 * d + s.1 - (a + 2 * d) = s.1 := by omega
      simp [hs]
  right_inv q := by
    by_cases h1 : q.1 < a
    · simp [h1]
    · by_cases h2 : q.1 < a + 2 * d
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hodd : (q.1 - a) % 2 = 1
        · simp only [hodd, decide_true]; ext; simp; omega
        · simp only [hodd, decide_false]; ext; simp; omega
      · simp only [h1, h2, ↓reduceDIte]; ext; simp; omega

/-- Induced equivalence on `PauliStr n` splitting into `S_1 × S_2 × S_3`. -/
def splitPauli {n a d m : ℕ} (h : a + (d + d) + m = n) :
    PauliStr n ≃ (PauliStr a × (Fin d → Fin 4 × Fin 4) × PauliStr m) where
  toFun x :=
    (fun q => x (splitIdx h (.inl q)),
     fun b => (x (splitIdx h (.inr (.inl (b, false)))), x (splitIdx h (.inr (.inl (b, true))))),
     fun s => x (splitIdx h (.inr (.inr s))))
  invFun t := fun q =>
    match (splitIdx h).symm q with
    | .inl i => t.1 i
    | .inr (.inl (b, false)) => (t.2.1 b).1
    | .inr (.inl (b, true))  => (t.2.1 b).2
    | .inr (.inr s) => t.2.2 s
  left_inv x := by
    funext q
    generalize hg : (splitIdx h).symm q = u
    have hq : splitIdx h u = q := by rw [← hg, Equiv.apply_symm_apply]
    simp only [hg]
    rcases u with i | ⟨⟨b, c⟩ | s⟩
    · exact congr_arg x hq
    · cases c <;> exact congr_arg x hq
    · exact congr_arg x hq
  right_inv t := by
    rcases t with ⟨x1, x2, x3⟩
    apply Prod.ext
    · funext i; simp
    · apply Prod.ext
      · funext b; simp
      · funext s; simp

/-- Additive sum over `Fin n` pulled back through `splitIdx`. -/
lemma sum_splitIdx {n a d m : ℕ} (h : a + (d + d) + m = n) (f : Fin n → ℕ) :
    (∑ q : Fin n, f q) =
      (∑ i : Fin a, f (splitIdx h (.inl i))) +
      (∑ b : Fin d, (f (splitIdx h (.inr (.inl (b, false)))) + f (splitIdx h (.inr (.inl (b, true)))))) +
      (∑ s : Fin m, f (splitIdx h (.inr (.inr s)))) := by
  rw [← Equiv.sum_comp (splitIdx h), Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_comm (f (splitIdx h (.inr (.inl (_, true))))), add_assoc]

lemma pauliWeight_split {n a d m : ℕ} (h : a + (d + d) + m = n) (x : PauliStr n) :
    let t := splitPauli h x
    pauliWeight x = pauliWeight t.1 + (∑ b : Fin d, pairWeight1 (t.2.1 b)) + pauliWeight t.2.2 := by
  simp only [pauliWeight, Finset.card_filter]
  rw [sum_splitIdx h]
  rfl

lemma overlapCount_split {n a d m : ℕ} (h : a + (d + d) + m = n) (x y : PauliStr n) :
    let tx := splitPauli h x; let ty := splitPauli h y
    overlapCount x y = overlapCount tx.1 ty.1 + overlapCount2 tx.2.1 ty.2.1 + overlapCount tx.2.2 ty.2.2 := by
  simp only [overlapCount, overlapCount2, Finset.card_filter]
  rw [sum_splitIdx h]
  rfl

lemma matchCount_split {n a d m : ℕ} (h : a + (d + d) + m = n) (x y : PauliStr n) :
    let tx := splitPauli h x; let ty := splitPauli h y
    matchCount x y = matchCount tx.1 ty.1 + matchCount2 tx.2.1 ty.2.1 + matchCount tx.2.2 ty.2.2 := by
  simp only [matchCount, matchCount2, Finset.card_filter]
  rw [sum_splitIdx h]
  rfl

/-- Explicit `{0, 1, -1}` Gijswijt–Schrijver–Tanaka highest-weight vector on `PauliStr n`. -/
def gstVec {n : ℕ} (a k : ℕ) (hak : a ≤ k) (h2k : 2 * k ≤ n + a) (i : ℕ) (x : PauliStr n) : ℤ :=
  let hsum : a + ((k - a) + (k - a)) + (n + a - 2 * k) = n := by omega
  let t := splitPauli hsum x
  vecS1 t.1 * vecS2 t.2.1 * vecS3 (i - k) t.2.2

/-- **Master GST Factorization Theorem**:
For ANY orbit-constant kernel `K x y = f (pairTuple x y)` on `PauliStr n` and ANY `i, j ∈ [k, n + a - k]`,
`∑ x, ∑ y, gstVec i x * K x y * gstVec j y = ∑_{t, p} gstPolyCoeff(n,a,k,i,j,t,p) * f(n-(i+j-t), p, i-t, j-t, t-p)`! -/
theorem gst_inner_eq_poly {n a k i j : ℕ} (hak : a ≤ k) (h2k : 2 * k ≤ n + a)
    (hi1 : k ≤ i) (hi2 : i ≤ n + a - k) (hj1 : k ≤ j) (hj2 : j ≤ n + a - k)
    (f : Tuple5 → ℝ) :
    (∑ x : PauliStr n, ∑ y : PauliStr n,
      (gstVec a k hak h2k i x : ℝ) * f (pairTuple x y) * (gstVec a k hak h2k j y : ℝ)) =
    ∑ t ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (t + 1),
      if a ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ n + t then
        (gstPolyCoeff n a k i j t p : ℝ) * f (n - (i + j - t), p, i - t, j - t, t - p)
      else 0 := by
  set d := k - a
  set m := n + a - 2 * k
  set r := i - k
  set s := j - k
  have hsum : a + (d + d) + m = n := by omega
  have hr_le : r ≤ m := by omega
  have hs_le : s ≤ m := by omega
  -- Pull back the double sum over `(x, y)` through `splitPauli hsum`!
  let e := splitPauli hsum
  have hpull : (∑ x : PauliStr n, ∑ y : PauliStr n,
        (gstVec a k hak h2k i x : ℝ) * f (pairTuple x y) * (gstVec a k hak h2k j y : ℝ)) =
      ∑ xy1 : PauliStr a × PauliStr a,
        ∑ xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4),
          ∑ xy3 : PauliStr m × PauliStr m,
            ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) *
            ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) *
            ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) *
            f (pairTuple (e.symm (xy1.1, xy2.1, xy3.1)) (e.symm (xy1.2, xy2.2, xy3.2))) := by
    rw [← Equiv.sum_comp e.symm]
    trans ∑ tx : PauliStr a × (Fin d → Fin 4 × Fin 4) × PauliStr m,
        ∑ ty : PauliStr a × (Fin d → Fin 4 × Fin 4) × PauliStr m,
          ((vecS1 tx.1 * vecS1 ty.1 : ℤ) : ℝ) *
          ((vecS2 tx.2.1 * vecS2 ty.2.1 : ℤ) : ℝ) *
          ((vecS3 r tx.2.2 * vecS3 s ty.2.2 : ℤ) : ℝ) *
          f (pairTuple (e.symm tx) (e.symm ty))
    · refine Finset.sum_congr rfl fun tx _ => ?_
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun ty _ => ?_
      simp only [gstVec, e, Equiv.apply_symm_apply, Int.cast_mul]
      ring
    · simp only [Fintype.sum_prod_type]
      -- Reorder `(x1, x2, x3, y1, y2, y3) ↔ (x1, y1, x2, y2, x3, y3)`
      calc (∑ x1, ∑ x2, ∑ x3, ∑ y1, ∑ y2, ∑ y3,
              ((vecS1 x1 * vecS1 y1 : ℤ) : ℝ) * ((vecS2 x2 * vecS2 y2 : ℤ) : ℝ) *
                ((vecS3 r x3 * vecS3 s y3 : ℤ) : ℝ) * f (pairTuple (e.symm (x1, x2, x3)) (e.symm (y1, y2, y3))))
          = ∑ x1, ∑ y1, ∑ x2, ∑ x3, ∑ y2, ∑ y3,
              ((vecS1 x1 * vecS1 y1 : ℤ) : ℝ) * ((vecS2 x2 * vecS2 y2 : ℤ) : ℝ) *
                ((vecS3 r x3 * vecS3 s y3 : ℤ) : ℝ) * f (pairTuple (e.symm (x1, x2, x3)) (e.symm (y1, y2, y3))) :=
              Finset.sum_congr rfl fun x1 _ => sum_comm3 _
        _ = ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3,
              ((vecS1 x1 * vecS1 y1 : ℤ) : ℝ) * ((vecS2 x2 * vecS2 y2 : ℤ) : ℝ) *
                ((vecS3 r x3 * vecS3 s y3 : ℤ) : ℝ) * f (pairTuple (e.symm (x1, x2, x3)) (e.symm (y1, y2, y3))) :=
              Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ =>
                Finset.sum_congr rfl fun x2 _ => Finset.sum_comm
  rw [hpull]
  -- On every nonzero term, `pairTuple (e.symm ...) (e.symm ...)` depends ONLY on `(g, l, h, v, q)`!
  have hnz_tuple : ∀ (xy1 : PauliStr a × PauliStr a)
      (xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4))
      (xy3 : PauliStr m × PauliStr m),
      vecS1 xy1.1 * vecS1 xy1.2 ≠ 0 →
      vecS2 xy2.1 * vecS2 xy2.2 ≠ 0 →
      vecS3 r xy3.1 * vecS3 s xy3.2 ≠ 0 →
      pairTuple (e.symm (xy1.1, xy2.1, xy3.1)) (e.symm (xy1.2, xy2.2, xy3.2)) =
        let t := a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2
        let p := matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + matchCount xy3.1 xy3.2
        (n - (i + j - t), p, i - t, j - t, t - p) := by
    intro xy1 xy2 xy3 h1 h2 h3
    rw [pairTuple_of_counts]
    have hs1 := vecS1_support_props h1
    have hs2_all : ∀ b : Fin d, psiPair (xy2.1 b).1 (xy2.1 b).2 * psiPair (xy2.2 b).1 (xy2.2 b).2 ≠ 0 := by
      intro b hb0; apply h2
      simp only [vecS2, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_zero (Finset.mem_univ b) hb0
    have hw2x : (∑ b : Fin d, pairWeight1 (xy2.1 b)) = d := by
      have hterm : ∀ b : Fin d, pairWeight1 (xy2.1 b) = 1 := fun b => (psiPair_nonzero_props _ _ (hs2_all b)).1
      simp [hterm]
    have hw2y : (∑ b : Fin d, pairWeight1 (xy2.2 b)) = d := by
      have hterm : ∀ b : Fin d, pairWeight1 (xy2.2 b) = 1 := fun b => (psiPair_nonzero_props _ _ (hs2_all b)).2.1
      simp [hterm]
    have hw3x : pauliWeight xy3.1 = r := by
      by_contra hne; apply h3; simp [vecS3, hne]
    have hw3y : pauliWeight xy3.2 = s := by
      by_contra hne; apply h3; simp [vecS3, hne]
    have hwx : pauliWeight (e.symm (xy1.1, xy2.1, xy3.1)) = i := by
      rw [pauliWeight_split hsum]; simp only [e, Equiv.apply_symm_apply, hs1.1, hw2x, hw3x]; omega
    have hwy : pauliWeight (e.symm (xy1.2, xy2.2, xy3.2)) = j := by
      rw [pauliWeight_split hsum]; simp only [e, Equiv.apply_symm_apply, hs1.2.1, hw2y, hw3y]; omega
    have hov : overlapCount (e.symm (xy1.1, xy2.1, xy3.1)) (e.symm (xy1.2, xy2.2, xy3.2)) =
        a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2 := by
      rw [overlapCount_split hsum]; simp only [e, Equiv.apply_symm_apply, hs1.2.2]
    have hma : matchCount (e.symm (xy1.1, xy2.1, xy3.1)) (e.symm (xy1.2, xy2.2, xy3.2)) =
        matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + matchCount xy3.1 xy3.2 := by
      rw [matchCount_split hsum]; simp only [e, Equiv.apply_symm_apply]
    rw [hwx, hwy, hov, hma]
  -- Group `xy1` by `g ∈ range (a+1)`, `xy2` by `(l, h)` with `l ≤ d, h ≤ l`, `xy3` by `(v, q)` with `v ≤ m, q ≤ v`!
  have hgroup :
      (∑ xy1 : PauliStr a × PauliStr a,
        ∑ xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4),
          ∑ xy3 : PauliStr m × PauliStr m,
            ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) *
            ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) *
            ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) *
            f (pairTuple (e.symm (xy1.1, xy2.1, xy3.1)) (e.symm (xy1.2, xy2.2, xy3.2)))) =
      ∑ v ∈ Finset.range (m + 1),
        ∑ l ∈ Finset.range (d + 1),
          ∑ g ∈ Finset.range (a + 1),
            ∑ h ∈ Finset.range (l + 1),
              ∑ q ∈ Finset.range (v + 1),
                if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
                  (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                      (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                      (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                  (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                      (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                  (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                  f (n - (i + j - (a + l + v)), g + h + q, i - (a + l + v), j - (a + l + v),
                      (a + l + v) - (g + h + q))
                else 0 := by
    -- First replace `f (pairTuple ...)` by `f (n - (i+j-(a+l+v)), ...)` using `hnz_tuple`
    have hrep : ∀ (xy1 : PauliStr a × PauliStr a)
        (xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4))
        (xy3 : PauliStr m × PauliStr m),
        ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) *
          ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) *
          f (pairTuple (e.symm (xy1.1, xy2.1, xy3.1)) (e.symm (xy1.2, xy2.2, xy3.2))) =
        ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) *
          ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) *
          f (n - (i + j - (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2)),
            matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + matchCount xy3.1 xy3.2,
            i - (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2),
            j - (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2),
            (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2) -
              (matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + matchCount xy3.1 xy3.2)) := by
      intro xy1 xy2 xy3
      by_cases h1 : vecS1 xy1.1 * vecS1 xy1.2 = 0
      · simp [h1]
      · by_cases h2 : vecS2 xy2.1 * vecS2 xy2.2 = 0
        · simp [h2]
        · by_cases h3 : vecS3 r xy3.1 * vecS3 s xy3.2 = 0
          · simp [h3]
          · rw [hnz_tuple xy1 xy2 xy3 h1 h2 h3]
    simp_rw [hrep]
    -- Now fiber `xy1` by `g = matchCount xy1.1 xy1.2 ∈ range (a + 1)`
    have hf1 : ∀ F : ℕ → ℝ,
        (∑ xy1 : PauliStr a × PauliStr a, ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * F (matchCount xy1.1 xy1.2)) =
        ∑ g ∈ Finset.range (a + 1),
          (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) * F g := by
      intro F
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun xy1 : PauliStr a × PauliStr a => matchCount xy1.1 xy1.2)
        (fun xy1 _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin a))))]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hgle : g ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
      have hcon : (∑ xy1 ∈ (Finset.univ.filter fun xy1 : PauliStr a × PauliStr a => matchCount xy1.1 xy1.2 = g),
          ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * F (matchCount xy1.1 xy1.2)) =
          ((∑ xy1 ∈ (Finset.univ.filter fun xy1 : PauliStr a × PauliStr a => matchCount xy1.1 xy1.2 = g),
            vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * F g := by
        rw [Int.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun xy1 hxy1 => by rw [(Finset.mem_filter.mp hxy1).2]
      rw [hcon, sum_vecS1_match a g hgle]
    -- Fiber `xy2` by `(l, h)` with `l ≤ d, h ≤ l`
    have hf2 : ∀ F : ℕ → ℕ → ℝ,
        (∑ xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4),
          ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) * F (overlapCount2 xy2.1 xy2.2) (matchCount2 xy2.1 xy2.2)) =
        ∑ l ∈ Finset.range (d + 1), ∑ h ∈ Finset.range (l + 1),
          (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
            (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) * F l h := by
      intro F
      let S_lh := (Finset.range (d + 1)).sigma fun l => Finset.range (l + 1)
      have hsub : (∑ xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4),
            ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) * F (overlapCount2 xy2.1 xy2.2) (matchCount2 xy2.1 xy2.2)) =
          ∑ xy2 ∈ (Finset.univ.filter fun xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
            (⟨overlapCount2 xy2.1 xy2.2, matchCount2 xy2.1 xy2.2⟩ : Σ _ : ℕ, ℕ) ∈ S_lh),
            ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) * F (overlapCount2 xy2.1 xy2.2) (matchCount2 xy2.1 xy2.2) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun xy2 _ hnot => ?_
        have hzero : vecS2 xy2.1 * vecS2 xy2.2 = 0 := by
          by_contra hne
          apply hnot
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hall : ∀ b : Fin d, psiPair (xy2.1 b).1 (xy2.1 b).2 * psiPair (xy2.2 b).1 (xy2.2 b).2 ≠ 0 := by
            intro b hb0; apply hne; simp only [vecS2, ← Finset.prod_mul_distrib]
            exact Finset.prod_eq_zero (Finset.mem_univ b) hb0
          have hl_le : overlapCount2 xy2.1 xy2.2 ≤ d := by
            have h1 : ∀ b : Fin d, pairOverlap1 (xy2.1 b) (xy2.2 b) ≤ 1 := fun b => by
              rcases (psiPair_nonzero_props _ _ (hall b)).2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            calc overlapCount2 xy2.1 xy2.2 = ∑ b : Fin d, pairOverlap1 (xy2.1 b) (xy2.2 b) := rfl
              _ ≤ ∑ _b : Fin d, 1 := Finset.sum_le_sum fun b _ => h1 b
              _ = d := by simp
          have hh_le : matchCount2 xy2.1 xy2.2 ≤ overlapCount2 xy2.1 xy2.2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            rcases (psiPair_nonzero_props _ _ (hall b)).2.2 with ⟨h0, hm0⟩ | ⟨h1, hm0⟩ | ⟨h1, hm1⟩ <;> omega
          simp only [S_lh, Finset.mem_sigma, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le hl_le, Nat.lt_succ_of_le hh_le⟩
        simp [hzero]
      rw [hsub]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
          (⟨overlapCount2 xy2.1 xy2.2, matchCount2 xy2.1 xy2.2⟩ : Σ _ : ℕ, ℕ))
        (fun xy2 hxy2 => (Finset.mem_filter.mp hxy2).2)]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun h hh => ?_
      have hlle : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hhle : h ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hfil : ((Finset.univ.filter fun xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
            (⟨overlapCount2 xy2.1 xy2.2, matchCount2 xy2.1 xy2.2⟩ : Σ _ : ℕ, ℕ) ∈ S_lh).filter
            fun xy2 => (⟨overlapCount2 xy2.1 xy2.2, matchCount2 xy2.1 xy2.2⟩ : Σ _ : ℕ, ℕ) = ⟨l, h⟩) =
          Finset.univ.filter fun xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
            overlapCount2 xy2.1 xy2.2 = l ∧ matchCount2 xy2.1 xy2.2 = h := by
        ext xy2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.inj_iff, heq_eq_eq,
          S_lh, Finset.mem_sigma, Finset.mem_range]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, h1, h2⟩
      rw [hfil]
      have hcon : (∑ xy2 ∈ (Finset.univ.filter fun xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
            overlapCount2 xy2.1 xy2.2 = l ∧ matchCount2 xy2.1 xy2.2 = h),
          ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) * F (overlapCount2 xy2.1 xy2.2) (matchCount2 xy2.1 xy2.2)) =
          ((∑ xy2 ∈ (Finset.univ.filter fun xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4) =>
            overlapCount2 xy2.1 xy2.2 = l ∧ matchCount2 xy2.1 xy2.2 = h),
            vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) * F l h := by
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xy2 hxy2 => ?_
        rcases (Finset.mem_filter.mp hxy2).2 with ⟨h1, h2⟩
        rw [h1, h2]
      rw [hcon, sum_vecS2_overlap_match d l h hlle hhle]
    -- Fiber `xy3` by `(v, q)` with `v ≤ m, q ≤ v`
    have hf3 : ∀ F : ℕ → ℕ → ℝ,
        (∑ xy3 : PauliStr m × PauliStr m,
          ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) * F (overlapCount xy3.1 xy3.2) (matchCount xy3.1 xy3.2)) =
        ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1),
          if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
            (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
              (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
              (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) * F v q
          else 0 := by
      intro F
      let S_vq := (Finset.range (m + 1)).sigma fun v => Finset.range (v + 1)
      have hmaps : ∀ xy3 : PauliStr m × PauliStr m,
          (⟨overlapCount xy3.1 xy3.2, matchCount xy3.1 xy3.2⟩ : Σ _ : ℕ, ℕ) ∈ S_vq := by
        intro xy3
        simp only [S_vq, Finset.mem_sigma, Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)),
          Nat.lt_succ_of_le (Finset.card_le_card fun q hq =>
            let h := (Finset.mem_filter.mp hq).2
            Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.1, h.2 ▸ h.1⟩)⟩
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun xy3 : PauliStr m × PauliStr m => (⟨overlapCount xy3.1 xy3.2, matchCount xy3.1 xy3.2⟩ : Σ _ : ℕ, ℕ))
        (fun xy3 _ => hmaps xy3)]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun q hq => ?_
      have hqle : q ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hcon : (∑ xy3 ∈ (Finset.univ.filter fun xy3 : PauliStr m × PauliStr m =>
            (⟨overlapCount xy3.1 xy3.2, matchCount xy3.1 xy3.2⟩ : Σ _ : ℕ, ℕ) = ⟨v, q⟩),
          ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) * F (overlapCount xy3.1 xy3.2) (matchCount xy3.1 xy3.2)) =
          (((Finset.univ.filter fun xy3 : PauliStr m × PauliStr m =>
            pauliWeight xy3.1 = r ∧ pauliWeight xy3.2 = s ∧
            overlapCount xy3.1 xy3.2 = v ∧ matchCount xy3.1 xy3.2 = q).card : ℤ) : ℝ) * F v q := by
        have hstep1 : (∑ xy3 ∈ (Finset.univ.filter fun xy3 : PauliStr m × PauliStr m =>
              (⟨overlapCount xy3.1 xy3.2, matchCount xy3.1 xy3.2⟩ : Σ _ : ℕ, ℕ) = ⟨v, q⟩),
            ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) * F (overlapCount xy3.1 xy3.2) (matchCount xy3.1 xy3.2)) =
            (∑ xy3 ∈ (Finset.univ.filter fun xy3 : PauliStr m × PauliStr m =>
              pauliWeight xy3.1 = r ∧ pauliWeight xy3.2 = s ∧
              overlapCount xy3.1 xy3.2 = v ∧ matchCount xy3.1 xy3.2 = q), F v q) := by
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun xy3 : PauliStr m × PauliStr m =>
              pauliWeight xy3.1 = r ∧ pauliWeight xy3.2 = s ∧
              overlapCount xy3.1 xy3.2 = v ∧ matchCount xy3.1 xy3.2 = q)]
          · refine Finset.sum_congr rfl fun xy3 hxy3 => ?_
            rcases (Finset.mem_filter.mp hxy3).2 with ⟨h1, h2, h3, h4⟩
            simp [vecS3, h1, h2, h3, h4]
          · intro xy3 hxy3
            rcases (Finset.mem_filter.mp hxy3).2 with ⟨_, _, h3, h4⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h3, h4]⟩
          · intro xy3 hxy3 hnot
            have h34 : overlapCount xy3.1 xy3.2 = v ∧ matchCount xy3.1 xy3.2 = q := by
              simpa [Sigma.mk.inj_iff] using (Finset.mem_filter.mp hxy3).2
            have hne : ¬ (pauliWeight xy3.1 = r ∧ pauliWeight xy3.2 = s) := fun h12 =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12.1, h12.2, h34.1, h34.2⟩)
            by_cases hr' : pauliWeight xy3.1 = r
            · have hs' : pauliWeight xy3.2 ≠ s := fun hs'' => hne ⟨hr', hs''⟩
              simp [vecS3, hs']
            · simp [vecS3, hr']
        rw [hstep1, Finset.sum_const, nsmul_eq_mul]; norm_cast
      rw [hcon]
      split_ifs with hcond
      · rw [card_S3_counts m r s v q hcond.1 hcond.2.1 hcond.2.2 hqle]
      · have hempty : (Finset.univ.filter fun xy3 : PauliStr m × PauliStr m =>
            pauliWeight xy3.1 = r ∧ pauliWeight xy3.2 = s ∧
            overlapCount xy3.1 xy3.2 = v ∧ matchCount xy3.1 xy3.2 = q) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨x, y⟩ _ ⟨h1, h2, h3, _⟩
          have hle1 : overlapCount x y ≤ pauliWeight x :=
            Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
          have hle2 : overlapCount x y ≤ pauliWeight y :=
            Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.2⟩
          have hun : (pauliSupp x ∪ pauliSupp y).card ≤ m :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
          have hui := Finset.card_union_add_card_inter (pauliSupp x) (pauliSupp y)
          have hov : overlapCount x y = (pauliSupp x ∩ pauliSupp y).card :=
            congr_arg Finset.card (by ext u; simp [pauliSupp])
          have hsx : (pauliSupp x).card = r := h1
          have hsy : (pauliSupp y).card = s := h2
          have hle1' : (pauliSupp x ∩ pauliSupp y).card ≤ (pauliSupp x).card :=
            Finset.card_le_card Finset.inter_subset_left
          have hle2' : (pauliSupp x ∩ pauliSupp y).card ≤ (pauliSupp y).card :=
            Finset.card_le_card Finset.inter_subset_right
          change overlapCount x y = v at h3
          apply hcond; exact ⟨by omega, by omega, by omega⟩
        simp [hempty]
    -- Apply `hf1`, `hf2`, `hf3` sequentially!
    have hstep1 : ∀ (xy1 : PauliStr a × PauliStr a)
        (xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4)),
        (∑ xy3 : PauliStr m × PauliStr m,
          ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) *
            ((vecS3 r xy3.1 * vecS3 s xy3.2 : ℤ) : ℝ) *
            f (n - (i + j - (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2)),
              matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + matchCount xy3.1 xy3.2,
              i - (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2),
              j - (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2),
              (a + overlapCount2 xy2.1 xy2.2 + overlapCount xy3.1 xy3.2) -
                (matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + matchCount xy3.1 xy3.2))) =
        ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) *
          ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1),
            if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
              (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
              f (n - (i + j - (a + overlapCount2 xy2.1 xy2.2 + v)),
                matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + q,
                i - (a + overlapCount2 xy2.1 xy2.2 + v),
                j - (a + overlapCount2 xy2.1 xy2.2 + v),
                (a + overlapCount2 xy2.1 xy2.2 + v) -
                  (matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + q))
            else 0 := by
      intro xy1 xy2
      rw [← hf3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy3 _ => by ring
    simp_rw [hstep1]
    have hstep2 : ∀ (xy1 : PauliStr a × PauliStr a),
        (∑ xy2 : (Fin d → Fin 4 × Fin 4) × (Fin d → Fin 4 × Fin 4),
          ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) * ((vecS2 xy2.1 * vecS2 xy2.2 : ℤ) : ℝ) *
            ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1),
              if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
                (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                  (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                  (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                f (n - (i + j - (a + overlapCount2 xy2.1 xy2.2 + v)),
                  matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + q,
                  i - (a + overlapCount2 xy2.1 xy2.2 + v),
                  j - (a + overlapCount2 xy2.1 xy2.2 + v),
                  (a + overlapCount2 xy2.1 xy2.2 + v) -
                    (matchCount xy1.1 xy1.2 + matchCount2 xy2.1 xy2.2 + q))
              else 0) =
        ((vecS1 xy1.1 * vecS1 xy1.2 : ℤ) : ℝ) *
          ∑ l ∈ Finset.range (d + 1), ∑ h ∈ Finset.range (l + 1),
            (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
              (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
            ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1),
              if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
                (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                  (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                  (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                f (n - (i + j - (a + l + v)),
                  matchCount xy1.1 xy1.2 + h + q,
                  i - (a + l + v), j - (a + l + v),
                  (a + l + v) - (matchCount xy1.1 xy1.2 + h + q))
              else 0 := by
      intro xy1
      rw [← hf2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy2 _ => by ring
    simp_rw [hstep2]
    rw [hf1 (fun g => ∑ l ∈ Finset.range (d + 1), ∑ h ∈ Finset.range (l + 1),
      (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
        (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
      ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1),
        if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
          (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
            (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
            (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
          f (n - (i + j - (a + l + v)), g + h + q, i - (a + l + v), j - (a + l + v),
            (a + l + v) - (g + h + q))
        else 0)]
    -- Reorder nested finite sums `(g, l, h, v, q)` → `(v, l, g, h, q)`!
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ l ∈ Finset.range (d + 1), ∑ g ∈ Finset.range (a + 1),
        ∑ h ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1),
          if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
            (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
            (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
            (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
            f (n - (i + j - (a + l + v)), g + h + q, i - (a + l + v), j - (a + l + v),
                (a + l + v) - (g + h + q))
          else 0
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ =>
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    · -- Swap `v` to the outermost sum!
      have hswap : ∀ F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ,
          (∑ l ∈ Finset.range (d + 1), ∑ g ∈ Finset.range (a + 1),
            ∑ h ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1), F v l g h q) =
          ∑ v ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (d + 1),
            ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (v + 1), F v l g h q := by
        intro F
        calc (∑ l ∈ Finset.range (d + 1), ∑ g ∈ Finset.range (a + 1),
                ∑ h ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (v + 1), F v l g h q)
            = ∑ l ∈ Finset.range (d + 1), ∑ g ∈ Finset.range (a + 1),
                ∑ v ∈ Finset.range (m + 1), ∑ h ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (v + 1), F v l g h q :=
                Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
          _ = ∑ l ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (m + 1),
                ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (v + 1), F v l g h q :=
                Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = ∑ v ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (d + 1),
                ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (v + 1), F v l g h q :=
                Finset.sum_comm
      exact hswap _
  rw [hgroup]
  -- Finally, reindex `l = t - a - v` and `q = p - g - h` to match `gstPolyCoeff`!
  -- Notice `a + l + v ≤ n` (since `l ≤ d = k - a` and `v ≤ m = n + a - 2k` ⇒ `a + l + v ≤ n + a - k ≤ n`)
  -- and `g + h + q ≤ a + l + v`!
  trans ∑ t ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (t + 1),
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v ∧ a + v ≤ t ∧ t - a - v ≤ d then
          let l := t - a - v
          ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
            if g + h ≤ p ∧ p - g - h ≤ v then
              let q := p - g - h
              (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                  (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                  (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
              (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                  (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
              (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
              f (n - (i + j - t), p, i - t, j - t, t - p)
            else 0
        else 0
  · symm
    trans ∑ v ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (t + 1),
        if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v ∧ a + v ≤ t ∧ t - a - v ≤ d then
          let l := t - a - v
          ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
            if g + h ≤ p ∧ p - g - h ≤ v then
              let q := p - g - h
              (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                  (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                  (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
              (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                  (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
              (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
              f (n - (i + j - t), p, i - t, j - t, t - p)
            else 0
        else 0
    · trans ∑ t ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (m + 1), ∑ p ∈ Finset.range (t + 1),
          if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v ∧ a + v ≤ t ∧ t - a - v ≤ d then
            let l := t - a - v
            ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
              if g + h ≤ p ∧ p - g - h ≤ v then
                let q := p - g - h
                (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                    (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                    (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                    (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                f (n - (i + j - t), p, i - t, j - t, t - p)
              else 0
          else 0
      · exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hvle : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      by_cases hvr : v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v
      · have hl_eq : ∀ l : ℕ, l ≤ d →
            (∑ p ∈ Finset.range (a + l + v + 1),
              ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
                if g + h ≤ p ∧ p - g - h ≤ v then
                  let q := p - g - h
                  (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                      (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                      (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                  (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                      (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                  (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                  f (n - (i + j - (a + l + v)), p, i - (a + l + v), j - (a + l + v), (a + l + v) - p)
                else 0) =
            ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (v + 1),
              (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                  (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                  (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
              (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                  (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
              (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
              f (n - (i + j - (a + l + v)), g + h + q, i - (a + l + v), j - (a + l + v),
                  (a + l + v) - (g + h + q)) := by
          intro l hl
          trans ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
              ∑ p ∈ Finset.range (a + l + v + 1),
                if g + h ≤ p ∧ p - g - h ≤ v then
                  let q := p - g - h
                  (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                      (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                      (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                  (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                      (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                  (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                  f (n - (i + j - (a + l + v)), p, i - (a + l + v), j - (a + l + v), (a + l + v) - p)
                else 0
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun h hh => ?_
            have hgle : g ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
            have hhle : h ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
            rw [← Finset.sum_filter]
            symm
            refine Finset.sum_bij (fun q _ => g + h + q) ?_ ?_ ?_ ?_
            · intro q hq
              have hqle : q ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
            · intro q1 _ q2 _ heq; omega
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
              exact ⟨p - g - h, Finset.mem_range.mpr (by omega), by omega⟩
            · intro q _
              have hsub : g + h + q - g - h = q := by omega
              simp only [hsub]
        have hstep_t : (∑ t ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (t + 1),
              if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v ∧ a + v ≤ t ∧ t - a - v ≤ d then
                let l := t - a - v
                ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
                  if g + h ≤ p ∧ p - g - h ≤ v then
                    let q := p - g - h
                    (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                        (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                        (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                    (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                        (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                    (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                    f (n - (i + j - t), p, i - t, j - t, t - p)
                  else 0
              else 0) =
            ∑ t ∈ ((Finset.range (n + 1)).filter fun t => a + v ≤ t ∧ t - a - v ≤ d),
              ∑ p ∈ Finset.range (t + 1),
                let l := t - a - v
                ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
                  if g + h ≤ p ∧ p - g - h ≤ v then
                    let q := p - g - h
                    (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                        (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                        (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                    (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                        (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                    (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                    f (n - (i + j - t), p, i - t, j - t, t - p)
                  else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : a + v ≤ t ∧ t - a - v ≤ d
          · simp only [ht, hvr, and_self, ↓reduceIte]
          · simp only [ht, hvr, and_false, ↓reduceIte, Finset.sum_const_zero]
        rw [hstep_t]
        symm
        refine Finset.sum_bij (fun l _ => a + l + v) ?_ ?_ ?_ ?_
        · intro l hl
          have hlle : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
        · intro l1 _ l2 _ heq; omega
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨_, h1, h2⟩
          exact ⟨t - a - v, Finset.mem_range.mpr (by omega), by omega⟩
        · intro l hl
          have hlle : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hsub : a + l + v - a - v = l := by omega
          simp only [hvr, ↓reduceIte, hsub]
          exact (hl_eq l hlle).symm
      · have hL0 : (∑ t ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (t + 1),
              if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v ∧ a + v ≤ t ∧ t - a - v ≤ d then
                let l := t - a - v
                ∑ g ∈ Finset.range (a + 1), ∑ h ∈ Finset.range (l + 1),
                  if g + h ≤ p ∧ p - g - h ≤ v then
                    let q := p - g - h
                    (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                        (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                        (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                    (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                        (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                    (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                    f (n - (i + j - t), p, i - t, j - t, t - p)
                  else 0
              else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun p _ => by
            have hnot : ¬ (v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v ∧ a + v ≤ t ∧ t - a - v ≤ d) :=
              fun ⟨h1, h2, h3, _, _⟩ => hvr ⟨h1, h2, h3⟩
            simp only [hnot, ↓reduceIte]
        have hR0 : (∑ l ∈ Finset.range (d + 1), ∑ g ∈ Finset.range (a + 1),
              ∑ h ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (v + 1),
                if v ≤ r ∧ v ≤ s ∧ r + s ≤ m + v then
                  (((Nat.choose m v : ℤ) * (Nat.choose (m - v) (r - v) : ℤ) *
                      (Nat.choose (m - r) (s - v) : ℤ) * (3 : ℤ) ^ (r + s - v) *
                      (Nat.choose v q : ℤ) * (2 : ℤ) ^ (v - q) : ℤ) : ℝ) *
                  (((Nat.choose d l : ℤ) * (-18 : ℤ) ^ (d - l) * (6 : ℤ) ^ l *
                      (Nat.choose l h : ℤ) * (2 : ℤ) ^ (l - h) : ℤ) : ℝ) *
                  (((-1 : ℤ) ^ (a - g) * (Nat.choose a g : ℤ) * (2 : ℤ) ^ a : ℤ) : ℝ) *
                  f (n - (i + j - (a + l + v)), g + h + q, i - (a + l + v), j - (a + l + v),
                      (a + l + v) - (g + h + q))
                else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hvr]
        rw [hL0, hR0]
  · refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun p hp => ?_
    have htle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hple : p ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    split_ifs with hvalid
    · unfold gstPolyCoeff
      simp only [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hvcond
      · simp only [Int.cast_mul, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
        split_ifs <;> push_cast <;> ring
      · simp
    · refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hvcond
      · exfalso; apply hvalid
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rfl

/-! ### Part 5: Positive Semidefiniteness of All 20 `TERW_P_P_P` and All 16 `TERW6_T_T_R` Blocks -/

/-- Exact rational entry coefficient of 7-qubit Terwilliger block `(a, k)` at `(i_rel, j_rel)`
for canonical variable `c : Fin 56` (exact match to `verify_k26_certs_independent.py` lines 422–443). -/
def terw7Coeff (a k ir jr : ℕ) (c : Fin 56) : ℚ :=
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
          let sgn4 : ℚ := if (n4 / 2) % 2 = 1 then -1 else 1
          ((bv * sv : ℤ) : ℚ) / (3 : ℚ) ^ t *
            (sgn4 / ((3 : ℚ) ^ (n1 + n2 + n3) * (6 : ℚ) ^ n4))
        else 0
    else 0

/-- Exact rational entry coefficient of 6-qubit partial-trace complement Terwilliger block `(a, k)`
at `(i_rel, j_rel)` for canonical variable `c : Fin 56` (exact match to
`verify_k26_certs_independent.py` lines 450–476). -/
def terw6Coeff (K : ℕ) (α : ℚ) (a k ir jr : ℕ) (c : Fin 56) : ℚ :=
  let i := k + ir
  let j := k + jr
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
          let sgn4 : ℚ := if (m4 / 2) % 2 = 1 then -1 else 1
          let trFac : ℚ := if m2 = 0 ∧ m3 = 0 ∧ m4 = 0 then α * 64 / (2 * (K : ℚ)) - 1 else -1
          (8 : ℚ) * trFac *
            (((bv * sv : ℤ) : ℚ) / (3 : ℚ) ^ t *
              (sgn4 / ((3 : ℚ) ^ (m1 + m2 + m3) * (6 : ℚ) ^ m4)))
        else 0
    else 0

/-- Generic block-PSD theorem from any orbit-constant PSD kernel + GST integer identity! -/
lemma block_psd_of_gst_kernel {n a k : ℕ} (hak : a ≤ k) (h2k : 2 * k ≤ n + a)
    (f : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr n → ℝ, 0 ≤ ∑ x : PauliStr n, ∑ y : PauliStr n,
      w x * f (pairTuple x y) * w y)
    (hID : ∀ i j t p, k ≤ i → i ≤ n + a - k → k ≤ j → j ≤ n + a - k →
      a ≤ t → t ≤ i → t ≤ j → i + j ≤ n + t → p ≤ t →
      (3 : ℤ) ^ a * gstPolyCoeff n a k i j t p =
        (2 : ℤ) ^ k * (3 : ℤ) ^ (i + j - t) *
          betaFn (i - a) (j - a) (k - a) (n - a) (t - a) * sFn a t p)
    (v : Fin (n + a - 2 * k + 1) → ℝ) :
    0 ≤ ∑ ir : Fin (n + a - 2 * k + 1), ∑ jr : Fin (n + a - 2 * k + 1),
      v ir *
        (∑ t ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (t + 1),
          if a ≤ t ∧ t ≤ k + ir.1 ∧ t ≤ k + jr.1 ∧ (k + ir.1) + (k + jr.1) ≤ n + t then
            ((betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (n - a) (t - a) * sFn a t p : ℤ) : ℝ) /
              (3 : ℝ) ^ t *
              f (n - ((k + ir.1) + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p)
          else 0) *
      v jr := by
  let sz := n + a - 2 * k + 1
  let w : PauliStr n → ℝ := fun x =>
    ∑ ir : Fin sz, (v ir / (3 : ℝ) ^ (k + ir.1)) * (gstVec a k hak h2k (k + ir.1) x : ℝ)
  have hnonneg : 0 ≤ ∑ x : PauliStr n, ∑ y : PauliStr n, w x * f (pairTuple x y) * w y :=
    hK_psd w
  have hexpand : (∑ x : PauliStr n, ∑ y : PauliStr n, w x * f (pairTuple x y) * w y) =
      ((2 : ℝ) ^ k / (3 : ℝ) ^ a) *
        ∑ ir : Fin sz, ∑ jr : Fin sz,
          v ir *
            (∑ t ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (t + 1),
              if a ≤ t ∧ t ≤ k + ir.1 ∧ t ≤ k + jr.1 ∧ (k + ir.1) + (k + jr.1) ≤ n + t then
                ((betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (n - a) (t - a) * sFn a t p : ℤ) : ℝ) /
                  (3 : ℝ) ^ t *
                  f (n - ((k + ir.1) + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p)
              else 0) *
          v jr := by
    have h1 : (∑ x : PauliStr n, ∑ y : PauliStr n, w x * f (pairTuple x y) * w y) =
        ∑ ir : Fin sz, ∑ jr : Fin sz,
          (v ir / (3 : ℝ) ^ (k + ir.1)) * (v jr / (3 : ℝ) ^ (k + jr.1)) *
            ∑ x : PauliStr n, ∑ y : PauliStr n,
              (gstVec a k hak h2k (k + ir.1) x : ℝ) * f (pairTuple x y) *
                (gstVec a k hak h2k (k + jr.1) y : ℝ) := by
      trans ∑ x : PauliStr n, ∑ y : PauliStr n, ∑ ir : Fin sz, ∑ jr : Fin sz,
          (v ir / (3 : ℝ) ^ (k + ir.1)) * (v jr / (3 : ℝ) ^ (k + jr.1)) *
            ((gstVec a k hak h2k (k + ir.1) x : ℝ) * f (pairTuple x y) *
              (gstVec a k hak h2k (k + jr.1) y : ℝ))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [w]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ir _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jr _ => by ring
      · trans ∑ ir : Fin sz, ∑ jr : Fin sz, ∑ x : PauliStr n, ∑ y : PauliStr n,
            (v ir / (3 : ℝ) ^ (k + ir.1)) * (v jr / (3 : ℝ) ^ (k + jr.1)) *
              ((gstVec a k hak h2k (k + ir.1) x : ℝ) * f (pairTuple x y) *
                (gstVec a k hak h2k (k + jr.1) y : ℝ))
        · calc (∑ x, ∑ y, ∑ ir, ∑ jr,
                  (v ir / (3 : ℝ) ^ (k + ir.1)) * (v jr / (3 : ℝ) ^ (k + jr.1)) *
                    ((gstVec a k hak h2k (k + ir.1) x : ℝ) * f (pairTuple x y) *
                      (gstVec a k hak h2k (k + jr.1) y : ℝ)))
              = ∑ ir, ∑ x, ∑ y, ∑ jr,
                  (v ir / (3 : ℝ) ^ (k + ir.1)) * (v jr / (3 : ℝ) ^ (k + jr.1)) *
                    ((gstVec a k hak h2k (k + ir.1) x : ℝ) * f (pairTuple x y) *
                      (gstVec a k hak h2k (k + jr.1) y : ℝ)) := sum_comm3 _
            _ = ∑ ir, ∑ jr, ∑ x, ∑ y,
                  (v ir / (3 : ℝ) ^ (k + ir.1)) * (v jr / (3 : ℝ) ^ (k + jr.1)) *
                    ((gstVec a k hak h2k (k + ir.1) x : ℝ) * f (pairTuple x y) *
                      (gstVec a k hak h2k (k + jr.1) y : ℝ)) :=
                  Finset.sum_congr rfl fun _ _ => sum_comm3 _
        · refine Finset.sum_congr rfl fun ir _ => Finset.sum_congr rfl fun jr _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ =>
            (Finset.mul_sum Finset.univ (fun y : PauliStr n =>
              (gstVec a k hak h2k (k + ir.1) x : ℝ) * f (pairTuple x y) *
                (gstVec a k hak h2k (k + jr.1) y : ℝ)) _).symm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ir _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jr _ => ?_
    have hi1 : k ≤ k + ir.1 := Nat.le_add_right _ _
    have hi2 : k + ir.1 ≤ n + a - k := by have := ir.2; omega
    have hj1 : k ≤ k + jr.1 := Nat.le_add_right _ _
    have hj2 : k + jr.1 ≤ n + a - k := by have := jr.2; omega
    rw [gst_inner_eq_poly hak h2k hi1 hi2 hj1 hj2 f]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun p hp => ?_
    have hp_le : p ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    split_ifs with hcond
    · have hid := hID (k + ir.1) (k + jr.1) t p hi1 hi2 hj1 hj2 hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 hp_le
      have hidR : (3 : ℝ) ^ a * (gstPolyCoeff n a k (k + ir.1) (k + jr.1) t p : ℝ) =
          (2 : ℝ) ^ k * (3 : ℝ) ^ (k + ir.1 + (k + jr.1) - t) *
            ((betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (n - a) (t - a) * sFn a t p : ℤ) : ℝ) := by
        have h : (((3 : ℤ) ^ a * gstPolyCoeff n a k (k + ir.1) (k + jr.1) t p : ℤ) : ℝ) =
            (((2 : ℤ) ^ k * (3 : ℤ) ^ (k + ir.1 + (k + jr.1) - t) *
              betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (n - a) (t - a) * sFn a t p : ℤ) : ℝ) := by
          exact_mod_cast hid
        push_cast at h ⊢; linarith
      have hpow_add : (3 : ℝ) ^ (k + ir.1 + (k + jr.1) - t) * (3 : ℝ) ^ t =
          (3 : ℝ) ^ (k + ir.1) * (3 : ℝ) ^ (k + jr.1) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have h3a : (3 : ℝ) ^ a ≠ 0 := by positivity
      have h3i : (3 : ℝ) ^ (k + ir.1) ≠ 0 := by positivity
      have h3j : (3 : ℝ) ^ (k + jr.1) ≠ 0 := by positivity
      have h3t : (3 : ℝ) ^ t ≠ 0 := by positivity
      have hg_val : (gstPolyCoeff n a k (k + ir.1) (k + jr.1) t p : ℝ) /
          ((3 : ℝ) ^ (k + ir.1) * (3 : ℝ) ^ (k + jr.1)) =
          ((2 : ℝ) ^ k / (3 : ℝ) ^ a) *
            (((betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (n - a) (t - a) * sFn a t p : ℤ) : ℝ) /
              (3 : ℝ) ^ t) := by
        field_simp [h3a, h3i, h3j, h3t]
        calc (gstPolyCoeff n a k (k + ir.1) (k + jr.1) t p : ℝ) * (3 : ℝ) ^ a * (3 : ℝ) ^ t
            = ((3 : ℝ) ^ a * (gstPolyCoeff n a k (k + ir.1) (k + jr.1) t p : ℝ)) * (3 : ℝ) ^ t := by ring
          _ = (2 : ℝ) ^ k * ((3 : ℝ) ^ (k + ir.1 + (k + jr.1) - t) * (3 : ℝ) ^ t) *
                ((betaFn (k + ir.1 - a) (k + jr.1 - a) (k - a) (n - a) (t - a) * sFn a t p : ℤ) : ℝ) := by
                rw [hidR]; ring
          _ = _ := by rw [hpow_add]; ring
      calc (v ir / (3 : ℝ) ^ (k + ir.1)) * (v jr / (3 : ℝ) ^ (k + jr.1)) *
            ((gstPolyCoeff n a k (k + ir.1) (k + jr.1) t p : ℝ) *
              f (n - (k + ir.1 + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p))
          = v ir * v jr *
              ((gstPolyCoeff n a k (k + ir.1) (k + jr.1) t p : ℝ) /
                ((3 : ℝ) ^ (k + ir.1) * (3 : ℝ) ^ (k + jr.1))) *
              f (n - (k + ir.1 + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p) := by ring
        _ = _ := by rw [hg_val]; ring
    · simp
  rw [hexpand] at hnonneg
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k / (3 : ℝ) ^ a := by positivity
  exact nonneg_of_mul_nonneg_right hnonneg hpos

/-- **First-Principles Theorem (20 Blocks `TERW_P_P_P`)**:
For every `IsQuantumCode 7 K P` and every valid Terwilliger block `(a, k)` (`a ≤ k, 2k ≤ 7 + a`),
the `(7 + a - 2k + 1) × (7 + a - 2k + 1)` matrix `M^{(a, k)}(canonMoment7 P)` is PSD! -/
theorem terw7_PPP_block_psd {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (a k : ℕ) (hak : a ≤ k) (h2k : 2 * k ≤ 7 + a)
    (v : Fin (7 + a - 2 * k + 1) → ℝ) :
    0 ≤ ∑ ir : Fin (7 + a - 2 * k + 1), ∑ jr : Fin (7 + a - 2 * k + 1),
      v ir * (∑ c : Fin 56, (terw7Coeff a k ir.1 jr.1 c : ℝ) * canonMoment7 P c) * v jr := by
  let f : Tuple5 → ℝ := fun t =>
    if t.2.2.2.2 % 2 = 0 then
      (((-1 : ℝ) ^ (t.2.2.2.2 / 2)) /
        ((3 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * (6 : ℝ) ^ t.2.2.2.2)) *
        canonMoment7 P (toC7 t)
    else 0
  have hK_psd : ∀ w : PauliStr 7 → ℝ, 0 ≤ ∑ x : PauliStr 7, ∑ y : PauliStr 7,
      w x * f (pairTuple x y) * w y := by
    intro w
    have hpsd := gammaAvg_psd P hP.posSemidef w
    have heq : (∑ x : PauliStr 7, ∑ y : PauliStr 7, w x * gammaAvg P P x y * w y) =
        ∑ x : PauliStr 7, ∑ y : PauliStr 7, w x * f (pairTuple x y) * w y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [gammaAvg_7_PPP hP x y]
    rw [← heq]; exact hpsd
  have hmain := block_psd_of_gst_kernel hak h2k f hK_psd
    (fun i j t p hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp =>
      gstPolyCoeff_eq_7 hak h2k hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp) v
  refine le_trans hmain (le_of_eq ?_)
  refine Finset.sum_congr rfl fun ir _ => Finset.sum_congr rfl fun jr _ => ?_
  apply congr_arg (· * v jr)
  apply congr_arg (v ir * ·)
  simp only [terw7Coeff, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hcond : a ≤ t ∧ t ≤ k + ir.1 ∧ t ≤ k + jr.1 ∧ k + ir.1 + (k + jr.1) ≤ 7 + t
  · simp only [hcond, and_self, ↓reduceIte, Rat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases heven : (t - p) % 2 = 0
    · simp only [f, heven, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (toC7 (7 - (k + ir.1 + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p))]
      · simp only [↓reduceIte]
        have hsgn : (Rat.cast (if (t - p) / 2 % 2 = 1 then (-1 : ℚ) else 1) : ℝ) = (-1 : ℝ) ^ ((t - p) / 2) := by
          rcases Nat.mod_two_eq_zero_or_one ((t - p) / 2) with h0 | h1
          · simp only [h0, Nat.zero_ne_one, ↓reduceIte, Rat.cast_one]
            rcases Nat.even_iff.mpr h0 with ⟨q, hq⟩
            rw [hq, ← two_mul, pow_mul]; norm_num
          · simp only [h1, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
            have hq : (t - p) / 2 = 2 * ((t - p) / 2 / 2) + 1 := by omega
            rw [hq, pow_succ, pow_mul]; norm_num
        rw [Rat.cast_mul, Rat.cast_div, Rat.cast_div, hsgn]
        push_cast; ring
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [f, heven, ↓reduceIte, mul_zero, false_and, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero]
  · simp only [hcond, ↓reduceIte, Rat.cast_zero, zero_mul, Finset.sum_const_zero]

/-- **First-Principles Theorem (16 Blocks `TERW6_T_T_R`)**:
For every `IsQuantumCode 7 K P` (`K > 0`), any rational `ρ ≥ 0` with `∀ j, blochNormSq P K j ≤ ρ^2`,
and every valid 6-qubit Terwilliger block `(a, k)` (`a ≤ k, 2k ≤ 6 + a`), the
`(6 + a - 2k + 1) × (6 + a - 2k + 1)` matrix `M6^{(a, k)}(canonMoment7 P)` is PSD! -/
theorem terw6_TTR_block_psd {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) {ρ : ℚ}
    (hρ : (0 : ℝ) ≤ (ρ : ℝ)) (hr : ∀ j : Fin 7, blochNormSq P K j ≤ (ρ : ℝ) ^ 2)
    (a k : ℕ) (hak : a ≤ k) (h2k : 2 * k ≤ 6 + a)
    (v : Fin (6 + a - 2 * k + 1) → ℝ) :
    0 ≤ ∑ ir : Fin (6 + a - 2 * k + 1), ∑ jr : Fin (6 + a - 2 * k + 1),
      v ir * (∑ c : Fin 56, (terw6Coeff K (1 + ρ) a k ir.1 jr.1 c : ℝ) * canonMoment7 P c) * v jr := by
  let α : ℝ := 1 + (ρ : ℝ)
  let f : Tuple5 → ℝ := fun m =>
    if m.2.2.2.2 % 2 = 0 then
      8 * trFac6 K α m *
        (((-1 : ℝ) ^ (m.2.2.2.2 / 2)) /
          ((3 : ℝ) ^ (m.2.1 + m.2.2.1 + m.2.2.2.1) * (6 : ℝ) ^ m.2.2.2.2)) *
        canonMoment7 P (toC7 (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2))
    else 0
  have hK_psd : ∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6,
      w x * f (pairTuple x y) * w y := by
    intro w
    have hpsd := gammaAvg6R_psd hP hK hρ hr w
    have heq : (∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * gammaAvg6R P (1 + (ρ : ℝ)) x y * w y) =
        ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * f (pairTuple x y) * w y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [gammaAvg6R_eq_canonMoment7 hP hK (1 + (ρ : ℝ)) x y]
    rw [← heq]; exact hpsd
  have hmain := block_psd_of_gst_kernel hak h2k f hK_psd
    (fun i j t p hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp =>
      gstPolyCoeff_eq_6 hak h2k hi1 hi2 hj1 hj2 ht1 ht2 ht3 ht4 hp) v
  refine le_trans hmain (le_of_eq ?_)
  refine Finset.sum_congr rfl fun ir _ => Finset.sum_congr rfl fun jr _ => ?_
  apply congr_arg (· * v jr)
  apply congr_arg (v ir * ·)
  simp only [terw6Coeff, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hcond : a ≤ t ∧ t ≤ k + ir.1 ∧ t ≤ k + jr.1 ∧ k + ir.1 + (k + jr.1) ≤ 6 + t
  · simp only [hcond, and_self, ↓reduceIte, Rat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases heven : (t - p) % 2 = 0
    · simp only [f, heven, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (toC7 (6 - (k + ir.1 + (k + jr.1) - t) + 1, p, k + ir.1 - t, k + jr.1 - t, t - p))]
      · simp only [↓reduceIte]
        have hsgn : (Rat.cast (if (t - p) / 2 % 2 = 1 then (-1 : ℚ) else 1) : ℝ) = (-1 : ℝ) ^ ((t - p) / 2) := by
          rcases Nat.mod_two_eq_zero_or_one ((t - p) / 2) with h0 | h1
          · simp only [h0, Nat.zero_ne_one, ↓reduceIte, Rat.cast_one]
            rcases Nat.even_iff.mpr h0 with ⟨q, hq⟩
            rw [hq, ← two_mul, pow_mul]; norm_num
          · simp only [h1, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
            have hq : (t - p) / 2 = 2 * ((t - p) / 2 / 2) + 1 := by omega
            rw [hq, pow_succ, pow_mul]; norm_num
        have htr : (Rat.cast (if k + ir.1 - t = 0 ∧ k + jr.1 - t = 0 ∧ t - p = 0 then
            (1 + ρ) * 64 / (2 * (K : ℚ)) - 1 else -1) : ℝ) =
            trFac6 K α (6 - (k + ir.1 + (k + jr.1) - t), p, k + ir.1 - t, k + jr.1 - t, t - p) := by
          unfold trFac6
          split_ifs <;> simp [α]
        rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_div, hsgn, htr]
        push_cast; ring
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [f, heven, ↓reduceIte, mul_zero, false_and, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero]
  · simp only [hcond, ↓reduceIte, Rat.cast_zero, zero_mul, Finset.sum_const_zero]

end OqpA49
