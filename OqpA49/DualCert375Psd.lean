import OqpA49.Model375TablesSound

/-!
# OqpA49.DualCert375Psd — Shifted Per-Block `L D Lᵀ + R` PSD Checker & Terwilliger Contraction Soundness

Proves:
1. `checkBlockPsd375_sound`: if `D > 0` and `R = (2^q)^2 Z - L D Lᵀ` is symmetric diagonally dominant,
   then `0 ≤ ∑ i j, Z_{ij} M_{ij}` for ANY PSD matrix `M` (not even assuming `M` symmetric!).
2. `terw7_contract_nonneg`: contracting `Z` against `terw7Table` into a depth-6 `VecTree` adds a
   nonnegative quantity `D_t7 * tr(Z * B_7(x)) ≥ 0`.
3. `terw6_contract_nonneg` & `terw6_drop0_contract_nonneg`: contracting `Z` against `terw6Table` into
   a depth-8 `VecTree` adds a nonnegative quantity `D_t6 * tr(Z * B_6(x)) ≥ 0` for ANY 6-qubit PSD
   kernel (covering all 16 `BREST`/`P0`/`P1`/`Pp`/`QT`/`QtQtQt` families!).
4. `terw6XY_contract_nonneg`: contracting `Z` against `terw6XYTable` directly into a depth-9 `VecTree`
   adds `(13 * 729) * tr(Z * B_XY(x)) ≥ 0` for all 6 `TERW_XY` families!
-/

namespace OqpA49

/-! ### Part 1: Shifted Per-Block `L D Lᵀ + R` Pure-`ℤ` PSD Checker & Soundness -/

def intAbs (z : ℤ) : ℤ := if z < 0 then -z else z

def triIdx (i j : ℕ) : ℕ :=
  if j ≤ i then i * (i + 1) / 2 + j else j * (j + 1) / 2 + i

def strictTriIdx (i j : ℕ) : ℕ :=
  i * (i - 1) / 2 + j

def getZ (Z_lt : List ℤ) (i j : ℕ) : ℤ :=
  Z_lt.getD (triIdx i j) 0

def getL (L_lt : List ℤ) (Q : ℤ) (i j : ℕ) : ℤ :=
  if j < i then L_lt.getD (strictTriIdx i j) 0
  else if j = i then Q
  else 0

def ldltDot (L_lt D : List ℤ) (Q : ℤ) (i j : ℕ) : ℤ :=
  (List.range (min i j + 1)).foldl
    (fun acc k => acc + getL L_lt Q i k * getL L_lt Q j k * D.getD k 0) 0

def remEntry (Z_lt L_lt D : List ℤ) (Q : ℤ) (i j : ℕ) : ℤ :=
  Q * Q * getZ Z_lt i j - ldltDot L_lt D Q i j

def checkBlockPsd375 (sz q : ℕ) (Z_lt L_lt D : List ℤ) : Bool :=
  let Q : ℤ := (2 : ℤ) ^ q
  decide (0 < sz) &&
  (List.range sz).all (fun k => decide (0 < D.getD k 0)) &&
  (List.range sz).all (fun i =>
    let diag := remEntry Z_lt L_lt D Q i i
    let off := (List.range sz).foldl
      (fun acc j => if j == i then acc else acc + intAbs (remEntry Z_lt L_lt D Q i j)) 0
    decide (off ≤ diag))

lemma triIdx_symm (i j : ℕ) : triIdx i j = triIdx j i := by
  unfold triIdx
  by_cases h1 : j ≤ i
  · by_cases h2 : i ≤ j
    · have hij : i = j := le_antisymm h2 h1; subst hij; simp
    · rw [if_pos h1, if_neg h2]
  · have h2 : i ≤ j := by omega
    rw [if_neg h1, if_pos h2]

lemma getZ_symm (Z_lt : List ℤ) (i j : ℕ) : getZ Z_lt i j = getZ Z_lt j i := by
  simp [getZ, triIdx_symm]

lemma ldltDot_eq_sum (L_lt D : List ℤ) (Q : ℤ) {sz : ℕ} (i j : Fin sz) :
    (ldltDot L_lt D Q i.1 j.1 : ℝ) =
      ∑ k : Fin sz, (getL L_lt Q i.1 k.1 : ℝ) * (getL L_lt Q j.1 k.1 : ℝ) * (D.getD k.1 0 : ℝ) := by
  have hfold : ∀ (l : List ℕ) (acc : ℤ),
      ((l.foldl (fun a k => a + getL L_lt Q i.1 k * getL L_lt Q j.1 k * D.getD k 0) acc : ℤ) : ℝ) =
      (acc : ℝ) + (l.map fun k => (getL L_lt Q i.1 k : ℝ) * (getL L_lt Q j.1 k : ℝ) * (D.getD k 0 : ℝ)).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]; push_cast; ring
  rw [ldltDot, hfold, Int.cast_zero, zero_add]
  have hnd : (List.range (min i.1 j.1 + 1)).Nodup := List.nodup_range
  rw [list_sum_map_nodup hnd]
  have hto : (List.range (min i.1 j.1 + 1)).toFinset = Finset.range (min i.1 j.1 + 1) := by
    ext k; simp
  rw [hto]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun k => (getL L_lt Q i.1 k : ℝ) * (getL L_lt Q j.1 k : ℝ) * (D.getD k 0 : ℝ)) sz]
  refine (Finset.sum_subset (Finset.range_mono (by omega : min i.1 j.1 + 1 ≤ sz)) ?_).symm
  intro k _ hnot
  simp only [Finset.mem_range] at hnot
  have hgt : i.1 < k ∨ j.1 < k := by omega
  rcases hgt with hi | hj
  · have hL : getL L_lt Q i.1 k = 0 := by
      unfold getL; rw [if_neg (by omega), if_neg (by omega)]
    rw [hL, Int.cast_zero, zero_mul, zero_mul]
  · have hL : getL L_lt Q j.1 k = 0 := by
      unfold getL; rw [if_neg (by omega), if_neg (by omega)]
    rw [hL, Int.cast_zero, mul_zero, zero_mul]

lemma remEntry_symm (Z_lt L_lt D : List ℤ) (Q : ℤ) (i j : ℕ) :
    remEntry Z_lt L_lt D Q i j = remEntry Z_lt L_lt D Q j i := by
  unfold remEntry ldltDot
  rw [getZ_symm Z_lt i j, min_comm i j]
  congr 1
  have hcongr : ∀ (l : List ℕ) (acc : ℤ),
      l.foldl (fun a k => a + getL L_lt Q i k * getL L_lt Q j k * D.getD k 0) acc =
      l.foldl (fun a k => a + getL L_lt Q j k * getL L_lt Q i k * D.getD k 0) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro acc; simp only [List.foldl_cons]
        have hm : getL L_lt Q i hd * getL L_lt Q j hd = getL L_lt Q j hd * getL L_lt Q i hd := mul_comm _ _
        rw [hm]; exact ih _
  exact hcongr _ 0

/-- Master PSD soundness for `checkBlockPsd375`:
if `checkBlockPsd375 sz q Z_lt L_lt D = true` and `M : Fin sz → Fin sz → ℝ` is PSD (`∀ v, 0 ≤ vᵀ M v`),
then `0 ≤ ∑ i j, Z_{ij} * M i j`! -/
theorem checkBlockPsd375_sound {sz q : ℕ} {Z_lt L_lt D : List ℤ}
    (hchk : checkBlockPsd375 sz q Z_lt L_lt D = true)
    (M : Fin sz → Fin sz → ℝ)
    (hM : ∀ v : Fin sz → ℝ, 0 ≤ ∑ i : Fin sz, ∑ j : Fin sz, v i * M i j * v j) :
    0 ≤ ∑ i : Fin sz, ∑ j : Fin sz, (getZ Z_lt i.1 j.1 : ℝ) * M i j := by
  unfold checkBlockPsd375 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨_, hD_pos⟩, hR_sdd⟩ := hchk
  set Q : ℤ := (2 : ℤ) ^ q
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    have hq : (0 : ℤ) < Q := by dsimp only [Q]; positivity
    exact_mod_cast hq
  have hQ2_pos : (0 : ℝ) < (Q : ℝ) * (Q : ℝ) := mul_pos hQ_pos hQ_pos
  -- Split `Q^2 * ∑ Z_{ij} M_{ij} = (∑ k, D_k * L_kᵀ M L_k) + (∑ i j, R_{ij} M_{ij})`!
  let R : Fin sz → Fin sz → ℝ := fun i j => (remEntry Z_lt L_lt D Q i.1 j.1 : ℝ)
  have hsplit : (Q : ℝ) * (Q : ℝ) * (∑ i : Fin sz, ∑ j : Fin sz, (getZ Z_lt i.1 j.1 : ℝ) * M i j) =
      (∑ k : Fin sz, (D.getD k.1 0 : ℝ) * ∑ i : Fin sz, ∑ j : Fin sz,
        (getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ)) +
      (∑ i : Fin sz, ∑ j : Fin sz, R i j * M i j) := by
    have hpt : ∀ i j : Fin sz,
        (Q : ℝ) * (Q : ℝ) * ((getZ Z_lt i.1 j.1 : ℝ) * M i j) =
        (∑ k : Fin sz, (D.getD k.1 0 : ℝ) * ((getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ))) +
        R i j * M i j := fun i j => by
      have hr : R i j = (Q : ℝ) * (Q : ℝ) * (getZ Z_lt i.1 j.1 : ℝ) -
          ∑ k : Fin sz, (getL L_lt Q i.1 k.1 : ℝ) * (getL L_lt Q j.1 k.1 : ℝ) * (D.getD k.1 0 : ℝ) := by
        simp only [R, remEntry, Int.cast_sub, Int.cast_mul, ldltDot_eq_sum]
      rw [hr, sub_mul, Finset.sum_mul]
      have hterm : (∑ k : Fin sz, (D.getD k.1 0 : ℝ) * ((getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ))) =
          ∑ k : Fin sz, (getL L_lt Q i.1 k.1 : ℝ) * (getL L_lt Q j.1 k.1 : ℝ) * (D.getD k.1 0 : ℝ) * M i j :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hterm]; ring
    rw [Finset.mul_sum]
    have h1 : (∑ i : Fin sz, (Q : ℝ) * (Q : ℝ) * ∑ j : Fin sz, (getZ Z_lt i.1 j.1 : ℝ) * M i j) =
        ∑ i : Fin sz, ∑ j : Fin sz,
          ((∑ k : Fin sz, (D.getD k.1 0 : ℝ) * ((getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ))) +
            R i j * M i j) :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hpt i j
    rw [h1]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    calc (∑ i : Fin sz, ∑ j : Fin sz, ∑ k : Fin sz, (D.getD k.1 0 : ℝ) * ((getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ)))
        = ∑ i : Fin sz, ∑ k : Fin sz, ∑ j : Fin sz, (D.getD k.1 0 : ℝ) * ((getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin sz, ∑ i : Fin sz, ∑ j : Fin sz, (D.getD k.1 0 : ℝ) * ((getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by simp_rw [← Finset.mul_sum]
  -- Term 1: `∑ k, D_k * L_kᵀ M L_k ≥ 0`
  have hT1 : 0 ≤ ∑ k : Fin sz, (D.getD k.1 0 : ℝ) * ∑ i : Fin sz, ∑ j : Fin sz,
      (getL L_lt Q i.1 k.1 : ℝ) * M i j * (getL L_lt Q j.1 k.1 : ℝ) := by
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (hM (fun i => (getL L_lt Q i.1 k.1 : ℝ)))
    have hk : 0 < D.getD k.1 0 := of_decide_eq_true (List.all_eq_true.mp hD_pos k.1 (List.mem_range.mpr k.2))
    exact_mod_cast le_of_lt hk
  -- Term 2: `∑ i j, R_{ij} M_{ij} ≥ 0` from SDD!
  have hT2 : 0 ≤ ∑ i : Fin sz, ∑ j : Fin sz, R i j * M i j := by
    have hM_diag : ∀ i : Fin sz, 0 ≤ M i i := fun i => by
      have h := hM (fun k => if k = i then 1 else 0)
      have he : (∑ a : Fin sz, ∑ b : Fin sz, (if a = i then (1 : ℝ) else 0) * M a b * (if b = i then 1 else 0)) = M i i := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      linarith only [h, he]
    have hM_pair : ∀ (i j : Fin sz) (s : ℝ), s ^ 2 = 1 →
        0 ≤ M i i + M j j + s * (M i j + M j i) := fun i j s hs => by
      by_cases hij : i = j
      · subst hij
        have hsq : (1 + s) ^ 2 * M i i = M i i + M i i + s * (M i i + M i i) := by
          linear_combination M i i * hs
        rw [← hsq]; exact mul_nonneg (sq_nonneg _) (hM_diag i)
      · have h := hM (fun k => (if k = i then 1 else 0) + (if k = j then s else 0))
        have he : (∑ a : Fin sz, ∑ b : Fin sz,
            ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * M a b *
            ((if b = i then 1 else 0) + (if b = j then s else 0))) =
            M i i + s * M i j + s * M j i + s ^ 2 * M j j := by
          have hinner : ∀ a : Fin sz,
              (∑ b : Fin sz, ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * M a b *
                ((if b = i then 1 else 0) + (if b = j then s else 0))) =
              ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * (M a i + s * M a j) := fun a => by
            have hspl : ∀ b : Fin sz,
                ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * M a b *
                  ((if b = i then 1 else 0) + (if b = j then s else 0)) =
                (if b = i then ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * M a b else 0) +
                (if b = j then ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * M a b * s else 0) :=
              fun b => by split_ifs <;> ring
            simp only [hspl, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          simp_rw [hinner]
          have hspl2 : ∀ a : Fin sz,
              ((if a = i then (1 : ℝ) else 0) + (if a = j then s else 0)) * (M a i + s * M a j) =
              (if a = i then M a i + s * M a j else 0) + (if a = j then s * (M a i + s * M a j) else 0) :=
            fun a => by split_ifs <;> ring
          simp only [hspl2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [he, hs, one_mul] at h; linarith only [h]
    have hR_symm : ∀ i j : Fin sz, R i j = R j i := fun i j => by
      simp [R, remEntry_symm]
    have hR_sdd_real : ∀ i : Fin sz,
        (∑ j : Fin sz, if j = i then 0 else |R i j|) ≤ R i i := fun i => by
      have hi := of_decide_eq_true (List.all_eq_true.mp hR_sdd i.1 (List.mem_range.mpr i.2))
      have hfold : ∀ (l : List ℕ) (acc : ℤ),
          ((l.foldl (fun a j => if j == i.1 then a else a + intAbs (remEntry Z_lt L_lt D Q i.1 j)) acc : ℤ) : ℝ) =
          (acc : ℝ) + (l.map fun j => if j = i.1 then (0 : ℝ) else |(remEntry Z_lt L_lt D Q i.1 j : ℝ)|).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            by_cases he : hd = i.1
            · rw [if_pos (beq_iff_eq.mpr he), if_pos he, ih]; ring
            · rw [if_neg (by simp [he]), if_neg he, ih, Int.cast_add]
              have habs : (intAbs (remEntry Z_lt L_lt D Q i.1 hd) : ℝ) = |(remEntry Z_lt L_lt D Q i.1 hd : ℝ)| := by
                unfold intAbs; split_ifs with hneg
                · rw [Int.cast_neg, abs_of_neg (by exact_mod_cast hneg)]
                · rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ remEntry Z_lt L_lt D Q i.1 hd))]
              rw [habs]; ring
      have hiR : (((List.range sz).foldl (fun a j => if j == i.1 then a else a + intAbs (remEntry Z_lt L_lt D Q i.1 j)) 0 : ℤ) : ℝ) ≤ R i i := by
        dsimp only [R]; exact_mod_cast hi
      rw [hfold, Int.cast_zero, zero_add, list_sum_map_nodup List.nodup_range] at hiR
      have hto : (List.range sz).toFinset = Finset.range sz := by ext k; simp
      rw [hto, ← Fin.sum_univ_eq_sum_range (fun j => if j = i.1 then (0 : ℝ) else |(remEntry Z_lt L_lt D Q i.1 j : ℝ)|) sz] at hiR
      have heq : (∑ j : Fin sz, if j.1 = i.1 then (0 : ℝ) else |(remEntry Z_lt L_lt D Q i.1 j.1 : ℝ)|) =
          ∑ j : Fin sz, if j = i then 0 else |R i j| :=
        Finset.sum_congr rfl fun j _ => by simp only [Fin.ext_iff, R]
      rwa [heq] at hiR
    -- Now decompose `∑ i j, R i j * M i j = ∑ i, (R i i - ∑_{j≠i} |R i j|) M i i + (1/2) ∑ i j, (if j=i then 0 else |R i j| * (M i i + M j j) + R i j * (M i j + M j i))`!
    have hdecomp : (∑ i : Fin sz, ∑ j : Fin sz, R i j * M i j) =
        (∑ i : Fin sz, (R i i - ∑ j : Fin sz, if j = i then 0 else |R i j|) * M i i) +
        (1 / 2 : ℝ) * ∑ i : Fin sz, ∑ j : Fin sz,
          if j = i then 0 else (|R i j| * (M i i + M j j) + R i j * (M i j + M j i)) := by
      have hhalf1 : (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else |R i j| * M j j) =
          ∑ i : Fin sz, (∑ j : Fin sz, if j = i then (0 : ℝ) else |R i j|) * M i i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j = i
        · subst h; simp
        · rw [if_neg h, if_neg (Ne.symm h), hR_symm]
      have hhalf2 : (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else R i j * M j i) =
          ∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else R i j * M i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst h; simp
        · rw [if_neg h, if_neg (Ne.symm h), hR_symm]
      have hsplit_inner : (∑ i : Fin sz, ∑ j : Fin sz,
          if j = i then (0 : ℝ) else (|R i j| * (M i i + M j j) + R i j * (M i j + M j i))) =
          (∑ i : Fin sz, (∑ j : Fin sz, if j = i then (0 : ℝ) else |R i j|) * M i i) +
          (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else |R i j| * M j j) +
          (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else R i j * M i j) +
          (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else R i j * M j i) := by
        have h1 : ∀ i j : Fin sz,
            (if j = i then (0 : ℝ) else (|R i j| * (M i i + M j j) + R i j * (M i j + M j i))) =
            (if j = i then (0 : ℝ) else |R i j|) * M i i +
            (if j = i then (0 : ℝ) else |R i j| * M j j) +
            (if j = i then (0 : ℝ) else R i j * M i j) +
            (if j = i then (0 : ℝ) else R i j * M j i) := fun i j => by split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hdiag_off : (∑ i : Fin sz, ∑ j : Fin sz, R i j * M i j) =
          (∑ i : Fin sz, R i i * M i i) +
          (∑ i : Fin sz, ∑ j : Fin sz, if j = i then (0 : ℝ) else R i j * M i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∀ j : Fin sz, R i j * M i j =
            (if j = i then R i i * M i i else 0) + (if j = i then 0 else R i j * M i j) :=
          fun j => by by_cases h : j = i <;> simp [h]
        rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
      rw [hsplit_inner, hhalf1, hhalf2, hdiag_off]
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    refine add_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hR_sdd_real i)) (hM_diag i))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_))
    by_cases hji : j = i
    · rw [if_pos hji]
    · rw [if_neg hji]
      by_cases hR : 0 ≤ R i j
      · rw [abs_of_nonneg hR]
        have hp := hM_pair i j 1 (by norm_num)
        nlinarith only [hR, hp]
      · rw [abs_of_neg (lt_of_not_ge hR)]
        have hp := hM_pair i j (-1) (by norm_num)
        nlinarith only [hR, hp]
  have hprod : 0 ≤ (Q : ℝ) * (Q : ℝ) * ∑ i : Fin sz, ∑ j : Fin sz, (getZ Z_lt i.1 j.1 : ℝ) * M i j := by
    rw [hsplit]; exact add_nonneg hT1 hT2
  exact nonneg_of_mul_nonneg_right hprod hQ2_pos

/-! ### Part 2: Exact Block Contraction Functions & Nonnegativity Lemmas -/

def contractTerw7Blk (akId : ℕ) (isSh : Bool) (Z_lt : List ℤ) (acc : VecTree) : VecTree :=
  (terw7Table.getD akId []).foldl
    (fun t e => treeAdd 6 t e.c7 (getZ Z_lt e.ir e.jr * e.cf * (if isSh then e.sh else 1))) acc

def contractTerw6Blk (akId : ℕ) (Z_lt : List ℤ) (acc : VecTree) : VecTree :=
  (terw6Table.getD akId []).foldl
    (fun t e => treeAdd 8 t e.a6 (getZ Z_lt e.ir e.jr * e.cf)) acc

def contractTerw6Drop0List (l : List Terw6Entry) (Z_lt : List ℤ) (acc : VecTree) : VecTree :=
  l.foldl (fun t e =>
    if (e.ir == 0 || e.jr == 0) then t
    else treeAdd 8 t e.a6 (getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf)) acc

def contractTerw6Drop0Blk (akId : ℕ) (Z_lt : List ℤ) (acc : VecTree) : VecTree :=
  contractTerw6Drop0List (terw6Table.getD akId []) Z_lt acc

def xyEntryScale (tc : ℕ) (sgn : ℤ) (isOdd : Bool) (wc : ℕ) : ℤ :=
  if isOdd then
    match tc with
    | 0 => 13 * sgn
    | 1 => 13 * sgn * (if (1 + wc) % 2 = 1 then -1 else 1)
    | _ => -13 * sgn
  else
    match tc with
    | 0 => 13
    | 1 => 13 * (if wc % 2 = 1 then -1 else 1)
    | _ => if wc = 0 then 51 else -13

def contractTerw6XYBlk (akId tc : ℕ) (sgn : ℤ) (Z_lt : List ℤ) (acc : VecTree) : VecTree :=
  (terw6XYTable.getD akId []).foldl
    (fun t e => treeAdd 9 t e.col (getZ Z_lt e.ir e.jr * e.cf * xyEntryScale tc sgn e.isOdd e.wc)) acc

private lemma foldl_treeAdd_isDepth {α : Type*} {d : ℕ} (l : List α)
    (idx : α → ℕ) (val : α → ℤ) {t : VecTree} (ht : t.IsDepth d) :
    (l.foldl (fun a e => treeAdd d a (idx e) (val e)) t).IsDepth d := by
  induction l generalizing t with
  | nil => exact ht
  | cons hd tl ih => exact ih (treeAdd_isDepth ht _ _)

private lemma foldl_treeAdd_eval {α : Type*} {d : ℕ} (l : List α)
    (idx : α → ℕ) (val : α → ℤ) {t : VecTree} (ht : t.IsDepth d)
    (hb : ∀ e ∈ l, idx e < 2 ^ d) (x : ℕ → ℝ) :
    treeEval d (l.foldl (fun a e => treeAdd d a (idx e) (val e)) t) x =
      treeEval d t x + (l.map fun e => (val e : ℝ) * x (idx e)).sum := by
  induction l generalizing t with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hhd : idx hd < 2 ^ d := hb hd (List.mem_cons_self ..)
      have htl : ∀ e ∈ tl, idx e < 2 ^ d := fun e he => hb e (List.mem_cons_of_mem _ he)
      rw [ih (treeAdd_isDepth ht _ _) htl, treeEval_treeAdd ht hhd]; ring

private lemma foldl_treeAdd_ite_isDepth {α : Type*} {d : ℕ} (l : List α)
    (skip : α → Bool) (idx : α → ℕ) (val : α → ℤ) {t : VecTree} (ht : t.IsDepth d) :
    (l.foldl (fun a e => if skip e then a else treeAdd d a (idx e) (val e)) t).IsDepth d := by
  induction l generalizing t with
  | nil => exact ht
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      by_cases hs : skip hd = true
      · rw [if_pos hs]; exact ih ht
      · rw [if_neg hs]; exact ih (treeAdd_isDepth ht _ _)

private lemma foldl_treeAdd_ite_eval {α : Type*} {d : ℕ} (l : List α)
    (skip : α → Bool) (idx : α → ℕ) (val : α → ℤ) {t : VecTree} (ht : t.IsDepth d)
    (hb : ∀ e ∈ l, skip e = false → idx e < 2 ^ d) (x : ℕ → ℝ) :
    treeEval d (l.foldl (fun a e => if skip e then a else treeAdd d a (idx e) (val e)) t) x =
      treeEval d t x + (l.map fun e => if skip e then 0 else (val e : ℝ) * x (idx e)).sum := by
  induction l generalizing t with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have htl : ∀ e ∈ tl, skip e = false → idx e < 2 ^ d := fun e he => hb e (List.mem_cons_of_mem _ he)
      by_cases hs : skip hd = true
      · rw [if_pos hs, if_pos hs, ih ht htl]; ring
      · have hsf : skip hd = false := Bool.eq_false_iff.mpr hs
        have hhd : idx hd < 2 ^ d := hb hd (List.mem_cons_self ..) hsf
        rw [if_neg hs, if_neg hs, ih (treeAdd_isDepth ht _ _) htl, treeEval_treeAdd ht hhd]; ring

lemma contractTerw6Drop0List_isDepth (l : List Terw6Entry) (Z_lt : List ℤ) {acc : VecTree}
    (hacc : acc.IsDepth 8) : (contractTerw6Drop0List l Z_lt acc).IsDepth 8 :=
  foldl_treeAdd_ite_isDepth l (fun e => e.ir == 0 || e.jr == 0)
    (fun e => e.a6) (fun e => getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf) hacc

lemma contractTerw6Drop0List_eval (l : List Terw6Entry) (Z_lt : List ℤ) {acc : VecTree}
    (hacc : acc.IsDepth 8) (hb : ∀ e ∈ l, (e.ir == 0 || e.jr == 0) = false → e.a6 < 256)
    (x : ℕ → ℝ) :
    treeEval 8 (contractTerw6Drop0List l Z_lt acc) x =
      treeEval 8 acc x +
      (l.map fun e => if (e.ir == 0 || e.jr == 0) then 0
        else ((getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf : ℤ) : ℝ) * x e.a6).sum :=
  foldl_treeAdd_ite_eval l (fun e => e.ir == 0 || e.jr == 0)
    (fun e => e.a6) (fun e => getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf) hacc hb x

private lemma list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma list_sum_range_eq (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [list_sum_map_nodup List.nodup_range]
  have h : (List.range n).toFinset = Finset.range n := by ext k; simp
  rw [h]

private lemma sign_neg1_pow (m : ℕ) :
    ((if m % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m % 2 ≠ 1 := by omega
    rw [if_neg hm, hk, show k + k = 2 * k by omega, pow_mul]; norm_num
  · have hm : m % 2 = 1 := by omega
    rw [if_pos hm, hk, pow_succ, pow_mul]; norm_num

private lemma getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private lemma terw7Table_bounds :
    terw7Table.all (fun blk => blk.all fun e => decide (e.c7 < 64)) = true := by decide

private lemma terw6Table_bounds :
    terw6Table.all (fun blk => blk.all fun e => decide (e.a6 < 256)) = true := by decide

private lemma terw6XYTable_bounds :
    terw6XYTable.all (fun blk => blk.all fun e => decide (e.col < 512)) = true := by decide

private lemma int_ediv_cast_real {a b : ℤ} (hb : b ≠ 0) (hmod : a % b = 0) :
    ((a / b : ℤ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  have hmul : b * (a / b) = a := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [eq_div_iff hbR, mul_comm]
  exact_mod_cast hmul

/-- Soundness of contracting a `B7_TERW` block (`isSh = false`: `P_P_P`, `isSh = true`: `P_P_Ptilde`)! -/
theorem contractTerw7Blk_nonneg {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) {akId q : ℕ} (hak : akId < 20) (isSh : Bool)
    {Z_lt L_lt D : List ℤ} {acc : VecTree} (hacc : acc.IsDepth 6)
    (hpsd : checkBlockPsd375 (7 + (ak7List.getD akId (0, 0)).1 - 2 * (ak7List.getD akId (0, 0)).2 + 1) q Z_lt L_lt D = true) :
    (contractTerw7Blk akId isSh Z_lt acc).IsDepth 6 ∧
    treeEval 6 acc (canonMoment7Nat P) ≤ treeEval 6 (contractTerw7Blk akId isSh Z_lt acc) (canonMoment7Nat P) := by
  have hak_len : ak7List.length = 20 := by decide
  have hmem_ak : ak7List.getD akId (0, 0) ∈ ak7List := by
    rw [getD_eq_getElem' _ _ (by omega)]; exact List.getElem_mem _
  have hval_ak := of_decide_eq_true (List.all_eq_true.mp ak7List_valid _ hmem_ak)
  set a := (ak7List.getD akId (0, 0)).1
  set k := (ak7List.getD akId (0, 0)).2
  set sz := 7 + a - 2 * k + 1
  have htbl_eq : terw7Table.getD akId [] = computeTerw7Blk a k := by
    rw [terw7Table_eq, getD_eq_getElem' _ _ (by simp [hak_len, hak]), List.getElem_map]
    simp only [a, k, getD_eq_getElem' _ _ (by rw [hak_len]; exact hak)]
  have hb_all : ∀ e ∈ terw7Table.getD akId [], e.c7 < 64 := fun e he => by
    have ht_len : terw7Table.length = 20 := by rw [terw7Table_eq]; simp [hak_len]
    have hmem_blk : terw7Table.getD akId [] ∈ terw7Table := by
      rw [getD_eq_getElem' _ _ (by rw [ht_len]; exact hak)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp terw7Table_bounds _ hmem_blk) e he)
  refine ⟨foldl_treeAdd_isDepth _ _ _ hacc, ?_⟩
  rw [contractTerw7Blk, foldl_treeAdd_eval _ _ _ hacc hb_all]
  suffices hnn : 0 ≤ ((terw7Table.getD akId []).map fun e =>
      ((getZ Z_lt e.ir e.jr * e.cf * (if isSh then e.sh else 1) : ℤ) : ℝ) * canonMoment7Nat P e.c7).sum by
    linarith only [hnn]
  have hdiv_ak := List.all_eq_true.mp terw7_div_exact _ hmem_ak
  let f7 : Tuple5 → ℝ := fun t => terwScalar t * shadowSign isSh t *
    ∑ col : Fin 375, (x7MapCoeff (toC7 t) col : ℝ) * xFull P col
  let M7 : ℕ → ℕ → ℝ := fun ir jr =>
    ∑ t ∈ Finset.range 8, ∑ p ∈ Finset.range (t + 1),
      if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ (k + ir) + (k + jr) ≤ 7 + t then
        ((betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) * sFn a t p : ℤ) : ℝ) / (3 : ℝ) ^ t *
          f7 (7 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)
      else 0
  have hM7_psd : ∀ v : Fin sz → ℝ, 0 ≤ ∑ ir : Fin sz, ∑ jr : Fin sz, v ir * M7 ir.1 jr.1 * v jr :=
    gstBlock7_psd a k hval_ak.1 hval_ak.2 f7 (b7Kernel_psd hA isSh)
  have htr_nn : 0 ≤ ∑ ir : Fin sz, ∑ jr : Fin sz, (getZ Z_lt ir.1 jr.1 : ℝ) * M7 ir.1 jr.1 :=
    checkBlockPsd375_sound hpsd (fun ir jr => M7 ir.1 jr.1) hM7_psd
  have hsum_eq : ((terw7Table.getD akId []).map fun e =>
      ((getZ Z_lt e.ir e.jr * e.cf * (if isSh then e.sh else 1) : ℤ) : ℝ) * canonMoment7Nat P e.c7).sum =
      (D_t7 : ℝ) * ∑ ir : Fin sz, ∑ jr : Fin sz, (getZ Z_lt ir.1 jr.1 : ℝ) * M7 ir.1 jr.1 := by
    rw [htbl_eq]; unfold computeTerw7Blk
    simp only [list_sum_flatMap, list_sum_range_eq]
    rw [Fin.sum_univ_eq_sum_range (fun ir => ∑ jr : Fin sz, (getZ Z_lt ir jr.1 : ℝ) * M7 ir jr.1) sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ir hir => ?_
    have hir_lt : ir < sz := Finset.mem_range.mp hir
    rw [Fin.sum_univ_eq_sum_range (fun jr => (getZ Z_lt ir jr : ℝ) * M7 ir jr) sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jr hjr => ?_
    have hjr_lt : jr < sz := Finset.mem_range.mp hjr
    simp only [M7, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_lt : t < 8 := Finset.mem_range.mp ht
    by_cases hcond : a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ (k + ir) + (k + jr) ≤ 7 + t
    · rw [if_pos hcond]
      by_cases hbv : betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) = 0
      · rw [if_pos hbv]; simp only [List.map_nil, List.sum_nil]
        symm; refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_pos hcond, hbv]; simp
      · rw [if_neg hbv, list_sum_flatMap, list_sum_range_eq]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_lt : p < t + 1 := Finset.mem_range.mp hp
        rw [if_pos hcond]
        set tup : Tuple5 := (7 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)
        by_cases hev : (t - p) % 2 = 0
        · rw [if_neg (by omega)]
          by_cases hsv : sFn a t p = 0
          · rw [if_pos hsv, hsv]; simp
          · rw [if_neg hsv]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [canonMoment7Nat_fin, canonMoment7_eq_x7Map P (toC7 tup)]
            have hdiv_t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hdiv_ak ir (List.mem_range.mpr hir_lt)) jr (List.mem_range.mpr hjr_lt)) t (List.mem_range.mpr ht_lt)
            rw [if_pos hcond] at hdiv_t
            have hdiv_p := List.all_eq_true.mp hdiv_t p (List.mem_range.mpr hp_lt)
            rw [if_pos hev] at hdiv_p
            obtain ⟨hden0, hmod0⟩ := of_decide_eq_true hdiv_p
            have hcast : ((D_t7 / ((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2) : ℤ) : ℝ) =
                (D_t7 : ℝ) / (((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2 : ℤ) : ℝ) :=
              int_ediv_cast_real hden0 hmod0
            have hsg4 := sign_neg1_pow (tup.2.2.2.2 / 2)
            have hsh_eq : ((if isSh then (if (tup.2.2.1 + tup.2.2.2.1 + tup.2.2.2.2) % 2 = 1 then (-1 : ℤ) else 1) else 1 : ℤ) : ℝ) =
                if isSh then (-1 : ℝ) ^ (tup.2.2.1 + tup.2.2.2.1 + tup.2.2.2.2) else 1 := by
              cases isSh
              · simp
              · simpa using sign_neg1_pow (tup.2.2.1 + tup.2.2.2.1 + tup.2.2.2.2)
            simp only [f7, Int.cast_mul, terwScalar, shadowSign]
            change ((getZ Z_lt ir jr : ℝ) * (((betaFn (k + ir - a) (k + jr - a) (k - a) (7 - a) (t - a) : ℝ) * (sFn a t p : ℝ) *
              ((if tup.2.2.2.2 / 2 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ)) *
              ((D_t7 / ((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2) : ℤ) : ℝ)) *
              ((if isSh then (if (tup.2.2.1 + tup.2.2.2.1 + tup.2.2.2.2) % 2 = 1 then (-1 : ℤ) else 1) else 1 : ℤ) : ℝ)) * _ = _
            have hev' : tup.2.2.2.2 % 2 = 0 := hev
            rw [hcast, hsg4, hsh_eq, if_pos hev']
            push_cast; ring
        · rw [if_pos hev]; simp only [List.map_nil, List.sum_nil]
          simp [f7, terwScalar, hev]
    · rw [if_neg hcond]; simp only [List.map_nil, List.sum_nil]
      symm; refine Finset.sum_eq_zero fun p _ => by rw [if_neg hcond, mul_zero, mul_zero]
  rw [hsum_eq]
  exact mul_nonneg (by norm_num [D_t7]) htr_nn

/-- Master soundness of contracting ANY 6-qubit `terw6` block (`BREST`, `P0/P1`, `Pp`, `QT`, and `QtQtQt` at `akId ≥ 1`)! -/
theorem contractTerw6Blk_nonneg {akId q : ℕ} (hak : akId < 16)
    {Z_lt L_lt D : List ℤ} {acc : VecTree} (hacc : acc.IsDepth 8)
    (hpsd : checkBlockPsd375 (6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1) q Z_lt L_lt D = true)
    (fFull : Tuple5 → ℝ) (fVal : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * fFull (pairTuple x y) * w y)
    (hodd : ∀ t : Tuple5, t.2.2.2.2 % 2 ≠ 0 → fFull t = 0)
    (hmatch : ∀ (ir jr t p : ℕ),
      let a := (ak6List.getD akId (0, 0)).1; let k := (ak6List.getD akId (0, 0)).2
      ir < 6 + a - 2 * k + 1 → jr < 6 + a - 2 * k + 1 →
      a ≤ t → t ≤ k + ir → t ≤ k + jr → (k + ir) + (k + jr) ≤ 6 + t → p ≤ t → (t - p) % 2 = 0 →
      fFull (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) =
        terwScalar (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) *
        fVal (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)) :
    (contractTerw6Blk akId Z_lt acc).IsDepth 8 ∧
    treeEval 8 acc (fun idx => fVal (allEven6List.getD idx (0, 0, 0, 0, 0))) ≤
      treeEval 8 (contractTerw6Blk akId Z_lt acc) (fun idx => fVal (allEven6List.getD idx (0, 0, 0, 0, 0))) := by
  have hak_len : ak6List.length = 16 := by decide
  have hmem_ak : ak6List.getD akId (0, 0) ∈ ak6List := by
    rw [getD_eq_getElem' _ _ (by omega)]; exact List.getElem_mem _
  have hval_ak := of_decide_eq_true (List.all_eq_true.mp ak6List_valid _ hmem_ak)
  set a := (ak6List.getD akId (0, 0)).1
  set k := (ak6List.getD akId (0, 0)).2
  set sz := 6 + a - 2 * k + 1
  have htbl_eq : terw6Table.getD akId [] = computeTerw6Blk a k := by
    rw [terw6Table_eq, getD_eq_getElem' _ _ (by simp [hak_len, hak]), List.getElem_map]
    simp only [a, k, getD_eq_getElem' _ _ (by rw [hak_len]; exact hak)]
  have hdiv_ak := List.all_eq_true.mp terw6_div_exact _ hmem_ak
  have hb_all : ∀ e ∈ terw6Table.getD akId [], e.a6 < 256 := fun e he => by
    have ht_len : terw6Table.length = 16 := by rw [terw6Table_eq]; simp [hak_len]
    have hmem_blk : terw6Table.getD akId [] ∈ terw6Table := by
      rw [getD_eq_getElem' _ _ (by rw [ht_len]; exact hak)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp terw6Table_bounds _ hmem_blk) e he)
  refine ⟨foldl_treeAdd_isDepth _ _ _ hacc, ?_⟩
  rw [contractTerw6Blk, foldl_treeAdd_eval _ _ _ hacc hb_all]
  suffices hnn : 0 ≤ ((terw6Table.getD akId []).map fun e =>
      ((getZ Z_lt e.ir e.jr * e.cf : ℤ) : ℝ) * fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0))).sum by
    linarith only [hnn]
  let M6 : ℕ → ℕ → ℝ := fun ir jr =>
    ∑ t ∈ Finset.range 7, ∑ p ∈ Finset.range (t + 1),
      if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ (k + ir) + (k + jr) ≤ 6 + t then
        ((betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) * sFn a t p : ℤ) : ℝ) / (3 : ℝ) ^ t *
          fFull (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)
      else 0
  have hM6_psd : ∀ v : Fin sz → ℝ, 0 ≤ ∑ ir : Fin sz, ∑ jr : Fin sz, v ir * M6 ir.1 jr.1 * v jr :=
    gstBlock6_psd a k hval_ak.1 hval_ak.2 fFull hK_psd
  have htr_nn : 0 ≤ ∑ ir : Fin sz, ∑ jr : Fin sz, (getZ Z_lt ir.1 jr.1 : ℝ) * M6 ir.1 jr.1 :=
    checkBlockPsd375_sound hpsd (fun ir jr => M6 ir.1 jr.1) hM6_psd
  have hsum_eq : ((terw6Table.getD akId []).map fun e =>
      ((getZ Z_lt e.ir e.jr * e.cf : ℤ) : ℝ) * fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0))).sum =
      (D_t6 : ℝ) * ∑ ir : Fin sz, ∑ jr : Fin sz, (getZ Z_lt ir.1 jr.1 : ℝ) * M6 ir.1 jr.1 := by
    rw [htbl_eq]; unfold computeTerw6Blk
    simp only [list_sum_flatMap, list_sum_range_eq]
    rw [Fin.sum_univ_eq_sum_range (fun ir => ∑ jr : Fin sz, (getZ Z_lt ir jr.1 : ℝ) * M6 ir jr.1) sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ir hir => ?_
    have hir_lt : ir < sz := Finset.mem_range.mp hir
    rw [Fin.sum_univ_eq_sum_range (fun jr => (getZ Z_lt ir jr : ℝ) * M6 ir jr) sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jr hjr => ?_
    have hjr_lt : jr < sz := Finset.mem_range.mp hjr
    simp only [M6, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_lt : t < 7 := Finset.mem_range.mp ht
    by_cases hcond : a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ (k + ir) + (k + jr) ≤ 6 + t
    · rw [if_pos hcond]
      by_cases hbv : betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) = 0
      · rw [if_pos hbv]; simp only [List.map_nil, List.sum_nil]
        symm; refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_pos hcond, hbv]; simp
      · rw [if_neg hbv, list_sum_flatMap, list_sum_range_eq]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_lt : p < t + 1 := Finset.mem_range.mp hp
        rw [if_pos hcond]
        set tup : Tuple5 := (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)
        by_cases hev : (t - p) % 2 = 0
        · rw [if_neg (by omega)]
          by_cases hsv : sFn a t p = 0
          · rw [if_pos hsv, hsv]; simp
          · rw [if_neg hsv]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hdiv_t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hdiv_ak ir (List.mem_range.mpr hir_lt)) jr (List.mem_range.mpr hjr_lt)) t (List.mem_range.mpr ht_lt)
            rw [if_pos hcond] at hdiv_t
            have hdiv_p := List.all_eq_true.mp hdiv_t p (List.mem_range.mpr hp_lt)
            rw [if_pos hev] at hdiv_p
            obtain ⟨hden0, hmod0, _, hlookup⟩ := of_decide_eq_true hdiv_p
            have hcast : ((D_t6 / ((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2) : ℤ) : ℝ) =
                (D_t6 : ℝ) / (((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2 : ℤ) : ℝ) :=
              int_ediv_cast_real hden0 hmod0
            have hm := hmatch ir jr t p hir_lt hjr_lt hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 (by omega) hev
            rw [hlookup, hm]
            simp only [Int.cast_mul, terwScalar]
            change ((getZ Z_lt ir jr : ℝ) * (((betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) : ℝ) * (sFn a t p : ℝ) *
              ((if tup.2.2.2.2 / 2 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ)) *
              ((D_t6 / ((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2) : ℤ) : ℝ))) * fVal tup = _
            have hev' : tup.2.2.2.2 % 2 = 0 := hev
            rw [hcast, sign_neg1_pow (tup.2.2.2.2 / 2), if_pos hev']
            push_cast; ring
        · rw [if_pos hev]; simp only [List.map_nil, List.sum_nil]
          have h0 : fFull tup = 0 := hodd tup hev
          dsimp only [tup] at h0; rw [h0]; ring
    · rw [if_neg hcond]; simp only [List.map_nil, List.sum_nil]
      symm; refine Finset.sum_eq_zero fun p _ => by rw [if_neg hcond, mul_zero, mul_zero]
  rw [hsum_eq]
  exact mul_nonneg (by norm_num [D_t6]) htr_nn

/-- Soundness of contracting the `(a=0, k=0)` drop-0 principal minor (`TERW_QtQtQt` / `TERW_QtQtQt_shad`)! -/
theorem contractTerw6Drop0Blk_nonneg {akId q : ℕ} (hak0 : akId = 0)
    {Z_lt L_lt D : List ℤ} {acc : VecTree} (hacc : acc.IsDepth 8)
    (hpsd : checkBlockPsd375 6 q Z_lt L_lt D = true)
    (fFull : Tuple5 → ℝ) (fVal : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * fFull (pairTuple x y) * w y)
    (hodd : ∀ t : Tuple5, t.2.2.2.2 % 2 ≠ 0 → fFull t = 0)
    (hmatch : ∀ (ir jr t p : ℕ),
      ir < 6 → jr < 6 →
      t ≤ ir + 1 → t ≤ jr + 1 → (ir + 1) + (jr + 1) ≤ 6 + t → p ≤ t → (t - p) % 2 = 0 →
      fFull (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p) =
        terwScalar (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p) *
        fVal (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p)) :
    (contractTerw6Drop0Blk akId Z_lt acc).IsDepth 8 ∧
    treeEval 8 acc (fun idx => fVal (allEven6List.getD idx (0, 0, 0, 0, 0))) ≤
      treeEval 8 (contractTerw6Drop0Blk akId Z_lt acc) (fun idx => fVal (allEven6List.getD idx (0, 0, 0, 0, 0))) := by
  have hmem0 : (0, 0) ∈ ak6List := by decide
  have htbl_eq : terw6Table.getD akId [] = computeTerw6Blk 0 0 := by
    have hak_len : ak6List.length = 16 := by decide
    subst hak0
    rw [terw6Table_eq, getD_eq_getElem' _ _ (by simp [hak_len]), List.getElem_map]; rfl
  have hdiv0 := List.all_eq_true.mp terw6_div_exact (0, 0) hmem0
  have hb_all : ∀ e ∈ terw6Table.getD akId [], (e.ir == 0 || e.jr == 0) = false → e.a6 < 256 := fun e he _ => by
    have ht_len : terw6Table.length = 16 := by rw [terw6Table_eq]; decide
    have hmem_blk : terw6Table.getD akId [] ∈ terw6Table := by
      rw [getD_eq_getElem' _ _ (by omega)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp terw6Table_bounds _ hmem_blk) e he)
  unfold contractTerw6Drop0Blk
  refine ⟨contractTerw6Drop0List_isDepth (terw6Table.getD akId []) Z_lt hacc, ?_⟩
  rw [contractTerw6Drop0List_eval (terw6Table.getD akId []) Z_lt hacc hb_all]
  suffices hnn : 0 ≤ ((terw6Table.getD akId []).map fun e =>
      if (e.ir == 0 || e.jr == 0) then 0
      else ((getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf : ℤ) : ℝ) * fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0))).sum by
    linarith only [hnn]
  let M6 : ℕ → ℕ → ℝ := fun ir jr =>
    ∑ t ∈ Finset.range 7, ∑ p ∈ Finset.range (t + 1),
      if 0 ≤ t ∧ t ≤ ir + 1 ∧ t ≤ jr + 1 ∧ (ir + 1) + (jr + 1) ≤ 6 + t then
        ((betaFn (ir + 1) (jr + 1) 0 6 t * sFn 0 t p : ℤ) : ℝ) / (3 : ℝ) ^ t *
          fFull (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p)
      else 0
  have hM6_psd : ∀ v : Fin 6 → ℝ, 0 ≤ ∑ ir : Fin 6, ∑ jr : Fin 6, v ir * M6 ir.1 jr.1 * v jr :=
    gstBlock6_drop0_psd fFull hK_psd
  have htr_nn : 0 ≤ ∑ ir : Fin 6, ∑ jr : Fin 6, (getZ Z_lt ir.1 jr.1 : ℝ) * M6 ir.1 jr.1 :=
    checkBlockPsd375_sound hpsd (fun ir jr => M6 ir.1 jr.1) hM6_psd
  have hsum_eq : ((terw6Table.getD akId []).map fun e =>
      if (e.ir == 0 || e.jr == 0) then 0
      else ((getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf : ℤ) : ℝ) * fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0))).sum =
      (D_t6 : ℝ) * ∑ ir : Fin 6, ∑ jr : Fin 6, (getZ Z_lt ir.1 jr.1 : ℝ) * M6 ir.1 jr.1 := by
    rw [htbl_eq]; unfold computeTerw6Blk
    simp only [list_sum_flatMap, list_sum_range_eq, Nat.zero_add, Nat.sub_zero, Nat.mul_zero]
    rw [Fin.sum_univ_eq_sum_range (fun ir => ∑ jr : Fin 6, (getZ Z_lt ir jr.1 : ℝ) * M6 ir jr.1) 6, Finset.mul_sum]
    have h7_eq : ∀ f : ℕ → ℝ, f 0 = 0 → (∑ i ∈ Finset.range 7, f i) = ∑ i ∈ Finset.range 6, f (i + 1) := by
      intro f hf0
      rw [Finset.sum_range_succ', hf0, add_zero]
    rw [h7_eq]
    · refine Finset.sum_congr rfl fun ir hir => ?_
      have hir_lt : ir < 6 := Finset.mem_range.mp hir
      rw [Fin.sum_univ_eq_sum_range (fun jr => (getZ Z_lt ir jr : ℝ) * M6 ir jr) 6, Finset.mul_sum]
      rw [h7_eq]
      · refine Finset.sum_congr rfl fun jr hjr => ?_
        have hjr_lt : jr < 6 := Finset.mem_range.mp hjr
        simp only [M6, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_lt : t < 7 := Finset.mem_range.mp ht
        by_cases hcond : 0 ≤ t ∧ t ≤ ir + 1 ∧ t ≤ jr + 1 ∧ (ir + 1) + (jr + 1) ≤ 6 + t
        · rw [if_pos hcond]
          by_cases hbv : betaFn (ir + 1) (jr + 1) 0 6 t = 0
          · rw [if_pos hbv]; simp only [List.map_nil, List.sum_nil]
            symm; refine Finset.sum_eq_zero fun p _ => by rw [if_pos hcond, hbv]; simp
          · rw [if_neg hbv, list_sum_flatMap, list_sum_range_eq]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_lt : p < t + 1 := Finset.mem_range.mp hp
            rw [if_pos hcond]
            set tup : Tuple5 := (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p)
            by_cases hev : (t - p) % 2 = 0
            · rw [if_neg (by omega)]
              by_cases hsv : sFn 0 t p = 0
              · rw [if_pos hsv]; simp [hsv]
              · rw [if_neg hsv]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                have hne : (ir + 1 == 0 || jr + 1 == 0) = false := by simp
                rw [if_neg (by simp [hne]), Nat.add_sub_cancel, Nat.add_sub_cancel]
                have hdiv_t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hdiv0 (ir + 1) (List.mem_range.mpr (by omega))) (jr + 1) (List.mem_range.mpr (by omega))) t (List.mem_range.mpr ht_lt)
                simp only [Nat.zero_add, Nat.sub_zero] at hdiv_t
                rw [if_pos hcond] at hdiv_t
                have hdiv_p := List.all_eq_true.mp hdiv_t p (List.mem_range.mpr hp_lt)
                rw [if_pos hev] at hdiv_p
                obtain ⟨hden0, hmod0, _, hlookup⟩ := of_decide_eq_true hdiv_p
                have hcast : ((D_t6 / ((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2) : ℤ) : ℝ) =
                    (D_t6 : ℝ) / (((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2 : ℤ) : ℝ) :=
                  int_ediv_cast_real hden0 hmod0
                have hm := hmatch ir jr t p hir_lt hjr_lt hcond.2.1 hcond.2.2.1 hcond.2.2.2 (by omega) hev
                rw [hlookup, hm]
                simp only [Int.cast_mul, terwScalar]
                change ((getZ Z_lt ir jr : ℝ) * (((betaFn (ir + 1) (jr + 1) 0 6 t : ℝ) * (sFn 0 t p : ℝ) *
                  ((if tup.2.2.2.2 / 2 % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ)) *
                  ((D_t6 / ((3 : ℤ) ^ t * (3 : ℤ) ^ (tup.2.1 + tup.2.2.1 + tup.2.2.2.1) * (6 : ℤ) ^ tup.2.2.2.2) : ℤ) : ℝ))) * fVal tup = _
                have hev' : tup.2.2.2.2 % 2 = 0 := hev
                rw [hcast, sign_neg1_pow (tup.2.2.2.2 / 2), if_pos hev']
                push_cast; ring
            · rw [if_pos hev]; simp only [List.map_nil, List.sum_nil]
              have h0 : fFull tup = 0 := hodd tup hev
              dsimp only [tup] at h0; rw [h0]; ring
        · rw [if_neg hcond]; simp only [List.map_nil, List.sum_nil]
          symm; refine Finset.sum_eq_zero fun p _ => by rw [if_neg hcond, mul_zero, mul_zero]
      · refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs <;> simp only [List.map_nil, List.sum_nil, list_sum_flatMap, list_sum_range_eq]
        refine Finset.sum_eq_zero fun p _ => by split_ifs <;> simp
    · refine Finset.sum_eq_zero fun jr _ => Finset.sum_eq_zero fun t _ => ?_
      split_ifs <;> simp only [List.map_nil, List.sum_nil, list_sum_flatMap, list_sum_range_eq]
      refine Finset.sum_eq_zero fun p _ => by split_ifs <;> simp
  rw [hsum_eq]
  exact mul_nonneg (by norm_num [D_t6]) htr_nn

/-- Soundness of contracting ANY of the 6 `TERW_XY` blocks directly into a depth-9 `VecTree`! -/
theorem contractTerw6XYBlk_nonneg {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) {akId q : ℕ} (hak : akId < 16)
    (tc : Fin 3) {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    {Z_lt L_lt D : List ℤ} {acc : VecTree} (hacc : acc.IsDepth 9)
    (hpsd : checkBlockPsd375 (6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1) q Z_lt L_lt D = true) :
    (contractTerw6XYBlk akId tc.1 sgn Z_lt acc).IsDepth 9 ∧
    treeEval 9 acc (xFullNat P) ≤ treeEval 9 (contractTerw6XYBlk akId tc.1 sgn Z_lt acc) (xFullNat P) := by
  have hak_len : ak6List.length = 16 := by decide
  have hmem_ak : ak6List.getD akId (0, 0) ∈ ak6List := by
    rw [getD_eq_getElem' _ _ (by omega)]; exact List.getElem_mem _
  have hval_ak := of_decide_eq_true (List.all_eq_true.mp ak6List_valid _ hmem_ak)
  set a := (ak6List.getD akId (0, 0)).1
  set k := (ak6List.getD akId (0, 0)).2
  set sz := 6 + a - 2 * k + 1
  have htbl_eq : terw6XYTable.getD akId [] = computeTerw6XYBlk a k := by
    rw [terw6XYTable_eq, getD_eq_getElem' _ _ (by simp [hak_len, hak]), List.getElem_map]
    simp only [a, k, getD_eq_getElem' _ _ (by rw [hak_len]; exact hak)]
  have hb_all : ∀ e ∈ terw6XYTable.getD akId [], e.col < 512 := fun e he => by
    have ht_len : terw6XYTable.length = 16 := by rw [terw6XYTable_eq]; simp [hak_len]
    have hmem_blk : terw6XYTable.getD akId [] ∈ terw6XYTable := by
      rw [getD_eq_getElem' _ _ (by rw [ht_len]; exact hak)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp terw6XYTable_bounds _ hmem_blk) e he)
  refine ⟨foldl_treeAdd_isDepth _ _ _ hacc, ?_⟩
  rw [contractTerw6XYBlk, foldl_treeAdd_eval _ _ _ hacc hb_all]
  suffices hnn : 0 ≤ ((terw6XYTable.getD akId []).map fun e =>
      ((getZ Z_lt e.ir e.jr * e.cf * xyEntryScale tc.1 sgn e.isOdd e.wc : ℤ) : ℝ) * xFullNat P e.col).sum by
    linarith only [hnn]
  have hsgnR : ((sgn : ℝ) ^ 2) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let Mxy : ℕ → ℕ → ℝ := fun ir jr =>
    ∑ t ∈ Finset.range 7, ∑ p ∈ Finset.range (t + 1),
      if a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ (k + ir) + (k + jr) ≤ 6 + t then
        ((betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) * sFn a t p : ℤ) : ℝ) / (3 : ℝ) ^ t *
          xyVal P tc (sgn : ℝ) (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)
      else 0
  have hMxy_psd : ∀ v : Fin sz → ℝ, 0 ≤ ∑ ir : Fin sz, ∑ jr : Fin sz, v ir * Mxy ir.1 jr.1 * v jr :=
    gstBlock6_psd a k hval_ak.1 hval_ak.2 _ (terw6XYKernel_psd hA tc hsgnR)
  have htr_nn : 0 ≤ ∑ ir : Fin sz, ∑ jr : Fin sz, (getZ Z_lt ir.1 jr.1 : ℝ) * Mxy ir.1 jr.1 :=
    checkBlockPsd375_sound hpsd (fun ir jr => Mxy ir.1 jr.1) hMxy_psd
  have hsum_eq : ((terw6XYTable.getD akId []).map fun e =>
      ((getZ Z_lt e.ir e.jr * e.cf * xyEntryScale tc.1 sgn e.isOdd e.wc : ℤ) : ℝ) * xFullNat P e.col).sum =
      (13 * 729 : ℝ) * ∑ ir : Fin sz, ∑ jr : Fin sz, (getZ Z_lt ir.1 jr.1 : ℝ) * Mxy ir.1 jr.1 := by
    rw [htbl_eq]; unfold computeTerw6XYBlk
    simp only [list_sum_flatMap, list_sum_range_eq]
    rw [Fin.sum_univ_eq_sum_range (fun ir => ∑ jr : Fin sz, (getZ Z_lt ir jr.1 : ℝ) * Mxy ir jr.1) sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ir hir => ?_
    rw [Fin.sum_univ_eq_sum_range (fun jr => (getZ Z_lt ir jr : ℝ) * Mxy ir jr) sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jr hjr => ?_
    simp only [Mxy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_le : t ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    by_cases hcond : a ≤ t ∧ t ≤ k + ir ∧ t ≤ k + jr ∧ (k + ir) + (k + jr) ≤ 6 + t
    · rw [if_pos hcond]
      by_cases hbv : betaFn (k + ir - a) (k + jr - a) (k - a) (6 - a) (t - a) = 0
      · rw [if_pos hbv]; simp only [List.map_nil, List.sum_nil]
        symm; refine Finset.sum_eq_zero fun p _ => by rw [if_pos hcond, hbv]; simp
      · rw [if_neg hbv, list_sum_flatMap, list_sum_range_eq]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [if_pos hcond]
        by_cases hsv : sFn a t p = 0
        · rw [if_pos hsv]; simp [hsv]
        · rw [if_neg hsv]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hpow : (729 : ℝ) / (3 : ℝ) ^ t = (3 : ℝ) ^ (6 - t) := by
            have h3 : (729 : ℝ) = (3 : ℝ) ^ 6 := by norm_num
            rw [h3, div_eq_iff (by positivity : (3 : ℝ) ^ t ≠ 0), ← pow_add, Nat.sub_add_cancel ht_le]
          set tup : Tuple5 := (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)
          set wc := tup.2.2.1 + tup.2.2.2.1 + tup.2.2.2.2
          have hscale_xy : ((xyEntryScale tc.1 sgn ((t - p) % 2 == 1) wc : ℤ) : ℝ) *
              xFullNat P (if ((t - p) % 2 == 1) then (vXY tup).1 else (vXX tup).1) =
              13 * xyVal P tc (sgn : ℝ) tup := by
            by_cases hev : (t - p) % 2 = 0
            · have hev' : tup.2.2.2.2 % 2 = 0 := hev
              have hodd_b : ((t - p) % 2 == 1) = false := by simp [hev]
              rw [hodd_b]; simp only [Bool.false_eq_true, ↓reduceIte, xFullNat_fin, xyVal, if_pos hev']
              fin_cases tc
              · simp only [Fin.zero_eta, Fin.val_zero, xyEntryScale, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
              · simp only [Fin.mk_one, Fin.val_one, xyEntryScale, Bool.false_eq_true, ↓reduceIte]
                rw [Int.cast_mul, sign_neg1_pow]; push_cast; ring
              · simp only [Fin.reduceFinMk, Fin.val_two, xyEntryScale, Bool.false_eq_true, ↓reduceIte]
                change ((if wc = 0 then (51 : ℤ) else -13 : ℤ) : ℝ) * xFull P (vXX tup) =
                  13 * ((if wc = 0 then (128 / 26 : ℝ) - 1 else -1) * xFull P (vXX tup))
                split_ifs <;> norm_num <;> ring
            · have hodd : (t - p) % 2 = 1 := by omega
              have hev' : ¬ tup.2.2.2.2 % 2 = 0 := hev
              have hodd_b : ((t - p) % 2 == 1) = true := by simp [hodd]
              rw [hodd_b]; simp only [↓reduceIte, xFullNat_fin, xyVal, if_neg hev']
              fin_cases tc
              · simp only [Fin.zero_eta, Fin.val_zero, xyEntryScale, ↓reduceIte]; push_cast; ring
              · simp only [Fin.mk_one, Fin.val_one, xyEntryScale, ↓reduceIte]
                rw [Int.cast_mul, sign_neg1_pow]; push_cast; ring
              · simp only [Fin.reduceFinMk, Fin.val_two, xyEntryScale, ↓reduceIte]; push_cast; ring
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
          rw [mul_assoc _ _ (xFullNat P _), hscale_xy]
          have h3_cast : ((3 : ℝ) ^ (6 - t)) = 729 / (3 : ℝ) ^ t := hpow.symm
          rw [h3_cast]; ring
    · rw [if_neg hcond]; simp only [List.map_nil, List.sum_nil]
      symm; refine Finset.sum_eq_zero fun p _ => by rw [if_neg hcond, mul_zero, mul_zero]
  rw [hsum_eq]
  exact mul_nonneg (by norm_num) htr_nn

end OqpA49
