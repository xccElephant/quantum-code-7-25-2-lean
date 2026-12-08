import OqpA49.Model375Defs

/-!
# Exact Moment Maps (`x7_map`, `xT1_map`, `xT_rest_map`) and `R_SW` / `R_CY` Equalities

Establishes from first principles for any `AlignedCodeInBox bx P`:
1. Exact 7-qubit moment map `canonMoment7_eq_x7Map`: expresses all 56 canonical 7-qubit moments
   `canonMoment7 P c` as an exact rational linear combination of `xFull P : Fin 375 → ℝ`;
2. Exact 6-qubit partial-trace maps `normMoment_T1_eq_xT1Map` and `avg_normMoment_Trest_eq_xTrestMap`
   (reusing `sum_rawMoment_insertNth_zero` and `multinom5_six_to_seven` from `TerwilligerKernel.lean`);
3. Single-qubit `R_CY` trace identity (`single_qubit_rCY_identity`) and polymorphic `n`-qubit
   3-operator `R_SW` / `R_CY` moment expansions;
4. First-principles proofs of:
   - All 14 `ortho_010_w0..6` and `ortho_011_w0..6` equalities (from `Y₀ Y₁ = 0`),
   - Exact `Tr(A²) * Tr(A)` (`R_SW[0]^6`) and `Tr(A³)` (`R_CY[0]^6`) identities on 6 qubits,
   - `kl2_diff_re` on `canonMoment7 P` (which with `lifted_kl_equality` & `canonMoment7_eq_x7Map`
     immediately yields all 23 `eq7_*` equalities).
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### Part 1: Multilinear Expansion of `(T₁, S₁)` Triples & `x7_map` -/

def izSign (isS : Bool) (b : Bool) : ℚ :=
  if isS && b then -1 else 1

def yIZCoeff (a1 a2 a3 : Bool) (t : Tuple5) (col : Fin 375) : ℚ :=
  ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
    if vTriple b1 b2 b3 t = col then izSign a1 b1 * izSign a2 b2 * izSign a3 b3 else 0

lemma pauliCoeff_Y_comb (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (isS : Bool) (s : PauliStr 6) :
    pauliCoeff (if isS then S1 P else T1 P) s =
      ∑ b : Bool, (izSign isS b : ℝ) * pauliCoeff (if b then Y1 P else Y0 P) s := by
  cases isS
  · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, izSign, Bool.false_and,
      Rat.cast_one, one_mul, T1, pauliCoeff, add_mul, Matrix.trace_add, Complex.add_re]
    ring
  · simp only [↓reduceIte, Fintype.sum_bool, izSign, Bool.true_and, Bool.false_eq_true,
      Rat.cast_neg, Rat.cast_one, one_mul, neg_mul, S1, pauliCoeff, sub_mul, Matrix.trace_sub,
      Complex.sub_re]
    ring

lemma normMoment3_IZ_eq (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (a1 a2 a3 : Bool)
    {t : Tuple5} (hsum : tuple5Sum t = 6) (heven : t.2.2.2.2 % 2 = 0) :
    normMoment3 (if a1 then S1 P else T1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) t =
      ∑ col : Fin 375, (yIZCoeff a1 a2 a3 t col : ℝ) * xFull P col := by
  have hraw : rawMoment3 (if a1 then S1 P else T1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) t =
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (izSign a1 b1 : ℝ) * (izSign a2 b2 : ℝ) * (izSign a3 b3 : ℝ) *
          rawMoment3 (if b1 then Y1 P else Y0 P) (if b2 then Y1 P else Y0 P) (if b3 then Y1 P else Y0 P) t := by
    unfold rawMoment3
    simp_rw [pauliCoeff_Y_comb P]
    have hinner : ∀ p q : PauliStr 6,
        (if pairTuple p q = t then
          (pairEps p q : ℝ) *
            (∑ b1 : Bool, (izSign a1 b1 : ℝ) * pauliCoeff (if b1 then Y1 P else Y0 P) p) *
            (∑ b2 : Bool, (izSign a2 b2 : ℝ) * pauliCoeff (if b2 then Y1 P else Y0 P) q) *
            (∑ b3 : Bool, (izSign a3 b3 : ℝ) * pauliCoeff (if b3 then Y1 P else Y0 P) (pauliXor p q))
         else 0) =
        ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (izSign a1 b1 : ℝ) * (izSign a2 b2 : ℝ) * (izSign a3 b3 : ℝ) *
            (if pairTuple p q = t then
              (pairEps p q : ℝ) * pauliCoeff (if b1 then Y1 P else Y0 P) p *
                pauliCoeff (if b2 then Y1 P else Y0 P) q *
                pauliCoeff (if b3 then Y1 P else Y0 P) (pauliXor p q)
             else 0) := by
      intro p q; split_ifs
      · simp only [Fintype.sum_bool]; ring
      · simp
    simp_rw [hinner]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnm : normMoment3 (if a1 then S1 P else T1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) t =
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (izSign a1 b1 : ℝ) * (izSign a2 b2 : ℝ) * (izSign a3 b3 : ℝ) *
          xFull P (vTriple b1 b2 b3 t) := by
    unfold normMoment3
    rw [hraw, Finset.sum_div]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b3 _ => ?_
    rw [mul_div_assoc, ← normMoment3_Y_eq_xFull P b1 b2 b3 hsum heven]; rfl
  rw [hnm]
  have hpt : ∀ (b1 b2 b3 : Bool),
      (∑ col : Fin 375,
        ((if vTriple b1 b2 b3 t = col then izSign a1 b1 * izSign a2 b2 * izSign a3 b3 else 0 : ℚ) : ℝ) *
          xFull P col) =
      (izSign a1 b1 : ℝ) * (izSign a2 b2 : ℝ) * (izSign a3 b3 : ℝ) * xFull P (vTriple b1 b2 b3 t) := by
    intro b1 b2 b3
    rw [Finset.sum_eq_single (vTriple b1 b2 b3 t)]
    · simp [Rat.cast_mul]
    · intro col _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [yIZCoeff, Fintype.sum_bool, Rat.cast_add, add_mul, Finset.sum_add_distrib, hpt]

/-- Exact rational `x7_map` coefficients mapping `xFull P` (`Fin 375`) to `canonMoment7 P c` (`Fin 56`),
matching `IndependentBoxModel.x7_map` 1-to-1! -/
def x7MapCoeff (c : Fin 56) (col : Fin 375) : ℚ :=
  let (n0, n1, n2, n3, n4) := canonTuple7 c
  let sgn4 : ℚ := if (n4 / 2) % 2 = 1 then -1 else 1
  let t0 : ℚ := if n0 ≥ 1 then
      let m := (n0 - 1, n1, n2, n3, n4)
      ((multinom5 m : ℚ) / 8) * yIZCoeff false false false m col
    else 0
  let t1 : ℚ := if n1 ≥ 1 then
      let m := (n0, n1 - 1, n2, n3, n4)
      ((multinom5 m : ℚ) / 8) * yIZCoeff true true false m col +
        (if vXX m = col then 2 * sgn4 * (gmult m : ℚ) else 0)
    else 0
  let t2 : ℚ := if n2 ≥ 1 then
      let m := (n0, n1, n2 - 1, n3, n4)
      let msw := (n0, n2 - 1, n1, n3, n4)
      ((multinom5 m : ℚ) / 8) * yIZCoeff true false true m col +
        (if vXX msw = col then 2 * sgn4 * (gmult msw : ℚ) else 0)
    else 0
  let t3 : ℚ := if n3 ≥ 1 then
      let m := (n0, n1, n2, n3 - 1, n4)
      let msw := (n0, n3 - 1, n2, n1, n4)
      ((multinom5 m : ℚ) / 8) * yIZCoeff false true true m col +
        (if vXX msw = col then 2 * sgn4 * (gmult msw : ℚ) else 0)
    else 0
  let t4 : ℚ := if n4 ≥ 1 then
      let m4 := n4 - 1
      let sgn4' : ℚ := if ((m4 + 1) / 2) % 2 = 1 then -1 else 1
      let mr1 := (n0, n1, n2, n3, m4)
      let mr2 := (n0, n3, n1, n2, m4)
      let mr3 := (n0, n2, n3, n1, m4)
      (if vXY mr1 = col then 2 * sgn4' * (gmult mr1 : ℚ) else 0) +
      (if vXY mr2 = col then 2 * sgn4' * (gmult mr2 : ℚ) else 0) +
      (if vXY mr3 = col then 2 * sgn4' * (gmult mr3 : ℚ) else 0)
    else 0
  (t0 + t1 + t2 + t3 + t4) / (multinom5 (n0, n1, n2, n3, n4) : ℚ)

private lemma rawMoment_split0 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (t : Tuple5) :
    rawMoment P t =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (pairEps1 a b : ℝ) *
          ∑ p : PauliStr n, ∑ q : PauliStr n,
            if pairTuple (Fin.cons a p) (Fin.cons b q) = t then
              (pairEps p q : ℝ) * pauliCoeff P (Fin.cons a p) *
                pauliCoeff P (Fin.cons b q) * pauliCoeff P (Fin.cons (pauli1Xor a b) (pauliXor p q))
            else 0 := by
  unfold rawMoment
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  let e : Fin 4 × PauliStr n ≃ PauliStr (n + 1) :=
    Equiv.mk (fun x => Fin.cons x.1 x.2) (fun s => (s 0, fun i => s i.succ))
      (fun x => by ext <;> simp)
      (fun s => by funext q; refine Fin.cases ?_ ?_ q <;> simp)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ (a : Fin 4) (p : PauliStr n),
      (∑ q : PauliStr (n + 1),
        if pairTuple (Fin.cons a p) q = t then
          (pairEps (Fin.cons a p) q : ℝ) * pauliCoeff P (Fin.cons a p) *
            pauliCoeff P q * pauliCoeff P (pauliXor (Fin.cons a p) q)
        else 0) =
      ∑ b : Fin 4, ∑ q : PauliStr n,
        (pairEps1 a b : ℝ) *
          (if pairTuple (Fin.cons a p) (Fin.cons b q) = t then
            (pairEps p q : ℝ) * pauliCoeff P (Fin.cons a p) *
              pauliCoeff P (Fin.cons b q) * pauliCoeff P (Fin.cons (pauli1Xor a b) (pauliXor p q))
           else 0) := by
    intro a p
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => ?_
    have heps : pairEps (Fin.cons a p) (Fin.cons b q) = pairEps1 a b * pairEps p q := by
      simp [pairEps, Fin.prod_univ_succ]
    have hxor : pauliXor (Fin.cons a p) (Fin.cons b q) = Fin.cons (pauli1Xor a b) (pauliXor p q) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp [pauliXor]
    dsimp only [e, Equiv.coe_fn_mk]
    split_ifs
    · rw [heps, hxor]; push_cast; ring
    · ring
  change (∑ a : Fin 4, ∑ p : PauliStr n,
      ∑ q : PauliStr (n + 1),
        if pairTuple (Fin.cons a p) q = t then
          (pairEps (Fin.cons a p) q : ℝ) * pauliCoeff P (Fin.cons a p) *
            pauliCoeff P q * pauliCoeff P (pauliXor (Fin.cons a p) q)
        else 0) = _
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]

lemma pairTuple_cons {n : ℕ} (a b : Fin 4) (p q : PauliStr n) :
    let t := pairTuple p q
    let k := pairType1 a b
    pairTuple (Fin.cons a p) (Fin.cons b q) =
      (t.1 + (if k = 0 then 1 else 0),
       t.2.1 + (if k = 1 then 1 else 0),
       t.2.2.1 + (if k = 2 then 1 else 0),
       t.2.2.2.1 + (if k = 3 then 1 else 0),
       t.2.2.2.2 + (if k = 4 then 1 else 0)) := by
  have hc : ∀ m : Fin 5,
      (Finset.univ.filter fun i : Fin (n + 1) => pairProfile (Fin.cons a p) (Fin.cons b q) i = m).card =
      (Finset.univ.filter fun i : Fin n => pairProfile p q i = m).card +
        (if pairType1 a b = m then 1 else 0) := by
    intro m
    let s := Finset.univ.filter fun i : Fin (n + 1) => pairProfile (Fin.cons a p) (Fin.cons b q) i = m
    let s0 := Finset.univ.filter fun i : Fin n => pairProfile p q i = m
    have hcard : s.card = (s.filter (· = 0)).card + (s.filter (· ≠ 0)).card :=
      (Finset.card_filter_add_card_filter_not (s := s) (p := (· = 0))).symm
    have h0 : (s.filter (· = 0)).card = if pairType1 a b = m then 1 else 0 := by
      by_cases hm : pairType1 a b = m
      · have : s.filter (· = 0) = {0} := by
          ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; simpa [pairProfile] using hm, h⟩⟩
        rw [this, Finset.card_singleton, if_pos hm]
      · have : s.filter (· = 0) = ∅ := by
          ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hm (by simpa [pairProfile] using h1)
        rw [this, Finset.card_empty, if_neg hm]
    have h1 : (s.filter (· ≠ 0)).card = s0.card := by
      symm
      refine Finset.card_bij (fun (i : Fin n) _ => i.succ) ?_ ?_ ?_
      · intro i hi
        simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_ne_zero i⟩
        simpa [pairProfile] using hi
      · intro i1 _ i2 _ h; exact Fin.succ_injective _ h
      · intro j hj
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj.2
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa [pairProfile] using hj.1⟩, rfl⟩
    rw [hcard, h0, h1, add_comm]
  exact Prod.ext (hc 0) (Prod.ext (hc 1) (Prod.ext (hc 2) (Prod.ext (hc 3) (hc 4))))

private lemma rawXX_sum_type1 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (m : Tuple5) :
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = m then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 1 q) +
           pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 2 q)) *
          pauliCoeff P (Fin.cons 0 (pauliXor p q))
      else 0) =
    2 * ((-1 : ℝ) ^ (m.2.2.2.2 / 2)) * rawXXGen P m := by
  unfold rawXXGen
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · have hsq : ((-1 : ℝ) ^ (m.2.2.2.2 / 2)) * ((-1 : ℝ) ^ (m.2.2.2.2 / 2)) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (pairEps p q : ℝ) *
      (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 1 q) +
       pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 2 q)) *
      pauliCoeff P (Fin.cons 0 (pauliXor p q)) * (1 - hsq)
  · ring

private lemma rawXX_sum_type2 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (n0 n1 n2 n3 n4 : ℕ) (heven : n4 % 2 = 0) :
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, n4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 0 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) +
           pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 0 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) =
    2 * ((-1 : ℝ) ^ (n4 / 2)) * rawXXGen P (n0, n2, n1, n3, n4) := by
  unfold rawXXGen
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  have hinv : ∀ q : PauliStr n, pauliXor p (pauliXor p q) = q := fun q => by
    rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
  refine Fintype.sum_equiv (Equiv.mk (fun q => pauliXor p q) (fun q => pauliXor p q) hinv hinv) _ _ fun q => ?_
  simp only [Equiv.coe_fn_mk]
  have hxor : pairTuple p (pauliXor p q) = (n0, n2, n1, n3, n4) ↔ pairTuple p q = (n0, n1, n2, n3, n4) := by
    rw [pairTuple_xor]; rcases pairTuple p q with ⟨a0, a1, a2, a3, a4⟩; simp only [Prod.mk.injEq]; tauto
  by_cases h : pairTuple p q = (n0, n1, n2, n3, n4)
  · have h' : pairTuple p (pauliXor p q) = (n0, n2, n1, n3, n4) := hxor.mpr h
    simp only [h, h', ↓reduceIte]
    have heps : (pairEps p (pauliXor p q) : ℝ) = (pairEps p q : ℝ) := by
      rw [pairEps_xor, h]
      obtain ⟨k, hk⟩ := Nat.even_iff.mpr heven
      have : (-1 : ℤ) ^ n4 = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      simp [this]
    have hsq : ((-1 : ℝ) ^ (n4 / 2)) * ((-1 : ℝ) ^ (n4 / 2)) = 1 := by rw [← mul_pow]; norm_num
    rw [heps, hinv]
    linear_combination (pairEps p q : ℝ) *
      (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 0 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) +
       pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 0 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q))) * (1 - hsq)
  · have h' : pairTuple p (pauliXor p q) ≠ (n0, n2, n1, n3, n4) := fun hh => h (hxor.mp hh)
    simp [h, h']

private lemma rawXX_sum_type3 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (n0 n1 n2 n3 n4 : ℕ) (heven : n4 % 2 = 0) :
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, n4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 0 p) * pauliCoeff P (Fin.cons 1 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) +
           pauliCoeff P (Fin.cons 0 p) * pauliCoeff P (Fin.cons 2 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) =
    2 * ((-1 : ℝ) ^ (n4 / 2)) * rawXXGen P (n0, n3, n2, n1, n4) := by
  have h1 := rawXX_sum_type2 P n0 n1 n3 n2 n4 heven
  have hsw : (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, n4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 0 p) * pauliCoeff P (Fin.cons 1 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) +
           pauliCoeff P (Fin.cons 0 p) * pauliCoeff P (Fin.cons 2 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) =
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n3, n2, n4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 0 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) +
           pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 0 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hsw' : pairTuple q p = (n0, n1, n2, n3, n4) ↔ pairTuple p q = (n0, n1, n3, n2, n4) := by
      rw [pairTuple_swap]; rcases pairTuple p q with ⟨a0, a1, a2, a3, a4⟩; simp only [Prod.mk.injEq]; tauto
    by_cases h : pairTuple p q = (n0, n1, n3, n2, n4)
    · have h' : pairTuple q p = (n0, n1, n2, n3, n4) := hsw'.mpr h
      simp only [h, h', ↓reduceIte]
      have heps : (pairEps q p : ℝ) = (pairEps p q : ℝ) := by
        rw [pairEps_swap, h]
        obtain ⟨k, hk⟩ := Nat.even_iff.mpr heven
        have : (-1 : ℤ) ^ n4 = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
        simp [this]
      rw [heps, pauliXor_comm]; ring
    · have h' : pairTuple q p ≠ (n0, n1, n2, n3, n4) := fun hh => h (hsw'.mp hh)
      simp [h, h']
  have h2 : rawXXGen P (n0, n3, n1, n2, n4) = rawXXGen P (n0, n3, n2, n1, n4) := by
    unfold rawXXGen
    refine pair_sum_swap23 _ (n0 := n0) (n1 := n3) (n2 := n2) (n3 := n1) (n4 := n4) fun p q h => ?_
    have heps : (pairEps q p : ℝ) = (pairEps p q : ℝ) := by
      rw [pairEps_swap, h]
      obtain ⟨k, hk⟩ := Nat.even_iff.mpr heven
      have : (-1 : ℤ) ^ n4 = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      simp [this]
    rw [heps, pauliXor_comm]; ring
  rw [hsw, h1, h2]

private lemma rawXY_sum_type4 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    (n0 n1 n2 n3 m4 : ℕ) (hodd : m4 % 2 = 1) :
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, m4) then
        (pairEps p q : ℝ) *
          ((pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
            pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)) * pauliCoeff P (Fin.cons 3 (pauliXor p q)) +
           (pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 3 q) -
            pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 2 q)) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) +
           (pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 1 q) -
            pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 3 q)) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) =
    2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) *
      (rawXYGen P (n0, n1, n2, n3, m4) +
       rawXYGen P (n0, n3, n1, n2, m4) +
       rawXYGen P (n0, n2, n3, n1, m4)) := by
  have hsq : ((-1 : ℝ) ^ ((m4 + 1) / 2)) * ((-1 : ℝ) ^ ((m4 + 1) / 2)) = 1 := by rw [← mul_pow]; norm_num
  have hm1 : (-1 : ℤ) ^ m4 = -1 := by
    have : m4 = 2 * (m4 / 2) + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  have hrot : ∀ (a1 a2 a3 : ℕ) (f : PauliStr n → PauliStr n → ℝ),
      (∑ p : PauliStr n, ∑ q : PauliStr n,
        if pairTuple p q = (n0, a1, a2, a3, m4) then (pairEps p q : ℝ) * f p q else 0) =
      (∑ p : PauliStr n, ∑ q : PauliStr n,
        if pairTuple p q = (n0, a2, a3, a1, m4) then (pairEps p q : ℝ) * f q (pauliXor p q) else 0) := by
    intro a1 a2 a3 f
    let e : PauliStr n × PauliStr n ≃ PauliStr n × PauliStr n :=
      Equiv.mk (fun pq => (pauliXor pq.1 pq.2, pq.1)) (fun pq => (pq.2, pauliXor pq.1 pq.2))
        (fun ⟨p, q⟩ => by ext1; rfl; simp only; rw [pauliXor_comm p q, pauliXor_assoc, pauliXor_self, pauliXor_zero_right])
        (fun ⟨p, q⟩ => by ext1; simp only; rw [pauliXor_comm q, pauliXor_assoc, pauliXor_self, pauliXor_zero_right]; rfl)
    rw [← Fintype.sum_prod_type (fun pq : PauliStr n × PauliStr n =>
          if pairTuple pq.1 pq.2 = (n0, a1, a2, a3, m4) then (pairEps pq.1 pq.2 : ℝ) * f pq.1 pq.2 else 0),
        ← Fintype.sum_prod_type (fun pq : PauliStr n × PauliStr n =>
          if pairTuple pq.1 pq.2 = (n0, a2, a3, a1, m4) then (pairEps pq.1 pq.2 : ℝ) * f pq.2 (pauliXor pq.1 pq.2) else 0)]
    refine Fintype.sum_equiv e _ _ fun ⟨p, q⟩ => ?_
    simp only [e, Equiv.coe_fn_mk]
    have ht : pairTuple (pauliXor p q) p = (n0, a2, a3, a1, m4) ↔ pairTuple p q = (n0, a1, a2, a3, m4) := by
      have h1' := pairTuple_swap p (pauliXor p q)
      have h2' := pairTuple_xor p q
      dsimp only at h1' h2'
      rw [h1', h2']
      rcases pairTuple p q with ⟨b0, b1, b2, b3, b4⟩; simp only [Prod.mk.injEq]; tauto
    by_cases h : pairTuple p q = (n0, a1, a2, a3, m4)
    · have h' : pairTuple (pauliXor p q) p = (n0, a2, a3, a1, m4) := ht.mpr h
      simp only [h, h', ↓reduceIte]
      have heps : pairEps (pauliXor p q) p = pairEps p q := by
        rw [pairEps_swap, pairEps_xor, pairTuple_xor, h]; simp [hm1]
      have hxp : pauliXor (pauliXor p q) p = q := by
        rw [pauliXor_comm p q, pauliXor_assoc, pauliXor_self, pauliXor_zero_right]
      rw [heps, hxp]
    · have h' : pairTuple (pauliXor p q) p ≠ (n0, a2, a3, a1, m4) := fun hh => h (ht.mp hh)
      simp [h, h']
  have hterm : ∀ (a1 a2 a3 : ℕ),
      (∑ p : PauliStr n, ∑ q : PauliStr n,
        if pairTuple p q = (n0, a1, a2, a3, m4) then
          (pairEps p q : ℝ) *
            ((pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
              pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)) * pauliCoeff P (Fin.cons 3 (pauliXor p q)))
        else 0) = 2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) * rawXYGen P (n0, a1, a2, a3, m4) := by
    intro a1 a2 a3
    unfold rawXYGen
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · linear_combination (pairEps p q : ℝ) *
        (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
         pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)) *
        pauliCoeff P (Fin.cons 3 (pauliXor p q)) * (1 - hsq)
    · ring
  have hsplit : (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, m4) then
        (pairEps p q : ℝ) *
          ((pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
            pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)) * pauliCoeff P (Fin.cons 3 (pauliXor p q)) +
           (pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 3 q) -
            pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 2 q)) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) +
           (pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 1 q) -
            pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 3 q)) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) =
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, m4) then
        (pairEps p q : ℝ) *
          ((pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
            pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)) * pauliCoeff P (Fin.cons 3 (pauliXor p q)))
      else 0) +
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, m4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 3 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) -
           pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 3 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) +
    (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, m4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 1 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)) -
           pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 2 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)))
      else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  have hA := hterm n1 n2 n3
  have hB : (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, m4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 3 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)) -
           pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 3 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)))
      else 0) = 2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) * rawXYGen P (n0, n2, n3, n1, m4) := by
    rw [hrot n1 n2 n3, ← hterm n2 n3 n1]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · have hxq : pauliXor q (pauliXor p q) = p := by
        rw [pauliXor_comm p q, ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
      rw [hxq]; ring
    · rfl
  have hC : (∑ p : PauliStr n, ∑ q : PauliStr n,
      if pairTuple p q = (n0, n1, n2, n3, m4) then
        (pairEps p q : ℝ) *
          (pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 1 q) * pauliCoeff P (Fin.cons 2 (pauliXor p q)) -
           pauliCoeff P (Fin.cons 3 p) * pauliCoeff P (Fin.cons 2 q) * pauliCoeff P (Fin.cons 1 (pauliXor p q)))
      else 0) = 2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) * rawXYGen P (n0, n3, n1, n2, m4) := by
    rw [hrot n1 n2 n3, hrot n2 n3 n1, ← hterm n3 n1 n2]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · have h1' : pauliXor (pauliXor p q) p = q := by
        rw [pauliXor_comm p q, pauliXor_assoc, pauliXor_self, pauliXor_zero_right]
      have hxq : pauliXor q (pauliXor p q) = p := by
        rw [pauliXor_comm p q, ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
      rw [hxq, h1']; ring
    · rfl
  rw [hsplit, hA, hB, hC]; ring

private lemma canonTuple7_props (c : Fin 56) :
    tuple5Sum (canonTuple7 c) = 7 ∧ (canonTuple7 c).2.2.2.2 % 2 = 0 ∧ 1 ≤ multinom5 (canonTuple7 c) := by
  fin_cases c <;> decide

private lemma rawMoment_eq_split5 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    {n0 n1 n2 n3 n4 : ℕ} (hsum : n0 + n1 + n2 + n3 + n4 = 7) (heven : n4 % 2 = 0) :
    rawMoment P (n0, n1, n2, n3, n4) =
      (if n0 ≥ 1 then
        ((multinom5 (n0 - 1, n1, n2, n3, n4) : ℝ) / 8) *
          ∑ col : Fin 375, (yIZCoeff false false false (n0 - 1, n1, n2, n3, n4) col : ℝ) * xFull P col
       else 0) +
      (if n1 ≥ 1 then
        let m := (n0, n1 - 1, n2, n3, n4)
        ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true true false m col : ℝ) * xFull P col +
        2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult m : ℝ) * xFull P (vXX m)
       else 0) +
      (if n2 ≥ 1 then
        let m := (n0, n1, n2 - 1, n3, n4)
        let msw := (n0, n2 - 1, n1, n3, n4)
        ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true false true m col : ℝ) * xFull P col +
        2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw)
       else 0) +
      (if n3 ≥ 1 then
        let m := (n0, n1, n2, n3 - 1, n4)
        let msw := (n0, n3 - 1, n2, n1, n4)
        ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff false true true m col : ℝ) * xFull P col +
        2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw)
       else 0) +
      (if n4 ≥ 1 then
        let m4 := n4 - 1
        let mr1 := (n0, n1, n2, n3, m4)
        let mr2 := (n0, n3, n1, n2, m4)
        let mr3 := (n0, n2, n3, n1, m4)
        2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) *
          ((gmult mr1 : ℝ) * xFull P (vXY mr1) +
           (gmult mr2 : ℝ) * xFull P (vXY mr2) +
           (gmult mr3 : ℝ) * xFull P (vXY mr3))
       else 0) := by
  have hc0 : ∀ p : PauliStr 6, pauliCoeff P (Fin.cons 0 p) = pauliCoeff (T1 P) p / 2 := fun p => by
    linarith [pauliCoeff_T1 P p]
  have hc3 : ∀ p : PauliStr 6, pauliCoeff P (Fin.cons 3 p) = pauliCoeff (S1 P) p / 2 := fun p => by
    linarith [pauliCoeff_S1 P p]
  have hiz_raw : ∀ (a1 a2 a3 : Bool) (m : Tuple5),
      tuple5Sum m = 6 → m.2.2.2.2 % 2 = 0 →
      (∑ p : PauliStr 6, ∑ q : PauliStr 6,
        if pairTuple p q = m then
          (pairEps p q : ℝ) *
            pauliCoeff P (Fin.cons (if a1 then 3 else 0) p) *
            pauliCoeff P (Fin.cons (if a2 then 3 else 0) q) *
            pauliCoeff P (Fin.cons (if a3 then 3 else 0) (pauliXor p q))
        else 0) =
      ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff a1 a2 a3 m col : ℝ) * xFull P col := by
    intro a1 a2 a3 m hm hev
    rw [← normMoment3_IZ_eq P a1 a2 a3 hm hev, normMoment3]
    have hmp : (multinom5 m : ℝ) ≠ 0 := by
      have := multinom5_pos_of_sum6 hm; exact_mod_cast (by omega : multinom5 m ≠ 0)
    have hcancel : ((multinom5 m : ℝ) / 8) *
        (rawMoment3 (if a1 then S1 P else T1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) m /
          (multinom5 m : ℝ)) =
        (8 : ℝ)⁻¹ * rawMoment3 (if a1 then S1 P else T1 P) (if a2 then S1 P else T1 P) (if a3 then S1 P else T1 P) m := by
      field_simp [hmp]
    rw [hcancel]
    unfold rawMoment3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : pairTuple p q = m
    · rw [if_pos h, if_pos h]
      cases a1 <;> cases a2 <;> cases a3 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hc0, hc3] <;> ring
    · rw [if_neg h, if_neg h, mul_zero]
  have hcons_eq : ∀ (a b : Fin 4) (p q : PauliStr 6),
      pairTuple (Fin.cons a p) (Fin.cons b q) = (n0, n1, n2, n3, n4) ↔
        match (pairType1 a b).1 with
        | 0 => n0 ≥ 1 ∧ pairTuple p q = (n0 - 1, n1, n2, n3, n4)
        | 1 => n1 ≥ 1 ∧ pairTuple p q = (n0, n1 - 1, n2, n3, n4)
        | 2 => n2 ≥ 1 ∧ pairTuple p q = (n0, n1, n2 - 1, n3, n4)
        | 3 => n3 ≥ 1 ∧ pairTuple p q = (n0, n1, n2, n3 - 1, n4)
        | _ => n4 ≥ 1 ∧ pairTuple p q = (n0, n1, n2, n3, n4 - 1) := by
    intro a b p q
    rw [pairTuple_cons]
    rcases pairTuple p q with ⟨a0, a1, a2, a3, a4⟩
    generalize pairType1 a b = k
    fin_cases k <;> simp [Prod.mk.injEq] <;> omega
  let S : Fin 4 → Fin 4 → ℝ := fun a b =>
    ∑ p : PauliStr 6, ∑ q : PauliStr 6,
      if pairTuple (Fin.cons a p) (Fin.cons b q) = (n0, n1, n2, n3, n4) then
        (pairEps p q : ℝ) * pauliCoeff P (Fin.cons a p) *
          pauliCoeff P (Fin.cons b q) * pauliCoeff P (Fin.cons (pauli1Xor a b) (pauliXor p q))
      else 0
  have hS0 : S 0 0 =
      if n0 ≥ 1 then
        ((multinom5 (n0 - 1, n1, n2, n3, n4) : ℝ) / 8) *
          ∑ col : Fin 375, (yIZCoeff false false false (n0 - 1, n1, n2, n3, n4) col : ℝ) * xFull P col
      else 0 := by
    dsimp only [S]
    by_cases hn : n0 ≥ 1
    · rw [if_pos hn, ← hiz_raw false false false (n0 - 1, n1, n2, n3, n4) (by simp [tuple5Sum]; omega) heven]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hc := hcons_eq 0 0 p q; simp [pairType1, hn] at hc
      have h00 : pauli1Xor 0 0 = 0 := rfl
      simp [hc, h00]
    · rw [if_neg hn]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      have hc := hcons_eq 0 0 p q; simp [pairType1, hn] at hc; simp [hc]
  have hS1 : S 3 3 + (S 1 1 + S 2 2) =
      if n1 ≥ 1 then
        let m := (n0, n1 - 1, n2, n3, n4)
        ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true true false m col : ℝ) * xFull P col +
        2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult m : ℝ) * xFull P (vXX m)
      else 0 := by
    dsimp only [S]
    by_cases hn : n1 ≥ 1
    · rw [if_pos hn]
      set m := (n0, n1 - 1, n2, n3, n4)
      have hm6 : tuple5Sum m = 6 := by simp [m, tuple5Sum]; omega
      have hZ : S 3 3 = ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true true false m col : ℝ) * xFull P col := by
        dsimp only [S]
        rw [← hiz_raw true true false m hm6 heven]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hc := hcons_eq 3 3 p q; simp [pairType1, hn] at hc
        have hx : pauli1Xor 3 3 = 0 := rfl
        simp [hc, m, hx]
      have hXY : S 1 1 + S 2 2 = 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult m : ℝ) * xFull P (vXX m) := by
        dsimp only [S]
        rw [← zXX_eq_xFull P hm6 heven, zXX]
        have hgne : (gmult m : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 hm6; exact_mod_cast (by omega : gmult m ≠ 0)
        have hr := rawXX_sum_type1 P m
        simp only [m] at hr
        rw [mul_assoc, mul_div_cancel₀ _ hgne, rawXX, ← hr]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hc1 := hcons_eq 1 1 p q; have hc2 := hcons_eq 2 2 p q
        simp [pairType1, hn] at hc1 hc2
        have hx1 : pauli1Xor 1 1 = 0 := rfl; have hx2 : pauli1Xor 2 2 = 0 := rfl
        simp only [hc1, hc2, hx1, hx2]
        split_ifs <;> ring
      exact congr_arg₂ (· + ·) hZ hXY
    · rw [if_neg hn]
      have hz : ∀ a : Fin 4, pairType1 a a = 1 → S a a = 0 := fun a ha =>
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
          have hc := hcons_eq a a p q; simp [ha, hn] at hc; simp [hc]
      have h3 := hz 3 (by decide); have h1 := hz 1 (by decide); have h2 := hz 2 (by decide)
      dsimp only [S] at h3 h1 h2; rw [h3, h1, h2]; ring
  have hS2 : S 3 0 + (S 1 0 + S 2 0) =
      if n2 ≥ 1 then
        let m := (n0, n1, n2 - 1, n3, n4)
        let msw := (n0, n2 - 1, n1, n3, n4)
        ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true false true m col : ℝ) * xFull P col +
        2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw)
      else 0 := by
    dsimp only [S]
    by_cases hn : n2 ≥ 1
    · rw [if_pos hn]
      set m := (n0, n1, n2 - 1, n3, n4)
      set msw := (n0, n2 - 1, n1, n3, n4)
      have hm6 : tuple5Sum m = 6 := by simp [m, tuple5Sum]; omega
      have hmsw6 : tuple5Sum msw = 6 := by simp [msw, tuple5Sum]; omega
      have hZ : S 3 0 = ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true false true m col : ℝ) * xFull P col := by
        dsimp only [S]
        rw [← hiz_raw true false true m hm6 heven]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hc := hcons_eq 3 0 p q; simp [pairType1, hn] at hc
        have hx : pauli1Xor 3 0 = 3 := rfl
        simp [hc, m, hx]
      have hXY : S 1 0 + S 2 0 = 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw) := by
        dsimp only [S]
        rw [← zXX_eq_xFull P hmsw6 heven, zXX]
        have hgne : (gmult msw : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 hmsw6; exact_mod_cast (by omega : gmult msw ≠ 0)
        rw [mul_assoc, mul_div_cancel₀ _ hgne, rawXX, ← rawXX_sum_type2 P n0 n1 (n2 - 1) n3 n4 heven]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hc1 := hcons_eq 1 0 p q; have hc2 := hcons_eq 2 0 p q
        simp [pairType1, hn] at hc1 hc2
        have hx1 : pauli1Xor 1 0 = 1 := rfl; have hx2 : pauli1Xor 2 0 = 2 := rfl
        simp only [hc1, hc2, hx1, hx2]
        split_ifs <;> ring
      exact congr_arg₂ (· + ·) hZ hXY
    · rw [if_neg hn]
      have hz : ∀ a : Fin 4, pairType1 a 0 = 2 → S a 0 = 0 := fun a ha =>
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
          have hc := hcons_eq a 0 p q; simp [ha, hn] at hc; simp [hc]
      have h3 := hz 3 (by decide); have h1 := hz 1 (by decide); have h2 := hz 2 (by decide)
      dsimp only [S] at h3 h1 h2; rw [h3, h1, h2]; ring
  have hS3 : S 0 3 + (S 0 1 + S 0 2) =
      if n3 ≥ 1 then
        let m := (n0, n1, n2, n3 - 1, n4)
        let msw := (n0, n3 - 1, n2, n1, n4)
        ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff false true true m col : ℝ) * xFull P col +
        2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw)
      else 0 := by
    dsimp only [S]
    by_cases hn : n3 ≥ 1
    · rw [if_pos hn]
      set m := (n0, n1, n2, n3 - 1, n4)
      set msw := (n0, n3 - 1, n2, n1, n4)
      have hm6 : tuple5Sum m = 6 := by simp [m, tuple5Sum]; omega
      have hmsw6 : tuple5Sum msw = 6 := by simp [msw, tuple5Sum]; omega
      have hZ : S 0 3 = ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff false true true m col : ℝ) * xFull P col := by
        dsimp only [S]
        rw [← hiz_raw false true true m hm6 heven]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hc := hcons_eq 0 3 p q; simp [pairType1, hn] at hc
        have hx : pauli1Xor 0 3 = 3 := rfl
        simp [hc, m, hx]
      have hXY : S 0 1 + S 0 2 = 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw) := by
        dsimp only [S]
        rw [← zXX_eq_xFull P hmsw6 heven, zXX]
        have hgne : (gmult msw : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 hmsw6; exact_mod_cast (by omega : gmult msw ≠ 0)
        rw [mul_assoc, mul_div_cancel₀ _ hgne, rawXX, ← rawXX_sum_type3 P n0 n1 n2 (n3 - 1) n4 heven]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hc1 := hcons_eq 0 1 p q; have hc2 := hcons_eq 0 2 p q
        simp [pairType1, hn] at hc1 hc2
        have hx1 : pauli1Xor 0 1 = 1 := rfl; have hx2 : pauli1Xor 0 2 = 2 := rfl
        simp only [hc1, hc2, hx1, hx2]
        split_ifs <;> ring
      exact congr_arg₂ (· + ·) hZ hXY
    · rw [if_neg hn]
      have hz : ∀ b : Fin 4, pairType1 0 b = 3 → S 0 b = 0 := fun b hb =>
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
          have hc := hcons_eq 0 b p q; simp [hb, hn] at hc; simp [hc]
      have h3 := hz 3 (by decide); have h1 := hz 1 (by decide); have h2 := hz 2 (by decide)
      dsimp only [S] at h3 h1 h2; rw [h3, h1, h2]; ring
  have hS4 : (S 1 2 - S 2 1) + (S 2 3 - S 3 2) + (S 3 1 - S 1 3) =
      if n4 ≥ 1 then
        let m4 := n4 - 1
        let mr1 := (n0, n1, n2, n3, m4)
        let mr2 := (n0, n3, n1, n2, m4)
        let mr3 := (n0, n2, n3, n1, m4)
        2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) *
          ((gmult mr1 : ℝ) * xFull P (vXY mr1) +
           (gmult mr2 : ℝ) * xFull P (vXY mr2) +
           (gmult mr3 : ℝ) * xFull P (vXY mr3))
      else 0 := by
    dsimp only [S]
    by_cases hn : n4 ≥ 1
    · rw [if_pos hn]
      set m4 := n4 - 1
      have hodd : m4 % 2 = 1 := by omega
      set mr1 := (n0, n1, n2, n3, m4)
      set mr2 := (n0, n3, n1, n2, m4)
      set mr3 := (n0, n2, n3, n1, m4)
      have h1_6 : tuple5Sum mr1 = 6 := by simp [mr1, tuple5Sum]; omega
      have h2_6 : tuple5Sum mr2 = 6 := by simp [mr2, tuple5Sum]; omega
      have h3_6 : tuple5Sum mr3 = 6 := by simp [mr3, tuple5Sum]; omega
      have hgx : ∀ (mr : Tuple5), tuple5Sum mr = 6 → mr.2.2.2.2 % 2 = 1 →
          (gmult mr : ℝ) * xFull P (vXY mr) = rawXYGen P mr := fun mr h6 ho => by
        rw [← zXY_eq_xFull P h6 ho, zXY, rawXY]
        have hgne : (gmult mr : ℝ) ≠ 0 := by have := gmult_pos_of_sum6 h6; exact_mod_cast (by omega : gmult mr ≠ 0)
        exact mul_div_cancel₀ _ hgne
      rw [hgx mr1 h1_6 hodd, hgx mr2 h2_6 hodd, hgx mr3 h3_6 hodd, ← rawXY_sum_type4 P n0 n1 n2 n3 m4 hodd]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have h12 := hcons_eq 1 2 p q; have h21 := hcons_eq 2 1 p q
      have h23 := hcons_eq 2 3 p q; have h32 := hcons_eq 3 2 p q
      have h31 := hcons_eq 3 1 p q; have h13 := hcons_eq 1 3 p q
      simp [pairType1, hn] at h12 h21 h23 h32 h31 h13
      have hx12 : pauli1Xor 1 2 = 3 := rfl; have hx21 : pauli1Xor 2 1 = 3 := rfl
      have hx23 : pauli1Xor 2 3 = 1 := rfl; have hx32 : pauli1Xor 3 2 = 1 := rfl
      have hx31 : pauli1Xor 3 1 = 2 := rfl; have hx13 : pauli1Xor 1 3 = 2 := rfl
      simp only [h12, h21, h23, h32, h31, h13, hx12, hx21, hx23, hx32, hx31, hx13]
      split_ifs <;> ring
    · rw [if_neg hn]
      have hz4 : ∀ a b : Fin 4, pairType1 a b = 4 → S a b = 0 := fun a b hab =>
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
          have hc := hcons_eq a b p q; simp [hab, hn] at hc; simp [hc]
      have h12 := hz4 1 2 (by decide); have h21 := hz4 2 1 (by decide)
      have h23 := hz4 2 3 (by decide); have h32 := hz4 3 2 (by decide)
      have h31 := hz4 3 1 (by decide); have h13 := hz4 1 3 (by decide)
      dsimp only [S] at h12 h21 h23 h32 h31 h13
      rw [h12, h21, h23, h32, h31, h13]; ring
  rw [rawMoment_split0]
  have h16 : (∑ a : Fin 4, ∑ b : Fin 4, (pairEps1 a b : ℝ) * S a b) =
      S 0 0 + (S 3 3 + (S 1 1 + S 2 2)) + (S 3 0 + (S 1 0 + S 2 0)) +
      (S 0 3 + (S 0 1 + S 0 2)) + ((S 1 2 - S 2 1) + (S 2 3 - S 3 2) + (S 3 1 - S 1 3)) := by
    simp only [Fin.sum_univ_four, pairEps1]; norm_num; ring
  change (∑ a : Fin 4, ∑ b : Fin 4, (pairEps1 a b : ℝ) * S a b) = _
  rw [h16, hS0, hS1, hS2, hS3, hS4]

/-- **Master `x7_map` Theorem**:
Every one of the 56 canonical 7-qubit moments `canonMoment7 P c` equals the exact rational linear
combination `∑ col : Fin 375, x7MapCoeff c col * xFull P col`! -/
theorem canonMoment7_eq_x7Map (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (c : Fin 56) :
    canonMoment7 P c = ∑ col : Fin 375, (x7MapCoeff c col : ℝ) * xFull P col := by
  obtain ⟨hsum7, heven7, _⟩ := canonTuple7_props c
  rcases hct : canonTuple7 c with ⟨n0, n1, n2, n3, n4⟩
  rw [hct] at hsum7 heven7
  simp only [tuple5Sum] at hsum7
  simp only [] at heven7
  have hsgn4 : ∀ k : ℕ, ((if k % 2 = 1 then (-1 : ℚ) else 1 : ℚ) : ℝ) = (-1 : ℝ) ^ k := fun k => by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [if_neg (by omega), Rat.cast_one]
      obtain ⟨j, hj⟩ := Nat.even_iff.mpr h0; rw [hj, ← two_mul, pow_mul]; norm_num
    · rw [if_pos h1, Rat.cast_neg, Rat.cast_one]
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
  have hpt : ∀ (idx : Fin 375) (sc : ℝ),
      (∑ col : Fin 375, (if idx = col then sc else 0) * xFull P col) = sc * xFull P idx := fun idx sc => by
    rw [Finset.sum_eq_single idx]
    · simp
    · intro col _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold canonMoment7 normMoment
  rw [hct, rawMoment_eq_split5 P hsum7 heven7]
  -- Evaluate each of the 5 pieces of `x7MapCoeff c col` separately over `Fin 375`!
  let sgn4Q : ℚ := if (n4 / 2) % 2 = 1 then -1 else 1
  have hsgn4Q : (sgn4Q : ℝ) = (-1 : ℝ) ^ (n4 / 2) := hsgn4 (n4 / 2)
  let f0 : Fin 375 → ℝ := fun col => if n0 ≥ 1 then
      (((multinom5 (n0 - 1, n1, n2, n3, n4) : ℚ) / 8 * yIZCoeff false false false (n0 - 1, n1, n2, n3, n4) col : ℚ) : ℝ) * xFull P col
    else 0
  let f1 : Fin 375 → ℝ := fun col => if n1 ≥ 1 then
      let m := (n0, n1 - 1, n2, n3, n4)
      ((((multinom5 m : ℚ) / 8 * yIZCoeff true true false m col + (if vXX m = col then 2 * sgn4Q * (gmult m : ℚ) else 0)) : ℚ) : ℝ) * xFull P col
    else 0
  let f2 : Fin 375 → ℝ := fun col => if n2 ≥ 1 then
      let m := (n0, n1, n2 - 1, n3, n4)
      let msw := (n0, n2 - 1, n1, n3, n4)
      ((((multinom5 m : ℚ) / 8 * yIZCoeff true false true m col + (if vXX msw = col then 2 * sgn4Q * (gmult msw : ℚ) else 0)) : ℚ) : ℝ) * xFull P col
    else 0
  let f3 : Fin 375 → ℝ := fun col => if n3 ≥ 1 then
      let m := (n0, n1, n2, n3 - 1, n4)
      let msw := (n0, n3 - 1, n2, n1, n4)
      ((((multinom5 m : ℚ) / 8 * yIZCoeff false true true m col + (if vXX msw = col then 2 * sgn4Q * (gmult msw : ℚ) else 0)) : ℚ) : ℝ) * xFull P col
    else 0
  let f4 : Fin 375 → ℝ := fun col => if n4 ≥ 1 then
      let m4 := n4 - 1
      let sgn4' : ℚ := if ((m4 + 1) / 2) % 2 = 1 then -1 else 1
      let mr1 := (n0, n1, n2, n3, m4)
      let mr2 := (n0, n3, n1, n2, m4)
      let mr3 := (n0, n2, n3, n1, m4)
      (((if vXY mr1 = col then 2 * sgn4' * (gmult mr1 : ℚ) else 0) +
        (if vXY mr2 = col then 2 * sgn4' * (gmult mr2 : ℚ) else 0) +
        (if vXY mr3 = col then 2 * sgn4' * (gmult mr3 : ℚ) else 0) : ℚ) : ℝ) * xFull P col
    else 0
  have hsum_all : (∑ col : Fin 375, (x7MapCoeff c col : ℝ) * xFull P col) =
      ((∑ col : Fin 375, f0 col) + (∑ col : Fin 375, f1 col) + (∑ col : Fin 375, f2 col) +
       (∑ col : Fin 375, f3 col) + (∑ col : Fin 375, f4 col)) / (multinom5 (n0, n1, n2, n3, n4) : ℝ) := by
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun col _ => ?_
    unfold x7MapCoeff
    rw [hct]
    dsimp only [f0, f1, f2, f3, f4, sgn4Q]
    rw [Rat.cast_div, Rat.cast_natCast, div_mul_eq_mul_div]
    congr 1
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_add, add_mul, add_mul, add_mul, add_mul]
    congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1 <;> split_ifs <;> simp; split_ifs <;> simp]; split_ifs <;> simp]; split_ifs <;> simp]
  have hF0 : (∑ col : Fin 375, f0 col) = if n0 ≥ 1 then
      ((multinom5 (n0 - 1, n1, n2, n3, n4) : ℝ) / 8) *
        ∑ col : Fin 375, (yIZCoeff false false false (n0 - 1, n1, n2, n3, n4) col : ℝ) * xFull P col else 0 := by
    dsimp only [f0]; split_ifs
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by push_cast; ring
    · simp
  have hF1 : (∑ col : Fin 375, f1 col) = if n1 ≥ 1 then
      let m := (n0, n1 - 1, n2, n3, n4)
      ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true true false m col : ℝ) * xFull P col +
      2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult m : ℝ) * xFull P (vXX m) else 0 := by
    dsimp only [f1]; by_cases hn : n1 ≥ 1
    · rw [if_pos hn]; set m := (n0, n1 - 1, n2, n3, n4)
      have h1 : ∀ col : Fin 375,
          (if n1 ≥ 1 then
            ((((multinom5 m : ℚ) / 8 * yIZCoeff true true false m col +
              (if vXX m = col then 2 * sgn4Q * (gmult m : ℚ) else 0)) : ℚ) : ℝ) * xFull P col else 0) =
          ((multinom5 m : ℝ) / 8) * ((yIZCoeff true true false m col : ℝ) * xFull P col) +
          (if vXX m = col then 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult m : ℝ) else 0) * xFull P col := fun col => by
        rw [if_pos hn, Rat.cast_add, add_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc]
        refine congr_arg₂ (· + ·) rfl (congr_arg (· * xFull P col) ?_)
        by_cases hv : vXX m = col
        · rw [if_pos hv, if_pos hv, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hsgn4Q]
        · rw [if_neg hv, if_neg hv, Rat.cast_zero]
      have hcongr : (∑ col : Fin 375,
          if n1 ≥ 1 then
            (((multinom5 m : ℚ) / 8 * yIZCoeff true true false m col +
              if vXX m = col then 2 * sgn4Q * (gmult m : ℚ) else 0 : ℚ) : ℝ) * xFull P col
          else 0) =
          ∑ col : Fin 375,
            (((multinom5 m : ℝ) / 8) * ((yIZCoeff true true false m col : ℝ) * xFull P col) +
             (if vXX m = col then 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult m : ℝ) else 0) * xFull P col) :=
        Finset.sum_congr rfl fun col _ => h1 col
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, hpt]
    · rw [if_neg hn]; exact Finset.sum_eq_zero fun col _ => if_neg hn
  have hF2 : (∑ col : Fin 375, f2 col) = if n2 ≥ 1 then
      let m := (n0, n1, n2 - 1, n3, n4)
      let msw := (n0, n2 - 1, n1, n3, n4)
      ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff true false true m col : ℝ) * xFull P col +
      2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw) else 0 := by
    dsimp only [f2]; by_cases hn : n2 ≥ 1
    · rw [if_pos hn]; set m := (n0, n1, n2 - 1, n3, n4); set msw := (n0, n2 - 1, n1, n3, n4)
      have h1 : ∀ col : Fin 375,
          (if n2 ≥ 1 then
            ((((multinom5 m : ℚ) / 8 * yIZCoeff true false true m col +
              (if vXX msw = col then 2 * sgn4Q * (gmult msw : ℚ) else 0)) : ℚ) : ℝ) * xFull P col else 0) =
          ((multinom5 m : ℝ) / 8) * ((yIZCoeff true false true m col : ℝ) * xFull P col) +
          (if vXX msw = col then 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) else 0) * xFull P col := fun col => by
        rw [if_pos hn, Rat.cast_add, add_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc]
        refine congr_arg₂ (· + ·) rfl (congr_arg (· * xFull P col) ?_)
        by_cases hv : vXX msw = col
        · rw [if_pos hv, if_pos hv, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hsgn4Q]
        · rw [if_neg hv, if_neg hv, Rat.cast_zero]
      have hcongr : (∑ col : Fin 375,
          if n2 ≥ 1 then
            (((multinom5 m : ℚ) / 8 * yIZCoeff true false true m col +
              if vXX msw = col then 2 * sgn4Q * (gmult msw : ℚ) else 0 : ℚ) : ℝ) * xFull P col
          else 0) =
          ∑ col : Fin 375,
            (((multinom5 m : ℝ) / 8) * ((yIZCoeff true false true m col : ℝ) * xFull P col) +
             (if vXX msw = col then 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) else 0) * xFull P col) :=
        Finset.sum_congr rfl fun col _ => h1 col
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, hpt]
    · rw [if_neg hn]; exact Finset.sum_eq_zero fun col _ => if_neg hn
  have hF3 : (∑ col : Fin 375, f3 col) = if n3 ≥ 1 then
      let m := (n0, n1, n2, n3 - 1, n4)
      let msw := (n0, n3 - 1, n2, n1, n4)
      ((multinom5 m : ℝ) / 8) * ∑ col : Fin 375, (yIZCoeff false true true m col : ℝ) * xFull P col +
      2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) * xFull P (vXX msw) else 0 := by
    dsimp only [f3]; by_cases hn : n3 ≥ 1
    · rw [if_pos hn]; set m := (n0, n1, n2, n3 - 1, n4); set msw := (n0, n3 - 1, n2, n1, n4)
      have h1 : ∀ col : Fin 375,
          (if n3 ≥ 1 then
            ((((multinom5 m : ℚ) / 8 * yIZCoeff false true true m col +
              (if vXX msw = col then 2 * sgn4Q * (gmult msw : ℚ) else 0)) : ℚ) : ℝ) * xFull P col else 0) =
          ((multinom5 m : ℝ) / 8) * ((yIZCoeff false true true m col : ℝ) * xFull P col) +
          (if vXX msw = col then 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) else 0) * xFull P col := fun col => by
        rw [if_pos hn, Rat.cast_add, add_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_assoc]
        refine congr_arg₂ (· + ·) rfl (congr_arg (· * xFull P col) ?_)
        by_cases hv : vXX msw = col
        · rw [if_pos hv, if_pos hv, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hsgn4Q]
        · rw [if_neg hv, if_neg hv, Rat.cast_zero]
      have hcongr : (∑ col : Fin 375,
          if n3 ≥ 1 then
            (((multinom5 m : ℚ) / 8 * yIZCoeff false true true m col +
              if vXX msw = col then 2 * sgn4Q * (gmult msw : ℚ) else 0 : ℚ) : ℝ) * xFull P col
          else 0) =
          ∑ col : Fin 375,
            (((multinom5 m : ℝ) / 8) * ((yIZCoeff false true true m col : ℝ) * xFull P col) +
             (if vXX msw = col then 2 * ((-1 : ℝ) ^ (n4 / 2)) * (gmult msw : ℝ) else 0) * xFull P col) :=
        Finset.sum_congr rfl fun col _ => h1 col
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, hpt]
    · rw [if_neg hn]; exact Finset.sum_eq_zero fun col _ => if_neg hn
  have hF4 : (∑ col : Fin 375, f4 col) = if n4 ≥ 1 then
      let m4 := n4 - 1
      let mr1 := (n0, n1, n2, n3, m4); let mr2 := (n0, n3, n1, n2, m4); let mr3 := (n0, n2, n3, n1, m4)
      2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) *
        ((gmult mr1 : ℝ) * xFull P (vXY mr1) + (gmult mr2 : ℝ) * xFull P (vXY mr2) + (gmult mr3 : ℝ) * xFull P (vXY mr3)) else 0 := by
    dsimp only [f4]; by_cases hn : n4 ≥ 1
    · rw [if_pos hn]; set m4 := n4 - 1
      set mr1 := (n0, n1, n2, n3, m4); set mr2 := (n0, n3, n1, n2, m4); set mr3 := (n0, n2, n3, n1, m4)
      have hite : ∀ (mr : Tuple5) (col : Fin 375),
          ((if vXY mr = col then 2 * (if ((m4 + 1) / 2) % 2 = 1 then (-1 : ℚ) else 1) * (gmult mr : ℚ) else 0 : ℚ) : ℝ) =
          if vXY mr = col then 2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) * (gmult mr : ℝ) else 0 := fun mr col => by
        by_cases hv : vXY mr = col
        · rw [if_pos hv, if_pos hv, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hsgn4]
        · rw [if_neg hv, if_neg hv, Rat.cast_zero]
      have h1 : ∀ col : Fin 375,
          (if n4 ≥ 1 then
            (((if vXY mr1 = col then 2 * (if ((m4 + 1) / 2) % 2 = 1 then (-1 : ℚ) else 1) * (gmult mr1 : ℚ) else 0) +
              (if vXY mr2 = col then 2 * (if ((m4 + 1) / 2) % 2 = 1 then (-1 : ℚ) else 1) * (gmult mr2 : ℚ) else 0) +
              (if vXY mr3 = col then 2 * (if ((m4 + 1) / 2) % 2 = 1 then (-1 : ℚ) else 1) * (gmult mr3 : ℚ) else 0) : ℚ) : ℝ) * xFull P col else 0) =
          (if vXY mr1 = col then 2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) * (gmult mr1 : ℝ) else 0) * xFull P col +
          (if vXY mr2 = col then 2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) * (gmult mr2 : ℝ) else 0) * xFull P col +
          (if vXY mr3 = col then 2 * ((-1 : ℝ) ^ ((m4 + 1) / 2)) * (gmult mr3 : ℝ) else 0) * xFull P col := fun col => by
        rw [if_pos hn, Rat.cast_add, Rat.cast_add, add_mul, add_mul, hite, hite, hite]
      rw [Finset.sum_congr rfl fun col _ => h1 col, Finset.sum_add_distrib, Finset.sum_add_distrib, hpt, hpt, hpt]; ring
    · rw [if_neg hn]; exact Finset.sum_eq_zero fun col _ => if_neg hn
  rw [hsum_all, hF0, hF1, hF2, hF3, hF4]

/-! ### Part 2: Exact `xT1_map` and `xT_rest_map` (Reusing `TerwilligerKernel.lean`!) -/

def xT1MapCoeff (m : Fin 39) (col : Fin 375) : ℚ :=
  yIZCoeff false false false (s3Tuple6 m) col

def xTrestMapCoeff (m : Fin 39) (col : Fin 375) : ℚ :=
  let (m0, m1, m2, m3, m4) := s3Tuple6 m
  let c7 := toC7 (m0 + 1, m1, m2, m3, m4)
  (56 / 6 : ℚ) * x7MapCoeff c7 col - (1 / 6 : ℚ) * xT1MapCoeff m col

lemma s3List6_even (m : Fin 39) : (s3Tuple6 m).2.2.2.2 % 2 = 0 := by
  fin_cases m <;> decide

theorem normMoment_T1_eq_xT1Map (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (m : Fin 39) :
    normMoment (T1 P) (s3Tuple6 m) = ∑ col : Fin 375, (xT1MapCoeff m col : ℝ) * xFull P col := by
  rw [← normMoment3_self_eq_normMoment]
  exact normMoment3_IZ_eq P false false false (s3List6_sum6 m) (s3List6_even m)

private lemma sum_rawMoment_scaledPartialTrace_gen {n : ℕ}
    (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (m : Tuple5) :
    ∑ j : Fin (n + 1), rawMoment (scaledPartialTrace j P) m =
      8 * ((m.1 + 1 : ℕ) : ℝ) * rawMoment P (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2) := by
  rw [mul_assoc, ← sum_rawMoment_insertNth_zero P m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rawMoment pairOrbit
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [pauliCoeff_scaledPartialTrace, pauliCoeff_scaledPartialTrace, pauliCoeff_scaledPartialTrace]
  ring

theorem avg_normMoment_Trest_eq_xTrestMap (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (m : Fin 39) :
    (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m) =
      ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col := by
  have hsum6 := s3List6_sum6 m
  have hev6 := s3List6_even m
  rcases hm : s3Tuple6 m with ⟨m0, m1, m2, m3, m4⟩
  rw [hm] at hsum6 hev6
  have hraw := sum_rawMoment_scaledPartialTrace_gen P (m0, m1, m2, m3, m4)
  dsimp only at hraw
  have hrat := multinom5_six_to_seven hsum6
  have hmn6 : (multinom5 (m0, m1, m2, m3, m4) : ℝ) ≠ 0 := by
    have := multinom5_pos_of_sum6 hsum6; exact_mod_cast (by omega : multinom5 (m0, m1, m2, m3, m4) ≠ 0)
  have hmn7 : (multinom5 (m0 + 1, m1, m2, m3, m4) : ℝ) ≠ 0 := by
    have h6 := multinom5_pos_of_sum6 hsum6
    have h7 : 0 < (m0 + 1) * multinom5 (m0 + 1, m1, m2, m3, m4) := by rw [← hrat]; omega
    exact_mod_cast (ne_of_gt (Nat.pos_of_mul_pos_left h7))
  have hsum7 : ∑ j : Fin 7, normMoment (scaledPartialTrace j P) (m0, m1, m2, m3, m4) =
      56 * canonMoment7 P (toC7 (m0 + 1, m1, m2, m3, m4)) := by
    have hsum7' : tuple5Sum (m0 + 1, m1, m2, m3, m4) = 7 := by
      unfold tuple5Sum at hsum6 ⊢; dsimp only at hsum6 ⊢; omega
    have hcan : canonMoment7 P (toC7 (m0 + 1, m1, m2, m3, m4)) = normMoment P (m0 + 1, m1, m2, m3, m4) :=
      (normMoment_eq_canonMoment7 P hsum7' hev6).symm
    rw [hcan]; unfold normMoment
    rw [← Finset.sum_div, hraw]
    have hratR : (7 : ℝ) * (multinom5 (m0, m1, m2, m3, m4) : ℝ) =
        ((m0 + 1 : ℕ) : ℝ) * (multinom5 (m0 + 1, m1, m2, m3, m4) : ℝ) := by exact_mod_cast hrat
    field_simp [hmn6, hmn7]
    linear_combination -8 * rawMoment P (m0 + 1, m1, m2, m3, m4) * hratR
  rw [Fin.sum_univ_succ, ← T1_eq_scaledPartialTrace] at hsum7
  have hsub : (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (m0, m1, m2, m3, m4) =
      (56 / 6 : ℝ) * canonMoment7 P (toC7 (m0 + 1, m1, m2, m3, m4)) -
      (1 / 6 : ℝ) * normMoment (T1 P) (m0, m1, m2, m3, m4) := by linarith only [hsum7]
  rw [hsub]
  have hT1 : normMoment (T1 P) (m0, m1, m2, m3, m4) = ∑ col : Fin 375, (xT1MapCoeff m col : ℝ) * xFull P col := by
    rw [← hm]; exact normMoment_T1_eq_xT1Map P m
  rw [canonMoment7_eq_x7Map, hT1]
  have hterm : ∀ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col =
      (56 / 6 : ℝ) * ((x7MapCoeff (toC7 (m0 + 1, m1, m2, m3, m4)) col : ℝ) * xFull P col) -
      (1 / 6 : ℝ) * ((xT1MapCoeff m col : ℝ) * xFull P col) := fun col => by
    unfold xTrestMapCoeff; rw [hm]; push_cast; ring
  rw [Finset.sum_congr rfl fun col _ => hterm col, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end OqpA49
