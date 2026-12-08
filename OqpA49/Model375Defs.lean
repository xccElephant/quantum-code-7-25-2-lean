import OqpA49.QubitSplit

/-!
# 375-Variable Box Model Definitions, Symmetries, and Provable Primal Bound

Defines from first principles the exact 375-variable moment vector `xFull P : Fin 375 → ℝ`
of an `AlignedCodeInBox bx P` quantum code, matching `verify_general_k26_independent.py` 1-to-1:
* `0..38`:   `Y_000` (39 `S_3`-canonical even-`n4` 6-qubit moments of `(Y₀, Y₀, Y₀)`),
* `39..118`: `Y_001` (80 `(12)`-symmetric even-`n4` 6-qubit moments of `(Y₀, Y₀, Y₁)`),
* `119..198`: `Y_110` (80 `(12)`-symmetric even-`n4` 6-qubit moments of `(Y₁, Y₁, Y₀)`),
* `199..237`: `Y_111` (39 `S_3`-canonical even-`n4` 6-qubit moments of `(Y₁, Y₁, Y₁)`),
* `238..244`: `A_XY` (7 bivariate weight enumerators `A_w^(XY)` for `w ∈ 0..6`),
* `245..324`: `z_XX` (80 orbit-averaged even-`n4` `{X₁, Y₁}` moments),
* `325..374`: `z_XY` (50 orbit-averaged odd-`n4` `{X₁, Y₁}` moments).

Also proves exact symmetry reductions (`normMoment3_eq_xFull`, `zXX_eq_xFull`, `zXY_eq_xFull`),
the Parseval identity `sum_pauliCoeff_sq`, and the universal bound `|xFull P col| ≤ 8000000`.
-/

namespace OqpA49

open scoped Matrix BigOperators ComplexOrder

/-! ### Part 1: Canonical 6-Qubit Tuple Lists and `Fin 375` Indexing -/

/-- The 39 `S_3`-canonical 6-qubit tuples `(n0, n1, n2, n3, n4)` (`n4` even, `n1 ≤ n2 ≤ n3`). -/
def s3List6 : List Tuple5 :=
  [ (0,0,0,6,0), (0,0,1,5,0), (0,0,2,4,0), (0,0,3,3,0), (0,1,1,4,0), (0,1,2,3,0), (0,2,2,2,0),
    (1,0,0,5,0), (1,0,1,4,0), (1,0,2,3,0), (1,1,1,3,0), (1,1,2,2,0),
    (2,0,0,4,0), (2,0,1,3,0), (2,0,2,2,0), (2,1,1,2,0),
    (3,0,0,3,0), (3,0,1,2,0), (3,1,1,1,0),
    (4,0,0,2,0), (4,0,1,1,0), (5,0,0,1,0), (6,0,0,0,0),
    (0,0,0,4,2), (0,0,1,3,2), (0,0,2,2,2), (0,1,1,2,2),
    (1,0,0,3,2), (1,0,1,2,2), (1,1,1,1,2),
    (2,0,0,2,2), (2,0,1,1,2), (3,0,0,1,2), (4,0,0,0,2),
    (0,0,0,2,4), (0,0,1,1,4), (1,0,0,1,4), (2,0,0,0,4),
    (0,0,0,0,6) ]

/-- The 80 `(2,3)`-symmetric even-`n4` 6-qubit tuples (`n2 ≤ n3`, used for `Y_001`, `Y_110`, `z_XX`). -/
def s12List6 : List Tuple5 :=
  [ (0,0,0,6,0), (0,0,1,5,0), (0,0,2,4,0), (0,0,3,3,0), (0,1,0,5,0), (0,1,1,4,0), (0,1,2,3,0),
    (0,2,0,4,0), (0,2,1,3,0), (0,2,2,2,0), (0,3,0,3,0), (0,3,1,2,0), (0,4,0,2,0), (0,4,1,1,0),
    (0,5,0,1,0), (0,6,0,0,0),
    (1,0,0,5,0), (1,0,1,4,0), (1,0,2,3,0), (1,1,0,4,0), (1,1,1,3,0), (1,1,2,2,0), (1,2,0,3,0),
    (1,2,1,2,0), (1,3,0,2,0), (1,3,1,1,0), (1,4,0,1,0), (1,5,0,0,0),
    (2,0,0,4,0), (2,0,1,3,0), (2,0,2,2,0), (2,1,0,3,0), (2,1,1,2,0), (2,2,0,2,0), (2,2,1,1,0),
    (2,3,0,1,0), (2,4,0,0,0),
    (3,0,0,3,0), (3,0,1,2,0), (3,1,0,2,0), (3,1,1,1,0), (3,2,0,1,0), (3,3,0,0,0),
    (4,0,0,2,0), (4,0,1,1,0), (4,1,0,1,0), (4,2,0,0,0), (5,0,0,1,0), (5,1,0,0,0), (6,0,0,0,0),
    (0,0,0,4,2), (0,0,1,3,2), (0,0,2,2,2), (0,1,0,3,2), (0,1,1,2,2), (0,2,0,2,2), (0,2,1,1,2),
    (0,3,0,1,2), (0,4,0,0,2),
    (1,0,0,3,2), (1,0,1,2,2), (1,1,0,2,2), (1,1,1,1,2), (1,2,0,1,2), (1,3,0,0,2),
    (2,0,0,2,2), (2,0,1,1,2), (2,1,0,1,2), (2,2,0,0,2),
    (3,0,0,1,2), (3,1,0,0,2), (4,0,0,0,2),
    (0,0,0,2,4), (0,0,1,1,4), (0,1,0,1,4), (0,2,0,0,4), (1,0,0,1,4), (1,1,0,0,4), (2,0,0,0,4),
    (0,0,0,0,6) ]

/-- The 50 `(2,3)`-symmetric odd-`n4` 6-qubit tuples (`n2 ≤ n3`, used for `z_XY`). -/
def mxyList6 : List Tuple5 :=
  [ (0,0,0,5,1), (0,0,1,4,1), (0,0,2,3,1), (0,1,0,4,1), (0,1,1,3,1), (0,1,2,2,1), (0,2,0,3,1),
    (0,2,1,2,1), (0,3,0,2,1), (0,3,1,1,1), (0,4,0,1,1), (0,5,0,0,1),
    (1,0,0,4,1), (1,0,1,3,1), (1,0,2,2,1), (1,1,0,3,1), (1,1,1,2,1), (1,2,0,2,1), (1,2,1,1,1),
    (1,3,0,1,1), (1,4,0,0,1),
    (2,0,0,3,1), (2,0,1,2,1), (2,1,0,2,1), (2,1,1,1,1), (2,2,0,1,1), (2,3,0,0,1),
    (3,0,0,2,1), (3,0,1,1,1), (3,1,0,1,1), (3,2,0,0,1),
    (4,0,0,1,1), (4,1,0,0,1), (5,0,0,0,1),
    (0,0,0,3,3), (0,0,1,2,3), (0,1,0,2,3), (0,1,1,1,3), (0,2,0,1,3), (0,3,0,0,3),
    (1,0,0,2,3), (1,0,1,1,3), (1,1,0,1,3), (1,2,0,0,3), (2,0,0,1,3), (2,1,0,0,3), (3,0,0,0,3),
    (0,0,0,1,5), (0,1,0,0,5), (1,0,0,0,5) ]

lemma s3List6_length : s3List6.length = 39 := by decide
lemma s12List6_length : s12List6.length = 80 := by decide
lemma mxyList6_length : mxyList6.length = 50 := by decide

def s3Tuple6 (i : Fin 39) : Tuple5 := s3List6[i.1]'(by rw [s3List6_length]; exact i.2)
def s12Tuple6 (i : Fin 80) : Tuple5 := s12List6[i.1]'(by rw [s12List6_length]; exact i.2)
def mxyTuple6 (i : Fin 50) : Tuple5 := mxyList6[i.1]'(by rw [mxyList6_length]; exact i.2)

/-- Orbit cardinality `gmult(n0,n1,n2,n3,n4) = multinom5 t * 3^(n1+n2+n3) * 6^n4`. -/
def gmult (t : Tuple5) : ℕ :=
  multinom5 t * 3 ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) * 6 ^ t.2.2.2.2

def sort2 (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

def toS3Idx6 (t : Tuple5) : Fin 39 :=
  match s3List6.idxOf? (canonize5 t) with
  | some i => if h : i < 39 then ⟨i, h⟩ else 0
  | none => 0

def toS12Idx6 (t : Tuple5) : Fin 80 :=
  let (s2, s3) := sort2 t.2.2.1 t.2.2.2.1
  match s12List6.idxOf? (t.1, t.2.1, s2, s3, t.2.2.2.2) with
  | some i => if h : i < 80 then ⟨i, h⟩ else 0
  | none => 0

def toMxyIdx6 (t : Tuple5) : Fin 50 :=
  let (s2, s3) := sort2 t.2.2.1 t.2.2.2.1
  match mxyList6.idxOf? (t.1, t.2.1, s2, s3, t.2.2.2.2) with
  | some i => if h : i < 50 then ⟨i, h⟩ else 0
  | none => 0

lemma s3Tuple6_toS3Idx6 {t : Tuple5} (hsum : tuple5Sum t = 6) (heven : t.2.2.2.2 % 2 = 0) :
    s3Tuple6 (toS3Idx6 t) = canonize5 t := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum
  have hfin : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 6 → a4.1 % 2 = 0 →
      s3Tuple6 (toS3Idx6 (a0.1, a1.1, a2.1, a3.1, a4.1)) = canonize5 (a0.1, a1.1, a2.1, a3.1, a4.1) := by
    decide
  exact hfin ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum heven

lemma s12Tuple6_toS12Idx6 {t : Tuple5} (hsum : tuple5Sum t = 6) (heven : t.2.2.2.2 % 2 = 0) :
    s12Tuple6 (toS12Idx6 t) = (t.1, t.2.1, (sort2 t.2.2.1 t.2.2.2.1).1, (sort2 t.2.2.1 t.2.2.2.1).2, t.2.2.2.2) := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum
  have hfin : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 6 → a4.1 % 2 = 0 →
      s12Tuple6 (toS12Idx6 (a0.1, a1.1, a2.1, a3.1, a4.1)) =
        (a0.1, a1.1, (sort2 a2.1 a3.1).1, (sort2 a2.1 a3.1).2, a4.1) := by decide
  exact hfin ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum heven

lemma mxyTuple6_toMxyIdx6 {t : Tuple5} (hsum : tuple5Sum t = 6) (hodd : t.2.2.2.2 % 2 = 1) :
    mxyTuple6 (toMxyIdx6 t) = (t.1, t.2.1, (sort2 t.2.2.1 t.2.2.2.1).1, (sort2 t.2.2.1 t.2.2.2.1).2, t.2.2.2.2) := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum
  have hfin : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 6 → a4.1 % 2 = 1 →
      mxyTuple6 (toMxyIdx6 (a0.1, a1.1, a2.1, a3.1, a4.1)) =
        (a0.1, a1.1, (sort2 a2.1 a3.1).1, (sort2 a2.1 a3.1).2, a4.1) := by decide
  exact hfin ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum hodd

/-- Map `(b1, b2, b3) : Bool × Bool × Bool` (`false = Y₀`, `true = Y₁`) and a 6-qubit even-`n4`
tuple `t` to its exact global index in `Fin 375` (matching `IndependentBoxModel.v_triple`). -/
def vTriple (b1 b2 b3 : Bool) (t : Tuple5) : Fin 375 :=
  let (n0, n1, n2, n3, n4) := t
  match b1, b2, b3 with
  | false, false, false => ⟨(toS3Idx6 t).1, by omega⟩
  | true,  true,  true  => ⟨199 + (toS3Idx6 t).1, by omega⟩
  | false, false, true  => ⟨39 + (toS12Idx6 (n0, n1, n2, n3, n4)).1, by omega⟩
  | false, true,  false => ⟨39 + (toS12Idx6 (n0, n2, n1, n3, n4)).1, by omega⟩
  | true,  false, false => ⟨39 + (toS12Idx6 (n0, n3, n1, n2, n4)).1, by omega⟩
  | true,  true,  false => ⟨119 + (toS12Idx6 (n0, n1, n2, n3, n4)).1, by omega⟩
  | true,  false, true  => ⟨119 + (toS12Idx6 (n0, n2, n1, n3, n4)).1, by omega⟩
  | false, true,  true  => ⟨119 + (toS12Idx6 (n0, n3, n1, n2, n4)).1, by omega⟩

def vAXY (w : Fin 7) : Fin 375 := ⟨238 + w.1, by omega⟩

def vXX (t : Tuple5) : Fin 375 := ⟨245 + (toS12Idx6 t).1, by omega⟩

def vXY (t : Tuple5) : Fin 375 := ⟨325 + (toMxyIdx6 t).1, by omega⟩

/-! ### Part 2: First-Principles 3-Operator Moments and `xFull P : Fin 375 → ℝ` -/

/-- Raw 3-operator 6-qubit Pauli triple sum for `(A, B, C)` at tuple `t`. -/
noncomputable def rawMoment3 {n : ℕ}
    (A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ) (t : Tuple5) : ℝ :=
  ∑ p : PauliStr n, ∑ q : PauliStr n,
    if pairTuple p q = t then
      (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q)
    else 0

/-- Normalized 3-operator moment `rawMoment3 A B C t / multinom5 t`. -/
noncomputable def normMoment3 {n : ℕ}
    (A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ) (t : Tuple5) : ℝ :=
  rawMoment3 A B C t / (multinom5 t : ℝ)

/-- Bivariate `{X₁, Y₁}` weight-`w` enumerator `A_w^(XY)`. -/
noncomputable def weightAXY (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (w : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ.filter fun s : PauliStr 6 => pauliWeight s = w),
    (pauliCoeff P (Fin.cons 1 s) ^ 2 + pauliCoeff P (Fin.cons 2 s) ^ 2)

/-- Raw `{X₁, Y₁}` even-`n4` triple sum on `n` remaining qubits. -/
noncomputable def rawXXGen {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (t : Tuple5) : ℝ :=
  ∑ p : PauliStr n, ∑ q : PauliStr n,
    if pairTuple p q = t then
      (1 / 2 : ℝ) * ((-1 : ℝ) ^ (t.2.2.2.2 / 2)) * (pairEps p q : ℝ) *
        (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 1 q) +
         pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 2 q)) *
        pauliCoeff P (Fin.cons 0 (pauliXor p q))
    else 0

/-- Raw `{X₁, Y₁}` even-`n4` triple sum `rawXX P t`. -/
noncomputable abbrev rawXX (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (t : Tuple5) : ℝ :=
  rawXXGen P t

/-- Orbit-averaged even-`n4` `{X₁, Y₁}` variable `zXX P t = rawXX P t / gmult t`. -/
noncomputable def zXX (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (t : Tuple5) : ℝ :=
  rawXX P t / (gmult t : ℝ)

/-- Raw `{X₁, Y₁}` odd-`n4` triple sum on `n` remaining qubits. -/
noncomputable def rawXYGen {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (t : Tuple5) : ℝ :=
  ∑ p : PauliStr n, ∑ q : PauliStr n,
    if pairTuple p q = t then
      (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((t.2.2.2.2 + 1) / 2)) * (pairEps p q : ℝ) *
        (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
         pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)) *
        pauliCoeff P (Fin.cons 3 (pauliXor p q))
    else 0

/-- Raw `{X₁, Y₁}` odd-`n4` triple sum `rawXY P t`. -/
noncomputable abbrev rawXY (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (t : Tuple5) : ℝ :=
  rawXYGen P t

/-- Orbit-averaged odd-`n4` `{X₁, Y₁}` variable `zXY P t = rawXY P t / gmult t`. -/
noncomputable def zXY (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (t : Tuple5) : ℝ :=
  rawXY P t / (gmult t : ℝ)

/-- The exact 375-variable primal moment vector of a 7-qubit projector `P`! -/
noncomputable def xFull (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (col : Fin 375) : ℝ :=
  if h0 : col.1 < 39 then
    normMoment3 (Y0 P) (Y0 P) (Y0 P) (s3Tuple6 ⟨col.1, h0⟩)
  else if h1 : col.1 < 119 then
    normMoment3 (Y0 P) (Y0 P) (Y1 P) (s12Tuple6 ⟨col.1 - 39, by omega⟩)
  else if h2 : col.1 < 199 then
    normMoment3 (Y1 P) (Y1 P) (Y0 P) (s12Tuple6 ⟨col.1 - 119, by omega⟩)
  else if h3 : col.1 < 238 then
    normMoment3 (Y1 P) (Y1 P) (Y1 P) (s3Tuple6 ⟨col.1 - 199, by omega⟩)
  else if h4 : col.1 < 245 then
    weightAXY P (col.1 - 238)
  else if h5 : col.1 < 325 then
    zXX P (s12Tuple6 ⟨col.1 - 245, by omega⟩)
  else
    zXY P (mxyTuple6 ⟨col.1 - 325, by omega⟩)

/-! ### Part 3: Exact Symmetry Reductions (`normMoment3`, `zXX`, `zXY`) -/

lemma rawMoment3_swap_AB {n : ℕ} (A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {n0 n1 n2 n3 n4 : ℕ} (heven : n4 % 2 = 0) :
    rawMoment3 B A C (n0, n1, n3, n2, n4) = rawMoment3 A B C (n0, n1, n2, n3, n4) := by
  unfold rawMoment3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hsw : pairTuple q p = (n0, n1, n3, n2, n4) ↔ pairTuple p q = (n0, n1, n2, n3, n4) := by
    rw [pairTuple_swap]
    rcases pairTuple p q with ⟨a0, a1, a2, a3, a4⟩
    simp only [Prod.mk.injEq]; tauto
  by_cases h : pairTuple p q = (n0, n1, n2, n3, n4)
  · have h' : pairTuple q p = (n0, n1, n3, n2, n4) := hsw.mpr h
    simp only [h, h', ↓reduceIte]
    have heps : (pairEps q p : ℝ) = (pairEps p q : ℝ) := by
      rw [pairEps_swap, h]
      have : (-1 : ℤ) ^ n4 = 1 := by
        obtain ⟨k, hk⟩ := Nat.even_iff.mpr heven
        rw [hk, ← two_mul, pow_mul]; norm_num
      simp [this]
    rw [heps, pauliXor_comm]; ring
  · have h' : pairTuple q p ≠ (n0, n1, n3, n2, n4) := fun hh => h (hsw.mp hh)
    simp [h, h']

lemma rawMoment3_swap_BC {n : ℕ} (A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {n0 n1 n2 n3 n4 : ℕ} (heven : n4 % 2 = 0) :
    rawMoment3 A C B (n0, n2, n1, n3, n4) = rawMoment3 A B C (n0, n1, n2, n3, n4) := by
  unfold rawMoment3
  refine Finset.sum_congr rfl fun p _ => ?_
  have hinv : ∀ q : PauliStr n, pauliXor p (pauliXor p q) = q := fun q => by
    rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
  symm
  refine Fintype.sum_equiv (Equiv.mk (fun q => pauliXor p q) (fun q => pauliXor p q) hinv hinv) _ _ ?_
  intro q
  simp only [Equiv.coe_fn_mk]
  have hxor : pairTuple p (pauliXor p q) = (n0, n2, n1, n3, n4) ↔ pairTuple p q = (n0, n1, n2, n3, n4) := by
    rw [pairTuple_xor]
    rcases pairTuple p q with ⟨a0, a1, a2, a3, a4⟩
    simp only [Prod.mk.injEq]; tauto
  by_cases h : pairTuple p q = (n0, n1, n2, n3, n4)
  · have h' : pairTuple p (pauliXor p q) = (n0, n2, n1, n3, n4) := hxor.mpr h
    simp only [h, h', ↓reduceIte]
    have heps : (pairEps p (pauliXor p q) : ℝ) = (pairEps p q : ℝ) := by
      rw [pairEps_xor, h]
      have : (-1 : ℤ) ^ n4 = 1 := by
        obtain ⟨k, hk⟩ := Nat.even_iff.mpr heven
        rw [hk, ← two_mul, pow_mul]; norm_num
      simp [this]
    rw [heps, hinv]; ring
  · have h' : pairTuple p (pauliXor p q) ≠ (n0, n2, n1, n3, n4) := fun hh => h (hxor.mp hh)
    simp [h, h']

lemma rawMoment3_swap_AC {n : ℕ} (A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {n0 n1 n2 n3 n4 : ℕ} (heven : n4 % 2 = 0) :
    rawMoment3 C B A (n0, n3, n2, n1, n4) = rawMoment3 A B C (n0, n1, n2, n3, n4) := by
  have h1 := rawMoment3_swap_AB B C A (n0 := n0) (n1 := n3) (n2 := n1) (n3 := n2) heven
  have h2 := rawMoment3_swap_BC B A C (n0 := n0) (n1 := n1) (n2 := n3) (n3 := n2) heven
  have h3 := rawMoment3_swap_AB A B C (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) heven
  calc rawMoment3 C B A (n0, n3, n2, n1, n4)
      = rawMoment3 B C A (n0, n3, n1, n2, n4) := h1
    _ = rawMoment3 B A C (n0, n1, n3, n2, n4) := h2
    _ = rawMoment3 A B C (n0, n1, n2, n3, n4) := h3

lemma multinom5_perm23 (n0 n1 n2 n3 n4 : ℕ) :
    multinom5 (n0, n1, n3, n2, n4) = multinom5 (n0, n1, n2, n3, n4) := by
  simp only [multinom5, tuple5Sum]
  congr 1
  · congr 1; omega
  · ring

lemma multinom5_perm12 (n0 n1 n2 n3 n4 : ℕ) :
    multinom5 (n0, n2, n1, n3, n4) = multinom5 (n0, n1, n2, n3, n4) := by
  simp only [multinom5, tuple5Sum]
  congr 1
  · congr 1; omega
  · ring

lemma multinom5_perm13 (n0 n1 n2 n3 n4 : ℕ) :
    multinom5 (n0, n3, n2, n1, n4) = multinom5 (n0, n1, n2, n3, n4) := by
  simp only [multinom5, tuple5Sum]
  congr 1
  · congr 1; omega
  · ring

lemma normMoment3_self_eq_normMoment {n : ℕ} (A : Matrix (QubitIdx n) (QubitIdx n) ℂ) (t : Tuple5) :
    normMoment3 A A A t = normMoment A t := by
  unfold normMoment3 rawMoment3 normMoment rawMoment
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Exact evaluation of `normMoment3 (Y_{b1}) (Y_{b2}) (Y_{b3}) t` via `xFull P (vTriple b1 b2 b3 t)`! -/
theorem normMoment3_Y_eq_xFull (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (b1 b2 b3 : Bool) {t : Tuple5} (hsum : tuple5Sum t = 6) (heven : t.2.2.2.2 % 2 = 0) :
    normMoment3 (if b1 then Y1 P else Y0 P) (if b2 then Y1 P else Y0 P) (if b3 then Y1 P else Y0 P) t =
      xFull P (vTriple b1 b2 b3 t) := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum
  simp only [] at heven
  have h12 : ∀ (A B : Matrix (QubitIdx 6) (QubitIdx 6) ℂ) (a1 a2 a3 : ℕ),
      n0 + a1 + a2 + a3 + n4 = 6 →
      normMoment3 A A B (n0, a1, a2, a3, n4) =
        normMoment3 A A B (s12Tuple6 (toS12Idx6 (n0, a1, a2, a3, n4))) := by
    intro A B a1 a2 a3 hs
    rw [s12Tuple6_toS12Idx6 (show tuple5Sum (n0, a1, a2, a3, n4) = 6 from hs) heven]
    unfold sort2
    split_ifs with hle
    · rfl
    · simp only [normMoment3, multinom5_perm23, rawMoment3_swap_AB A A B heven]
  cases b1 <;> cases b2 <;> cases b3
  · -- (0, 0, 0)
    simp only [Bool.false_eq_true, ↓reduceIte, vTriple, xFull, Fin.is_lt, ↓reduceDIte]
    rw [s3Tuple6_toS3Idx6 (show tuple5Sum (n0, n1, n2, n3, n4) = 6 from hsum) heven,
      normMoment3_self_eq_normMoment, normMoment3_self_eq_normMoment,
      normMoment_canonize5 _ (t := (n0, n1, n2, n3, n4)) heven]
  · -- (0, 0, 1)
    simp only [Bool.false_eq_true, ↓reduceIte, vTriple, xFull]
    have hlt : ¬ (39 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 39) := by omega
    have hlt2 : 39 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 119 := by omega
    simp only [hlt, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact h12 (Y0 P) (Y1 P) n1 n2 n3 hsum
  · -- (0, 1, 0)
    simp only [Bool.false_eq_true, ↓reduceIte, vTriple, xFull]
    have hlt : ¬ (39 + (toS12Idx6 (n0, n2, n1, n3, n4)).1 < 39) := by omega
    have hlt2 : 39 + (toS12Idx6 (n0, n2, n1, n3, n4)).1 < 119 := by omega
    simp only [hlt, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
    calc normMoment3 (Y0 P) (Y1 P) (Y0 P) (n0, n1, n2, n3, n4)
        = normMoment3 (Y0 P) (Y0 P) (Y1 P) (n0, n2, n1, n3, n4) := by
            simp only [normMoment3, multinom5_perm12, rawMoment3_swap_BC (Y0 P) (Y1 P) (Y0 P) heven]
      _ = _ := h12 (Y0 P) (Y1 P) n2 n1 n3 (by omega)
  · -- (0, 1, 1)
    simp only [Bool.false_eq_true, ↓reduceIte, vTriple, xFull]
    have h1 : ¬ (119 + (toS12Idx6 (n0, n3, n1, n2, n4)).1 < 39) := by omega
    have h2 : ¬ (119 + (toS12Idx6 (n0, n3, n1, n2, n4)).1 < 119) := by omega
    have h3 : 119 + (toS12Idx6 (n0, n3, n1, n2, n4)).1 < 199 := by omega
    simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    calc normMoment3 (Y0 P) (Y1 P) (Y1 P) (n0, n1, n2, n3, n4)
        = normMoment3 (Y1 P) (Y1 P) (Y0 P) (n0, n3, n2, n1, n4) := by
            simp only [normMoment3, multinom5_perm13, rawMoment3_swap_AC (Y0 P) (Y1 P) (Y1 P) heven]
      _ = normMoment3 (Y1 P) (Y1 P) (Y0 P) (n0, n3, n1, n2, n4) := by
            simp only [normMoment3, multinom5_perm23, rawMoment3_swap_AB (Y1 P) (Y1 P) (Y0 P) heven]
      _ = _ := h12 (Y1 P) (Y0 P) n3 n1 n2 (by omega)
  · -- (1, 0, 0)
    simp only [Bool.false_eq_true, ↓reduceIte, vTriple, xFull]
    have hlt : ¬ (39 + (toS12Idx6 (n0, n3, n1, n2, n4)).1 < 39) := by omega
    have hlt2 : 39 + (toS12Idx6 (n0, n3, n1, n2, n4)).1 < 119 := by omega
    simp only [hlt, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
    calc normMoment3 (Y1 P) (Y0 P) (Y0 P) (n0, n1, n2, n3, n4)
        = normMoment3 (Y0 P) (Y0 P) (Y1 P) (n0, n3, n2, n1, n4) := by
            simp only [normMoment3, multinom5_perm13, rawMoment3_swap_AC (Y1 P) (Y0 P) (Y0 P) heven]
      _ = normMoment3 (Y0 P) (Y0 P) (Y1 P) (n0, n3, n1, n2, n4) := by
            simp only [normMoment3, multinom5_perm23, rawMoment3_swap_AB (Y0 P) (Y0 P) (Y1 P) heven]
      _ = _ := h12 (Y0 P) (Y1 P) n3 n1 n2 (by omega)
  · -- (1, 0, 1)
    simp only [Bool.false_eq_true, ↓reduceIte, vTriple, xFull]
    have h1 : ¬ (119 + (toS12Idx6 (n0, n2, n1, n3, n4)).1 < 39) := by omega
    have h2 : ¬ (119 + (toS12Idx6 (n0, n2, n1, n3, n4)).1 < 119) := by omega
    have h3 : 119 + (toS12Idx6 (n0, n2, n1, n3, n4)).1 < 199 := by omega
    simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    calc normMoment3 (Y1 P) (Y0 P) (Y1 P) (n0, n1, n2, n3, n4)
        = normMoment3 (Y1 P) (Y1 P) (Y0 P) (n0, n2, n1, n3, n4) := by
            simp only [normMoment3, multinom5_perm12, rawMoment3_swap_BC (Y1 P) (Y0 P) (Y1 P) heven]
      _ = _ := h12 (Y1 P) (Y0 P) n2 n1 n3 (by omega)
  · -- (1, 1, 0)
    simp only [Bool.false_eq_true, ↓reduceIte, vTriple, xFull]
    have h1 : ¬ (119 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 39) := by omega
    have h2 : ¬ (119 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 119) := by omega
    have h3 : 119 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 199 := by omega
    simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact h12 (Y1 P) (Y0 P) n1 n2 n3 hsum
  · -- (1, 1, 1)
    simp only [↓reduceIte, vTriple, xFull]
    have h1 : ¬ (199 + (toS3Idx6 (n0, n1, n2, n3, n4)).1 < 39) := by omega
    have h2 : ¬ (199 + (toS3Idx6 (n0, n1, n2, n3, n4)).1 < 119) := by omega
    have h3 : ¬ (199 + (toS3Idx6 (n0, n1, n2, n3, n4)).1 < 199) := by omega
    have h4 : 199 + (toS3Idx6 (n0, n1, n2, n3, n4)).1 < 238 := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [s3Tuple6_toS3Idx6 (show tuple5Sum (n0, n1, n2, n3, n4) = 6 from hsum) heven,
      normMoment3_self_eq_normMoment, normMoment3_self_eq_normMoment,
      normMoment_canonize5 _ (t := (n0, n1, n2, n3, n4)) heven]

lemma gmult_perm23 (n0 n1 n2 n3 n4 : ℕ) :
    gmult (n0, n1, n3, n2, n4) = gmult (n0, n1, n2, n3, n4) := by
  simp only [gmult, multinom5_perm23]; ring_nf

lemma pair_sum_swap23 {n : ℕ} (f : PauliStr n → PauliStr n → ℝ)
    {n0 n1 n2 n3 n4 : ℕ}
    (hf : ∀ p q : PauliStr n, pairTuple p q = (n0, n1, n2, n3, n4) → f q p = f p q) :
    (∑ p : PauliStr n, ∑ q : PauliStr n, if pairTuple p q = (n0, n1, n3, n2, n4) then f p q else 0) =
    (∑ p : PauliStr n, ∑ q : PauliStr n, if pairTuple p q = (n0, n1, n2, n3, n4) then f p q else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hsw : pairTuple q p = (n0, n1, n3, n2, n4) ↔ pairTuple p q = (n0, n1, n2, n3, n4) := by
    rw [pairTuple_swap]; rcases pairTuple p q with ⟨a0, a1, a2, a3, a4⟩; simp only [Prod.mk.injEq]; tauto
  by_cases h : pairTuple p q = (n0, n1, n2, n3, n4)
  · have h' : pairTuple q p = (n0, n1, n3, n2, n4) := hsw.mpr h
    simp only [h, h', ↓reduceIte]; exact hf p q h
  · have h' : pairTuple q p ≠ (n0, n1, n3, n2, n4) := fun hh => h (hsw.mp hh)
    simp [h, h']

private lemma rawXXGen_swap23 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    {n0 n1 n2 n3 n4 : ℕ} (heven : n4 % 2 = 0) :
    rawXXGen P (n0, n1, n3, n2, n4) = rawXXGen P (n0, n1, n2, n3, n4) := by
  unfold rawXXGen
  refine pair_sum_swap23 (fun p q =>
    (1 / 2 : ℝ) * (-1 : ℝ) ^ (n4 / 2) * (pairEps p q : ℝ) *
      (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 1 q) +
       pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 2 q)) *
      pauliCoeff P (Fin.cons 0 (pauliXor p q))) fun p q h => ?_
  have heps : (pairEps q p : ℝ) = (pairEps p q : ℝ) := by
    rw [pairEps_swap, h]
    obtain ⟨k, hk⟩ := Nat.even_iff.mpr heven
    have : (-1 : ℤ) ^ n4 = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
    simp [this]
  rw [heps, pauliXor_comm]; ring

private lemma rawXYGen_swap23 {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ)
    {n0 n1 n2 n3 n4 : ℕ} (hodd : n4 % 2 = 1) :
    rawXYGen P (n0, n1, n3, n2, n4) = rawXYGen P (n0, n1, n2, n3, n4) := by
  unfold rawXYGen
  refine pair_sum_swap23 (fun p q =>
    (1 / 2 : ℝ) * (-1 : ℝ) ^ ((n4 + 1) / 2) * (pairEps p q : ℝ) *
      (pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
       pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)) *
      pauliCoeff P (Fin.cons 3 (pauliXor p q))) fun p q h => ?_
  have heps : (pairEps q p : ℝ) = -(pairEps p q : ℝ) := by
    rw [pairEps_swap, h]
    have h1 : (-1 : ℤ) ^ n4 = -1 := by
      have : n4 = 2 * (n4 / 2) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    simp [h1]
  rw [heps, pauliXor_comm]; ring

lemma zXX_swap23 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) {n0 n1 n2 n3 n4 : ℕ} (heven : n4 % 2 = 0) :
    zXX P (n0, n1, n3, n2, n4) = zXX P (n0, n1, n2, n3, n4) := by
  simp only [zXX, gmult_perm23, rawXX, rawXXGen_swap23 P heven]

lemma zXY_swap23 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) {n0 n1 n2 n3 n4 : ℕ} (hodd : n4 % 2 = 1) :
    zXY P (n0, n1, n3, n2, n4) = zXY P (n0, n1, n2, n3, n4) := by
  simp only [zXY, gmult_perm23, rawXY, rawXYGen_swap23 P hodd]

lemma zXX_eq_xFull (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) {t : Tuple5}
    (hsum : tuple5Sum t = 6) (heven : t.2.2.2.2 % 2 = 0) :
    zXX P t = xFull P (vXX t) := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [vXX, xFull]
  have h1 : ¬ (245 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 39) := by omega
  have h2 : ¬ (245 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 119) := by omega
  have h3 : ¬ (245 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 199) := by omega
  have h4 : ¬ (245 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 238) := by omega
  have h5 : ¬ (245 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 245) := by omega
  have h6 : 245 + (toS12Idx6 (n0, n1, n2, n3, n4)).1 < 325 := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [s12Tuple6_toS12Idx6 hsum heven]
  unfold sort2; split_ifs
  · rfl
  · exact (zXX_swap23 P heven).symm

lemma zXY_eq_xFull (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) {t : Tuple5}
    (hsum : tuple5Sum t = 6) (hodd : t.2.2.2.2 % 2 = 1) :
    zXY P t = xFull P (vXY t) := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [vXY, xFull]
  have h1 : ¬ (325 + (toMxyIdx6 (n0, n1, n2, n3, n4)).1 < 39) := by omega
  have h2 : ¬ (325 + (toMxyIdx6 (n0, n1, n2, n3, n4)).1 < 119) := by omega
  have h3 : ¬ (325 + (toMxyIdx6 (n0, n1, n2, n3, n4)).1 < 199) := by omega
  have h4 : ¬ (325 + (toMxyIdx6 (n0, n1, n2, n3, n4)).1 < 238) := by omega
  have h5 : ¬ (325 + (toMxyIdx6 (n0, n1, n2, n3, n4)).1 < 245) := by omega
  have h6 : ¬ (325 + (toMxyIdx6 (n0, n1, n2, n3, n4)).1 < 325) := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [mxyTuple6_toMxyIdx6 hsum hodd]
  unfold sort2; split_ifs
  · rfl
  · exact (zXY_swap23 P hodd).symm

/-! ### Part 4: Parseval Identity & Universal Primal Bound `|xFull P col| ≤ 8,000,000` -/

/-- Exact Parseval identity in the `n`-qubit Pauli basis:
`∑ s, pauliCoeff A s ^ 2 = 2^n * (A * A).trace.re` for any Hermitian `A`. -/
theorem sum_pauliCoeff_sq {n : ℕ} {A : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hA : A.IsHermitian) :
    ∑ s : PauliStr n, (pauliCoeff A s) ^ 2 = (2 : ℝ) ^ n * (A * A).trace.re := by
  have hexp : A = (((2 : ℝ) ^ n)⁻¹ : ℂ) • ∑ s : PauliStr n, (pauliCoeff A s : ℂ) • pauliMat s := by
    have h := pauli_expansion_hermitian hA
    have hinv : ((2 : ℂ) ^ n)⁻¹ = (((2 : ℝ) ^ n)⁻¹ : ℂ) := by push_cast; rfl
    rw [← hinv]; exact h
  have hmul : (A * A).trace = (((2 : ℝ) ^ n)⁻¹ : ℂ) * ∑ s : PauliStr n, ((pauliCoeff A s : ℂ) ^ 2) := by
    conv_lhs => rw [hexp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ s : PauliStr n,
        (((pauliCoeff A s : ℂ) • pauliMat s) * ∑ t : PauliStr n, (pauliCoeff A t : ℂ) • pauliMat t).trace =
        (2 : ℂ) ^ n * (pauliCoeff A s : ℂ) ^ 2 := by
      intro s
      rw [Matrix.smul_mul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      rw [Finset.sum_eq_single s]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliMat_trace_mul]
        simp [sq]; ring
      · intro t _ hts
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliMat_trace_mul]
        simp [hts.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, ← Finset.mul_sum]
    have h2 : (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
    rw [h2]
    have hne : (((2 : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hne]; push_cast; rfl
  have hre := congr_arg Complex.re hmul
  have hinv_re : ((((2 : ℝ) ^ n)⁻¹ : ℂ) * ∑ s : PauliStr n, ((pauliCoeff A s : ℂ) ^ 2)).re =
      ((2 : ℝ) ^ n)⁻¹ * ∑ s : PauliStr n, (pauliCoeff A s) ^ 2 := by
    have hcoe : (∑ s : PauliStr n, ((pauliCoeff A s : ℂ) ^ 2)) =
        (((∑ s : PauliStr n, (pauliCoeff A s) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcoe]
    have hinv : (((2 : ℝ) ^ n)⁻¹ : ℂ) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hinv_re] at hre
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp [ne_of_gt hpos] at hre ⊢
  linarith

private lemma abs_pairEps_eq_one {n : ℕ} (p q : PauliStr n) : |(pairEps p q : ℝ)| = 1 := by
  have he : pairEps p q = 1 ∨ pairEps p q = -1 := by
    unfold pairEps
    have hprod : ∀ (s : Finset (Fin n)), (∏ i ∈ s, pairEps1 (p i) (q i)) = 1 ∨
        (∏ i ∈ s, pairEps1 (p i) (q i)) = -1 := by
      intro s; induction s using Finset.induction_on with
      | empty => left; simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : ∀ u v : Fin 4, pairEps1 u v = 1 ∨ pairEps1 u v = -1 := by decide
          rcases h1 (p a) (q a) with h1 | h1 <;> rcases ih with ih | ih <;> simp [h1, ih]
    exact hprod Finset.univ
  rcases he with he | he <;> simp [he]

/-- Cauchy–Schwarz bound on `|rawMoment3 A B C t|` using Parseval! -/
lemma abs_rawMoment3_le {n : ℕ} {A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    {MA MB MC : ℝ}
    (hMA : (A * A).trace.re ≤ MA ^ 2) (hMA_nn : 0 ≤ MA)
    (hMB : (B * B).trace.re ≤ MB ^ 2) (hMB_nn : 0 ≤ MB)
    (hMC : (C * C).trace.re ≤ MC ^ 2) (hMC_nn : 0 ≤ MC)
    (t : Tuple5) :
    |rawMoment3 A B C t| ≤ (2 : ℝ) ^ (5 * n / 2) * (if n % 2 = 0 then 1 else 2) * MA * MB * MC := by
  -- Use elementary `2 * a * b ≤ a^2 + b^2` (no `Real.sqrt` needed!):
  -- First, `|rawMoment3 A B C t| ≤ ∑ p, |c_p(A)| * ∑ q, |c_q(B) * c_{p⊕q}(C)|`.
  have hstep1 : |rawMoment3 A B C t| ≤
      ∑ p : PauliStr n, |pauliCoeff A p| * ∑ q : PauliStr n, |pauliCoeff B q| * |pauliCoeff C (pauliXor p q)| := by
    unfold rawMoment3
    calc |∑ p : PauliStr n, ∑ q : PauliStr n,
            if pairTuple p q = t then (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q) else 0|
        ≤ ∑ p : PauliStr n, |∑ q : PauliStr n,
            if pairTuple p q = t then (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : PauliStr n, ∑ q : PauliStr n,
            |if pairTuple p q = t then (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q) else 0| :=
          Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : PauliStr n, |pauliCoeff A p| * ∑ q : PauliStr n, |pauliCoeff B q| * |pauliCoeff C (pauliXor p q)| := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs
          · rw [abs_mul, abs_mul, abs_mul, abs_pairEps_eq_one, one_mul]
            exact le_of_eq (mul_assoc |pauliCoeff A p| |pauliCoeff B q| |pauliCoeff C (pauliXor p q)|)
          · simp only [abs_zero]; positivity
  -- Inner sum: `∑ q, |c_q(B)| * |c_{p⊕q}(C)| ≤ √(2^n MB²) √(2^n MC²) = 2^n MB MC`
  have hinner : ∀ p : PauliStr n,
      ∑ q : PauliStr n, |pauliCoeff B q| * |pauliCoeff C (pauliXor p q)| ≤ (2 : ℝ) ^ n * MB * MC := by
    intro p
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PauliStr n))
      (fun q => |pauliCoeff B q|) (fun q => |pauliCoeff C (pauliXor p q)|)
    have hB2 : ∑ q : PauliStr n, |pauliCoeff B q| ^ 2 = (2 : ℝ) ^ n * (B * B).trace.re := by
      simp_rw [sq_abs]; exact sum_pauliCoeff_sq hB
    have hC2 : ∑ q : PauliStr n, |pauliCoeff C (pauliXor p q)| ^ 2 = (2 : ℝ) ^ n * (C * C).trace.re := by
      simp_rw [sq_abs]
      have hinv : ∀ q : PauliStr n, pauliXor p (pauliXor p q) = q := fun q => by
        rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
      have heq : (∑ q : PauliStr n, (pauliCoeff C (pauliXor p q)) ^ 2) = ∑ r : PauliStr n, (pauliCoeff C r) ^ 2 :=
        Fintype.sum_equiv (Equiv.mk (fun q => pauliXor p q) (fun q => pauliXor p q) hinv hinv) _ _ (fun _ => rfl)
      rw [heq]; exact sum_pauliCoeff_sq hC
    rw [hB2, hC2] at hcs
    have hle : ((∑ q : PauliStr n, |pauliCoeff B q| * |pauliCoeff C (pauliXor p q)|)) ^ 2 ≤ ((2 : ℝ) ^ n * MB * MC) ^ 2 := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hBnn : 0 ≤ (B * B).trace.re := by
        have := sum_pauliCoeff_sq hB
        have hs : 0 ≤ ∑ s : PauliStr n, (pauliCoeff B s) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hCnn : 0 ≤ (C * C).trace.re := by
        have := sum_pauliCoeff_sq hC
        have hs : 0 ≤ ∑ s : PauliStr n, (pauliCoeff C s) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have h1 : (2 : ℝ) ^ n * (B * B).trace.re ≤ (2 : ℝ) ^ n * MB ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ^ n * (C * C).trace.re ≤ (2 : ℝ) ^ n * MC ^ 2 := by nlinarith
      have h3 : ((2 : ℝ) ^ n * (B * B).trace.re) * ((2 : ℝ) ^ n * (C * C).trace.re) ≤
          ((2 : ℝ) ^ n * MB ^ 2) * ((2 : ℝ) ^ n * MC ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      calc _ ≤ ((2 : ℝ) ^ n * (B * B).trace.re) * ((2 : ℝ) ^ n * (C * C).trace.re) := hcs
        _ ≤ ((2 : ℝ) ^ n * MB ^ 2) * ((2 : ℝ) ^ n * MC ^ 2) := h3
        _ = ((2 : ℝ) ^ n * MB * MC) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (PauliStr n)))
      (fun q _ => mul_nonneg (abs_nonneg (pauliCoeff B q)) (abs_nonneg (pauliCoeff C (pauliXor p q)))),
      show (0 : ℝ) ≤ (2 : ℝ) ^ n * MB * MC by positivity]
  have houter : ∑ p : PauliStr n, |pauliCoeff A p| ≤
      (2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * (if n % 2 = 0 then 1 else 2)) * MA := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PauliStr n))
      (fun _ => (1 : ℝ)) (fun p => |pauliCoeff A p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [sum_pauliCoeff_sq hA] at hcs
    have hcard : (Fintype.card (PauliStr n) : ℝ) = (4 : ℝ) ^ n := by
      simp [PauliStr, Fintype.card_fun]
    rw [hcard] at hcs
    have h4eq : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
      calc (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n := by norm_num
        _ = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    have hpow : (4 : ℝ) ^ n * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * (if n % 2 = 0 then 1 else 2))) ^ 2 := by
      split_ifs with hev
      · have hn2 : 2 * (n / 2) = n := by omega
        rw [h4eq]
        have h2 : (2 : ℝ) ^ n = ((2 : ℝ) ^ (n / 2)) ^ 2 := by rw [← pow_mul, mul_comm, hn2]
        rw [h2]; ring_nf; exact le_rfl
      · have hn2 : n ≤ 2 * (n / 2) + 2 := by omega
        have h2le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * (n / 2) + 2) := pow_le_pow_right₀ (by norm_num) hn2
        have h2eq : (2 : ℝ) ^ (2 * (n / 2) + 2) = ((2 : ℝ) ^ (n / 2) * 2) ^ 2 := by
          rw [pow_add, mul_pow, ← pow_mul, mul_comm (n / 2) 2]
        rw [h4eq]
        have : ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 2 * (((2 : ℝ) ^ (n / 2) * 2) ^ 2) := by
          rw [← h2eq]; exact mul_le_mul_of_nonneg_left h2le (by positivity)
        calc ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ (n / 2) * 2) ^ 2 := this
          _ = ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * 2)) ^ 2 := by ring
    have hle : (∑ p : PauliStr n, |pauliCoeff A p|) ^ 2 ≤
        ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * (if n % 2 = 0 then 1 else 2)) * MA) ^ 2 := by
      calc (∑ p : PauliStr n, |pauliCoeff A p|) ^ 2
          ≤ (4 : ℝ) ^ n * ((2 : ℝ) ^ n * (A * A).trace.re) := hcs
        _ ≤ ((4 : ℝ) ^ n * (2 : ℝ) ^ n) * MA ^ 2 := by nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ n by positivity]
        _ ≤ (((2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * (if n % 2 = 0 then 1 else 2))) ^ 2) * MA ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg MA)
        _ = ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * (if n % 2 = 0 then 1 else 2)) * MA) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (PauliStr n))) (fun p _ => abs_nonneg (pauliCoeff A p)),
      show (0 : ℝ) ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * (if n % 2 = 0 then 1 else 2)) * MA by
        split_ifs <;> positivity]
  have hcomb : ∑ p : PauliStr n, |pauliCoeff A p| * ∑ q : PauliStr n, |pauliCoeff B q| * |pauliCoeff C (pauliXor p q)| ≤
      (∑ p : PauliStr n, |pauliCoeff A p|) * ((2 : ℝ) ^ n * MB * MC) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hinner p) (abs_nonneg _)
  have hpow2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ n = (2 : ℝ) ^ (5 * n / 2) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  calc |rawMoment3 A B C t|
      ≤ (∑ p : PauliStr n, |pauliCoeff A p|) * ((2 : ℝ) ^ n * MB * MC) := le_trans hstep1 hcomb
    _ ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n / 2) * (if n % 2 = 0 then 1 else 2)) * MA) * ((2 : ℝ) ^ n * MB * MC) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = (2 : ℝ) ^ (5 * n / 2) * (if n % 2 = 0 then 1 else 2) * MA * MB * MC := by
        rw [← hpow2]; ring

lemma multinom5_pos_of_sum6 {t : Tuple5} (hsum : tuple5Sum t = 6) : 1 ≤ multinom5 t := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum
  have hfin : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 6 → 1 ≤ multinom5 (a0.1, a1.1, a2.1, a3.1, a4.1) := by decide
  exact hfin ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum

lemma gmult_pos_of_sum6 {t : Tuple5} (hsum : tuple5Sum t = 6) : 1 ≤ gmult t := by
  have hm := multinom5_pos_of_sum6 hsum
  have h1 : 1 ≤ 3 ^ (t.2.1 + t.2.2.1 + t.2.2.2.1) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 6 ^ t.2.2.2.2 := Nat.one_le_pow _ _ (by norm_num)
  unfold gmult
  exact Nat.mul_pos (Nat.mul_pos hm h1) h2

lemma s3List6_sum6 (i : Fin 39) : tuple5Sum (s3Tuple6 i) = 6 := by
  fin_cases i <;> decide

lemma s12List6_sum6 (i : Fin 80) : tuple5Sum (s12Tuple6 i) = 6 := by
  fin_cases i <;> decide

lemma mxyList6_sum6 (i : Fin 50) : tuple5Sum (mxyTuple6 i) = 6 := by
  fin_cases i <;> decide

private lemma isQuantumCode_psd {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) : P.PosSemidef := by
  have hsq : Pᴴ * P = P := by rw [hP.hermitian.eq, hP.idempotent]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self P

private lemma sum_pauliCoeff_split_head {n : ℕ} (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) :
    (∑ s : PauliStr (n + 1), (pauliCoeff P s) ^ 2) =
      ∑ p : Fin 4, ∑ s : PauliStr n, (pauliCoeff P (Fin.cons p s)) ^ 2 := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.mk (fun s : PauliStr (n + 1) => (s 0, fun i => s i.succ))
    (fun ps => Fin.cons ps.1 ps.2)
    (fun s => by funext q; refine Fin.cases ?_ ?_ q <;> simp)
    (fun ps => by ext <;> simp)) _ _ (fun s => by
      have : Fin.cons (s 0) (fun i => s i.succ) = s := by funext q; refine Fin.cases ?_ ?_ q <;> simp
      simp [this])

private lemma abs_orbit_sum_le {n : ℕ} (t : Tuple5) (B : ℝ) (hB : 0 ≤ B)
    (f : PauliStr n → PauliStr n → ℝ) (hf : ∀ p q, pairTuple p q = t → |f p q| ≤ B) :
    |∑ p : PauliStr n, ∑ q : PauliStr n, if pairTuple p q = t then f p q else 0| ≤
      (gmult t : ℝ) * B := by
  have hcard : (pairOrbit n t).card ≤ gmult t := by
    by_cases hne : (pairOrbit n t).Nonempty
    · obtain ⟨⟨x0, y0⟩, hxy⟩ := hne
      have htp : pairTuple x0 y0 = t := (Finset.mem_filter.mp hxy).2
      have hc := card_pairOrbit x0 y0
      dsimp only at hc
      rw [htp] at hc
      exact le_of_eq hc
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]; exact Nat.zero_le _
  have hsum : (∑ p : PauliStr n, ∑ q : PauliStr n, if pairTuple p q = t then f p q else 0) =
      ∑ pq ∈ pairOrbit n t, f pq.1 pq.2 := by
    rw [← Fintype.sum_prod_type (fun pq : PauliStr n × PauliStr n => if pairTuple pq.1 pq.2 = t then f pq.1 pq.2 else 0),
      pairOrbit, Finset.sum_filter]
  rw [hsum]
  calc |∑ pq ∈ pairOrbit n t, f pq.1 pq.2|
      ≤ ∑ pq ∈ pairOrbit n t, |f pq.1 pq.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pq ∈ pairOrbit n t, B := Finset.sum_le_sum fun pq hpq => hf pq.1 pq.2 (Finset.mem_filter.mp hpq).2
    _ = ((pairOrbit n t).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (gmult t : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

private lemma abs_rawXXGen_le {n : ℕ} {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : ∀ s : PauliStr (n + 1), |pauliCoeff P s| ≤ 26) (t : Tuple5) :
    |rawXXGen P t| ≤ (gmult t : ℝ) * 26 ^ 3 := by
  refine abs_orbit_sum_le t ((26 : ℝ) ^ 3) (by positivity) _ fun p q _ => ?_
  have h1 := hP (Fin.cons 1 p); have h2 := hP (Fin.cons 1 q)
  have h3 := hP (Fin.cons 2 p); have h4 := hP (Fin.cons 2 q)
  have h5 := hP (Fin.cons 0 (pauliXor p q))
  have hs1 : |(-1 : ℝ) ^ (t.2.2.2.2 / 2)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, hs1, abs_pairEps_eq_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one, mul_one]
  have hmid : |pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 1 q) +
               pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 2 q)| ≤ 2 * 26 ^ 2 := by
    calc _ ≤ |pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 1 q)| +
             |pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 2 q)| := abs_add_le _ _
      _ = |pauliCoeff P (Fin.cons 1 p)| * |pauliCoeff P (Fin.cons 1 q)| +
          |pauliCoeff P (Fin.cons 2 p)| * |pauliCoeff P (Fin.cons 2 q)| := by rw [abs_mul, abs_mul]
      _ ≤ 26 * 26 + 26 * 26 := add_le_add
          (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
          (mul_le_mul h3 h4 (abs_nonneg _) (by norm_num))
      _ = 2 * 26 ^ 2 := by ring
  have hpr := mul_le_mul hmid h5 (abs_nonneg _) (by norm_num)
  linarith only [hpr]

private lemma abs_rawXYGen_le {n : ℕ} {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : ∀ s : PauliStr (n + 1), |pauliCoeff P s| ≤ 26) (t : Tuple5) :
    |rawXYGen P t| ≤ (gmult t : ℝ) * 26 ^ 3 := by
  refine abs_orbit_sum_le t ((26 : ℝ) ^ 3) (by positivity) _ fun p q _ => ?_
  have h1 := hP (Fin.cons 1 p); have h2 := hP (Fin.cons 2 q)
  have h3 := hP (Fin.cons 2 p); have h4 := hP (Fin.cons 1 q)
  have h5 := hP (Fin.cons 3 (pauliXor p q))
  have hs1 : |(-1 : ℝ) ^ ((t.2.2.2.2 + 1) / 2)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, hs1, abs_pairEps_eq_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one, mul_one]
  have hmid : |pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q) -
               pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)| ≤ 2 * 26 ^ 2 := by
    calc _ ≤ |pauliCoeff P (Fin.cons 1 p) * pauliCoeff P (Fin.cons 2 q)| +
             |pauliCoeff P (Fin.cons 2 p) * pauliCoeff P (Fin.cons 1 q)| := abs_sub _ _
      _ = |pauliCoeff P (Fin.cons 1 p)| * |pauliCoeff P (Fin.cons 2 q)| +
          |pauliCoeff P (Fin.cons 2 p)| * |pauliCoeff P (Fin.cons 1 q)| := by rw [abs_mul, abs_mul]
      _ ≤ 26 * 26 + 26 * 26 := add_le_add
          (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
          (mul_le_mul h3 h4 (abs_nonneg _) (by norm_num))
      _ = 2 * 26 ^ 2 := by ring
  have hpr := mul_le_mul hmid h5 (abs_nonneg _) (by norm_num)
  linarith only [hpr]

private lemma sq_add_26_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) :
    (1 + r) * ((1 + r) * 26) ≤ (7 : ℝ) ^ 2 := by nlinarith

private lemma sq_sub_26_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) :
    (1 - r) * ((1 - r) * 26) ≤ (7 : ℝ) ^ 2 := by nlinarith

/-- **Universal Provable Primal Bound**:
For every aligned code in a valid Phase-2 box (`3 * bx.b ≤ 3200`), every one of the 375
primal coordinates obeys `|xFull P col| ≤ 12,000,000`! -/
theorem abs_xFull_le {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hb : 3 * bx.b ≤ 3200) (col : Fin 375) :
    |xFull P col| ≤ 12000000 := by
  have hbR : (bx.b : ℝ) / 3200 ≤ 1 / 3 := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    linarith only [h1]
  have hY0_tr2 : ((Y0 P) * (Y0 P)).trace.re ≤ (7 : ℝ) ^ 2 := by
    have hr1_lo := hA.r1_lo
    have hr1_hi := hA.r1_hi
    rw [Y0_sq hA, Matrix.trace_smul, smul_eq_mul, Y0_trace hA, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact sq_add_26_le (le_trans (by positivity) hr1_lo) (le_trans hr1_hi hbR)
  have hY1_tr2 : ((Y1 P) * (Y1 P)).trace.re ≤ (7 : ℝ) ^ 2 := by
    have hr1_lo := hA.r1_lo
    have hr1_hi := hA.r1_hi
    rw [Y1_sq hA, Matrix.trace_smul, smul_eq_mul, Y1_trace hA, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact sq_sub_26_le (le_trans (by positivity) hr1_lo) (le_trans hr1_hi hbR)
  have hnm_le : ∀ (A B C : Matrix (QubitIdx 6) (QubitIdx 6) ℂ) (t : Tuple5),
      A.IsHermitian → B.IsHermitian → C.IsHermitian →
      (A * A).trace.re ≤ (7 : ℝ) ^ 2 → (B * B).trace.re ≤ (7 : ℝ) ^ 2 → (C * C).trace.re ≤ (7 : ℝ) ^ 2 →
      tuple5Sum t = 6 → |normMoment3 A B C t| ≤ 12000000 := by
    intro A B C t hAh hBh hCh hAt hBt hCt hsum
    have hraw := abs_rawMoment3_le hAh hBh hCh hAt (by norm_num) hBt (by norm_num) hCt (by norm_num) t
    have hraw' : |rawMoment3 A B C t| ≤ 12000000 := by norm_num at hraw; linarith only [hraw]
    have hm1 : (1 : ℝ) ≤ (multinom5 t : ℝ) := by exact_mod_cast multinom5_pos_of_sum6 hsum
    rw [normMoment3, abs_div, abs_of_pos (by linarith only [hm1] : (0 : ℝ) < (multinom5 t : ℝ))]
    exact (div_le_self (abs_nonneg _) hm1).trans hraw'
  have hP_psd : P.PosSemidef := isQuantumCode_psd hA.code
  have hP_coeff : ∀ s : PauliStr 7, |pauliCoeff P s| ≤ 26 := fun s => by
    have h := abs_pauliCoeff_le_trace hP_psd s
    rw [hA.code.trace_eq] at h; simpa using h
  have hP_parseval : ∑ s : PauliStr 7, (pauliCoeff P s) ^ 2 = 3328 := by
    rw [sum_pauliCoeff_sq hA.code.hermitian, hA.code.idempotent, hA.code.trace_eq]
    norm_num
  unfold xFull
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact hnm_le (Y0 P) (Y0 P) (Y0 P) _ (Y0_herm hA) (Y0_herm hA) (Y0_herm hA) hY0_tr2 hY0_tr2 hY0_tr2 (s3List6_sum6 _)
  · exact hnm_le (Y0 P) (Y0 P) (Y1 P) _ (Y0_herm hA) (Y0_herm hA) (Y1_herm hA) hY0_tr2 hY0_tr2 hY1_tr2 (s12List6_sum6 _)
  · exact hnm_le (Y1 P) (Y1 P) (Y0 P) _ (Y1_herm hA) (Y1_herm hA) (Y0_herm hA) hY1_tr2 hY1_tr2 hY0_tr2 (s12List6_sum6 _)
  · exact hnm_le (Y1 P) (Y1 P) (Y1 P) _ (Y1_herm hA) (Y1_herm hA) (Y1_herm hA) hY1_tr2 hY1_tr2 hY1_tr2 (s3List6_sum6 _)
  · have hnn : 0 ≤ weightAXY P (col.1 - 238) :=
      Finset.sum_nonneg fun s _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hle : weightAXY P (col.1 - 238) ≤ ∑ s : PauliStr 6,
        (pauliCoeff P (Fin.cons 1 s) ^ 2 + pauliCoeff P (Fin.cons 2 s) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun s _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hle2 : (∑ s : PauliStr 6, (pauliCoeff P (Fin.cons 1 s) ^ 2 + pauliCoeff P (Fin.cons 2 s) ^ 2)) ≤
        ∑ s : PauliStr 7, (pauliCoeff P s) ^ 2 := by
      rw [sum_pauliCoeff_split_head P, Finset.sum_add_distrib, Fin.sum_univ_four]
      have h0nn : 0 ≤ ∑ s : PauliStr 6, (pauliCoeff P (Fin.cons 0 s)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3nn : 0 ≤ ∑ s : PauliStr 6, (pauliCoeff P (Fin.cons 3 s)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [h0nn, h3nn]
    rw [abs_of_nonneg hnn]; linarith only [hle, hle2, hP_parseval]
  · set t := s12Tuple6 ⟨col.1 - 245, by omega⟩
    have hgpos : (0 : ℝ) < (gmult t : ℝ) := by exact_mod_cast gmult_pos_of_sum6 (s12List6_sum6 _)
    rw [zXX, abs_div, abs_of_pos hgpos, div_le_iff₀ hgpos]
    exact (abs_rawXXGen_le hP_coeff t).trans (by linarith only [hgpos])
  · set t := mxyTuple6 ⟨col.1 - 325, by omega⟩
    have hgpos : (0 : ℝ) < (gmult t : ℝ) := by exact_mod_cast gmult_pos_of_sum6 (mxyList6_sum6 _)
    rw [zXY, abs_div, abs_of_pos hgpos, div_le_iff₀ hgpos]
    exact (abs_rawXYGen_le hP_coeff t).trans (by linarith only [hgpos])

end OqpA49
