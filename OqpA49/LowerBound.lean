import OqpA49.PauliAlgebra

/-!
# Exact Lower Bound: Rains's `((7, 24, 2))_2` Pure Quantum Code

Constructs Rains's (1999) explicit 22-term pure `((7, 24, 2))_2` projector `rainsProjector7_24`
and verifies `P = Pᴴ = P²`, `Tr(P) = 24`, and `P E P = 0` for all 21 weight-1 Pauli operators
using exact Gaussian-integer (`ℤ[i]`) Pauli-string algebra reflection verified purely inside
Lean's kernel (`decide`, zero `native_decide`, zero floats).
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### Proof-free single-qubit Pauli tag & Gaussian-integer arithmetic -/

/-- Proof-free single-qubit Pauli label for fast kernel reduction. -/
inductive P1 where
  | I | X | Y | Z
  deriving DecidableEq

def P1.toFin4 : P1 → Fin 4
  | .I => 0
  | .X => 1
  | .Y => 2
  | .Z => 3

def P1.toNat : P1 → ℕ
  | .I => 0
  | .X => 1
  | .Y => 2
  | .Z => 3

def P1.xor : P1 → P1 → P1
  | .I, b => b
  | a, .I => a
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- Gaussian integer `(re, im)` representing `re + im * i ∈ ℂ`. -/
abbrev GaussInt := ℤ × ℤ

def gAdd (a b : GaussInt) : GaussInt := (a.1 + b.1, a.2 + b.2)
def gMul (a b : GaussInt) : GaussInt := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gScale (s : ℤ) (a : GaussInt) : GaussInt := (s * a.1, s * a.2)

def gToC (a : GaussInt) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

lemma gToC_zero : gToC (0, 0) = 0 := by simp [gToC]
lemma gToC_one : gToC (1, 0) = 1 := by simp [gToC]

lemma gToC_add (a b : GaussInt) : gToC (gAdd a b) = gToC a + gToC b := by
  simp only [gToC, gAdd, Int.cast_add]; ring

lemma gToC_mul (a b : GaussInt) : gToC (gMul a b) = gToC a * gToC b := by
  simp only [gToC, gMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  ring_nf; simp [Complex.I_sq]; ring

lemma gToC_scale (s : ℤ) (a : GaussInt) : gToC (gScale s a) = (s : ℂ) * gToC a := by
  simp only [gToC, gScale, Int.cast_mul]; ring

def P1.phaseG : P1 → P1 → GaussInt
  | .X, .Y => (0, 1)
  | .Y, .Z => (0, 1)
  | .Z, .X => (0, 1)
  | .Y, .X => (0, -1)
  | .Z, .Y => (0, -1)
  | .X, .Z => (0, -1)
  | _,  _  => (1, 0)

lemma P1.toFin4_xor (a b : P1) : (a.xor b).toFin4 = pauli1Xor a.toFin4 b.toFin4 := by
  cases a <;> cases b <;> rfl

lemma P1.gToC_phaseG (a b : P1) : gToC (a.phaseG b) = pauli1Phase a.toFin4 b.toFin4 := by
  cases a <;> cases b <;> simp [P1.phaseG, P1.toFin4, pauli1Phase, gToC]

/-- Compact proof-free representation of a 7-qubit Pauli string. -/
@[ext]
structure P7Key where
  p0 : P1
  p1 : P1
  p2 : P1
  p3 : P1
  p4 : P1
  p5 : P1
  p6 : P1
  deriving DecidableEq

def P7Key.toCode (k : P7Key) : ℕ :=
  (((((k.p0.toNat * 4 + k.p1.toNat) * 4 + k.p2.toNat) * 4 + k.p3.toNat) * 4 + k.p4.toNat) * 4 +
    k.p5.toNat) * 4 + k.p6.toNat

def P7Key.toStr (k : P7Key) : PauliStr 7
  | ⟨0, _⟩ => k.p0.toFin4
  | ⟨1, _⟩ => k.p1.toFin4
  | ⟨2, _⟩ => k.p2.toFin4
  | ⟨3, _⟩ => k.p3.toFin4
  | ⟨4, _⟩ => k.p4.toFin4
  | ⟨5, _⟩ => k.p5.toFin4
  | ⟨6, _⟩ => k.p6.toFin4

def P7Key.xor (a b : P7Key) : P7Key :=
  ⟨a.p0.xor b.p0, a.p1.xor b.p1, a.p2.xor b.p2, a.p3.xor b.p3,
   a.p4.xor b.p4, a.p5.xor b.p5, a.p6.xor b.p6⟩

def P7Key.phaseG (a b : P7Key) : GaussInt :=
  gMul (gMul (gMul (gMul (gMul (gMul
    (a.p0.phaseG b.p0)
    (a.p1.phaseG b.p1))
    (a.p2.phaseG b.p2))
    (a.p3.phaseG b.p3))
    (a.p4.phaseG b.p4))
    (a.p5.phaseG b.p5))
    (a.p6.phaseG b.p6)

lemma P7Key.toStr_xor (a b : P7Key) : (a.xor b).toStr = pauliXor a.toStr b.toStr := by
  funext q
  fin_cases q <;> exact P1.toFin4_xor _ _

lemma P7Key.gToC_phaseG (a b : P7Key) : gToC (a.phaseG b) = pauliPhase a.toStr b.toStr := by
  simp only [P7Key.phaseG, gToC_mul, P1.gToC_phaseG, pauliPhase, Fin.prod_univ_seven, P7Key.toStr]

lemma P7Key.pauliMat_mul (a b : P7Key) :
    pauliMat a.toStr * pauliMat b.toStr = gToC (a.phaseG b) • pauliMat (a.xor b).toStr := by
  rw [OqpA49.pauliMat_mul, P7Key.gToC_phaseG, P7Key.toStr_xor]

/-- Sparse element of the 7-qubit Pauli algebra over `ℤ[i]`. -/
abbrev PauliAlg7 := List (P7Key × GaussInt)

def evalAlg7 : PauliAlg7 → Matrix (QubitIdx 7) (QubitIdx 7) ℂ
  | [] => 0
  | (k, c) :: rest => gToC c • pauliMat k.toStr + evalAlg7 rest

/-- Insert `(k, c)` into a code-sorted sparse list, combining duplicate keys and dropping zeros. -/
def insertTerm7 (k : P7Key) (c : GaussInt) : PauliAlg7 → PauliAlg7
  | [] => if c == (0, 0) then [] else [(k, c)]
  | (k', c') :: rest =>
      if k == k' then
        let s := gAdd c c'
        if s == (0, 0) then rest else (k', s) :: rest
      else if k.toCode < k'.toCode then
        if c == (0, 0) then (k', c') :: rest else (k, c) :: (k', c') :: rest
      else
        (k', c') :: insertTerm7 k c rest

lemma evalAlg7_insertTerm7 (k : P7Key) (c : GaussInt) (l : PauliAlg7) :
    evalAlg7 (insertTerm7 k c l) = gToC c • pauliMat k.toStr + evalAlg7 l := by
  induction l with
  | nil =>
      simp only [insertTerm7]
      split_ifs with hc
      · have h0 : c = (0, 0) := beq_iff_eq.mp hc
        subst h0; simp [evalAlg7, gToC_zero]
      · simp [evalAlg7]
  | cons hd tl ih =>
      rcases hd with ⟨k', c'⟩
      simp only [insertTerm7]
      split_ifs with hk hs hlt hc
      · have hkeq : k = k' := beq_iff_eq.mp hk
        have hseq : gAdd c c' = (0, 0) := beq_iff_eq.mp hs
        subst hkeq
        have hsum : gToC c + gToC c' = 0 := by rw [← gToC_add, hseq, gToC_zero]
        simp only [evalAlg7, ← add_assoc, ← add_smul, hsum, zero_smul, zero_add]
      · have hkeq : k = k' := beq_iff_eq.mp hk
        subst hkeq
        simp only [evalAlg7, gToC_add, add_smul, add_assoc]
      · have h0 : c = (0, 0) := beq_iff_eq.mp hc
        subst h0; simp [evalAlg7, gToC_zero]
      · simp [evalAlg7]
      · simp only [evalAlg7, ih]
        abel

/-- Structurally recursive merge of two sparse Pauli algebra lists. -/
def mergeAlg7 : PauliAlg7 → PauliAlg7 → PauliAlg7
  | [], b => b
  | (k, c) :: t, b => insertTerm7 k c (mergeAlg7 t b)

lemma evalAlg7_mergeAlg7 (a b : PauliAlg7) :
    evalAlg7 (mergeAlg7 a b) = evalAlg7 a + evalAlg7 b := by
  induction a with
  | nil => simp [mergeAlg7, evalAlg7]
  | cons hd tl ih =>
      rcases hd with ⟨k, c⟩
      simp only [mergeAlg7, evalAlg7_insertTerm7, ih, evalAlg7, add_assoc]

def mulTermAlg7 (k : P7Key) (c : GaussInt) : PauliAlg7 → PauliAlg7
  | [] => []
  | (kb, cb) :: rest =>
      insertTerm7 (k.xor kb) (gMul (gMul c cb) (k.phaseG kb)) (mulTermAlg7 k c rest)

lemma evalAlg7_mulTermAlg7 (k : P7Key) (c : GaussInt) (b : PauliAlg7) :
    evalAlg7 (mulTermAlg7 k c b) = (gToC c • pauliMat k.toStr) * evalAlg7 b := by
  induction b with
  | nil => simp [mulTermAlg7, evalAlg7]
  | cons hd tl ih =>
      rcases hd with ⟨kb, cb⟩
      simp only [mulTermAlg7, evalAlg7_insertTerm7, ih, evalAlg7]
      rw [mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, P7Key.pauliMat_mul,
        smul_smul, smul_smul, gToC_mul, gToC_mul]
      congr 2; ring

def mulAlg7 : PauliAlg7 → PauliAlg7 → PauliAlg7
  | [], _ => []
  | (ka, ca) :: rest, b => mergeAlg7 (mulTermAlg7 ka ca b) (mulAlg7 rest b)

lemma evalAlg7_mulAlg7 (a b : PauliAlg7) :
    evalAlg7 (mulAlg7 a b) = evalAlg7 a * evalAlg7 b := by
  induction a with
  | nil => simp [mulAlg7, evalAlg7]
  | cons hd tl ih =>
      rcases hd with ⟨ka, ca⟩
      simp only [mulAlg7, evalAlg7_mergeAlg7, evalAlg7_mulTermAlg7, ih, evalAlg7, add_mul]

def scaleAlg7 (s : ℤ) (a : PauliAlg7) : PauliAlg7 :=
  a.map fun (k, c) => (k, gScale s c)

lemma evalAlg7_scaleAlg7 (s : ℤ) (a : PauliAlg7) :
    evalAlg7 (scaleAlg7 s a) = (s : ℂ) • evalAlg7 a := by
  induction a with
  | nil => simp [scaleAlg7, evalAlg7]
  | cons hd tl ih =>
      rcases hd with ⟨k, c⟩
      simp only [scaleAlg7, List.map_cons, evalAlg7, gToC_scale, smul_add, smul_smul]
      rw [← ih]
      rfl

lemma evalAlg7_hermitian {a : PauliAlg7} (hreal : ∀ x ∈ a, x.2.2 = 0) :
    (evalAlg7 a).IsHermitian := by
  induction a with
  | nil =>
      simp only [evalAlg7]
      exact Matrix.isHermitian_zero
  | cons hd tl ih =>
      rcases hd with ⟨k, re, im⟩
      have him : im = 0 := hreal (k, re, im) (List.mem_cons_self ..)
      have htl : (evalAlg7 tl).IsHermitian := ih fun x hx => hreal x (List.mem_cons_of_mem _ hx)
      subst him
      simp only [evalAlg7, gToC, Int.cast_zero, zero_mul, add_zero]
      have hterm : ((re : ℂ) • pauliMat k.toStr).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (pauliMat_hermitian k.toStr).eq]
        simp
      exact hterm.add htl

/-! ### Rains's explicit 22-term `((7, 24, 2))_2` projector -/

def mkKey7 (a0 a1 a2 a3 a4 a5 a6 : P1) : P7Key := ⟨a0, a1, a2, a3, a4, a5, a6⟩

/-- `16 * P_7` for Rains's (1999) Theorem 4 / Lemma 5 pure `((7, 24, 2))_2` code. -/
def rains16 : PauliAlg7 :=
  [ (mkKey7 .I .I .I .I .I .I .I, ( 3, 0)),
    (mkKey7 .I .X .Z .Z .X .I .I, ( 1, 0)),
    (mkKey7 .I .Y .X .X .Y .I .I, (-1, 0)),
    (mkKey7 .I .Z .Y .Y .Z .I .I, ( 1, 0)),
    (mkKey7 .X .I .X .Z .Z .X .X, ( 1, 0)),
    (mkKey7 .X .X .Y .I .Y .X .X, (-1, 0)),
    (mkKey7 .X .Y .I .Y .X .X .X, (-1, 0)),
    (mkKey7 .X .Y .Y .X .Z .X .X, ( 2, 0)),
    (mkKey7 .X .Z .X .Y .Y .X .X, ( 2, 0)),
    (mkKey7 .X .Z .Z .X .I .X .X, ( 1, 0)),
    (mkKey7 .Y .I .Y .X .X .Y .Y, ( 1, 0)),
    (mkKey7 .Y .X .X .Y .I .Y .Y, ( 1, 0)),
    (mkKey7 .Y .X .Z .X .Y .Y .Y, (-2, 0)),
    (mkKey7 .Y .Y .X .Z .X .Y .Y, (-2, 0)),
    (mkKey7 .Y .Y .Z .I .Z .Y .Y, (-1, 0)),
    (mkKey7 .Y .Z .I .Z .Y .Y .Y, (-1, 0)),
    (mkKey7 .Z .I .Z .Y .Y .Z .Z, ( 1, 0)),
    (mkKey7 .Z .X .I .X .Z .Z .Z, ( 1, 0)),
    (mkKey7 .Z .X .Y .Y .X .Z .Z, ( 2, 0)),
    (mkKey7 .Z .Y .Y .Z .I .Z .Z, ( 1, 0)),
    (mkKey7 .Z .Z .X .I .X .Z .Z, ( 1, 0)),
    (mkKey7 .Z .Z .Z .Z .Z .Z .Z, (-2, 0)) ]

def fin3ToP1 : Fin 3 → P1
  | ⟨0, _⟩ => .X
  | ⟨1, _⟩ => .Y
  | ⟨2, _⟩ => .Z

/-- Weight-1 key placing `X/Y/Z` at qubit `j` and `I` elsewhere. -/
def weight1Key7 (j : Fin 7) (p : Fin 3) : P7Key :=
  let v := fin3ToP1 p
  match j.1 with
  | 0 => mkKey7 v .I .I .I .I .I .I
  | 1 => mkKey7 .I v .I .I .I .I .I
  | 2 => mkKey7 .I .I v .I .I .I .I
  | 3 => mkKey7 .I .I .I v .I .I .I
  | 4 => mkKey7 .I .I .I .I v .I .I
  | 5 => mkKey7 .I .I .I .I .I v .I
  | _ => mkKey7 .I .I .I .I .I .I v

lemma weight1Key7_toStr (j : Fin 7) (p : Fin 3) :
    (weight1Key7 j p).toStr = weight1Pauli j p := by
  funext q
  fin_cases j <;> fin_cases p <;> fin_cases q <;> rfl

set_option maxRecDepth 4096 in
private lemma rains16_sq_eq : mulAlg7 rains16 rains16 = scaleAlg7 16 rains16 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma rains16_kl_zero (j : Fin 7) (p : Fin 3) :
    mulAlg7 rains16 (mulTermAlg7 (weight1Key7 j p) (1, 0) rains16) = [] := by
  fin_cases j <;> fin_cases p <;> decide

private lemma rains16_real : ∀ x ∈ rains16, x.2.2 = 0 := by
  decide

/-- Rains's explicit `128 × 128` projector for the pure `((7, 24, 2))_2` quantum code. -/
noncomputable def rainsProjector7_24 : Matrix (QubitIdx 7) (QubitIdx 7) ℂ :=
  ((16 : ℂ)⁻¹) • evalAlg7 rains16

lemma P1.toFin4_eq_zero_iff (a : P1) : a.toFin4 = 0 ↔ a = .I := by
  cases a <;> decide

lemma rainsProjector7_24_isPureQuantumCode : IsPureQuantumCode 7 24 rainsProjector7_24 := by
  have h16_herm : (evalAlg7 rains16).IsHermitian := evalAlg7_hermitian rains16_real
  have h16_sq : evalAlg7 rains16 * evalAlg7 rains16 = (16 : ℂ) • evalAlg7 rains16 := by
    rw [← evalAlg7_mulAlg7, rains16_sq_eq, evalAlg7_scaleAlg7]
    norm_num
  have h16_tr : (evalAlg7 rains16).trace = 384 := by
    have hzero : (mkKey7 .I .I .I .I .I .I .I).toStr = 0 := by
      funext q; fin_cases q <;> rfl
    have hne : ∀ k : P7Key, k ≠ mkKey7 .I .I .I .I .I .I .I → k.toStr ≠ 0 := by
      intro k hk h0
      apply hk
      ext
      · exact (P1.toFin4_eq_zero_iff k.p0).mp (congr_fun h0 0)
      · exact (P1.toFin4_eq_zero_iff k.p1).mp (congr_fun h0 1)
      · exact (P1.toFin4_eq_zero_iff k.p2).mp (congr_fun h0 2)
      · exact (P1.toFin4_eq_zero_iff k.p3).mp (congr_fun h0 3)
      · exact (P1.toFin4_eq_zero_iff k.p4).mp (congr_fun h0 4)
      · exact (P1.toFin4_eq_zero_iff k.p5).mp (congr_fun h0 5)
      · exact (P1.toFin4_eq_zero_iff k.p6).mp (congr_fun h0 6)
    have hkill : ∀ k : P7Key, k ≠ mkKey7 .I .I .I .I .I .I .I →
        (if k.toStr = 0 then (2 : ℂ) ^ 7 else 0) = 0 := fun k hk => ite_eq_right_iff.mpr fun h => absurd h (hne k hk)
    simp only [rains16, evalAlg7, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero,
      pauliMat_trace, hzero, ↓reduceIte, gToC, smul_eq_mul]
    repeat rw [hkill _ (by decide)]
    norm_num
  have hP_herm : rainsProjector7_24.IsHermitian := by
    rw [rainsProjector7_24, Matrix.IsHermitian, Matrix.conjTranspose_smul, h16_herm.eq]
    simp
  have hP_idem : rainsProjector7_24 * rainsProjector7_24 = rainsProjector7_24 := by
    change (((16 : ℂ)⁻¹) • evalAlg7 rains16) * (((16 : ℂ)⁻¹) • evalAlg7 rains16) =
      ((16 : ℂ)⁻¹) • evalAlg7 rains16
    rw [Matrix.smul_mul, Matrix.mul_smul, h16_sq, smul_smul, smul_smul]
    have hc : (16 : ℂ)⁻¹ * (16 : ℂ)⁻¹ * 16 = (16 : ℂ)⁻¹ := by norm_num
    rw [hc]
  have hP_tr : rainsProjector7_24.trace = (24 : ℂ) := by
    rw [rainsProjector7_24, Matrix.trace_smul, h16_tr, smul_eq_mul]
    norm_num
  have hP_kl0 : ∀ s : PauliStr 7, pauliWeight s = 1 →
      rainsProjector7_24 * pauliMat s * rainsProjector7_24 = 0 := by
    intro s hs
    obtain ⟨j, p, rfl⟩ := exists_weight1Pauli_of_weight_one hs
    have hkey := rains16_kl_zero j p
    have heval := congr_arg evalAlg7 hkey
    simp only [evalAlg7_mulAlg7, evalAlg7_mulTermAlg7, evalAlg7, gToC_one, one_smul,
      weight1Key7_toStr] at heval
    rw [rainsProjector7_24, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      heval, smul_zero, smul_zero]
  refine ⟨⟨hP_herm, hP_idem, hP_tr, fun s hs => ⟨0, by rw [hP_kl0 s hs, zero_smul]⟩⟩, ?_⟩
  intro s hs
  calc (rainsProjector7_24 * pauliMat s).trace
      = (rainsProjector7_24 * rainsProjector7_24 * pauliMat s).trace := by rw [hP_idem]
    _ = (rainsProjector7_24 * pauliMat s * rainsProjector7_24).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = 0 := by rw [hP_kl0 s hs, Matrix.trace_zero]

/-- **Lower Bound (`K_pure ≥ 24`)**: There exists a pure `((7, 24, 2))_2` quantum code. -/
theorem pure_lower_bound : ExistsPureQuantumCode 7 24 :=
  ⟨rainsProjector7_24, rainsProjector7_24_isPureQuantumCode⟩

end OqpA49
