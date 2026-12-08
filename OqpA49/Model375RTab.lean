import OqpA49.Model375Maps

/-!
# `R_SW` / `R_CY` 3-Operator Trace Expansions & First 41 Active Equalities

Proves from first principles for any `AlignedCodeInBox bx P`:
* Single-qubit `R_CY` trace identity (`single_qubit_rCY_identity`) and polymorphic `n`-qubit
  3-operator expansions (`swapSum3_eq_rSW`, `cycSum3_eq_rCY`);
* Fast structurally-recursive polynomial product `polyProdQ` over `List (Fin 5)` with exact
  bridge to `S_n`-averaged `normMoment3`;
* All **14** `ortho_010_w0..6`, `ortho_011_w0..6` equalities (from `Y₀ Y₁ = 0`);
* All **4** `exact_TrT1_2`, `exact_TrT1_3`, `exact_TrTrest_2`, `exact_TrTrest_3` equalities;
* All **23** `eq7_*` equalities (`eq7_idem_w0..7`, `eq7_kl1_E1_w0..6_re`, `eq7_kl1_E2_w0..6_re`,
  and `eq7_kl2_diff_re`).
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### Part 1: Single-Qubit `R_CY` Identity -/

/-- Exact `R_CY123` table in `ℚ × ℚ` (`(re, im)`), matching `verify_general_k26_independent.py`. -/
def rCYQ (a b : Fin 5) : ℚ × ℚ :=
  match a.1, b.1 with
  | 0, 0 => (1 / 4, 0)   | 0, 1 => (1 / 4, 0)   | 0, 2 => (1 / 4, 0)   | 0, 3 => (1 / 4, 0)   | 0, 4 => (0, -1 / 4)
  | 1, 0 => (3 / 4, 0)   | 1, 1 => (-1 / 4, 0)  | 1, 2 => (-1 / 4, 0)  | 1, 3 => (3 / 4, 0)   | 1, 4 => (0, 1 / 4)
  | 2, 0 => (3 / 4, 0)   | 2, 1 => (3 / 4, 0)   | 2, 2 => (-1 / 4, 0)  | 2, 3 => (-1 / 4, 0)  | 2, 4 => (0, 1 / 4)
  | 3, 0 => (3 / 4, 0)   | 3, 1 => (-1 / 4, 0)  | 3, 2 => (3 / 4, 0)   | 3, 3 => (-1 / 4, 0)  | 3, 4 => (0, 1 / 4)
  | 4, 0 => (0, -3 / 2)  | 4, 1 => (0, 1 / 2)   | 4, 2 => (0, 1 / 2)   | 4, 3 => (0, 1 / 2)   | 4, 4 => (-1 / 2, 0)
  | _, _ => (0, 0)

def rCY4Z (a b : Fin 5) : ℤ × ℤ :=
  match a.1, b.1 with
  | 0, 0 => (1, 0)  | 0, 1 => (1, 0)  | 0, 2 => (1, 0)  | 0, 3 => (1, 0)  | 0, 4 => (0, -1)
  | 1, 0 => (3, 0)  | 1, 1 => (-1, 0) | 1, 2 => (-1, 0) | 1, 3 => (3, 0)  | 1, 4 => (0, 1)
  | 2, 0 => (3, 0)  | 2, 1 => (3, 0)  | 2, 2 => (-1, 0) | 2, 3 => (-1, 0) | 2, 4 => (0, 1)
  | 3, 0 => (3, 0)  | 3, 1 => (-1, 0) | 3, 2 => (3, 0)  | 3, 3 => (-1, 0) | 3, 4 => (0, 1)
  | 4, 0 => (0, -6) | 4, 1 => (0, 2)  | 4, 2 => (0, 2)  | 4, 3 => (0, 2)  | 4, 4 => (-2, 0)
  | _, _ => (0, 0)

lemma zPairToC_rCY4Z (a b : Fin 5) : zPairToC (rCY4Z a b) = 4 * qPairToC (rCYQ a b) := by
  fin_cases a <;> fin_cases b <;> simp [rCY4Z, rCYQ, zPairToC, qPairToC] <;> ring

def trace6Z4 (a b c d e f : Fin 4) : ℤ × ℤ :=
  let ab := pauli1Xor a b
  let abc := pauli1Xor ab c
  let abcd := pauli1Xor abc d
  let abcde := pauli1Xor abcd e
  if abcde = f then
    zPairMul (zPairMul (zPairMul (pauli1PhaseZ a b) (pauli1PhaseZ ab c))
      (pauli1PhaseZ abc d)) (pauli1PhaseZ abcd e)
  else (0, 0)

lemma zPairToC_trace6Z4 (a b c d e f : Fin 4) :
    zPairToC (trace6Z4 a b c d e f) =
      4 * ((8 : ℂ)⁻¹ * (pauli1 a * pauli1 b * pauli1 c * pauli1 d * pauli1 e * pauli1 f).trace) := by
  rw [pauli1_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    pauli1_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    pauli1_mul, Matrix.smul_mul, Matrix.smul_mul,
    pauli1_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, pauli1_trace_mul]
  unfold trace6Z4
  by_cases h : pauli1Xor (pauli1Xor (pauli1Xor (pauli1Xor a b) c) d) e = f
  · simp only [h, ↓reduceIte, zPairToC_mul, zPairToC_pauli1PhaseZ, smul_eq_mul]; ring
  · simp [h, zPairToC]

private lemma single_qubit_rCY_Z :
    ∀ (a : Fin 5) (p q : Fin 4),
      sum4Z (fun u v => (zPairMul (patCoeff a u v (pauli1Xor u v), 0)
        (trace6Z4 p u (pauli1Xor p q) (pauli1Xor u v) q v)).1) =
        (zPairMul (rCY4Z a (pairType1 p q)) (pairEps1 p q, 0)).1 ∧
      sum4Z (fun u v => (zPairMul (patCoeff a u v (pauli1Xor u v), 0)
        (trace6Z4 p u (pauli1Xor p q) (pauli1Xor u v) q v)).2) =
        (zPairMul (rCY4Z a (pairType1 p q)) (pairEps1 p q, 0)).2 := by
  decide

lemma single_qubit_rCY_identity (a : Fin 5) (p q : Fin 4) :
    ∑ u : Fin 4, ∑ v : Fin 4,
      (patCoeff a u v (pauli1Xor u v) : ℂ) *
        ((8 : ℂ)⁻¹ * (pauli1 p * pauli1 u * pauli1 (pauli1Xor p q) * pauli1 (pauli1Xor u v) * pauli1 q * pauli1 v).trace) =
      qPairToC (rCYQ a (pairType1 p q)) * (pairEps1 p q : ℂ) := by
  have hZ := single_qubit_rCY_Z a p q
  have h4eq : (4 : ℂ) * (∑ u : Fin 4, ∑ v : Fin 4,
      (patCoeff a u v (pauli1Xor u v) : ℂ) *
        ((8 : ℂ)⁻¹ * (pauli1 p * pauli1 u * pauli1 (pauli1Xor p q) * pauli1 (pauli1Xor u v) * pauli1 q * pauli1 v).trace)) =
      (4 : ℂ) * (qPairToC (rCYQ a (pairType1 p q)) * (pairEps1 p q : ℂ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ u : Fin 4,
        (4 : ℂ) * (∑ v : Fin 4, (patCoeff a u v (pauli1Xor u v) : ℂ) *
          ((8 : ℂ)⁻¹ * (pauli1 p * pauli1 u * pauli1 (pauli1Xor p q) * pauli1 (pauli1Xor u v) * pauli1 q * pauli1 v).trace)) =
        ∑ v : Fin 4, zPairToC (zPairMul (patCoeff a u v (pauli1Xor u v), 0)
          (trace6Z4 p u (pauli1Xor p q) (pauli1Xor u v) q v)) := by
      intro u; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [zPairToC_mul, zPairToC_trace6Z4]
      simp only [zPairToC, Int.cast_zero, zero_mul, add_zero]; ring
    simp_rw [hterm]
    have hsumC : ∀ (f : Fin 4 → Fin 4 → ℤ × ℤ),
        (∑ u : Fin 4, ∑ v : Fin 4, zPairToC (f u v)) =
          ((∑ u : Fin 4, ∑ v : Fin 4, (f u v).1 : ℤ) : ℂ) +
          ((∑ u : Fin 4, ∑ v : Fin 4, (f u v).2 : ℤ) : ℂ) * Complex.I := fun f => by
      simp only [zPairToC, Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_sum]
    rw [hsumC]
    simp_rw [sum4Z_eq_finset]
    rw [hZ.1, hZ.2]
    have hrhs : ((zPairMul (rCY4Z a (pairType1 p q)) (pairEps1 p q, 0)).1 : ℂ) +
        ((zPairMul (rCY4Z a (pairType1 p q)) (pairEps1 p q, 0)).2 : ℂ) * Complex.I =
        zPairToC (zPairMul (rCY4Z a (pairType1 p q)) (pairEps1 p q, 0)) := rfl
    rw [hrhs, zPairToC_mul, zPairToC_rCY4Z]
    simp only [zPairToC, Int.cast_zero, zero_mul, add_zero]; ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4eq

/-! ### Part 2: Polymorphic `n`-Qubit 3-Operator `R_SW` / `R_CY` Expansions -/

private lemma pauliMat_trace_prod4 {n : ℕ} (p u q v : PauliStr n) :
    (pauliMat p * pauliMat u * pauliMat q * pauliMat v).trace =
      ∏ s : Fin n, (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace := by
  have h1 : pauliMat p * pauliMat u * pauliMat q * pauliMat v =
      Matrix.of fun x y => ∏ s : Fin n, (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)) (x s) (y s) := by
    simp only [pauliMat_mul, Matrix.smul_mul]
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, pauliMat, Matrix.of_apply, pauliPhase,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hm : ∀ a b c d : Fin 4, ∀ i j : Bool,
        (pauli1 a * pauli1 b * pauli1 c * pauli1 d) i j =
        (pauli1Phase a b * pauli1Phase (pauli1Xor a b) c * pauli1Phase (pauli1Xor (pauli1Xor a b) c) d) *
          pauli1 (pauli1Xor (pauli1Xor (pauli1Xor a b) c) d) i j := fun a b c d i j => by
      simp only [pauli1_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hm]; simp only [pauliXor]; ring
  rw [h1, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum fun s (b : Bool) =>
    (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)) b b).symm

private lemma pauliMat_trace_prod6 {n : ℕ} (p u r w q v : PauliStr n) :
    (pauliMat p * pauliMat u * pauliMat r * pauliMat w * pauliMat q * pauliMat v).trace =
      ∏ s : Fin n, (pauli1 (p s) * pauli1 (u s) * pauli1 (r s) * pauli1 (w s) *
        pauli1 (q s) * pauli1 (v s)).trace := by
  have h1 : pauliMat p * pauliMat u * pauliMat r * pauliMat w * pauliMat q * pauliMat v =
      Matrix.of fun x y => ∏ s : Fin n,
        (pauli1 (p s) * pauli1 (u s) * pauli1 (r s) * pauli1 (w s) * pauli1 (q s) * pauli1 (v s)) (x s) (y s) := by
    simp only [pauliMat_mul, Matrix.smul_mul]
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, pauliMat, Matrix.of_apply, pauliPhase,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hm : ∀ a b c d e f : Fin 4, ∀ i j : Bool,
        (pauli1 a * pauli1 b * pauli1 c * pauli1 d * pauli1 e * pauli1 f) i j =
        (pauli1Phase a b * pauli1Phase (pauli1Xor a b) c *
         pauli1Phase (pauli1Xor (pauli1Xor a b) c) d *
         pauli1Phase (pauli1Xor (pauli1Xor (pauli1Xor a b) c) d) e *
         pauli1Phase (pauli1Xor (pauli1Xor (pauli1Xor (pauli1Xor a b) c) d) e) f) *
          pauli1 (pauli1Xor (pauli1Xor (pauli1Xor (pauli1Xor (pauli1Xor a b) c) d) e) f) i j := fun a b c d e f i j => by
      simp only [pauli1_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hm]; simp only [pauliXor]; ring
  rw [h1, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum fun s (b : Bool) =>
    (pauli1 (p s) * pauli1 (u s) * pauli1 (r s) * pauli1 (w s) * pauli1 (q s) * pauli1 (v s)) b b).symm

private lemma sum_swap4 {α β : Type*} [Fintype α] [Fintype β] (F : α → α → β → β → ℂ) :
    (∑ u, ∑ v, ∑ p, ∑ q, F u v p q) = ∑ p, ∑ q, ∑ u, ∑ v, F u v p q := by
  calc (∑ u, ∑ v, ∑ p, ∑ q, F u v p q)
      = ∑ u, ∑ p, ∑ v, ∑ q, F u v p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ u, ∑ v, ∑ q, F u v p q := Finset.sum_comm
    _ = ∑ p, ∑ u, ∑ q, ∑ v, F u v p q := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ u, ∑ v, F u v p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma prod_sum_pair4 {n : ℕ} (g : Fin n → Fin 4 → Fin 4 → ℂ) :
    (∑ u : PauliStr n, ∑ v : PauliStr n, ∏ s : Fin n, g s (u s) (v s)) =
      ∏ s : Fin n, ∑ u : Fin 4, ∑ v : Fin 4, g s u v := by
  symm
  have h1 : (∏ s : Fin n, ∑ u : Fin 4, ∑ v : Fin 4, g s u v) =
      ∏ s : Fin n, ∑ uv : Fin 4 × Fin 4, g s uv.1 uv.2 :=
    Finset.prod_congr rfl fun s _ => (Fintype.sum_prod_type (fun uv : Fin 4 × Fin 4 => g s uv.1 uv.2)).symm
  rw [h1, Fintype.prod_sum]
  let e : (Fin n → Fin 4 × Fin 4) ≃ PauliStr n × PauliStr n :=
    Equiv.mk (fun f => (fun s => (f s).1, fun s => (f s).2)) (fun pq s => (pq.1 s, pq.2 s))
      (fun _ => rfl) (fun _ => rfl)
  rw [← Fintype.sum_prod_type (fun pq : PauliStr n × PauliStr n => ∏ s : Fin n, g s (pq.1 s) (pq.2 s))]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- General `n`-qubit 3-operator `R_SW` trace expansion. -/
theorem swapSum3_eq_rSW {n : ℕ} {A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (α : Fin n → Fin 5) :
    (∑ u : PauliStr n, ∑ v : PauliStr n,
      (∏ s : Fin n, (patCoeff (α s) (u s) (v s) (pauliXor u v s) : ℂ)) *
        ((A * pauliMat u * B * pauliMat v).trace * (C * pauliMat (pauliXor u v)).trace)) =
    ∑ p : PauliStr n, ∑ q : PauliStr n,
      (pairEps p q : ℂ) * (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) *
        (pauliCoeff C (pauliXor p q) : ℂ) *
        (∏ s : Fin n, qPairToC (rSWQ (α s) (pairType1 (p s) (q s)))) := by
  have htr : ∀ (u v : PauliStr n),
      (A * pauliMat u * B * pauliMat v).trace =
      ∑ p : PauliStr n, ∑ q : PauliStr n,
        (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) *
          ∏ s : Fin n, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace) := by
    intro u v
    conv_lhs => rw [pauli_expansion_hermitian hA, pauli_expansion_hermitian hB]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [pauliMat_trace_prod4, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4 : ((4 : ℂ)⁻¹) ^ n = ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ := by
      rw [← mul_inv, ← mul_pow, inv_pow]; norm_num
    rw [h4]; ring
  have h4vanish : ∀ (p q u v : PauliStr n),
      (∏ s : Fin n, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) ≠ 0 →
      pauliXor u v = pauliXor p q := by
    intro p q u v hne; funext s
    have hs : (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace ≠ 0 := by
      intro h0; apply hne; exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h0])
    have hx := zPairToC_trace4Z2 (p s) (u s) (q s) (v s)
    by_contra hneq
    have hneq' : pauli1Xor (pauli1Xor (p s) (u s)) (q s) ≠ v s := by
      have hf : ∀ a b c d : Fin 4, pauli1Xor (pauli1Xor a b) c = d → pauli1Xor b d = pauli1Xor a c := by decide
      intro heq; exact hneq (hf (p s) (u s) (q s) (v s) heq)
    simp [trace4Z2, hneq', zPairToC] at hx; exact hs hx
  simp_rw [htr, trace_mul_pauliMat_eq_coe hC]
  have hinner : ∀ u v : PauliStr n,
      (∏ s : Fin n, (patCoeff (α s) (u s) (v s) (pauliXor u v s) : ℂ)) *
        ((∑ p : PauliStr n, ∑ q : PauliStr n,
          (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) *
            ∏ s : Fin n, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) *
          (pauliCoeff C (pauliXor u v) : ℂ)) =
      ∑ p : PauliStr n, ∑ q : PauliStr n,
        (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ) *
          ∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (p s) (q s)) : ℂ) *
            ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) := by
    intro u v
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : (∏ s : Fin n, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) = 0
    · rw [h0, mul_zero, zero_mul, mul_zero]
      have h0' : (∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (p s) (q s)) : ℂ) *
          ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace))) = 0 := by
        rw [Finset.prod_mul_distrib, h0, mul_zero]
      rw [h0', mul_zero]
    · rw [h4vanish p q u v h0]
      have hpm : (∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (p s) (q s)) : ℂ) *
          ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace))) =
        (∏ s : Fin n, (patCoeff (α s) (u s) (v s) (pauliXor p q s) : ℂ)) *
        (∏ s : Fin n, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) := by
        rw [Finset.prod_mul_distrib]; rfl
      rw [hpm]; ring
  simp_rw [hinner]
  rw [sum_swap4]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hmul : (∑ u : PauliStr n, ∑ v : PauliStr n,
      (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ) *
        ∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (p s) (q s)) : ℂ) *
          ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace))) =
      ((pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ)) *
        ∑ u : PauliStr n, ∑ v : PauliStr n,
          ∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (p s) (q s)) : ℂ) *
            ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  rw [hmul]
  rw [prod_sum_pair4 (fun s u v => (patCoeff (α s) u v (pauli1Xor (p s) (q s)) : ℂ) *
    ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 u * pauli1 (q s) * pauli1 v).trace))]
  simp_rw [single_qubit_rSW_identity, Finset.prod_mul_distrib]
  have heps : (∏ s : Fin n, (pairEps1 (p s) (q s) : ℂ)) = (pairEps p q : ℂ) := by simp [pairEps]
  rw [heps]; ring

/-- General `n`-qubit 3-operator `R_CY` trace expansion. -/
theorem cycSum3_eq_rCY {n : ℕ} {A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (α : Fin n → Fin 5) :
    (∑ u : PauliStr n, ∑ v : PauliStr n,
      (∏ s : Fin n, (patCoeff (α s) (u s) (v s) (pauliXor u v s) : ℂ)) *
        (A * pauliMat u * C * pauliMat (pauliXor u v) * B * pauliMat v).trace) =
    ∑ p : PauliStr n, ∑ q : PauliStr n,
      (pairEps p q : ℂ) * (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) *
        (pauliCoeff C (pauliXor p q) : ℂ) *
        (∏ s : Fin n, qPairToC (rCYQ (α s) (pairType1 (p s) (q s)))) := by
  have htr : ∀ (u v : PauliStr n),
      (A * pauliMat u * C * pauliMat (pauliXor u v) * B * pauliMat v).trace =
      ∑ p : PauliStr n, ∑ q : PauliStr n,
        (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ) *
          ∏ s : Fin n, ((8 : ℂ)⁻¹ *
            (pauli1 (p s) * pauli1 (u s) * pauli1 (pauli1Xor (p s) (q s)) *
              pauli1 (pauli1Xor (u s) (v s)) * pauli1 (q s) * pauli1 (v s)).trace) := by
    intro u v
    conv_lhs => rw [pauli_expansion_hermitian hA, pauli_expansion_hermitian hB, pauli_expansion_hermitian hC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    have h6vanish : ∀ (p r q : PauliStr n), r ≠ pauliXor p q →
        (pauliMat p * pauliMat u * pauliMat r * pauliMat (pauliXor u v) * pauliMat q * pauliMat v).trace = 0 := by
      intro p r q hne; rw [pauliMat_trace_prod6]
      obtain ⟨s, hs⟩ : ∃ s, r s ≠ pauli1Xor (p s) (q s) := by
        by_contra h'; push Not at h'; exact hne (funext h')
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      have hx := zPairToC_trace6Z4 (p s) (u s) (r s) (pauli1Xor (u s) (v s)) (q s) (v s)
      have hbad : pauli1Xor (pauli1Xor (pauli1Xor (pauli1Xor (p s) (u s)) (r s)) (pauli1Xor (u s) (v s))) (q s) ≠ v s := by
        have hf : ∀ a b c d e : Fin 4,
            pauli1Xor (pauli1Xor (pauli1Xor (pauli1Xor a b) c) (pauli1Xor b d)) e = d → c = pauli1Xor a e := by decide
        intro heq; exact hs (hf (p s) (u s) (r s) (v s) (q s) heq)
      simp [trace6Z4, hbad, zPairToC] at hx; simpa [pauliXor] using hx
    -- Reorder `∑ q_B, ∑ r_C, ∑ p_A` to `∑ p_A, ∑ q_B, ∑ r_C`!
    have hsw3 : ∀ (G : PauliStr n → PauliStr n → PauliStr n → ℂ),
        (∑ q, ∑ r, ∑ p, G q r p) = ∑ p, ∑ q, ∑ r, G q r p := fun G => by
      calc (∑ q, ∑ r, ∑ p, G q r p) = ∑ q, ∑ p, ∑ r, G q r p := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ r, G q r p := Finset.sum_comm
    rw [hsw3]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (pauliXor p q)]
    · rw [pauliMat_trace_prod6, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h8 : ((8 : ℂ)⁻¹) ^ n = ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ := by
        rw [← mul_inv, ← mul_inv, ← mul_pow, ← mul_pow, inv_pow]; norm_num
      simp only [pauliXor]; rw [h8]; ring
    · intro r _ hne; rw [h6vanish p r q hne]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [htr]
  have hinner : ∀ u v : PauliStr n,
      (∏ s : Fin n, (patCoeff (α s) (u s) (v s) (pauliXor u v s) : ℂ)) *
        ∑ p : PauliStr n, ∑ q : PauliStr n,
          (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ) *
            ∏ s : Fin n, ((8 : ℂ)⁻¹ *
              (pauli1 (p s) * pauli1 (u s) * pauli1 (pauli1Xor (p s) (q s)) *
                pauli1 (pauli1Xor (u s) (v s)) * pauli1 (q s) * pauli1 (v s)).trace) =
      ∑ p : PauliStr n, ∑ q : PauliStr n,
        (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ) *
          ∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (u s) (v s)) : ℂ) *
            ((8 : ℂ)⁻¹ *
              (pauli1 (p s) * pauli1 (u s) * pauli1 (pauli1Xor (p s) (q s)) *
                pauli1 (pauli1Xor (u s) (v s)) * pauli1 (q s) * pauli1 (v s)).trace)) := fun u v => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpm : (∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (u s) (v s)) : ℂ) *
        ((8 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (pauli1Xor (p s) (q s)) *
          pauli1 (pauli1Xor (u s) (v s)) * pauli1 (q s) * pauli1 (v s)).trace))) =
      (∏ s : Fin n, (patCoeff (α s) (u s) (v s) (pauliXor u v s) : ℂ)) *
      (∏ s : Fin n, ((8 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (pauli1Xor (p s) (q s)) *
        pauli1 (pauli1Xor (u s) (v s)) * pauli1 (q s) * pauli1 (v s)).trace)) := by
      rw [Finset.prod_mul_distrib]; rfl
    rw [hpm]; ring
  simp_rw [hinner]
  rw [sum_swap4]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hmul : (∑ u : PauliStr n, ∑ v : PauliStr n,
      (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ) *
        ∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (u s) (v s)) : ℂ) *
          ((8 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (pauli1Xor (p s) (q s)) *
            pauli1 (pauli1Xor (u s) (v s)) * pauli1 (q s) * pauli1 (v s)).trace))) =
      ((pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) * (pauliCoeff C (pauliXor p q) : ℂ)) *
        ∑ u : PauliStr n, ∑ v : PauliStr n,
          ∏ s : Fin n, ((patCoeff (α s) (u s) (v s) (pauli1Xor (u s) (v s)) : ℂ) *
            ((8 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (pauli1Xor (p s) (q s)) *
              pauli1 (pauli1Xor (u s) (v s)) * pauli1 (q s) * pauli1 (v s)).trace)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  rw [hmul]
  rw [prod_sum_pair4 (fun s u v => (patCoeff (α s) u v (pauli1Xor u v) : ℂ) *
    ((8 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 u * pauli1 (pauli1Xor (p s) (q s)) *
      pauli1 (pauli1Xor u v) * pauli1 (q s) * pauli1 v).trace))]
  simp_rw [single_qubit_rCY_identity, Finset.prod_mul_distrib]
  have heps : (∏ s : Fin n, (pairEps1 (p s) (q s) : ℂ)) = (pairEps p q : ℂ) := by simp [pairEps]
  rw [heps]; ring

/-! ### Part 3: Fast Computable Polynomial Product & Polymorphic `S_n`-Averaging Bridge -/

/-- Exact product of `tab (α s) (f s)` over `s : Fin n`. -/
def qProdFun {n : ℕ} (tab : Fin 5 → Fin 5 → ℚ × ℚ) (α f : Fin n → Fin 5) : ℚ × ℚ :=
  (List.finRange n).foldl (fun acc s => qPairMul acc (tab (α s) (f s))) (1, 0)

lemma qPairToC_qProdFun {n : ℕ} (tab : Fin 5 → Fin 5 → ℚ × ℚ) (α f : Fin n → Fin 5) :
    qPairToC (qProdFun tab α f) = ∏ s : Fin n, qPairToC (tab (α s) (f s)) := by
  unfold qProdFun
  have hfold : ∀ (l : List (Fin n)) (init : ℚ × ℚ),
      qPairToC (l.foldl (fun acc s => qPairMul acc (tab (α s) (f s))) init) =
        qPairToC init * (l.map fun s => qPairToC (tab (α s) (f s))).prod := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, qPairToC_mul, mul_assoc]
  rw [hfold, show qPairToC (1, 0) = 1 by simp [qPairToC], one_mul]
  have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
  simp only [Finset.prod, hfin, Multiset.map_coe, Multiset.prod_coe]

/-- Fast structurally-recursive polynomial multiplication over `List (Fin 5)` (matching `_poly_prod`!). -/
def polyStep (tab : Fin 5 → Fin 5 → ℚ × ℚ) (a : Fin 5) (cur : List (Tuple5 × (ℚ × ℚ))) :
    List (Tuple5 × (ℚ × ℚ)) :=
  let bump (t : Tuple5) (b : Fin 5) : Tuple5 :=
    match b.1 with
    | 0 => (t.1 + 1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
    | 1 => (t.1, t.2.1 + 1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
    | 2 => (t.1, t.2.1, t.2.2.1 + 1, t.2.2.2.1, t.2.2.2.2)
    | 3 => (t.1, t.2.1, t.2.2.1, t.2.2.2.1 + 1, t.2.2.2.2)
    | _ => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 + 1)
  let addAssoc (acc : List (Tuple5 × (ℚ × ℚ))) (k : Tuple5) (v : ℚ × ℚ) : List (Tuple5 × (ℚ × ℚ)) :=
    if v == (0, 0) then acc
    else
      let rec go : List (Tuple5 × (ℚ × ℚ)) → List (Tuple5 × (ℚ × ℚ))
        | [] => [(k, v)]
        | (k', v') :: tl => if k' == k then (k', qPairAdd v' v) :: tl else (k', v') :: go tl
      go acc
  cur.foldl (fun acc (k, pv) =>
    (List.finRange 5).foldl (fun acc2 b => addAssoc acc2 (bump k b) (qPairMul pv (tab a b))) acc) []

def polyProdList (tab : Fin 5 → Fin 5 → ℚ × ℚ) (l : List (Fin 5)) : List (Tuple5 × (ℚ × ℚ)) :=
  l.foldl (fun cur a => polyStep tab a cur) [((0, 0, 0, 0, 0), (1, 0))]

def lookupPolyRe (p : List (Tuple5 × (ℚ × ℚ))) (t : Tuple5) : ℚ :=
  p.foldl (fun acc (k, v) => if k == t then acc + v.1 else acc) 0

/-- Mathematical `polyCoeffRe` (used polymorphically for `{n : ℕ}` soundness proofs). -/
def polyCoeffRe {n : ℕ} (tab : Fin 5 → Fin 5 → ℚ × ℚ) (α : Fin n → Fin 5) (t : Tuple5) : ℚ :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin 5 => funCounts f = t), (qProdFun tab α f).1

/-- Exact `S_n`-averaged bridge over any covering `Finset Tuple5` `S`:
`∑ π : S_n, Re(∑ p q, ε c_p(A) c_q(B) c_{p⊕q}(C) * ∏_s tab(α (π s), pairProfile p q s)) =
 (n! : ℝ) * ∑ t ∈ S, polyCoeffRe tab α t * normMoment3 A B C t`! -/
theorem sum_perm_rTab_eq_sum_normMoment3 {n : ℕ} (tab : Fin 5 → Fin 5 → ℚ × ℚ)
    (A B C : Matrix (QubitIdx n) (QubitIdx n) ℂ) (α : Fin n → Fin 5)
    (S : Finset Tuple5)
    (hS : ∀ f : Fin n → Fin 5, (funCounts f).2.2.2.2 % 2 = 0 → funCounts f ∈ S)
    (hodd : ∀ f : Fin n → Fin 5, (funCounts f).2.2.2.2 % 2 = 1 → (qProdFun tab α f).1 = 0) :
    (∑ π : Equiv.Perm (Fin n),
      (∑ p : PauliStr n, ∑ q : PauliStr n,
        (pairEps p q : ℂ) * (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) *
          (pauliCoeff C (pauliXor p q) : ℂ) *
          (∏ s : Fin n, qPairToC (tab (α (π s)) (pairType1 (p s) (q s))))).re) =
    (n.factorial : ℝ) * ∑ t ∈ S, (polyCoeffRe tab α t : ℝ) * normMoment3 A B C t := by
  have hre : ∀ π : Equiv.Perm (Fin n),
      (∑ p : PauliStr n, ∑ q : PauliStr n,
        (pairEps p q : ℂ) * (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) *
          (pauliCoeff C (pauliXor p q) : ℂ) *
          (∏ s : Fin n, qPairToC (tab (α (π s)) (pairType1 (p s) (q s))))).re =
      ∑ p : PauliStr n, ∑ q : PauliStr n,
        (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q) *
          ((qProdFun tab α (pairProfile p q ∘ π.symm)).1 : ℝ) := by
    intro π
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hprod : (∏ s : Fin n, qPairToC (tab (α (π s)) (pairType1 (p s) (q s)))) =
        qPairToC (qProdFun tab α (pairProfile p q ∘ π.symm)) := by
      rw [qPairToC_qProdFun]
      exact Fintype.prod_equiv π _ _ (fun s => by simp [pairProfile])
    rw [hprod]
    set r : ℝ := (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q)
    have h1 : (pairEps p q : ℂ) * (pauliCoeff A p : ℂ) * (pauliCoeff B q : ℂ) *
        (pauliCoeff C (pauliXor p q) : ℂ) = (r : ℂ) := by simp only [r]; push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, qPairToC_re]
  simp_rw [hre]
  have hswap : (∑ π : Equiv.Perm (Fin n), ∑ p : PauliStr n, ∑ q : PauliStr n,
      (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q) *
        ((qProdFun tab α (pairProfile p q ∘ π.symm)).1 : ℝ)) =
    ∑ p : PauliStr n, ∑ q : PauliStr n,
      (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q) *
        (∑ π : Equiv.Perm (Fin n), ((qProdFun tab α (pairProfile p q ∘ π)).1 : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun _ => rfl)
  rw [hswap]
  have havg : ∀ p q : PauliStr n,
      (∑ π : Equiv.Perm (Fin n), ((qProdFun tab α (pairProfile p q ∘ π)).1 : ℝ)) =
      (n.factorial : ℝ) / (multinom5 (pairTuple p q) : ℝ) * (polyCoeffRe tab α (pairTuple p q) : ℝ) := by
    intro p q
    have h := sum_perm_eq_sum_funCounts (pairProfile p q) (fun f => ((qProdFun tab α f).1 : ℝ))
    have hmn : (multinom5 (pairTuple p q) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (multinom5_funCounts_pos (pairProfile p q)))
    have hpoly : (polyCoeffRe tab α (pairTuple p q) : ℝ) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin 5 => funCounts f = pairTuple p q),
          ((qProdFun tab α f).1 : ℝ) := by
      unfold polyCoeffRe; push_cast; rfl
    rw [hpoly]
    have h' : (multinom5 (pairTuple p q) : ℝ) *
        (∑ π : Equiv.Perm (Fin n), ((qProdFun tab α (pairProfile p q ∘ π)).1 : ℝ)) =
        (n.factorial : ℝ) * ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin 5 => funCounts f = pairTuple p q),
          ((qProdFun tab α f).1 : ℝ) := h
    rw [div_mul_eq_mul_div, eq_div_iff hmn, mul_comm]; exact h'
  simp_rw [havg]
  have h1 : ∀ t ∈ S,
      (n.factorial : ℝ) * ((polyCoeffRe tab α t : ℝ) * normMoment3 A B C t) =
      ∑ p : PauliStr n, ∑ q : PauliStr n,
        if pairTuple p q = t then
          (pairEps p q : ℝ) * pauliCoeff A p * pauliCoeff B q * pauliCoeff C (pauliXor p q) *
            ((n.factorial : ℝ) / (multinom5 (pairTuple p q) : ℝ) * (polyCoeffRe tab α (pairTuple p q) : ℝ))
        else 0 := by
    intro t _
    unfold normMoment3 rawMoment3
    rw [div_eq_mul_inv, mul_comm _ (multinom5 t : ℝ)⁻¹, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h1]
  rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (PauliStr n)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (PauliStr n)))]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hmem : pairTuple p q ∈ S
  · rw [Finset.sum_eq_single (pairTuple p q)]
    · simp
    · intro t _ hne; simp [hne.symm]
    · intro h; exact absurd hmem h
  · have hodd_pq : (pairTuple p q).2.2.2.2 % 2 = 1 := by
      have hne0 : (pairTuple p q).2.2.2.2 % 2 ≠ 0 := fun h0 => hmem (hS (pairProfile p q) h0)
      omega
    have hz : polyCoeffRe tab α (pairTuple p q) = 0 := by
      unfold polyCoeffRe
      refine Finset.sum_eq_zero fun f hf => hodd f (by rw [(Finset.mem_filter.mp hf).2]; exact hodd_pq)
    rw [hz, Rat.cast_zero, mul_zero, mul_zero]
    symm; refine Finset.sum_eq_zero fun t ht => if_neg (fun heq : pairTuple p q = t => hmem (heq ▸ ht))

/-- Odd-`n4` vanishing for `rSWQ` when `α s ∈ {0, 3}`. -/
lemma qProdFun_rSW_odd_zero {n : ℕ} (α : Fin n → Fin 5) (hα : ∀ s, α s = 0 ∨ α s = 3)
    (f : Fin n → Fin 5) (hodd : (funCounts f).2.2.2.2 % 2 = 1) :
    (qProdFun rSWQ α f).1 = 0 := by
  have hstep : ∀ (l : List (Fin n)) (init : ℚ × ℚ),
      ((l.filter fun s => f s == 4).length % 2 = 0 →
        ((init.2 = 0 → (l.foldl (fun acc s => qPairMul acc (rSWQ (α s) (f s))) init).2 = 0) ∧
         (init.1 = 0 → (l.foldl (fun acc s => qPairMul acc (rSWQ (α s) (f s))) init).1 = 0))) ∧
      ((l.filter fun s => f s == 4).length % 2 = 1 →
        ((init.2 = 0 → (l.foldl (fun acc s => qPairMul acc (rSWQ (α s) (f s))) init).1 = 0) ∧
         (init.1 = 0 → (l.foldl (fun acc s => qPairMul acc (rSWQ (α s) (f s))) init).2 = 0))) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih =>
        intro init
        have hf : ∀ x y : Fin 5, (x = 0 ∨ x = 3) → (y = 4 → (rSWQ x y).1 = 0) ∧ (y ≠ 4 → (rSWQ x y).2 = 0) := by decide
        have hre_or_im := hf (α a) (f a) (hα a)
        have hnext := ih (qPairMul init (rSWQ (α a) (f a)))
        by_cases h4 : f a = 4
        · have hflt : ((a :: tl).filter fun s => f s == 4).length = (tl.filter fun s => f s == 4).length + 1 := by simp [h4]
          have hr0 : (rSWQ (α a) (f a)).1 = 0 := hre_or_im.1 h4
          constructor <;> intro hpar <;> rw [hflt] at hpar
          · exact ⟨fun hi => (hnext.2 (by omega)).2 (by simp [qPairMul, hr0, hi]),
                   fun hi => (hnext.2 (by omega)).1 (by simp [qPairMul, hr0, hi])⟩
          · exact ⟨fun hi => (hnext.1 (by omega)).2 (by simp [qPairMul, hr0, hi]),
                   fun hi => (hnext.1 (by omega)).1 (by simp [qPairMul, hr0, hi])⟩
        · have hflt : ((a :: tl).filter fun s => f s == 4).length = (tl.filter fun s => f s == 4).length := by simp [h4]
          have hi0 : (rSWQ (α a) (f a)).2 = 0 := hre_or_im.2 h4
          constructor <;> intro hpar <;> rw [hflt] at hpar
          · exact ⟨fun hi => (hnext.1 hpar).1 (by simp [qPairMul, hi0, hi]),
                   fun hi => (hnext.1 hpar).2 (by simp [qPairMul, hi0, hi])⟩
          · exact ⟨fun hi => (hnext.2 hpar).1 (by simp [qPairMul, hi0, hi]),
                   fun hi => (hnext.2 hpar).2 (by simp [qPairMul, hi0, hi])⟩
  have hlen : ((List.finRange n).filter fun s => f s == 4).length = (funCounts f).2.2.2.2 := by
    have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
    change _ = (Finset.univ.filter fun s : Fin n => f s = 4).card
    rw [Finset.card, Finset.filter_val, hfin, Multiset.filter_coe, Multiset.coe_card]
    apply congr_arg List.length; apply List.filter_congr; intro x _; rfl
  exact ((hstep (List.finRange n) (1, 0)).2 (by rw [hlen]; exact hodd)).1 rfl

/-- Odd-`n4` vanishing for `rCYQ` when `α s ≠ 4`. -/
lemma qProdFun_rCY_odd_zero {n : ℕ} (α : Fin n → Fin 5) (hα : ∀ s, α s ≠ 4)
    (f : Fin n → Fin 5) (hodd : (funCounts f).2.2.2.2 % 2 = 1) :
    (qProdFun rCYQ α f).1 = 0 := by
  have hstep : ∀ (l : List (Fin n)) (init : ℚ × ℚ),
      ((l.filter fun s => f s == 4).length % 2 = 0 →
        ((init.2 = 0 → (l.foldl (fun acc s => qPairMul acc (rCYQ (α s) (f s))) init).2 = 0) ∧
         (init.1 = 0 → (l.foldl (fun acc s => qPairMul acc (rCYQ (α s) (f s))) init).1 = 0))) ∧
      ((l.filter fun s => f s == 4).length % 2 = 1 →
        ((init.2 = 0 → (l.foldl (fun acc s => qPairMul acc (rCYQ (α s) (f s))) init).1 = 0) ∧
         (init.1 = 0 → (l.foldl (fun acc s => qPairMul acc (rCYQ (α s) (f s))) init).2 = 0))) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih =>
        intro init
        have hf : ∀ x y : Fin 5, x ≠ 4 → (y = 4 → (rCYQ x y).1 = 0) ∧ (y ≠ 4 → (rCYQ x y).2 = 0) := by decide
        have hre_or_im := hf (α a) (f a) (hα a)
        have hnext := ih (qPairMul init (rCYQ (α a) (f a)))
        by_cases h4 : f a = 4
        · have hflt : ((a :: tl).filter fun s => f s == 4).length = (tl.filter fun s => f s == 4).length + 1 := by simp [h4]
          have hr0 : (rCYQ (α a) (f a)).1 = 0 := hre_or_im.1 h4
          constructor <;> intro hpar <;> rw [hflt] at hpar
          · exact ⟨fun hi => (hnext.2 (by omega)).2 (by simp [qPairMul, hr0, hi]),
                   fun hi => (hnext.2 (by omega)).1 (by simp [qPairMul, hr0, hi])⟩
          · exact ⟨fun hi => (hnext.1 (by omega)).2 (by simp [qPairMul, hr0, hi]),
                   fun hi => (hnext.1 (by omega)).1 (by simp [qPairMul, hr0, hi])⟩
        · have hflt : ((a :: tl).filter fun s => f s == 4).length = (tl.filter fun s => f s == 4).length := by simp [h4]
          have hi0 : (rCYQ (α a) (f a)).2 = 0 := hre_or_im.2 h4
          constructor <;> intro hpar <;> rw [hflt] at hpar
          · exact ⟨fun hi => (hnext.1 hpar).1 (by simp [qPairMul, hi0, hi]),
                   fun hi => (hnext.1 hpar).2 (by simp [qPairMul, hi0, hi])⟩
          · exact ⟨fun hi => (hnext.2 hpar).1 (by simp [qPairMul, hi0, hi]),
                   fun hi => (hnext.2 hpar).2 (by simp [qPairMul, hi0, hi])⟩
  have hlen : ((List.finRange n).filter fun s => f s == 4).length = (funCounts f).2.2.2.2 := by
    have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
    change _ = (Finset.univ.filter fun s : Fin n => f s = 4).card
    rw [Finset.card, Finset.filter_val, hfin, Multiset.filter_coe, Multiset.coe_card]
    apply congr_arg List.length; apply List.filter_congr; intro x _; rfl
  exact ((hstep (List.finRange n) (1, 0)).2 (by rw [hlen]; exact hodd)).1 rfl

/-- Generic grouping lemma over an abstract `Finset Tuple5` `S` (so `allEven6`/`allEven7` are
never unfolded during `rw`/`simp`). -/
lemma sum_group_by_canon {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset Tuple5) (toIdx : Tuple5 → ι) (fromIdx : ι → Tuple5)
    (hinj : ∀ i j : ι, fromIdx i = fromIdx j → i = j)
    (hsurj : ∀ t ∈ S, fromIdx (toIdx t) = canonize5 t)
    (w : Tuple5 → ℝ) (v : Tuple5 → ℝ)
    (hv : ∀ t ∈ S, v (canonize5 t) = v t) :
    (∑ t ∈ S, w t * v t) =
      ∑ i : ι, (∑ t ∈ S.filter (fun t => canonize5 t = fromIdx i), w t) * v (fromIdx i) := by
  have hstep : ∀ i : ι,
      (∑ t ∈ S.filter (fun t => canonize5 t = fromIdx i), w t) * v (fromIdx i) =
      ∑ t ∈ S.filter (fun t => canonize5 t = fromIdx i), w t * v t := fun i => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := Finset.mem_filter.mp ht
    rw [← h.2, hv t h.1]
  rw [Finset.sum_congr rfl fun i _ => hstep i, ← Finset.sum_biUnion]
  · symm; congr 1; ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨toIdx t, ht, (hsurj t ht).symm⟩⟩
  · intro i1 _ i2 _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro t ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (hinj i1 i2 (h1.symm.trans h2))

/-! ### Part 4: Computable `allEven6` / `allEven7` Sets & Direct Equalities (41 Equalities) -/

/-- Exact list of all even-`n4` 6-qubit tuples `(n0, n1, n2, n3, n4)` (size 126). -/
def allEven6List : List Tuple5 :=
  (List.range 7).flatMap fun n4 =>
    if n4 % 2 ≠ 0 then []
    else (List.range (7 - n4)).flatMap fun n0 =>
      (List.range (7 - n4 - n0)).flatMap fun n1 =>
        (List.range (7 - n4 - n0 - n1)).map fun n2 =>
          (n0, n1, n2, 6 - n4 - n0 - n1 - n2, n4)

def allEven6 : Finset Tuple5 := allEven6List.toFinset

lemma mem_allEven6_of_sum6 {t : Tuple5} (hsum : tuple5Sum t = 6) (heven : t.2.2.2.2 % 2 = 0) :
    t ∈ allEven6 := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum; simp only [] at heven
  have hf : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 6 → a4.1 % 2 = 0 →
      (a0.1, a1.1, a2.1, a3.1, a4.1) ∈ allEven6List := by decide
  exact List.mem_toFinset.mpr (hf ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum heven)

lemma allEven6_props {t : Tuple5} (ht : t ∈ allEven6) :
    tuple5Sum t = 6 ∧ t.2.2.2.2 % 2 = 0 := by
  have hmem : t ∈ allEven6List := List.mem_toFinset.mp ht
  have hall : allEven6List.all (fun u => decide (tuple5Sum u = 6 ∧ u.2.2.2.2 % 2 = 0)) = true := by decide
  have h1 := List.all_eq_true.mp hall t hmem
  exact decide_eq_true_eq.mp h1

/-- Exact list of all even-`n4` 7-qubit tuples `(n0, n1, n2, n3, n4)`. -/
def allEven7List : List Tuple5 :=
  (List.range 8).flatMap fun n4 =>
    if n4 % 2 ≠ 0 then []
    else (List.range (8 - n4)).flatMap fun n0 =>
      (List.range (8 - n4 - n0)).flatMap fun n1 =>
        (List.range (8 - n4 - n0 - n1)).map fun n2 =>
          (n0, n1, n2, 7 - n4 - n0 - n1 - n2, n4)

def allEven7 : Finset Tuple5 := allEven7List.toFinset

lemma mem_allEven7_of_sum7 {t : Tuple5} (hsum : tuple5Sum t = 7) (heven : t.2.2.2.2 % 2 = 0) :
    t ∈ allEven7 := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum; simp only [] at heven
  have hf : ∀ (a0 a1 a2 a3 a4 : Fin 8),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 7 → a4.1 % 2 = 0 →
      (a0.1, a1.1, a2.1, a3.1, a4.1) ∈ allEven7List := by decide
  exact List.mem_toFinset.mpr (hf ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum heven)

lemma allEven7_props {t : Tuple5} (ht : t ∈ allEven7) :
    tuple5Sum t = 7 ∧ t.2.2.2.2 % 2 = 0 := by
  have hmem : t ∈ allEven7List := List.mem_toFinset.mp ht
  have hall : allEven7List.all (fun u => decide (tuple5Sum u = 7 ∧ u.2.2.2.2 % 2 = 0)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall t hmem)

/-- Site pattern `α` with `(6 - w)` zeros and `w` threes on `Fin 6`. -/
def alpha6_03 (w : ℕ) : Fin 6 → Fin 5 := fun s => if s.1 < 6 - w then 0 else 3

/-- **All 14 Orthogonality Equalities (`ortho_010_w0..6`, `ortho_011_w0..6`)**:
From `Y₀ Y₁ = 0`, for every `b3 : Bool` (`false = Y₀`, `true = Y₁`) and `w ∈ 0..6`! -/
theorem eq_ortho_01 {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (b3 : Bool) (w : ℕ) :
    ∑ t ∈ allEven6, (polyCoeffRe rSWQ (alpha6_03 w) t : ℝ) * xFull P (vTriple false true b3 t) = 0 := by
  let C := if b3 then Y1 P else Y0 P
  have hC : C.IsHermitian := by cases b3 <;> [exact Y0_herm hA; exact Y1_herm hA]
  have hsum := sum_perm_rTab_eq_sum_normMoment3 rSWQ (Y0 P) (Y1 P) C (alpha6_03 w) allEven6
    (fun f hf => mem_allEven6_of_sum6 (tuple5Sum_funCounts f) hf)
    (qProdFun_rSW_odd_zero (alpha6_03 w) (fun s => by unfold alpha6_03; split_ifs <;> simp))
  have hlhs_zero : (∑ π : Equiv.Perm (Fin 6),
      (∑ p : PauliStr 6, ∑ q : PauliStr 6,
        (pairEps p q : ℂ) * (pauliCoeff (Y0 P) p : ℂ) * (pauliCoeff (Y1 P) q : ℂ) *
          (pauliCoeff C (pauliXor p q) : ℂ) *
          (∏ s : Fin 6, qPairToC (rSWQ (alpha6_03 w (π s)) (pairType1 (p s) (q s))))).re) = 0 := by
    refine Finset.sum_eq_zero fun π _ => ?_
    have hsw := swapSum3_eq_rSW (Y0_herm hA) (Y1_herm hA) hC (fun s => alpha6_03 w (π s))
    rw [← hsw]
    have hz : (∑ u : PauliStr 6, ∑ v : PauliStr 6,
        (∏ s : Fin 6, (patCoeff (alpha6_03 w (π s)) (u s) (v s) (pauliXor u v s) : ℂ)) *
          ((Y0 P * pauliMat u * Y1 P * pauliMat v).trace * (C * pauliMat (pauliXor u v)).trace)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases hu : u = 0
      · subst hu
        rw [pauliMat_zero, Matrix.mul_one, Y0_mul_Y1 hA, Matrix.zero_mul, Matrix.trace_zero, zero_mul, mul_zero]
      · obtain ⟨s, hs⟩ : ∃ s, u s ≠ 0 := by by_contra h'; push Not at h'; exact hu (funext h')
        have hf : ∀ a : Fin 5, ∀ x y : Fin 4, (a = 0 ∨ a = 3) → x ≠ 0 → pairType1 x y ≠ a := by decide
        have hα : alpha6_03 w (π s) = 0 ∨ alpha6_03 w (π s) = 3 := by unfold alpha6_03; split_ifs <;> simp
        have hpat : patCoeff (alpha6_03 w (π s)) (u s) (v s) (pauliXor u v s) = 0 := by
          simp [patCoeff, hf _ _ _ hα hs]
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hpat]), zero_mul]
    rw [hz, Complex.zero_re]
  rw [hlhs_zero] at hsum
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hz' : ∑ t ∈ allEven6, (polyCoeffRe rSWQ (alpha6_03 w) t : ℝ) * normMoment3 (Y0 P) (Y1 P) C t = 0 :=
    (mul_eq_zero.mp hsum.symm).resolve_left hfac
  have hcongr : (∑ t ∈ allEven6, (polyCoeffRe rSWQ (alpha6_03 w) t : ℝ) * xFull P (vTriple false true b3 t)) =
      ∑ t ∈ allEven6, (polyCoeffRe rSWQ (alpha6_03 w) t : ℝ) * normMoment3 (Y0 P) (Y1 P) C t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h6, hev⟩ := allEven6_props ht
    exact congr_arg _ (normMoment3_Y_eq_xFull P false true b3 h6 hev).symm
  rw [hcongr, hz']

/-- Exact `Tr(A²) * Tr(A)` identity on 6 qubits via `R_SW[0]^6` over `Fin 39`! -/
theorem trace_sq_mul_trace_eq_rSW {A : Matrix (QubitIdx 6) (QubitIdx 6) ℂ} (hA : A.IsHermitian) :
    ((A * A).trace * A.trace).re =
      ∑ m : Fin 39,
        (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
          (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * normMoment A (s3Tuple6 m) := by
  have hsum := sum_perm_rTab_eq_sum_normMoment3 rSWQ A A A (fun _ : Fin 6 => (0 : Fin 5)) allEven6
    (fun f hf => mem_allEven6_of_sum6 (tuple5Sum_funCounts f) hf)
    (qProdFun_rSW_odd_zero _ (fun _ => Or.inl rfl))
  have h1 : (∑ p : PauliStr 6, ∑ q : PauliStr 6,
      (pairEps p q : ℂ) * (pauliCoeff A p : ℂ) * (pauliCoeff A q : ℂ) *
        (pauliCoeff A (pauliXor p q) : ℂ) *
        (∏ s : Fin 6, qPairToC (rSWQ 0 (pairType1 (p s) (q s))))) =
      (A * A).trace * A.trace := by
    rw [← swapSum3_eq_rSW hA hA hA (fun _ : Fin 6 => (0 : Fin 5))]
    rw [Finset.sum_eq_single (0 : PauliStr 6)]
    · rw [Finset.sum_eq_single (0 : PauliStr 6)]
      · have hp1 : (∏ s : Fin 6, (patCoeff 0 ((0 : PauliStr 6) s) ((0 : PauliStr 6) s) (pauliXor 0 0 s) : ℂ)) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [patCoeff, pauliXor, pauli1Xor, pairType1, pairEps1]
        rw [hp1, one_mul, pauliXor_self, pauliMat_zero, Matrix.mul_one, Matrix.mul_one]
      · intro v _ hv
        obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by by_contra h'; push Not at h'; exact hv (funext h')
        have hf : ∀ y : Fin 4, y ≠ 0 → pairType1 0 y ≠ 0 := by decide
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [patCoeff, hf (v s) hs]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      obtain ⟨s, hs⟩ : ∃ s, u s ≠ 0 := by by_contra h'; push Not at h'; exact hu (funext h')
      have hf : ∀ x y : Fin 4, x ≠ 0 → pairType1 x y ≠ 0 := by decide
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [patCoeff, hf (u s) (v s) hs]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) ≠ 0 := by norm_num
  have h2 : ((A * A).trace * A.trace).re =
      ∑ t ∈ allEven6, (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ) * normMoment A t := by
    have := mul_left_cancel₀ hfac hsum
    simpa [normMoment3_self_eq_normMoment] using this
  rw [h2]
  exact sum_group_by_canon allEven6 toS3Idx6 s3Tuple6 (by decide)
    (fun t ht => let ⟨h6, hev⟩ := allEven6_props ht; s3Tuple6_toS3Idx6 h6 hev)
    (fun t => (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ))
    (fun t => normMoment A t)
    (fun t ht => normMoment_canonize5 A (t := t) (allEven6_props ht).2)

/-- Exact `Tr(A³)` identity on 6 qubits via `R_CY[0]^6` over `Fin 39`! -/
theorem trace_cube_eq_rCY {A : Matrix (QubitIdx 6) (QubitIdx 6) ℂ} (hA : A.IsHermitian) :
    (A * A * A).trace.re =
      ∑ m : Fin 39,
        (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m),
          (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * normMoment A (s3Tuple6 m) := by
  have hsum := sum_perm_rTab_eq_sum_normMoment3 rCYQ A A A (fun _ : Fin 6 => (0 : Fin 5)) allEven6
    (fun f hf => mem_allEven6_of_sum6 (tuple5Sum_funCounts f) hf)
    (qProdFun_rCY_odd_zero _ (fun _ => by decide))
  have h1 : (∑ p : PauliStr 6, ∑ q : PauliStr 6,
      (pairEps p q : ℂ) * (pauliCoeff A p : ℂ) * (pauliCoeff A q : ℂ) *
        (pauliCoeff A (pauliXor p q) : ℂ) *
        (∏ s : Fin 6, qPairToC (rCYQ 0 (pairType1 (p s) (q s))))) =
      (A * A * A).trace := by
    rw [← cycSum3_eq_rCY hA hA hA (fun _ : Fin 6 => (0 : Fin 5))]
    rw [Finset.sum_eq_single (0 : PauliStr 6)]
    · rw [Finset.sum_eq_single (0 : PauliStr 6)]
      · have hp1 : (∏ s : Fin 6, (patCoeff 0 ((0 : PauliStr 6) s) ((0 : PauliStr 6) s) (pauliXor 0 0 s) : ℂ)) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [patCoeff, pauliXor, pauli1Xor, pairType1, pairEps1]
        rw [hp1, one_mul, pauliXor_self, pauliMat_zero, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
      · intro v _ hv
        obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by by_contra h'; push Not at h'; exact hv (funext h')
        have hf : ∀ y : Fin 4, y ≠ 0 → pairType1 0 y ≠ 0 := by decide
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [patCoeff, hf (v s) hs]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      obtain ⟨s, hs⟩ : ∃ s, u s ≠ 0 := by by_contra h'; push Not at h'; exact hu (funext h')
      have hf : ∀ x y : Fin 4, x ≠ 0 → pairType1 x y ≠ 0 := by decide
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [patCoeff, hf (u s) (v s) hs]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) ≠ 0 := by norm_num
  have h2 : (A * A * A).trace.re =
      ∑ t ∈ allEven6, (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ) * normMoment A t := by
    have := mul_left_cancel₀ hfac hsum
    simpa [normMoment3_self_eq_normMoment] using this
  rw [h2]
  exact sum_group_by_canon allEven6 toS3Idx6 s3Tuple6 (by decide)
    (fun t ht => let ⟨h6, hev⟩ := allEven6_props ht; s3Tuple6_toS3Idx6 h6 hev)
    (fun t => (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ))
    (fun t => normMoment A t)
    (fun t ht => normMoment_canonize5 A (t := t) (allEven6_props ht).2)

/-- **7-Qubit `kl2_diff_re` Equality** on `canonMoment7 P`! -/
def alpha7_kl2 : Fin 7 → Fin 5 := fun s => if s.1 = 0 then 2 else if s.1 = 1 then 3 else 0

private lemma re_sum_ite_cast {n : ℕ} (Q : PauliStr n → PauliStr n → Prop) [∀ u v, Decidable (Q u v)]
    (f : PauliStr n → PauliStr n → ℝ) :
    (∑ u : PauliStr n, ∑ v : PauliStr n, if Q u v then (f u v : ℂ) else 0).re =
      ∑ u : PauliStr n, ∑ v : PauliStr n, if Q u v then f u v else 0 := by
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : Q u v <;> simp [h]

theorem eq_kl2_diff_re {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) :
    ((K : ℝ) ^ 2) *
      (∑ c : Fin 56,
        (∑ t ∈ allEven7.filter (fun t => canonize5 t = canonTuple7 c),
          (polyCoeffRe rCYQ alpha7_kl2 t : ℝ)) * canonMoment7 P c) =
      canonMoment7 P (toC7 (5, 0, 1, 1, 0)) := by
  have hsum := sum_perm_rTab_eq_sum_normMoment3 rCYQ P P P alpha7_kl2 allEven7
    (fun f hf => mem_allEven7_of_sum7 (tuple5Sum_funCounts f) hf)
    (qProdFun_rCY_odd_zero alpha7_kl2 (fun s => by unfold alpha7_kl2; split_ifs <;> decide))
  have hkl_wt1 : ∀ s : PauliStr 7, pauliWeight s = 1 →
      (K : ℂ) • (P * pauliMat s * P) = (pauliCoeff P s : ℂ) • P := by
    intro s hs
    obtain ⟨c, hc⟩ := hP.kl s hs
    have htr := congr_arg Matrix.trace hc
    rw [Matrix.trace_smul, smul_eq_mul, hP.trace_eq, Matrix.trace_mul_cycle, hP.idempotent,
      trace_mul_pauliMat_eq_coe hP.hermitian] at htr
    rw [hc, smul_smul, mul_comm, htr]
  have hper_pi : ∀ π : Equiv.Perm (Fin 7),
      ((K : ℂ) ^ 2) *
        (∑ p : PauliStr 7, ∑ q : PauliStr 7,
          (pairEps p q : ℂ) * (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
            (pauliCoeff P (pauliXor p q) : ℂ) *
            (∏ s : Fin 7, qPairToC (rCYQ (alpha7_kl2 (π s)) (pairType1 (p s) (q s))))) =
      ∑ u : PauliStr 7, ∑ v : PauliStr 7,
        if pairProfile u v = alpha7_kl2 ∘ π then
          (pairEps u v : ℂ) * (pauliCoeff P u : ℂ) * (pauliCoeff P v : ℂ) *
            (pauliCoeff P (pauliXor u v) : ℂ)
        else 0 := by
    intro π
    have hcy := cycSum3_eq_rCY hP.hermitian hP.hermitian hP.hermitian (fun s => alpha7_kl2 (π s))
    rw [← hcy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hprof : pairProfile u v = alpha7_kl2 ∘ π
    · rw [if_pos hprof]
      have hpat : (∏ s : Fin 7, (patCoeff (alpha7_kl2 (π s)) (u s) (v s) (pauliXor u v s) : ℂ)) =
          (pairEps u v : ℂ) := by
        simp only [pairEps, Int.cast_prod]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hs := congr_fun hprof s
        simp only [pairProfile, Function.comp_apply] at hs
        simp [patCoeff, pauliXor, hs]
      rw [hpat]
      have hwu : pauliWeight u = 1 := by
        have hpt2 : ∀ x y : Fin 4, pairType1 x y = 2 → x ≠ 0 := by decide
        have hpt03 : ∀ x y : Fin 4, (pairType1 x y = 0 ∨ pairType1 x y = 3) → x = 0 := by decide
        have hflt : (Finset.univ.filter fun s : Fin 7 => u s ≠ 0) = {π.symm 0} := by
          ext s; have hs := congr_fun hprof s
          simp only [pairProfile, Function.comp_apply, alpha7_kl2] at hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases h0 : π s = 0
          · have hse : s = π.symm 0 := by rw [← h0, Equiv.symm_apply_apply]
            have h0v : (π s).1 = 0 := by rw [h0]; rfl
            rw [if_pos h0v] at hs; exact ⟨fun _ => hse, fun _ => hpt2 _ _ hs⟩
          · have hne : s ≠ π.symm 0 := fun heq => h0 (by rw [heq, Equiv.apply_symm_apply])
            have h0v : (π s).1 ≠ 0 := fun hv => h0 (Fin.ext hv)
            rw [if_neg h0v] at hs
            have hu0 : u s = 0 := hpt03 _ _ (by split_ifs at hs <;> [exact Or.inr hs; exact Or.inl hs])
            exact ⟨fun h => absurd hu0 h, fun h => absurd h hne⟩
        rw [pauliWeight, hflt, Finset.card_singleton]
      have hwv : pauliWeight v = 1 := by
        have hpt3 : ∀ x y : Fin 4, pairType1 x y = 3 → y ≠ 0 := by decide
        have hpt02 : ∀ x y : Fin 4, (pairType1 x y = 0 ∨ pairType1 x y = 2) → y = 0 := by decide
        have hflt : (Finset.univ.filter fun s : Fin 7 => v s ≠ 0) = {π.symm 1} := by
          ext s; have hs := congr_fun hprof s
          simp only [pairProfile, Function.comp_apply, alpha7_kl2] at hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases h1 : π s = 1
          · have hse : s = π.symm 1 := by rw [← h1, Equiv.symm_apply_apply]
            have h0v : (π s).1 ≠ 0 := by rw [h1]; decide
            have h1v : (π s).1 = 1 := by rw [h1]; rfl
            rw [if_neg h0v, if_pos h1v] at hs; exact ⟨fun _ => hse, fun _ => hpt3 _ _ hs⟩
          · have hne : s ≠ π.symm 1 := fun heq => h1 (by rw [heq, Equiv.apply_symm_apply])
            have h1v : (π s).1 ≠ 1 := fun hv => h1 (Fin.ext hv)
            have hv0 : v s = 0 := hpt02 _ _ (by
              by_cases h0v : (π s).1 = 0
              · rw [if_pos h0v] at hs; exact Or.inr hs
              · rw [if_neg h0v, if_neg h1v] at hs; exact Or.inl hs)
            exact ⟨fun h => absurd hv0 h, fun h => absurd h hne⟩
        rw [pauliWeight, hflt, Finset.card_singleton]
      have htr : ((K : ℂ) ^ 2) * (P * pauliMat u * P * pauliMat (pauliXor u v) * P * pauliMat v).trace =
          (pauliCoeff P u : ℂ) * (pauliCoeff P v : ℂ) * (pauliCoeff P (pauliXor u v) : ℂ) := by
        have hstep : (P * pauliMat u * P * pauliMat (pauliXor u v) * P * pauliMat v).trace =
            ((P * pauliMat u * P) * pauliMat (pauliXor u v) * (P * pauliMat v * P)).trace := by
          have hP2 : P * P = P := hP.idempotent
          calc (P * pauliMat u * P * pauliMat (pauliXor u v) * P * pauliMat v).trace
              = (P * (P * pauliMat u * P * pauliMat (pauliXor u v) * P * pauliMat v)).trace := by
                  simp only [← Matrix.mul_assoc, hP2]
            _ = ((P * pauliMat u * P * pauliMat (pauliXor u v) * P * pauliMat v) * P).trace := Matrix.trace_mul_comm _ _
            _ = ((P * pauliMat u * P) * pauliMat (pauliXor u v) * (P * pauliMat v * P)).trace := by
                  simp only [Matrix.mul_assoc]
        rw [hstep]
        have hsm : ((K : ℂ) ^ 2) * ((P * pauliMat u * P) * pauliMat (pauliXor u v) * (P * pauliMat v * P)).trace =
            (((K : ℂ) • (P * pauliMat u * P)) * pauliMat (pauliXor u v) * ((K : ℂ) • (P * pauliMat v * P))).trace := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
        rw [hsm, hkl_wt1 u hwu, hkl_wt1 v hwv]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        rw [Matrix.trace_mul_cycle, hP.idempotent, trace_mul_pauliMat_eq_coe hP.hermitian]; ring
      linear_combination (pairEps u v : ℂ) * htr
    · rw [if_neg hprof]
      obtain ⟨s, hs⟩ : ∃ s, pairType1 (u s) (v s) ≠ alpha7_kl2 (π s) := by
        by_contra h'; push Not at h'; exact hprof (funext h')
      have hpat0 : patCoeff (alpha7_kl2 (π s)) (u s) (v s) (pauliXor u v s) = 0 := by simp [patCoeff, hs]
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hpat0]), zero_mul, mul_zero]
  have hsum_pi : ((K : ℝ) ^ 2) *
      (∑ π : Equiv.Perm (Fin 7),
        (∑ p : PauliStr 7, ∑ q : PauliStr 7,
          (pairEps p q : ℂ) * (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
            (pauliCoeff P (pauliXor p q) : ℂ) *
            (∏ s : Fin 7, qPairToC (rCYQ (alpha7_kl2 (π s)) (pairType1 (p s) (q s))))).re) =
      ((Nat.factorial 7 : ℕ) : ℝ) * canonMoment7 P (toC7 (5, 0, 1, 1, 0)) := by
    have hlhs_re : ((K : ℝ) ^ 2) *
        (∑ π : Equiv.Perm (Fin 7),
          (∑ p : PauliStr 7, ∑ q : PauliStr 7,
            (pairEps p q : ℂ) * (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
              (pauliCoeff P (pauliXor p q) : ℂ) *
              (∏ s : Fin 7, qPairToC (rCYQ (alpha7_kl2 (π s)) (pairType1 (p s) (q s))))).re) =
        ∑ π : Equiv.Perm (Fin 7),
          (∑ u : PauliStr 7, ∑ v : PauliStr 7,
            if pairProfile u v = alpha7_kl2 ∘ π then
              (pairEps u v : ℝ) * pauliCoeff P u * pauliCoeff P v * pauliCoeff P (pauliXor u v)
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      have h1 := congr_arg Complex.re (hper_pi π)
      have hre_nat : ∀ z : ℂ, (((K : ℂ) ^ 2) * z).re = ((K : ℝ) ^ 2) * z.re := fun z => by
        have hcoe : ((K : ℂ) ^ 2) = (((K : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcoe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_nat] at h1
      have hcast : (∑ u : PauliStr 7, ∑ v : PauliStr 7,
          if pairProfile u v = alpha7_kl2 ∘ π then
            (pairEps u v : ℂ) * (pauliCoeff P u : ℂ) * (pauliCoeff P v : ℂ) * (pauliCoeff P (pauliXor u v) : ℂ)
          else 0) =
          ∑ u : PauliStr 7, ∑ v : PauliStr 7,
          if pairProfile u v = alpha7_kl2 ∘ π then
            (((pairEps u v : ℝ) * pauliCoeff P u * pauliCoeff P v * pauliCoeff P (pauliXor u v) : ℝ) : ℂ)
          else 0 :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          by_cases hp : pairProfile u v = alpha7_kl2 ∘ π
          · rw [if_pos hp, if_pos hp]; push_cast; rfl
          · rw [if_neg hp, if_neg hp]
      rw [h1, hcast]
      exact re_sum_ite_cast (fun u v => pairProfile u v = alpha7_kl2 ∘ π) _
    rw [hlhs_re]
    have hcount : ∀ u v : PauliStr 7,
        (Finset.univ.filter fun π : Equiv.Perm (Fin 7) => pairProfile u v = alpha7_kl2 ∘ π).card =
        if pairTuple u v = (5, 0, 1, 1, 0) then Nat.factorial 5 else 0 := by
      intro u v
      have hfc_α : funCounts alpha7_kl2 = (5, 0, 1, 1, 0) := by decide
      by_cases ht : pairTuple u v = (5, 0, 1, 1, 0)
      · rw [if_pos ht]
        obtain ⟨π0, hπ0⟩ := exists_perm_of_funCounts_eq (ht.trans hfc_α.symm).symm
        have hbij : (Finset.univ.filter fun π : Equiv.Perm (Fin 7) => pairProfile u v = alpha7_kl2 ∘ π).card =
            (Finset.univ.filter fun σ : Equiv.Perm (Fin 7) => alpha7_kl2 ∘ σ = alpha7_kl2).card := by
          refine Finset.card_bij (fun π _ => π * π0.symm) ?_ ?_ ?_
          · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
            funext s; have h1 := congr_fun hπ (π0.symm s); have h2 := congr_fun hπ0 (π0.symm s)
            simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
            rw [← h1, h2]
          · intro _ _ _ _ h; exact mul_right_cancel h
          · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            refine ⟨σ * π0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp⟩
            funext s; have h1 := congr_fun hσ (π0 s); have h2 := congr_fun hπ0 s
            simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢; rw [h1, h2]
        rw [hbij, card_perm_stabilizer alpha7_kl2, hfc_α]; decide
      · rw [if_neg ht]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun π _ hEq => ht ?_)
        change funCounts (pairProfile u v) = (5, 0, 1, 1, 0); rw [hEq, funCounts_comp_perm, hfc_α]
    have hsw : ∀ (G : Equiv.Perm (Fin 7) → PauliStr 7 → PauliStr 7 → ℝ),
        (∑ π, ∑ u, ∑ v, G π u v) = ∑ u, ∑ v, ∑ π, G π u v := fun G => by
      calc (∑ π, ∑ u, ∑ v, G π u v) = ∑ u, ∑ π, ∑ v, G π u v := Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ π, G π u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    have hstep2 : ∀ u v : PauliStr 7,
        (∑ π : Equiv.Perm (Fin 7), if pairProfile u v = alpha7_kl2 ∘ π then
          (pairEps u v : ℝ) * pauliCoeff P u * pauliCoeff P v * pauliCoeff P (pauliXor u v) else 0) =
        ((if pairTuple u v = (5, 0, 1, 1, 0) then Nat.factorial 5 else 0 : ℕ) : ℝ) *
          ((pairEps u v : ℝ) * pauliCoeff P u * pauliCoeff P v * pauliCoeff P (pauliXor u v)) := fun u v => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcount]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hstep2 u v]
    have hraw5 : (∑ u : PauliStr 7, ∑ v : PauliStr 7,
        ((if pairTuple u v = (5, 0, 1, 1, 0) then Nat.factorial 5 else 0 : ℕ) : ℝ) *
          ((pairEps u v : ℝ) * pauliCoeff P u * pauliCoeff P v * pauliCoeff P (pauliXor u v))) =
        ((Nat.factorial 5 : ℕ) : ℝ) * rawMoment P (5, 0, 1, 1, 0) := by
      rw [rawMoment, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [hraw5]
    have hnm := normMoment_eq_canonMoment7 P (t := (5, 0, 1, 1, 0)) (by decide) (by decide)
    unfold normMoment at hnm
    have hmn42 : multinom5 (5, 0, 1, 1, 0) = 42 := by decide
    rw [hmn42] at hnm
    have hraw_eq : rawMoment P (5, 0, 1, 1, 0) = 42 * canonMoment7 P (toC7 (5, 0, 1, 1, 0)) := by
      have h42 : (42 : ℝ) ≠ 0 := by norm_num
      have hnm' : rawMoment P (5, 0, 1, 1, 0) / (42 : ℝ) = canonMoment7 P (toC7 (5, 0, 1, 1, 0)) := by
        simpa using hnm
      exact (div_eq_iff h42).mp hnm' |>.trans (mul_comm _ _)
    rw [hraw_eq]
    have h75 : ((Nat.factorial 5 : ℕ) : ℝ) * 42 = ((Nat.factorial 7 : ℕ) : ℝ) := by norm_num [Nat.factorial]
    rw [← mul_assoc, h75]
  rw [hsum] at hsum_pi
  have hfac : ((Nat.factorial 7 : ℕ) : ℝ) ≠ 0 := by norm_num [Nat.factorial]
  have hdiv : ((K : ℝ) ^ 2) *
      (∑ t ∈ allEven7, (polyCoeffRe rCYQ alpha7_kl2 t : ℝ) * normMoment P t) =
      canonMoment7 P (toC7 (5, 0, 1, 1, 0)) := by
    have h1 : ((Nat.factorial 7 : ℕ) : ℝ) * (((K : ℝ) ^ 2) *
        ∑ t ∈ allEven7, (polyCoeffRe rCYQ alpha7_kl2 t : ℝ) * normMoment P t) =
        ((Nat.factorial 7 : ℕ) : ℝ) * canonMoment7 P (toC7 (5, 0, 1, 1, 0)) := by
      rw [← hsum_pi]; simp only [normMoment3_self_eq_normMoment]; ring
    exact mul_left_cancel₀ hfac h1
  have hgrp := sum_group_by_canon allEven7 toC7 canonTuple7 (by decide)
    (fun t ht => let ⟨h7, hev⟩ := allEven7_props ht; canonTuple7_toC7 h7 hev)
    (fun t => (polyCoeffRe rCYQ alpha7_kl2 t : ℝ))
    (fun t => normMoment P t)
    (fun t ht => normMoment_canonize5 P (t := t) (allEven7_props ht).2)
  rw [← hdiv]
  exact congr_arg (((K : ℝ) ^ 2) * ·) hgrp.symm

end OqpA49
