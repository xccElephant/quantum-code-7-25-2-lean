import OqpA49.LowerBound
import OqpA49.CertPure26
import OqpA49.CertGeneralLow26
import OqpA49.CertGeneralHigh26

/-!
# Main Formal Theorems for OQP A49 (`((7, K, 2))_2` Quantum Error-Correcting Codes)

Collects the end-to-end, first-principles, zero-`sorry`, zero-custom-axiom theorems:

1. `pure_lower_bound : ExistsPureQuantumCode 7 24`
   (Rains 1999 explicit 22-term pure `((7, 24, 2))_2` projector verified in exact `ℤ[i]` Pauli algebra).
2. `rains_upper_bound : ∀ K, ExistsQuantumCode 7 K → K ≤ 26`
   (Rains 1999 Theorem 2 shadow-bound proof for all arbitrary impure/non-additive codes).
3. `no_pure_7_26_2 : ¬ ExistsPureQuantumCode 7 26`
   (Shatters the 27-year-old `K_pure ≤ 26` bound via coupled 7-qubit + 6-qubit partial-trace
   Terwilliger 3-copy SDP + exact integer-cleared `L D Lᵀ` dual certificate).
4. `pure_upper_bound : ∀ K, ExistsPureQuantumCode 7 K → K ≤ 25`
   (Full pure-code upper bound combining `rains_upper_bound` and `no_pure_7_26_2`).
5. `rains_bloch_bound_26 : ∀ P, IsQuantumCode 7 26 P → ∑ j : Fin 7, blochNormSq P 26 j ≤ 1 / 31`
   (Exact Rains Theorem 2 Bloch-norm bound at `K = 26`).
6. `general_k26_no_low_impurity`:
   No arbitrary (possibly impure/non-additive) `((7, 26, 2))_2` code exists with
   `∀ j, blochNormSq P 26 j ≤ (3 / 100)^2`.
7. `general_k26_no_high_impurity`:
   No arbitrary (possibly impure/non-additive) `((7, 26, 2))_2` code exists with
   `∃ j, (16 / 100)^2 ≤ blochNormSq P 26 j`.
-/

namespace OqpA49

open scoped BigOperators

/-- **Breakthrough Theorem (Pure `K = 26` Impossibility)**:
No pure `((7, 26, 2))_2` quantum error-correcting code exists. -/
theorem no_pure_7_26_2 : ¬ ExistsPureQuantumCode 7 26 := by
  rintro ⟨P, hPure⟩
  have hbloch0 : ∀ j : Fin 7, blochNormSq P 26 j ≤ ((0 : ℝ) / 100) ^ 2 := by
    intro j
    have h0 : blochNormSq P 26 j = 0 := by
      unfold blochNormSq
      refine Finset.sum_eq_zero fun p _ => ?_
      have hp : pauliCoeff P (weight1Pauli j p) = 0 := by
        simp [pauliCoeff, hPure.pure _ (pauliWeight_weight1Pauli j p)]
      simp [hp]
    rw [h0]; norm_num
  exact dualCert56_sound certPure26 (by decide) certPure26_valid P hPure.toCode
    (fun _ => hPure) hbloch0 (fun h => by simp [certPure26] at h)

/-- **Main Pure-Code Upper Bound (`K_pure(7, 2) ≤ 25`)**:
Every pure `((7, K, 2))_2` quantum code satisfies `K ≤ 25` (breaking the 27-year-old
Rains 1999 / Anglès Munné–Huber 2026 record `24 ≤ K_pure ≤ 26`). -/
theorem pure_upper_bound (K : ℕ) (h : ExistsPureQuantumCode 7 K) : K ≤ 25 := by
  have hle26 : K ≤ 26 := rains_upper_bound K ⟨h.choose, h.choose_spec.toCode⟩
  by_contra hgt
  have h26 : K = 26 := by omega
  subst h26
  exact no_pure_7_26_2 h

/-- **Combined Pure-Code Bounds (`24 ≤ K_pure(7, 2) ≤ 25`)**. -/
theorem pure_code_bounds :
    ExistsPureQuantumCode 7 24 ∧ ∀ K : ℕ, ExistsPureQuantumCode 7 K → K ≤ 25 :=
  ⟨pure_lower_bound, pure_upper_bound⟩

/-- **General `K = 26` Low-Impurity Exclusion (`max_j ‖c⃗_j‖ ≤ 3/100`)**:
No arbitrary (possibly impure, degenerate, non-additive) `((7, 26, 2))_2` code exists with
`‖c⃗_j‖² ≤ (3 / 100)²` for all 7 qubits. -/
theorem general_k26_no_low_impurity (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (hP : IsQuantumCode 7 26 P)
    (hlow : ∀ j : Fin 7, blochNormSq P 26 j ≤ (3 / 100 : ℝ) ^ 2) : False :=
  dualCert56_sound certGeneralLow26 (by decide) certGeneralLow26_valid P hP
    (fun h => by simp [certGeneralLow26] at h)
    (by simpa [certGeneralLow26] using hlow)
    (fun h => by simp [certGeneralLow26] at h)

/-- **General `K = 26` High-Impurity Exclusion (`max_j ‖c⃗_j‖ ≥ 16/100`)**:
No arbitrary (possibly impure, degenerate, non-additive) `((7, 26, 2))_2` code exists with
`(16 / 100)² ≤ ‖c⃗_j‖²` on any qubit `j` (automatically combining `rains_bloch_bound_26`
`∑ ‖c⃗_j‖² ≤ 1/31 < (18/100)²` with the exact `[0.16, 0.18]` dual certificate). -/
theorem general_k26_no_high_impurity (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (hP : IsQuantumCode 7 26 P)
    (hhigh : ∃ j : Fin 7, (16 / 100 : ℝ) ^ 2 ≤ blochNormSq P 26 j) : False := by
  have hsum := rains_bloch_bound_26 P hP
  have hhi : ∀ j : Fin 7, blochNormSq P 26 j ≤ (18 / 100 : ℝ) ^ 2 := by
    intro j
    have hnn : ∀ i : Fin 7, 0 ≤ blochNormSq P 26 i := fun i =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : blochNormSq P 26 j ≤ ∑ i : Fin 7, blochNormSq P 26 i :=
      Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
    linarith [show (1 / 31 : ℝ) ≤ (18 / 100 : ℝ) ^ 2 by norm_num]
  exact dualCert56_sound certGeneralHigh26 (by decide) certGeneralHigh26_valid P hP
    (fun h => by simp [certGeneralHigh26] at h)
    (by simpa [certGeneralHigh26] using hhi)
    (fun _ => by simpa [certGeneralHigh26] using hhigh)

end OqpA49
