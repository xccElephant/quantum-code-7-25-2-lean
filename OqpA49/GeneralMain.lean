import OqpA49.BoxCerts.Box00
import OqpA49.BoxCerts.Box01
import OqpA49.BoxCerts.Box02
import OqpA49.BoxCerts.Box03
import OqpA49.BoxCerts.Box04
import OqpA49.BoxCerts.Box05
import OqpA49.BoxCerts.Box06
import OqpA49.BoxCerts.Box07
import OqpA49.BoxCerts.Box08
import OqpA49.BoxCerts.Box09
import OqpA49.BoxCerts.Box10
import OqpA49.BoxCerts.Box11
import OqpA49.BoxCerts.Box12
import OqpA49.BoxCerts.Box13
import OqpA49.BoxCerts.Box14
import OqpA49.BoxCerts.Box15
import OqpA49.BoxCerts.Box16
import OqpA49.BoxCerts.Box17
import OqpA49.BoxCerts.Box18
import OqpA49.BoxCerts.Box19
import OqpA49.BoxCerts.Box20
import OqpA49.BoxCerts.Box21
import OqpA49.BoxCerts.Box22
import OqpA49.BoxCerts.Box23
import OqpA49.BoxCerts.Box24
import OqpA49.BoxCerts.Box25
import OqpA49.BoxCerts.Box26
import OqpA49.BoxCerts.Box27
import OqpA49.BoxCerts.Box28
import OqpA49.BoxCerts.Box29
import OqpA49.BoxCerts.Box30
import OqpA49.BoxCerts.Box31
import OqpA49.BoxCerts.Box32
import OqpA49.BoxCerts.Box33
import OqpA49.BoxCerts.Box34
import OqpA49.BoxCerts.Box35
import OqpA49.BoxCerts.Box36
import OqpA49.BoxCerts.Box37

/-!
# Unconditional General Upper Bound `K_max(7, 2) ≤ 25` (OQP A49)

Combines:
1. All 38 kernel-verified Phase-2 375-variable Terwilliger dual SDP box certificates
   (`box00_no_code` .. `box37_no_code`),
2. The kernel-verified zero-gap 2D rational tiling (`tiling_38_boxes_complete`),
3. The Phase-1 low-impurity (`≤ 3/100`) and high-impurity (`≥ 16/100`) exclusions and Rains
   Theorem 2 Bloch-norm bound (`k26_in_phase2Boxes`, `general_upper_bound_of_boxes`),
4. Rains's explicit pure `((7, 24, 2))_2` code (`pure_lower_bound`),

to establish the **unconditional** theorem for ALL arbitrary (possibly impure, degenerate,
non-additive, asymmetric) 7-qubit distance-2 quantum error-correcting codes:

  `24 ≤ K_max(7, 2) ≤ 25` (`general_code_bounds`), and in particular `¬ ExistsQuantumCode 7 26`.
-/

namespace OqpA49

/-- Every one of the 38 Phase-2 boxes in `phase2Boxes3200` is infeasible for `((7, 26, 2))_2`. -/
theorem phase2Boxes3200_infeasible :
    ∀ bx ∈ phase2Boxes3200, ∀ P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ, ¬ CodeInBox bx P := by
  intro bx hbx
  have hlist : phase2Boxes3200 =
      [ box00Spec, box01Spec, box02Spec, box03Spec, box04Spec, box05Spec, box06Spec, box07Spec,
        box08Spec, box09Spec, box10Spec, box11Spec, box12Spec, box13Spec, box14Spec, box15Spec,
        box16Spec, box17Spec, box18Spec, box19Spec, box20Spec, box21Spec, box22Spec, box23Spec,
        box24Spec, box25Spec, box26Spec, box27Spec, box28Spec, box29Spec, box30Spec, box31Spec,
        box32Spec, box33Spec, box34Spec, box35Spec, box36Spec, box37Spec ] := rfl
  rw [hlist] at hbx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbx
  rcases hbx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact box00_no_code
  · exact box01_no_code
  · exact box02_no_code
  · exact box03_no_code
  · exact box04_no_code
  · exact box05_no_code
  · exact box06_no_code
  · exact box07_no_code
  · exact box08_no_code
  · exact box09_no_code
  · exact box10_no_code
  · exact box11_no_code
  · exact box12_no_code
  · exact box13_no_code
  · exact box14_no_code
  · exact box15_no_code
  · exact box16_no_code
  · exact box17_no_code
  · exact box18_no_code
  · exact box19_no_code
  · exact box20_no_code
  · exact box21_no_code
  · exact box22_no_code
  · exact box23_no_code
  · exact box24_no_code
  · exact box25_no_code
  · exact box26_no_code
  · exact box27_no_code
  · exact box28_no_code
  · exact box29_no_code
  · exact box30_no_code
  · exact box31_no_code
  · exact box32_no_code
  · exact box33_no_code
  · exact box34_no_code
  · exact box35_no_code
  · exact box36_no_code
  · exact box37_no_code

/-- **Unconditional Impossibility of General `((7, 26, 2))_2` Quantum Codes**:
No arbitrary (pure or impure, degenerate, non-additive, asymmetric) `((7, 26, 2))_2` quantum
error-correcting code exists. -/
theorem no_general_7_26_2 : ¬ ExistsQuantumCode 7 26 := by
  rintro ⟨P, hP⟩
  obtain ⟨bx, hbx, hcode⟩ := k26_in_phase2Boxes P hP
  exact phase2Boxes3200_infeasible bx hbx P hcode

/-- **Unconditional General Upper Bound (`K_max(7, 2) ≤ 25`)**:
Every arbitrary `((7, K, 2))_2` quantum code satisfies `K ≤ 25`, shattering the 27-year-old
Rains 1999 bound `K_max(7, 2) ≤ 26`. -/
theorem general_upper_bound : ∀ K : ℕ, ExistsQuantumCode 7 K → K ≤ 25 :=
  general_upper_bound_of_boxes phase2Boxes3200_infeasible

/-- **Unconditional Combined General Bounds (`24 ≤ K_max(7, 2) ≤ 25`)**. -/
theorem general_code_bounds :
    ExistsQuantumCode 7 24 ∧ ∀ K : ℕ, ExistsQuantumCode 7 K → K ≤ 25 :=
  ⟨⟨pure_lower_bound.choose, pure_lower_bound.choose_spec.toCode⟩, general_upper_bound⟩

end OqpA49
