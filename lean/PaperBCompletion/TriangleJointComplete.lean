import PaperBCompletion.TriangleJointTwoHigh

/-! Full simultaneous canonical three-corner payment, with only the actual
closed cosine-cube assumptions. Actual solidAngle identification is separate. -/

namespace Erdos1084.PaperBCompletion

open Set

theorem triangle_two_high_payment (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2)
    (hA : triangleThreshold ≤ triangleCornerAngle x y z)
    (hB : triangleThreshold ≤ triangleCornerAngle y x z) :
    triangleBaseArea+cornerPayment (triangleCornerAngle x y z-triangleThreshold)+
      cornerPayment (triangleCornerAngle y x z-triangleThreshold) ≤ quadTriangleArea x y z := by
  let A := triangleCornerAngle x y z
  let B := triangleCornerAngle y x z
  let C := triangleCornerAngle z x y
  have hbA := triangleCornerAngle_bounds x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hbB := triangleCornerAngle_bounds y x z hy0 hy1 hx0 hx1 hz0 hz1
  have hAJ : A ∈ triangleHighDomain := ⟨hA,hbA.2.le⟩
  have hBJ : B ∈ triangleHighDomain := ⟨hB,hbB.2.le⟩
  have hdual := triangle_dual_cosine_law x y z hx0 hx1 hy0 hy1 hz0 hz1
  change Real.cos C+Real.cos A*Real.cos B = z*Real.sin A*Real.sin B at hdual
  have ha := triangle_high_trig_bounds A hAJ
  have hb := triangle_high_trig_bounds B hBJ
  have hsA : 0 ≤ Real.sin A := by linarith only [ha.2.1]
  have hsB : 0 ≤ Real.sin B := by linarith only [hb.2.1]
  have hprod := mul_nonneg (show 0 ≤ (1/2 : ℝ)-z by linarith only [hz1]) (mul_nonneg hsA hsB)
  have hcos : Real.cos C ≤ triangleHighCos A B := by
    unfold triangleHighCos
    nlinarith only [hdual,hprod]
  have hr := triangleHighCos_bounds A B hAJ hBJ
  have hc0 : Real.cos (triangleHighThird A B) = triangleHighCos A B :=
    Real.cos_arccos (by linarith only [hr.1]) (by linarith only [hr.2])
  have hCmem : C ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hC0mem : triangleHighThird A B ∈ Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hC : triangleHighThird A B ≤ C := by
    by_contra hn
    have hh := Real.strictAntiOn_cos hCmem hC0mem (lt_of_not_ge hn)
    rw [hc0] at hh
    linarith only [hcos,hh]
  have hf := triangleHighEnvelope_nonneg A B hAJ hBJ
  change 0 ≤ A+B+triangleHighThird A B-Real.pi-triangleBaseArea-
    cornerPayment (A-triangleThreshold)-cornerPayment (B-triangleThreshold) at hf
  have he := triangleArea_excess x y z hx0 hx1 hy0 hy1 hz0 hz1
  change quadTriangleArea x y z = A+B+C-Real.pi at he
  change triangleBaseArea+cornerPayment (A-triangleThreshold)+cornerPayment (B-triangleThreshold) ≤ _
  linarith only [hf,hC,he]

theorem triangleCornerAngle_swap_spokes (x y z : ℝ) :
    triangleCornerAngle x y z = triangleCornerAngle x z y := by
  have hd : triangleAngleDen y z = triangleAngleDen z y := by unfold triangleAngleDen; ring
  unfold triangleCornerAngle triangleAngleCos
  rw [hd,mul_comm y z]

theorem triangleArea_swap_first (x y z : ℝ) :
    quadTriangleArea x y z = quadTriangleArea y x z := by
  have hd : 1+x+y+z = 1+y+x+z := by ring
  rw [quadTriangleArea,quadTriangleArea,triangle_gram_swap_first x y z,hd]

theorem triangle_high_payment_le_excess (A : ℝ)
    (hA : triangleThreshold ≤ A) (hA1 : A ≤ Real.pi/2) :
    cornerPayment (A-triangleThreshold) ≤ A-triangleThreshold := by
  have hq : A-triangleThreshold ∈ cornerPaymentDomain := by
    constructor
    · exact sub_nonneg.mpr hA
    · linarith only [hA1]
  have hh := cornerPayment_le_third (A-triangleThreshold) hq
  have hp := sub_nonneg.mpr hA
  linarith only [hh,hp]

/-- Full simultaneous payment. No area, Girard, derivative, or favorable joint
inequality is supplied: every input below is only a closed actual cosine bound. -/
theorem triangle_joint_corner_inequality (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    triangleBaseArea+
      cornerPayment (max (triangleCornerAngle x y z-triangleThreshold) 0)+
      cornerPayment (max (triangleCornerAngle y x z-triangleThreshold) 0)+
      cornerPayment (max (triangleCornerAngle z x y-triangleThreshold) 0) ≤ quadTriangleArea x y z := by
  let A := triangleCornerAngle x y z
  let B := triangleCornerAngle y x z
  let C := triangleCornerAngle z x y
  let E := quadTriangleArea x y z
  change triangleBaseArea+cornerPayment (max (A-triangleThreshold) 0)+
    cornerPayment (max (B-triangleThreshold) 0)+cornerPayment (max (C-triangleThreshold) 0) ≤ E
  have hbase : triangleBaseArea ≤ E := triangleArea_cube_minimum x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hsA : triangleBaseArea+cornerPayment (A-triangleThreshold) ≤ E :=
    triangle_single_corner_payment x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hsB : triangleBaseArea+cornerPayment (B-triangleThreshold) ≤ E := by
    have hh := triangle_single_corner_payment y x z hy0 hy1 hx0 hx1 hz0 hz1
    rw [triangleArea_swap_first y x z] at hh
    exact hh
  have hsC : triangleBaseArea+cornerPayment (C-triangleThreshold) ≤ E := by
    have hh := triangle_single_corner_payment z x y hz0 hz1 hx0 hx1 hy0 hy1
    rw [triangleArea_swap_ends z x y,triangleArea_swap_first y x z] at hh
    exact hh
  have htAB (ha : triangleThreshold ≤ A) (hb : triangleThreshold ≤ B) :
      triangleBaseArea+cornerPayment (A-triangleThreshold)+cornerPayment (B-triangleThreshold) ≤ E :=
    triangle_two_high_payment x y z hx0 hx1 hy0 hy1 hz0 hz1 ha hb
  have htAC (ha : triangleThreshold ≤ A) (hc : triangleThreshold ≤ C) :
      triangleBaseArea+cornerPayment (A-triangleThreshold)+cornerPayment (C-triangleThreshold) ≤ E := by
    have hap : triangleThreshold ≤ triangleCornerAngle x z y := by
      rw [← triangleCornerAngle_swap_spokes x y z]
      exact ha
    have hh := triangle_two_high_payment x z y hx0 hx1 hz0 hz1 hy0 hy1 hap hc
    rw [← triangleCornerAngle_swap_spokes x y z,← triangleArea_swap_last x y z] at hh
    exact hh
  have htBC (hb : triangleThreshold ≤ B) (hc : triangleThreshold ≤ C) :
      triangleBaseArea+cornerPayment (B-triangleThreshold)+cornerPayment (C-triangleThreshold) ≤ E := by
    have hbp : triangleThreshold ≤ triangleCornerAngle y z x := by
      rw [← triangleCornerAngle_swap_spokes y x z]
      exact hb
    have hcp : triangleThreshold ≤ triangleCornerAngle z y x := by
      rw [← triangleCornerAngle_swap_spokes z x y]
      exact hc
    have hh := triangle_two_high_payment y z x hy0 hy1 hz0 hz1 hx0 hx1 hbp hcp
    rw [← triangleCornerAngle_swap_spokes y x z,← triangleCornerAngle_swap_spokes z x y,
      triangleArea_swap_ends y z x,← triangleArea_swap_last x y z] at hh
    exact hh
  by_cases hA : triangleThreshold ≤ A
  · rw [max_eq_left (sub_nonneg.mpr hA)]
    by_cases hB : triangleThreshold ≤ B
    · rw [max_eq_left (sub_nonneg.mpr hB)]
      by_cases hC : triangleThreshold ≤ C
      · rw [max_eq_left (sub_nonneg.mpr hC)]
        have hbA := triangleCornerAngle_bounds x y z hx0 hx1 hy0 hy1 hz0 hz1
        have hbB := triangleCornerAngle_bounds y x z hy0 hy1 hx0 hx1 hz0 hz1
        have hbC := triangleCornerAngle_bounds z x y hz0 hz1 hx0 hx1 hy0 hy1
        have hpA := triangle_high_payment_le_excess A hA hbA.2.le
        have hpB := triangle_high_payment_le_excess B hB hbB.2.le
        have hpC := triangle_high_payment_le_excess C hC hbC.2.le
        have he := triangleArea_excess x y z hx0 hx1 hy0 hy1 hz0 hz1
        change E = A+B+C-Real.pi at he
        unfold triangleBaseArea
        linarith only [he,hpA,hpB,hpC]
      · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hC).le)]
        simpa only [cornerPayment_zero,add_zero] using htAB hA hB
    · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hB).le)]
      by_cases hC : triangleThreshold ≤ C
      · rw [max_eq_left (sub_nonneg.mpr hC)]
        simpa only [cornerPayment_zero,add_zero] using htAC hA hC
      · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hC).le)]
        simpa only [cornerPayment_zero,add_zero] using hsA
  · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hA).le)]
    by_cases hB : triangleThreshold ≤ B
    · rw [max_eq_left (sub_nonneg.mpr hB)]
      by_cases hC : triangleThreshold ≤ C
      · rw [max_eq_left (sub_nonneg.mpr hC)]
        simpa only [cornerPayment_zero,add_zero] using htBC hB hC
      · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hC).le)]
        simpa only [cornerPayment_zero,add_zero] using hsB
    · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hB).le)]
      by_cases hC : triangleThreshold ≤ C
      · rw [max_eq_left (sub_nonneg.mpr hC)]
        simpa only [cornerPayment_zero,add_zero] using hsC
      · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hC).le)]
        simpa only [cornerPayment_zero,add_zero] using hbase

#print axioms triangle_two_high_payment
#print axioms triangle_joint_corner_inequality

end Erdos1084.PaperBCompletion
