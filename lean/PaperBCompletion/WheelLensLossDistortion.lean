import PaperBCompletion.WheelLensLossFan
import PaperBCompletion.WheelLensLossCaseGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-! Continuous distortion alternatives on actual closed five-fans.
The vectors are actual unit directions at a paid original centre; hub is
one of those directions, not a replacement paid centre. Construction of
these local data from a marked face and eligible-pair funding are external. -/
namespace Erdos1084.PaperBCompletion
open Set
open scoped RealInnerProductSpace BigOperators

structure ActualClosedWheelFan where
  hub : QuadPt
  ray : Fin 5 → QuadPt
  hub_unit : ‖hub‖=1
  ray_unit : ∀ i,‖ray i‖=1
  spoke_bounds : ∀ i,(1/3 : ℝ)≤⟪hub,ray i⟫ ∧ ⟪hub,ray i⟫≤1/2
  rim_bounds : ∀ i,(1/3 : ℝ)≤⟪ray i,ray (i+1)⟫ ∧ ⟪ray i,ray (i+1)⟫≤1/2
  closed : ∑ i : Fin 5,actualTriangleAngle hub (ray i) (ray (i+1))=2*Real.pi

noncomputable def ActualClosedWheelFan.spoke (F : ActualClosedWheelFan) (i : Fin 5) : ℝ := ⟪F.hub,F.ray i⟫
noncomputable def ActualClosedWheelFan.rim (F : ActualClosedWheelFan) (i : Fin 5) : ℝ := ⟪F.ray i,F.ray (i+1)⟫
noncomputable def ActualClosedWheelFan.turn (F : ActualClosedWheelFan) (i : Fin 5) : ℝ := actualTriangleAngle F.hub (F.ray i) (F.ray (i+1))

theorem wheel_five_pair_table_sum (a b : ℝ) (i j : Fin 5) (hne : i≠j) :
    (∑ k : Fin 5,if k=i ∨ k=j then a else b)=2*a+3*b := by
  rw [Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at hne ⊢ <;> ring

set_option maxHeartbeats 800000 in
theorem wheel_five_upper_table_sum (a b c t : ℝ) (i j : Fin 5) :
    (∑ k : Fin 5,if k=i ∨ k+1=i then (if k=j then b else a) else (if k=j then c else t))=
      if j=i ∨ j+1=i then 3*t+a+b else 2*t+2*a+c := by
  rw [Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] <;> ring

theorem actual_fan_turn_contact_le (F : ActualClosedWheelFan) (i : Fin 5) (hq : F.rim i=1/2) :
    F.turn i≤triangleThreshold := by
  have hh := actual_wheel_turn_cos_ge F.hub (F.ray i) (F.ray (i+1)) F.hub_unit
    (F.ray_unit i) (F.ray_unit (i+1)) (F.spoke_bounds i).1 (F.spoke_bounds i).2
    (F.spoke_bounds (i+1)).1 (F.spoke_bounds (i+1)).2 (F.rim_bounds i).1 (F.rim_bounds i).2
  change (4*F.rim i-1)/3≤Real.cos (F.turn i) at hh
  rw [hq] at hh
  norm_num at hh
  exact actual_wheel_angle_le_of_cos_ge _ _ _ (1/3) (by norm_num) (by norm_num) hh

theorem actual_fan_turn_general_le (F : ActualClosedWheelFan) (i : Fin 5) :
    F.turn i≤wheelRimAngle := by
  have hh := actual_wheel_turn_cos_ge F.hub (F.ray i) (F.ray (i+1)) F.hub_unit
    (F.ray_unit i) (F.ray_unit (i+1)) (F.spoke_bounds i).1 (F.spoke_bounds i).2
    (F.spoke_bounds (i+1)).1 (F.spoke_bounds (i+1)).2 (F.rim_bounds i).1 (F.rim_bounds i).2
  have hc : (1/9 : ℝ)≤Real.cos (actualTriangleAngle F.hub (F.ray i) (F.ray (i+1))) := by
    linarith only [hh,(F.rim_bounds i).1]
  exact actual_wheel_angle_le_of_cos_ge _ _ _ (1/9) (by norm_num) (by norm_num) hc

theorem actual_fan_unit_spokes_turn_cos (F : ActualClosedWheelFan)
    (hsp : ∀ i,F.spoke i=1/2) (i : Fin 5) :
    Real.cos (F.turn i)=(4*F.rim i-1)/3 := by
  rw [ActualClosedWheelFan.turn,actualTriangleAngle_cos _ _ _ F.hub_unit (F.ray_unit i) (F.ray_unit (i+1))]
  change wheelTurnCos (F.spoke i) (F.spoke (i+1)) (F.rim i)=(4*F.rim i-1)/3
  rw [hsp i,hsp (i+1),wheelTurnCos_unit_spokes]

theorem actual_fan_unit_spokes_turn_ge (F : ActualClosedWheelFan)
    (hsp : ∀ i,F.spoke i=1/2) (i : Fin 5) : triangleThreshold≤F.turn i := by
  have hc : Real.cos (F.turn i)≤(1/3 : ℝ) := by
    rw [actual_fan_unit_spokes_turn_cos F hsp i]
    have hu : F.rim i≤1/2 := (F.rim_bounds i).2
    linarith only [hu]
  exact actual_wheel_angle_ge_of_cos_le _ _ _ (1/3) (by norm_num) (by norm_num) hc

theorem actual_fan_low_rim_turn_ge (F : ActualClosedWheelFan)
    (hsp : ∀ i,F.spoke i=1/2) (i : Fin 5) (hq : F.rim i≤3/8) :
    Real.arccos (1/6 : ℝ)≤F.turn i := by
  have hc : Real.cos (F.turn i)≤(1/6 : ℝ) := by
    rw [actual_fan_unit_spokes_turn_cos F hsp i]
    linarith only [hq]
  exact actual_wheel_angle_ge_of_cos_le _ _ _ (1/6) (by norm_num) (by norm_num) hc

/-- With contact spokes, two distinct low-product rims contradict actual
closure. Thus a two-rim distortion pattern has a rim product above 3/8. -/
theorem actual_fan_two_low_rims_impossible (F : ActualClosedWheelFan)
    (hsp : ∀ i,F.spoke i=1/2) (i j : Fin 5) (hne : i≠j)
    (hi : F.rim i≤3/8) (hj : F.rim j≤3/8) : False := by
  have hs : (∑ k : Fin 5,if k=i ∨ k=j then Real.arccos (1/6 : ℝ) else triangleThreshold)≤∑ k : Fin 5,F.turn k := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases hh : k=i ∨ k=j
    · rw [if_pos hh]
      rcases hh with rfl|rfl
      · exact actual_fan_low_rim_turn_ge F hsp _ hi
      · exact actual_fan_low_rim_turn_ge F hsp _ hj
    · rw [if_neg hh]
      exact actual_fan_unit_spokes_turn_ge F hsp k
  rw [wheel_five_pair_table_sum _ _ i j hne] at hs
  rw [show (∑ k : Fin 5,F.turn k)=2*Real.pi from F.closed] at hs
  linarith only [hs,wheel_two_rims_angle_gt]

theorem actual_fan_low_spoke_contact_le (F : ActualClosedWheelFan) (i k : Fin 5)
    (hi : F.spoke i≤3/8) (hk : k=i ∨ k+1=i) (hq : F.rim k=1/2) :
    F.turn k≤wheelSpokeAngle := by
  rcases hk with hk|hk
  · have hp : ⟪F.hub,F.ray k⟫≤3/8 := by change F.spoke k≤3/8; simpa only [hk] using hi
    exact actual_wheel_low_product_spoke_contact_turn _ _ _ F.hub_unit (F.ray_unit k) (F.ray_unit (k+1))
      (F.spoke_bounds k).1 (F.spoke_bounds k).2 (F.spoke_bounds (k+1)).1 (F.spoke_bounds (k+1)).2 hq hp
  · have hp : ⟪F.hub,F.ray (k+1)⟫≤3/8 := by change F.spoke (k+1)≤3/8; simpa only [hk] using hi
    have ht := actual_wheel_low_product_spoke_contact_turn F.hub (F.ray (k+1)) (F.ray k)
      F.hub_unit (F.ray_unit (k+1)) (F.ray_unit k)
      (F.spoke_bounds (k+1)).1 (F.spoke_bounds (k+1)).2 (F.spoke_bounds k).1 (F.spoke_bounds k).2
      (by rw [real_inner_comm]; exact hq) hp
    simpa only [ActualClosedWheelFan.turn,actualTriangleAngle,InnerProductGeometry.angle_comm] using ht

theorem actual_fan_low_spoke_general_le (F : ActualClosedWheelFan) (i k : Fin 5)
    (hi : F.spoke i≤3/8) (hk : k=i ∨ k+1=i) : F.turn k≤wheelIncidentAngle := by
  rcases hk with hk|hk
  · have hp : ⟪F.hub,F.ray k⟫≤3/8 := by change F.spoke k≤3/8; simpa only [hk] using hi
    exact actual_wheel_low_product_spoke_general_turn _ _ _ F.hub_unit (F.ray_unit k) (F.ray_unit (k+1))
      (F.spoke_bounds k).1 (F.spoke_bounds k).2 (F.spoke_bounds (k+1)).1 (F.spoke_bounds (k+1)).2
      (F.rim_bounds k).1 (F.rim_bounds k).2 hp
  · have hp : ⟪F.hub,F.ray (k+1)⟫≤3/8 := by change F.spoke (k+1)≤3/8; simpa only [hk] using hi
    have ht := actual_wheel_low_product_spoke_general_turn F.hub (F.ray (k+1)) (F.ray k)
      F.hub_unit (F.ray_unit (k+1)) (F.ray_unit k)
      (F.spoke_bounds (k+1)).1 (F.spoke_bounds (k+1)).2 (F.spoke_bounds k).1 (F.spoke_bounds k).2
      (by simpa only [real_inner_comm] using (F.rim_bounds k).1)
      (by simpa only [real_inner_comm] using (F.rim_bounds k).2) hp
    simpa only [ActualClosedWheelFan.turn,actualTriangleAngle,InnerProductGeometry.angle_comm] using ht

/-- If only one rim can fail to be a contact, every spoke product exceeds
3/8. This covers both incident and nonincident spoke/rim patterns. -/
theorem actual_fan_single_noncontact_rim_spokes_gt (F : ActualClosedWheelFan) (j : Fin 5)
    (hrim : ∀ k,k≠j → F.rim k=1/2) (i : Fin 5) : (3/8 : ℝ)<F.spoke i := by
  by_contra hn
  have hi : F.spoke i≤3/8 := le_of_not_gt hn
  have hs : (∑ k : Fin 5,F.turn k)≤
      ∑ k : Fin 5,if k=i ∨ k+1=i then (if k=j then wheelIncidentAngle else wheelSpokeAngle)
        else (if k=j then wheelRimAngle else triangleThreshold) := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases hinc : k=i ∨ k+1=i
    · rw [if_pos hinc]
      by_cases hkj : k=j
      · rw [if_pos hkj]; exact actual_fan_low_spoke_general_le F i k hi hinc
      · rw [if_neg hkj]; exact actual_fan_low_spoke_contact_le F i k hi hinc (hrim k hkj)
    · rw [if_neg hinc]
      by_cases hkj : k=j
      · rw [if_pos hkj]; exact actual_fan_turn_general_le F k
      · rw [if_neg hkj]; exact actual_fan_turn_contact_le F k (hrim k hkj)
  rw [wheel_five_upper_table_sum] at hs
  rw [show (∑ k : Fin 5,F.turn k)=2*Real.pi from F.closed] at hs
  split_ifs at hs with hinc
  · linarith only [hs,wheel_incident_angle_lt]
  · linarith only [hs,wheel_nonincident_angle_lt]

theorem wheel_five_single_table_sum (a b : ℝ) (j : Fin 5) :
    (∑ k : Fin 5,if k=j then a else b)=a+4*b := by
  rw [Fin.sum_univ_five]
  fin_cases j <;> simp [Fin.ext_iff] <;> ring

/-- This also excludes one-spoke-only and two-spoke-only distortions. -/
theorem actual_fan_all_contact_rims_impossible (F : ActualClosedWheelFan)
    (hrim : ∀ i,F.rim i=1/2) : False := by
  have hs := actual_five_fan_opening_budget F.hub F.ray F.hub_unit F.ray_unit
    F.spoke_bounds F.rim_bounds F.closed
  change wheelLossEta≤∑ i : Fin 5,wheelRimOpening (F.rim i) at hs
  simp only [hrim] at hs
  norm_num [wheelRimOpening,triangleThreshold] at hs
  exact (not_le_of_gt wheelLossEta_pos) hs

/-- The one-rim distortion has the exact actual product 11/27, derived
from actual closure rather than a supplied rigid registration. -/
theorem actual_fan_one_rim_product (F : ActualClosedWheelFan) (j : Fin 5)
    (hsp : ∀ i,F.spoke i=1/2) (hrim : ∀ k,k≠j → F.rim k=1/2) :
    F.rim j=(11/27 : ℝ) := by
  have he (k : Fin 5) : F.turn k=if k=j then F.turn j else triangleThreshold := by
    by_cases hk : k=j
    · simp [hk]
    · rw [if_neg hk]
      exact le_antisymm (actual_fan_turn_contact_le F k (hrim k hk)) (actual_fan_unit_spokes_turn_ge F hsp k)
  have hsum : (∑ k : Fin 5,F.turn k)=F.turn j+4*triangleThreshold := by
    calc
      (∑ k : Fin 5,F.turn k)=∑ k : Fin 5,if k=j then F.turn j else triangleThreshold := Finset.sum_congr rfl (fun k hk => he k)
      _ = F.turn j+4*triangleThreshold := wheel_five_single_table_sum _ _ j
  have hangle : F.turn j=2*Real.pi-4*triangleThreshold := by
    rw [show (∑ k : Fin 5,F.turn k)=2*Real.pi from F.closed] at hsum
    linarith only [hsum]
  have hc := actual_fan_unit_spokes_turn_cos F hsp j
  rw [hangle,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,wheel_cos_four_threshold] at hc
  nlinarith only [hc]

#print axioms actual_fan_all_contact_rims_impossible
#print axioms actual_fan_one_rim_product
#print axioms actual_fan_two_low_rims_impossible
#print axioms actual_fan_single_noncontact_rim_spokes_gt
end Erdos1084.PaperBCompletion
