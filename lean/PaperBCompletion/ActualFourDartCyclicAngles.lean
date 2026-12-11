import PaperBCompletion.ActualShortTriangleRegionsAngles

/-! Every actual original cyclic gap dominates the intrinsic shorter
rim angle, including wrap gaps and full turns. No selected-sector or
convex-corner registration is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem fourDart_cyclic_end_tangent {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (i : DartAngleIndex u) :
    dartAngularTangent (contactStarRay u) (dartCyclicSectorEnd u i)=
      dartAngularTangent (contactStarRay u) (dartAngleIndexValue u (dartNextAngleIndex i)) := by
  unfold dartCyclicSectorEnd
  split_ifs
  · rfl
  · exact rightTransportAngular_add_two_pi _ _

theorem fourDart_neighbor_tangent_polar {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v : ActualShortNeighbor u) :
    shortTangent (contactStarRay u) (contactStarRay v.val)=
      ‖shortTangent (contactStarRay u) (contactStarRay v.val)‖ •
        dartAngularTangent (contactStarRay u) (dartAngleIndexValue u (actualNeighborIndexEquiv hX u v)) := by
  have H := rightTransportTangent_polar _ _ (contactStarRay_norm u) (contactStarRay_norm v.val)
    v.property.2.le (contactStarRay_inner_le_half hX u v.val v.property.1)
  have HI := rightTransport_angle_index hX u v
  change dartAngleIndexValue u (actualNeighborIndexEquiv hX u v)=
    actualOrientedTangentAngle (contactStarRay u) (contactStarRay v.val) at HI
  rw [←HI] at H
  exact H

theorem fourDart_actual_gap_ge_intrinsic {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v w : ActualShortNeighbor u)
    (hrot : actualNeighborRotation hX u v=w) :
    actualTriangleAngle (contactStarRay u) (contactStarRay v.val) (contactStarRay w.val)≤
      dartCyclicSectorEnd u (actualNeighborIndexEquiv hX u v)-
        dartAngleIndexValue u (actualNeighborIndexEquiv hX u v) := by
  let i := actualNeighborIndexEquiv hX u v
  by_cases hpi : dartCyclicSectorEnd u i-dartAngleIndexValue u i≤Real.pi
  · have hv : 0<‖shortTangent (contactStarRay u) (contactStarRay v.val)‖ := by
      have H := shortTangent_norm_lower _ _ (contactStarRay_norm u) (contactStarRay_norm v.val)
        v.property.2.le (contactStarRay_inner_le_half hX u v.val v.property.1)
      linarith only [H]
    have hw : 0<‖shortTangent (contactStarRay u) (contactStarRay w.val)‖ := by
      have H := shortTangent_norm_lower _ _ (contactStarRay_norm u) (contactStarRay_norm w.val)
        w.property.2.le (contactStarRay_inner_le_half hX u w.val w.property.1)
      linarith only [H]
    have hidx : actualNeighborIndexEquiv hX u w=dartNextAngleIndex i := by
      have H := actualNeighborRotation_index hX u v
      rw [hrot,←dartNextAngleIndex_eq_finRotate] at H
      exact H
    have htv := fourDart_neighbor_tangent_polar hX u v
    have htw := fourDart_neighbor_tangent_polar hX u w
    rw [hidx,←fourDart_cyclic_end_tangent] at htw
    have Hangle : actualTriangleAngle (contactStarRay u) (contactStarRay v.val) (contactStarRay w.val)=
        dartCyclicSectorEnd u i-dartAngleIndexValue u i := by
      unfold actualTriangleAngle
      rw [htv,htw,InnerProductGeometry.angle_smul_left_of_pos _ _ hv,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hw]
      exact shortTriangle_angular_angle _ _ _ (sub_nonneg.mpr (dartCyclicSectorEnd_gt u i).le) hpi
    exact Hangle.le
  · exact (InnerProductGeometry.angle_le_pi _ _).trans (le_of_lt (lt_of_not_ge hpi))

#print axioms fourDart_neighbor_tangent_polar
#print axioms fourDart_actual_gap_ge_intrinsic
end
end Erdos1084.PaperBCompletion
