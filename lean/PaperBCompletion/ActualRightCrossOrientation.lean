import PaperBCompletion.ActualRightCrossOrientationCore
import PaperBCompletion.ActualOrientedAngles

/-! Exact ambient signs of the cross direction in the proved determinant-one
tangent frames. No tangent, sector or favorable orientation premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

theorem rightCross_oriented_frame_inverse (u v : Pt) (hu : ‖u‖=1) :
    (orientedTangentFrame u).symm (rightTransportCross u v) =
      rightTransportCross (EuclideanSpace.single 0 1) ((orientedTangentFrame u).symm v) := by
  apply (orientedTangentFrame u).injective
  rw [(orientedTangentFrame u).apply_symm_apply,
    rightCross_isometry_covariance _ (orientedTangentFrame_det u),
    orientedTangentFrame_axis u hu,(orientedTangentFrame u).apply_symm_apply]

theorem rightCross_orientedTangentComplex_left (u v : Pt) (hu : ‖u‖=1) :
    orientedTangentComplex u (rightTransportCross u v) =
      Complex.I * orientedTangentComplex u v := by
  unfold orientedTangentComplex
  rw [rightCross_oriented_frame_inverse u v hu]
  apply Complex.ext <;>
    simp [rightTransportCross,quadCoord,PiLp.single_apply]

theorem rightCross_orientedTangentComplex_neg (u q : Pt) :
    orientedTangentComplex u (-q) = -orientedTangentComplex u q := by
  apply Complex.ext <;> simp [orientedTangentComplex]

theorem rightCross_orientedTangentComplex_right (u v : Pt) (hv : ‖v‖=1) :
    orientedTangentComplex v (rightTransportCross u v) =
      -Complex.I * orientedTangentComplex v u := by
  rw [rightCross_antisymm,rightCross_orientedTangentComplex_neg,
    rightCross_orientedTangentComplex_left v u hv]
  ring

#print axioms rightCross_oriented_frame_inverse
#print axioms rightCross_orientedTangentComplex_left
#print axioms rightCross_orientedTangentComplex_right
end
end Erdos1084.PaperBCompletion
