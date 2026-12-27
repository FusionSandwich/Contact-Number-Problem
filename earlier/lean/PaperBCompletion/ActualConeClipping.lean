import PaperBCompletion.ActualConeClippingCore
import PaperBCompletion.SphericalTriangleMeasureGeometry

/-! Exact bridge to the already used actual nonnegative three-ray cone.
These clipping identities allow zero/dependent rays and impose no sphere data. -/
namespace Erdos1084.PaperBCompletion

theorem nonnegativeThreeCone_eq_triangleRayCone (a b c : QuadPt) :
    nonnegativeThreeCone a b c=triangleRayCone a b c := rfl

theorem actualTriangleRayCone_clip_two_pos (L : QuadPt →ₗ[ℝ] ℝ) (a b c : QuadPt)
    (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    triangleRayCone a b c ∩ {p | 0≤L p} =
      triangleRayCone a b (coneClipCrossing L a c) ∪
        triangleRayCone b (coneClipCrossing L a c) (coneClipCrossing L b c) :=
  nonnegativeThreeCone_clip_two_pos L a b c ha hb hc

theorem actualTriangleRayCone_clip_one_pos (L : QuadPt →ₗ[ℝ] ℝ) (a b c : QuadPt)
    (ha : 0<L a) (hb : L b<0) (hc : L c<0) :
    triangleRayCone a b c ∩ {p | 0≤L p} =
      triangleRayCone a (coneClipCrossing L a b) (coneClipCrossing L a c) :=
  nonnegativeThreeCone_clip_one_pos L a b c ha hb hc

#print axioms actualTriangleRayCone_clip_two_pos
#print axioms actualTriangleRayCone_clip_one_pos
end Erdos1084.PaperBCompletion
