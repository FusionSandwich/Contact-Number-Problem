import PaperBCompletion.ActualConeClipEmitterCore
import PaperBCompletion.ActualConeClipping

/-! The all-sign finite emitter covers exactly the existing actual ray cone.
Lists can be clipped repeatedly, retaining zero/lower-dimensional outputs. -/
namespace Erdos1084.PaperBCompletion
noncomputable section

def actualTriangleConeEmittedUnion : List (QuadPt × QuadPt × QuadPt) → Set QuadPt
  | [] => ∅
  | t::ts => triangleRayCone t.1 t.2.1 t.2.2 ∪ actualTriangleConeEmittedUnion ts

theorem actualTriangleConeEmittedUnion_eq_generic (ts : List (QuadPt × QuadPt × QuadPt)) :
    actualTriangleConeEmittedUnion ts=coneClipEmittedUnion ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change triangleRayCone t.1 t.2.1 t.2.2 ∪ actualTriangleConeEmittedUnion ts=
      nonnegativeThreeCone t.1 t.2.1 t.2.2 ∪ coneClipEmittedUnion ts
    rw [ih]
    rfl

theorem actualTriangleRayCone_clip_emit (L : QuadPt →ₗ[ℝ] ℝ) (a b c : QuadPt) :
    actualTriangleConeEmittedUnion (coneClipEmit L a b c)=
      triangleRayCone a b c ∩ {p | 0≤L p} := by
  rw [actualTriangleConeEmittedUnion_eq_generic]
  exact coneClipEmit_union L a b c

theorem actualTriangleRayCone_clip_emit_length (L : QuadPt →ₗ[ℝ] ℝ) (a b c : QuadPt) :
    (coneClipEmit L a b c).length≤2 := coneClipEmit_length L a b c

theorem actualTriangleCone_clip_list (L : QuadPt →ₗ[ℝ] ℝ)
    (ts : List (QuadPt × QuadPt × QuadPt)) :
    actualTriangleConeEmittedUnion (coneClipEmitList L ts)=
      actualTriangleConeEmittedUnion ts ∩ {p | 0≤L p} := by
  rw [actualTriangleConeEmittedUnion_eq_generic,actualTriangleConeEmittedUnion_eq_generic]
  exact coneClipEmitList_union L ts

theorem actualTriangleRayCone_clip_pos_zero_neg (L : QuadPt →ₗ[ℝ] ℝ) (a b c : QuadPt)
    (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    triangleRayCone a b c ∩ {p | 0≤L p}=triangleRayCone a b (coneClipCrossing L a c) :=
  nonnegativeThreeCone_clip_pos_zero_neg L a b c ha hb hc

theorem actualTriangleRayCone_clip_pos_zero_neg_negative (L : QuadPt →ₗ[ℝ] ℝ) (a b c : QuadPt)
    (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    triangleRayCone a b c ∩ {p | L p≤0}=triangleRayCone c b (coneClipCrossing L a c) :=
  nonnegativeThreeCone_clip_neg_zero_pos L a b c ha hb hc

theorem actualTriangleRayCone_clip_nonpos (L : QuadPt →ₗ[ℝ] ℝ) (a b c : QuadPt)
    (ha : L a≤0) (hb : L b≤0) (hc : L c≤0) :
    triangleRayCone a b c ∩ {p | 0≤L p}=
      triangleRayCone (coneClipZeroGenerator L a) (coneClipZeroGenerator L b)
        (coneClipZeroGenerator L c) := nonnegativeThreeCone_clip_nonpos L a b c ha hb hc

#print axioms actualTriangleRayCone_clip_emit
#print axioms actualTriangleRayCone_clip_emit_length
#print axioms actualTriangleCone_clip_list
#print axioms actualTriangleRayCone_clip_pos_zero_neg_negative
end
end Erdos1084.PaperBCompletion
