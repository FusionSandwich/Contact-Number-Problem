import PaperBCompletion.ActualProperTriangleMeasure
import PaperBCompletion.TriangleJointComplete

/-! True tangent angles in the generic measured refinement-triangle formula.
Reuses the already qualified actual tangent norm/cosine identities. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem actual_unit_triangle_angle_eq_corner (u v w : Pt)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) :
    actualTriangleAngle u v w=triangleCornerAngle ⟪v,w⟫ ⟪u,v⟫ ⟪u,w⟫ := by
  have h0 : 0≤actualTriangleAngle u v w := InnerProductGeometry.angle_nonneg _ _
  have hpi : actualTriangleAngle u v w≤Real.pi := InnerProductGeometry.angle_le_pi _ _
  calc
    _=Real.arccos (Real.cos (actualTriangleAngle u v w)) := (Real.arccos_cos h0 hpi).symm
    _=_ := by rw [actualTriangleAngle_cos u v w hu hv hw];rfl

/-- Measured Girard with the three actual intrinsic tangent angles of the
constructed proper unit triangle, not supplied or canonical angle data. -/
theorem actual_proper_triangle_intrinsic_girard {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    solidAngle.real (sphericalMinorTriangle a b c)=
      actualTriangleAngle a b c+actualTriangleAngle b a c+actualTriangleAngle c a b-Real.pi := by
  have H := actual_proper_triangle_girard h
  have A := actual_unit_triangle_angle_eq_corner a b c h.norm_a h.norm_b h.norm_c
  have B := actual_unit_triangle_angle_eq_corner b a c h.norm_b h.norm_a h.norm_c
  have C := actual_unit_triangle_angle_eq_corner c a b h.norm_c h.norm_a h.norm_b
  rw [real_inner_comm a b] at B
  rw [real_inner_comm a c,real_inner_comm b c] at C
  rw [triangleCornerAngle_swap_spokes ⟪b,c⟫ ⟪a,b⟫ ⟪a,c⟫] at A
  rw [triangleCornerAngle_swap_spokes ⟪a,c⟫ ⟪a,b⟫ ⟪b,c⟫] at B
  linarith only [H,A,B,C]

#print axioms actual_unit_triangle_angle_eq_corner
#print axioms actual_proper_triangle_intrinsic_girard
end
end Erdos1084.PaperBCompletion
