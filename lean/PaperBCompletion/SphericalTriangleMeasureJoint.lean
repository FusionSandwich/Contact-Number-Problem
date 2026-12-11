import PaperBCompletion.SphericalTriangleMeasureActual
import PaperBCompletion.TriangleJointComplete

/-! Actual unit-ray angle registration of the simultaneous canonical formula
bound. Rewriting the right-hand side into solidAngle needs the actual lune
evaluation; no such area identity is a premise in this module. -/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

theorem actualTriangleAngle_corner_tuple (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    actualTriangleAngle a b c = triangleCornerAngle ⟪b,c⟫ ⟪a,c⟫ ⟪a,b⟫ ∧
    actualTriangleAngle b a c = triangleCornerAngle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ ∧
    actualTriangleAngle c a b = triangleCornerAngle ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ := by
  constructor
  · rw [actualTriangleAngle_eq_corner a b c ha hb hc]
    exact triangleCornerAngle_swap_spokes _ _ _
  constructor
  · rw [actualTriangleAngle_eq_corner b a c hb ha hc,real_inner_comm a b]
    exact triangleCornerAngle_swap_spokes _ _ _
  · rw [actualTriangleAngle_eq_corner c a b hc ha hb,real_inner_comm a c,real_inner_comm b c]

/-- All three actual tangent-angle corner payments are bounded jointly by
the exact canonical atan expression for these very same actual rays. -/
theorem actual_triangle_formula_joint (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : (1/3 : ℝ) ≤ ⟪a,b⟫) (hab1 : ⟪a,b⟫ ≤ 1/2)
    (hac0 : (1/3 : ℝ) ≤ ⟪a,c⟫) (hac1 : ⟪a,c⟫ ≤ 1/2)
    (hbc0 : (1/3 : ℝ) ≤ ⟪b,c⟫) (hbc1 : ⟪b,c⟫ ≤ 1/2) :
    triangleBaseArea+
      cornerPayment (max (actualTriangleAngle a b c-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle b a c-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle c a b-triangleThreshold) 0) ≤
      quadTriangleArea ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ := by
  have hj := triangle_joint_corner_inequality ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫
    hac0 hac1 hbc0 hbc1 hab0 hab1
  have ht := actualTriangleAngle_corner_tuple a b c ha hb hc
  rw [ht.1,ht.2.1,ht.2.2]
  linarith only [hj]

#print axioms actualTriangleAngle_corner_tuple
#print axioms actual_triangle_formula_joint

end Erdos1084.PaperBCompletion
