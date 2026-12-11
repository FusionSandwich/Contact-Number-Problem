import PaperBCompletion.QuadrilateralRegistration

/-!
# Actual coordinate phase identities for alternate-diagonal area

The real and imaginary identities below are derived from actual unit
Euclidean vectors. They are the algebraic core for atan additivity.
No area-retriangulation or final floor is assumed as a hypothesis.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

noncomputable def actualTrianglePhaseReal (a b c : QuadPt) : ℝ :=
  1+⟪a,b⟫+⟪b,c⟫+⟪c,a⟫

noncomputable def actualTrianglePhaseImag (a b c : QuadPt) : ℝ :=
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

theorem actualTrianglePhaseImag_coord (a b c d e f g h i : ℝ) :
    actualTrianglePhaseImag (quadCoord a b c) (quadCoord d e f) (quadCoord g h i) =
      a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g) := by
  simp [actualTrianglePhaseImag,quadCoord_eq_vector]

theorem quadCoord_norm_sq (x y z : ℝ) :
    ‖quadCoord x y z‖^2=x^2+y^2+z^2 := by
  rw [← real_inner_self_eq_norm_sq,quadCoord_inner]
  ring

set_option maxHeartbeats 1200000 in
/-- The two diagonal products of actual unit-triangle phases differ by
the positive diagonal factor when both diagonals are nonantipodal.
This theorem proves the polynomial identities themselves for all unit
coordinate frames; no phase equality is supplied. -/
theorem canonical_quad_phase_identities (z w x C S u D T : ℝ)
    (hb : ‖quadCoord z w 0‖=1) (hc : ‖quadCoord x C S‖=1)
    (hd : ‖quadCoord u D (-T)‖=1) :
    let a := quadCoord 1 0 0
    let b := quadCoord z w 0
    let c := quadCoord x C S
    let d := quadCoord u D (-T)
    let Q1 := actualTrianglePhaseReal a b c
    let Q2 := actualTrianglePhaseReal a d b
    let R1 := actualTrianglePhaseReal a d c
    let R2 := actualTrianglePhaseReal d b c
    let s := actualTrianglePhaseImag a b c
    let t := actualTrianglePhaseImag a d b
    let A := actualTrianglePhaseImag a d c
    let B := actualTrianglePhaseImag d b c
    (1+z)*(R1*R2-A*B)=(1+⟪c,d⟫)*(Q1*Q2-s*t) ∧
    (1+z)*(A*R2+B*R1)=(1+⟪c,d⟫)*(s*Q2+t*Q1) := by
  have hb2 := quadCoord_norm_sq z w 0
  rw [hb] at hb2
  have hw : w^2=1-z^2 := by nlinarith
  have hc2 := quadCoord_norm_sq x C S
  rw [hc] at hc2
  have hS : S^2=1-x^2-C^2 := by nlinarith
  have hd2 := quadCoord_norm_sq u D (-T)
  rw [hd] at hd2
  have hT : T^2=1-u^2-D^2 := by nlinarith
  dsimp only
  simp only [actualTrianglePhaseReal,quadCoord_inner,actualTrianglePhaseImag_coord]
  constructor
  · ring_nf
    simp only [hw,hS,hT]
    ring
  · ring_nf
    simp only [hw,hS,hT]
    ring

/-- The exact branch-control inequality for two sides in the legal box. -/
theorem canonical_triangle_phase_branch_bound (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (_hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz : -1 < z) :
    3*quadGram x y z ≤ (1+x+y+z)^2 := by
  have hp : 0 ≤ 5*(x+y)-3-3*x*y := by
    have hh := mul_nonneg (show 0 ≤ x-(1/3 : ℝ) by linarith)
      (show 0 ≤ 5-3*y by linarith)
    nlinarith
  have hh := mul_nonneg (show 0 ≤ 2*(1+z) by linarith) hp
  have hs := sq_nonneg (1+z-x-y)
  unfold quadGram
  nlinarith

#print axioms canonical_quad_phase_identities
#print axioms canonical_triangle_phase_branch_bound

end Erdos1084.PaperBCompletion
