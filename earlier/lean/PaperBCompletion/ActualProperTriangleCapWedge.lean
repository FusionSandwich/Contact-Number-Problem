import PaperBCompletion.ActualProperTriangleCapThreshold

/-! A genuinely chosen closed cap at the canonical corner cuts out exactly
the actual two-sided transverse wedge. The opposite supporting inequality
is derived strictly positive on that cap, rather than assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 300000

theorem canonical_triangle_second_normal_wedge (x y z : ℝ) (hz0 : -1<z) (hz1 : z<1) (p : Pt) :
    ⟪triangleConeNormal2 x y z,p⟫=(quadDen z)*
      ((Real.sqrt (quadGram x y z)/quadDen z)*p 1-
        ((y-x*z)/quadDen z)*p 2) := by
  have hd := quadDen_pos z hz0 hz1
  have H : ⟪triangleConeNormal2 x y z,p⟫=
      Real.sqrt (quadGram x y z)*p 1+(x*z-y)*p 2 := by
    simp [triangleConeNormal2,quadCoord,inner_add_left,real_inner_smul_left,
      EuclideanSpace.inner_single_left]
  rw [H]
  field_simp [hd.ne']
  ring

theorem exists_canonical_triangle_corner_cap_wedge (x y z : ℝ)
    (hz0 : -1<z) (hz1 : z<1) (hG : 0<quadGram x y z) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀c : ℝ,c0≤c → c≤1 →
      ({p:UnitDirections|c≤(p:Pt) 0} ∩ canonicalSphericalTriangle x y z)=
        {p:UnitDirections|c≤(p:Pt) 0 ∧ 0≤(p:Pt) 2 ∧
          0≤(Real.sqrt (quadGram x y z)/quadDen z)*(p:Pt) 1-
            ((y-x*z)/quadDen z)*(p:Pt) 2} := by
  obtain ⟨c0,hc0,hc1,H⟩ := canonical_triangle_corner_positive_cap x y z hz0 hz1 hG
  have hd := quadDen_pos z hz0 hz1
  refine ⟨c0,hc0,hc1,?_⟩
  intro c hcc hc
  rw [canonicalSphericalTriangle_general_eq x y z hz0 hz1 hG]
  ext p
  have hthird : ⟪(p:Pt),triangleConeNormal3⟫=(p:Pt) 2 := by
    simp [triangleConeNormal3,quadCoord,EuclideanSpace.inner_single_right,PiLp.single_apply]
  have hsecond : 0≤⟪(p:Pt),triangleConeNormal2 x y z⟫ ↔
      0≤(Real.sqrt (quadGram x y z)/quadDen z)*(p:Pt) 1-
        ((y-x*z)/quadDen z)*(p:Pt) 2 := by
    rw [real_inner_comm (triangleConeNormal2 x y z) (p:Pt),
      canonical_triangle_second_normal_wedge x y z hz0 hz1]
    exact mul_nonneg_iff_of_pos_left hd
  constructor
  · rintro ⟨hp,⟨⟨hfirst,hsecond'⟩,hthird'⟩⟩
    refine ⟨hp,?_,hsecond.mp hsecond'⟩
    change 0≤⟪(p:Pt),triangleConeNormal3⟫ at hthird'
    rwa [hthird] at hthird'
  · rintro ⟨hp,hthird',hsecond'⟩
    refine ⟨hp,⟨⟨?_,hsecond.mpr hsecond'⟩,?_⟩⟩
    · have hpos := H p (hcc.trans hp)
      change 0≤⟪(p:Pt),triangleConeNormal1 x y z⟫
      rw [real_inner_comm]
      exact hpos.le
    · change 0≤⟪(p:Pt),triangleConeNormal3⟫
      rwa [hthird]

#print axioms canonical_triangle_second_normal_wedge
#print axioms exists_canonical_triangle_corner_cap_wedge
end
end Erdos1084.PaperBCompletion
