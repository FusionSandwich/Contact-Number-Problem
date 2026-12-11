import PaperBCompletion.ActualProperTriangleCapWedge
import PaperBCompletion.ProperTangentAzimuth

/-! Exact measured canonical corner caps, with threshold and actual wedge
angle both derived from genuine triangle geometry. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 300000

theorem proper_canonical_transverse_argument (x y z : ℝ)
    (hx : 0<1-x^2) (hz0 : -1<z) (hz1 : z<1) (hG : 0<quadGram x y z) :
    properTangentAzimuthAngle ((y-x*z)/quadDen z) (Real.sqrt (quadGram x y z)/quadDen z)=
      triangleCornerAngle y x z := by
  let C : ℝ := (y-x*z)/quadDen z
  let S : ℝ := Real.sqrt (quadGram x y z)/quadDen z
  have hd := quadDen_pos z hz0 hz1
  have hg := Real.sqrt_pos.mpr hG
  have hS : 0<S := div_pos hg hd
  have hroot := Real.sqrt_pos.mpr hx
  have htip := quadTip_norm x y 1 z hz0 hz1 hG.le (by norm_num)
  have hnorm : 1=x^2+C^2+S^2 := by
    have H : ‖quadTip x y 1 z‖^2=x^2+C^2+S^2 := by
      rw [←real_inner_self_eq_norm_sq]
      simp only [quadTip,one_mul,quadCoord_inner]
      dsimp only [C,S]
      ring
    rw [htip,one_pow] at H
    exact H
  have habs := (Complex.normSq_eq_norm_sq (⟨C,S⟩:ℂ)).symm
  rw [Complex.normSq_apply] at habs
  have habsEq : norm (⟨C,S⟩:ℂ)=Real.sqrt (1-x^2) := by
    have hs := Real.sq_sqrt hx.le
    change norm (⟨C,S⟩:ℂ)^2=C*C+S*S at habs
    nlinarith only [habs,hnorm,hs,norm_nonneg (⟨C,S⟩:ℂ),hroot]
  change Complex.arg (⟨C,S⟩:ℂ)=_
  rw [Complex.arg_of_im_pos hS,habsEq]
  unfold triangleCornerAngle triangleAngleCos triangleAngleDen
  congr 1
  change ((y-x*z)/quadDen z)/Real.sqrt (1-x^2)=_
  change ((y-x*z)/quadDen z)/Real.sqrt (1-x^2)=
    (y-x*z)/(Real.sqrt (1-x^2)*quadDen z)
  field_simp [hd.ne',hroot.ne']

theorem exists_canonical_triangle_corner_cap_area (x y z : ℝ)
    (hx : 0<1-x^2) (hz0 : -1<z) (hz1 : z<1) (hG : 0<quadGram x y z) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀c : ℝ,c0≤c → c≤1 →
      solidAngle.real ({p:UnitDirections|c≤(p:Pt) 0} ∩ canonicalSphericalTriangle x y z)=
        (1-c)*triangleCornerAngle y x z := by
  obtain ⟨c0,hc0,hc1,H⟩ := exists_canonical_triangle_corner_cap_wedge x y z hz0 hz1 hG
  refine ⟨c0,hc0,hc1,?_⟩
  intro c hcc hc
  rw [H c hcc hc]
  have hS : 0<Real.sqrt (quadGram x y z)/quadDen z :=
    div_pos (Real.sqrt_pos.mpr hG) (quadDen_pos z hz0 hz1)
  have A := properTangentAzimuth_reference_real_area c ((y-x*z)/quadDen z)
    (Real.sqrt (quadGram x y z)/quadDen z) (hc0.trans_le hcc) hc hS
  rw [proper_canonical_transverse_argument x y z hx hz0 hz1 hG] at A
  exact A

#print axioms proper_canonical_transverse_argument
#print axioms exists_canonical_triangle_corner_cap_area
end
end Erdos1084.PaperBCompletion
