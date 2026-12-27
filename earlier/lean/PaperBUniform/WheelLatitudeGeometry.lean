import PaperBUniform.SignedLatitudeBand
import PaperBCompletion.ActualDartRightTransportCross
import PaperBCompletion.ActualShortValence
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Segment

/-! The dot product in the wheel chart, and the endpoint rule for the
latitude and height intervals in a cap-coverage certificate. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

def latitudeRadius (z : ℝ) : ℝ := Real.sqrt (1-z^2)

def latitudeDot (z h k : ℝ) : ℝ := z*h + latitudeRadius z*latitudeRadius h*k

private theorem wheel_transverse_abs (u p : Pt) (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) :
    norm (orientedTangentComplex u p) = latitudeRadius ⟪p,u⟫ := by
  let e := (orientedTangentFrame u).symm
  have h := EuclideanSpace.real_norm_sq_eq (e p)
  rw [LinearIsometryEquiv.norm_map,hp,one_pow] at h
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change (1:ℝ) = (e p 0)^2 + ((e p 1)^2 + (e p 2)^2) at h
  rw [show e p 0 = ⟪p,u⟫ from wheel_frame_height u p hu] at h
  have H := (Complex.normSq_eq_norm_sq (orientedTangentComplex u p)).symm
  rw [Complex.normSq_apply] at H
  change norm (orientedTangentComplex u p)^2 = e p 1 * e p 1 + e p 2 * e p 2 at H
  have hz : norm (orientedTangentComplex u p)^2 = 1-⟪p,u⟫^2 := by
    nlinarith only [h,H]
  unfold latitudeRadius
  rw [← hz,Real.sqrt_sq (norm_nonneg _)]

theorem unit_dot_from_wheel_coordinates (u p v : Pt) (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) :
    ⟪p,v⟫ = latitudeDot ⟪p,u⟫ ⟪v,u⟫ (Real.cos (wheelLongitude u p-wheelLongitude u v)) := by
  let e := (orientedTangentFrame u).symm
  let a := orientedTangentComplex u p
  let b := orientedTangentComplex u v
  have H := e.inner_map_map p v
  rw [rightTransport_inner_coords] at H
  have h0p : e p 0 = ⟪p,u⟫ := wheel_frame_height u p hu
  have h0v : e v 0 = ⟪v,u⟫ := wheel_frame_height u v hu
  rw [h0p,h0v] at H
  calc
    ⟪p,v⟫ = ⟪p,u⟫*⟪v,u⟫+a.re*b.re+a.im*b.im := H.symm
    _ = ⟪p,u⟫*⟪v,u⟫+norm a*norm b*Real.cos (Complex.arg a-Complex.arg b) := by
      rw [← Complex.norm_mul_cos_arg a,← Complex.norm_mul_cos_arg b,
        ← Complex.norm_mul_sin_arg a,← Complex.norm_mul_sin_arg b,Real.cos_sub]
      ring
    _ = _ := by
      simp only [show norm a = _ from wheel_transverse_abs u p hu hp,
        show norm b = _ from wheel_transverse_abs u v hu hv,latitudeDot,wheelLongitude,a,b]

theorem wheelLongitude_eq_oriented_angle (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlo : (1/3:ℝ) ≤ ⟪u,v⟫) (hhi : ⟪u,v⟫ ≤ 1/2) :
    wheelLongitude u v = actualOrientedTangentAngle u v := by
  let e := (orientedTangentFrame u).symm
  have he : e u = EuclideanSpace.single 0 1 := by
    rw [← orientedTangentFrame_axis u hu]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  have hnorm : 0 < ‖shortTangent u v‖ := by
    have H := shortTangent_norm_lower u v hu hv hlo hhi
    linarith only [H]
  change capSectorSpatialArg (e v) = capSectorSpatialArg (e (rayPoint (shortTangent u v)))
  rw [rayPoint,map_smul,capSectorSpatialArg_pos_smul _ (inv_pos.mpr hnorm)]
  unfold capSectorSpatialArg
  congr 2
  all_goals simp [shortTangent,map_sub,map_smul,he,PiLp.single_apply]

private theorem radius_sq {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : latitudeRadius z^2 = 1-z^2 := by
  have h := mul_nonneg (show 0 ≤ 1-z by linarith only [hz.2])
    (show 0 ≤ 1+z by linarith only [hz.1])
  exact Real.sq_sqrt (by nlinarith only [h])

private theorem latitudeRadius_concave : ConcaveOn ℝ (Icc (-1:ℝ) 1) latitudeRadius := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  change a*latitudeRadius x+b*latitudeRadius y ≤ Real.sqrt (1-(a*x+b*y)^2)
  have hpos := mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (latitudeRadius x-latitudeRadius y)))
  have H :
      (a*x+b*y)^2+(a*latitudeRadius x+b*latitudeRadius y)^2+
        a*b*((x-y)^2+(latitudeRadius x-latitudeRadius y)^2) = 1 := by
    calc
      _ = (a+b)*(a*(x^2+latitudeRadius x^2)+b*(y^2+latitudeRadius y^2)) := by ring
      _ = _ := by rw [radius_sq hx,radius_sq hy,hab]; linarith only [hab]
  exact Real.le_sqrt_of_sq_le (by linarith only [H,hpos])

private theorem latitudeDot_interpolation {a b z h k c : ℝ}
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (hz : z ∈ Icc a b) (hk : 0 ≤ k)
    (hca : c ≤ latitudeDot a h k) (hcb : c ≤ latitudeDot b h k) :
    c ≤ latitudeDot z h k := by
  have hseg : z ∈ segment ℝ a b := by rw [segment_eq_Icc (hz.1.trans hz.2)]; exact hz
  obtain ⟨s,t,hs,ht,hst,he⟩ := hseg
  change s*a+t*b = z at he
  have H := latitudeRadius_concave.2 ha hb hs ht hst
  change s*latitudeRadius a+t*latitudeRadius b ≤ latitudeRadius (s*a+t*b) at H
  rw [he] at H
  have hc := mul_le_mul_of_nonneg_right H
    (mul_nonneg (show 0 ≤ latitudeRadius h from Real.sqrt_nonneg _) hk)
  have h1 := mul_le_mul_of_nonneg_left hca hs
  have h2 := mul_le_mul_of_nonneg_left hcb ht
  have hlinear := congrArg (fun x : ℝ => x*h) he
  unfold latitudeDot at h1 h2 ⊢
  calc
    c = s*c+t*c := by linear_combination -c*hst
    _ ≤ s*(a*h+latitudeRadius a*latitudeRadius h*k)+
        t*(b*h+latitudeRadius b*latitudeRadius h*k) := add_le_add h1 h2
    _ ≤ _ := by linarith only [hc,hlinear]

/-- At a nonnegative longitude cosine, the four corners of a latitude
and spoke-height rectangle certify the entire rectangle. -/
theorem latitude_rectangle_cap_gate {za zb ha hb z h k c : ℝ}
    (hza : za ∈ Icc (-1:ℝ) 1) (hzb : zb ∈ Icc (-1:ℝ) 1)
    (hha : ha ∈ Icc (-1:ℝ) 1) (hhb : hb ∈ Icc (-1:ℝ) 1)
    (hz : z ∈ Icc za zb) (hh : h ∈ Icc ha hb) (hk : 0 ≤ k)
    (haa : c ≤ latitudeDot za ha k) (hab : c ≤ latitudeDot za hb k)
    (hba : c ≤ latitudeDot zb ha k) (hbb : c ≤ latitudeDot zb hb k) :
    c ≤ latitudeDot z h k := by
  have hsymm (x y : ℝ) : latitudeDot x y k = latitudeDot y x k := by unfold latitudeDot; ring
  have H₁ := latitudeDot_interpolation (h := za) (c := c) hha hhb hh hk
    (by rw [hsymm]; exact haa) (by rw [hsymm]; exact hab)
  have H₂ := latitudeDot_interpolation (h := zb) (c := c) hha hhb hh hk
    (by rw [hsymm]; exact hba) (by rw [hsymm]; exact hbb)
  exact latitudeDot_interpolation hza hzb hz hk
    (by rwa [hsymm]) (by rwa [hsymm])

/-- In the southern hemisphere the rim coverage can be bounded using
the height one half at each fixed longitude. -/
theorem latitudeDot_southern_height_bound {z h k : ℝ}
    (hz : z ≤ 0) (hh0 : 0 ≤ h) (hh1 : h ≤ 1/2) (hk : 0 ≤ k) :
    latitudeDot z (1/2) k ≤ latitudeDot z h k := by
  have hs := Real.sqrt_le_sqrt (show 1-(1/2:ℝ)^2 ≤ 1-h^2 by
    nlinarith only [pow_le_pow_left₀ hh0 hh1 2])
  have ht := mul_le_mul_of_nonpos_left hh1 hz
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (1-z^2))) hk
  exact add_le_add ht H

theorem latitudeDot_southern_latitude_bound {a b k : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hk : 0 ≤ k) :
    latitudeDot (-b) (1/2) k ≤ latitudeDot (-a) (1/2) k := by
  have hs := Real.sqrt_le_sqrt (show 1-(-b)^2 ≤ 1-(-a)^2 by
    nlinarith only [pow_le_pow_left₀ ha hab 2])
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (1-(1/2:ℝ)^2))) hk
  exact add_le_add (by linarith only [hab]) hr

theorem latitudeDot_northern_coverage {z h k : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 4/5)
    (hh0 : 1/3 ≤ h) (hh1 : h ≤ 1/2) (hk : (0.745 : ℝ) ≤ k) :
    (0.63 : ℝ) ≤ latitudeDot z h k := by
  have hrz : 1-z/2 ≤ latitudeRadius z := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg hz0 (show 0 ≤ 4/5-z by linarith only [hz1])]
  have hrh : (0.866 : ℝ) ≤ latitudeRadius h := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ h by linarith only [hh0]) hh1 2]
  have hzpos : 0 ≤ 1-z/2 := by linarith only [hz1]
  have H := mul_le_mul (mul_le_mul hrz hrh (by norm_num) (Real.sqrt_nonneg _)) hk
    (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have H' := mul_le_mul_of_nonneg_left hh0 hz0
  unfold latitudeDot
  linarith only [H,H',hz0]

#print axioms unit_dot_from_wheel_coordinates
#print axioms latitude_rectangle_cap_gate
#print axioms latitudeDot_southern_height_bound
#print axioms latitudeDot_northern_coverage

end
end Erdos1084.PaperBUniform
