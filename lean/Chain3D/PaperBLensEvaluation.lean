import Chain3D.PaperBLensCylindrical
import Chain3D.PaperBArccosCompat
import Mathlib.Analysis.Convex.Deriv

/-!
# Closing the actual two-cap lens integral

All measures below refer to the actual Lebesgue-derived solid angle.
-/
namespace Erdos1084.Chain3D.PaperB

open Set MeasureTheory Classical
local notation "!₂[" a "," b "," c "]" => (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])
open scoped ENNReal Interval RealInnerProductSpace

noncomputable def lensRadius : ℝ := Real.arccos (Real.sqrt (2/3))

theorem lensRadius_cos : Real.cos lensRadius = Real.sqrt (2/3) := by
  exact Real.cos_arccos (by linarith [Real.sqrt_nonneg (2/3 : ℝ)]) (by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
    nlinarith [Real.sqrt_nonneg (2/3)])

theorem lensRadius_bounds : 0 < lensRadius ∧ lensRadius < Real.pi/3 := by
  have hg := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  have hg0 := Real.sqrt_nonneg (2/3 : ℝ)
  have hg1 : Real.sqrt (2/3 : ℝ) < 1 := by nlinarith
  have hg2 : (1/2 : ℝ) < Real.sqrt (2/3) := by nlinarith
  have hp : 0 < lensRadius := Real.arccos_pos.mpr hg1
  have hcos : Real.arccos (1/2 : ℝ) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hlt := Real.arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ 1/2) hg2 hg1.le
  rw [hcos] at hlt
  exact ⟨hp,hlt⟩

theorem lensRadius_double : 2*lensRadius = Real.arccos (1/3 : ℝ) := by
  have hb := lensRadius_bounds
  have he : Real.cos (2*lensRadius) = (1/3 : ℝ) := by
    rw [Real.cos_two_mul,lensRadius_cos,Real.sq_sqrt (by norm_num)]
    norm_num
  symm
  rw [← he]
  exact Real.arccos_cos (by linarith) (by linarith)

theorem pair_angle_bounds (b : ℝ) (hb : 1/3 ≤ b) (hb1 : b ≤ 1/2) :
    Real.pi/3 ≤ Real.arccos b ∧ Real.arccos b ≤ 2*lensRadius := by
  have hcos : Real.arccos (1/2 : ℝ) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  constructor
  · simpa only [hcos] using Real.arccos_le_arccos hb1
  · rw [lensRadius_double]
    exact Real.arccos_le_arccos hb

theorem cos_above_cap_iff (θ : ℝ) (hθ : -Real.pi ≤ θ) (hθ1 : θ ≤ Real.pi) :
    Real.sqrt (2/3) ≤ Real.cos θ ↔ -lensRadius ≤ θ ∧ θ ≤ lensRadius := by
  have hab : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith,hθ1⟩
  have hinv : Real.arccos (Real.cos θ) = |θ| := by
    rw [← Real.cos_abs θ]
    exact Real.arccos_cos (abs_nonneg _) hab
  constructor
  · intro h
    have H := Real.arccos_le_arccos h
    rw [hinv] at H
    exact abs_le.mp H
  · intro h
    have H := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      (by linarith [lensRadius_bounds.2,Real.pi_pos] : lensRadius ≤ Real.pi) (abs_le.mpr h)
    simpa only [Real.cos_abs,lensRadius_cos] using H

theorem lens_azimuth_active_iff (ℓ θ : ℝ) (hℓ : Real.pi/3 ≤ ℓ)
    (hℓ1 : ℓ ≤ 2*lensRadius) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Real.sqrt (2/3) ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ ↔
      θ ∈ Icc (ℓ-lensRadius) lensRadius := by
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  have he : lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ =
      min (Real.cos θ) (Real.cos (θ-ℓ)) := by
    unfold lensAzimuthFloor
    rw [Real.cos_sub,mul_comm (Real.cos θ) (Real.cos ℓ),mul_comm (Real.sin θ) (Real.sin ℓ)]
  rw [he,le_min_iff]
  constructor
  · rintro ⟨hu,hv⟩
    have htu := (cos_above_cap_iff θ hθ.1.le hθ.2.le).mp hu
    have htℓ : -Real.pi ≤ θ-ℓ ∧ θ-ℓ ≤ Real.pi := by constructor <;> linarith [htu.1,htu.2]
    have htv := (cos_above_cap_iff (θ-ℓ) htℓ.1 htℓ.2).mp hv
    exact ⟨by linarith [htv.1],htu.2⟩
  · rintro ⟨hl,hu⟩
    constructor
    · apply (cos_above_cap_iff θ hθ.1.le hθ.2.le).mpr
      exact ⟨by linarith,hu⟩
    · have htℓ : -Real.pi ≤ θ-ℓ ∧ θ-ℓ ≤ Real.pi := by constructor <;> linarith
      apply (cos_above_cap_iff (θ-ℓ) htℓ.1 htℓ.2).mpr
      exact ⟨by linarith,by linarith⟩

theorem lens_azimuth_floor_left (ℓ θ : ℝ) (hℓ : Real.pi/3 ≤ ℓ)
    (_hℓ1 : ℓ ≤ 2*lensRadius) (hθ : θ ∈ Icc (ℓ-lensRadius) (ℓ/2)) :
    lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ = Real.cos (ℓ-θ) := by
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  have hcos : Real.cos (ℓ-θ) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.1]) (by linarith [hθ.2])
  unfold lensAzimuthFloor
  have he : Real.cos ℓ*Real.cos θ+Real.sin ℓ*Real.sin θ = Real.cos (ℓ-θ) := by
    rw [Real.cos_sub]
  rw [he,min_eq_right hcos]

theorem lens_azimuth_floor_right (ℓ θ : ℝ) (hℓ : Real.pi/3 ≤ ℓ)
    (_hℓ1 : ℓ ≤ 2*lensRadius) (hθ : θ ∈ Icc (ℓ/2) lensRadius) :
    lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ = Real.cos θ := by
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  have hcos : Real.cos θ ≤ Real.cos (ℓ-θ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.2]) (by linarith [hθ.1])
  unfold lensAzimuthFloor
  rw [← Real.cos_sub,min_eq_left hcos]

noncomputable def lensAngularKernel (θ : ℝ) : ℝ :=
  Real.sqrt (1-(Real.sqrt (2/3)/Real.cos θ)^2)

theorem lens_angular_reduction (ℓ : ℝ) (hℓ : Real.pi/3 ≤ ℓ) (hℓ1 : ℓ ≤ 2*lensRadius) :
    solidAngle (unitLens (EuclideanSpace.single 0 1)
      (!₂[Real.cos ℓ,Real.sin ℓ,0]) (Real.sqrt (2/3))) =
      ENNReal.ofReal (4*(∫ θ in (ℓ/2)..lensRadius, lensAngularKernel θ)) := by
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  let A := Icc (ℓ-lensRadius) lensRadius
  let F : ℝ → ℝ := fun θ => 2*Real.sqrt
    (1-(Real.sqrt (2/3)/lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ)^2)
  have hsub : A ⊆ Ioo (-Real.pi) Real.pi := by
    intro θ hθ
    exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have hm (θ : ℝ) (hθ : θ ∈ A) :
      0 < lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ := by
    have H := (lens_azimuth_active_iff ℓ θ hℓ hℓ1 (hsub hθ)).mpr hθ
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2/3)).trans_le H
  have hFc : ContinuousOn F A := by
    intro θ hθ
    dsimp [F]
    have hne := (hm θ hθ).ne'
    have hden : ContinuousWithinAt
        (fun θ => lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ) A θ := by
      unfold lensAzimuthFloor
      exact (Real.continuous_cos.min
        ((continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin))).continuousWithinAt
    exact ((continuousWithinAt_const.sub
      ((continuousWithinAt_const.div hden hne).pow 2)).sqrt).const_mul 2
  have hFi : IntegrableOn F A := hFc.integrableOn_Icc
  have hs : solidAngle (unitLens (EuclideanSpace.single 0 1)
      (!₂[Real.cos ℓ,Real.sin ℓ,0]) (Real.sqrt (2/3))) =
      ENNReal.ofReal (∫ θ in A, F θ) := by
    rw [paper_lens_azimuth_integral]
    have he : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if Real.sqrt (2/3) ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ then
          ENNReal.ofReal (F θ) else 0) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, A.indicator (fun θ => ENNReal.ofReal (F θ)) θ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      beta_reduce
      by_cases ha : θ ∈ A
      · have H := (lens_azimuth_active_iff ℓ θ hℓ hℓ1 hθ).mpr ha
        simp only [H,ite_true,Set.indicator_of_mem ha]
      · have H : ¬ Real.sqrt (2/3) ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ :=
          fun h => ha ((lens_azimuth_active_iff ℓ θ hℓ hℓ1 hθ).mp h)
        simp only [H,ite_false,Set.indicator_of_notMem ha]
    change (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      if Real.sqrt (2/3) ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ then
        ENNReal.ofReal (F θ) else 0) = _
    rw [he,setLIntegral_indicator measurableSet_Icc,inter_eq_left.mpr hsub]
    exact (ofReal_integral_eq_lintegral_ofReal hFi
      (Filter.Eventually.of_forall (fun θ => by dsimp [F]; positivity))).symm
  rw [hs]
  congr 1
  have hleft : ℓ-lensRadius ≤ ℓ/2 := by linarith
  have hright : ℓ/2 ≤ lensRadius := by linarith
  have hiL : IntervalIntegrable F volume (ℓ-lensRadius) (ℓ/2) :=
    (hFc.mono (by intro θ hθ; exact ⟨hθ.1,hθ.2.trans hright⟩)).intervalIntegrable_of_Icc hleft
  have hiR : IntervalIntegrable F volume (ℓ/2) lensRadius :=
    (hFc.mono (by intro θ hθ; exact ⟨hleft.trans hθ.1,hθ.2⟩)).intervalIntegrable_of_Icc hright
  change (∫ θ in Icc (ℓ-lensRadius) lensRadius, F θ) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hleft.trans hright),
    ← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have hFL : (∫ θ in (ℓ-lensRadius)..(ℓ/2), F θ) =
      2*(∫ θ in (ℓ/2)..lensRadius, lensAngularKernel θ) := by
    calc
      _ = ∫ θ in (ℓ-lensRadius)..(ℓ/2), 2*lensAngularKernel (ℓ-θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le hleft] at hθ
        dsimp [F,lensAngularKernel]
        rw [lens_azimuth_floor_left ℓ θ hℓ hℓ1 hθ]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left]
        congr 2 <;> ring
  have hFR : (∫ θ in (ℓ/2)..lensRadius, F θ) =
      2*(∫ θ in (ℓ/2)..lensRadius, lensAngularKernel θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hright] at hθ
    dsimp [F,lensAngularKernel]
    rw [lens_azimuth_floor_right ℓ θ hℓ hℓ1 hθ]
  rw [hFL,hFR]
  ring

theorem lens_half_angle_cos_bounds (θ : ℝ) (hθ : Real.pi/6 ≤ θ) (hθ1 : θ ≤ lensRadius) :
    1/3 ≤ Real.cos (2*θ) ∧ Real.cos (2*θ) ≤ 1/2 := by
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  have he : Real.cos (2*lensRadius) = (1/3 : ℝ) := by
    rw [lensRadius_double,Real.cos_arccos (by norm_num) (by norm_num)]
  constructor
  · have H := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : 0 ≤ 2*θ) (by linarith : 2*lensRadius ≤ Real.pi)
      (by linarith : 2*θ ≤ 2*lensRadius)
    simpa only [he] using H
  · have H := Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity : (0 : ℝ) ≤ Real.pi/3) (by linarith : 2*θ ≤ Real.pi)
      (by linarith : Real.pi/3 ≤ 2*θ)
    simpa only [Real.cos_pi_div_three] using H

theorem lens_angular_primitive (θ : ℝ) (hθ : Real.pi/6 < θ) (hθ1 : θ < lensRadius) :
    HasDerivAt (fun t : ℝ => -lensClosed (Real.cos (2*t))/4) (lensAngularKernel θ) θ := by
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  let b := Real.cos (2*θ)
  let c := Real.cos θ
  have hb : 1/3 < b := by
    have he : Real.cos (2*lensRadius) = (1/3 : ℝ) := by
      rw [lensRadius_double,Real.cos_arccos (by norm_num) (by norm_num)]
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : 0 ≤ 2*θ) (by linarith : 2*lensRadius ≤ Real.pi)
      (by linarith : 2*θ < 2*lensRadius)
    simpa only [he] using H
  have hb1 : b < 1/2 := by
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by positivity : (0 : ℝ) ≤ Real.pi/3) (by linarith : 2*θ ≤ Real.pi)
      (by linarith : Real.pi/3 < 2*θ)
    simpa only [Real.cos_pi_div_three] using H
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have hs : 0 < Real.sin (2*θ) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith)
  have hbd : b = 2*c^2-1 := Real.cos_two_mul θ
  have hg2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  have hq : 0 < Real.sqrt (1-b) := Real.sqrt_pos.mpr (by linarith)
  have hz : 0 < Real.sqrt (3*b-1) := Real.sqrt_pos.mpr (by linarith)
  let D := Real.sqrt (3*b-1)*Real.sin (2*θ)/(Real.sqrt 3*(1+b)*Real.sqrt (1-b))
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hD2 : D^2 = (3*b-1)/(3*(1+b)) := by
    have he : (Real.sin (2*θ))^2 = 1-b^2 := by
      nlinarith [Real.sin_sq_add_cos_sq (2*θ)]
    dsimp [D]
    rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ 3*b-1),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),Real.sq_sqrt (by linarith : 0 ≤ 1-b),he]
    field_simp [show 1-b ≠ 0 by linarith,show 1+b ≠ 0 by linarith]
    ring
  have hrad : 0 ≤ 1-(Real.sqrt (2/3)/c)^2 := by
    rw [div_pow,hg2]
    have hc2 : 0 < c^2 := sq_pos_of_pos hc
    have H : (2/3 : ℝ)/c^2 ≤ 1 := (div_le_one hc2).mpr (by nlinarith)
    linarith
  have hk2 : (lensAngularKernel θ)^2 = (3*b-1)/(3*(1+b)) := by
    unfold lensAngularKernel
    change (Real.sqrt (1-(Real.sqrt (2/3)/c)^2))^2 = _
    rw [Real.sq_sqrt hrad,div_pow,hg2]
    field_simp
    nlinarith [hbd]
  have hD : D = lensAngularKernel θ := by
    have hk0 : 0 ≤ lensAngularKernel θ := Real.sqrt_nonneg _
    nlinarith
  have hcos := (Real.hasDerivAt_cos (2*θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
  have H := (((lensClosed_hasDerivAt b hb hb1).comp θ hcos).neg).div_const 4
  convert H using 1
  · rfl
  rw [← hD]
  dsimp [D,lensDensity,Erdos1084.PaperBCompletion.wheelLensDensity]
  ring

theorem lens_angular_integral (ℓ : ℝ) (hℓ : Real.pi/3 ≤ ℓ) (hℓ1 : ℓ ≤ 2*lensRadius) :
    4*(∫ θ in (ℓ/2)..lensRadius, lensAngularKernel θ) = lensClosed (Real.cos ℓ) := by
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  have hle : ℓ/2 ≤ lensRadius := by linarith
  have hmap : MapsTo (fun θ : ℝ => Real.cos (2*θ)) (Icc (ℓ/2) lensRadius)
      (Icc (1/3 : ℝ) (1/2)) := by
    intro θ hθ
    exact lens_half_angle_cos_bounds θ (by linarith [hθ.1]) hθ.2
  have hF : ContinuousOn (fun θ : ℝ => -lensClosed (Real.cos (2*θ))/4)
      (Icc (ℓ/2) lensRadius) :=
    ((lensClosed_continuousOn.comp (by fun_prop) hmap).neg).div_const 4
  have hK : ContinuousOn lensAngularKernel (Icc (ℓ/2) lensRadius) := by
    intro θ hθ
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2]⟩
    unfold lensAngularKernel
    exact (continuousWithinAt_const.sub
      ((continuousWithinAt_const.div Real.continuous_cos.continuousWithinAt hc.ne').pow 2)).sqrt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hF
    (fun θ hθ => lens_angular_primitive θ (by linarith [hθ.1]) hθ.2)
    (hK.intervalIntegrable_of_Icc hle)
  have he : Real.cos (2*lensRadius) = (1/3 : ℝ) := by
    rw [lensRadius_double,Real.cos_arccos (by norm_num) (by norm_num)]
  have he' : Real.cos (2*(ℓ/2)) = Real.cos ℓ := by congr 1; ring
  rw [he,he',lensClosed_tangent] at H
  linarith

/-- The actual lens equals the closed expression, in the same physical angular measure. -/
theorem paper_lens_closed (b : ℝ) (hb : 1/3 ≤ b) (hb1 : b ≤ 1/2) :
    solidAngle (unitLens (EuclideanSpace.single 0 1)
      (!₂[b,Real.sqrt (1-b^2),0]) (Real.sqrt (2/3))) = ENNReal.ofReal (lensClosed b) := by
  have hbounds := pair_angle_bounds b hb hb1
  have H := lens_angular_reduction (Real.arccos b) hbounds.1 hbounds.2
  rw [lens_angular_integral _ hbounds.1 hbounds.2,
    Real.cos_arccos (by linarith) (by linarith),Real.sin_arccos] at H
  exact H

theorem actual_pair_lens_closed (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : 1/3 ≤ ⟪u,v⟫) (hb1 : ⟪u,v⟫ ≤ 1/2) :
    solidAngle (unitLens u v (Real.sqrt (2/3))) = ENNReal.ofReal (lensClosed ⟪u,v⟫) := by
  obtain ⟨e,he0,hev⟩ := exists_pair_axis_isometry u v hu hv ⟪u,v⟫
    (by linarith) (by linarith) rfl
  calc
    _ = solidAngle (unitLens (e (EuclideanSpace.single 0 1))
        (e (!₂[⟪u,v⟫,Real.sqrt (1-⟪u,v⟫^2),0])) (Real.sqrt (2/3))) := by rw [he0,hev]
    _ = _ := (unitLens_solidAngle_isometry e _ _ _).trans (paper_lens_closed _ hb hb1)

theorem lensClosed_nonneg (b : ℝ) (hb : 1/3 ≤ b) (hb1 : b ≤ 1/2) : 0 ≤ lensClosed b := by
  rw [← lensClosed_density_integral b hb hb1]
  apply intervalIntegral.integral_nonneg_of_forall
  · exact hb
  · intro t
    by_cases hp : 0 ≤ 1+t
    · unfold lensDensity Erdos1084.PaperBCompletion.wheelLensDensity
      positivity
    · have hz : Real.sqrt (3*t-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      simp [lensDensity,Erdos1084.PaperBCompletion.wheelLensDensity,hz]

theorem actual_pair_lens_real_area (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : 1/3 ≤ ⟪u,v⟫) (hb1 : ⟪u,v⟫ ≤ 1/2) :
    solidAngle.real (unitLens u v (Real.sqrt (2/3))) = lensClosed ⟪u,v⟫ := by
  rw [Measure.real,actual_pair_lens_closed u v hu hv hb hb1,
    ENNReal.toReal_ofReal (lensClosed_nonneg _ hb hb1)]

theorem lensAngularKernel_antitone :
    AntitoneOn lensAngularKernel (Icc (Real.pi/6) lensRadius) := by
  intro x hx y hy hxy
  rcases lensRadius_bounds with ⟨hR0,hR⟩
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hx.1,Real.pi_pos],by linarith [hx.2]⟩
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hy.1,Real.pi_pos],by linarith [hy.2]⟩
  have hc : Real.cos y ≤ Real.cos x := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [hx.1,Real.pi_pos]) (by linarith [hy.2]) hxy
  have hr : Real.sqrt (2/3)/Real.cos x ≤ Real.sqrt (2/3)/Real.cos y :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hcy hc
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (2/3)/Real.cos x) hr 2
  unfold lensAngularKernel
  exact Real.sqrt_le_sqrt (by linarith)

theorem lens_angle_hasDerivAt (ℓ : ℝ) (hℓ : Real.pi/3 < ℓ) (hℓ1 : ℓ < 2*lensRadius) :
    HasDerivAt (fun t : ℝ => lensClosed (Real.cos t)) (-2*lensAngularKernel (ℓ/2)) ℓ := by
  have H := ((lens_angular_primitive (ℓ/2) (by linarith) (by linarith)).comp ℓ
    ((hasDerivAt_id ℓ).div_const 2)).const_mul (-4)
  convert H using 1
  · funext t
    dsimp
    rw [show 2*(t/2) = t by ring]
    ring
  · ring

theorem lens_angle_convex :
    ConvexOn ℝ (Icc (Real.pi/3) (2*lensRadius)) (fun t => lensClosed (Real.cos t)) := by
  have hf : ContinuousOn (fun t : ℝ => lensClosed (Real.cos t))
      (Icc (Real.pi/3) (2*lensRadius)) := by
    apply lensClosed_continuousOn.comp (by fun_prop)
    intro t ht
    have H := lens_half_angle_cos_bounds (t/2) (by linarith [ht.1]) (by linarith [ht.2])
    change 1/3 ≤ Real.cos t ∧ Real.cos t ≤ 1/2
    simpa only [show 2*(t/2) = t by ring] using H
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hf
  · rw [interior_Icc]
    intro t ht
    exact (lens_angle_hasDerivAt t ht.1 ht.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(lens_angle_hasDerivAt x hx.1 hx.2).deriv,(lens_angle_hasDerivAt y hy.1 hy.2).deriv]
    have H := lensAngularKernel_antitone
      (show x/2 ∈ Icc (Real.pi/6) lensRadius from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      (show y/2 ∈ Icc (Real.pi/6) lensRadius from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
      (by linarith : x/2 ≤ y/2)
    linarith

theorem lens_angle_chord (ℓ : ℝ) (hℓ : Real.pi/3 ≤ ℓ) (hℓ1 : ℓ ≤ 2*lensRadius) :
    lensClosed (Real.cos ℓ) ≤
      lensClosed (1/2)*(2*lensRadius-ℓ)/(2*lensRadius-Real.pi/3) := by
  have hcos : Real.arccos (1/2 : ℝ) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hstrict : Real.pi/3 < 2*lensRadius := by
    rw [lensRadius_double,← hcos]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  let a := (2*lensRadius-ℓ)/(2*lensRadius-Real.pi/3)
  let b := (ℓ-Real.pi/3)/(2*lensRadius-Real.pi/3)
  have hd : 0 < 2*lensRadius-Real.pi/3 := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hab : a+b = 1 := by
    dsimp [a,b]
    rw [← add_div]
    convert div_self hd.ne' using 1
    congr 1
    ring
  have haD : a*(2*lensRadius-Real.pi/3) = 2*lensRadius-ℓ := div_mul_cancel₀ _ hd.ne'
  have hx : a*(Real.pi/3)+b*(2*lensRadius) = ℓ := by
    have H := congrArg (fun z : ℝ => z*(2*lensRadius)) hab
    nlinarith [H,haD]
  have H := lens_angle_convex.2 (show Real.pi/3 ∈ Icc (Real.pi/3) (2*lensRadius) from
      ⟨le_rfl,hstrict.le⟩)
    (show 2*lensRadius ∈ Icc (Real.pi/3) (2*lensRadius) from ⟨hstrict.le,le_rfl⟩) ha hb hab
  change lensClosed (Real.cos (a*(Real.pi/3)+b*(2*lensRadius))) ≤
    a*lensClosed (Real.cos (Real.pi/3))+b*lensClosed (Real.cos (2*lensRadius)) at H
  have he : Real.cos (2*lensRadius) = (1/3 : ℝ) := by
    rw [lensRadius_double,Real.cos_arccos (by norm_num) (by norm_num)]
  rw [hx,Real.cos_pi_div_three,he,lensClosed_tangent,mul_zero,add_zero] at H
  calc
    _ ≤ a*lensClosed (1/2) := H
    _ = _ := by dsimp [a]; ring

theorem actual_pair_lens_chord (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : 1/3 ≤ ⟪u,v⟫) (hb1 : ⟪u,v⟫ ≤ 1/2) :
    solidAngle.real (unitLens u v (Real.sqrt (2/3))) ≤
      lensClosed (1/2)*(2*lensRadius-Real.arccos ⟪u,v⟫)/(2*lensRadius-Real.pi/3) := by
  rw [actual_pair_lens_real_area u v hu hv hb hb1]
  have H := lens_angle_chord (Real.arccos ⟪u,v⟫)
    (pair_angle_bounds _ hb hb1).1 (pair_angle_bounds _ hb hb1).2
  simpa only [Real.cos_arccos (by linarith : -1 ≤ ⟪u,v⟫) (by linarith : ⟪u,v⟫ ≤ 1)] using H

#print axioms paper_lens_closed
#print axioms actual_pair_lens_real_area
#print axioms actual_pair_lens_chord
end Erdos1084.Chain3D.PaperB
