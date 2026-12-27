import PaperBUniform.ParametricLensIntegral
import PaperBUniform.IntermediateCapAccounting
import Chain3D.PaperBArccosCompat

/-! Azimuth symmetry expresses all intermediate lenses using the same
positive angular kernel and a lower limit that depends on the separation. -/
namespace Erdos1084.PaperBUniform
open Set MeasureTheory Classical Chain3D Chain3D.PaperB
open scoped RealInnerProductSpace ENNReal Interval
local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

theorem param_cos_above_cap_iff (g R : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ Real.pi)
    (hcos : Real.cos R = g) (θ : ℝ) (hθ : -Real.pi ≤ θ) (hθ1 : θ ≤ Real.pi) :
    g ≤ Real.cos θ ↔ -R ≤ θ ∧ θ ≤ R := by
  have hab : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith,hθ1⟩
  have hinv : Real.arccos (Real.cos θ) = |θ| := by
    rw [← Real.cos_abs θ]
    exact Real.arccos_cos (abs_nonneg _) hab
  constructor
  · intro h
    have H := Real.arccos_le_arccos h
    rw [hinv] at H
    rw [← hcos, Real.arccos_cos hR0 hR] at H
    exact abs_le.mp H
  · intro h
    have H := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      hR (abs_le.mpr h)
    simpa only [Real.cos_abs,hcos] using H

theorem param_lens_azimuth_active_iff (g R : ℝ) (hR0 : 0 < R)
    (hR : R < Real.pi/3) (hcos : Real.cos R = g) (ℓ θ : ℝ) (hℓ : Real.pi/3 ≤ ℓ)
    (hℓ1 : ℓ ≤ 2*R) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    g ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ ↔
      θ ∈ Icc (ℓ-R) R := by
  have he : lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ =
      min (Real.cos θ) (Real.cos (θ-ℓ)) := by
    unfold lensAzimuthFloor
    rw [Real.cos_sub,mul_comm (Real.cos θ) (Real.cos ℓ),mul_comm (Real.sin θ) (Real.sin ℓ)]
  rw [he,le_min_iff]
  constructor
  · rintro ⟨hu,hv⟩
    have htu := (param_cos_above_cap_iff g R hR0.le (by linarith) hcos θ hθ.1.le hθ.2.le).mp hu
    have htℓ : -Real.pi ≤ θ-ℓ ∧ θ-ℓ ≤ Real.pi := by constructor <;> linarith [htu.1,htu.2]
    have htv := (param_cos_above_cap_iff g R hR0.le (by linarith) hcos (θ-ℓ) htℓ.1 htℓ.2).mp hv
    exact ⟨by linarith [htv.1],htu.2⟩
  · rintro ⟨hl,hu⟩
    constructor
    · apply (param_cos_above_cap_iff g R hR0.le (by linarith) hcos θ hθ.1.le hθ.2.le).mpr
      exact ⟨by linarith,hu⟩
    · have htℓ : -Real.pi ≤ θ-ℓ ∧ θ-ℓ ≤ Real.pi := by constructor <;> linarith
      apply (param_cos_above_cap_iff g R hR0.le (by linarith) hcos (θ-ℓ) htℓ.1 htℓ.2).mpr
      exact ⟨by linarith,by linarith⟩

theorem param_lens_azimuth_floor_left (R : ℝ)
    (hR : R < Real.pi/3) (ℓ θ : ℝ) (hℓ : Real.pi/3 ≤ ℓ)
    (_hℓ1 : ℓ ≤ 2*R) (hθ : θ ∈ Icc (ℓ-R) (ℓ/2)) :
    lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ = Real.cos (ℓ-θ) := by
  have hcos : Real.cos (ℓ-θ) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.1]) (by linarith [hθ.2])
  unfold lensAzimuthFloor
  have he : Real.cos ℓ*Real.cos θ+Real.sin ℓ*Real.sin θ = Real.cos (ℓ-θ) := by
    rw [Real.cos_sub]
  rw [he,min_eq_right hcos]

theorem param_lens_azimuth_floor_right (R : ℝ)
    (hR : R < Real.pi/3) (ℓ θ : ℝ) (hℓ : Real.pi/3 ≤ ℓ)
    (_hℓ1 : ℓ ≤ 2*R) (hθ : θ ∈ Icc (ℓ/2) R) :
    lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ = Real.cos θ := by
  have hcos : Real.cos θ ≤ Real.cos (ℓ-θ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.2]) (by linarith [hθ.1])
  unfold lensAzimuthFloor
  rw [← Real.cos_sub,min_eq_left hcos]

noncomputable def param_lensAngularKernel (g θ : ℝ) : ℝ :=
  Real.sqrt (1-(g/Real.cos θ)^2)

theorem param_lens_angular_reduction (g R : ℝ) (hg : 0 < g)
    (hR0 : 0 < R) (hR : R < Real.pi/3) (hcos : Real.cos R = g) (ℓ : ℝ) (hℓ : Real.pi/3 ≤ ℓ) (hℓ1 : ℓ ≤ 2*R) :
    solidAngle (unitLens (EuclideanSpace.single 0 1)
      (!₂[Real.cos ℓ,Real.sin ℓ,0]) g) =
      ENNReal.ofReal (4*(∫ θ in (ℓ/2)..R, param_lensAngularKernel g θ)) := by
  let A := Icc (ℓ-R) R
  let F : ℝ → ℝ := fun θ => 2*Real.sqrt
    (1-(g/lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ)^2)
  have hsub : A ⊆ Ioo (-Real.pi) Real.pi := by
    intro θ hθ
    exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have hm (θ : ℝ) (hθ : θ ∈ A) :
      0 < lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ := by
    have H := (param_lens_azimuth_active_iff g R hR0 hR hcos ℓ θ hℓ hℓ1 (hsub hθ)).mpr hθ
    exact hg.trans_le H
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
      (!₂[Real.cos ℓ,Real.sin ℓ,0]) g) =
      ENNReal.ofReal (∫ θ in A, F θ) := by
    rw [param_lens_azimuth_integral g hg]
    have he : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if g ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ then
          ENNReal.ofReal (F θ) else 0) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, A.indicator (fun θ => ENNReal.ofReal (F θ)) θ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      beta_reduce
      by_cases ha : θ ∈ A
      · have H := (param_lens_azimuth_active_iff g R hR0 hR hcos ℓ θ hℓ hℓ1 hθ).mpr ha
        simp only [H,ite_true,Set.indicator_of_mem ha]
      · have H : ¬ g ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ :=
          fun h => ha ((param_lens_azimuth_active_iff g R hR0 hR hcos ℓ θ hℓ hℓ1 hθ).mp h)
        simp only [H,ite_false,Set.indicator_of_notMem ha]
    change (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      if g ≤ lensAzimuthFloor (Real.cos ℓ) (Real.sin ℓ) θ then
        ENNReal.ofReal (F θ) else 0) = _
    rw [he,setLIntegral_indicator measurableSet_Icc,inter_eq_left.mpr hsub]
    exact (ofReal_integral_eq_lintegral_ofReal hFi
      (Filter.Eventually.of_forall (fun θ => by dsimp [F]; positivity))).symm
  rw [hs]
  congr 1
  have hleft : ℓ-R ≤ ℓ/2 := by linarith
  have hright : ℓ/2 ≤ R := by linarith
  have hiL : IntervalIntegrable F volume (ℓ-R) (ℓ/2) :=
    (hFc.mono (by intro θ hθ; exact ⟨hθ.1,hθ.2.trans hright⟩)).intervalIntegrable_of_Icc hleft
  have hiR : IntervalIntegrable F volume (ℓ/2) R :=
    (hFc.mono (by intro θ hθ; exact ⟨hleft.trans hθ.1,hθ.2⟩)).intervalIntegrable_of_Icc hright
  change (∫ θ in Icc (ℓ-R) R, F θ) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hleft.trans hright),
    ← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have hFL : (∫ θ in (ℓ-R)..(ℓ/2), F θ) =
      2*(∫ θ in (ℓ/2)..R, param_lensAngularKernel g θ) := by
    calc
      _ = ∫ θ in (ℓ-R)..(ℓ/2), 2*param_lensAngularKernel g (ℓ-θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le hleft] at hθ
        dsimp [F,param_lensAngularKernel]
        rw [param_lens_azimuth_floor_left R hR ℓ θ hℓ hℓ1 hθ]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left]
        congr 2 <;> ring
  have hFR : (∫ θ in (ℓ/2)..R, F θ) =
      2*(∫ θ in (ℓ/2)..R, param_lensAngularKernel g θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hright] at hθ
    dsimp [F,param_lensAngularKernel]
    rw [param_lens_azimuth_floor_right R hR ℓ θ hℓ hℓ1 hθ]
  rw [hFL,hFR]
  ring

/-- The upper estimate is monotone in the upper dot limit. Pairs below the
tangency threshold are handled by the null-lens theorem. -/
theorem actual_param_lens_upper (g p : ℝ) (hg : 1 / 2 < g) (hg1 : g < 1)
    (hp : 2 * g ^ 2 - 1 ≤ p) (hp1 : p ≤ 1 / 2)
    (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ ≤ p) :
    solidAngle.real (unitLens u v g) ≤
      4 * (∫ θ in (Real.arccos p / 2)..Real.arccos g, param_lensAngularKernel g θ) := by
  let R := Real.arccos g
  have hR0 : 0 < R := Real.arccos_pos.mpr hg1
  have hR : R < Real.pi / 3 := by
    have hcos : Real.arccos (1/2 : ℝ) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [← hcos]
    exact Real.arccos_lt_arccos (by norm_num) hg hg1.le
  have hRcos : Real.cos R = g := Real.cos_arccos (by linarith) hg1.le
  have hdouble : Real.cos (2 * R) = 2 * g ^ 2 - 1 := by
    rw [Real.cos_two_mul, hRcos]
  have htangent : Real.arccos (2 * g ^ 2 - 1) = 2 * R := by
    rw [← hdouble, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  have hpR : Real.arccos p / 2 ≤ R := by
    have hb := Real.arccos_le_arccos hp
    rw [htangent] at hb
    linarith
  have hnonneg (a b : ℝ) (hab : a ≤ b) :
      0 ≤ ∫ θ in a..b, param_lensAngularKernel g θ :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => Real.sqrt_nonneg _)
  by_cases hb : ⟪u,v⟫ ≤ 2 * g ^ 2 - 1
  · rw [Measure.real, intermediate_lens_null_below_threshold u v hu hv g (by linarith) hb]
    simp only [ENNReal.toReal_zero]
    exact mul_nonneg (by norm_num) (hnonneg _ _ hpR)
  have hbp : Real.arccos p / 2 ≤ Real.arccos ⟪u,v⟫ / 2 :=
    div_le_div_of_nonneg_right (Real.arccos_le_arccos h) (by norm_num)
  have hbR : Real.arccos ⟪u,v⟫ ≤ 2 * R := by
    rw [← htangent]
    exact Real.arccos_le_arccos (le_of_lt (lt_of_not_ge hb))
  have hb3 : Real.pi / 3 ≤ Real.arccos ⟪u,v⟫ := by
    rw [← Real.arccos_cos (show 0 ≤ Real.pi / 3 by positivity) (by linarith [Real.pi_pos])]
    rw [Real.cos_pi_div_three]
    exact Real.arccos_le_arccos (h.trans hp1)
  have hb0 : -1 ≤ ⟪u,v⟫ := by
    have hb' := lt_of_not_ge hb
    nlinarith [sq_nonneg g]
  have hb1 : ⟪u,v⟫ ≤ 1 := by linarith [h.trans hp1]
  obtain ⟨e, he0, hev⟩ := exists_pair_axis_isometry u v hu hv ⟪u,v⟫ hb0 hb1 rfl
  have ha := param_lens_angular_reduction g R (by linarith) hR0 hR hRcos _ hb3 hbR
  rw [Real.cos_arccos hb0 hb1, Real.sin_arccos] at ha
  have he := unitLens_solidAngle_isometry e (EuclideanSpace.single 0 1)
    (!₂[⟪u,v⟫,Real.sqrt (1-⟪u,v⟫^2),0]) g
  rw [he0, hev, ha] at he
  rw [Measure.real, he, ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
    (hnonneg _ _ (by linarith : Real.arccos ⟪u,v⟫ / 2 ≤ R)))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_interval hbp (by linarith) le_rfl
    (Filter.Eventually.of_forall (fun θ => Real.sqrt_nonneg _))
  refine ContinuousOn.intervalIntegrable_of_Icc hpR ?_
  intro θ hθ
  have hθ0 : 0 ≤ θ := (div_nonneg (Real.arccos_nonneg p) (by norm_num)).trans hθ.1
  have hden : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  exact (continuousWithinAt_const.sub
    ((continuousWithinAt_const.div Real.continuous_cos.continuousWithinAt hden.ne').pow 2)).sqrt

#print axioms param_lens_angular_reduction
#print axioms actual_param_lens_upper
end Erdos1084.PaperBUniform
