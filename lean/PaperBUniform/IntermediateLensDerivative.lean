import PaperBUniform.SevenPairCensus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The derivative of the actual variable-radius lens follows by varying
the lower endpoint of its one-dimensional integral. This keeps the radius
parameter available for the marked wheel. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB
open scoped RealInnerProductSpace ENNReal Interval
noncomputable section
set_option maxHeartbeats 900000

theorem intermediate_lens_angle_bounds (g p : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hp0 : 2*g^2-1 ≤ p) (hp1 : p ≤ 1/2) :
    Real.pi/6 ≤ Real.arccos p/2 ∧ Real.arccos p/2 ≤ Real.arccos g := by
  let R := Real.arccos g
  have hR0 : 0 < R := Real.arccos_pos.mpr hg1
  have hR : R ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  have hC := Real.cos_arccos (by linarith : -1 ≤ g) hg1.le
  have hdouble : Real.cos (2*R) = 2*g^2-1 := by rw [Real.cos_two_mul,hC]
  have hlim : Real.arccos (2*g^2-1) = 2*R := by
    rw [←hdouble,Real.arccos_cos (by linarith) (by linarith)]
  have hpR := Real.arccos_le_arccos hp0
  rw [hlim] at hpR
  have hhalf : Real.arccos (1/2 : ℝ) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hpL := Real.arccos_le_arccos hp1
  rw [hhalf] at hpL
  exact ⟨by linarith,by linarith⟩

private theorem lens_kernel_continuousAt (g θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    ContinuousAt (param_lensAngularKernel g) θ := by
  unfold param_lensAngularKernel
  exact (continuousAt_const.sub ((continuousAt_const.div Real.continuous_cos.continuousAt hcos).pow 2)).sqrt

private theorem lens_kernel_on_interval (g : ℝ) (hg : 1/2 < g) :
    ContinuousOn (param_lensAngularKernel g) (Icc (Real.pi/6) (Real.arccos g)) := by
  intro θ hθ
  have hR : Real.arccos g < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2.trans_lt hR⟩
  exact (lens_kernel_continuousAt g θ hc.ne').continuousWithinAt

theorem intermediate_lens_continuousOn (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) : ContinuousOn (intermediateLensEndpoint g) (Icc (1/3:ℝ) (1/2)) := by
  have hR := (intermediate_lens_angle_bounds g (1/2) hg hg1 (hactive.trans (by norm_num)) le_rfl)
  have hinterval : Real.pi/6 ≤ Real.arccos g := hR.1.trans hR.2
  have hint : IntegrableOn (param_lensAngularKernel g) (uIcc (Real.pi/6) (Real.arccos g)) := by
    rw [uIcc_of_le hinterval]
    exact (lens_kernel_on_interval g hg).integrableOn_Icc
  have hC := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le hinterval] at hC
  have hmap : MapsTo (fun p : ℝ => Real.arccos p/2) (Icc (1/3:ℝ) (1/2))
      (Icc (Real.pi/6) (Real.arccos g)) := fun p hp =>
    intermediate_lens_angle_bounds g p hg hg1 (hactive.trans hp.1) hp.2
  have hComp := hC.comp (Real.continuous_arccos.div_const 2).continuousOn hmap
  unfold intermediateLensEndpoint
  exact continuousOn_const.mul hComp

theorem intermediate_lens_hasDerivAt (g p : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hp0 : 2*g^2-1 ≤ p) (hp1 : p ≤ 1/2) :
    HasDerivAt (intermediateLensEndpoint g)
      (2*param_lensAngularKernel g (Real.arccos p/2)/Real.sqrt (1-p^2)) p := by
  have hb := intermediate_lens_angle_bounds g p hg hg1 hp0 hp1
  have hR : Real.arccos g < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  have hc : 0 < Real.cos (Real.arccos p/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hb.1,Real.pi_pos],hb.2.trans_lt hR⟩
  have hm : Measurable (param_lensAngularKernel g) := by unfold param_lensAngularKernel; fun_prop
  have hint : IntervalIntegrable (param_lensAngularKernel g) volume (Real.arccos p/2) (Real.arccos g) :=
    ((lens_kernel_on_interval g hg).mono
    (show Icc (Real.arccos p/2) (Real.arccos g) ⊆ _ from Icc_subset_Icc_left hb.1)).intervalIntegrable_of_Icc hb.2
  have hI := intervalIntegral.integral_hasDerivAt_left hint
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (lens_kernel_continuousAt g _ hc.ne')
  have hp' : -1 < p := by nlinarith only [hp0,sq_pos_of_pos (show 0 < g by linarith)]
  have hA := (Real.hasDerivAt_arccos (ne_of_gt hp') (by linarith)).div_const 2
  have H := (hI.comp p hA).const_mul 4
  unfold intermediateLensEndpoint
  convert H using 1
  · rfl
  · ring

theorem lens_kernel_sq_at_half_arccos (g p : ℝ) (hp0 : 2*g^2-1 ≤ p) (hp1 : p ≤ 1/2)
    (hp : -1 < p) :
    (param_lensAngularKernel g (Real.arccos p/2))^2 = (1+p-2*g^2)/(1+p) := by
  have H := Real.cos_two_mul (Real.arccos p/2)
  rw [show (2:ℝ)*(Real.arccos p/2) = Real.arccos p by ring,
    Real.cos_arccos hp.le (by linarith)] at H
  have hcos : (Real.cos (Real.arccos p/2))^2 = (1+p)/2 := by linarith only [H]
  have hq : 0 < 1+p := by linarith
  have he : 1-(g/Real.cos (Real.arccos p/2))^2 = (1+p-2*g^2)/(1+p) := by
    rw [div_pow,hcos]
    field_simp [hq.ne']
    <;> ring
  unfold param_lensAngularKernel
  rw [he,Real.sq_sqrt (div_nonneg (by linarith) hq.le)]

theorem intermediate_lens_convexOn (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) :
    ConvexOn ℝ (Icc (1/3:ℝ) (1/2)) (intermediateLensEndpoint g) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (intermediate_lens_continuousOn g hg hg1 hactive)
  · intro p hp
    have hp' := interior_subset hp
    exact (intermediate_lens_hasDerivAt g p hg hg1
      (hactive.trans hp'.1) hp'.2).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    have hx₀ : 0 ≤ x := by linarith only [hx'.1]
    have hy₀ : 0 ≤ y := hx₀.trans hxy
    have hdX : 0 < 1+x := by linarith only [hx₀]
    rw [(intermediate_lens_hasDerivAt g x hg hg1 (hactive.trans hx'.1) hx'.2).deriv,
      (intermediate_lens_hasDerivAt g y hg hg1 (hactive.trans hy'.1) hy'.2).deriv]
    have hK (p : ℝ) (hp : p ∈ Icc (1/3:ℝ) (1/2)) :
        (param_lensAngularKernel g (Real.arccos p/2))^2 = 1-(2*g^2)/(1+p) := by
      rw [lens_kernel_sq_at_half_arccos g p (hactive.trans hp.1) hp.2 (by linarith only [hp.1])]
      have h : 1+p ≠ 0 := by linarith only [hp.1]
      field_simp [h] <;> ring
    have hQ := div_le_div_of_nonneg_left (show 0 ≤ 2*g^2 by positivity) hdX
      (show 1+x ≤ 1+y by linarith only [hxy])
    have hK₂ : (param_lensAngularKernel g (Real.arccos x/2))^2 ≤
        (param_lensAngularKernel g (Real.arccos y/2))^2 := by
      rw [hK x hx',hK y hy']
      linarith only [hQ]
    have hKy : 0 ≤ param_lensAngularKernel g (Real.arccos y/2) := Real.sqrt_nonneg _
    have hKxy := sq_le_sq.mp hK₂
    rw [abs_of_nonneg (show 0 ≤ param_lensAngularKernel g (Real.arccos x/2) from
      Real.sqrt_nonneg _), abs_of_nonneg hKy] at hKxy
    have hD : Real.sqrt (1-y^2) ≤ Real.sqrt (1-x^2) := by
      have hSq := pow_le_pow_left₀ hx₀ hxy 2
      exact Real.sqrt_le_sqrt (by linarith only [hSq])
    have hDy : 0 < Real.sqrt (1-y^2) := by
      apply Real.sqrt_pos.mpr
      have hSq := pow_le_pow_left₀ hy₀ hy'.2 2
      linarith only [hSq]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKxy (by norm_num)) (hDy.le.trans hD)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hKy) hDy hD)

local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

theorem actual_intermediate_lens_eq (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hp0 : 2*g^2-1 ≤ ⟪u,v⟫) (hp1 : ⟪u,v⟫ ≤ 1/2) :
    solidAngle.real (unitLens u v g) = intermediateLensEndpoint g ⟪u,v⟫ := by
  let p := ⟪u,v⟫
  let R := Real.arccos g
  have hpL : -1 ≤ p := by nlinarith only [hp0,sq_nonneg g]
  have hpU : p ≤ 1 := by linarith only [hp1]
  have hR0 : 0 < R := Real.arccos_pos.mpr hg1
  have hR3 : R < Real.pi/3 := by
    rw [← Real.cos_pi_div_three] at hg
    have H := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hg hg1.le
    rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at H
  have hb := intermediate_lens_angle_bounds g p hg hg1 hp0 hp1
  obtain ⟨e,he0,hev⟩ := exists_pair_axis_isometry u v hu hv p hpL hpU rfl
  have H := param_lens_angular_reduction g R (by linarith) hR0 hR3
    (Real.cos_arccos (by linarith) hg1.le) (Real.arccos p) (by linarith only [hb.1]) (by linarith only [hb.2])
  rw [Real.cos_arccos hpL hpU,Real.sin_arccos] at H
  have he := unitLens_solidAngle_isometry e (EuclideanSpace.single 0 1) (!₂[p,Real.sqrt (1-p^2),0]) g
  rw [he0,hev,H] at he
  have hn : 0 ≤ ∫ θ in (Real.arccos p/2)..R, param_lensAngularKernel g θ :=
    intervalIntegral.integral_nonneg_of_forall (μ := volume) hb.2
    (fun θ => (Real.sqrt_nonneg (1-(g/Real.cos θ)^2)))
  rw [Measure.real,he]
  exact ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hn)

#print axioms intermediate_lens_continuousOn
#print axioms intermediate_lens_hasDerivAt
#print axioms lens_kernel_sq_at_half_arccos
#print axioms intermediate_lens_convexOn
#print axioms actual_intermediate_lens_eq
end
end Erdos1084.PaperBUniform
