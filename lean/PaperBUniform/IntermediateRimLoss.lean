import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.IntermediateLensDerivative
import PaperBCompletion.WheelLensLossFan

/-! The older wheel opening budget pays an actual measured rim-lens loss
throughout the intermediate range of cap cosines. The derivative of the
rim-loss function is a product of two increasing functions of the rim dot. -/
namespace Erdos1084.PaperBUniform

open Set BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def intermediateRimLoss (g x : ℝ) : ℝ :=
  intermediateLensEndpoint g (1/2) - intermediateLensEndpoint g (wheelRimProduct x)

private def rimLossSlope (g p : ℝ) : ℝ :=
  Real.sqrt (2 * (((1+2*p)/(1+p))*((1+p-2*g^2)/(1+p))))

private theorem rimLossSlope_monotone (g : ℝ) (hactive : 2*g^2-1 ≤ 1/3) :
    MonotoneOn (rimLossSlope g) (Icc (1/3:ℝ) (1/2)) := by
  intro p hp q hq hpq
  have hp' : 0 < 1+p := by linarith [hp.1]
  have hq' : 0 < 1+q := by linarith [hq.1]
  have h1 : (1+2*p)/(1+p) ≤ (1+2*q)/(1+q) := by
    apply (div_le_div_iff₀ hp' hq').mpr
    nlinarith only [hpq]
  have h2 : (1+p-2*g^2)/(1+p) ≤ (1+q-2*g^2)/(1+q) := by
    apply (div_le_div_iff₀ hp' hq').mpr
    have hmul := mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hpq)
    nlinarith only [hmul]
  unfold rimLossSlope
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul h1 h2 (div_nonneg (by linarith [hactive,hp.1]) hp'.le)
    (div_nonneg (by linarith [hq.1]) hq'.le)

private theorem rimLoss_slope_identity (g x : ℝ) (hactive : 2*g^2-1 ≤ 1/3)
    (hx : x ∈ Ioo 0 wheelLossMax) :
    let p := wheelRimProduct x
    (3/4)*Real.sin (triangleThreshold+x)*
      (2*param_lensAngularKernel g (Real.arccos p/2)/Real.sqrt (1-p^2)) = rimLossSlope g p := by
  let p := wheelRimProduct x
  have hp := wheelRimProduct_strict_bounds hx
  change (1/3:ℝ) < p ∧ p < 1/2 at hp
  have hp0 : 0 ≤ p := by linarith only [hp.1]
  have h1 : 0 < 1-p := by linarith only [hp.2]
  have hplus : 0 < 1+p := by linarith only [hp.1]
  have h1sq : 0 < 1-p^2 := by nlinarith only [mul_pos h1 hplus]
  have hactivep : 2*g^2-1 ≤ p := hactive.trans hp.1.le
  have hK := lens_kernel_sq_at_half_arccos g p hactivep hp.2.le (by linarith only [hp.1])
  have hsin : Real.sin (triangleThreshold+x)^2 = (8/9)*(1-p)*(1+2*p) := by
    have hc : Real.cos (triangleThreshold+x) = (4*p-1)/3 := by dsimp [p,wheelRimProduct]; ring
    have H := Real.sin_sq_add_cos_sq (triangleThreshold+x)
    rw [hc] at H
    nlinarith only [H]
  have hrad : 0 ≤ 2*(((1+2*p)/(1+p))*((1+p-2*g^2)/(1+p))) := by
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (div_nonneg (by linarith) hplus.le))
  let L := (3/4)*Real.sin (triangleThreshold+x)*
    (2*param_lensAngularKernel g (Real.arccos p/2)/Real.sqrt (1-p^2))
  have hsq : L^2 = rimLossSlope g p ^ 2 := by
    unfold L rimLossSlope
    rw [Real.sq_sqrt hrad]
    simp only [mul_pow,div_pow,hsin,hK,Real.sq_sqrt h1sq.le]
    field_simp [hplus.ne',h1sq.ne']
    <;> ring
  have hsin0 : 0 ≤ Real.sin (triangleThreshold+x) :=
    Real.sin_nonneg_of_mem_Icc (wheel_angle_bounds ⟨hx.1.le,hx.2.le⟩)
  have hK0 : 0 ≤ param_lensAngularKernel g (Real.arccos p/2) := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  have hR : 0 ≤ rimLossSlope g p := Real.sqrt_nonneg _
  change L = rimLossSlope g p
  nlinarith only [hsq,hL,hR]

private theorem intermediateRimLoss_hasDerivAt (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) {x : ℝ} (hx : x ∈ Ioo 0 wheelLossMax) :
    HasDerivAt (intermediateRimLoss g) (rimLossSlope g (wheelRimProduct x)) x := by
  have hp := wheelRimProduct_strict_bounds hx
  have hD := intermediate_lens_hasDerivAt g (wheelRimProduct x) hg hg1
    (hactive.trans hp.1.le) hp.2.le
  have H := (hasDerivAt_const x (intermediateLensEndpoint g (1/2))).sub
    (hD.comp x (wheelRimProduct_hasDerivAt x))
  convert H using 1
  · rfl
  have J := rimLoss_slope_identity g x hactive hx
  dsimp only at J
  nlinarith only [J]

private theorem intermediateRimLoss_continuousOn (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) : ContinuousOn (intermediateRimLoss g) wheelLossDomain := by
  have hc : Continuous wheelRimProduct := by unfold wheelRimProduct; fun_prop
  exact continuousOn_const.sub ((intermediate_lens_continuousOn g hg hg1 hactive).comp
    hc.continuousOn (fun _ hx => wheelRimProduct_bounds hx))

private theorem intermediateRimLoss_concave (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) : ConcaveOn ℝ wheelLossDomain (intermediateRimLoss g) := by
  have hanti : AntitoneOn (deriv (intermediateRimLoss g)) (interior wheelLossDomain) := by
    change AntitoneOn _ (interior (Icc 0 wheelLossMax))
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(intermediateRimLoss_hasDerivAt g hg hg1 hactive hx).deriv,
      (intermediateRimLoss_hasDerivAt g hg hg1 hactive hy).deriv]
    exact rimLossSlope_monotone g hactive (wheelRimProduct_bounds ⟨hy.1.le,hy.2.le⟩)
      (wheelRimProduct_bounds ⟨hx.1.le,hx.2.le⟩)
      (wheelRimProduct_antitone ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy)
  apply hanti.concaveOn_of_deriv (convex_Icc _ _) (intermediateRimLoss_continuousOn g hg hg1 hactive)
  simp only [wheelLossDomain,interior_Icc]
  exact fun x hx => (intermediateRimLoss_hasDerivAt g hg hg1 hactive hx).differentiableAt.differentiableWithinAt

private theorem intermediateRimLoss_monotone (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) : MonotoneOn (intermediateRimLoss g) wheelLossDomain := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (intermediateRimLoss_continuousOn g hg hg1 hactive)
  · simp only [wheelLossDomain,interior_Icc]
    exact fun x hx => (intermediateRimLoss_hasDerivAt g hg hg1 hactive hx).differentiableAt.differentiableWithinAt
  · simp only [wheelLossDomain,interior_Icc]
    intro x hx
    rw [(intermediateRimLoss_hasDerivAt g hg hg1 hactive hx).deriv]
    exact Real.sqrt_nonneg _

theorem intermediateRimLoss_simultaneous (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) (x : Fin 5 → ℝ)
    (hx : ∀ i, x i ∈ wheelLossDomain) (hbudget : wheelLossEta ≤ ∑ i, x i) :
    intermediateRimLoss g wheelLossEta ≤ ∑ i, intermediateRimLoss g (x i) := by
  let L := intermediateRimLoss g
  have hmono := intermediateRimLoss_monotone g hg hg1 hactive
  have hzero : L 0 = 0 := by simp [L,intermediateRimLoss,wheelRimProduct_zero]
  have hnon (y : ℝ) (hy : y ∈ wheelLossDomain) : 0 ≤ L y := by
    rw [←hzero]
    exact hmono ⟨le_rfl,wheelLossMax_pos.le⟩ hy hy.1
  have hη : wheelLossEta ∈ wheelLossDomain := ⟨wheelLossEta_pos.le,wheelLossEta_lt_max.le⟩
  by_cases hlarge : ∃ i, wheelLossEta ≤ x i
  · obtain ⟨i,hi⟩ := hlarge
    exact (hmono hη (hx i) hi).trans (Finset.single_le_sum
      (fun j _ => hnon (x j) (hx j)) (Finset.mem_univ i))
  · push_neg at hlarge
    have hconc := (intermediateRimLoss_concave g hg hg1 hactive).subset
      (Icc_subset_Icc le_rfl wheelLossEta_lt_max.le) (convex_Icc _ _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 5) _ =>
      concave_reserve_chord L wheelLossEta (x i) wheelLossEta_pos hconc hzero ⟨(hx i).1,(hlarge i).le⟩)
    rw [←Finset.sum_mul,←Finset.sum_div] at hsum
    have hr : 1 ≤ (∑ i,x i)/wheelLossEta :=
      (le_div_iff₀ wheelLossEta_pos).mpr (by simpa only [one_mul] using hbudget)
    have hm := mul_le_mul_of_nonneg_right hr (hnon wheelLossEta hη)
    rw [one_mul] at hm
    exact hm.trans hsum

theorem measured_five_rim_intermediate_loss (g : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hactive : 2*g^2-1 ≤ 1/3) (h : Pt) (v : Fin 5 → Pt)
    (hh : ‖h‖=1) (hv : ∀ i, ‖v i‖=1)
    (hsp : ∀ i,(1/3:ℝ)≤⟪h,v i⟫ ∧ ⟪h,v i⟫≤1/2)
    (hrim : ∀ i,(1/3:ℝ)≤⟪v i,v (i+1)⟫ ∧ ⟪v i,v (i+1)⟫≤1/2)
    (hclosed : ∑ i : Fin 5,actualTriangleAngle h (v i) (v (i+1))=2*Real.pi) :
    (∑ i : Fin 5, solidAngle.real (unitLens (v i) (v (i+1)) g)) ≤
      4*intermediateLensEndpoint g (1/2)+intermediateLensEndpoint g (11/27) := by
  let q i := ⟪v i,v (i+1)⟫
  let x i := wheelRimOpening (q i)
  have H := intermediateRimLoss_simultaneous g hg hg1 hactive x
    (fun i => wheelRimOpening_mem (hrim i).1 (hrim i).2)
    (actual_five_fan_opening_budget h v hh hv hsp hrim hclosed)
  unfold intermediateRimLoss at H
  rw [wheelRimProduct_eta] at H
  have hq (i : Fin 5) : wheelRimProduct (x i) = q i := wheelRimProduct_opening (hrim i).1 (hrim i).2
  simp_rw [hq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  have he (i : Fin 5) : solidAngle.real (unitLens (v i) (v (i+1)) g) =
      intermediateLensEndpoint g (q i) := actual_intermediate_lens_eq g hg hg1 _ _ (hv i) (hv (i+1))
        (hactive.trans (hrim i).1) (hrim i).2
  simp_rw [he]
  linarith only [H]

#print axioms intermediateRimLoss_simultaneous
#print axioms measured_five_rim_intermediate_loss
end
end Erdos1084.PaperBUniform
