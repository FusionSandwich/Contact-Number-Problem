import Chain3D.PaperBCylindricalKernel
import PaperBCompletion.HemisphereLensAzimuth

/-!
# Actual cylindrical volume of a hemisphere intersection

This is an integration argument for actual Euclidean sets. The radial
factor is integrated exactly; no lune-area or triangle-area hypothesis is
introduced. The cap/cone and volume-coordinate maps are recovered PR proofs.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Interval RealInnerProductSpace

theorem hemisphere_square_section_length (q : ℝ) :
    volume {x : ℝ | x^2 ≤ q} = ENNReal.ofReal (2*Real.sqrt q) := by
  by_cases hq : 0 ≤ q
  · have he : {x : ℝ | x^2 ≤ q} = Icc (-Real.sqrt q) (Real.sqrt q) := by
      ext x
      simp only [Set.mem_setOf_eq,mem_Icc]
      have hs := Real.sq_sqrt hq
      constructor
      · intro h
        constructor <;> nlinarith [Real.sqrt_nonneg q]
      · rintro ⟨hl,hu⟩
        nlinarith [Real.sqrt_nonneg q]
    rw [he,Real.volume_Icc]
    congr 1
    ring
  · have he : {x : ℝ | x^2 ≤ q} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      intro h
      linarith [sq_nonneg x]
    rw [he,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hq)]
    simp

def hemisphereCartesianBody (b d : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | q.1.1^2+q.1.2^2+q.2^2 ≤ 1 ∧ 0 ≤ q.1.1 ∧ 0 ≤ b*q.1.1+d*q.1.2}

theorem hemisphereCartesianBody_isClosed (b d : ℝ) :
    IsClosed (hemisphereCartesianBody b d) := by
  have h1 : IsClosed {q : (ℝ × ℝ) × ℝ | q.1.1^2+q.1.2^2+q.2^2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {q : (ℝ × ℝ) × ℝ | 0 ≤ b*q.1.1+d*q.1.2} :=
    isClosed_le continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

def hemisphereAzimuth (b d θ : ℝ) : Prop :=
  0 ≤ Real.cos θ ∧ 0 ≤ b*Real.cos θ+d*Real.sin θ

theorem hemisphere_cylindrical_section_set (b d ρ θ : ℝ) (hρ : 0 < ρ) :
    Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' hemisphereCartesianBody b d =
      if hemisphereAzimuth b d θ then {x : ℝ | x^2 ≤ 1-ρ^2} else ∅ := by
  classical
  have hmul (a : ℝ) : 0 ≤ ρ*a ↔ 0 ≤ a := by
    simpa only [mul_zero] using (mul_le_mul_iff_of_pos_left hρ : ρ*0 ≤ ρ*a ↔ 0 ≤ a)
  have hs (x : ℝ) : (ρ*Real.cos θ)^2+(ρ*Real.sin θ)^2+x^2 = ρ^2+x^2 := by
    calc
      _ = ρ^2*((Real.cos θ)^2+(Real.sin θ)^2)+x^2 := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
  have he : b*(ρ*Real.cos θ)+d*(ρ*Real.sin θ) =
      ρ*(b*Real.cos θ+d*Real.sin θ) := by ring
  ext x
  change ((polarCoord.symm (ρ,θ)),x) ∈ hemisphereCartesianBody b d ↔ _
  simp only [hemisphereCartesianBody,Set.mem_setOf_eq,polarCoord_symm_apply,hs,he,hmul]
  by_cases hA : hemisphereAzimuth b d θ
  · rw [if_pos hA]
    change (ρ^2+x^2 ≤ 1 ∧ 0 ≤ Real.cos θ ∧
      0 ≤ b*Real.cos θ+d*Real.sin θ) ↔ x^2 ≤ 1-ρ^2
    exact ⟨fun H => by linarith [H.1],fun H => ⟨by linarith,hA⟩⟩
  · rw [if_neg hA]
    change (ρ^2+x^2 ≤ 1 ∧ 0 ≤ Real.cos θ ∧
      0 ≤ b*Real.cos θ+d*Real.sin θ) ↔ False
    exact ⟨fun H => hA H.2,False.elim⟩

theorem hemisphere_cylindrical_section_volume (b d ρ θ : ℝ) (hρ : 0 < ρ) :
    volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' hemisphereCartesianBody b d) =
      if hemisphereAzimuth b d θ then ENNReal.ofReal (2*Real.sqrt (1-ρ^2)) else 0 := by
  classical
  rw [hemisphere_cylindrical_section_set b d ρ θ hρ]
  split_ifs
  · exact hemisphere_square_section_length _
  · exact measure_empty

theorem hemisphere_radial_lintegral :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*ENNReal.ofReal (2*Real.sqrt (1-ρ^2))) =
      ENNReal.ofReal (2/3 : ℝ) := by
  have he : (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*ENNReal.ofReal (2*Real.sqrt (1-ρ^2))) =
      ∫⁻ ρ in Ioi (0 : ℝ), (Icc (0 : ℝ) 1).indicator
        (fun ρ => ENNReal.ofReal ρ*ENNReal.ofReal (2*Real.sqrt (1-ρ^2))) ρ := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    beta_reduce
    by_cases h1 : ρ ≤ 1
    · rw [Set.indicator_of_mem (show ρ ∈ Icc (0 : ℝ) 1 from ⟨le_of_lt hρ,h1⟩)]
    · have hsq : 1-ρ^2 ≤ 0 := by nlinarith [lt_of_not_ge h1]
      rw [Real.sqrt_eq_zero_of_nonpos hsq]
      simp [show ρ ∉ Icc (0 : ℝ) 1 from fun H => h1 H.2]
  rw [he,setLIntegral_indicator measurableSet_Icc]
  have hset : Icc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := by
    ext ρ
    simp only [mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]
    constructor
    · rintro ⟨⟨_,hu⟩,hl⟩
      exact ⟨hl,hu⟩
    · rintro ⟨hl,hu⟩
      exact ⟨⟨hl.le,hu⟩,hl⟩
  rw [hset]
  have hpoint : (∫⁻ ρ in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ρ*ENNReal.ofReal (2*Real.sqrt (1-ρ^2))) =
      ∫⁻ ρ in Ioc (0 : ℝ) 1, ENNReal.ofReal (2*ρ*Real.sqrt (1-ρ^2)) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro ρ hρ
    beta_reduce
    rw [← ENNReal.ofReal_mul hρ.1.le]
    congr 1
    ring
  rw [hpoint]
  have hc : Continuous (fun ρ : ℝ => 2*ρ*Real.sqrt (1-ρ^2)) := by fun_prop
  have hi : IntegrableOn (fun ρ : ℝ => 2*ρ*Real.sqrt (1-ρ^2)) (Ioc 0 1) :=
    hc.intervalIntegrable 0 1 |>.1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun ρ : ℝ => 2*ρ*Real.sqrt (1-ρ^2)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    apply Filter.Eventually.of_forall
    intro ρ hρ
    exact mul_nonneg (mul_nonneg (by norm_num) hρ.1.le) (Real.sqrt_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    cylinder_outer_integral 0 (by norm_num) (by norm_num)]
  norm_num

theorem hemisphere_cylindrical_radial (b d θ : ℝ) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
      volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' hemisphereCartesianBody b d)) =
      if hemisphereAzimuth b d θ then ENNReal.ofReal (2/3 : ℝ) else 0 := by
  classical
  have he : (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
      volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' hemisphereCartesianBody b d)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
        (if hemisphereAzimuth b d θ then ENNReal.ofReal (2*Real.sqrt (1-ρ^2)) else 0) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    beta_reduce
    rw [hemisphere_cylindrical_section_volume b d ρ θ hρ]
  rw [he]
  split_ifs
  · exact hemisphere_radial_lintegral
  · simp

theorem hemisphereCartesianBody_polar_volume (b d : ℝ) :
    volume (hemisphereCartesianBody b d) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if hemisphereAzimuth b d θ then ENNReal.ofReal (2/3 : ℝ) else 0 := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => volume (Prod.mk p ⁻¹' hemisphereCartesianBody b d)
  have hf : Measurable f :=
    measurable_measure_prodMk_left (hemisphereCartesianBody_isClosed b d).measurableSet
  have hv : volume (hemisphereCartesianBody b d) = ∫⁻ p : ℝ × ℝ, f p := by
    rw [Measure.volume_eq_prod,Measure.prod_apply (hemisphereCartesianBody_isClosed b d).measurableSet]
  rw [hv,← Erdos1084.Chain3D.PaperB.lintegral_comp_polarCoord_symm f]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1*f (polarCoord.symm p)) = _
  have hpol : Continuous (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) := by
    change Continuous (fun p : ℝ × ℝ => (p.1*Real.cos p.2,p.1*Real.sin p.2))
    fun_prop
  have hF : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1*f (polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp hpol.measurable)
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,
    lintegral_prod_symm (fun p : ℝ × ℝ => ENNReal.ofReal p.1*f (polarCoord.symm p)) hF.aemeasurable]
  apply lintegral_congr
  intro θ
  exact hemisphere_cylindrical_radial b d θ

#print axioms hemisphere_radial_lintegral
#print axioms hemisphereCartesianBody_polar_volume

end Erdos1084.PaperBCompletion
