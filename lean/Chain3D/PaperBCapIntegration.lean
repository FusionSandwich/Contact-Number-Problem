import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Chain3D.PaperBPhysicalDisks
import Chain3D.PaperBNativeMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Physical cap integration from actual Euclidean sections

We compute the volume of a unit-ball cone by actual circular sections.
The angular measure is the same `solidAngle` induced by Lebesgue volume.
-/
local notation "!₂[" a "," b "]" => (Equiv.symm (WithLp.equiv 2 (Fin 2 → ℝ)) ![a,b])

namespace Erdos1084.Chain3D.PaperB

open Set MeasureTheory
open scoped ENNReal Interval Pointwise RealInnerProductSpace

noncomputable def planeCoordinateEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p 0,p 1)
  invFun q := !₂[q.1,q.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a,b⟩; rfl
  measurable_toFun := by change Measurable (fun p : EuclideanSpace ℝ (Fin 2) => (p 0,p 1)); fun_prop
  measurable_invFun := by
    change Measurable ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘
      (fun q : ℝ × ℝ => ![q.1,q.2]))
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd

theorem planeCoordinateEquiv_volume_preserving : MeasurePreserving planeCoordinateEquiv := by
  convert (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)) using 1
  funext p
  rfl

def coordinateDisk (q : ℝ) : Set (ℝ × ℝ) := {p | p.1^2+p.2^2 ≤ q}

theorem coordinateDisk_area (q : ℝ) (hq : 0 ≤ q) :
    volume (coordinateDisk q) = ENNReal.ofReal (Real.pi*q) := by
  have he : planeCoordinateEquiv ⁻¹' coordinateDisk q =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt q) := by
    ext p
    have hn : ‖p‖^2 = (p 0)^2+(p 1)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hs := Real.sq_sqrt hq
    change (p 0)^2+(p 1)^2 ≤ q ↔ dist p 0 ≤ Real.sqrt q
    rw [dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg p,Real.sqrt_nonneg q]
  have h := planeCoordinateEquiv_volume_preserving.measure_preimage_equiv (coordinateDisk q)
  rw [he,EuclideanSpace.volume_closedBall] at h
  norm_num only [Fintype.card_fin, show (2 : ℝ)/2+1 = 2 by norm_num,
    Real.Gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le] at h
  rw [← h,← ENNReal.ofReal_pow (Real.sqrt_nonneg q),Real.sq_sqrt hq,
    ← ENNReal.ofReal_mul hq,mul_comm]

def circularSolid (l u : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc l u ∧ p.2.1^2+p.2.2^2 ≤ f p.1}

theorem circularSolid_volume (l u : ℝ) (hlu : l ≤ u) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ z ∈ Icc l u, 0 ≤ f z) :
    volume (circularSolid l u f) = ENNReal.ofReal (∫ z in l..u, Real.pi*f z) := by
  have hm : MeasurableSet (circularSolid l u f) := by
    change MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ Icc l u ∧ p.2.1^2+p.2.2^2 ≤ f p.1}
    exact (measurable_fst measurableSet_Icc).inter
      ((isClosed_le (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1^2+p.2.2^2))
        (hf.comp continuous_fst)).measurableSet)
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun z => volume (Prod.mk z ⁻¹' circularSolid l u f)) =
      (Icc l u).indicator (fun z => ENNReal.ofReal (Real.pi*f z)) := by
    funext z
    by_cases hz : z ∈ Icc l u
    · have heq : Prod.mk z ⁻¹' circularSolid l u f = coordinateDisk (f z) := by
        ext p
        change (z ∈ Icc l u ∧ p.1^2+p.2^2 ≤ f z) ↔ p.1^2+p.2^2 ≤ f z
        exact and_iff_right hz
      rw [heq,Set.indicator_of_mem hz,coordinateDisk_area _ (hn z hz)]
    · have heq : Prod.mk z ⁻¹' circularSolid l u f = ∅ := by
        ext p
        change (z ∈ Icc l u ∧ p.1^2+p.2^2 ≤ f z) ↔ False
        simp [hz]
      rw [heq,Set.indicator_of_notMem hz,measure_empty]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hfi : IntegrableOn (fun z => Real.pi*f z) (Icc l u) :=
    (continuous_const.mul hf).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc l u)] (fun z => Real.pi*f z) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall
      (fun z hz => mul_nonneg Real.pi_pos.le (hn z hz)))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlu]

noncomputable def coneSection (c z : ℝ) : ℝ := min (((1-c^2)/c^2)*z^2) (1-z^2)

theorem coneSection_integral (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ z in (0:ℝ)..(1:ℝ), Real.pi*coneSection c z) = (2*Real.pi/3)*(1-c) := by
  have hk : ((1-c^2)/c^2)*c^2 = 1-c^2 := by field_simp
  have hcont : Continuous (fun z => Real.pi*coneSection c z) := by unfold coneSection; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 1)]
  have hlo : (∫ z in (0:ℝ)..c, Real.pi*coneSection c z) =
      ∫ z in (0:ℝ)..c, (Real.pi*((1-c^2)/c^2))*z^2 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hc.le] at hz
    have hk0 : 0 ≤ (1-c^2)/c^2 := div_nonneg (by nlinarith) (sq_nonneg c)
    have hz2 : z^2 ≤ c^2 := by nlinarith [hz.1,hz.2]
    have hmul := mul_le_mul_of_nonneg_left hz2 (by linarith : 0 ≤ (1-c^2)/c^2+1)
    change Real.pi*min (((1-c^2)/c^2)*z^2) (1-z^2) = _
    rw [min_eq_left (by nlinarith [hmul])]
    ring
  have hhi : (∫ z in c..(1:ℝ), Real.pi*coneSection c z) =
      ∫ z in c..(1:ℝ), Real.pi*(1-z^2) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hc1] at hz
    have hk0 : 0 ≤ (1-c^2)/c^2 := div_nonneg (by nlinarith) (sq_nonneg c)
    have hz2 : c^2 ≤ z^2 := by nlinarith [hz.1]
    have hmul := mul_le_mul_of_nonneg_left hz2 (by linarith : 0 ≤ (1-c^2)/c^2+1)
    change Real.pi*min (((1-c^2)/c^2)*z^2) (1-z^2) = _
    rw [min_eq_right (by nlinarith [hmul])]
  rw [hlo,hhi,intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_const,integral_pow]
  simp only [smul_eq_mul]
  field_simp
  ring

def axialCapBody (c : ℝ) : Set Pt := {p | ‖p‖ ≤ 1 ∧ c*‖p‖ ≤ p 0}

theorem axialCapBody_coordinates (c : ℝ) (hc : 0 < c) (_hc1 : c ≤ 1) :
    axialCapBody c = triplePoint '' circularSolid 0 1 (coneSection c) := by
  have hk : ((1-c^2)/c^2)*c^2 = 1-c^2 := by field_simp
  have hkc : 0 < c^2 := sq_pos_of_pos hc
  have hpoint (p : Pt) : ‖p‖^2 = (p 0)^2+(p 1)^2+(p 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  ext p
  constructor
  · rintro ⟨hn,ha⟩
    have hp0 : 0 ≤ p 0 := (mul_nonneg hc.le (norm_nonneg p)).trans ha
    have he : triplePoint (p 0,p 1,p 2) = p := coordinateEquiv.symm_apply_apply p
    refine ⟨(p 0,p 1,p 2),?_,he⟩
    change p 0 ∈ Icc 0 1 ∧ (p 1)^2+(p 2)^2 ≤ min _ _
    have hn2 := hpoint p
    have ha2 : (c*‖p‖)^2 ≤ (p 0)^2 :=
      pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg p)) ha 2
    have hfirst : (p 1)^2+(p 2)^2 ≤ ((1-c^2)/c^2)*(p 0)^2 := by
      apply (mul_le_mul_iff_of_pos_left hkc).mp
      nlinarith [ha2]
    exact ⟨⟨hp0,by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),norm_nonneg p]⟩,
      le_min hfirst (by nlinarith [norm_nonneg p])⟩
  · rintro ⟨⟨z,x,y⟩,⟨hz,hd⟩,rfl⟩
    have hn := hpoint (triplePoint (z,x,y))
    change ‖triplePoint (z,x,y)‖^2 = z^2+x^2+y^2 at hn
    change x^2+y^2 ≤ min (((1-c^2)/c^2)*z^2) (1-z^2) at hd
    have hfirst := (le_min_iff.mp hd).1
    have hsecond := (le_min_iff.mp hd).2
    have hm := mul_le_mul_of_nonneg_left hfirst hkc.le
    change ‖triplePoint (z,x,y)‖ ≤ 1 ∧ c*‖triplePoint (z,x,y)‖ ≤ z
    constructor
    · nlinarith [norm_nonneg (triplePoint (z,x,y))]
    · nlinarith [norm_nonneg (triplePoint (z,x,y)),hz.1]

theorem axialCapBody_volume (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    volume (axialCapBody c) = ENNReal.ofReal ((2*Real.pi/3)*(1-c)) := by
  rw [axialCapBody_coordinates c hc hc1,triplePoint_volume_image]
  rw [circularSolid_volume 0 1 (by norm_num) _ (by unfold coneSection; fun_prop)
    (by
      intro z hz
      apply le_min
      · exact mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg c)) (sq_nonneg z)
      · nlinarith [hz.1,hz.2]),coneSection_integral c hc hc1]

theorem unitCone_volume (u : Pt) (hu : ‖u‖ = 1) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    volume (unitCone u c) = ENNReal.ofReal ((2*Real.pi/3)*(1-c)) := by
  let v : Pt := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  let e : Pt ≃ₗᵢ[ℝ] Pt := (ℝ ∙ (v-u))ᗮ.reflection
  have he : e v = u := Submodule.reflection_sub (hv.trans hu.symm)
  have hi (p : Pt) : ⟪e p,u⟫ = p 0 := by
    rw [← he,e.inner_map_map]
    simp [v,EuclideanSpace.inner_single_right]
  have heq : e ⁻¹' unitCone u c = axialCapBody c := by
    ext p
    simp only [Set.mem_preimage,unitCone,axialCapBody,Set.mem_setOf_eq,e.norm_map,hi]
  have hm := e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding (unitCone u c)
  rw [heq] at hm
  rw [← hm,axialCapBody_volume c hc hc1]

theorem unitCap_solidAngle (u : Pt) (hu : ‖u‖ = 1) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    solidAngle (unitCap u c) = ENNReal.ofReal (2*Real.pi*(1-c)) := by
  rw [solidAngle,(volume : Measure Pt).toSphere_apply' (unitCap_isClosed u c).measurableSet,
    unitCap_cone,measure_diff_null (measure_union_null (measure_singleton 0)
      (Measure.addHaar_sphere volume (0 : Pt) 1)),unitCone_volume u hu c hc hc1]
  have hd : Module.finrank ℝ Pt = 3 := by simp [Pt]
  rw [hd]
  change (3 : ℝ≥0∞)*ENNReal.ofReal ((2*Real.pi/3)*(1-c)) = _
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

theorem unitCap_real_area (u : Pt) (hu : ‖u‖ = 1) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    solidAngle.real (unitCap u c) = 2*Real.pi*(1-c) := by
  rw [Measure.real,unitCap_solidAngle u hu c hc hc1,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (sub_nonneg.mpr hc1))]

theorem physicalDiskDirections_area (u : Pt) (hu : ‖u‖ = 1)
    (s : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6) :
    solidAngle.real (physicalDiskDirections u s) = 2*Real.pi*(1-physicalDiskCos s) := by
  have hb := physicalDiskCos_bounds s hs hs7
  exact unitCap_real_area u hu (physicalDiskCos s) (by linarith [hb.1]) hb.2.1

#print axioms axialCapBody_volume
#print axioms unitCap_real_area
#print axioms physicalDiskDirections_area
end Erdos1084.Chain3D.PaperB
