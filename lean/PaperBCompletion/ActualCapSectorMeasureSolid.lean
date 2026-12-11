import PaperBCompletion.ActualCapSectorMeasureDisk

namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Interval

def capSectorSolid (l u : ℝ) (f : ℝ → ℝ) (theta : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1∈Icc l u ∧ p.2∈capSectorDisk (f p.1) theta}

theorem capSectorSolid_volume (l u : ℝ) (hlu : l≤u) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ z∈Icc l u,0≤f z)
    (theta : ℝ) (ht0 : 0≤theta) (ht2 : theta<2*Real.pi) :
    volume (capSectorSolid l u f theta)=
      ENNReal.ofReal (∫ z in l..u, theta*f z/2) := by
  have hm : MeasurableSet (capSectorSolid l u f theta) := by
    change MeasurableSet {p:ℝ×ℝ×ℝ | p.1∈Icc l u ∧
      (p.2.1^2+p.2.2^2≤f p.1 ∧ capSectorPlaneArg p.2∈Icc (-theta/2) (theta/2))}
    exact (measurable_fst measurableSet_Icc).inter
      ((isClosed_le (by fun_prop) (hf.comp continuous_fst)).measurableSet.inter
        ((capSectorPlaneArg_measurable.comp measurable_snd) measurableSet_Icc))
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun z=>volume (Prod.mk z ⁻¹' capSectorSolid l u f theta))=
      (Icc l u).indicator (fun z=>ENNReal.ofReal (theta*f z/2)) := by
    funext z
    by_cases hz : z∈Icc l u
    · have heq : Prod.mk z ⁻¹' capSectorSolid l u f theta=capSectorDisk (f z) theta := by
        ext p
        change (z∈Icc l u ∧ p∈capSectorDisk (f z) theta) ↔ p∈capSectorDisk (f z) theta
        exact and_iff_right hz
      rw [heq,Set.indicator_of_mem hz,capSectorDisk_area _ theta (hn z hz) ht0 ht2]
    · have heq : Prod.mk z ⁻¹' capSectorSolid l u f theta=∅ := by
        ext p
        change (z∈Icc l u ∧ p∈capSectorDisk (f z) theta) ↔ False
        exact ⟨fun h=>hz h.1,False.elim⟩
      rw [heq,Set.indicator_of_notMem hz,measure_empty]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hi : IntegrableOn (fun z=>theta*f z/2) (Icc l u) :=
    (by fun_prop : Continuous (fun z=>theta*f z/2)).continuousOn.integrableOn_Icc
  have hnn : 0≤ᵐ[volume.restrict (Icc l u)] (fun z=>theta*f z/2) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall (fun z hz=>div_nonneg (mul_nonneg ht0 (hn z hz)) (by norm_num))
  rw [←ofReal_integral_eq_lintegral_ofReal hi hnn,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hlu]

theorem capSector_coneSection_integral (c : ℝ) (hc : 0<c) (hc1 : c≤1) (theta : ℝ) :
    (∫ z in (0:ℝ)..(1:ℝ), theta*coneSection c z/2)=theta*(1-c)/3 := by
  have H := coneSection_integral c hc hc1
  rw [intervalIntegral.integral_const_mul] at H
  have hI : (∫ z in (0:ℝ)..(1:ℝ), coneSection c z)=(2/3 : ℝ)*(1-c) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    convert H using 1 <;> ring
  have he : (fun z=>theta*coneSection c z/2)=(fun z=>(theta/2)*coneSection c z) := by
    funext z;ring
  rw [he,intervalIntegral.integral_const_mul,hI]
  ring

theorem capSectorSolid_cone_volume (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (theta : ℝ) (ht0 : 0≤theta) (ht2 : theta<2*Real.pi) :
    volume (capSectorSolid 0 1 (coneSection c) theta)=ENNReal.ofReal (theta*(1-c)/3) := by
  rw [capSectorSolid_volume 0 1 (by norm_num) _ (by unfold coneSection;fun_prop)
    (by
      intro z hz
      apply le_min
      · exact mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg c)) (sq_nonneg z)
      · nlinarith [hz.1,hz.2]) theta ht0 ht2,capSector_coneSection_integral c hc hc1 theta]

#print axioms capSectorSolid_volume
#print axioms capSectorSolid_cone_volume
end Erdos1084.PaperBCompletion
