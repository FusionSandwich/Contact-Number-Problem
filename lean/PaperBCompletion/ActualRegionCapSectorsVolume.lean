import PaperBCompletion.ActualRegionCapSectorsAzimuth

/-! Actual arbitrary-azimuth cap volume by the already qualified cap-section
integral. No radial or axial integration is reproved. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Interval

def regionAzimuthSolid (c : ℝ) (E : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1∈Icc (0:ℝ) 1 ∧ p.2∈regionAzimuthDisk (coneSection c p.1) E}

theorem regionAzimuthSolid_volume (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E⊆Ioo (-Real.pi) Real.pi) :
    volume (regionAzimuthSolid c E)=ENNReal.ofReal ((1-c)*volume.real E/3) := by
  have hf : Continuous (coneSection c) := by unfold coneSection;fun_prop
  have hn (z : ℝ) (hz : z∈Icc (0:ℝ) 1) : 0≤coneSection c z := by
    apply le_min
    · exact mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg c)) (sq_nonneg z)
    · nlinarith [hz.1,hz.2]
  have hm : MeasurableSet (regionAzimuthSolid c E) := by
    change MeasurableSet {p:ℝ×ℝ×ℝ | p.1∈Icc (0:ℝ) 1 ∧
      (p.2.1^2+p.2.2^2≤coneSection c p.1 ∧ capSectorPlaneArg p.2∈E)}
    exact (measurable_fst measurableSet_Icc).inter
      ((isClosed_le (by fun_prop) (hf.comp continuous_fst)).measurableSet.inter
        ((capSectorPlaneArg_measurable.comp measurable_snd) hE))
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun z=>volume (Prod.mk z ⁻¹' regionAzimuthSolid c E))=
      (Icc (0:ℝ) 1).indicator (fun z=>ENNReal.ofReal (volume.real E*coneSection c z/2)) := by
    funext z
    by_cases hz : z∈Icc (0:ℝ) 1
    · have heq : Prod.mk z ⁻¹' regionAzimuthSolid c E=regionAzimuthDisk (coneSection c z) E := by
        ext p
        change (z∈Icc (0:ℝ) 1 ∧ p∈regionAzimuthDisk (coneSection c z) E) ↔ p∈regionAzimuthDisk (coneSection c z) E
        exact and_iff_right hz
      rw [heq,Set.indicator_of_mem hz,regionAzimuthDisk_real_factor _ E (hn z hz) hE hsub]
    · have heq : Prod.mk z ⁻¹' regionAzimuthSolid c E=∅ := by
        ext p
        change (z∈Icc (0:ℝ) 1 ∧ p∈regionAzimuthDisk (coneSection c z) E) ↔ False
        exact ⟨fun h=>hz h.1,False.elim⟩
      rw [heq,Set.indicator_of_notMem hz,measure_empty]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hi : IntegrableOn (fun z=>volume.real E*coneSection c z/2) (Icc (0:ℝ) 1) :=
    (by fun_prop : Continuous (fun z=>volume.real E*coneSection c z/2)).continuousOn.integrableOn_Icc
  have hnn : 0≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun z=>volume.real E*coneSection c z/2) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall (fun z hz=>div_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (hn z hz)) (by norm_num))
  rw [←ofReal_integral_eq_lintegral_ofReal hi hnn,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    capSector_coneSection_integral c hc hc1 (volume.real E)]
  congr 1
  ring

#print axioms regionAzimuthSolid_volume
end Erdos1084.PaperBCompletion
