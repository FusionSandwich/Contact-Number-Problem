import PaperBCompletion.ActualCapSectorMeasure

/-! Exact area for arbitrary measurable actual azimuth sets. The radial
q/2 and cap-section integrals are reused from the qualified sector packet. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Interval

def regionAzimuthDisk (q : ℝ) (E : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1^2+p.2^2≤q ∧ capSectorPlaneArg p∈E}

theorem regionAzimuthDisk_measurable (q : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    MeasurableSet (regionAzimuthDisk q E) :=
  (isClosed_le (by fun_prop : Continuous (fun p:ℝ×ℝ=>p.1^2+p.2^2))
    continuous_const).measurableSet.inter (capSectorPlaneArg_measurable hE)

theorem regionAzimuthDisk_area (q : ℝ) (E : Set ℝ) (hq : 0≤q)
    (hE : MeasurableSet E) (hsub : E⊆Ioo (-Real.pi) Real.pi) :
    volume (regionAzimuthDisk q E)=ENNReal.ofReal (q/2)*volume E := by
  rw [←lintegral_indicator_one (regionAzimuthDisk_measurable q E hE),
    ←Erdos1084.Chain3D.PaperB.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1*(regionAzimuthDisk q E).indicator 1 (polarCoord.symm p))=_
  have he : (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1*(regionAzimuthDisk q E).indicator 1 (polarCoord.symm p))=
      ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        if p.2∈E then if p.1^2≤q then ENNReal.ofReal p.1 else 0 else 0 := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    beta_reduce
    have hs : (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2=p.1^2 := by
      calc
        _=p.1^2*((Real.cos p.2)^2+(Real.sin p.2)^2) := by ring
        _=_ := by rw [Real.cos_sq_add_sin_sq];ring
    have harg := capSectorPlaneArg_polar p.1 p.2 hp.1 hp.2
    change capSectorPlaneArg (p.1*Real.cos p.2,p.1*Real.sin p.2)=p.2 at harg
    have hiff : polarCoord.symm p∈regionAzimuthDisk q E ↔ p.1^2≤q ∧ p.2∈E := by
      simp only [regionAzimuthDisk,Set.mem_setOf_eq,polarCoord_symm_apply,hs,harg]
    by_cases hm : polarCoord.symm p∈regionAzimuthDisk q E
    · rw [Set.indicator_of_mem hm]
      have h := hiff.mp hm
      simp only [Pi.one_apply,mul_one,if_pos h.1,if_pos h.2]
    · rw [Set.indicator_of_notMem hm,mul_zero]
      by_cases ha : p.2∈E
      · have hr : ¬p.1^2≤q := fun h=>hm (hiff.mpr ⟨h,ha⟩)
        rw [if_pos ha,if_neg hr]
      · rw [if_neg ha]
  rw [he]
  have hrad : Measurable (fun p:ℝ×ℝ => if p.1^2≤q then ENNReal.ofReal p.1 else 0) :=
    Measurable.ite (isClosed_le (by fun_prop) continuous_const).measurableSet
      (ENNReal.measurable_ofReal.comp measurable_fst) measurable_const
  have hF : Measurable (fun p:ℝ×ℝ => if p.2∈E then
      if p.1^2≤q then ENNReal.ofReal p.1 else 0 else 0) :=
    Measurable.ite (measurable_snd hE) hrad measurable_const
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod_symm _ hF.aemeasurable]
  have hinner (phi : ℝ) :
      (∫⁻ rho in Ioi (0:ℝ), if phi∈E then if rho^2≤q then ENNReal.ofReal rho else 0 else 0)=
      if phi∈E then ENNReal.ofReal (q/2) else 0 := by
    by_cases h : phi∈E
    · simp only [h,if_true,capSector_radial_integral q hq]
    · simp only [h,if_false,lintegral_zero]
  simp_rw [hinner]
  have hindicator : (fun phi : ℝ=>if phi∈E then ENNReal.ofReal (q/2) else 0)=
      E.indicator (fun _ : ℝ=>ENNReal.ofReal (q/2)) := by
    funext phi
    by_cases h : phi∈E <;> simp [Set.indicator,h]
  rw [hindicator,setLIntegral_indicator hE,Set.inter_eq_left.mpr hsub,
    lintegral_const,Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter]

/-- The bounded chart proves finiteness; the azimuth measure is not an
unverified supplied area. -/
theorem regionAzimuthDisk_real_factor (q : ℝ) (E : Set ℝ) (hq : 0≤q)
    (hE : MeasurableSet E) (hsub : E⊆Ioo (-Real.pi) Real.pi) :
    volume (regionAzimuthDisk q E)=ENNReal.ofReal (volume.real E*q/2) := by
  have hchart : volume (Ioo (-Real.pi) Real.pi)≠⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hfin : volume E≠⊤ := ne_top_of_le_ne_top hchart (measure_mono hsub)
  rw [regionAzimuthDisk_area q E hq hE hsub,←ENNReal.ofReal_toReal hfin,
    ←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤q/2)]
  congr 1
  change (q/2)*(volume E).toReal=(volume E).toReal*q/2
  ring

#print axioms regionAzimuthDisk_area
#print axioms regionAzimuthDisk_real_factor
end Erdos1084.PaperBCompletion
