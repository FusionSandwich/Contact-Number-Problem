import PaperBCompletion.ActualCapSectorMeasurePolar

namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Interval

def capSectorDisk (q theta : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1^2+p.2^2≤q ∧ capSectorPlaneArg p∈Icc (-theta/2) (theta/2)}

theorem capSectorDisk_measurable (q theta : ℝ) : MeasurableSet (capSectorDisk q theta) :=
  (isClosed_le (by fun_prop : Continuous (fun p:ℝ×ℝ=>p.1^2+p.2^2))
    continuous_const).measurableSet.inter (capSectorPlaneArg_measurable measurableSet_Icc)

theorem capSectorDisk_area (q theta : ℝ) (hq : 0≤q)
    (ht0 : 0≤theta) (ht2 : theta<2*Real.pi) :
    volume (capSectorDisk q theta)=ENNReal.ofReal (theta*q/2) := by
  rw [←lintegral_indicator_one (capSectorDisk_measurable q theta),
    ←Erdos1084.Chain3D.PaperB.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1*(capSectorDisk q theta).indicator 1 (polarCoord.symm p))=_
  have he : (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1*(capSectorDisk q theta).indicator 1 (polarCoord.symm p))=
      ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        if p.2∈Icc (-theta/2) (theta/2) then
          if p.1^2≤q then ENNReal.ofReal p.1 else 0 else 0 := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    beta_reduce
    have hs : (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2=p.1^2 := by
      calc
        _=p.1^2*((Real.cos p.2)^2+(Real.sin p.2)^2) := by ring
        _=_ := by rw [Real.cos_sq_add_sin_sq];ring
    have harg := capSectorPlaneArg_polar p.1 p.2 hp.1 hp.2
    change capSectorPlaneArg (p.1*Real.cos p.2,p.1*Real.sin p.2)=p.2 at harg
    have hiff : polarCoord.symm p∈capSectorDisk q theta ↔
        p.1^2≤q ∧ p.2∈Icc (-theta/2) (theta/2) := by
      simp only [capSectorDisk,Set.mem_setOf_eq,
        polarCoord_symm_apply,hs,harg]
    by_cases hm : polarCoord.symm p∈capSectorDisk q theta
    · rw [Set.indicator_of_mem hm]
      have h := hiff.mp hm
      simp only [Pi.one_apply,mul_one,if_pos h.1,if_pos h.2]
    · rw [Set.indicator_of_notMem hm,mul_zero]
      by_cases ha : p.2∈Icc (-theta/2) (theta/2)
      · have hr : ¬p.1^2≤q := fun h=>hm (hiff.mpr ⟨h,ha⟩)
        rw [if_pos ha,if_neg hr]
      · rw [if_neg ha]
  rw [he]
  have hrad : Measurable (fun p:ℝ×ℝ =>
      if p.1^2≤q then ENNReal.ofReal p.1 else 0) :=
    Measurable.ite (isClosed_le (by fun_prop) continuous_const).measurableSet
      (ENNReal.measurable_ofReal.comp measurable_fst) measurable_const
  have hF : Measurable (fun p:ℝ×ℝ => if p.2∈Icc (-theta/2) (theta/2) then
      if p.1^2≤q then ENNReal.ofReal p.1 else 0 else 0) :=
    Measurable.ite (measurable_snd measurableSet_Icc) hrad measurable_const
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod_symm _ hF.aemeasurable]
  have hinner (phi : ℝ) :
      (∫⁻ rho in Ioi (0:ℝ), if phi∈Icc (-theta/2) (theta/2) then
        if rho^2≤q then ENNReal.ofReal rho else 0 else 0)=
      if phi∈Icc (-theta/2) (theta/2) then ENNReal.ofReal (q/2) else 0 := by
    by_cases h : phi∈Icc (-theta/2) (theta/2)
    · simp only [h,if_true,capSector_radial_integral q hq]
    · simp only [h,if_false,lintegral_zero]
  simp_rw [hinner]
  have hindicator : (fun phi : ℝ=>if phi∈Icc (-theta/2) (theta/2) then
      ENNReal.ofReal (q/2) else 0)=
      (Icc (-theta/2) (theta/2)).indicator (fun _ : ℝ=>ENNReal.ofReal (q/2)) := by
    funext phi
    by_cases h : phi∈Icc (-theta/2) (theta/2) <;> simp [Set.indicator,h]
  rw [hindicator]
  rw [setLIntegral_indicator measurableSet_Icc]
  have hsub : Icc (-theta/2) (theta/2)⊆Ioo (-Real.pi) Real.pi := by
    intro phi hphi
    constructor <;> linarith [hphi.1,hphi.2]
  rw [Set.inter_eq_left.mpr hsub,lintegral_const,Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter,Real.volume_Icc]
  rw [←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤q/2)]
  congr 1
  ring

#print axioms capSectorDisk_measurable
#print axioms capSectorDisk_area
end Erdos1084.PaperBCompletion
