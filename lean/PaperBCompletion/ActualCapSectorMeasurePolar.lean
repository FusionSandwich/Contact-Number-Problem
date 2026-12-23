import Chain3D.PaperBCylindricalKernel
import Chain3D.PaperBCapIntegration
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Exact polar ingredients for actual cap sectors. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Interval

noncomputable def capSectorPlaneArg (p : ℝ × ℝ) : ℝ := Complex.arg ⟨p.1,p.2⟩

theorem capSectorPlaneArg_measurable : Measurable capSectorPlaneArg := by
  apply Complex.measurable_arg.comp
  have h : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)+(p.2 : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  simpa only [Complex.mk_eq_add_mul_I] using h.measurable

theorem capSectorPlaneArg_polar (rho phi : ℝ) (hr : 0<rho)
    (hp : phi∈Ioo (-Real.pi) Real.pi) :
    capSectorPlaneArg (polarCoord.symm (rho,phi))=phi := by
  unfold capSectorPlaneArg
  rw [polarCoord_symm_apply]
  have H := Complex.arg_mul_cos_add_sin_mul_I hr ⟨hp.1,hp.2.le⟩
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin] at H
  convert H using 1
  congr 1
  rw [Complex.mk_eq_add_mul_I,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem capSector_radial_integral (q : ℝ) (hq : 0≤q) :
    (∫⁻ rho in Ioi (0 : ℝ), if rho^2≤q then ENNReal.ofReal rho else 0)=
      ENNReal.ofReal (q/2) := by
  have he : (∫⁻ rho in Ioi (0 : ℝ), if rho^2≤q then ENNReal.ofReal rho else 0)=
      ∫⁻ rho in Ioi (0 : ℝ), (Icc (0 : ℝ) (Real.sqrt q)).indicator
        (fun rho => ENNReal.ofReal rho) rho := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro rho hr
    beta_reduce
    have hs : rho^2≤q ↔ rho∈Icc (0:ℝ) (Real.sqrt q) := by
      have H := Real.sq_sqrt hq
      have H0 := Real.sqrt_nonneg q
      constructor <;> intro h
      · exact ⟨hr.le,by nlinarith⟩
      · nlinarith [h.1,h.2]
    by_cases H : rho^2≤q
    · rw [if_pos H,Set.indicator_of_mem (hs.mp H)]
    · rw [if_neg H,Set.indicator_of_notMem (fun h => H (hs.mpr h))]
  rw [he,setLIntegral_indicator measurableSet_Icc]
  have hi : Icc (0:ℝ) (Real.sqrt q)∩Ioi 0=Ioc 0 (Real.sqrt q) := by
    ext x
    simp only [mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]
    constructor <;> intro h
    · exact ⟨h.2,h.1.2⟩
    · exact ⟨⟨h.1.le,h.2⟩,h.1⟩
  rw [hi]
  have hInt : IntegrableOn (fun rho:ℝ=>rho) (Ioc 0 (Real.sqrt q)) :=
    continuous_id.intervalIntegrable 0 (Real.sqrt q) |>.1
  have hn : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) (Real.sqrt q))] (fun rho:ℝ=>rho) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Filter.Eventually.of_forall (fun rho h => h.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hn,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg q),integral_id]
  congr 1
  rw [Real.sq_sqrt hq]
  norm_num

#print axioms capSectorPlaneArg_measurable
#print axioms capSectorPlaneArg_polar
#print axioms capSector_radial_integral
end Erdos1084.PaperBCompletion
