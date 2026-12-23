import PaperBCompletion.TriangleJoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The actual continuous two-high-corner envelope; no derivative premise. -/

namespace Erdos1084.PaperBCompletion

open Set

noncomputable def triangleHighDomain : Set ℝ := Icc triangleThreshold (Real.pi/2)
noncomputable def triangleHighCos (A B : ℝ) : ℝ :=
  (1/2)*Real.sin A*Real.sin B-Real.cos A*Real.cos B
noncomputable def triangleHighNumer (A B : ℝ) : ℝ :=
  (1/2)*Real.cos A*Real.sin B+Real.sin A*Real.cos B
noncomputable def triangleHighThird (A B : ℝ) : ℝ := Real.arccos (triangleHighCos A B)
noncomputable def triangleHighEnvelope (A B : ℝ) : ℝ :=
  A+B+triangleHighThird A B-Real.pi-triangleBaseArea-
    cornerPayment (A-triangleThreshold)-cornerPayment (B-triangleThreshold)

theorem triangle_high_excess_mem (A : ℝ) (hA : A ∈ triangleHighDomain) :
    A-triangleThreshold ∈ cornerPaymentDomain := by
  constructor
  · exact sub_nonneg.mpr hA.1
  · linarith only [hA.2]

theorem triangle_high_trig_bounds (A : ℝ) (hA : A ∈ triangleHighDomain) :
    (0 ≤ Real.cos A ∧ Real.cos A ≤ (1/3 : ℝ)) ∧
      ((2/3 : ℝ) ≤ Real.sin A ∧ Real.sin A ≤ 1) := by
  have hc := cornerPayment_cos_bounds (A-triangleThreshold) (triangle_high_excess_mem A hA)
  have he : triangleThreshold+(A-triangleThreshold) = A := by ring
  rw [he] at hc
  have ht0 : 0 ≤ triangleThreshold := Real.arccos_nonneg _
  have hs0 : 0 ≤ Real.sin A := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith only [ht0,hA.1]) (by linarith only [hA.2,Real.pi_pos])
  have hc2 := pow_le_pow_left₀ hc.1 hc.2 2
  have hslo : (2/3 : ℝ) ≤ Real.sin A := by
    nlinarith only [hs0,hc2,Real.sin_sq_add_cos_sq A]
  exact ⟨hc,hslo,Real.sin_le_one A⟩

theorem triangleHighCos_bounds (A B : ℝ)
    (hA : A ∈ triangleHighDomain) (hB : B ∈ triangleHighDomain) :
    0 ≤ triangleHighCos A B ∧ triangleHighCos A B ≤ (1/2 : ℝ) := by
  have ha := triangle_high_trig_bounds A hA
  have hb := triangle_high_trig_bounds B hB
  have hsa : 0 ≤ Real.sin A := by linarith only [ha.2.1]
  have hsb : 0 ≤ Real.sin B := by linarith only [hb.2.1]
  have hss := mul_le_mul ha.2.1 hb.2.1 (by norm_num : (0 : ℝ) ≤ 2/3) hsa
  have hcc := mul_le_mul ha.1.2 hb.1.2 hb.1.1 (by norm_num : (0 : ℝ) ≤ 1/3)
  have hss1 := mul_le_mul ha.2.2 hb.2.2 hsb (by norm_num : (0 : ℝ) ≤ 1)
  have hcc0 := mul_nonneg ha.1.1 hb.1.1
  unfold triangleHighCos
  constructor <;> nlinarith only [hss,hcc,hss1,hcc0]

theorem triangleHighNumer_bounds (A B : ℝ)
    (hA : A ∈ triangleHighDomain) (hB : B ∈ triangleHighDomain) :
    0 ≤ triangleHighNumer A B ∧ triangleHighNumer A B ≤ (1/2 : ℝ) := by
  have ha := triangle_high_trig_bounds A hA
  have hb := triangle_high_trig_bounds B hB
  have hsa : 0 ≤ Real.sin A := by linarith only [ha.2.1]
  have hsb : 0 ≤ Real.sin B := by linarith only [hb.2.1]
  have h1 := mul_le_mul ha.1.2 hb.2.2 hsb (by norm_num : (0 : ℝ) ≤ 1/3)
  have h2 := mul_le_mul ha.2.2 hb.1.2 hb.1.1 (by norm_num : (0 : ℝ) ≤ 1)
  have h10 := mul_nonneg ha.1.1 hsb
  have h20 := mul_nonneg hsa hb.1.1
  unfold triangleHighNumer
  constructor <;> nlinarith only [h1,h2,h10,h20]

theorem triangleHighThird_root_lower (A B : ℝ)
    (hA : A ∈ triangleHighDomain) (hB : B ∈ triangleHighDomain) :
    (3/4 : ℝ) ≤ Real.sqrt (1-(triangleHighCos A B)^2) := by
  have hr := triangleHighCos_bounds A B hA hB
  have hp := pow_le_pow_left₀ hr.1 hr.2 2
  have hn : 0 ≤ 1-(triangleHighCos A B)^2 := by nlinarith only [hp]
  have hs := Real.sq_sqrt hn
  apply triangle_nonneg_le_of_sq_le (by norm_num) (Real.sqrt_nonneg _)
  nlinarith only [hs,hp]

theorem triangleHighCos_hasDerivAt (A B : ℝ) :
    HasDerivAt (fun a => triangleHighCos a B) (triangleHighNumer A B) A := by
  have hh := (((Real.hasDerivAt_sin A).const_mul (1/2)).mul_const (Real.sin B)).sub
    ((Real.hasDerivAt_cos A).mul_const (Real.cos B))
  convert hh using 1
  · funext a
    simp [triangleHighCos]
  · unfold triangleHighNumer
    ring

theorem triangleHighThird_hasDerivAt (A B : ℝ)
    (hA : A ∈ triangleHighDomain) (hB : B ∈ triangleHighDomain) :
    HasDerivAt (fun a => triangleHighThird a B)
      (-triangleHighNumer A B/Real.sqrt (1-(triangleHighCos A B)^2)) A := by
  have hr := triangleHighCos_bounds A B hA hB
  have h1 : triangleHighCos A B ≠ -1 := ne_of_gt (by linarith only [hr.1])
  have h2 : triangleHighCos A B ≠ 1 := ne_of_lt (by linarith only [hr.2])
  have hh : HasDerivAt (Real.arccos ∘ fun a => triangleHighCos a B)
      (-(1 / Real.sqrt (1-(triangleHighCos A B)^2)) * triangleHighNumer A B) A :=
    HasDerivAt.comp (h₂ := Real.arccos) (h := fun a => triangleHighCos a B) A
      (Real.hasDerivAt_arccos h1 h2) (triangleHighCos_hasDerivAt A B)
  have hh' : HasDerivAt (fun a => triangleHighThird a B)
      (-(1 / Real.sqrt (1-(triangleHighCos A B)^2)) * triangleHighNumer A B) A := hh
  have e : -triangleHighNumer A B/Real.sqrt (1-(triangleHighCos A B)^2) =
      -(1 / Real.sqrt (1-(triangleHighCos A B)^2)) * triangleHighNumer A B := by ring
  rw [e]
  exact hh'

theorem triangleHighEnvelope_hasDerivAt (A B : ℝ)
    (hA : A ∈ triangleHighDomain) (hB : B ∈ triangleHighDomain) :
    HasDerivAt (fun a => triangleHighEnvelope a B)
      (1-triangleHighNumer A B/Real.sqrt (1-(triangleHighCos A B)^2)-
        isoCornerSlope (triangleThreshold+(A-triangleThreshold))) A := by
  have hp := (cornerPayment_hasDerivAt (A-triangleThreshold)).comp A
    ((hasDerivAt_id A).sub_const triangleThreshold)
  have hh := ((((((hasDerivAt_id A).add_const B).add
    (triangleHighThird_hasDerivAt A B hA hB)).sub_const Real.pi).sub_const
    triangleBaseArea).sub hp).sub_const (cornerPayment (B-triangleThreshold))
  have hh' : HasDerivAt (fun a => triangleHighEnvelope a B)
      (1 + -triangleHighNumer A B/Real.sqrt (1-(triangleHighCos A B)^2) -
        isoCornerSlope (triangleThreshold+(A-triangleThreshold)) * 1) A := hh
  refine hh'.congr_deriv ?_
  ring

theorem triangleHighEnvelope_deriv_nonneg (A B : ℝ)
    (hA : A ∈ triangleHighDomain) (hB : B ∈ triangleHighDomain) :
    0 ≤ deriv (fun a => triangleHighEnvelope a B) A := by
  have hn := triangleHighNumer_bounds A B hA hB
  have hd := triangleHighThird_root_lower A B hA hB
  have hdpos : 0 < Real.sqrt (1-(triangleHighCos A B)^2) := by linarith only [hd]
  have hratio : triangleHighNumer A B/Real.sqrt (1-(triangleHighCos A B)^2) ≤ (2/3 : ℝ) := by
    apply (div_le_iff₀ hdpos).2
    linarith only [hn.2,hd]
  have hh := (cornerPayment_derivative_bounds (A-triangleThreshold)
    (triangle_high_excess_mem A hA)).2
  rw [(cornerPayment_hasDerivAt (A-triangleThreshold)).deriv] at hh
  rw [(triangleHighEnvelope_hasDerivAt A B hA hB).deriv]
  linarith only [hratio,hh]

theorem triangleHighEnvelope_monotone_first (B : ℝ) (hB : B ∈ triangleHighDomain) :
    MonotoneOn (fun a => triangleHighEnvelope a B) triangleHighDomain := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun A hA => (triangleHighEnvelope_hasDerivAt A B hA hB).continuousAt.continuousWithinAt)
  · intro A hA
    exact (triangleHighEnvelope_hasDerivAt A B (interior_subset hA) hB).differentiableAt.differentiableWithinAt
  · intro A hA
    exact triangleHighEnvelope_deriv_nonneg A B (interior_subset hA) hB

theorem triangleHighEnvelope_symm (A B : ℝ) : triangleHighEnvelope A B = triangleHighEnvelope B A := by
  have he : triangleHighCos A B = triangleHighCos B A := by unfold triangleHighCos; ring
  unfold triangleHighEnvelope triangleHighThird
  rw [he]
  ring

theorem triangleHighEnvelope_base : triangleHighEnvelope triangleThreshold triangleThreshold = 0 := by
  have ht := Real.sin_sq_add_cos_sq triangleThreshold
  rw [triangleThreshold_cos] at ht
  have hr : triangleHighCos triangleThreshold triangleThreshold = (1/3 : ℝ) := by
    unfold triangleHighCos
    rw [triangleThreshold_cos]
    nlinarith only [ht]
  unfold triangleHighEnvelope triangleHighThird
  rw [hr]
  change triangleThreshold+triangleThreshold+triangleThreshold-Real.pi-triangleBaseArea-
    cornerPayment (triangleThreshold-triangleThreshold)-
    cornerPayment (triangleThreshold-triangleThreshold) = 0
  simp only [sub_self,cornerPayment_zero,sub_zero]
  unfold triangleBaseArea
  ring

theorem triangleHighEnvelope_nonneg (A B : ℝ)
    (hA : A ∈ triangleHighDomain) (hB : B ∈ triangleHighDomain) :
    0 ≤ triangleHighEnvelope A B := by
  have ht : triangleThreshold ∈ triangleHighDomain := ⟨le_rfl,triangleThreshold_bounds.2.le⟩
  have h1 := triangleHighEnvelope_monotone_first B hB ht hA hA.1
  have h2 := triangleHighEnvelope_monotone_first triangleThreshold ht ht hB hB.1
  change triangleHighEnvelope triangleThreshold B ≤ triangleHighEnvelope A B at h1
  change triangleHighEnvelope triangleThreshold triangleThreshold ≤ triangleHighEnvelope B triangleThreshold at h2
  rw [triangleHighEnvelope_symm B triangleThreshold,triangleHighEnvelope_base] at h2
  exact h2.trans h1

#print axioms triangleHighThird_hasDerivAt
#print axioms triangleHighEnvelope_deriv_nonneg
#print axioms triangleHighEnvelope_nonneg

end Erdos1084.PaperBCompletion
