import Chain3D.PaperBNativeCells
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact sections for the concrete native cells

These are statements about actual coordinate sections and Lebesgue area,
not a volume assumption hidden in a numerical certificate.
-/

namespace Erdos1084.Chain3D.PaperB

open Set MeasureTheory
open scoped ENNReal Interval

def closedStrip (l u : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc l u ∧ p.2 ∈ Icc 0 (f p.1)}

theorem closedStrip_volume (l u : ℝ) (hlu : l ≤ u) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ b ∈ Icc l u, 0 ≤ f b) :
    volume (closedStrip l u f) = ENNReal.ofReal (∫ b in (l)..(u), f b) := by
  have hm : MeasurableSet (closedStrip l u f) :=
    measurableSet_region_between_cc measurable_const hf.measurable measurableSet_Icc
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun b => volume (Prod.mk b ⁻¹' closedStrip l u f)) =
      (Icc l u).indicator (fun b => ENNReal.ofReal (f b)) := by
    funext b
    by_cases hb : b ∈ Icc l u
    · have heq : Prod.mk b ⁻¹' closedStrip l u f = Icc 0 (f b) := by
        ext t
        change (b ∈ Icc l u ∧ t ∈ Icc 0 (f b)) ↔ t ∈ Icc 0 (f b)
        exact and_iff_right hb
      rw [heq,Set.indicator_of_mem hb,Real.volume_Icc]
      simp
    · have heq : Prod.mk b ⁻¹' closedStrip l u f = ∅ := by
        ext t
        change (b ∈ Icc l u ∧ t ∈ Icc 0 (f b)) ↔ False
        simp only [hb,false_and]
      rw [heq,Set.indicator_of_notMem hb,measure_empty]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hfi : IntegrableOn f (Icc l u) := hf.continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc l u)] f :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hn)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]

/-- The actual positive-octant FCC body after uniform division by `sqrt 2`. -/
def fccOctant : Set (ℝ × ℝ × ℝ) := {q |
  0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    q.1+q.2.1 ≤ 1 ∧ q.1+q.2.2 ≤ 1 ∧ q.2.1+q.2.2 ≤ 1}

theorem fccOctant_section (a : ℝ) (ha : 0 ≤ a) (_ha1 : a ≤ 1) :
    {p : ℝ × ℝ | (a,p) ∈ fccOctant} =
      closedStrip 0 (1-a) (fun b => min (1-a) (1-b)) := by
  ext p
  simp only [fccOctant,closedStrip,Set.mem_setOf_eq,mem_Icc,le_min_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨⟨h2,by linarith⟩,h3,by linarith,by linarith⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4,h5⟩
    exact ⟨ha,h1,h3,by linarith,by linarith,by linarith⟩

theorem fccOctant_section_area (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    volume {p : ℝ × ℝ | (a,p) ∈ fccOctant} =
      ENNReal.ofReal (∫ b in (0)..(1-a), min (1-a) (1-b)) := by
  rw [fccOctant_section a ha ha1]
  apply closedStrip_volume _ _ (by linarith)
    _ (continuous_const.min (continuous_const.sub continuous_id))
  intro b hb
  change 0 ≤ min (1-a) (1-b)
  exact le_min (by linarith) (by linarith [hb.2])

theorem hcp_coordinate_section (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    {c : ℝ | (a,b,c) ∈ hcpCoordinateRegion} =
      if b ∈ Icc ((a-2)/3) ((2-a)/3) then
        Icc (-min ((2-a-b)/4) ((1+b)/2)) (min ((2-a-b)/4) ((1+b)/2))
      else ∅ := by
  ext c
  simp only [hcpCoordinateRegion,Set.mem_setOf_eq,abs_of_nonneg ha]
  by_cases hb : b ∈ Icc ((a-2)/3) ((2-a)/3)
  · simp only [hb,ite_true,mem_Icc,le_min_iff,neg_le,le_min_iff]
    have hab : a+3*|b| ≤ 2 := by
      rcases le_total 0 b with hb0 | hb0 <;>
        simp_all only [abs_of_nonneg,abs_of_nonpos] <;> linarith [hb.1,hb.2]
    rw [show a+b+4*|c| ≤ 2 ↔ |c| ≤ (2-a-b)/4 by constructor <;> intro h <;> linarith,
      show -b+2*|c| ≤ 1 ↔ |c| ≤ (1+b)/2 by constructor <;> intro h <;> linarith,
      abs_le,abs_le]
    constructor <;> intro h <;> simp_all only [and_true,true_and] <;>
      constructor <;> linarith
  · simp only [hb,ite_false,Set.mem_empty_iff_false,iff_false]
    intro h
    apply hb
    have hb1 := le_abs_self b
    have hb2 := neg_le_abs b
    exact ⟨by linarith [h.2.1],by linarith [h.2.1]⟩

theorem hcp_lower_height_branch (a b : ℝ) (hb : b ≤ -a/3) :
    min ((2-a-b)/4) ((1+b)/2) = (1+b)/2 := by
  apply min_eq_right
  linarith

theorem hcp_upper_height_branch (a b : ℝ) (hb : -a/3 ≤ b) :
    min ((2-a-b)/4) ((1+b)/2) = (2-a-b)/4 := by
  apply min_eq_left
  linarith

theorem affine_interval_integral (l u A B : ℝ) :
    (∫ x in (l)..(u), A+B*x) = A*(u-l)+B*(u^2-l^2)/2 := by
  have hB : IntervalIntegrable (fun x : ℝ => B*x) volume l u := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const hB, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id]
  simp only [smul_eq_mul]
  ring

theorem hcp_lower_section_integral (a : ℝ) :
    (∫ b in ((a-2)/3)..((-a/3)), (1+b)/2) = 2*(1-a)/9 := by
  have he : (fun b : ℝ => (1+b)/2) = (fun b => (1/2 : ℝ)+(1/2 : ℝ)*b) := by
    funext b; ring
  rw [he,affine_interval_integral]
  ring

theorem hcp_upper_section_integral (a : ℝ) :
    (∫ b in ((-a/3))..((2-a)/3), (2-a-b)/4) = (5-2*a)/18 := by
  have he : (fun b : ℝ => (2-a-b)/4) = (fun b => (2-a)/4+(-1/4 : ℝ)*b) := by
    funext b; ring
  rw [he,affine_interval_integral]
  ring

theorem hcp_section_integral (a : ℝ) (_ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ b in ((a-2)/3)..((2-a)/3), min ((2-a-b)/4) ((1+b)/2)) = 1/2-a/3 := by
  have hlo : (a-2)/3 ≤ -a/3 := by linarith
  have hhi : -a/3 ≤ (2-a)/3 := by linarith
  have hcont : Continuous (fun b : ℝ => min ((2-a-b)/4) ((1+b)/2)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hlow : (∫ b in ((a-2)/3)..((-a/3)), min ((2-a-b)/4) ((1+b)/2)) =
      ∫ b in ((a-2)/3)..((-a/3)), (1+b)/2 := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le hlo] at hb
    exact hcp_lower_height_branch a b hb.2
  have hupp : (∫ b in ((-a/3))..((2-a)/3), min ((2-a-b)/4) ((1+b)/2)) =
      ∫ b in ((-a/3))..((2-a)/3), (2-a-b)/4 := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le hhi] at hb
    exact hcp_upper_height_branch a b hb.1
  rw [hlow,hupp,hcp_lower_section_integral,hcp_upper_section_integral]
  ring

theorem fcc_section_integral_lower (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1/2) :
    (∫ b in (0)..(1-a), min (1-a) (1-b)) = 1/2-a^2 := by
  have hcont : Continuous (fun b : ℝ => min (1-a) (1-b)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a (1-a))]
  have hlow : (∫ b in (0)..(a), min (1-a) (1-b)) = ∫ b in (0)..(a), (1-a) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le ha] at hb
    exact min_eq_left (by linarith [hb.2])
  have hupp : (∫ b in (a)..(1-a), min (1-a) (1-b)) = ∫ b in (a)..(1-a), (1-b) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le (by linarith : a ≤ 1-a)] at hb
    exact min_eq_right (by linarith [hb.1])
  rw [hlow,hupp,intervalIntegral.integral_const]
  have he : (fun b : ℝ => 1-b) = (fun b => (1:ℝ)+(-1:ℝ)*b) := by funext b; ring
  rw [he,affine_interval_integral]
  simp only [smul_eq_mul]
  ring

theorem fcc_section_integral_upper (a : ℝ) (ha2 : 1/2 ≤ a) (ha1 : a ≤ 1) :
    (∫ b in (0)..(1-a), min (1-a) (1-b)) = (1-a)^2 := by
  have he : (∫ b in (0)..(1-a), min (1-a) (1-b)) = ∫ b in (0)..(1-a), (1-a) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le (by linarith : (0:ℝ) ≤ 1-a)] at hb
    exact min_eq_left (by linarith [hb.2])
  rw [he,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

def closedBand (l u : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc l u ∧ p.2 ∈ Icc (f p.1) (g p.1)}

theorem closedBand_volume (l u : ℝ) (hlu : l ≤ u) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ b ∈ Icc l u, f b ≤ g b) :
    volume (closedBand l u f g) = ENNReal.ofReal (∫ b in (l)..(u), g b-f b) := by
  have hm : MeasurableSet (closedBand l u f g) :=
    measurableSet_region_between_cc hf.measurable hg.measurable measurableSet_Icc
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun b => volume (Prod.mk b ⁻¹' closedBand l u f g)) =
      (Icc l u).indicator (fun b => ENNReal.ofReal (g b-f b)) := by
    funext b
    by_cases hb : b ∈ Icc l u
    · have heq : Prod.mk b ⁻¹' closedBand l u f g = Icc (f b) (g b) := by
        ext t
        change (b ∈ Icc l u ∧ t ∈ Icc (f b) (g b)) ↔ t ∈ Icc (f b) (g b)
        exact and_iff_right hb
      rw [heq,Set.indicator_of_mem hb,Real.volume_Icc]
    · have heq : Prod.mk b ⁻¹' closedBand l u f g = ∅ := by
        ext t
        change (b ∈ Icc l u ∧ t ∈ Icc (f b) (g b)) ↔ False
        simp only [hb,false_and]
      rw [heq,Set.indicator_of_notMem hb,measure_empty]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hfi : IntegrableOn (fun b => g b-f b) (Icc l u) :=
    (hg.sub hf).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc l u)] (fun b => g b-f b) :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall (fun b hb => sub_nonneg.mpr (hn b hb)))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]

theorem hcp_coordinate_section_band (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    {p : ℝ × ℝ | (a,p) ∈ hcpCoordinateRegion} =
      closedBand ((a-2)/3) ((2-a)/3)
        (fun b => -min ((2-a-b)/4) ((1+b)/2))
        (fun b => min ((2-a-b)/4) ((1+b)/2)) := by
  ext p
  have he := hcp_coordinate_section a p.1 ha ha1
  have he' := Set.ext_iff.mp he p.2
  change ((a,p) ∈ hcpCoordinateRegion) ↔
    (p.1 ∈ Icc ((a-2)/3) ((2-a)/3) ∧
      p.2 ∈ Icc (-min ((2-a-p.1)/4) ((1+p.1)/2)) (min ((2-a-p.1)/4) ((1+p.1)/2)))
  by_cases hb : p.1 ∈ Icc ((a-2)/3) ((2-a)/3) <;> simpa only [hb,ite_true,ite_false,
    true_and,false_and,Set.mem_empty_iff_false,Set.mem_setOf_eq] using he'

theorem hcp_coordinate_section_area (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    volume {p : ℝ × ℝ | (a,p) ∈ hcpCoordinateRegion} = ENNReal.ofReal (1-2*a/3) := by
  rw [hcp_coordinate_section_band a ha ha1,closedBand_volume _ _ (by linarith)]
  · have he : (fun b : ℝ => min ((2-a-b)/4) ((1+b)/2) - -min ((2-a-b)/4) ((1+b)/2)) =
        (fun b => 2*min ((2-a-b)/4) ((1+b)/2)) := by funext b; ring
    rw [he,intervalIntegral.integral_const_mul,hcp_section_integral a ha ha1]
    congr 1
    ring
  · fun_prop
  · fun_prop
  · intro b hb
    have hn : 0 ≤ min ((2-a-b)/4) ((1+b)/2) :=
      le_min (by linarith [hb.2]) (by linarith [hb.1])
    linarith

theorem hcp_coordinate_volume : volume hcpCoordinateRegion = ENNReal.ofReal (4/3 : ℝ) := by
  have hm : MeasurableSet hcpCoordinateRegion := by
    unfold hcpCoordinateRegion
    simp only [Set.setOf_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)) <;>
      exact measurableSet_le (by fun_prop) measurable_const
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun a : ℝ => volume (Prod.mk a ⁻¹' hcpCoordinateRegion)) =
      (Icc (-1:ℝ) 1).indicator (fun a => ENNReal.ofReal (1-2*|a|/3)) := by
    funext a
    by_cases ha : a ∈ Icc (-1:ℝ) 1
    · have heq : Prod.mk a ⁻¹' hcpCoordinateRegion =
          {p : ℝ × ℝ | (|a|,p) ∈ hcpCoordinateRegion} := by
        ext p
        simp only [hcpCoordinateRegion,Set.mem_preimage,Set.mem_setOf_eq,abs_abs]
      rw [heq,hcp_coordinate_section_area |a| (abs_nonneg a) (abs_le.mpr ha),
        Set.indicator_of_mem ha]
    · have heq : Prod.mk a ⁻¹' hcpCoordinateRegion = ∅ := by
        ext p
        change (|a| ≤ 1 ∧ _) ↔ False
        have hn : ¬|a| ≤ 1 := by simpa only [abs_le,mem_Icc] using ha
        simp only [hn,false_and]
      rw [heq,measure_empty,Set.indicator_of_notMem ha]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hcont : Continuous (fun a : ℝ => 1-2*|a|/3) := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1:ℝ) 1)] (fun a : ℝ => 1-2*|a|/3) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (fun a ha => by
      have hb := abs_le.mpr ha
      change 0 ≤ 1-2*|a|/3
      linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hnn,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hlo : (∫ a in ((-1:ℝ))..(0), 1-2*|a|/3) = ∫ a in ((-1:ℝ))..(0), (1+(2/3 : ℝ)*a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at ha
    change 1-2*|a|/3 = 1+(2/3 : ℝ)*a
    rw [abs_of_nonpos ha.2]
    ring
  have hhi : (∫ a in ((0:ℝ))..(1), 1-2*|a|/3) = ∫ a in ((0:ℝ))..(1), (1+(-2/3 : ℝ)*a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ha
    change 1-2*|a|/3 = 1+(-2/3 : ℝ)*a
    rw [abs_of_nonneg ha.1]
    ring
  rw [hlo,hhi,affine_interval_integral,affine_interval_integral]
  norm_num

noncomputable def fccOctantArea (a : ℝ) : ℝ := if a ≤ 1/2 then 1/2-a^2 else (1-a)^2

theorem fccOctantArea_continuous : Continuous fccOctantArea := by
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro a ha
  dsimp at ha
  rw [ha]
  norm_num

theorem fccOctantArea_integral : (∫ a in ((0:ℝ))..(1), fccOctantArea a) = 1/4 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (fccOctantArea_continuous.intervalIntegrable 0 (1/2))
    (fccOctantArea_continuous.intervalIntegrable (1/2) 1)]
  have hlo : (∫ a in ((0:ℝ))..((1/2)), fccOctantArea a) = ∫ a in ((0:ℝ))..((1/2)), (1/2-a^2) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ha
    exact if_pos ha.2
  have hhi : (∫ a in ((1/2:ℝ))..(1), fccOctantArea a) = ∫ a in ((1/2:ℝ))..(1), (1-a)^2 := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ha
    change (if a ≤ 1/2 then 1/2-a^2 else (1-a)^2) = (1-a)^2
    split_ifs with h
    · have he : a = 1/2 := le_antisymm h ha.1
      rw [he]; norm_num
    · rfl
  rw [hlo,hhi]
  have hlow : (∫ a in ((0:ℝ))..((1/2)), (1/2-a^2)) = 5/24 := by
    have hp : IntervalIntegrable (fun a : ℝ => a^2) volume 0 (1/2) := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const hp,
      intervalIntegral.integral_const,integral_pow]
    norm_num
  have hupp : (∫ a in ((1/2:ℝ))..(1), (1-a)^2) = 1/24 := by
    have heq : (fun a : ℝ => (1-a)^2) = (fun a => (1+(-2:ℝ)*a)+a^2) := by funext a; ring
    have hl : IntervalIntegrable (fun a : ℝ => 1+(-2:ℝ)*a) volume (1/2) 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    have hp : IntervalIntegrable (fun a : ℝ => a^2) volume (1/2) 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [heq,intervalIntegral.integral_add hl hp,affine_interval_integral,integral_pow]
    norm_num
  rw [hlow,hupp]
  norm_num

theorem fccOctant_volume : volume fccOctant = ENNReal.ofReal (1/4 : ℝ) := by
  have hm : MeasurableSet fccOctant := by
    unfold fccOctant
    simp only [Set.setOf_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))) <;>
      exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun a : ℝ => volume (Prod.mk a ⁻¹' fccOctant)) =
      (Icc (0:ℝ) 1).indicator (fun a => ENNReal.ofReal (fccOctantArea a)) := by
    funext a
    by_cases ha : a ∈ Icc (0:ℝ) 1
    · rw [show Prod.mk a ⁻¹' fccOctant = {p : ℝ × ℝ | (a,p) ∈ fccOctant} from rfl,
        fccOctant_section_area a ha.1 ha.2,Set.indicator_of_mem ha]
      by_cases ha2 : a ≤ 1/2
      · rw [fcc_section_integral_lower a ha.1 ha2,fccOctantArea,if_pos ha2]
      · rw [fcc_section_integral_upper a (le_of_lt (lt_of_not_ge ha2)) ha.2,
          fccOctantArea,if_neg ha2]
    · have heq : Prod.mk a ⁻¹' fccOctant = ∅ := by
        ext p
        change (0 ≤ a ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a+p.1 ≤ 1 ∧ a+p.2 ≤ 1 ∧ p.1+p.2 ≤ 1) ↔ False
        constructor
        · intro h
          exact ha ⟨h.1,by linarith [h.2.1,h.2.2.2.1]⟩
        · simp
      rw [heq,measure_empty,Set.indicator_of_notMem ha]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] fccOctantArea :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (fun a ha => by
      change 0 ≤ fccOctantArea a
      unfold fccOctantArea
      split_ifs with h
      · nlinarith [ha.1]
      · positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal fccOctantArea_continuous.continuousOn.integrableOn_Icc hnn,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  congr 1
  exact fccOctantArea_integral

theorem symmetric_abs_interval_integral (f : ℝ → ℝ) (hf : Continuous f)
    (u : ℝ) (hu : 0 ≤ u) :
    (∫ x in (-u)..(u), f |x|) = 2*(∫ x in (0)..(u), f x) := by
  have hc : Continuous (fun x : ℝ => f |x|) := hf.comp continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-u) 0) (hc.intervalIntegrable 0 u)]
  have hpos : (∫ x in (0)..(u), f |x|) = ∫ x in (0)..(u), f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hu] at hx
    change f |x| = f x
    rw [abs_of_nonneg hx.1]
  have hneg : (∫ x in (-u)..(0), f |x|) = ∫ x in (0)..(u), f |x| := by
    have he : (∫ x in (0)..(u), f |-x|) = ∫ x in (-u)..(0), f |x| := by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (f := fun x : ℝ => f |x|) (a := 0) (b := u))
    simpa only [abs_neg] using he.symm
  rw [hneg,hpos]
  ring

def fccCoordinateRegion : Set (ℝ × ℝ × ℝ) := {q |
  |q.1|+|q.2.1| ≤ 1 ∧ |q.1|+|q.2.2| ≤ 1 ∧ |q.2.1|+|q.2.2| ≤ 1}

theorem fcc_coordinate_section_band (a : ℝ) (ha : 0 ≤ a) (_ha1 : a ≤ 1) :
    {p : ℝ × ℝ | (a,p) ∈ fccCoordinateRegion} =
      closedBand (-(1-a)) (1-a)
        (fun b => -min (1-a) (1-|b|)) (fun b => min (1-a) (1-|b|)) := by
  ext p
  simp only [fccCoordinateRegion,closedBand,Set.mem_setOf_eq,abs_of_nonneg ha,
    mem_Icc,neg_le,le_min_iff]
  constructor
  · rintro ⟨h1,h2,h3⟩
    have hb1 := le_abs_self p.1
    have hb2 := neg_le_abs p.1
    have hc1 := le_abs_self p.2
    have hc2 := neg_le_abs p.2
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
    have hb : |p.1| ≤ 1-a := abs_le.mpr ⟨by linarith,by linarith⟩
    have hc : |p.2| ≤ 1-a := abs_le.mpr ⟨by linarith,by linarith⟩
    have hbc : |p.2| ≤ 1-|p.1| := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem fcc_coordinate_section_area (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    volume {p : ℝ × ℝ | (a,p) ∈ fccCoordinateRegion} = ENNReal.ofReal (4*fccOctantArea a) := by
  rw [fcc_coordinate_section_band a ha ha1,closedBand_volume _ _ (by linarith)]
  · have he : (fun b : ℝ => min (1-a) (1-|b|) - -min (1-a) (1-|b|)) =
        (fun b => 2*min (1-a) (1-|b|)) := by funext b; ring
    rw [he,intervalIntegral.integral_const_mul,
      symmetric_abs_interval_integral (fun b => min (1-a) (1-b)) (by fun_prop) (1-a) (by linarith)]
    by_cases ha2 : a ≤ 1/2
    · rw [fcc_section_integral_lower a ha ha2,fccOctantArea,if_pos ha2]
      congr 1; ring
    · rw [fcc_section_integral_upper a (le_of_lt (lt_of_not_ge ha2)) ha1,
        fccOctantArea,if_neg ha2]
      congr 1; ring
  · fun_prop
  · fun_prop
  · intro b hb
    have hab := abs_le.mpr hb
    have hn : 0 ≤ min (1-a) (1-|b|) := le_min (by linarith) (by linarith)
    linarith

theorem fcc_coordinate_volume : volume fccCoordinateRegion = ENNReal.ofReal (2 : ℝ) := by
  have hm : MeasurableSet fccCoordinateRegion := by
    unfold fccCoordinateRegion
    simp only [Set.setOf_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_) <;>
      exact measurableSet_le (by fun_prop) measurable_const
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : (fun a : ℝ => volume (Prod.mk a ⁻¹' fccCoordinateRegion)) =
      (Icc (-1:ℝ) 1).indicator (fun a => ENNReal.ofReal (4*fccOctantArea |a|)) := by
    funext a
    by_cases ha : a ∈ Icc (-1:ℝ) 1
    · have heq : Prod.mk a ⁻¹' fccCoordinateRegion =
          {p : ℝ × ℝ | (|a|,p) ∈ fccCoordinateRegion} := by
        ext p
        simp only [fccCoordinateRegion,Set.mem_preimage,Set.mem_setOf_eq,abs_abs]
      rw [heq,fcc_coordinate_section_area |a| (abs_nonneg a) (abs_le.mpr ha),Set.indicator_of_mem ha]
    · have heq : Prod.mk a ⁻¹' fccCoordinateRegion = ∅ := by
        ext p
        change (|a|+|p.1| ≤ 1 ∧ _) ↔ False
        constructor
        · intro h
          apply ha
          have hb : |a| ≤ 1 := by linarith [abs_nonneg p.1]
          exact abs_le.mp hb
        · simp
      rw [heq,measure_empty,Set.indicator_of_notMem ha]
  rw [he,lintegral_indicator measurableSet_Icc]
  have hcont : Continuous (fun a : ℝ => 4*fccOctantArea |a|) := by
    exact continuous_const.mul (fccOctantArea_continuous.comp continuous_abs)
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1:ℝ) 1)] (fun a : ℝ => 4*fccOctantArea |a|) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (fun a ha => by
      have hb := abs_le.mpr ha
      have hn : 0 ≤ fccOctantArea |a| := by
        unfold fccOctantArea
        split_ifs with hc
        · nlinarith [abs_nonneg a]
        · positivity
      change 0 ≤ 4*fccOctantArea |a|
      positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hnn,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  congr 1
  rw [intervalIntegral.integral_const_mul,
    symmetric_abs_interval_integral fccOctantArea fccOctantArea_continuous 1 (by norm_num),
    fccOctantArea_integral]
  norm_num

#print axioms hcp_coordinate_volume
#print axioms fcc_coordinate_volume
end Erdos1084.Chain3D.PaperB
