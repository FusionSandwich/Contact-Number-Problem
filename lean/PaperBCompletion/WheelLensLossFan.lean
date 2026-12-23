import Mathlib.Algebra.BigOperators.Field
import PaperBCompletion.WheelLensLossGeometry
import PaperBCompletion.WheelLensLossCurve
import PaperBCompletion.CornerAccounting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Simultaneous rim loss from an actual closed five-fan.
The fan closure and actual unit/separation data are explicit local inputs.
No angle-opening budget, loss, derivative, or concavity is assumed. -/
namespace Erdos1084.PaperBCompletion
open Set
open scoped RealInnerProductSpace BigOperators

noncomputable def wheelRimOpening (q : ℝ) : ℝ :=
  Real.arccos ((4*q-1)/3)-triangleThreshold

theorem wheelRimOpening_mem {q : ℝ} (hq0 : (1/3 : ℝ)≤q) (hq1 : q≤1/2) :
    wheelRimOpening q ∈ wheelLossDomain := by
  have hc0 : (1/9 : ℝ)≤(4*q-1)/3 := by linarith
  have hc1 : (4*q-1)/3≤(1/3 : ℝ) := by linarith
  have hlo := Real.strictAntiOn_arccos.antitoneOn
    (show (4*q-1)/3 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith,by linarith⟩)
    (show (1/3 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hc1
  have hhi := Real.strictAntiOn_arccos.antitoneOn
    (show (1/9 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (show (4*q-1)/3 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith,by linarith⟩) hc0
  change 0≤wheelRimOpening q ∧ wheelRimOpening q≤wheelLossMax
  dsimp [wheelRimOpening,wheelLossMax,triangleThreshold] at *
  constructor <;> linarith

theorem wheelRimProduct_opening {q : ℝ} (hq0 : (1/3 : ℝ)≤q) (hq1 : q≤1/2) :
    wheelRimProduct (wheelRimOpening q)=q := by
  have hc0 : (-1 : ℝ)≤(4*q-1)/3 := by linarith
  have hc1 : (4*q-1)/3≤(1 : ℝ) := by linarith
  dsimp [wheelRimProduct,wheelRimOpening]
  rw [show triangleThreshold+(Real.arccos ((4*q-1)/3)-triangleThreshold)=
    Real.arccos ((4*q-1)/3) by ring, Real.cos_arccos hc0 hc1]
  ring

theorem actual_wheel_turn_le (h a b : QuadPt)
    (hh : ‖h‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hp0 : (1/3 : ℝ)≤⟪h,a⟫) (hp1 : ⟪h,a⟫≤1/2)
    (hr0 : (1/3 : ℝ)≤⟪h,b⟫) (hr1 : ⟪h,b⟫≤1/2)
    (hq0 : (1/3 : ℝ)≤⟪a,b⟫) (hq1 : ⟪a,b⟫≤1/2) :
    actualTriangleAngle h a b≤triangleThreshold+wheelRimOpening ⟪a,b⟫ := by
  have hc := actual_wheel_turn_cos_ge h a b hh ha hb hp0 hp1 hr0 hr1 hq0 hq1
  have hb0 : (-1 : ℝ)≤(4*⟪a,b⟫-1)/3 := by linarith
  have hb1 : (4*⟪a,b⟫-1)/3≤(1 : ℝ) := by linarith
  have hh := Real.strictAntiOn_arccos.antitoneOn ⟨hb0,hb1⟩
    ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩ hc
  have hph0 : 0≤actualTriangleAngle h a b := InnerProductGeometry.angle_nonneg _ _
  have hph1 : actualTriangleAngle h a b≤Real.pi := InnerProductGeometry.angle_le_pi _ _
  rw [Real.arccos_cos hph0 hph1] at hh
  change actualTriangleAngle h a b≤triangleThreshold+(Real.arccos ((4*⟪a,b⟫-1)/3)-triangleThreshold)
  linarith only [hh]

/-- The finite concave reserve needs no supplied exact truncation. -/
theorem wheelLossCurve_simultaneous {A : Type*} (s : Finset A) (x : A → ℝ)
    (hx : ∀ i ∈ s, x i ∈ wheelLossDomain) (hbudget : wheelLossEta≤∑ i ∈ s,x i) :
    wheelLossCurve wheelLossEta≤∑ i ∈ s,wheelLossCurve (x i) := by
  have heta : wheelLossEta ∈ wheelLossDomain := ⟨wheelLossEta_pos.le,wheelLossEta_lt_max.le⟩
  by_cases hex : ∃ i ∈ s, wheelLossEta≤x i
  · obtain ⟨i,hi,hxi⟩ := hex
    exact (wheelLossCurve_monotone heta (hx i hi) hxi).trans
      (Finset.single_le_sum (fun j hj => wheelLossCurve_nonneg (hx j hj)) hi)
  · have hxeta : ∀ i ∈ s, x i ∈ Icc 0 wheelLossEta := by
      intro i hi
      exact ⟨(hx i hi).1,le_of_lt (lt_of_not_ge (fun hn => hex ⟨i,hi,hn⟩))⟩
    have hc : ConcaveOn ℝ (Icc 0 wheelLossEta) wheelLossCurve := by
      refine ⟨convex_Icc _ _,?_⟩
      intro a ha b hb t u ht hu htu
      exact wheelLossCurve_concave.2
        ⟨ha.1,ha.2.trans wheelLossEta_lt_max.le⟩
        ⟨hb.1,hb.2.trans wheelLossEta_lt_max.le⟩ ht hu htu
    have hsum := Finset.sum_le_sum (fun i hi =>
      concave_reserve_chord wheelLossCurve wheelLossEta (x i) wheelLossEta_pos hc wheelLossCurve_zero (hxeta i hi))
    have hn := wheelLossCurve_nonneg heta
    have hratio : 1≤(∑ i ∈ s,x i)/wheelLossEta := (le_div_iff₀ wheelLossEta_pos).2 (by simpa using hbudget)
    calc
      wheelLossCurve wheelLossEta≤((∑ i ∈ s,x i)/wheelLossEta)*wheelLossCurve wheelLossEta := by nlinarith only [hratio,hn]
      _ = ∑ i ∈ s,(x i/wheelLossEta)*wheelLossCurve wheelLossEta := by
        rw [Finset.sum_div,Finset.sum_mul]
      _ ≤ ∑ i ∈ s,wheelLossCurve (x i) := hsum

/-- A genuine closed unit five-fan derives its own opening budget. -/
theorem actual_five_fan_opening_budget (h : QuadPt) (v : Fin 5 → QuadPt)
    (hh : ‖h‖=1) (hv : ∀ i, ‖v i‖=1)
    (hsp : ∀ i,(1/3 : ℝ)≤⟪h,v i⟫ ∧ ⟪h,v i⟫≤1/2)
    (hrim : ∀ i,(1/3 : ℝ)≤⟪v i,v (i+1)⟫ ∧ ⟪v i,v (i+1)⟫≤1/2)
    (hclosed : ∑ i : Fin 5,actualTriangleAngle h (v i) (v (i+1))=2*Real.pi) :
    wheelLossEta≤∑ i : Fin 5,wheelRimOpening ⟪v i,v (i+1)⟫ := by
  have hs : 2*Real.pi≤5*triangleThreshold+∑ i : Fin 5,wheelRimOpening ⟪v i,v (i+1)⟫ := by
    calc
      2*Real.pi = ∑ i : Fin 5,actualTriangleAngle h (v i) (v (i+1)) := hclosed.symm
      _ ≤ ∑ i : Fin 5,(triangleThreshold+wheelRimOpening ⟪v i,v (i+1)⟫) := by
        apply Finset.sum_le_sum
        intro i hi
        exact actual_wheel_turn_le h (v i) (v (i+1)) hh (hv i) (hv (i+1))
          (hsp i).1 (hsp i).2 (hsp (i+1)).1 (hsp (i+1)).2 (hrim i).1 (hrim i).2
      _ = 5*triangleThreshold+∑ i : Fin 5,wheelRimOpening ⟪v i,v (i+1)⟫ := by
        simp [Finset.sum_add_distrib]
  change 2*Real.pi-5*triangleThreshold≤∑ i : Fin 5,wheelRimOpening ⟪v i,v (i+1)⟫
  linarith only [hs]

/-- Simultaneous actual-rim closed-form lens loss. Actual measured lens
identification and the construction of every marked fan remain separate. -/
theorem actual_five_fan_lens_loss (h : QuadPt) (v : Fin 5 → QuadPt)
    (hh : ‖h‖=1) (hv : ∀ i, ‖v i‖=1)
    (hsp : ∀ i,(1/3 : ℝ)≤⟪h,v i⟫ ∧ ⟪h,v i⟫≤1/2)
    (hrim : ∀ i,(1/3 : ℝ)≤⟪v i,v (i+1)⟫ ∧ ⟪v i,v (i+1)⟫≤1/2)
    (hclosed : ∑ i : Fin 5,actualTriangleAngle h (v i) (v (i+1))=2*Real.pi) :
    wheelLensClosed (1/2)-wheelLensClosed (11/27)≤
      ∑ i : Fin 5,(wheelLensClosed (1/2)-wheelLensClosed ⟪v i,v (i+1)⟫) := by
  have hs := wheelLossCurve_simultaneous Finset.univ
    (fun i : Fin 5 => wheelRimOpening ⟪v i,v (i+1)⟫)
    (fun i hi => wheelRimOpening_mem (hrim i).1 (hrim i).2)
    (actual_five_fan_opening_budget h v hh hv hsp hrim hclosed)
  rw [wheelLossCurve_eta] at hs
  simpa only [wheelLossCurve,wheelRimProduct_opening (hrim _).1 (hrim _).2] using hs

#print axioms actual_five_fan_opening_budget
#print axioms actual_five_fan_lens_loss
end Erdos1084.PaperBCompletion
