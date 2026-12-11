import PaperBUniform.MarkedWheelCapAccounting
import PaperBUniform.MarkedSingleRim
import PaperBUniform.IntermediateRimLoss
import PaperBUniform.Lens808Constants

/-! Classify the six unordered pairs incident to the actual seventh ray.
The short graph has two such edges. The other four interactions are
split at the lens and disk eligibility threshold. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def MarkedWheel.site {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : Fin 6 → ContactStarVertex X o :=
  actualSortedWheelSites hX W.hub W.degree

theorem MarkedWheel.site_injective {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : Function.Injective W.site :=
  actualSortedWheelSites_injective hX W.hub W.degree

@[simp] theorem MarkedWheel.site_zero {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : W.site 0 = W.hub := by
  simp [MarkedWheel.site,actualSortedWheelSites]

@[simp] theorem MarkedWheel.site_succ {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i : Fin 5) : W.site i.succ = W.rim i := by
  simp [MarkedWheel.site,actualSortedWheelSites,MarkedWheel.rim]

theorem MarkedWheel.spoke_adj {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i : Fin 5) :
    (contactShortGraph X o).Adj (W.site 0) (W.site i.succ) := by
  simpa [MarkedWheel.rim] using (actualFiveNeighborEquiv hX W.hub W.degree i).property

def MarkedWheel.outsideDot {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i : Fin 6) : ℝ :=
  ⟪contactStarRay W.outside,contactStarRay (W.site i)⟫

theorem MarkedWheel.outsideDot_le_half {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i : Fin 6) : W.outsideDot i ≤ 1/2 :=
  contactStarRay_inner_le_half hX _ _ (W.outsideDistinct i)

theorem MarkedWheel.outside_short_iff {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i : Fin 6) :
    (contactShortGraph X o).Adj W.outside (W.site i) ↔ (1/3:ℝ) < W.outsideDot i :=
  ⟨fun h => h.2,fun h => ⟨W.outsideDistinct i,h⟩⟩

theorem MarkedWheel.outsideDot_zero_le {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : W.outsideDot 0 ≤ 1/3 := by
  by_contra H
  have hh := ((W.outside_short_iff 0).mpr (lt_of_not_ge H)).symm
  rw [W.site_zero] at hh
  obtain ⟨i,hi⟩ := (actualFiveNeighborEquiv hX W.hub W.degree).surjective ⟨W.outside,hh⟩
  have he : W.rim i = W.outside := congrArg Subtype.val hi
  exact W.outsideDistinct i.succ (he.symm.trans (W.site_succ i).symm)

def MarkedWheel.outsideShort {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => (1/3:ℝ)<W.outsideDot i)

def MarkedWheel.outsideEligible {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => (23/72:ℝ) ≤ W.outsideDot i ∧ W.outsideDot i ≤ 1/3)

def MarkedWheel.outsideLow {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => W.outsideDot i < 23/72)

theorem marked_outside_short_card {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6]) :
    W.outsideShort.card = 2 := by
  have H := marked_wheel_two_outside_short_pairs hX W hc hconn hs
  unfold MarkedWheel.outsideShort
  rw [wheel_filter_card,Fin.sum_univ_succ,if_neg (not_lt_of_ge W.outsideDot_zero_le),zero_add]
  simp_rw [← W.outside_short_iff, W.site_succ]
  rw [←wheel_filter_card]
  exact H

private theorem marked_outside_partition {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) :
    (Finset.univ : Finset (Fin 6)) = W.outsideShort ∪ (W.outsideEligible ∪ W.outsideLow) := by
  ext i
  simp only [MarkedWheel.outsideShort,MarkedWheel.outsideEligible,MarkedWheel.outsideLow,
    Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,true_iff]
  rcases le_or_gt (W.outsideDot i) (1/3:ℝ) with hi|hi
  · rcases le_or_gt (23/72:ℝ) (W.outsideDot i) with h|h
    · exact Or.inr (Or.inl ⟨h,hi⟩)
    · exact Or.inr (Or.inr h)
  · exact Or.inl hi

private theorem marked_outside_classes_disjoint {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) :
    Disjoint W.outsideShort (W.outsideEligible ∪ W.outsideLow) ∧
      Disjoint W.outsideEligible W.outsideLow := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi h
    rcases Finset.mem_union.mp h with h|h
    · exact not_lt_of_ge (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hi).2
    · have hhi := (Finset.mem_filter.mp h).2
      have hlo := (Finset.mem_filter.mp hi).2
      linarith only [hhi,hlo]
  · apply Finset.disjoint_left.mpr
    intro i hi h
    exact not_lt_of_ge (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp h).2

theorem marked_outside_nonshort_card {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6]) :
    W.outsideEligible.card + W.outsideLow.card = 4 := by
  have H := congrArg Finset.card (marked_outside_partition W)
  have hd := marked_outside_classes_disjoint W
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint hd.1,
    Finset.card_union_of_disjoint hd.2,marked_outside_short_card hX W hc hconn hs] at H
  omega

theorem marked_lens808_upper {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (v w : ContactStarVertex X o) (p : ℝ)
    (hp : ⟪contactStarRay v,contactStarRay w⟫ ≤ p)
    (hp0 : 2*(0.808:ℝ)^2-1 ≤ p) (hp1 : p ≤ 1/2) :
    markedWheelLens W 0.808 v w ≤ intermediateLensEndpoint 0.808 p :=
  actual_param_lens_upper 0.808 p (by norm_num) (by norm_num) hp0 hp1 _ _
    (contactStarRay_norm _) (contactStarRay_norm _) hp

theorem marked_outside_lens_sum {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6]) :
    (∑ i : Fin 6, markedWheelLens W 0.808 W.outside (W.site i)) ≤
      2 * 0.10588561 + (W.outsideEligible.card:ℝ)*0.00561829 +
        (W.outsideLow.card:ℝ)*0.00196816 := by
  let C (i : Fin 6) := markedWheelLens W 0.808 W.outside (W.site i)
  have H₁ : (∑ i ∈ W.outsideShort, C i) ≤ ∑ _i ∈ W.outsideShort, (0.10588561:ℝ) :=
    Finset.sum_le_sum fun i _ =>
      (marked_lens808_upper W _ _ _ (W.outsideDot_le_half i) (by norm_num) (by norm_num)).trans
        lens808_contact_upper
  have H₂ : (∑ i ∈ W.outsideEligible, C i) ≤ ∑ _i ∈ W.outsideEligible, (0.00561829:ℝ) :=
    Finset.sum_le_sum fun i hi =>
      (marked_lens808_upper W _ _ _ (Finset.mem_filter.mp hi).2.2 (by norm_num) (by norm_num)).trans
        lens808_eligible_upper
  have H₃ : (∑ i ∈ W.outsideLow, C i) ≤ ∑ _i ∈ W.outsideLow, (0.00196816:ℝ) :=
    Finset.sum_le_sum fun i hi =>
      (marked_lens808_upper W _ _ _ (Finset.mem_filter.mp hi).2.le (by norm_num) (by norm_num)).trans
        lens808_other_upper
  change (∑ i : Fin 6, C i) ≤ _
  rw [marked_outside_partition W,Finset.sum_union (marked_outside_classes_disjoint W).1,
    Finset.sum_union (marked_outside_classes_disjoint W).2]
  simp only [Finset.sum_const,nsmul_eq_mul,marked_outside_short_card hX W hc hconn hs] at H₁ H₂ H₃
  linarith only [H₁,H₂,H₃]

theorem marked_rim_lens_sum {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) :
    (∑ i : Fin 5, markedWheelLens W 0.808 (W.rim i) (W.rim (i+1))) ≤
        4*0.10588561 + 0.03977274 := by
  have H := measured_five_rim_intermediate_loss 0.808 (by norm_num) (by norm_num) (by norm_num)
    W.fan.hub W.fan.ray W.fan.hub_unit W.fan.ray_unit W.fan.spoke_bounds
      W.fan.rim_bounds W.fan.closed
  change (∑ i : Fin 5, markedWheelLens W 0.808 (W.rim i) (W.rim (i+1))) ≤ _ at H
  linarith only [H,lens808_contact_upper,lens808_rim_upper]

#print axioms marked_outside_nonshort_card
#print axioms marked_outside_lens_sum
#print axioms marked_rim_lens_sum
end
end Erdos1084.PaperBUniform

