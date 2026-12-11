import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.OpenWheelPanelWidths
import PaperBUniform.CompleteWheelPanelTransfer

/-! Measured exposure from the individually certified widths of an open
wheel. A cyclic relabelling accounts for the position of the missing
rim edge without changing the latitude chart. -/
namespace Erdos1084.PaperBUniform

open Classical Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace OpenWheelGrid

private theorem numeral_panel_precedes {i j : Fin 64} (hij : i < j)
    (hs : south i.val = south j.val) : hi i.val ≤ lo j.val := by
  have hival : i.val < j.val := hij
  have hi64 := i.isLt
  have hj64 := j.isLt
  by_cases hi32 : i.val < 32
  · have hj32 : j.val < 32 := by
      simpa [south,hi32] using hs.symm
    have hji : j.val % 32 ≠ 0 := by rw [Nat.mod_eq_of_lt hj32]; omega
    simp only [hi,lo,panelStep,south,hi32,hj32,decide_true,if_true,if_neg hji,
      if_neg (show j.val ≠ 0 by omega),Nat.mod_eq_of_lt hi32,Nat.mod_eq_of_lt hj32]
    omega
  · have hj32 : ¬ j.val < 32 := by omega
    have hiMod : i.val % 32 = i.val-32 := by omega
    have hjMod : j.val % 32 = j.val-32 := by omega
    have hji : j.val % 32 ≠ 0 := by omega
    simp only [hi,lo,panelStep,south,hi32,hj32,decide_false,Bool.false_eq_true,if_false,
      if_neg hji,hiMod,hjMod,if_neg (show j.val - 32 ≠ 0 by omega)]
    omega

private theorem disjoint_real_panels (i j : Fin 64) (hij : i ≠ j)
    (hs : south i.val = south j.val) :
    Disjoint (Ico (realLo i) (realHi i)) (Ico (realLo j) (realHi j)) := by
  have H {i j : Fin 64} (hij : i < j) (hs : south i.val = south j.val) :
      Disjoint (Ico (realLo i) (realHi i)) (Ico (realLo j) (realHi j)) := by
    have h : (hi i.val:ℝ) ≤ lo j.val := by exact_mod_cast numeral_panel_precedes hij hs
    have h' : realHi i ≤ realLo j := by unfold realHi realLo; linarith only [h]
    exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (h'.trans hy.1)) hx.2
  rcases lt_or_gt_of_ne hij with h | h
  · exact H h hs
  · exact (H h hs.symm).symm

private theorem real_panel_length (i : Fin 64) :
    realHi i-realLo i = (weight i.val:ℝ)/12800 := by
  unfold realHi realLo weight
  rw [Nat.cast_sub (panel_bounds i).2.1]
  ring

private theorem real_gap_bill {g : ℝ} (a b c : ℕ) (hg : g ≤ (a:ℝ)/1000000) :
    max 0 (g-(b:ℝ)/1000000-(c:ℝ)/1000000) ≤ (((a-b-c:ℕ):ℝ)/1000000) := by
  rw [show a-b-c = a-(b+c) by omega]
  by_cases hc : b+c ≤ a
  · rw [Nat.cast_sub hc,Nat.cast_add]
    apply max_le
    · have h : ((b:ℝ)+(c:ℝ)) ≤ a := by exact_mod_cast hc
      linarith only [h]
    · linarith only [hg]
  · have h : a ≤ b+c := le_of_not_ge hc
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    have h' : (a:ℝ) ≤ (b:ℝ)+(c:ℝ) := by exact_mod_cast h
    exact max_le le_rfl (by linarith only [h',hg])

private theorem real_panel_surplus (varying : Fin 5) (band : Fin 2) (i : Fin 64) :
    (panelSurplus varying band i.val:ℝ)/1000000 =
      ∑ j : Fin 5, (((rimUpper varying.val band.val j.val -
        width (widthClass varying band j.val) i.val -
        width (widthClass varying band ((j.val+1)%5)) i.val:ℕ):ℝ)/1000000) := by
  unfold panelSurplus
  rw [gap_indices,List.map_ofFn,panel_sum_ofFn_eq_finset_sum,Nat.cast_sum,Finset.sum_div]
  rfl

private theorem free_measure_bound (varying : Fin 5) (band : Fin 2) :
    2*Real.pi*(1+0.63) -
      (∑ i : Fin 64, (realHi i-realLo i)*(2*Real.pi-(panelSurplus varying band i.val:ℝ)/1000000)) ≤
      (freeNumerator varying band:ℝ)/(12800*1000000) := by
  have hL : (∑ i : Fin 64, (realHi i-realLo i)) = (12862:ℝ)/12800 := by
    simp_rw [real_panel_length]
    rw [←Finset.sum_div,←Nat.cast_sum]
    have h := weights_sum
    rw [panel_indices,List.map_ofFn,panel_sum_ofFn_eq_finset_sum] at h
    simp only [Function.comp_apply] at h
    rw [h]
    norm_num
  have hN : (∑ i : Fin 64, (realHi i-realLo i)*((panelSurplus varying band i.val:ℝ)/1000000)) =
      (((List.range 64).map fun i => weight i * panelSurplus varying band i).sum:ℝ)/(12800*1000000) := by
    rw [panel_indices,List.map_ofFn,panel_sum_ofFn_eq_finset_sum,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_panel_length]
    simp only [Function.comp_apply,Nat.cast_mul]
    ring
  have hπ : Real.pi ≤ (3.141593:ℝ) := by linarith only [Real.pi_lt_d20]
  have hπ' : 2*Real.pi*(1+0.63-(12862:ℝ)/12800) ≤
      2*3.141593*(1+0.63-(12862:ℝ)/12800) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) (by norm_num)
  calc
    _ = 2*Real.pi*(1+0.63-(12862:ℝ)/12800) +
      (((List.range 64).map fun i => weight i * panelSurplus varying band i).sum:ℝ)/(12800*1000000) := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hL,hN]
      ring
    _ ≤ _ := by
      unfold freeNumerator piUpper
      push_cast
      linarith only [hπ']

end OpenWheelGrid

open OpenWheelGrid

/-- Apply the certified exposure budget to the actual wheel. The input
labels need only preserve the cyclic successor. -/
theorem open_wheel_area_of_certified_gaps {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (e : Fin 5 ≃ Fin 5) (he : ∀ j, e (j+1) = e j+1)
    (varying : Fin 5) (band : Fin 2)
    (hheight : ∀ j : Fin 5,
      ⟪contactStarRay u,sortedWheelRay hX u d (e j)⟫ ∈
        Icc ((heightLo (widthClass varying band j.val):ℝ)/18)
          ((heightHi (widthClass varying band j.val):ℝ)/18))
    (hgap : ∀ j : Fin 5, fivePositiveGap (sortedWheelBearing hX u d) (e j) ≤
      (rimUpper varying.val band.val j.val:ℝ)/1000000) :
    actualContactArea X o ≤ 6*(1.884:ℝ) := by
  let w (i : Fin 64) (j : Fin 5) := realWidth (widthClass varying band (e.symm j).val) i
  let g := fivePositiveGap (sortedWheelBearing hX u d)
  have hcert (i : Fin 64) (j : Fin 5) (hw : 0 < w i j) (z : ℝ)
      (hz : z ∈ Ico (realLo i) (realHi i)) :
      (0.63:ℝ) ≤ latitudeDot (if south i.val then -z else z)
        ⟪contactStarRay u,sortedWheelRay hX u d j⟫ (Real.cos (w i j)) := by
    apply real_width_gate _ i hw hz
    simpa only [e.apply_symm_apply] using hheight (e.symm j)
  have hArea := wheel_area_from_latitude_panels hX u d (fun i : Fin 64 => south i.val)
    realLo realHi w (fun i => (real_panel_bounds i).1) (fun i => (real_panel_bounds i).2.1)
    (fun i => (real_panel_bounds i).2.2.trans (by norm_num)) (fun i _ => (real_panel_bounds i).2.2)
    (fun i _ => (real_width_bounds _ i).1) (fun i _ => (real_width_bounds _ i).2)
    disjoint_real_panels hcert
  have hbill (i : Fin 64) : (∑ j : Fin 5, max 0 (g j-w i j-w i (j+1))) ≤
      (panelSurplus varying band i.val:ℝ)/1000000 := by
    rw [real_panel_surplus,←Equiv.sum_comp e (fun j => max 0 (g j-w i j-w i (j+1)))]
    apply Finset.sum_le_sum
    intro j _
    rw [←he j]
    have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    simpa only [w,realWidth,e.symm_apply_apply,Fin.val_add,hv1] using
      real_gap_bill (rimUpper varying.val band.val j.val)
        (width (widthClass varying band j.val) i.val)
        (width (widthClass varying band ((j.val+1)%5)) i.val) (hgap j)
  have hCovered :
      (∑ i : Fin 64, (realHi i-realLo i)*(2*Real.pi-(panelSurplus varying band i.val:ℝ)/1000000)) ≤
        ∑ i : Fin 64, (realHi i-realLo i)*(2*Real.pi-∑ j : Fin 5, max 0 (g j-w i j-w i (j+1))) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hbill i) _) (sub_nonneg.mpr (real_panel_bounds i).2.1)
  have hb : (freeNumerator varying band:ℝ)*158731^2*1000 ≤
      6*1884*100000^2*12800*1000000 := by
    exact_mod_cast exposure_budget varying band
  calc
    _ ≤ (158731/100000:ℝ)^2*(2*Real.pi*(1+0.63) -
      (∑ i : Fin 64, (realHi i-realLo i)*(2*Real.pi-(panelSurplus varying band i.val:ℝ)/1000000))) :=
        hArea.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hCovered _) (sq_nonneg _))
    _ ≤ (158731/100000:ℝ)^2*((freeNumerator varying band:ℝ)/(12800*1000000)) :=
      mul_le_mul_of_nonneg_left (free_measure_bound varying band) (sq_nonneg _)
    _ ≤ 6*(1.884:ℝ) := by linarith only [hb]

#print axioms open_wheel_area_of_certified_gaps

end
end Erdos1084.PaperBUniform
