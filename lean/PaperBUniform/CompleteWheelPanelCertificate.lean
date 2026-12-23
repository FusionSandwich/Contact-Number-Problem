import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.CompleteWheelPanelGrid
import PaperBUniform.CompleteWheelPrice
import PaperBUniform.FiveGapPositivePart

/-! Interpret the checked integer grid as real latitude panels. The
coefficient guard is evaluated only after the geometric panel theorem. -/
namespace Erdos1084.PaperBUniform

open Finset Set BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
open Classical

noncomputable section
set_option maxHeartbeats 1000000

private def southCut : ℝ := 1/524288

private def southLo (i : Fin 192) : ℝ := if i.val = 0 then southCut else (i.val:ℝ)/512

private def southHi (i : Fin 192) : ℝ := ((i.val+1:ℕ):ℝ)/512

private def southWidth (i : Fin 192) : ℝ := (CompleteWheelGrid.width i:ℝ)/1000000

private def cosTaylorLower (x : ℝ) : ℝ :=
  1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200

private theorem southHi_bounds (i : Fin 192) : 0 ≤ southHi i ∧ southHi i ≤ 1 := by
  have hi : ((i.val+1:ℕ):ℝ) ≤ 192 := by
    exact_mod_cast (show i.val+1 ≤ 192 from i.isLt)
  exact ⟨by unfold southHi; positivity,by unfold southHi; linarith only [hi]⟩

private theorem southLo_pos (i : Fin 192) : 0 < southLo i := by
  unfold southLo
  split_ifs with h
  · norm_num [southCut]
  · have H : (0:ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity

private theorem southPanel_length (i : Fin 192) :
    southHi i-southLo i = (CompleteWheelGrid.panelWeight i.val:ℝ)/524288 := by
  unfold southHi southLo CompleteWheelGrid.panelWeight
  by_cases h : i.val = 0
  · norm_num [h,southCut]
  · simp only [if_neg h,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

private theorem southPanel_disjoint :
    Pairwise (fun i j : Fin 192 => Disjoint (Ico (southLo i) (southHi i)) (Ico (southLo j) (southHi j))) := by
  have H {i j : Fin 192} (hij : i < j) :
      Disjoint (Ico (southLo i) (southHi i)) (Ico (southLo j) (southHi j)) := by
    have hj : j.val ≠ 0 := by have h : i.val < j.val := hij; omega
    have h₀ : ((i.val+1:ℕ):ℝ) ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have h₁ : southHi i ≤ southLo j := by
      unfold southHi southLo
      rw [if_neg hj]
      linarith only [h₀]
    exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge (h₁.trans hy.1)) hx.2)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact H h
  · exact (H h).symm

private theorem cosTaylor_clear (m : ℕ) :
    (CompleteWheelGrid.cosineNumerator (m:Int):ℝ) =
      (CompleteWheelGrid.cosineDenominator:ℝ)*cosTaylorLower ((m:ℝ)/1000000) := by
  unfold CompleteWheelGrid.cosineNumerator CompleteWheelGrid.cosineDenominator cosTaylorLower
  push_cast
  ring

private theorem southPanel_width_gate (i : Fin 192) :
    0 ≤ southWidth i ∧ southWidth i ≤ Real.pi/2 ∧
      (southWidth i = 0 ∨ (0.63:ℝ) ≤ latitudeDot (-southHi i) (1/2) (Real.cos (southWidth i))) := by
  let w := southWidth i
  let m := CompleteWheelGrid.width i
  let j : ℝ := ((i.val+1:ℕ):ℝ)
  let b := southHi i
  let D : ℝ := CompleteWheelGrid.cosineDenominator
  let C := cosTaylorLower w
  have H := CompleteWheelGrid.width_gate i
  have hw0 : 0 ≤ w := by unfold w southWidth; positivity
  have hw1 : w ≤ Real.pi/2 := by
    have hm : (m:ℝ) ≤ 800000 := by exact_mod_cast H.1
    change (m:ℝ)/1000000 ≤ Real.pi/2
    linarith only [hm,Real.pi_gt_three]
  refine ⟨hw0,hw1,?_⟩
  rcases H.2 with hm | ⟨hN,hgate⟩
  · exact Or.inl (by change (m:ℝ)/1000000 = 0; simp [m,hm])
  have hDpos : 0 < D := by
    unfold D CompleteWheelGrid.cosineDenominator
    norm_num
  have hclear : (CompleteWheelGrid.cosineNumerator (m:Int):ℝ) = D*C := cosTaylor_clear m
  have hNreal : 0 ≤ (CompleteWheelGrid.cosineNumerator (m:Int):ℝ) := by exact_mod_cast hN
  rw [hclear] at hNreal
  have hCnon := (mul_nonneg_iff_of_pos_left hDpos).mp hNreal
  have Hreal :
      (63*1024+100*j)^2*D^2 ≤ 30000*(512^2-j^2)*(D*C)^2 := by
    have h := (Int.cast_le (R := ℝ)).mpr hgate
    push_cast at h
    rw [←hclear]
    dsimp only [j,D,m]
    push_cast
    first | exact h | linarith only [h]
  let U := (0.63:ℝ)+b/2
  let V := latitudeRadius (-b)*latitudeRadius (1/2)*C
  have hb := southHi_bounds i
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hCnon
  have hu : 0 < U := by dsimp [U]; linarith only [hb.1]
  have hS : U^2 ≤ V^2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (show (102400:ℝ)*D ≠ 0 by positivity))).mp
    calc
      (102400*D)^2 * U^2 = (63*1024+100*j)^2*D^2 := by
        change (102400*D)^2*((0.63:ℝ)+(j/512)/2)^2 = _
        ring
      _ ≤ 30000*(512^2-j^2)*(D*C)^2 := Hreal
      _ = (102400*D)^2 * V^2 := by
        have hR : (0:ℝ) ≤ 1-(-b)^2 := by nlinarith only [pow_le_pow_left₀ hb.1 hb.2 2]
        unfold V latitudeRadius
        have e1 := Real.sq_sqrt hR
        have e2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(1/2)^2)
        have hbj : b = j/512 := rfl
        simp only [mul_pow,e1,e2]
        rw [hbj]
        ring
  have hUV : U ≤ V := by
    by_contra! H
    nlinarith only [hS,mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg hu hV)]
  have hcos : C ≤ Real.cos w := sparse_cos_lower_fourteen w hw0
  have h3 : V ≤ latitudeRadius (-b)*latitudeRadius (1/2)*Real.cos w := mul_le_mul_of_nonneg_left hcos
    (mul_nonneg (Real.sqrt_nonneg (1-(-b)^2)) (Real.sqrt_nonneg (1-(1/2:ℝ)^2)))
  right
  change (0.63:ℝ) ≤ -b*(1/2)+latitudeRadius (-b)*latitudeRadius (1/2)*Real.cos w
  have hUd : U = (0.63:ℝ)+b/2 := rfl
  linarith only [hUV,h3,hUd]

private theorem widths_indexed :
    CompleteWheelGrid.widths.zipIdx = List.ofFn (fun i : Fin 192 => (CompleteWheelGrid.width i,i.val)) := by
  apply List.ext_getElem
  · rw [List.length_zipIdx,CompleteWheelGrid.widths_length,List.length_ofFn]
  · intro i hi hj
    simp only [List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add,CompleteWheelGrid.width]

private theorem panel_weights_sum :
    (∑ i : Fin 192, CompleteWheelGrid.panelWeight i.val) = 192*1024-1 := by
  rw [Fin.sum_univ_succ]
  have he (i : Fin 191) : CompleteWheelGrid.panelWeight i.succ.val = 1024 := by
    simp [CompleteWheelGrid.panelWeight,Fin.val_succ]
  simp_rw [he]
  norm_num [CompleteWheelGrid.panelWeight,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]

private theorem gapSurplus_cast (gaps : List Nat) (m : Nat) :
    (CompleteWheelGrid.gapSurplus gaps m:ℝ)/100000000 =
      (gaps.map (fun a => max 0 ((a:ℝ)/100000000-2*((m:ℝ)/1000000)))).sum := by
  induction gaps with
  | nil => simp [CompleteWheelGrid.gapSurplus]
  | cons a t ih =>
    change (((a-200*m+CompleteWheelGrid.gapSurplus t m:ℕ):ℝ)/100000000) =
      max 0 ((a:ℝ)/100000000-2*((m:ℝ)/1000000)) +
        (t.map (fun b => max 0 ((b:ℝ)/100000000-2*((m:ℝ)/1000000)))).sum
    rw [Nat.cast_add,add_div,ih]
    congr 1
    by_cases H : 200*m ≤ a
    · have H' : (200:ℝ)*m ≤ a := by exact_mod_cast H
      rw [Nat.cast_sub H,Nat.cast_mul,Nat.cast_ofNat,max_eq_right (by linarith only [H'])]
      ring
    · have H' : (a:ℝ) ≤ 200*(m:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge H))
      rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge H)),max_eq_left (by linarith only [H'])]
      norm_num

private def gapBill (gaps : List Nat) (i : Fin 192) : ℝ :=
    (CompleteWheelGrid.gapSurplus gaps (CompleteWheelGrid.width i):ℝ)/100000000

private theorem panelGrid_bound (gaps : List Nat) :
    2*Real.pi*(1+southCut) -
      (∑ i : Fin 192, (southHi i-southLo i)*(2*Real.pi-gapBill gaps i)) ≤
      (CompleteWheelGrid.freeNumerator gaps:ℝ)/CompleteWheelGrid.freeDenominator := by
  have hL : (∑ i : Fin 192,(southHi i-southLo i)) = (192*1024-1:ℝ)/524288 := by
    simp_rw [southPanel_length]
    rw [←Finset.sum_div,←Nat.cast_sum,panel_weights_sum]
    norm_num
  have hN : (∑ i : Fin 192,(southHi i-southLo i)*gapBill gaps i) =
      (CompleteWheelGrid.surplusNumerator gaps:ℝ)/CompleteWheelGrid.freeDenominator := by
    unfold CompleteWheelGrid.surplusNumerator CompleteWheelGrid.freeDenominator
    rw [widths_indexed,List.map_ofFn,panel_sum_ofFn_eq_finset_sum]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply]
    push_cast
    rw [southPanel_length]
    unfold gapBill
    ring
  have hpi : Real.pi ≤ (3.14159266:ℝ) := by linarith only [Real.pi_lt_d20]
  have hres : 0 ≤ (1+southCut)-(192*1024-1:ℝ)/524288 := by norm_num [southCut]
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by norm_num : (0:ℝ) ≤ 2)) hres
  calc
    _ = 2*Real.pi*((1+southCut)-(192*1024-1:ℝ)/524288) +
        (CompleteWheelGrid.surplusNumerator gaps:ℝ)/CompleteWheelGrid.freeDenominator := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hL,hN]
      ring
    _ ≤ (2*3.14159266:ℝ)*((1+southCut)-(192*1024-1:ℝ)/524288) +
        (CompleteWheelGrid.surplusNumerator gaps:ℝ)/CompleteWheelGrid.freeDenominator :=
      add_le_add_left hs _
    _ = _ := by
      unfold southCut CompleteWheelGrid.freeNumerator CompleteWheelGrid.freeDenominator
      generalize CompleteWheelGrid.surplusNumerator gaps = S
      norm_num [Nat.cast_add,Nat.cast_mul]
      ring

private theorem arccos_bracket (z lo hi : ℝ) (hl : 0 ≤ lo) (hh : hi ≤ Real.pi)
    (hl' : lo ≤ Real.pi) (hh' : 0 ≤ hi) (hlo : z ≤ Real.cos lo) (hhi : Real.cos hi ≤ z) :
    lo ≤ Real.arccos z ∧ Real.arccos z ≤ hi := by
  have A := Real.arccos_le_arccos hlo
  have B := Real.arccos_le_arccos hhi
  rw [Real.arccos_cos hl hl'] at A
  rw [Real.arccos_cos hh' hh] at B
  exact ⟨A,B⟩

private theorem smallGap_bounds : (1.11797973:ℝ) ≤ Real.arccos (7/16:ℝ) ∧
    Real.arccos (7/16:ℝ) ≤ 1.11797974 := by
  refine arccos_bracket _ _ _ (by norm_num) (by linarith only [Real.pi_gt_three])
    (by linarith only [Real.pi_gt_three]) (by norm_num) ?_ ?_
  · exact le_trans (by norm_num) (sparse_cos_lower_fourteen 1.11797973 (by norm_num))
  · exact (faceEnvelope_cos_upper_sixteen 1.11797974 (by norm_num)).trans (by norm_num)

private theorem largeGap_bounds : (1.45945531:ℝ) ≤ Real.arccos (1/9:ℝ) ∧
    Real.arccos (1/9:ℝ) ≤ 1.45945532 := by
  refine arccos_bracket _ _ _ (by norm_num) (by linarith only [Real.pi_gt_three])
    (by linarith only [Real.pi_gt_three]) (by norm_num) ?_ ?_
  · exact le_trans (by norm_num) (sparse_cos_lower_fourteen 1.45945531 (by norm_num))
  · exact (faceEnvelope_cos_upper_sixteen 1.45945532 (by norm_num)).trans (by norm_num)

private theorem exactGap_bounds : (1.23095941:ℝ) ≤ Real.arccos (1/3:ℝ) ∧
    Real.arccos (1/3:ℝ) ≤ 1.23095942 := by
  refine arccos_bracket _ _ _ (by norm_num) (by linarith only [Real.pi_gt_three])
    (by linarith only [Real.pi_gt_three]) (by norm_num) ?_ ?_
  · exact le_trans (by norm_num) (sparse_cos_lower_fourteen 1.23095941 (by norm_num))
  · exact (faceEnvelope_cos_upper_sixteen 1.23095942 (by norm_num)).trans (by norm_num)

private theorem south_panel_area_budget {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ))
    (gaps : List Nat) (B : Nat)
    (hg : ∀ i : Fin 192, (∑ j : Fin 5, max 0
      (fivePositiveGap (sortedWheelBearing hX u d) j-2*southWidth i)) ≤ gapBill gaps i)
    (hb : CompleteWheelGrid.freeNumerator gaps * 158731^2 * 1000 ≤
      6*B*100000^2*CompleteWheelGrid.freeDenominator) :
    actualContactArea X o ≤ 6*(B:ℝ)/1000 := by
  have hlen (i : Fin 192) : 0 ≤ southHi i-southLo i := by rw [southPanel_length]; positivity
  have H := complete_wheel_area_from_south_panels hX u d hrim southCut
    (by norm_num [southCut]) (by norm_num [southCut]) southLo southHi southWidth southLo_pos
    (fun i => sub_nonneg.mp (hlen i)) (fun i => (southHi_bounds i).2)
    (fun i => (southPanel_width_gate i).1) (fun i => (southPanel_width_gate i).2.1)
    southPanel_disjoint (fun i => (southPanel_width_gate i).2.2)
  have hc : (∑ i : Fin 192,(southHi i-southLo i)*(2*Real.pi-gapBill gaps i)) ≤
      ∑ i : Fin 192,(southHi i-southLo i)*(2*Real.pi -
        ∑ j : Fin 5,max 0 (fivePositiveGap (sortedWheelBearing hX u d) j-2*southWidth i)) := by
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_left (hg i) _) (hlen i))
  have hD : (0:ℝ) < CompleteWheelGrid.freeDenominator := by norm_num [CompleteWheelGrid.freeDenominator]
  have hnum : (CompleteWheelGrid.freeNumerator gaps:ℝ)*158731^2*1000 ≤
      6*(B:ℝ)*100000^2*(CompleteWheelGrid.freeDenominator:ℝ) := by exact_mod_cast hb
  have hExact : (158731/100000:ℝ)^2*((CompleteWheelGrid.freeNumerator gaps:ℝ)/
      CompleteWheelGrid.freeDenominator) ≤ 6*(B:ℝ)/1000 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    have hDv : (CompleteWheelGrid.freeDenominator:ℝ) = 52428800000000 := by
      norm_num [CompleteWheelGrid.freeDenominator]
    rw [hDv] at hnum ⊢
    generalize (CompleteWheelGrid.freeNumerator gaps:ℝ) = F at hnum ⊢
    linarith only [hnum]
  exact (H.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_left hc _).trans (panelGrid_bound gaps))
    (sq_nonneg _))).trans hExact

set_option maxRecDepth 20000 in
private theorem complete_wheel_many_exposure {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ)) :
    actualContactArea X o ≤ 6*1.898 := by
  let g := fivePositiveGap (sortedWheelBearing hX u d)
  let l := Real.arccos (7/16:ℝ)
  let h := Real.arccos (1/9:ℝ)
  let m := 2*Real.pi-2*(l+h)
  have hg (i : Fin 5) : l ≤ g i ∧ g i ≤ h := sorted_complete_wheel_gap_interval hX u d hrim i
  have hsum : (∑ i : Fin 5,g i) = 2*h+m+2*l := by
    rw [show (∑ i : Fin 5,g i) = 2*Real.pi from five_positive_gap_sum _]
    unfold m
    ring
  have hmid : m ≤ (1.12831524:ℝ) := by
    unfold m l h
    linarith only [smallGap_bounds.1,largeGap_bounds.1,Real.pi_lt_d20]
  have hpoint (i : Fin 192) :
      (∑ j : Fin 5,max 0 (g j-2*southWidth i)) ≤ gapBill CompleteWheelGrid.manyGaps i := by
    let w := 2*southWidth i
    have H := five_gap_positive_part_bound g l h m w (fun j => (hg j).1) (fun j => (hg j).2) hsum
    have Hh : max 0 (h-w) ≤ max 0 ((1.45945532:ℝ)-w) :=
      max_le_max (le_refl (0:ℝ)) (sub_le_sub_right largeGap_bounds.2 w)
    have Hl : max 0 (l-w) ≤ max 0 ((1.11797974:ℝ)-w) :=
      max_le_max (le_refl (0:ℝ)) (sub_le_sub_right smallGap_bounds.2 w)
    have Hm : max 0 (m-w) ≤ max 0 ((1.12831524:ℝ)-w) :=
      max_le_max (le_refl (0:ℝ)) (sub_le_sub_right hmid w)
    have key : (∑ j : Fin 5,max 0 (g j-w)) ≤
        2*max 0 ((1.45945532:ℝ)-w)+max 0 ((1.12831524:ℝ)-w)+2*max 0 ((1.11797974:ℝ)-w) := by
      linarith only [H,Hh,Hl,Hm]
    unfold gapBill
    rw [gapSurplus_cast]
    simp only [CompleteWheelGrid.manyGaps]
    refine key.trans (le_of_eq ?_)
    norm_num [southWidth,w]
    ring
  have hbud : CompleteWheelGrid.freeNumerator CompleteWheelGrid.manyGaps * 158731^2 * 1000 ≤
      6*1898*100000^2*CompleteWheelGrid.freeDenominator := CompleteWheelGrid.many_exposure_budget
  have H := south_panel_area_budget hX u d hrim CompleteWheelGrid.manyGaps 1898 hpoint hbud
  refine H.trans (le_of_eq ?_)
  norm_num

set_option maxRecDepth 20000 in
private theorem complete_wheel_one_exposure {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ))
    (hc : (sortedCompleteWheelFan hX u d hrim).distortionCount = 1) :
    actualContactArea X o ≤ 6*1.89035 := by
  classical
  let t := Real.arccos (1/3:ℝ)
  let s := 2*Real.pi-4*t
  let g := fivePositiveGap (sortedWheelBearing hX u d)
  obtain ⟨j,hg⟩ := sorted_complete_wheel_single_gap_table hX u d hrim hc
  have hlast : s ≤ (1.35934768:ℝ) := by unfold s t; linarith only [Real.pi_lt_d20,exactGap_bounds.1]
  have hpoint (i : Fin 192) :
      (∑ k : Fin 5,max 0 (g k-2*southWidth i)) ≤ gapBill CompleteWheelGrid.oneGaps i := by
    let w := 2*southWidth i
    have H : (∑ k : Fin 5,max 0 (g k-w)) = max 0 (s-w)+4*max 0 (t-w) := by
      calc
        _ = ∑ k : Fin 5,if k=j then max 0 (s-w) else max 0 (t-w) := by
          apply Finset.sum_congr rfl
          intro k _
          change max 0 (fivePositiveGap (sortedWheelBearing hX u d) k-w) = _
          rw [hg]
          split_ifs <;> rfl
        _ = _ := wheel_five_single_table_sum _ _ j
    have Ht : max 0 (t-w) ≤ max 0 ((1.23095942:ℝ)-w) :=
      max_le_max (le_refl (0:ℝ)) (sub_le_sub_right exactGap_bounds.2 w)
    have Hs : max 0 (s-w) ≤ max 0 ((1.35934768:ℝ)-w) :=
      max_le_max (le_refl (0:ℝ)) (sub_le_sub_right hlast w)
    have key : (∑ k : Fin 5,max 0 (g k-w)) ≤
        max 0 ((1.35934768:ℝ)-w)+4*max 0 ((1.23095942:ℝ)-w) := by
      linarith only [H,Ht,Hs]
    unfold gapBill
    rw [gapSurplus_cast]
    simp only [CompleteWheelGrid.oneGaps]
    refine key.trans (le_of_eq ?_)
    norm_num [southWidth,w]
    ring
  have hbud : CompleteWheelGrid.freeNumerator CompleteWheelGrid.oneGaps * 158731^2 * 1000 ≤
      6*1887*100000^2*CompleteWheelGrid.freeDenominator := CompleteWheelGrid.one_exposure_budget
  have H := south_panel_area_budget hX u d hrim CompleteWheelGrid.oneGaps 1887 hpoint hbud
  exact H.trans (by norm_num)

theorem uniform_paid_six_ten (hOuter : GeneralSphericalOuterIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o ∈ X)
    (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 10) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  obtain ⟨u,d,_,hrim⟩ := actual_six_ten_edges_complete_wheel hOuter hX hd he
  exact uniform_paid_complete_wheel_from_exposure hX ho hd u d hrim
    (complete_wheel_one_exposure hX u d hrim)
    (fun _ => complete_wheel_many_exposure hX u d hrim)

/-- A missing rim edge in the five-neighbour star forces a distorted
spoke. With all spokes exact, the four other turns and the missing turn
would exceed one full revolution. -/
theorem open_wheel_has_distorted_spoke {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (j : Fin 5) (hj : ¬(contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d j.succ) (actualSortedWheelSites hX u d (j+1).succ)) :
    ∃ i : Fin 5, ⟪contactStarRay u,sortedWheelRay hX u d i⟫ < 1/2 := by
  classical
  let v := actualFiveNeighborEquiv hX u d
  let a := sortedWheelBearing hX u d
  let g := fivePositiveGap a
  let h := contactStarRay u
  by_contra! H
  have hs (i : Fin 5) : ⟪h,contactStarRay (v i).val⟫ = 1/2 :=
    le_antisymm (contactStarRay_inner_le_half hX u _ (v i).2.1) (H i)
  have hNe (i : Fin 5) : (v i).val ≠ (v (i+1)).val := by
    intro he
    have H' := v.injective (Subtype.ext he)
    exact (show i ≠ i+1 by fin_cases i <;> decide) H'
  have hcos (i : Fin 5) :
      Real.cos (g i) = (⟪contactStarRay (v i).val,contactStarRay (v (i+1)).val⟫-1/4)/(3/4) := by
    unfold g a
    rw [sorted_wheel_gap_eq_actual_angle]
    erw [actualTriangleAngle_cos _ _ _
      (contactStarRay_norm u) (contactStarRay_norm (v i).val) (contactStarRay_norm (v (i+1)).val)]
    change triangleAngleCos _ ⟪h,contactStarRay (v i).val⟫ ⟪h,contactStarRay (v (i+1)).val⟫ = _
    rw [hs i,hs (i+1)]
    unfold triangleAngleCos triangleAngleDen
    rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1-(1/2)^2)]
    norm_num
  have hAngle (i : Fin 5) : Real.arccos (Real.cos (g i)) = g i := by
    rw [show g i = _ from sorted_wheel_gap_eq_actual_angle hX u d i]
    exact Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
  have hn : ⟪contactStarRay (v j).val,contactStarRay (v (j+1)).val⟫ ≤ 1/3 := by
    exact le_of_not_gt (fun ht => hj ⟨hNe j,ht⟩)
  have hlow (i : Fin 5) :
      (if i=j then Real.arccos (1/9:ℝ) else Real.arccos (1/3:ℝ)) ≤ g i := by
    rw [←hAngle i]
    split_ifs with he
    · subst i
      apply Real.arccos_le_arccos
      rw [hcos]
      linarith only [hn]
    · apply Real.arccos_le_arccos
      rw [hcos]
      linarith only [contactStarRay_inner_le_half hX _ _ (hNe i)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hlow i)
  rw [wheel_five_single_table_sum,show (∑ i : Fin 5,g i) = 2*Real.pi from five_positive_gap_sum a] at hsum
  linarith only [hsum,largeGap_bounds.1,exactGap_bounds.1,Real.pi_lt_d20]

#print axioms southPanel_width_gate
#print axioms uniform_paid_six_ten
#print axioms open_wheel_has_distorted_spoke

end
end Erdos1084.PaperBUniform
