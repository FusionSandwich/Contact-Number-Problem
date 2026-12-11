import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.OpenWheelManyCost
import PaperBUniform.OpenWheelSingleSpoke

/-! From the open-wheel integer budget to the physical exposed area.
The rotation is applied only to the five gap labels. The latitude
bands are taken in the actual frame of the hub. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace
open Classical

noncomputable section

namespace OpenWheelManyGrid

private theorem numeral_panel_precedes {i j : Fin 96} (hij : i < j)
    (hs : south i.val = south j.val) : hi i.val ≤ lo j.val := by
  have hival : i.val < j.val := hij
  have hi96 := i.isLt
  have hj96 := j.isLt
  by_cases hi48 : i.val < 48
  · have hj48 : j.val < 48 := by simpa [south,hi48] using hs.symm
    have hji : j.val % 48 ≠ 0 := by rw [Nat.mod_eq_of_lt hj48]; omega
    simp only [hi,lo,step,south,hi48,hj48,decide_true,if_true,if_neg (show j.val ≠ 0 by omega),
      Nat.mod_eq_of_lt hi48,Nat.mod_eq_of_lt hj48]
    omega
  · have hj48 : ¬ j.val < 48 := by omega
    have hiMod : i.val % 48 = i.val-48 := by omega
    have hjMod : j.val % 48 = j.val-48 := by omega
    have hji : j.val % 48 ≠ 0 := by omega
    simp only [hi,lo,step,south,hi48,hj48,decide_false,Bool.false_eq_true,if_false,
      if_neg (show j.val-48 ≠ 0 by omega),hiMod,hjMod]
    omega

private theorem disjoint_real_panels (i j : Fin 96) (hij : i ≠ j)
    (hs : south i.val = south j.val) :
    Disjoint (Ico (realLo i) (realHi i)) (Ico (realLo j) (realHi j)) := by
  have H {i j : Fin 96} (hij : i < j) (hs : south i.val = south j.val) :
      Disjoint (Ico (realLo i) (realHi i)) (Ico (realLo j) (realHi j)) := by
    have h : (hi i.val:ℝ) ≤ lo j.val := by exact_mod_cast numeral_panel_precedes hij hs
    have h' : realHi i ≤ realLo j := by unfold realHi realLo; linarith only [h]
    exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (h'.trans hy.1)) hx.2
  rcases lt_or_gt_of_ne hij with h | h
  · exact H h hs
  · exact (H h hs.symm).symm

private theorem real_panel_length (i : Fin 96) :
    realHi i-realLo i = (weight i.val:ℝ)/12800 := by
  unfold realHi realLo weight
  rw [Nat.cast_sub (panel_bounds i).2.1]
  ring

private theorem real_panel_length_sum :
    (∑ i : Fin 96, (realHi i-realLo i)) = (13822:ℝ)/12800 := by
  simp_rw [real_panel_length]
  rw [←Finset.sum_div,←Nat.cast_sum]
  have h := weights_sum
  rw [panel_indices,List.map_ofFn,panel_sum_ofFn_eq_finset_sum] at h
  have h' : (∑ x : Fin 96,weight x.val) = 13822 := h
  rw [h']
  norm_num

private theorem foldl_max_cast_gen (l : List ℕ) (init : ℕ) :
    ((l.foldl max init : ℕ):ℝ) = (l.map (fun x : ℕ => (x:ℝ))).foldl max (init:ℝ) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [←Nat.cast_max]
    exact ih _

private theorem foldl_max_cast_zero (l : List ℕ) :
    ((l.foldl max 0 : ℕ):ℝ) = (do let x ← l; pure (x:ℝ) : List ℝ).foldl max 0 := by
  have h := foldl_max_cast_gen l 0
  rw [Nat.cast_zero] at h
  rw [h]
  simp only [bind_pure_comp]
  rfl

theorem area_of_bands {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (e : Fin 5 ≃ Fin 5) (he : ∀ j, e (j+1) = e j+1) (box : Fin 5 → Fin 3)
    (hh : ∀ j : Fin 5, ⟪contactStarRay u,sortedWheelRay hX u d (e j)⟫ ∈
      Icc (realHeightLo (box j)) (realHeightHi (box j)))
    (hl : ∀ j : Fin 5, (lower box j:ℝ)/1000000 ≤ fivePositiveGap (sortedWheelBearing hX u d) (e j)) :
    actualContactArea X o ≤ 6*(1.893:ℝ) := by
  let g := fivePositiveGap (sortedWheelBearing hX u d)
  let w (i : Fin 96) (j : Fin 5) := realWidth (box (e.symm j)) i
  let G (j : Fin 5) := 1000000*g (e j)
  let L (j : Fin 5) : ℝ := lower box j
  let cut (i : Fin 96) (j : Fin 5) : ℝ := (width (box j) i.val:ℝ)+width (box (j+1)) i.val
  let W (i : Fin 96) : ℝ := weight i.val
  let T : ℝ := slack box
  let B : ℝ := (List.ofFn (concentratedCost box)).foldl max 0
  have hLow (j : Fin 5) : L j ≤ G j := by dsimp only [L,G]; linarith only [hl j]
  have hL : (∑ j : Fin 5, L j) = (lowerSum box:ℝ) := by
    unfold L lowerSum
    rw [panel_sum_ofFn_eq_finset_sum,Nat.cast_sum]
  have hTurn : (∑ j : Fin 5, G j) = 1000000*(2*Real.pi) := by
    unfold G
    rw [←Finset.mul_sum,Equiv.sum_comp e g,five_positive_gap_sum]
  have hπ : Real.pi ≤ (piUpper:ℝ)/1000000 := by
    norm_num [piUpper]
    linarith only [Real.pi_lt_d20]
  have hLowerSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun j _ => hLow j)
  have hFeas : lowerSum box ≤ 2*piUpper := by
    have H : (lowerSum box:ℝ) ≤ 2*(piUpper:ℝ) := by
      linarith only [hL,hTurn,hπ,hLowerSum]
    exact_mod_cast H
  have hAll : (∑ j : Fin 5, G j) ≤ (∑ j : Fin 5, L j)+T := by
    rw [hL,hTurn]
    unfold T slack
    rw [Nat.cast_sub hFeas,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hπ]
  obtain ⟨hRange,hNumber⟩ := (budget_gate box).resolve_left (not_lt_of_ge hFeas)
  have hTip (k : Fin 5) :
      (∑ j : Fin 5, ∑ i : Fin 96, W i * max 0 (L j-cut i j)) +
        (∑ i : Fin 96, W i * max 0 (L k+T-cut i k)) -
        (∑ i : Fin 96, W i * max 0 (L k-cut i k)) ≤ B := by
    let F (j : Fin 5) (x : ℝ) := realCost (box j) (box (j+1)) x
    have hF (j : Fin 5) (x : ℝ) : F j x = ∑ i : Fin 96, W i*max 0 (x-cut i j) := by
      simp only [F,realCost,W,cut,sub_sub]
    have hCase (j : Fin 5) : F j (concentratedGap box k j) =
        F j (L j)+(if j = k then F k (L k+T)-F k (L k) else 0) := by
      by_cases hj : j = k
      · subst j
        simp only [concentratedGap,if_true,Nat.cast_add,L,T]
        ring
      · simp [concentratedGap,hj,L]
    have H := real_concentrated_cost_le box k hRange
    change (∑ j : Fin 5, F j (concentratedGap box k j)) ≤ B at H
    simp_rw [hCase,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
    simp_rw [←hF]
    linarith only [H]
  have hBill := weighted_five_gap_simplex_bound W cut L G T B (fun i => by unfold W; positivity)
    hLow hAll hTip
  have hRow (i : Fin 96) :
      (∑ j : Fin 5, max 0 (g j-w i j-w i (j+1))) =
        (∑ j : Fin 5, max 0 (G j-cut i j))/1000000 := by
    rw [←Equiv.sum_comp e (fun j : Fin 5 => max 0 (g j-w i j-w i (j+1))),Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [←he j]
    simp only [w,realWidth,e.symm_apply_apply,G,cut]
    rw [div_eq_inv_mul (max (0:ℝ) _) (1000000:ℝ),mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ (1000000:ℝ)⁻¹),mul_zero]
    congr 1
    ring
  have hScaled :
      (∑ i : Fin 96, (realHi i-realLo i)*(∑ j : Fin 5, max 0 (g j-w i j-w i (j+1)))) ≤
        B/(12800*1000000) := by
    have heq :
        (∑ i : Fin 96, (realHi i-realLo i)*(∑ j : Fin 5, max 0 (g j-w i j-w i (j+1)))) =
          (∑ i : Fin 96, W i*(∑ j : Fin 5, max 0 (G j-cut i j)))/(12800*1000000) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_panel_length,hRow]
      unfold W
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hBill (by norm_num)
  have hcert (i : Fin 96) (j : Fin 5) (hw : 0 < w i j) (z : ℝ)
      (hz : z ∈ Ico (realLo i) (realHi i)) :
      (0.63:ℝ) ≤ latitudeDot (if south i.val then -z else z)
        ⟪contactStarRay u,sortedWheelRay hX u d j⟫ (Real.cos (w i j)) := by
    apply real_width_gate _ i hw hz
    simpa only [e.apply_symm_apply] using hh (e.symm j)
  have hArea := wheel_area_from_latitude_panels hX u d (fun i : Fin 96 => south i.val)
    realLo realHi w (fun i => (real_panel_bounds i).1) (fun i => (real_panel_bounds i).2.1)
    (fun i => (real_panel_bounds i).2.2.trans (by norm_num)) (fun i _ => (real_panel_bounds i).2.2)
    (fun i _ => (real_width_bounds _ i).1) (fun i _ => (real_width_bounds _ i).2)
    disjoint_real_panels hcert
  have hFree :
      2*Real.pi*(1+0.63) -
        (∑ i : Fin 96, (realHi i-realLo i)*(2*Real.pi-
          (∑ j : Fin 5, max 0 (g j-w i j-w i (j+1))))) ≤
      (freeNumerator box:ℝ)/(12800*1000000) := by
    have HP : 2*Real.pi*(1+0.63-(13822:ℝ)/12800) ≤
        2*((piUpper:ℝ)/1000000)*(1+0.63-(13822:ℝ)/12800) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) (by norm_num)
    calc
      _ = 2*Real.pi*(1+0.63-(13822:ℝ)/12800) +
          (∑ i : Fin 96, (realHi i-realLo i)*(∑ j : Fin 5, max 0 (g j-w i j-w i (j+1)))) := by
        simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,real_panel_length_sum]
        ring
      _ ≤ _ := by
        have hB' : B = (((List.ofFn (concentratedCost box)).foldl max 0 : ℕ):ℝ) :=
          (foldl_max_cast_zero _).symm
        have hcast : ((2*piUpper*(12800+8064-13822)+
            (List.ofFn (concentratedCost box)).foldl max 0:ℕ):ℝ) = 2*(piUpper:ℝ)*7042+B := by
          rw [hB']
          generalize (List.ofFn (concentratedCost box)).foldl max 0 = F
          push_cast
          norm_num
        unfold freeNumerator
        change _ ≤ ((2*piUpper*(12800+8064-13822)+
          (List.ofFn (concentratedCost box)).foldl max 0:ℕ):ℝ)/(12800*1000000)
        rw [hcast]
        linarith only [HP,hScaled]
  have hN : (freeNumerator box:ℝ)*158731^2*1000 ≤ 6*1893*100000^2*12800*1000000 := by
    exact_mod_cast hNumber
  calc
    _ ≤ (158731/100000:ℝ)^2*((freeNumerator box:ℝ)/(12800*1000000)) :=
      hArea.trans (mul_le_mul_of_nonneg_left hFree (sq_nonneg _))
    _ ≤ 6*(1.893:ℝ) := by linarith only [hN]

end OpenWheelManyGrid

open OpenWheelManyGrid

/-- A five-spoke open wheel has unpaid price at most 1.893. The missing
rim dot is used only to strengthen the lower bound on the closing
angle. No bound on total short-pair distortion is required. -/
theorem open_wheel_many_area {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (m : Fin 5) (hm : ⟪sortedWheelRay hX u d m,sortedWheelRay hX u d (m+1)⟫ ≤ (1/3:ℝ)) :
    actualContactArea X o ≤ 6*(1.893:ℝ) := by
  classical
  let e := closingRotation m
  have he (j : Fin 5) : e (j+1) = e j+1 := closingRotation_succ _ _
  have heLast : e 4 = m := closingRotation_last _
  let v (j : Fin 5) := sortedWheelRay hX u d (e j)
  let s (j : Fin 5) := ⟪contactStarRay u,v j⟫
  let q (j : Fin 5) := ⟪v j,v (j+1)⟫
  let g (j : Fin 5) := fivePositiveGap (sortedWheelBearing hX u d) (e j)
  have hs (j : Fin 5) : s j ∈ Icc (1/3:ℝ) (1/2) := by
    let a := actualFiveNeighborEquiv hX u d (e j)
    exact ⟨a.2.2.le,contactStarRay_inner_le_half hX u a.val a.2.1⟩
  have hBox (j : Fin 5) := exists_height_band (hs j)
  choose box hbox using hBox
  apply area_of_bands hX u d e he box hbox
  intro j
  let missing : Bool := j = 4
  let Q : ℝ := if missing then 1/3 else 1/2
  have hQ : Q ∈ Icc (1/3:ℝ) (1/2) := by unfold Q; split_ifs <;> norm_num
  have hq : q j ≤ Q := by
    by_cases hj : j = 4
    · subst j
      simpa only [q,v,he,heLast,Q,missing,decide_true,if_true] using hm
    · let a := actualFiveNeighborEquiv hX u d (e j)
      let b := actualFiveNeighborEquiv hX u d (e (j+1))
      have hne : a.val ≠ b.val := by
        intro H
        have h1 := (actualFiveNeighborEquiv hX u d).injective (Subtype.ext H : a = b)
        exact (show j ≠ j+1 by fin_cases j <;> decide) (e.injective h1)
      have H := contactStarRay_inner_le_half hX a.val b.val hne
      have hQ' : Q = 1/2 := by simp [Q,missing,hj]
      rw [hQ']
      exact H
  have hAngle : g j = Real.arccos (triangleAngleCos (q j) (s j) (s (j+1))) := by
    unfold g
    rw [sorted_wheel_gap_eq_actual_angle hX u d (e j),←he j]
    change actualTriangleAngle (contactStarRay u) (v j) (v (j+1)) = _
    unfold q s
    erw [←actualTriangleAngle_cos _ _ _ (contactStarRay_norm u) (contactStarRay_norm _) (contactStarRay_norm _)]
    exact (Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)).symm
  change (gapLower (box j) (box (j+1)) missing:ℝ)/1000000 ≤ g j
  rw [hAngle]
  exact (real_gap_lower (box j) (box (j+1)) missing).trans
    (bearing_angle_lower_from_spoke_heights hQ hq (heightLo_mem _) (heightLo_mem _)
      (hs j) (hs (j+1)) (hbox j).1 (hbox (j+1)).1)

#print axioms open_wheel_many_area

/-- All nine-edge stars with a degree-five hub meet the six-contact
price, including those with only one distorted short pair. -/
theorem uniform_paid_open_wheel {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o ∈ X)
    (hd : contactDeg X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 9)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  by_cases hOne : (starDistortedShortPairs X o).card = 1
  · exact uniform_paid_open_wheel_one_distortion hX ho hd he u d hOne
  obtain ⟨m,hm⟩ := actual_nine_edge_wheel_missing_rim hX u d hd he
  let V (j : Fin 5) := actualSortedWheelSites hX u d j.succ
  have hNo := fun H : (contactShortGraph X o).Adj (V m) (V (m+1)) => (hm m).mp H rfl
  obtain ⟨k,hk⟩ := open_wheel_has_distorted_spoke hX u d m hNo
  have hsp : (contactShortGraph X o).Adj u (V k) := (actualFiveNeighborEquiv hX u d k).2
  obtain ⟨p,hp,_⟩ := star_distorted_pair_representation u (V k) hsp hk
  have hPos : 0 < (starDistortedShortPairs X o).card := Finset.card_pos.mpr ⟨p,hp⟩
  have hMany : 2 ≤ (starDistortedShortPairs X o).card := by omega
  have hNe : V m ≠ V (m+1) := by
    intro heq
    have E := actualSortedWheelSites_injective hX u d heq
    exact (show m ≠ m+1 by fin_cases m <;> decide) (Fin.succ_injective _ E)
  have hDot : ⟪sortedWheelRay hX u d m,sortedWheelRay hX u d (m+1)⟫ ≤ (1/3:ℝ) :=
    le_of_not_gt (fun H => hNo ⟨hNe,H⟩)
  have hArea := open_wheel_many_area hX u d m hDot
  have hIncome := star_distorted_short_income X hX o ho
  have hMany' : (2:ℝ) ≤ (starDistortedShortPairs X o).card := by exact_mod_cast hMany
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  rw [show (0 : DegreeIndex) = ⟨0,by decide⟩ from rfl]
  norm_num [missing,price]
  linarith only [hArea,hIncome,hMany']

#print axioms uniform_paid_open_wheel

end
end Erdos1084.PaperBUniform
