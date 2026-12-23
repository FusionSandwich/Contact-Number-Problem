import PaperBUniform.MarkedOutsideCredit

/-! Extra wheel credits in the exact-spoke branch and in the branch with
a distorted spoke whose dot is at least 0.48. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem unit_spoke_fan_rim_lower (F : ActualClosedWheelFan) (hsp : ∀ i,F.spoke i=1/2) (i : Fin 5) :
    (11/27:ℝ) ≤ F.rim i := by
  let x (j : Fin 5) := wheelRimOpening (F.rim j)
  have hx (j : Fin 5) : x j ∈ wheelLossDomain := wheelRimOpening_mem (F.rim_bounds j).1 (F.rim_bounds j).2
  have hturn (j : Fin 5) : F.turn j = triangleThreshold + x j := by
    have hj0 : 0 ≤ F.turn j := InnerProductGeometry.angle_nonneg _ _
    have hjπ : F.turn j ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    unfold x wheelRimOpening
    rw [←actual_fan_unit_spokes_turn_cos F hsp j,Real.arccos_cos hj0 hjπ]
    ring
  have H : (∑ j : Fin 5, F.turn j)=2*Real.pi := F.closed
  simp_rw [hturn,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at H
  have hsum : (∑ j : Fin 5, x j) = wheelLossEta := by unfold wheelLossEta; linarith only [H]
  have hle : x i ≤ wheelLossEta := by
    rw [←hsum]
    exact Finset.single_le_sum (fun j _ => (hx j).1) (Finset.mem_univ i)
  have hm := wheelRimProduct_antitone (hx i)
    (show wheelLossEta ∈ wheelLossDomain from ⟨wheelLossEta_pos.le,wheelLossEta_lt_max.le⟩) hle
  change wheelRimProduct wheelLossEta ≤ wheelRimProduct (wheelRimOpening (F.rim i)) at hm
  have he : wheelRimProduct (wheelRimOpening (F.rim i)) = F.rim i :=
    wheelRimProduct_opening (F.rim_bounds i).1 (F.rim_bounds i).2
  rw [wheelRimProduct_eta,he] at hm
  exact hm

private theorem marked_credit_data {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (ho : o∈X) (W : MarkedWheel (o:=o) hX) (p : Pt × Pt) (hp : p∈wheelOriginalOrderedPairs W.site) :
    p.2∈nearNoncontacts X p.1 ∧ o∈pairCommonHubs X p.1 p.2 := by
  have hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj (W.site i.succ) (W.site (i+1).succ) := by
    simpa [MarkedWheel.rim] using W.rimShort
  obtain ⟨hx,hz,_,hxo,hzo,_,_⟩ := wheelOriginalOrderedPairs_data W.site ho
    (fun i => (wheel_slots_strict_short W.site W.spoke_adj hrim i).le) p hp
  have hP := wheel_ordered_pairs_eligible W.site ho W.spoke_adj hrim hp
  exact ⟨(Finset.mem_filter.mp hP).2,by
    simp [pairCommonHubs,contactNeighbors,ho,dist_comm o p.1,dist_comm o p.2,hxo,hzo]⟩

theorem MarkedWheel.distorted_slot_card {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) :
    (wheelOriginalOrderedPairs W.site).card = W.fan.distortionCount*2 := by
  rw [wheelOriginalOrderedPairs_card _ W.site_injective]
  exact congrArg (· * 2) (contactStarClosedWheelFan_distortion_count hX W.site
    (fun i => (actualFiveNeighborEquiv hX W.hub W.degree i).property)
    W.rimShort (actual_five_neighbor_fan_closed hX W.hub W.degree))

theorem marked_wheel_raw_credit {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (ho : o∈X) (W : MarkedWheel (o:=o) hX) :
    paperBMarkPrice ≤ endpointCreditSum X o (wheelOriginalOrderedPairs W.site) :=
  wheel_credit_by_distorted_slots hX ho W.site W.site_injective
    (fun i => (actualFiveNeighborEquiv hX W.hub W.degree i).property)
    W.rimShort (actual_five_neighbor_fan_closed hX W.hub W.degree)

theorem marked_credit_of_all_contact_spokes {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (ho : o∈X) (W : MarkedWheel (o:=o) hX) (hsp : ∀ i,W.fan.spoke i=1/2)
    (hc : 2≤W.fan.distortionCount) :
    2*paperBMarkPrice ≤ endpointCreditSum X o (wheelOriginalOrderedPairs W.site) := by
  let P := wheelOriginalOrderedPairs W.site
  have hb (p : Pt × Pt) (hp : p∈P) : ‖p.2-p.1‖^2 ≤ (32/27:ℝ) := by
    obtain ⟨⟨k,b⟩,_,rfl⟩ := Finset.mem_image.mp hp
    have hs (i : Fin 5) : (11/27:ℝ) ≤ ⟪contactStarRay (W.site 0),contactStarRay (W.site i.succ)⟫ :=
      by change (11/27:ℝ) ≤ W.fan.spoke i; rw [hsp]; norm_num
    have hr (i : Fin 5) : (11/27:ℝ) ≤ ⟪contactStarRay (W.site i.succ),contactStarRay (W.site (i+1).succ)⟫ :=
      unit_spoke_fan_rim_lower W.fan hsp i
    have hlay : (11/27:ℝ) ≤ ⟪contactStarRay (W.site (wheelOriginalSlot k).1),
        contactStarRay (W.site (wheelOriginalSlot k).2)⟫ := by
      fin_cases k
      · exact hs 0
      · exact hs 1
      · exact hs 2
      · exact hs 3
      · exact hs 4
      · exact hr 0
      · exact hr 1
      · exact hr 2
      · exact hr 3
      · exact hr 4
    have H := contactStar_pair_distance_sq (W.site (wheelOriginalSlot k).1) (W.site (wheelOriginalSlot k).2)
    have hb : ‖(W.site (wheelOriginalSlot k).2).1-(W.site (wheelOriginalSlot k).1).1‖^2 ≤ (32/27:ℝ) :=
      by linarith only [H,hlay]
    cases b
    · simpa only [wheelOriginalOrderedPair,wheelOriginalDirectedSlot,Prod.swap,Bool.false_eq_true,
        if_false,norm_sub_rev] using hb
    · exact hb
  have H := finite_endpoint_credit_floor (X:=X) (o:=o) P (paperBMarkPrice/2) (fun p hp =>
    actual_hub_credit_single_floor X hX o p.1 p.2 (marked_credit_data hX ho W p hp).1
      (marked_credit_data hX ho W p hp).2 (hb p hp))
  have hc' : (4:ℝ) ≤ P.card := by
    exact_mod_cast (show 4≤P.card by dsimp only [P]; rw [W.distorted_slot_card]; omega)
  unfold paperBMarkPrice at *
  linarith only [H,hc']

private theorem nearly_contact_spoke_disk_floor :
    (0.1695:ℝ) ≤ physicalDiskArea (Real.sqrt (1.04:ℝ)) := by
  apply physicalDiskArea_floor _ 1.01980391 2.12081989 0.98929126
  all_goals norm_num

theorem marked_credit_of_nearly_contact_spoke {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (ho : o∈X) (W : MarkedWheel (o:=o) hX) (i : Fin 5)
    (hl : (0.48:ℝ) ≤ W.fan.spoke i) (hu : W.fan.spoke i < 1/2) :
    (0.0678:ℝ) ≤ endpointCreditSum X o (wheelOriginalOrderedPairs W.site) := by
  let P := wheelOriginalOrderedPairs W.site
  let a : Pt × Pt := (W.hub.val,(W.rim i).val)
  let b : Pt × Pt := ((W.rim i).val,W.hub.val)
  let S : Finset (Pt × Pt) := {a,b}
  have ha : a ∈ P := by
    have H := wheel_slot_orientation_member W.site (Fin.castAdd 5 i) (by
      rw [wheelOriginalSlot_spoke]; exact hu) true
    simpa only [P,a,wheelOriginalOrderedPair,wheelOriginalDirectedSlot,wheelOriginalSlot_spoke,if_pos rfl,
      W.site_zero,W.site_succ,↓reduceIte,MarkedWheel.rim] using H
  have hb : b ∈ P := by
    have H := wheel_slot_orientation_member W.site (Fin.castAdd 5 i) (by
      rw [wheelOriginalSlot_spoke]; exact hu) false
    simpa only [P,b,wheelOriginalOrderedPair,wheelOriginalDirectedSlot,wheelOriginalSlot_spoke,
      Bool.false_eq_true,↓reduceIte,Prod.swap,W.site_zero,W.site_succ] using H
  have hS : S ⊆ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact ha
    · exact (Finset.mem_singleton.mp h) ▸ hb
  have hne : a≠b := by
    intro h
    exact (W.spoke_adj i).1 (Subtype.ext (congrArg Prod.fst h))
  have hcard : S.card=2 := by simp [S,hne]
  have hds : ‖(W.rim i).val-W.hub.val‖^2 ≤ (1.04:ℝ) := by
    rw [contactStar_pair_distance_sq]
    change 2-2*W.fan.spoke i ≤ _
    linarith only [hl]
  have hfloor (p : Pt × Pt) (hp : p∈S) : (0.0339:ℝ) ≤ commonContactCredit X o p.1 p.2 := by
    have H := marked_credit_data hX ho W p (hS hp)
    have hh := (Finset.mem_filter.mp H.1).2.1.le
    have hd : ‖p.2-p.1‖^2 ≤ (1.04:ℝ) := by
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact hds
      · rw [Finset.mem_singleton.mp hp]
        simpa only [b,norm_sub_rev] using hds
    have F := physicalDiskArea_floor_of_sq _ _ _ hh (by norm_num) hd nearly_contact_spoke_disk_floor
    have G := actual_commonContactCredit_lower_five X hX o p.1 p.2 H.1 H.2
    rw [endpointDiskArea_eq_physical] at G
    linarith only [F,G]
  have H := finite_endpoint_credit_floor (X:=X) (o:=o) S 0.0339 hfloor
  have hPE := wheel_ordered_pairs_eligible W.site ho W.spoke_adj
    (by simpa only [W.site_succ,MarkedWheel.rim] using W.rimShort)
  apply le_trans _ (H.trans (endpointCreditSum_mono hS hPE))
  norm_num [hcard]

#print axioms unit_spoke_fan_rim_lower
#print axioms marked_wheel_raw_credit
#print axioms marked_credit_of_all_contact_spokes
#print axioms marked_credit_of_nearly_contact_spoke
end
end Erdos1084.PaperBUniform

