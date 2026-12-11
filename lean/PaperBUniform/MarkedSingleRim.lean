import PaperBUniform.MarkedWheelGeometry

/-! For a marked wheel with one distortion, the five actual spokes are
exact and one rim edge carries the full closure discrepancy. If both
outside short edges are also exact, the real seventh ray is the reflected
solution of the two anchor contact equations. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

def MarkedWheel.fan {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : ActualClosedWheelFan :=
  contactStarClosedWheelFan hX (actualSortedWheelSites hX W.hub W.degree)
    (fun i => (actualFiveNeighborEquiv hX W.hub W.degree i).property) W.rimShort
    (actual_five_neighbor_fan_closed hX W.hub W.degree)

theorem closed_wheel_single_distortion_shape (F : ActualClosedWheelFan)
    (hcount : F.distortionCount = 1) :
    ∃ j : Fin 5, (∀ i, F.spoke i=1/2) ∧ (∀ i, i≠j → F.rim i=1/2) ∧ F.rim j=11/27 := by
  have hrpos := Finset.card_pos.mpr (actual_fan_rim_distortions_nonempty F)
  change F.rimDistortions.card + F.spokeDistortions.card = 1 at hcount
  have hsp : F.spokeDistortions = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨j,hR⟩ := Finset.card_eq_one.mp (show F.rimDistortions.card=1 by omega)
  have Hs (i : Fin 5) : F.spoke i = 1/2 :=
    actual_fan_spoke_contact_of_not_mem F i (by rw [hsp]; simp)
  have Hr (i : Fin 5) (hi : i≠j) : F.rim i = 1/2 :=
    actual_fan_rim_contact_of_not_mem F i (by simpa [hR] using hi)
  exact ⟨j,Hs,Hr,actual_fan_one_rim_product F j Hs Hr⟩

theorem marked_single_distortion_shape {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (hcount : W.fan.distortionCount = 1) :
    ∃ j : Fin 5, (∀ i, W.fan.spoke i=1/2) ∧
      (∀ i, i≠j → W.fan.rim i=1/2) ∧ W.fan.rim j=11/27 :=
  closed_wheel_single_distortion_shape W.fan hcount

theorem marked_exact_outside_nonanchor_dots {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hseven : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hshape : actualNontriangularLengths (o:=o) hX = [6])
    (hcount : W.fan.distortionCount = 1)
    (hexact : ∀ i, (contactShortGraph X o).Adj W.outside (W.rim i) →
      ⟪contactStarRay W.outside,contactStarRay (W.rim i)⟫ = 1/2) :
    ⟪contactStarRay W.outside,contactStarRay W.hub⟫ ≤ 0 ∧
      ∀ i, ¬(contactShortGraph X o).Adj W.outside (W.rim i) →
        ⟪contactStarRay W.outside,contactStarRay (W.rim i)⟫ ≤ 0 := by
  obtain ⟨j,hsp,hrim,_⟩ := marked_single_distortion_shape W hcount
  let e : Fin 5 ≃ Fin 5 := Equiv.addLeft (j+1)
  let V (i : Fin 5) := contactStarRay (W.rim (e i))
  let z := contactStarRay W.outside
  let u := contactStarRay W.hub
  have hGram : ∀ i k : Fin 5, ⟪V i,V k⟫ = (fourExactGapGram i k : ℝ) :=
    sorted_wheel_single_rim_gram hX W.hub W.degree j hsp hrim
  have hsepHub : ⟪z,u⟫ ≤ 1/2 :=
    contactStarRay_inner_le_half hX _ _ (W.outsideDistinct 0)
  have hsepRim (i : Fin 5) : ⟪z,V i⟫ ≤ 1/2 :=
    contactStarRay_inner_le_half hX _ _ (W.outsideDistinct (e i).succ)
  have hne : z ≠ u := by
    intro H
    rw [H,real_inner_self_eq_norm_sq,contactStarRay_norm] at hsepHub
    norm_num at hsepHub
  let S := (Finset.univ : Finset (Fin 5)).filter
    (fun i => (contactShortGraph X o).Adj W.outside (W.rim i))
  have Hcnt : S.card = 2 := marked_wheel_two_outside_short_pairs hX W hseven hconn hshape
  obtain ⟨i,k,hik,Hset⟩ := Finset.card_eq_two.mp Hcnt
  have Hi : (contactShortGraph X o).Adj W.outside (W.rim i) :=
    (Finset.mem_filter.mp (show i∈S by rw [Hset]; simp)).2
  have Hk : (contactShortGraph X o).Adj W.outside (W.rim k) :=
    (Finset.mem_filter.mp (show k∈S by rw [Hset]; simp)).2
  let i' := e.symm i
  let k' := e.symm k
  have hi' : e i' = i := e.apply_symm_apply i
  have hk' : e k' = k := e.apply_symm_apply k
  have hij' : i' ≠ k' := by
    intro h
    exact hik (hi'.symm.trans ((congrArg e h).trans hk'))
  have hExactI : ⟪z,V i'⟫ = 1/2 := by
    change ⟪z,contactStarRay (W.rim (e i'))⟫ = _
    rw [hi']
    exact hexact i Hi
  have hExactK : ⟪z,V k'⟫ = 1/2 := by
    change ⟪z,contactStarRay (W.rim (e k'))⟫ = _
    rw [hk']
    exact hexact k Hk
  have happly (i k : Fin 5) (hik : i<k) (hi : ⟪z,V i⟫=1/2) (hk : ⟪z,V k⟫=1/2) :=
    exact_wheel_reflected_extra_dots V u z (fun _ => contactStarRay_norm _) (contactStarRay_norm _)
      (contactStarRay_norm _) hne hGram (fun i => hsp (e i)) hsepHub hsepRim i k hik hi hk
  have hDots : ⟪z,u⟫ ≤ 0 ∧ ∀ j, j≠i' → j≠k' → ⟪z,V j⟫ ≤ 0 := by
    rcases lt_or_gt_of_ne hij' with h | h
    · exact happly i' k' h hExactI hExactK
    · have H := happly k' i' h hExactK hExactI
      exact ⟨H.1, fun j hi hk => H.2 j hk hi⟩
  refine ⟨hDots.1,?_⟩
  intro l hl
  have hl' : e (e.symm l) = l := e.apply_symm_apply l
  have hlI : e.symm l ≠ i' := by
    intro hh
    have he : l=i := hl'.symm.trans ((congrArg e hh).trans hi')
    exact hl (he.symm ▸ Hi)
  have hlK : e.symm l ≠ k' := by
    intro hh
    have he : l=k := hl'.symm.trans ((congrArg e hh).trans hk')
    exact hl (he.symm ▸ Hk)
  have h := hDots.2 (e.symm l) hlI hlK
  change ⟪z,contactStarRay (W.rim (e (e.symm l)))⟫ ≤ 0 at h
  rwa [hl'] at h

#print axioms marked_single_distortion_shape
#print axioms marked_exact_outside_nonanchor_dots
end
end Erdos1084.PaperBUniform
