import PaperBCompletion.WheelLensLossDistortion

/-! Exhaustive local product alternatives; no eligible-pair counts assumed. -/
namespace Erdos1084.PaperBCompletion

noncomputable def ActualClosedWheelFan.rimDistortions (F : ActualClosedWheelFan) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun i => F.rim i<(1/2 : ℝ))
noncomputable def ActualClosedWheelFan.spokeDistortions (F : ActualClosedWheelFan) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun i => F.spoke i<(1/2 : ℝ))
noncomputable def ActualClosedWheelFan.distortionCount (F : ActualClosedWheelFan) : ℕ :=
  F.rimDistortions.card+F.spokeDistortions.card

theorem actual_fan_rim_distortion_mem (F : ActualClosedWheelFan) (i : Fin 5) :
    i∈F.rimDistortions ↔ F.rim i<(1/2 : ℝ) := by
  classical
  simp [ActualClosedWheelFan.rimDistortions]
theorem actual_fan_spoke_distortion_mem (F : ActualClosedWheelFan) (i : Fin 5) :
    i∈F.spokeDistortions ↔ F.spoke i<(1/2 : ℝ) := by
  classical
  simp [ActualClosedWheelFan.spokeDistortions]

theorem actual_fan_rim_contact_of_not_mem (F : ActualClosedWheelFan) (i : Fin 5)
    (hi : i∉F.rimDistortions) : F.rim i=(1/2 : ℝ) := by
  have hh : ¬F.rim i<(1/2 : ℝ) := by simpa only [actual_fan_rim_distortion_mem] using hi
  exact le_antisymm (F.rim_bounds i).2 (le_of_not_gt hh)
theorem actual_fan_spoke_contact_of_not_mem (F : ActualClosedWheelFan) (i : Fin 5)
    (hi : i∉F.spokeDistortions) : F.spoke i=(1/2 : ℝ) := by
  have hh : ¬F.spoke i<(1/2 : ℝ) := by simpa only [actual_fan_spoke_distortion_mem] using hi
  exact le_antisymm (F.spoke_bounds i).2 (le_of_not_gt hh)

theorem actual_fan_rim_distortions_nonempty (F : ActualClosedWheelFan) : F.rimDistortions.Nonempty := by
  classical
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  exact actual_fan_all_contact_rims_impossible F (fun i => actual_fan_rim_contact_of_not_mem F i (by rw [he]; simp))

/-- Every actual local fan has exactly the product alternatives used for
payment: a unique distortion at 11/27; two distortions including one
product strictly above 3/8; or at least three distortions. -/
theorem actual_fan_distortion_product_alternatives (F : ActualClosedWheelFan) :
    (F.distortionCount=1 ∧ ∃ j,F.rim j=(11/27 : ℝ)) ∨
    (F.distortionCount=2 ∧
      ((∃ i,(3/8 : ℝ)<F.spoke i ∧ F.spoke i<1/2) ∨
       (∃ i,(3/8 : ℝ)<F.rim i ∧ F.rim i<1/2))) ∨
    3≤F.distortionCount := by
  classical
  by_cases hthree : 3≤F.distortionCount
  · exact Or.inr (Or.inr hthree)
  have hsmall : F.rimDistortions.card+F.spokeDistortions.card≤2 := by
    change ¬3≤F.rimDistortions.card+F.spokeDistortions.card at hthree
    omega
  have hrpos : 0<F.rimDistortions.card := Finset.card_pos.mpr (actual_fan_rim_distortions_nonempty F)
  by_cases hrone : F.rimDistortions.card=1
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hrone
    have hrim : ∀ k,k≠j → F.rim k=1/2 := by
      intro k hk
      apply actual_fan_rim_contact_of_not_mem F k
      rw [hj]
      simpa only [Finset.mem_singleton] using hk
    by_cases hsnone : F.spokeDistortions.card=0
    · have hsempty := Finset.card_eq_zero.mp hsnone
      have hsp : ∀ i,F.spoke i=1/2 := fun i =>
        actual_fan_spoke_contact_of_not_mem F i (by rw [hsempty]; simp)
      exact Or.inl ⟨by change F.rimDistortions.card+F.spokeDistortions.card=_; omega,
        j,actual_fan_one_rim_product F j hsp hrim⟩
    · have hspos : 0<F.spokeDistortions.card := by omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hspos
      exact Or.inr (Or.inl ⟨by change F.rimDistortions.card+F.spokeDistortions.card=_; omega,
        Or.inl ⟨i,actual_fan_single_noncontact_rim_spokes_gt F j hrim i,
          (actual_fan_spoke_distortion_mem F i).mp hi⟩⟩)
  · have hrtwo : F.rimDistortions.card=2 := by omega
    have hsnone : F.spokeDistortions.card=0 := by omega
    have hsempty := Finset.card_eq_zero.mp hsnone
    have hsp : ∀ i,F.spoke i=1/2 := fun i =>
      actual_fan_spoke_contact_of_not_mem F i (by rw [hsempty]; simp)
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hrtwo
    have hi : F.rim i<1/2 := (actual_fan_rim_distortion_mem F i).mp (by rw [he]; simp)
    have hj : F.rim j<1/2 := (actual_fan_rim_distortion_mem F j).mp (by rw [he]; simp)
    have hlarge : (3/8 : ℝ)<F.rim i ∨ (3/8 : ℝ)<F.rim j := by
      by_contra hn
      have hni : F.rim i≤3/8 := le_of_not_gt (fun h => hn (Or.inl h))
      have hnj : F.rim j≤3/8 := le_of_not_gt (fun h => hn (Or.inr h))
      exact actual_fan_two_low_rims_impossible F hsp i j hij hni hnj
    refine Or.inr (Or.inl ⟨by change F.rimDistortions.card+F.spokeDistortions.card=_; omega,Or.inr ?_⟩)
    rcases hlarge with h|h
    · exact ⟨i,h,hi⟩
    · exact ⟨j,h,hj⟩

#print axioms actual_fan_distortion_product_alternatives
end Erdos1084.PaperBCompletion
