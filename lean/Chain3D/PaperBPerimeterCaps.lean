import Chain3D.PaperBBallDecomposition

/-!
# Degree-twelve sphere covering from the one published weighted input

The extra trial centre is used only in the finite packing to which the
published weighted theorem is applied. It is not asserted legal against every
other point of the original packing, and no native-shell classification is
assumed. Strict covering holds at the exact Paper B radius.
-/

namespace Erdos1084.Chain3D.PaperB

open Finset Classical
open scoped RealInnerProductSpace

theorem twelve_shell_strict_cap_cover (hpub : PublishedHalesWeightedBound)
    (S : Finset Pt) (hc : S.card = 12) (hn : ∀ s ∈ S, ‖s‖ = 2)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (2 : ℝ) ≤ dist s t)
    (w : Pt) (hw : ‖w‖ = 1) :
    ∃ s ∈ S, (158731/100000 : ℝ)*⟪w,s⟫ > 2 := by
  by_contra hbad
  push_neg at hbad
  let q : Pt := (400000/158731 : ℝ) • w
  have hqn : ‖q‖ = (400000/158731 : ℝ) := by
    simp [q,norm_smul,hw]
  have hqS : q ∉ S := by
    intro hq
    have h := hn q hq
    rw [hqn] at h
    norm_num at h
  have hqs : ∀ s ∈ S, (2 : ℝ) ≤ dist q s := by
    intro s hs
    have hi := hbad s hs
    have hsq := norm_sub_sq_real q s
    rw [hn s hs,hqn] at hsq
    have hinner : ⟪q,s⟫ = (400000/158731 : ℝ)*⟪w,s⟫ := by
      simp only [q,real_inner_smul_left]
    rw [hinner] at hsq
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (q-s)]
  have hVsep : ∀ u ∈ insert q S, ∀ v ∈ insert q S, u ≠ v → (2 : ℝ) ≤ dist u v := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu
    · rcases mem_insert.mp hv with rfl | hv
      · exact False.elim (huv rfl)
      · exact hqs v hv
    · rcases mem_insert.mp hv with rfl | hv
      · simpa only [dist_comm] using hqs u hu
      · exact hsep u hu v hv huv
  have hVnorm : ∀ v ∈ insert q S, (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ (63/25 : ℝ) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [hqn]
      norm_num
    · rw [hn v hv]
      norm_num
  have hsum : (∑ s ∈ S, halesWeight (‖s‖/2)) = 12 := by
    calc (∑ s ∈ S, halesWeight (‖s‖/2)) = ∑ _s ∈ S, (1 : ℝ) := by
          apply sum_congr rfl
          intro s hs
          rw [hn s hs]
          norm_num
         _ = 12 := by simp [hc]
  have h := hpub (insert q S) hVsep hVnorm
  rw [sum_insert hqS,hsum,hqn] at h
  norm_num [halesWeight] at h

theorem full_original_contact_strict_cap_cover (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) (hd : contactDeg X x = 12)
    (w : Pt) (hw : ‖w‖ = 1) :
    ∃ y ∈ contactNeighbors X x, (158731/100000 : ℝ)*⟪w,y-x⟫ > 1 := by
  let S := originalClassificationShell X x
  have hinj : Function.Injective (fun y : Pt => (2 : ℝ) • (y-x)) := by
    intro y z he
    have h := congrArg (fun p : Pt => (1/2 : ℝ) • p) he
    have hz : y-x = z-x := by simpa [smul_smul] using h
    have h := congrArg (fun p : Pt => p+x) hz
    simpa only [sub_add_cancel] using h
  have hc : S.card = 12 := by
    dsimp [S]
    rw [originalClassificationShell,card_image_of_injective _ hinj]
    exact hd
  have hn : ∀ s ∈ S, ‖s‖ = 2 := by
    intro s hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    have hc := (mem_filter.mp hy).2
    rw [classification_shell_scaled_norm,hc]
    norm_num
  have hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (2 : ℝ) ≤ dist s t := by
    intro s hs t ht hst
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have hyz : y ≠ z := by intro he; subst z; exact hst rfl
    rw [classification_shell_scaled_distance]
    linarith [hX y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 hyz]
  obtain ⟨s,hs,hi⟩ := twelve_shell_strict_cap_cover hpub S hc hn hsep w hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  refine ⟨y,hy,?_⟩
  rw [real_inner_smul_right] at hi
  linarith

/-- Full original sites have no outside directions on the actual doubled ball.
This removes a separate degree-twelve covering premise from the perimeter route. -/
theorem full_original_outsideDirections_empty (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) (hd : contactDeg X x = 12) :
    outsideDirections (twicePacking X) ((2 : ℝ) • x) (158731/100000) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := outsideDirections_contact_cap_bound X x w (158731/100000) (by norm_num) hw
  obtain ⟨y,hy,hi⟩ := full_original_contact_strict_cap_cover hpub X hX x hd w h.1
  linarith [h.2 y hy]

theorem full_original_contact_only_outside_empty (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) (hd : contactDeg X x = 12) :
    {w : Pt | ‖w‖ = 1 ∧ ∀ y ∈ contactNeighbors X x,
      (158731/100000 : ℝ)*⟪w,y-x⟫ ≤ 1} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨y,hy,hi⟩ := full_original_contact_strict_cap_cover hpub X hX x hd w hw.1
  linarith [hw.2 y hy]

theorem full_original_sphere_point_covered (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) (hd : contactDeg X x = 12)
    (w : Pt) (hw : ‖w‖ = 1) :
    ∃ y ∈ contactNeighbors X x,
      dist ((2 : ℝ) • x+(158731/100000 : ℝ) • w) ((2 : ℝ) • y) < 158731/100000 := by
  obtain ⟨y,hy,hi⟩ := full_original_contact_strict_cap_cover hpub X hX x hd w hw
  refine ⟨y,hy,?_⟩
  have hn : ‖y-x‖ = 1 := by
    simpa only [dist_eq_norm,norm_sub_rev] using (mem_filter.mp hy).2
  have hsq := norm_sub_sq_real ((158731/100000 : ℝ) • w) ((2 : ℝ) • (y-x))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 158731/100000),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),hw,hn,mul_one,real_inner_smul_left,
    real_inner_smul_right] at hsq
  have he : (2 : ℝ) • x+(158731/100000 : ℝ) • w-(2 : ℝ) • y =
      (158731/100000 : ℝ) • w-(2 : ℝ) • (y-x) := by rw [smul_sub]; abel
  rw [dist_eq_norm,he]
  nlinarith [norm_nonneg ((158731/100000 : ℝ) • w-(2 : ℝ) • (y-x))]


#print axioms twelve_shell_strict_cap_cover
end Erdos1084.Chain3D.PaperB
