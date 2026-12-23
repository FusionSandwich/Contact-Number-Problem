import PaperBUniform.SixHexagonLensBudget
import PaperBUniform.SixHexagonPhysicalLensNumerics
import PaperBUniform.SixHexagonCredit
import PaperBUniform.ShortFlipPair
import PaperBUniform.ShortTriangleTurns

/-! Assembly of the physical hexagon price from the nonshort dot bounds.
The bounds are stated on the actual rays of each labelled star. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion PaperBSplitWheel SixHexagonCensusGrid MeasureTheory
open Classical
open scoped RealInnerProductSpace

noncomputable section

def hexagonFlipPairs (central : Bool) : List (Fin 6 × Fin 6) :=
  if central then [(0,3),(1,4),(2,5)] else [(0,2),(1,4),(3,5)]

def hexagonSkipPairs (central : Bool) : List (Fin 6 × Fin 6) :=
  if central then [(0,2),(0,4),(2,4)] else [(0,4),(1,3)]

theorem hexagon_flip_pairs_dot_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (central : Bool) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ i j, shapeEdge central i j = true ↔ (contactShortGraph X o).Adj (v i) (v j))
    (p : Fin 6 × Fin 6) (hp : p ∈ hexagonFlipPairs central) :
    ⟪contactStarRay (v p.1),contactStarRay (v p.2)⟫ ≤ -(1/4:ℝ) := by
  have H (a b c f : Fin 6)
      (hab : shapeEdge central a b = true) (hac : shapeEdge central a c = true)
      (hbc : shapeEdge central b c = true) (haf : shapeEdge central a f = true)
      (hbf : shapeEdge central b f = true) (hne : c ≠ f) :
      ⟪contactStarRay (v c),contactStarRay (v f)⟫ ≤ -(1/4:ℝ) :=
    short_flip_pair_dot_le hX _ _ _ _ ((hEdge _ _).mp hab) ((hEdge _ _).mp hac)
      ((hEdge _ _).mp hbc) ((hEdge _ _).mp haf) ((hEdge _ _).mp hbf)
      (fun h => hne (v.injective h))
  cases central
  · change p ∈ [(0,2),(1,4),(3,5)] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact H 1 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact H 2 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact H 2 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change p ∈ [(0,3),(1,4),(2,5)] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact H 1 5 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact H 3 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact H 1 3 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem path_hexagon_exceptional_pair_dot_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ i j, shapeEdge false i j = true ↔ (contactShortGraph X o).Adj (v i) (v j)) :
    ⟪contactStarRay (v 0),contactStarRay (v 3)⟫ ≤ 0 := by
  have hadj (i j : Fin 6) (h : shapeEdge false i j = true) :
      (contactShortGraph X o).Adj (v i) (v j) := (hEdge i j).mp h
  have h₂₀ : ⟪contactStarRay (v 2),contactStarRay (v 0)⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact (hexagon_flip_pairs_dot_le hX false v hEdge (0,2) (by decide)).trans (by norm_num)
  have h₅₃ : ⟪contactStarRay (v 5),contactStarRay (v 3)⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact (hexagon_flip_pairs_dot_le hX false v hEdge (3,5) (by decide)).trans (by norm_num)
  exact short_flip_attached_pair_dot_le_zero hX (v 5) (v 2) (v 1) (v 4) (v 0) (v 3)
    (hadj 5 2 (by decide)) (hadj 5 1 (by decide)) (hadj 2 1 (by decide))
    (hadj 5 4 (by decide)) (hadj 2 4 (by decide)) (fun h => (by decide : (1:Fin 6) ≠ 4) (v.injective h))
    (hadj 5 0 (by decide)) (hadj 2 3 (by decide)) (hadj 1 0 (by decide)) (hadj 4 3 (by decide))
    h₂₀ h₅₃

theorem hexagon_skip_pair_bounds {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (central : Bool) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ i j, shapeEdge central i j = true ↔ (contactShortGraph X o).Adj (v i) (v j))
    (p : Fin 6 × Fin 6) (hp : p ∈ hexagonSkipPairs central) :
    ⟪contactStarRay (v p.1),contactStarRay (v p.2)⟫ ≤ (1/243:ℝ) ∧
      ((starDistortedShortPairs X o).card ≤ 1 →
        ⟪contactStarRay (v p.1),contactStarRay (v p.2)⟫ ≤ -(0.149:ℝ)) := by
  have H (u a b c f : Fin 6)
      (hua : shapeEdge central u a = true) (hub : shapeEdge central u b = true)
      (huc : shapeEdge central u c = true) (huf : shapeEdge central u f = true)
      (hab : shapeEdge central a b = true) (hbc : shapeEdge central b c = true)
      (hcf : shapeEdge central c f = true) (hac : a ≠ c) (hbf : b ≠ f)
      (hMeet : ∀ j : Fin 6, (j = u ∨ j = a ∨ j = b) → (j = u ∨ j = c ∨ j = f) → j = u) :
      ⟪contactStarRay (v a),contactStarRay (v f)⟫ ≤ (1/243:ℝ) ∧
        ((starDistortedShortPairs X o).card ≤ 1 →
          ⟪contactStarRay (v a),contactStarRay (v f)⟫ ≤ -(0.149:ℝ)) := by
    let A : ActualShortNeighbor (v u) := ⟨v a,(hEdge _ _).mp hua⟩
    let B : ActualShortNeighbor (v u) := ⟨v b,(hEdge _ _).mp hub⟩
    let C : ActualShortNeighbor (v u) := ⟨v c,(hEdge _ _).mp huc⟩
    let F : ActualShortNeighbor (v u) := ⟨v f,(hEdge _ _).mp huf⟩
    have ha : A ≠ C := fun h => hac (v.injective (congrArg Subtype.val h))
    have hb : B ≠ F := fun h => hbf (v.injective (congrArg Subtype.val h))
    have hAB : (contactShortGraph X o).Adj A.val B.val := (hEdge _ _).mp hab
    have hBC : (contactShortGraph X o).Adj B.val C.val := (hEdge _ _).mp hbc
    have hCF : (contactShortGraph X o).Adj C.val F.val := (hEdge _ _).mp hcf
    refine ⟨actual_three_short_turns_skip_dot_le hX _ A B C F hAB hBC hCF ha hb,?_⟩
    intro hFew
    refine actual_three_short_turns_one_distortion_dot_le hX _ A B C F hAB hBC hCF ha hb ?_ hFew
    intro z hz₀ hz₁
    obtain ⟨j,rfl⟩ := v.surjective z
    change v j = v u ∨ v j = v a ∨ v j = v b at hz₀
    change v j = v u ∨ v j = v c ∨ v j = v f at hz₁
    exact congrArg v (hMeet j (by simpa only [v.injective.eq_iff] using hz₀)
      (by simpa only [v.injective.eq_iff] using hz₁))
  cases central
  · change p ∈ [(0,4),(1,3)] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl
    · exact H 5 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact H 2 1 5 4 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change p ∈ [(0,2),(0,4),(2,4)] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact H 1 0 5 3 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact H 5 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact H 3 2 1 5 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hexagon_extra_lens_of_bounds (central : Bool) (L : Fin 6 → Fin 6 → ℝ)
    (skip cross : ℝ)
    (hFlip : ∀ p ∈ hexagonFlipPairs central, L p.1 p.2 = 0)
    (hSkip : ∀ p ∈ hexagonSkipPairs central, L p.1 p.2 ≤ skip)
    (hCross : central = false → L 0 3 ≤ cross) :
    hexagonExtraLens central L ≤ if central then 3*skip else 2*skip+cross := by
  cases central
  · have h₀ := hFlip (0,2) (by decide)
    have h₁ := hFlip (1,4) (by decide)
    have h₂ := hFlip (3,5) (by decide)
    have h₃ := hSkip (0,4) (by decide)
    have h₄ := hSkip (1,3) (by decide)
    have h₅ := hCross rfl
    simp [hexagonExtraLens,shapeExtraPairs]
    linarith only [h₀,h₁,h₂,h₃,h₄,h₅]
  · have h₀ := hFlip (0,3) (by decide)
    have h₁ := hFlip (1,4) (by decide)
    have h₂ := hFlip (2,5) (by decide)
    have h₃ := hSkip (0,2) (by decide)
    have h₄ := hSkip (0,4) (by decide)
    have h₅ := hSkip (2,4) (by decide)
    simp [hexagonExtraLens,shapeExtraPairs]
    linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

/-- Price the original degree-six hexagon in either census labelling. -/
private theorem six_hexagon_paid_of_shape {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [6])
    (central : Bool) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ i j, shapeEdge central i j = true ↔ (contactShortGraph X o).Adj (v i) (v j)) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  let L (i j : Fin 6) := solidAngle.real
    (unitLens (contactStarRay (v i)) (contactStarRay (v j)) (100000/158731))
  have hShort (i j : Fin 6) (hij : shapeEdge central i j = true) : L i j ≤ 0.7551379 :=
    actual_physical_lens_upper (contactStarRay_norm _) (contactStarRay_norm _)
      (by norm_num) le_rfl (contactStarRay_inner_le_half hX _ _ ((hEdge _ _).mp hij).1)
      physical_lens_contact_upper
  have hF (p : Fin 6 × Fin 6) (hp : p ∈ hexagonFlipPairs central) : L p.1 p.2 = 0 :=
    actual_physical_lens_null_of_flip (contactStarRay_norm _) (contactStarRay_norm _)
      (hexagon_flip_pairs_dot_le hX central v hEdge p hp)
  have hC (h : central = false) : L 0 3 ≤ 0.1311815 := by
    subst central
    exact actual_physical_lens_upper (contactStarRay_norm _) (contactStarRay_norm _)
      (by norm_num) (by norm_num) (path_hexagon_exceptional_pair_dot_le hX v hEdge)
      physical_lens_zero_upper
  have hd' : contactDeg X o = 6 := hd
  by_cases hMany : 2 ≤ (starDistortedShortPairs X o).card
  · have hS (p : Fin 6 × Fin 6) (hp : p ∈ hexagonSkipPairs central) : L p.1 p.2 ≤ 0.1349337 :=
      actual_physical_lens_upper (contactStarRay_norm _) (contactStarRay_norm _)
        (by norm_num) (by norm_num) (hexagon_skip_pair_bounds hX central v hEdge p hp).1
        physical_lens_skip_upper
    have hE : hexagonExtraLens central L ≤ 3*0.1349337 := by
      refine (hexagon_extra_lens_of_bounds central L _ _ hF hS hC).trans ?_
      cases central <;> norm_num
    have hArea := six_hexagon_exposure_of_lens_budgets hX hd' he hMax hShape central v hEdge
      _ _ hShort hE
    exact six_hexagon_paid_multiple_of_exposure hX ho hd hMany
      (hArea.trans (hexagon_exposure_room_many _))
  · have hS (p : Fin 6 × Fin 6) (hp : p ∈ hexagonSkipPairs central) : L p.1 p.2 ≤ 0.0203571 :=
      actual_physical_lens_upper (contactStarRay_norm _) (contactStarRay_norm _)
        (by norm_num) (by norm_num) ((hexagon_skip_pair_bounds hX central v hEdge p hp).2 (by omega))
        physical_lens_exact_skip_upper
    have hE : hexagonExtraLens central L ≤ 2*0.0203571+0.1311815 := by
      refine (hexagon_extra_lens_of_bounds central L _ _ hF hS hC).trans ?_
      cases central <;> norm_num
    have hArea := six_hexagon_exposure_of_lens_budgets hX hd' he hMax hShape central v hEdge
      _ _ hShort hE
    have hW : 0 ≤ starTotalShortDistortion X o := by
      unfold starTotalShortDistortion
      exact Finset.sum_nonneg (fun p hp => (star_short_distortion_bounds hX p hp).1)
    have H := hArea.trans (hexagon_exposure_room_few hW)
    rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
    norm_num [missing,price]
    linarith only [H,uniform_commonContactIncome_nonneg X o]

/-- Every nine-edge six-contact hexagon with maximum short degree four
pays the original degree-six price. Both census shapes are handled. -/
theorem uniform_paid_six_hexagon {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [6]) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  classical
  obtain ⟨vs,hvs,hCases⟩ := six_hexagon_short_graph_shapes hX hd he hMax hShape
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  let v := Equiv.ofBijective vs
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hvs,(Fintype.card_fin 6).trans hc.symm⟩)
  rcases hCases with h | h
  · exact six_hexagon_paid_of_shape hX ho hd he hMax hShape true v (fun i j => (h i j).symm)
  · exact six_hexagon_paid_of_shape hX ho hd he hMax hShape false v (fun i j => (h i j).symm)

#print axioms hexagon_flip_pairs_dot_le
#print axioms path_hexagon_exceptional_pair_dot_le
#print axioms hexagon_skip_pair_bounds
#print axioms uniform_paid_six_hexagon

end
end Erdos1084.PaperBUniform
