import PaperBUniform.ParametricLensAngle
import PaperBUniform.DiskCreditLowerBounds

/-! Each unordered pair in a seven-contact star belongs to one of the
three lens classes. The eligible nonshort pairs can be billed in both
orientations through the original common-contact income. -/
namespace Erdos1084.PaperBUniform

open Classical Finset BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace Interval
noncomputable section

def upperIndexPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

def starPairDot {X : Finset Pt} {o : Pt} (p : ActualRCapIndex X o × ActualRCapIndex X o) : ℝ :=
  ⟪contactStarRay (actualRCapEnumeration X o p.1),
    contactStarRay (actualRCapEnumeration X o p.2)⟫

def starNonshortPairs (X : Finset Pt) (o : Pt) :
    Finset (ActualRCapIndex X o × ActualRCapIndex X o) :=
  (upperIndexPairs (Fintype.card (ContactStarVertex X o))).filter
    fun p => starPairDot (X := X) (o := o) p ≤ 1 / 3

def starEligibleNonshortPairs (X : Finset Pt) (o : Pt) :
    Finset (ActualRCapIndex X o × ActualRCapIndex X o) :=
  (starNonshortPairs X o).filter fun p => 23 / 72 ≤ starPairDot (X := X) (o := o) p

def starOtherPairs (X : Finset Pt) (o : Pt) :
    Finset (ActualRCapIndex X o × ActualRCapIndex X o) :=
  (starNonshortPairs X o).filter fun p => ¬ 23 / 72 ≤ starPairDot (X := X) (o := o) p

private theorem upperIndexPairs_partition (X : Finset Pt) (o : Pt) :
    upperIndexPairs (Fintype.card (ContactStarVertex X o)) =
      actualRShortPairs X o ∪ starNonshortPairs X o := by
  ext p
  simp only [upperIndexPairs, actualRShortPairs, starNonshortPairs, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    by_cases h : starPairDot (X := X) (o := o) p ≤ 1 / 3
    · exact Or.inr ⟨hp, h⟩
    · exact Or.inl ⟨hp, fun he => (ne_of_lt hp) ((actualRCapEnumeration X o).injective he),
        lt_of_not_ge h⟩
  · rintro (h | h) <;> exact h.1

private theorem starPairSets_disjoint (X : Finset Pt) (o : Pt) :
    Disjoint (actualRShortPairs X o) (starNonshortPairs X o) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (not_lt_of_ge (Finset.mem_filter.mp hq).2) (Finset.mem_filter.mp hp).2.2.2

theorem star_pair_partition_counts (X : Finset Pt) (o : Pt) :
    (contactShortGraph X o).edgeFinset.card + (starEligibleNonshortPairs X o).card +
      (starOtherPairs X o).card = (upperIndexPairs (contactDeg X o)).card := by
  have h := congrArg Finset.card (upperIndexPairs_partition X o)
  rw [Finset.card_union_of_disjoint (starPairSets_disjoint X o), actual_R_short_pairs_card] at h
  rw [contactStarVertex_card X o] at h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := starNonshortPairs X o) (fun p => 23 / 72 ≤ starPairDot (X := X) (o := o) p)
  change (starEligibleNonshortPairs X o).card + (starOtherPairs X o).card = _ at hsplit
  omega

theorem seven_pair_partition_counts (X : Finset Pt) (o : Pt) (hd : contactDeg X o = 7) :
    (contactShortGraph X o).edgeFinset.card + (starEligibleNonshortPairs X o).card +
      (starOtherPairs X o).card = 21 := by
  rw [star_pair_partition_counts, hd]
  decide

def intermediateLensEndpoint (g p : ℝ) : ℝ :=
  4 * (∫ θ in (Real.arccos p / 2)..Real.arccos g, param_lensAngularKernel g θ)

theorem intermediate_free_from_pair_census (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (g : ℝ) (hg : 1 / 2 < g) (hg1 : g < 1)
    (ht : 2 * g ^ 2 - 1 ≤ 23 / 72) :
    solidAngle.real (intermediateFree X o g) ≤
      4 * Real.pi - (contactDeg X o : ℝ) * (2 * Real.pi * (1 - g)) +
        ((contactShortGraph X o).edgeFinset.card : ℝ) * intermediateLensEndpoint g (1 / 2) +
        ((starEligibleNonshortPairs X o).card : ℝ) * intermediateLensEndpoint g (1 / 3) +
        ((starOtherPairs X o).card : ℝ) * intermediateLensEndpoint g (23 / 72) := by
  let A := intermediateCaps X o g
  let cost := fun p : ActualRCapIndex X o × ActualRCapIndex X o =>
    solidAngle.real (A p.1 ∩ A p.2)
  have hc := intermediate_free_pair_upper X o g (by linarith) hg1.le
  have hsum : finiteCapPairSum solidAngle A = ∑ p ∈ upperIndexPairs _, cost p := by
    rw [upperIndexPairs, Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  have hcase (p : ActualRCapIndex X o × ActualRCapIndex X o) (b : ℝ)
      (hb : 23 / 72 ≤ b) (hb1 : b ≤ 1 / 2) (hp : starPairDot (X := X) (o := o) p ≤ b) :
      cost p ≤ intermediateLensEndpoint g b :=
    actual_param_lens_upper g b hg hg1 (ht.trans hb) hb1 _ _
      (contactStarRay_norm _) (contactStarRay_norm _) hp
  rw [hsum, upperIndexPairs_partition X o, Finset.sum_union (starPairSets_disjoint X o)] at hc
  have hsplit := Finset.sum_filter_add_sum_filter_not (starNonshortPairs X o)
    (fun p => 23 / 72 ≤ starPairDot (X := X) (o := o) p) cost
  change (∑ p ∈ starEligibleNonshortPairs X o, cost p) +
    (∑ p ∈ starOtherPairs X o, cost p) = _ at hsplit
  rw [← hsplit] at hc
  have hshort : (∑ p ∈ actualRShortPairs X o, cost p) ≤
      ∑ _p ∈ actualRShortPairs X o, intermediateLensEndpoint g (1 / 2) := by
    apply Finset.sum_le_sum
    intro p hp
    exact hcase p _ (by norm_num) le_rfl (contactStarRay_inner_le_half hX _ _
      (Finset.mem_filter.mp hp).2.2.1)
  have heligible : (∑ p ∈ starEligibleNonshortPairs X o, cost p) ≤
      ∑ _p ∈ starEligibleNonshortPairs X o, intermediateLensEndpoint g (1 / 3) := by
    exact Finset.sum_le_sum fun p hp => hcase p _ (by norm_num) (by norm_num)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hother : (∑ p ∈ starOtherPairs X o, cost p) ≤
      ∑ _p ∈ starOtherPairs X o, intermediateLensEndpoint g (23 / 72) := by
    exact Finset.sum_le_sum fun p hp => hcase p _ le_rfl (by norm_num)
      (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2))
  simp only [Finset.sum_const, nsmul_eq_mul, actual_R_short_pairs_card] at hshort heligible hother
  linarith only [hc, hshort, heligible, hother]

set_option maxHeartbeats 1000000 in
/-- The two orientations of every eligible pair are present in the actual
income. Distinct endpoints in the finite enumeration give distinct credits. -/
theorem star_eligible_income_lower (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (ho : o ∈ X) :
    (2 * ((starEligibleNonshortPairs X o).card : ℝ)) *
      (((158731 / 100000 : ℝ)^2 * (2 * Real.pi * (1 - physicalDiskCos (7 / 6)))) / 4) ≤
      commonContactIncome X o := by
  let S := starEligibleNonshortPairs X o
  let f : ActualRCapIndex X o × ActualRCapIndex X o → Pt × Pt := fun p =>
    ((actualRCapEnumeration X o p.1).val, (actualRCapEnumeration X o p.2).val)
  have hf : Function.Injective f := by
    intro p q he
    exact Prod.ext ((actualRCapEnumeration X o).injective (Subtype.ext (congrArg Prod.fst he)))
      ((actualRCapEnumeration X o).injective (Subtype.ext (congrArg Prod.snd he)))
  let U := S.image f ∪ (S.image f).image Prod.swap
  have hswap : Function.Injective (@Prod.swap Pt Pt) := fun _ _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hdisj : Disjoint (S.image f) ((S.image f).image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    have he' : b.swap = a := hf he
    have ha' : a.1 < a.2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hb' : b.1 < b.2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
    rw [← he'] at ha'
    exact (not_lt_of_ge hb'.le) ha'
  have hcard : U.card = 2 * S.card := by
    rw [show U = _ from rfl, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hswap, Finset.card_image_of_injective _ hf]
    omega
  let c := ((158731 / 100000 : ℝ)^2 * (2 * Real.pi * (1 - physicalDiskCos (7 / 6)))) / 4
  have hcredit (a b : ContactStarVertex X o)
      (hl : (23 / 72 : ℝ) ≤ ⟪contactStarRay a, contactStarRay b⟫)
      (hh : ⟪contactStarRay a, contactStarRay b⟫ ≤ (1 / 3 : ℝ)) :
      (a.val,b.val) ∈ eligibleEndpointPairs X ∧ c ≤ commonContactCredit X o a.val b.val := by
    obtain ⟨hm, hpay⟩ := eligible_nonshort_pair_credit X hX o a.val b.val ho
      (contactStarVertex_mem b) (contactStarVertex_dist a) (contactStarVertex_dist b) hl hh
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨contactStarVertex_mem a, contactStarVertex_mem b⟩, hm⟩, hpay⟩
  have hmem (p : Pt × Pt) (hp : p ∈ U) :
      p ∈ eligibleEndpointPairs X ∧ c ≤ commonContactCredit X o p.1 p.2 := by
    rcases Finset.mem_union.mp hp with ha | hb
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
      exact hcredit _ _ (Finset.mem_filter.mp hq).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      refine hcredit (actualRCapEnumeration X o q.2) (actualRCapEnumeration X o q.1) ?_ ?_
      · rw [real_inner_comm]
        exact (Finset.mem_filter.mp hq).2
      · rw [real_inner_comm]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
  have H := selected_pairs_income_lower X o U (fun p hp => (hmem p hp).1)
    (fun _ => c) (fun p hp => (hmem p hp).2)
  simpa only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_mul, Nat.cast_ofNat] using H

/-- For eleven short edges the lens envelope and the paid credit are both
affine in the number of eligible pairs. Convexity of the inverted hole
bound therefore suffices to check the two extreme counts. -/
theorem pair_paid_scalar_two_endpoints (ε r G0 Gmax credit target U m : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi / 2) (hTU : holeThreshold ε ≤ U)
    (hU : U < 4 * Real.pi) (hG0 : G0 ∈ Set.Icc 0 U) (hGmax : Gmax ∈ Set.Icc 0 U)
    (hzero : r^2 * holePhi ε G0 ≤ target)
    (hmax : r^2 * holePhi ε Gmax ≤ target + m * credit)
    (hm : 0 < m) (j : ℝ) (hj : 0 ≤ j) (hjm : j ≤ m) :
    r^2 * holePhi ε ((1 - j/m) * G0 + (j/m) * Gmax) ≤ target + j * credit := by
  have ha : 0 ≤ 1 - j / m := sub_nonneg.mpr ((div_le_one hm).mpr hjm)
  have hb : 0 ≤ j / m := div_nonneg hj hm.le
  have hab : (1 - j / m) + j / m = 1 := by ring
  have hconv := (holePhi_convex ε U hε hε1 hTU hU).2 hG0 hGmax ha hb hab
  simp only [smul_eq_mul] at hconv
  have H := mul_le_mul_of_nonneg_left hconv (sq_nonneg r)
  calc
    _ ≤ (1 - j/m) * (r^2 * holePhi ε G0) + (j/m) * (r^2 * holePhi ε Gmax) := by
      convert H using 1; ring
    _ ≤ (1 - j/m) * target + (j/m) * (target + m * credit) :=
      add_le_add (mul_le_mul_of_nonneg_left hzero ha) (mul_le_mul_of_nonneg_left hmax hb)
    _ = _ := by field_simp; ring

#print axioms seven_pair_partition_counts
#print axioms intermediate_free_from_pair_census
#print axioms star_eligible_income_lower
#print axioms pair_paid_scalar_two_endpoints

end
end Erdos1084.PaperBUniform
