import PaperBUniform.SixEightExactNumerics
import PaperBUniform.SixEightExactTriangles
import PaperBUniform.ExactTripleCapLower
import PaperBUniform.CapTwoTriangleCorrection
import PaperBUniform.SixEightDistorted

/-! The eight-short-edge price on an arbitrary actual six-contact star.
The exact case credits two measured triple overlaps. The distorted case
uses the original disk credit at a selected distorted pair. -/
namespace Erdos1084.PaperBUniform
open Classical Finset MeasureTheory Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace BigOperators

noncomputable section
set_option maxHeartbeats 1000000

private def starPoint21Pairs (X : Finset Pt) (o : Pt) : Finset (StarIndexPair X o) :=
  (upperIndexPairs (Fintype.card (ContactStarVertex X o))).filter (fun p => (0.21 : ℝ) < starPairDot p)

private def starPoint21Other (X : Finset Pt) (o : Pt) : Finset (StarIndexPair X o) :=
  (starOtherPairs X o).filter (fun p => (0.21 : ℝ) < starPairDot p)

private theorem exact_eight_active_count {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 8)
    (hex : ∀ u v, (contactShortGraph X o).Adj u v → ⟪contactStarRay u,contactStarRay v⟫ = 1/2) :
    (starPoint21Pairs X o).card ≤ 10 := by
  let v : ActualRCapIndex X o → Pt := fun i => contactStarRay (actualRCapEnumeration X o i)
  have hcard := (contactStarVertex_card X o).trans hd
  have hEq : ((univ : Finset (StarIndexPair X o)).filter
      (fun p => p.1 < p.2 ∧ ⟪v p.1,v p.2⟫ = 1/2)) = actualRShortPairs X o := by
    ext p
    simp only [actualRShortPairs,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hp,he'⟩
      exact ⟨hp,(actualRCapEnumeration X o).injective.ne (ne_of_lt hp),
        by change (1/3:ℝ) < ⟪v p.1,v p.2⟫; rw [he']; norm_num⟩
    · exact fun h => ⟨h.1,hex _ _ h.2⟩
  have h8 : 8 ≤ ((univ : Finset (StarIndexPair X o)).filter
      (fun p => p.1 < p.2 ∧ ⟪v p.1,v p.2⟫ = 1/2)).card := by
    rw [hEq,actual_R_short_pairs_card,he]
  have H := cap_overlap_pairs_at_point21_of_card_six hcard v
    (fun i => contactStarRay_norm (actualRCapEnumeration X o i))
    (fun i j hij => contactStarRay_inner_le_half hX _ _
      ((actualRCapEnumeration X o).injective.ne hij)) h8
  refine le_trans (le_of_eq ?_) H
  congr 1
  ext p
  simp only [starPoint21Pairs,upperIndexPairs,starPairDot,v]
  constructor
  · intro hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h.1).2,h.2⟩
  · intro hp
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,h2⟩

private theorem point21_partition (X : Finset Pt) (o : Pt) :
    starPoint21Pairs X o = actualRShortPairs X o ∪
      (starEligibleNonshortPairs X o ∪ starPoint21Other X o) := by
  ext p
  simp only [starPoint21Pairs,starPoint21Other,starOtherPairs,starEligibleNonshortPairs,
    starNonshortPairs,actualRShortPairs,upperIndexPairs,Finset.mem_filter,Finset.mem_univ,
    Finset.mem_union,true_and]
  constructor
  · intro h
    by_cases hs : (1/3:ℝ) < starPairDot p
    · exact Or.inl ⟨h.1,(actualRCapEnumeration X o).injective.ne (ne_of_lt h.1),hs⟩
    · by_cases ht : (23/72:ℝ) ≤ starPairDot p
      · exact Or.inr (Or.inl ⟨⟨h.1,le_of_not_gt hs⟩,ht⟩)
      · exact Or.inr (Or.inr ⟨⟨⟨h.1,le_of_not_gt hs⟩,ht⟩,h.2⟩)
  · rintro (h | (h | h))
    · exact ⟨h.1,(by norm_num : (0.21:ℝ) ≤ 1/3).trans_lt h.2.2⟩
    · exact ⟨h.1.1,(by norm_num : (0.21:ℝ) < 23/72).trans_le h.2⟩
    · exact ⟨h.1.1.1,h.2⟩

private theorem starPoint21Other_dot {X : Finset Pt} {o : Pt} {p : StarIndexPair X o}
    (hp : p ∈ starPoint21Other X o) : starPairDot p < 23/72 :=
  lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

private theorem point21_disjoint (X : Finset Pt) (o : Pt) :
    Disjoint (actualRShortPairs X o) (starEligibleNonshortPairs X o ∪ starPoint21Other X o) ∧
      Disjoint (starEligibleNonshortPairs X o) (starPoint21Other X o) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    have hs : (1/3 : ℝ) < starPairDot p := (Finset.mem_filter.mp hp).2.2.2
    rcases Finset.mem_union.mp hq with h | h
    · exact (not_lt_of_ge (star_eligible_dots h).2) hs
    · exact (not_lt_of_ge (by norm_num : (1/3:ℝ) ≥ 23/72))
        (hs.trans (starPoint21Other_dot h))
  · exact Finset.disjoint_left.mpr (fun _ h h' => (not_lt_of_ge (star_eligible_dots h).1)
      (starPoint21Other_dot h'))

private theorem exact_eight_triangle_correction {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 8)
    (hex : ∀ u v, (contactShortGraph X o).Adj u v → ⟪contactStarRay u,contactStarRay v⟫ = 1/2) :
    solidAngle.real (intermediateFree X o 0.779) ≤
      (12*0.779-8)*Real.pi+finiteCapPairSum solidAngle (intermediateCaps X o 0.779)-2*0.01635 := by
  let A := intermediateCaps X o 0.779
  let e := actualRCapEnumeration X o
  have htwo := actual_eight_exact_two_triangles hX hd he hex
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq htwo
  obtain ⟨S,T,hne,rfl⟩ := Finset.card_eq_two.mp hUc
  have hS := SimpleGraph.mem_cliqueFinset_iff.mp (hU (by simp : S ∈ ({S,T} : Finset _)))
  have hT := SimpleGraph.mem_cliqueFinset_iff.mp (hU (by simp : T ∈ ({S,T} : Finset _)))
  have hA (z : ContactStarVertex X o) : A (e.symm z) = unitCap (contactStarRay z) 0.779 := by
    change unitCap (contactStarRay (e (e.symm z))) 0.779 = _
    rw [Equiv.apply_symm_apply]
  have htri (K : Finset (ContactStarVertex X o)) (hK : (contactShortGraph X o).IsNClique 3 K) :
      (0.01635 : ℝ) ≤ solidAngle.real (finiteCapIntersection A (K.map e.symm.toEmbedding)) := by
    obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := SimpleGraph.is3Clique_iff.mp hK
    rw [Finset.map_insert,Finset.map_insert,Finset.map_singleton,finiteCapIntersection_triple]
    simp only [Equiv.coe_toEmbedding,hA]
    have hSet :
        (unitCap (contactStarRay u) 0.779 ∩ unitCap (contactStarRay v) 0.779) ∩
          (unitCap (contactStarRay u) 0.779 ∩ unitCap (contactStarRay w) 0.779) =
            unitCap (contactStarRay u) 0.779 ∩ unitCap (contactStarRay v) 0.779 ∩
              unitCap (contactStarRay w) 0.779 := by
      ext p
      simp only [Set.mem_inter_iff]
      tauto
    rw [hSet]
    exact exact_triangle_triple_cap_floor _ _ _ (contactStarRay_norm u) (contactStarRay_norm v)
      (contactStarRay_norm w) (hex _ _ huv) (hex _ _ huw) (hex _ _ hvw)
  have hcap (i : ActualRCapIndex X o) : solidAngle.real (A i) = 2*Real.pi*(1-0.779) :=
    unitCap_real_area _ (contactStarRay_norm (e i)) _ (by norm_num) (by norm_num)
  have hUeq : (⋃ i, A i)ᶜ = intermediateFree X o 0.779 := by
    unfold intermediateFree
    congr 1
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,hi⟩
    · rintro ⟨u,hu⟩
      exact ⟨e.symm u,by simpa only [hA] using hu⟩
  have H := finite_cap_free_two_triangle_correction solidAngle A
    (fun _ => (unitCap_isClosed _ _).measurableSet) (S.map e.symm.toEmbedding) (T.map e.symm.toEmbedding)
    ((Finset.card_map _).trans hS.card_eq) ((Finset.card_map _).trans hT.card_eq)
    ((Finset.map_injective _).ne hne)
  rw [hUeq,solidAngle_real_univ] at H
  simp_rw [hcap] at H
  have hd' : contactDeg X o = 6 := hd
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,contactStarVertex_card,hd',
    Nat.cast_ofNat] at H
  have hPair : finiteCapPairSum solidAngle A =
      finiteCapPairSum solidAngle (intermediateCaps X o 0.779) := rfl
  linarith only [H,htri S hS,htri T hT,hPair]

theorem uniform_paid_six_eight_exact (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o ∈ X)
    (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 8)
    (hex : ∀ u v, (contactShortGraph X o).Adj u v → ⟪contactStarRay u,contactStarRay v⟫ = 1/2) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  let A := intermediateCaps X o 0.779
  let e := actualRCapEnumeration X o
  let lens := fun p : StarIndexPair X o => solidAngle.real (A p.1 ∩ A p.2)
  obtain ⟨hdS,hdE⟩ := point21_disjoint X o
  have hcnt := exact_eight_active_count hX hd he hex
  rw [point21_partition,Finset.card_union_of_disjoint hdS,Finset.card_union_of_disjoint hdE,
    actual_R_short_pairs_card,he] at hcnt
  have hj : ((starEligibleNonshortPairs X o).card:ℝ)+(starPoint21Other X o).card ≤ 2 := by
    exact_mod_cast (show (starEligibleNonshortPairs X o).card+(starPoint21Other X o).card ≤ 2 by omega)
  have hsum : finiteCapPairSum solidAngle A = ∑ p ∈ upperIndexPairs _, lens p := by
    rw [upperIndexPairs,Finset.sum_filter,Fintype.sum_prod_type]
    rfl
  have hsmall : (∑ p ∈ starPoint21Pairs X o,lens p) = ∑ p ∈ upperIndexPairs _,lens p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hdot : starPairDot p ≤ (0.21:ℝ) := le_of_not_gt (fun H => hn (Finset.mem_filter.mpr ⟨hp,H⟩))
    exact (congrArg ENNReal.toReal (intermediate_lens_null_below_threshold
      (contactStarRay (e p.1)) (contactStarRay (e p.2)) (contactStarRay_norm _) (contactStarRay_norm _)
      0.779 (by norm_num) (hdot.trans (by norm_num)))).trans ENNReal.toReal_zero
  have hbound (p : StarIndexPair X o) (b : ℝ)
      (hb : 2*(0.779:ℝ)^2-1 ≤ b) (hb' : b ≤ 1/2) (hp : starPairDot p ≤ b) :
      lens p ≤ intermediateLensEndpoint 0.779 b :=
    actual_param_lens_upper 0.779 b (by norm_num) (by norm_num) hb hb' _ _
      (contactStarRay_norm _) (contactStarRay_norm _) hp
  have hS : (∑ p ∈ actualRShortPairs X o,lens p) ≤ ∑ _p ∈ actualRShortPairs X o,(0.1890589:ℝ) :=
    Finset.sum_le_sum (fun p hp => (hbound p (1/2) (by norm_num) le_rfl
      (hex _ _ (Finset.mem_filter.mp hp).2.2).le).trans exactEightLens_half)
  have hE : (∑ p ∈ starEligibleNonshortPairs X o,lens p) ≤
      ∑ _p ∈ starEligibleNonshortPairs X o,(0.0508262:ℝ) :=
    Finset.sum_le_sum (fun p hp => (hbound p (1/3) (by norm_num) (by norm_num)
      (star_eligible_dots hp).2).trans exactEightLens_third)
  have hO : (∑ p ∈ starPoint21Other X o,lens p) ≤ ∑ _p ∈ starPoint21Other X o,(0.0422608:ℝ) :=
    Finset.sum_le_sum (fun p hp => (hbound p (23/72) (by norm_num) (by norm_num)
      (starPoint21Other_dot hp).le).trans exactEightLens_low)
  simp only [Finset.sum_const,nsmul_eq_mul,actual_R_short_pairs_card,he,Nat.cast_ofNat] at hS hE hO
  have hF := exact_eight_triangle_correction hX hd he hex
  rw [show intermediateCaps X o 0.779 = A from rfl,hsum,←hsmall,point21_partition,
    Finset.sum_union hdS,Finset.sum_union hdE] at hF
  have hOther : (0:ℝ) ≤ (starPoint21Other X o).card := by positivity
  have hA := exactEight_area_from_free_bound hInner X o (starEligibleNonshortPairs X o).card
    (by positivity) (by linarith only [hj,hOther]) (by linarith only [hF,hS,hE,hO,hj])
  let P := starOrientedSet (starEligibleNonshortPairs X o)
  have H (p : Pt × Pt) (hp : p ∈ P) := star_eligible_oriented_credit hX ho p hp
  have hI : endpointCreditSum X o P ≤ commonContactIncome X o := by
    rw [commonContactIncome_eq_pair_sum X o]
    exact endpointCreditSum_mono (fun p hp => (H p hp).1) (fun _ hp => hp)
  have hfloor := finite_endpoint_credit_floor (X:=X) (o:=o) P 0.00682
    (fun p hp => by linarith only [(H p hp).2,eightEligibleDisk])
  have hc : P.card = (starEligibleNonshortPairs X o).card*2 :=
    starOrientedSet_card _ (fun _ hp => star_eligible_upper hp)
  rw [hc,Nat.cast_mul,Nat.cast_ofNat] at hfloor
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  have hindex : (0 : DegreeIndex) = ⟨0,by decide⟩ := rfl
  rw [hindex]
  norm_num [missing,price]
  linarith only [hA,hfloor,hI]

theorem uniform_paid_six_eight (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o ∈ X)
    (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 8) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  by_cases hdist : ∃ p ∈ actualRShortPairs X o, starPairDot p < 1/2
  · obtain ⟨p,hp,hp'⟩ := hdist
    exact uniform_paid_six_eight_distorted hInner hX ho hd he p hp hp'
  apply uniform_paid_six_eight_exact hInner hX ho hd he
  let e := actualRCapEnumeration X o
  intro x y hxy
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  have hn : i ≠ j := fun h => hxy.ne (congrArg e h)
  have hl (a b : ActualRCapIndex X o) (hab : a<b) (hA : (contactShortGraph X o).Adj (e a) (e b)) :
      (1/2:ℝ) ≤ ⟪contactStarRay (e a),contactStarRay (e b)⟫ := by
    apply le_of_not_gt
    intro H
    exact hdist ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,hA⟩,H⟩
  apply le_antisymm (contactStarRay_inner_le_half hX _ _ hxy.ne)
  rcases lt_or_gt_of_ne hn with H | H
  · exact hl i j H hxy
  · exact (hl j i H hxy.symm).trans (real_inner_comm (contactStarRay (e i)) (contactStarRay (e j))).le

#print axioms uniform_paid_six_eight_exact
#print axioms uniform_paid_six_eight

end
end Erdos1084.PaperBUniform
