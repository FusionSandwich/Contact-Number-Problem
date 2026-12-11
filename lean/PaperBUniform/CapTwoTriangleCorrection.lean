import PaperBUniform.CapBonferroni

/-! The two-term cap bound can credit two selected, distinct triples.
Insert a vertex of the second triple outside the first one last; within
the preceding family, insert any vertex of the first triple last. Each
insertion credits its own three-set intersection from a different sum. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Finset PaperBCompletion
open scoped BigOperators

noncomputable section

variable {α ι : Type*} [MeasurableSpace α] [LinearOrder ι]
variable (μ : Measure α) [IsFiniteMeasure μ]

/-- Common part of the caps on a finite set of indices. -/
def finiteCapIntersection (A : ι → Set α) (s : Finset ι) : Set α :=
  ⋂ i ∈ s, A i

private def restrictedCapPairSum (A : ι → Set α) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then μ.real (A i ∩ A j) else 0

def capUnionRemainder (A : ι → Set α) (s : Finset ι) : ℝ :=
  μ.real (⋃ i ∈ s, A i) + restrictedCapPairSum μ A s - ∑ i ∈ s, μ.real (A i)

theorem capUnionRemainder_univ {n : ℕ} (A : Fin n → Set α) :
    capUnionRemainder μ A univ = μ.real (⋃ i, A i) +
      finiteCapPairSum μ A - ∑ i, μ.real (A i) := by
  simp [capUnionRemainder,restrictedCapPairSum,finiteCapPairSum,measureReal_def]

private theorem restrictedCapPairSum_insert (A : ι → Set α) (s : Finset ι) (t : ι)
    (ht : t ∉ s) :
    restrictedCapPairSum μ A (insert t s) =
      restrictedCapPairSum μ A s + ∑ i ∈ s, μ.real (A t ∩ A i) := by
  unfold restrictedCapPairSum
  rw [Finset.sum_insert ht]
  simp_rw [Finset.sum_insert ht]
  simp only [lt_irrefl,if_false,zero_add,Finset.sum_add_distrib]
  have H :
      (∑ i ∈ s, ((if t < i then μ.real (A t ∩ A i) else 0) +
        (if i < t then μ.real (A i ∩ A t) else 0))) = ∑ i ∈ s, μ.real (A t ∩ A i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : t ≠ i := fun h => ht (h.symm ▸ hi)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h,h.not_gt]
    · simp [h,h.not_gt,Set.inter_comm]
  rw [Finset.sum_add_distrib] at H
  linarith only [H]

private theorem measureReal_biUnion_finset_bound (A : ι → Set α) (s : Finset ι) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  have hfin : (∑ i ∈ s, μ (A i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ (A i)
  have H := ENNReal.toReal_mono hfin (measure_biUnion_finset_le (μ := μ) s A)
  rwa [ENNReal.toReal_sum (fun i _ => measure_ne_top μ (A i))] at H

private theorem capUnionRemainder_insert (A : ι → Set α)
    (hM : ∀ i, MeasurableSet (A i)) (s : Finset ι) (t : ι) (ht : t ∉ s) :
    capUnionRemainder μ A (insert t s) = capUnionRemainder μ A s +
      (∑ i ∈ s, μ.real (A t ∩ A i)) - μ.real (⋃ i ∈ s, A t ∩ A i) := by
  have H := finite_measure_union_real μ (A t) (⋃ i ∈ s, A i)
    (Finset.measurableSet_biUnion s (fun i _ => hM i))
  simp only [Set.inter_iUnion] at H
  change μ.real (A t ∪ ⋃ i ∈ s, A i) + μ.real (⋃ i ∈ s, A t ∩ A i) =
    μ.real (A t) + μ.real (⋃ i ∈ s, A i) at H
  unfold capUnionRemainder
  rw [Finset.set_biUnion_insert,restrictedCapPairSum_insert μ A s t ht,Finset.sum_insert ht]
  linarith only [H]

private theorem capUnionRemainder_nonneg (A : ι → Set α) (hM : ∀ i, MeasurableSet (A i))
    (s : Finset ι) : 0 ≤ capUnionRemainder μ A s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [capUnionRemainder,restrictedCapPairSum]
  | insert t s ht ih =>
    rw [capUnionRemainder_insert μ A hM s t ht]
    linarith only [ih,measureReal_biUnion_finset_bound μ (fun i => A t ∩ A i) s]

private theorem finite_union_one_pair_correction (A : ι → Set α)
    (hM : ∀ i, MeasurableSet (A i)) (s : Finset ι)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    μ.real (⋃ k ∈ s, A k) + μ.real (A i ∩ A j) ≤ ∑ k ∈ s, μ.real (A k) := by
  let r := (s.erase i).erase j
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  have hset : insert i (insert j r) = s := by
    rw [show r = _ from rfl,Finset.insert_erase hj',Finset.insert_erase hi]
  have hU : (⋃ k ∈ s, A k) = (A i ∪ A j) ∪ (⋃ k ∈ r, A k) := by
    calc
      _ = ⋃ k ∈ insert i (insert j r), A k := by rw [hset]
      _ = _ := by rw [Finset.set_biUnion_insert,Finset.set_biUnion_insert,Set.union_assoc]
  have hjr : j ∉ r := Finset.notMem_erase _ _
  have hir : i ∉ insert j r := by
    intro H
    rcases Finset.mem_insert.mp H with H | H
    · exact hij H
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp H).2).1 rfl
  have hsum : (∑ k ∈ s, μ.real (A k)) =
      μ.real (A i) + (μ.real (A j) + ∑ k ∈ r, μ.real (A k)) := by
    calc
      _ = ∑ k ∈ insert i (insert j r), μ.real (A k) := by rw [hset]
      _ = _ := by rw [Finset.sum_insert hir,Finset.sum_insert hjr]
  have hrem := finite_measure_union_real μ (A i ∪ A j) (⋃ k ∈ r, A k)
    (Finset.measurableSet_biUnion r (fun k _ => hM k))
  have hpair := finite_measure_union_real μ (A i) (A j) (hM j)
  change μ.real ((A i ∪ A j) ∪ ⋃ k ∈ r, A k) +
    μ.real ((A i ∪ A j) ∩ ⋃ k ∈ r, A k) =
      μ.real (A i ∪ A j) + μ.real (⋃ k ∈ r, A k) at hrem
  change μ.real (A i ∪ A j) + μ.real (A i ∩ A j) =
    μ.real (A i) + μ.real (A j) at hpair
  rw [hU,hsum]
  linarith only [hrem,hpair,measureReal_biUnion_finset_bound μ A r,
    (measureReal_nonneg : 0 ≤ μ.real ((A i ∪ A j) ∩ ⋃ k ∈ r, A k))]

theorem finiteCapIntersection_triple (A : ι → Set α) (t i j : ι) :
    finiteCapIntersection A {t,i,j} = (A t ∩ A i) ∩ (A t ∩ A j) := by
  ext p
  simp only [finiteCapIntersection,Set.mem_iInter,Finset.mem_insert,Finset.mem_singleton,
    Set.mem_inter_iff]
  constructor
  · intro H
    exact ⟨⟨H t (Or.inl rfl),H i (Or.inr (Or.inl rfl))⟩,
      ⟨H t (Or.inl rfl),H j (Or.inr (Or.inr rfl))⟩⟩
  · rintro ⟨⟨ht,hi⟩,⟨_,hj⟩⟩ k (rfl | rfl | rfl)
    · exact ht
    · exact hi
    · exact hj

theorem capUnionRemainder_insert_triangle (A : ι → Set α) (hM : ∀ i, MeasurableSet (A i))
    (s : Finset ι) {t i j : ι} (ht : t ∉ s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    capUnionRemainder μ A s + μ.real (finiteCapIntersection A {t,i,j}) ≤
      capUnionRemainder μ A (insert t s) := by
  rw [finiteCapIntersection_triple,capUnionRemainder_insert μ A hM s t ht]
  linarith only [finite_union_one_pair_correction μ (fun k => A t ∩ A k)
    (fun k => (hM t).inter (hM k)) s hi hj hij]

theorem capUnionRemainder_one_triangle (A : ι → Set α) (hM : ∀ i, MeasurableSet (A i))
    (s T : Finset ι) (hsub : T ⊆ s) (hc : T.card = 3) :
    μ.real (finiteCapIntersection A T) ≤ capUnionRemainder μ A s := by
  obtain ⟨t,i,j,hti,htj,hij,rfl⟩ := Finset.card_eq_three.mp hc
  have ht : t ∈ s := hsub (by simp)
  have hi : i ∈ s.erase t := Finset.mem_erase.mpr ⟨hti.symm,hsub (by simp)⟩
  have hj : j ∈ s.erase t := Finset.mem_erase.mpr ⟨htj.symm,hsub (by simp)⟩
  have H := capUnionRemainder_insert_triangle μ A hM (s.erase t)
    (Finset.notMem_erase _ _) hi hj hij
  rw [Finset.insert_erase ht] at H
  linarith only [H,capUnionRemainder_nonneg μ A hM (s.erase t)]

theorem finite_cap_free_two_triangle_correction {n : ℕ} (A : Fin n → Set α)
    (hM : ∀ i, MeasurableSet (A i)) (S T : Finset (Fin n))
    (hS : S.card = 3) (hT : T.card = 3) (hne : S ≠ T) :
    μ.real (⋃ i, A i)ᶜ ≤ μ.real Set.univ - (∑ i, μ.real (A i)) +
      finiteCapPairSum μ A - μ.real (finiteCapIntersection A S) -
        μ.real (finiteCapIntersection A T) := by
  classical
  have hnsub : ¬ T ⊆ S := fun h => hne ((Finset.eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨t,ht,htS⟩ := Finset.not_subset.mp hnsub
  have hc : (T.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hT]
  obtain ⟨i,j,hij,hpair⟩ := Finset.card_eq_two.mp hc
  have hT' : T = {t,i,j} := by
    rw [← Finset.insert_erase ht,hpair]
  let s := (univ : Finset (Fin n)).erase t
  have hs : S ⊆ s := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨fun he => htS (he ▸ hk),Finset.mem_univ _⟩
  have hi : i ∈ s := by
    have H : i ∈ T.erase t := by rw [hpair]; simp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp H).1,Finset.mem_univ _⟩
  have hj : j ∈ s := by
    have H : j ∈ T.erase t := by rw [hpair]; simp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp H).1,Finset.mem_univ _⟩
  have H := capUnionRemainder_insert_triangle μ A hM s (Finset.notMem_erase _ _) hi hj hij
  rw [show insert t s = (Finset.univ : Finset (Fin n)) from Finset.insert_erase (Finset.mem_univ t),← hT'] at H
  have HS := capUnionRemainder_one_triangle μ A hM s S hs hS
  have htotal : μ.real (finiteCapIntersection A S) + μ.real (finiteCapIntersection A T) ≤
      μ.real (⋃ i, A i) + finiteCapPairSum μ A - (∑ i, μ.real (A i)) := by
    have J := add_le_add_left HS (μ.real (finiteCapIntersection A T))
    exact J.trans (by simpa [capUnionRemainder,restrictedCapPairSum,finiteCapPairSum,Measure.real] using H)
  have hsum := measureReal_inter_add_sdiff (μ := μ) (s := Set.univ) (t := ⋃ i, A i)
    (MeasurableSet.iUnion hM) (measure_ne_top μ _)
  rw [Set.univ_inter,← Set.compl_eq_univ_diff] at hsum
  linarith only [hsum,htotal]

#print axioms finite_cap_free_two_triangle_correction

end
end Erdos1084.PaperBUniform
