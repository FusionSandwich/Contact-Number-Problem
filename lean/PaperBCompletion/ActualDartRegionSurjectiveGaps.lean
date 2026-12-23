import PaperBCompletion.ActualDartRegionSurjectiveChart
import Mathlib.Data.Finset.Max

/-! Exhaustive actual cyclic gaps for every nonincident tangent argument.
No angular-gap coverage premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

theorem rightSurjective_cyclic_gap_exhaustive {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (hN : 0<(orientedIncidentAngleSet u).card)
    (θ : ℝ) (hθ : θ∈Ioc (-Real.pi) Real.pi)
    (hne : ∀i : DartAngleIndex u,θ≠dartAngleIndexValue u i) :
    ∃i : DartAngleIndex u,∃t : ℝ,t∈Ioo (dartAngleIndexValue u i) (dartCyclicSectorEnd u i) ∧
      (t=θ ∨ t=θ+2*Real.pi) := by
  classical
  let L : Finset (DartAngleIndex u) := Finset.univ.filter (fun i=>dartAngleIndexValue u i<θ)
  by_cases hL : L.Nonempty
  · let i := L.max' hL
    have hiL : i∈L := Finset.max'_mem L hL
    have hai : dartAngleIndexValue u i<θ := (Finset.mem_filter.mp hiL).2
    by_cases hs : i.val+1<(orientedIncidentAngleSet u).card
    · have hnval : (dartNextAngleIndex i).val=i.val+1 := by simp only [dartNextAngleIndex,dif_pos hs]
      have hθn : θ<dartAngleIndexValue u (dartNextAngleIndex i) := by
        by_contra hn
        have hal : dartAngleIndexValue u (dartNextAngleIndex i)<θ :=
          lt_of_le_of_ne (le_of_not_gt hn) (hne (dartNextAngleIndex i)).symm
        have hm : dartNextAngleIndex i∈L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hal⟩
        have H : dartNextAngleIndex i≤ i := Finset.le_max' L _ hm
        change (dartNextAngleIndex i).val≤ i.val at H
        rw [hnval] at H
        exact (Nat.not_succ_le_self _) H
      refine ⟨i,θ,⟨hai,?_⟩,Or.inl rfl⟩
      rw [dartCyclicSectorEnd,if_pos hs]
      exact hθn
    · refine ⟨i,θ,⟨hai,?_⟩,Or.inl rfl⟩
      rw [dartCyclicSectorEnd,if_neg hs]
      have H := (dartAngleIndexValue_principal u (dartNextAngleIndex i)).1
      linarith [hθ.2]
  · have hnone (i : DartAngleIndex u) : θ<dartAngleIndexValue u i := by
      have hn : ¬dartAngleIndexValue u i<θ := by
        intro h
        exact hL ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt hn) (hne i)
    let i : DartAngleIndex u := ⟨(orientedIncidentAngleSet u).card-1,
      Nat.sub_lt hN (by norm_num)⟩
    have hlast : i.val+1=(orientedIncidentAngleSet u).card := Nat.sub_add_cancel (Nat.succ_le_of_lt hN)
    have hs : ¬i.val+1<(orientedIncidentAngleSet u).card := by rw [hlast];exact lt_irrefl _
    refine ⟨i,θ+2*Real.pi,⟨?_,?_⟩,Or.inr rfl⟩
    · have H := (dartAngleIndexValue_principal u i).2
      linarith [hθ.1]
    · rw [dartCyclicSectorEnd,if_neg hs]
      linarith [hnone (dartNextAngleIndex i)]

#print axioms rightSurjective_cyclic_gap_exhaustive
end
end Erdos1084.PaperBCompletion
