import PaperBCompletion.ActualGlobalHoleAdmission
import PaperBCompletion.ActualComplementaryFinite

/-! The complete actual trace is R-covered, including isolated vertices. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem actualSphericalTrace_subset_RCapUnion (X : Finset Pt) (o : Pt) :
    actualSphericalTrace X o⊆actualRCapUnion X o := by
  intro p hp
  rcases hp with hp|hp
  · obtain ⟨u,rfl⟩ := hp
    apply Set.mem_iUnion.mpr
    refine ⟨u,?_⟩
    change Real.sqrt (2/3)≤⟪contactStarRay u,contactStarRay u⟫
    rw [real_inner_self_eq_norm_sq,contactStarRay_norm]
    have hg := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2/3)
    have hn := Real.sqrt_nonneg (2/3 : ℝ)
    nlinarith
  · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hp
    have H := actual_short_edge_R_coverage d.fst d.snd d.adj (p:Pt) hd
    rcases H with H|H
    · exact Set.mem_iUnion.mpr ⟨d.fst,by show _ ≤ ⟪(p:Pt),_⟫; rw [real_inner_comm]; exact H⟩
    · exact Set.mem_iUnion.mpr ⟨d.snd,by show _ ≤ ⟪(p:Pt),_⟫; rw [real_inner_comm]; exact H⟩

theorem actual_Rfree_subset_complement (X : Finset Pt) (o : Pt) :
    actualRFree X o⊆actualComplement X o := by
  intro p hp ht
  exact hp (actualSphericalTrace_subset_RCapUnion X o ht)

#print axioms actualSphericalTrace_subset_RCapUnion
#print axioms actual_Rfree_subset_complement
end
end Erdos1084.PaperBCompletion
