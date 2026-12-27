import PaperBCompletion.ActualDartRightTransportSuccessor
import PaperBCompletion.ActualRegionHoleAdmissionTrace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-! Actual region frontiers touch the R-covered original drawing. No Jordan,
nonvertex-boundary or supplied facial assignment premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

private theorem surjective_sphere_connected : ConnectedSpace UnitDirections := by
  have hr : (1:Cardinal)<Module.rank ℝ Pt := by
    rw [←Module.finrank_eq_rank]
    norm_num [finrank_euclideanSpace_fin]
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere hr (0:Pt) (by norm_num : (0:ℝ)≤1))

theorem actualRegion_frontier_subset_trace {X : Finset Pt} {o : Pt} (F : ActualComplementaryFace X o) :
    frontier F.val⊆actualSphericalTrace X o := by
  intro p hp
  by_contra ht
  have hc : p∈actualComplement X o := ht
  let G : ActualComplementaryFace X o := ⟨actualComplementaryRegion X o p,⟨p,hc,rfl⟩⟩
  have hpG : p∈G.val := mem_connectedComponentIn hc
  have hd : Disjoint (frontier F.val) G.val := by
    by_cases he : F=G
    · rw [←he]
      exact disjoint_frontier_iff_isOpen.mpr (actualComplementaryFace_isOpen F)
    · exact (actualComplementaryFace_pairwiseDisjoint X o he).frontier_left
        (actualComplementaryFace_isOpen G)
  exact Set.disjoint_left.mp hd hp hpG

theorem actualRegion_proper_of_vertex {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) (u : ContactStarVertex X o) : F.val≠Set.univ := by
  intro he
  have hp : complementaryVertexDirection u∈F.val := by rw [he];trivial
  obtain ⟨p,_,hF⟩ := F.property
  rw [hF] at hp
  have hc := actualComplementaryRegion_subset X o p hp
  apply hc
  exact Or.inl ⟨u,rfl⟩

theorem actualRegion_frontier_nonempty {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) (u : ContactStarVertex X o) : (frontier F.val).Nonempty := by
  letI := surjective_sphere_connected
  exact nonempty_frontier_iff.mpr ⟨actualComplementaryFace_nonempty F,actualRegion_proper_of_vertex F u⟩

/-- Every genuine region meets an explicit open endpoint cap which is small
enough for the radius4/5 gnomonic chart (proved in the chart module). -/
theorem actualRegion_meets_open_vertex_cap {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) (u0 : ContactStarVertex X o) :
    ∃u : ContactStarVertex X o,∃p : UnitDirections,p∈F.val ∧ (4/5:ℝ)<⟪contactStarRay u,(p:Pt)⟫ := by
  obtain ⟨p,hp⟩ := actualRegion_frontier_nonempty F u0
  have ht := actualRegion_frontier_subset_trace F hp
  have hcap := actualSphericalTrace_subset_RCapUnion X o ht
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hcap
  have hγ : (4/5:ℝ)<Real.sqrt (2/3) := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have hn := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith
  have hu' : Real.sqrt (2/3)≤⟪contactStarRay u,(p:Pt)⟫ := by
    change Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay u⟫ at hu
    simpa only [real_inner_comm] using hu
  let U : Set UnitDirections := {q|(4/5:ℝ)<⟪contactStarRay u,(q:Pt)⟫}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hpU : p∈U := lt_of_lt_of_le hγ hu'
  obtain ⟨q,hqU,hqF⟩ := mem_closure_iff.mp (frontier_subset_closure hp) U hU hpU
  exact ⟨u,q,hqF,hqU⟩

#print axioms actualRegion_frontier_subset_trace
#print axioms actualRegion_frontier_nonempty
#print axioms actualRegion_meets_open_vertex_cap
end
end Erdos1084.PaperBCompletion
