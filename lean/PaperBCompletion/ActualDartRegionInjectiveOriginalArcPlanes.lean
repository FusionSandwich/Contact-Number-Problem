import PaperBCompletion.ActualDartRegionInjectiveArcHalfspaces
import PaperBCompletion.ActualDartRegionInjectiveMeshOriginalVertices

/-! Select actual endpoint planes already present in the constructed mesh.
Each true original short arc is exactly one edge equator intersected with
two oriented endpoint halfspaces. No new convenient cutting plane is added.
The two-plane vertex construction proves one endpoint plane separates the
other actual endpoint. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem meshRespects_neg (C : ActualFiniteProperConformingCover) (L : Pt →ₗ[ℝ] ℝ)
    (hL : ActualMeshRespects C L) : ActualMeshRespects C (-L) := by
  intro S hS
  rcases hL S hS with hp|hn
  · right;simpa only [LinearMap.neg_apply,neg_nonpos] using hp
  · left;simpa only [LinearMap.neg_apply,neg_nonneg] using hn

theorem endpointPlane_orient (C : ActualFiniteProperConformingCover) (L : Pt →ₗ[ℝ] ℝ)
    (hL : ActualMeshRespects C L) (u v : Pt) (hu : L u=0) (hv : L v≠0) :
    ∃M : Pt →ₗ[ℝ] ℝ,ActualMeshRespects C M ∧ M u=0 ∧ 0<M v := by
  by_cases hpos : 0<L v
  · exact ⟨L,hL,hu,hpos⟩
  · have hneg : L v<0 := lt_of_le_of_ne (le_of_not_gt hpos) hv
    exact ⟨-L,meshRespects_neg C L hL,by simp [hu],neg_pos.mpr hneg⟩

theorem actualEndpointPlane_exists {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u v : ContactStarVertex X o) (hcLow : -1<⟪contactStarRay u,contactStarRay v⟫)
    (hcUp : ⟪contactStarRay u,contactStarRay v⟫<1) :
    ∃M : Pt →ₗ[ℝ] ℝ,ActualMeshRespects (actualOriginalPlaneMesh (o:=o) hX) M ∧
      M (contactStarRay u)=0 ∧ 0<M (contactStarRay v) := by
  let i1 : InjectivePlaneIndex X o := .inr (.inr (some (.inl u)))
  let i2 : InjectivePlaneIndex X o := .inr (.inl u)
  let L1 := injectiveSignedFunctional hX (fun _=>true) i1
  let L2 := injectiveSignedFunctional hX (fun _=>true) i2
  have hL1u : L1 (contactStarRay u)=0 := (complementaryVertexNormal_spec _).2
  have hL2u : L2 (contactStarRay u)=0 := by
    change ⟪injectiveSecondVertexNormal u,contactStarRay u⟫=0
    rw [real_inner_comm]
    exact (injectiveSecondVertexNormal_spec u).2.1
  have hsep : L1 (contactStarRay v)≠0 ∨ L2 (contactStarRay v)≠0 := by
    by_contra hn
    push_neg at hn
    let p : UnitDirections := ⟨contactStarRay v,by
      simpa only [Metric.mem_sphere,dist_zero_right] using contactStarRay_norm v⟩
    rcases injective_original_vertex_plane_intersection u p hn.1 hn.2 with he|he
    · change contactStarRay v=contactStarRay u at he
      rw [he,real_inner_self_eq_norm_sq,contactStarRay_norm] at hcUp
      norm_num at hcUp
    · change contactStarRay v=-(contactStarRay u) at he
      rw [he,inner_neg_right,real_inner_self_eq_norm_sq,contactStarRay_norm] at hcLow
      norm_num at hcLow
  rcases hsep with h1|h2
  · exact endpointPlane_orient _ L1 (actualOriginalPlaneMesh_respects hX i1)
      (contactStarRay u) (contactStarRay v) hL1u h1
  · exact endpointPlane_orient _ L2 (actualOriginalPlaneMesh_respects hX i2)
      (contactStarRay u) (contactStarRay v) hL2u h2

theorem actualOriginalArc_three_planes {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    ∃E M N : Pt →ₗ[ℝ] ℝ,
      ActualMeshRespects (actualOriginalPlaneMesh (o:=o) hX) E ∧
      ActualMeshRespects (actualOriginalPlaneMesh (o:=o) hX) M ∧
      ActualMeshRespects (actualOriginalPlaneMesh (o:=o) hX) N ∧
      ∀p : UnitDirections,(p:Pt)∈minorArc (contactStarRay d.fst) (contactStarRay d.snd) ↔
        E (p:Pt)=0 ∧ 0≤M (p:Pt) ∧ 0≤N (p:Pt) := by
  have hcLow : -1<⟪contactStarRay d.fst,contactStarRay d.snd⟫ := by
    have H := d.adj.2.le
    linarith
  have hcUp : ⟪contactStarRay d.fst,contactStarRay d.snd⟫<1 := by
    have H := contactStarRay_inner_le_half hX d.fst d.snd d.adj.1
    linarith
  obtain ⟨M,hM,hMu,hMv⟩ := actualEndpointPlane_exists hX d.fst d.snd hcLow hcUp
  obtain ⟨N,hN,hNv,hNu⟩ := actualEndpointPlane_exists hX d.snd d.fst
    (by simpa only [real_inner_comm] using hcLow) (by simpa only [real_inner_comm] using hcUp)
  let n := complementaryEdgeNormal hX d
  let ie : InjectivePlaneIndex X o := .inr (.inr (some (.inr d)))
  let E := injectiveSignedFunctional hX (fun _=>true) ie
  have hn : n≠0 := (complementaryEdgeNormal_spec hX d).1
  have hnu : ⟪n,contactStarRay d.fst⟫=0 := by
    have hm : complementaryVertexDirection d.fst∈sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
      exact ⟨1,0,by norm_num,le_rfl,by norm_num,by
        simp only [one_smul,zero_smul,add_zero]
        exact (properSplit_rayPoint_unit _ (contactStarRay_norm _)).symm⟩
    exact (complementaryEdgeNormal_spec hX d).2 hm
  have hnv : ⟪n,contactStarRay d.snd⟫=0 := by
    have hm : complementaryVertexDirection d.snd∈sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
      exact ⟨0,1,le_rfl,by norm_num,by norm_num,by
        simp only [one_smul,zero_smul,zero_add]
        exact (properSplit_rayPoint_unit _ (contactStarRay_norm _)).symm⟩
    exact (complementaryEdgeNormal_spec hX d).2 hm
  have hcsq : ⟪contactStarRay d.fst,contactStarRay d.snd⟫^2<1 := by
    have H1 := d.adj.2.le
    have H2 := contactStarRay_inner_le_half hX d.fst d.snd d.adj.1
    nlinarith
  refine ⟨E,M,N,actualOriginalPlaneMesh_respects hX ie,hM,hN,?_⟩
  intro p
  exact arcPair_halfspaces _ _ n (contactStarRay_norm _) (contactStarRay_norm _)
    hcsq hn hnu hnv M N hMu hMv hNv hNu p

#print axioms actualEndpointPlane_exists
#print axioms actualOriginalArc_three_planes
end
end Erdos1084.PaperBCompletion
