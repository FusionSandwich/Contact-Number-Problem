import PaperBCompletion.ActualComplementaryFiniteChambers

/-! Actual normals for every original vertex and every original short edge.
A fixed additional plane keeps the chamber family nonempty-indexed even when
there are no contacts. No vertex, including an isolated one, is omitted. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

private theorem complementary_basis_ne_zero : (EuclideanSpace.single 0 (1:ℝ):Pt)≠0 := by
  intro h
  have H := congrArg (fun q:Pt=>q 0) h
  norm_num [PiLp.single_apply] at H

/-- A genuine nonzero perpendicular vector, constructed from coordinates. -/
theorem complementary_exists_vertex_normal (p : Pt) : ∃n : Pt,n≠0 ∧ ⟪n,p⟫=0 := by
  classical
  by_cases h : p 0=0
  · refine ⟨EuclideanSpace.single 0 1,complementary_basis_ne_zero,?_⟩
    simpa [EuclideanSpace.inner_single_left] using h
  · let n : Pt := (p 1) • EuclideanSpace.single 0 1-(p 0) • EuclideanSpace.single 1 1
    have hnp : ⟪n,p⟫=0 := by
      simp only [n,inner_sub_left,real_inner_smul_left,EuclideanSpace.inner_single_left,one_mul]
      ring
    have hn : n≠0 := by
      intro he
      have H := congrArg (fun q:Pt=>⟪q,EuclideanSpace.single 1 1⟫) he
      simp [n,inner_sub_left,real_inner_smul_left,EuclideanSpace.inner_single_left,
        PiLp.single_apply] at H
      exact h H
    exact ⟨n,hn,hnp⟩

def complementaryVertexNormal (p : Pt) : Pt := (complementary_exists_vertex_normal p).choose

theorem complementaryVertexNormal_spec (p : Pt) :
    complementaryVertexNormal p≠0 ∧ ⟪complementaryVertexNormal p,p⟫=0 :=
  (complementary_exists_vertex_normal p).choose_spec

def complementaryEdgeNormal {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : Pt :=
  (actual_short_arc_equator _ _ (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le
    (contactStarRay_inner_le_half hX _ _ d.adj.1)).choose

theorem complementaryEdgeNormal_spec {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : complementaryEdgeNormal hX d≠0 ∧
      sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) ⊆
        {p:UnitDirections|⟪complementaryEdgeNormal hX d,(p:Pt)⟫=0} := by
  have H := (actual_short_arc_equator _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd)
    d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1)).choose_spec
  refine ⟨H.1,?_⟩
  intro p hp
  have hh := H.2 hp
  change ⟪(p:Pt),complementaryEdgeNormal hX d⟫=0 at hh
  rwa [real_inner_comm] at hh

abbrev ActualComplementaryPlaneIndex (X : Finset Pt) (o : Pt) :=
  Option (ContactStarVertex X o ⊕ ActualStarDart X o)

instance actualComplementaryPlaneIndex_finite (X : Finset Pt) (o : Pt) :
    Finite (ActualComplementaryPlaneIndex X o) := by
  classical
  infer_instance

def actualComplementaryPlaneNormal {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    ActualComplementaryPlaneIndex X o→Pt
  | none=>EuclideanSpace.single 0 1
  | some (.inl u)=>complementaryVertexNormal (contactStarRay u)
  | some (.inr d)=>complementaryEdgeNormal hX d

theorem actualComplementaryPlaneNormal_ne_zero {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i : ActualComplementaryPlaneIndex X o) : actualComplementaryPlaneNormal hX i≠0 := by
  rcases i with _|u|d
  · exact complementary_basis_ne_zero
  · exact (complementaryVertexNormal_spec _).1
  · exact (complementaryEdgeNormal_spec hX d).1

theorem actualSphericalTrace_subset_plane_union {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    actualSphericalTrace X o ⊆ ⋃i : ActualComplementaryPlaneIndex X o,
      {p:UnitDirections|⟪actualComplementaryPlaneNormal hX i,(p:Pt)⟫=0} := by
  intro p hp
  rcases hp with hv|he
  · obtain ⟨u,rfl⟩ := hv
    exact Set.mem_iUnion.mpr ⟨some (.inl u),(complementaryVertexNormal_spec _).2⟩
  · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp he
    exact Set.mem_iUnion.mpr ⟨some (.inr d),(complementaryEdgeNormal_spec hX d).2 hd⟩

theorem actualStrictChamber_subset_complement {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : ActualComplementaryPlaneIndex X o→Bool) :
    complementaryStrictChamber (actualComplementaryPlaneNormal hX) σ ⊆ actualComplement X o := by
  intro p hp ht
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (actualSphericalTrace_subset_plane_union hX ht)
  have H := hp i
  change ⟪actualComplementaryPlaneNormal hX i,(p:Pt)⟫=0 at hi
  change 0<⟪complementarySignedNormal (actualComplementaryPlaneNormal hX) σ i,(p:Pt)⟫ at H
  cases hs : σ i <;> simp [complementarySignedNormal,hs,hi] at H

#print axioms complementary_exists_vertex_normal
#print axioms actualSphericalTrace_subset_plane_union
#print axioms actualStrictChamber_subset_complement
end
end Erdos1084.PaperBCompletion
