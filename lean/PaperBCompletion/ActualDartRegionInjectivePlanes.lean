import PaperBCompletion.ActualDartRegionSurjectiveConnected

/-! ACTUAL refinement planes: retain every original plane, add all coordinate
planes, and add a second transverse plane through every original vertex.
No refinement, triangulation or Euler data is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

abbrev InjectivePlaneIndex (X : Finset Pt) (o : Pt) :=
  Fin 3 ⊕ (ContactStarVertex X o ⊕ ActualComplementaryPlaneIndex X o)

instance injectivePlaneIndex_finite (X : Finset Pt) (o : Pt) : Finite (InjectivePlaneIndex X o) := by
  classical
  infer_instance

def injectiveSecondVertexNormal {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) : Pt :=
  rightTransportCross (contactStarRay u) (complementaryVertexNormal (contactStarRay u))

theorem injectiveSecondVertexNormal_spec {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    injectiveSecondVertexNormal u≠0 ∧ ⟪contactStarRay u,injectiveSecondVertexNormal u⟫=0 ∧
      ⟪complementaryVertexNormal (contactStarRay u),injectiveSecondVertexNormal u⟫=0 := by
  have H := rightTransportCross_norm_sq (contactStarRay u) (complementaryVertexNormal (contactStarRay u))
  have hn := complementaryVertexNormal_spec (contactStarRay u)
  have ho : ⟪contactStarRay u,complementaryVertexNormal (contactStarRay u)⟫=0 := by
    rw [real_inner_comm]
    exact hn.2
  rw [contactStarRay_norm,ho] at H
  refine ⟨?_,rightTransportCross_orthogonal_left _ _,rightTransportCross_orthogonal_right _ _⟩
  intro he
  change rightTransportCross (contactStarRay u) (complementaryVertexNormal (contactStarRay u))=0 at he
  rw [he,norm_zero] at H
  have hp := norm_pos_iff.mpr hn.1
  nlinarith

def injectivePlaneNormal {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) : InjectivePlaneIndex X o→Pt
  | .inl i=>EuclideanSpace.single i 1
  | .inr (.inl u)=>injectiveSecondVertexNormal u
  | .inr (.inr i)=>actualComplementaryPlaneNormal hX i

theorem injectivePlaneNormal_ne_zero {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i : InjectivePlaneIndex X o) : injectivePlaneNormal hX i≠0 := by
  rcases i with i|u|i
  · intro he
    have H := congrArg (fun q:Pt=>q i) he
    simp [injectivePlaneNormal,PiLp.single_apply] at H
  · exact (injectiveSecondVertexNormal_spec u).1
  · exact actualComplementaryPlaneNormal_ne_zero hX i

theorem actualTrace_subset_injectivePlaneUnion {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    actualSphericalTrace X o⊆⋃i : InjectivePlaneIndex X o,
      {p:UnitDirections|⟪injectivePlaneNormal hX i,(p:Pt)⟫=0} := by
  intro p hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (actualSphericalTrace_subset_plane_union hX hp)
  exact Set.mem_iUnion.mpr ⟨.inr (.inr i),hi⟩

def injectiveClosedCone {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : Set Pt :=
  {q|∀i,0≤⟪complementarySignedNormal (injectivePlaneNormal hX) σ i,q⟫}

def injectiveOctantSign {X : Finset Pt} {o : Pt} (σ : InjectivePlaneIndex X o→Bool) (i : Fin 3) : ℝ :=
  if σ (.inl i) then 1 else -1

def injectiveOctantAxis {X : Finset Pt} {o : Pt} (σ : InjectivePlaneIndex X o→Bool) : Pt :=
  quadCoord (injectiveOctantSign σ 0) (injectiveOctantSign σ 1) (injectiveOctantSign σ 2)

theorem injectiveClosedCone_abs_coordinate {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (q : Pt) (hq : q∈injectiveClosedCone hX σ) (i : Fin 3) :
    injectiveOctantSign σ i*q i=|q i| := by
  have H := hq (.inl i)
  cases hs : σ (.inl i)
  · have hn : q i≤0 := by
      simpa [injectivePlaneNormal,complementarySignedNormal,hs,EuclideanSpace.inner_single_left] using H
    simp [injectiveOctantSign,hs,abs_of_nonpos hn]
  · have hn : 0≤q i := by
      simpa [injectivePlaneNormal,complementarySignedNormal,hs,EuclideanSpace.inner_single_left] using H
    simp [injectiveOctantSign,hs,abs_of_nonneg hn]

theorem injectiveClosedCone_height_abs {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (q : Pt) (hq : q∈injectiveClosedCone hX σ) :
    ⟪injectiveOctantAxis σ,q⟫=|q 0|+|q 1|+|q 2| := by
  have H : ⟪injectiveOctantAxis σ,q⟫=
      injectiveOctantSign σ 0*q 0+injectiveOctantSign σ 1*q 1+injectiveOctantSign σ 2*q 2 := by
    rw [rightTransport_inner_coords]
    simp [injectiveOctantAxis,quadCoord,PiLp.single_apply]
  rw [H,injectiveClosedCone_abs_coordinate hX σ q hq 0,
    injectiveClosedCone_abs_coordinate hX σ q hq 1,injectiveClosedCone_abs_coordinate hX σ q hq 2]

#print axioms actualTrace_subset_injectivePlaneUnion
#print axioms injectiveClosedCone_height_abs
end
end Erdos1084.PaperBCompletion
