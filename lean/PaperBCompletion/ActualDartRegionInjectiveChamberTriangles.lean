import PaperBCompletion.ActualDartRegionInjectiveInitialPartition
import PaperBCompletion.ActualConeClipEmitter

/-! Constructed finite actual three-cone COVER of each original closed plane
chamber by iteration of all its actual signed halfspace cuts. Zero/lower-
dimensional outputs are retained. This is not asserted a conforming mesh. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def injectivePlaneOrder (X : Finset Pt) (o : Pt) : List (InjectivePlaneIndex X o) := by
  classical
  letI : Fintype (InjectivePlaneIndex X o) := Fintype.ofFinite _
  exact Finset.univ.toList

theorem injectivePlaneOrder_mem (X : Finset Pt) (o : Pt) (i : InjectivePlaneIndex X o) :
    i∈injectivePlaneOrder X o := by
  classical
  simp [injectivePlaneOrder]

def injectiveSignedFunctional {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (i : InjectivePlaneIndex X o) : Pt→ₗ[ℝ] ℝ where
  toFun q := ⟪complementarySignedNormal (injectivePlaneNormal hX) σ i,q⟫
  map_add' := by intro p q;exact inner_add_right _ _ _
  map_smul' := by intro a q;simp only [real_inner_smul_right,RingHom.id_apply,smul_eq_mul]

def injectiveClipMany : List (Pt→ₗ[ℝ] ℝ)→List (Pt×Pt×Pt)→List (Pt×Pt×Pt)
  | [],ts=>ts
  | L::Ls,ts=>injectiveClipMany Ls (coneClipEmitList L ts)

theorem injectiveClipMany_mem (Ls : List (Pt→ₗ[ℝ] ℝ)) (ts : List (Pt×Pt×Pt)) (p : Pt) :
    p∈actualTriangleConeEmittedUnion (injectiveClipMany Ls ts) ↔
      p∈actualTriangleConeEmittedUnion ts ∧ ∀L∈Ls,0≤L p := by
  induction Ls generalizing ts with
  | nil=>simp [injectiveClipMany]
  | cons L Ls ih=>
    rw [injectiveClipMany,ih,actualTriangleCone_clip_list]
    constructor
    · rintro ⟨⟨hp,hL⟩,hall⟩
      refine ⟨hp,?_⟩
      intro M hM
      rcases List.mem_cons.mp hM with rfl|hM
      · exact hL
      · exact hall M hM
    · rintro ⟨hp,hall⟩
      exact ⟨⟨hp,hall L (by simp)⟩,fun M hM=>hall M (List.mem_cons_of_mem _ hM)⟩

def injectiveChamberTriangleList {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : List (Pt×Pt×Pt) :=
  let τ : Fin 3→Bool := fun i=>σ (.inl i)
  injectiveClipMany ((injectivePlaneOrder X o).map (injectiveSignedFunctional hX σ))
    [(injectiveInitialVertex τ 0,injectiveInitialVertex τ 1,injectiveInitialVertex τ 2)]

private theorem injectiveClosedCone_in_initial {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p : Pt) (hp : p∈injectiveClosedCone hX σ) :
    p∈triangleRayCone (injectiveInitialVertex (fun i=>σ (.inl i)) 0)
      (injectiveInitialVertex (fun i=>σ (.inl i)) 1) (injectiveInitialVertex (fun i=>σ (.inl i)) 2) := by
  apply (injectiveInitialCone_iff _ _).mpr
  intro i
  have H := hp (.inl i)
  cases hs : σ (.inl i) <;>
    simpa [injectiveInitialSign,injectivePlaneNormal,complementarySignedNormal,hs,EuclideanSpace.inner_single_left] using H

/-- Every closed cell's finite actual cone cover is CONSTRUCTED from original
plane data, with all original contacts retained. No mesh certificate premise. -/
theorem injectiveChamberTriangleList_cover {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) :
    actualTriangleConeEmittedUnion (injectiveChamberTriangleList hX σ)=injectiveClosedCone hX σ := by
  ext p
  unfold injectiveChamberTriangleList
  rw [injectiveClipMany_mem]
  simp only [actualTriangleConeEmittedUnion,union_empty,mem_inter_iff]
  constructor
  · rintro ⟨_,hall⟩ i
    exact hall (injectiveSignedFunctional hX σ i)
      (List.mem_map.mpr ⟨i,injectivePlaneOrder_mem X o i,rfl⟩)
  · intro hp
    refine ⟨injectiveClosedCone_in_initial hX σ p hp,?_⟩
    intro L hL
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hL
    exact hp i

theorem injectiveChamberTriangle_member_subset {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (t : Pt×Pt×Pt) (ht : t∈injectiveChamberTriangleList hX σ) :
    triangleRayCone t.1 t.2.1 t.2.2⊆injectiveClosedCone hX σ := by
  intro p hp
  have H : p∈actualTriangleConeEmittedUnion (injectiveChamberTriangleList hX σ) := by
    rw [actualTriangleConeEmittedUnion_eq_generic,coneClipEmittedUnion_mem]
    exact ⟨t,ht,hp⟩
  rwa [injectiveChamberTriangleList_cover] at H

#print axioms injectiveChamberTriangleList_cover
#print axioms injectiveChamberTriangle_member_subset
end
end Erdos1084.PaperBCompletion
