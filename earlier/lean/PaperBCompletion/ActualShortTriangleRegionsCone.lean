import PaperBCompletion.ActualShortTriangleRegionsCoordinates
import PaperBCompletion.ActualLensRegionAssignmentCone

/-! Intrinsic positive-ray interior, actual convex normalization and boundary.
The coordinates are constructed from the original three-cycle. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem shortTriangleCoord_combination {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (A B C : ℝ) :
    shortTriangleCoord hX t (A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c)=![A,B,C] := by
  ext i
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  have h0 := shortTriangleCoord_vertex hX t 0 i
  have h1 := shortTriangleCoord_vertex hX t 1 i
  have h2 := shortTriangleCoord_vertex hX t 2 i
  change shortTriangleCoord hX t (contactStarRay t.a) i=_ at h0
  change shortTriangleCoord hX t (contactStarRay t.b) i=_ at h1
  change shortTriangleCoord hX t (contactStarRay t.c) i=_ at h2
  change A*shortTriangleCoord hX t (contactStarRay t.a) i+B*shortTriangleCoord hX t (contactStarRay t.b) i+
    C*shortTriangleCoord hX t (contactStarRay t.c) i=_
  rw [h0,h1,h2]
  fin_cases i <;> norm_num [Fin.ext_iff]

theorem shortTriangleCoord_reconstruct_three {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (p : Pt) :
    p=shortTriangleCoord hX t p 0 • contactStarRay t.a+
      shortTriangleCoord hX t p 1 • contactStarRay t.b+
      shortTriangleCoord hX t p 2 • contactStarRay t.c := by
  have H := (shortTriangleCoord_reconstruct hX t p).symm
  simpa [Fin.sum_univ_succ,shortTriangleVertex,add_assoc] using H

theorem actualShortTriangleInterior_iff {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (p : UnitDirections) :
    p∈actualShortTriangleInterior hX t ↔ ∃A B C : ℝ,0<A ∧ 0<B ∧ 0<C ∧
      (p:Pt)=A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c := by
  constructor
  · intro hp
    exact ⟨_,_,_,hp 0,hp 1,hp 2,shortTriangleCoord_reconstruct_three hX t (p:Pt)⟩
  · rintro ⟨A,B,C,hA,hB,hC,he⟩
    change ∀i,0<shortTriangleCoord hX t (p:Pt) i
    rw [he,shortTriangleCoord_combination]
    intro i
    fin_cases i <;> assumption

theorem actualShortTriangleClosed_eq {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleClosed hX t=sphericalMinorTriangle
      (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c) := by
  ext p
  constructor
  · intro hp
    exact ⟨_,_,_,hp 0,hp 1,hp 2,shortTriangleCoord_reconstruct_three hX t (p:Pt)⟩
  · rintro ⟨A,B,C,hA,hB,hC,he⟩
    change ∀i,0≤shortTriangleCoord hX t (p:Pt) i
    rw [he,shortTriangleCoord_combination]
    intro i
    fin_cases i <;> assumption

def shortTriangleStrictCone {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : Set Pt :=
  {p|∀i,0<shortTriangleCoord hX t p i}

theorem shortTriangleStrictCone_convex {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    Convex ℝ (shortTriangleStrictCone hX t) := by
  intro x hx y hy a b ha hb hab i
  change 0<shortTriangleCoord hX t (a • x+b • y) i
  rw [map_add,map_smul,map_smul]
  change 0<a*shortTriangleCoord hX t x i+b*shortTriangleCoord hX t y i
  rcases ha.eq_or_lt with rfl|ha
  · have hb1 : b=1 := by linarith
    simpa only [zero_mul,zero_add,hb1,one_mul] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb (hy i).le)

theorem shortTriangleStrictCone_norm_pos {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (q : shortTriangleStrictCone hX t) :
    0<‖(q:Pt)‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have H := q.property 0
  rw [hz,map_zero] at H
  exact lt_irrefl _ H

def shortTriangleProjection {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (q : shortTriangleStrictCone hX t) : UnitDirections :=
  ⟨rayPoint (q:Pt),by simpa only [Metric.mem_sphere,dist_zero_right] using
    (rayPoint_norm_one _ (shortTriangleStrictCone_norm_pos hX t q))⟩

theorem shortTriangleProjection_continuous {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : Continuous (shortTriangleProjection hX t) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ (fun q=>(shortTriangleStrictCone_norm_pos hX t q).ne')).smul
    continuous_subtype_val

theorem shortTriangleProjection_range {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    Set.range (shortTriangleProjection hX t)=actualShortTriangleInterior hX t := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩ i
    change 0<shortTriangleCoord hX t (‖(q:Pt)‖⁻¹ • (q:Pt)) i
    rw [map_smul]
    exact mul_pos (inv_pos.mpr (shortTriangleStrictCone_norm_pos hX t q)) (q.property i)
  · intro hp
    refine ⟨⟨(p:Pt),hp⟩,?_⟩
    apply Subtype.ext
    have hn : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    simp only [shortTriangleProjection,rayPoint,hn,inv_one,one_smul]

theorem actualShortTriangleInterior_isPreconnected {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    IsPreconnected (actualShortTriangleInterior hX t) := by
  letI : PreconnectedSpace (shortTriangleStrictCone hX t) :=
    isPreconnected_iff_preconnectedSpace.mp (shortTriangleStrictCone_convex hX t).isPreconnected
  rw [←shortTriangleProjection_range hX t]
  exact isPreconnected_range (shortTriangleProjection_continuous hX t)

theorem actualShortTriangleInterior_nonempty {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    (actualShortTriangleInterior hX t).Nonempty := by
  have hq : contactStarRay t.a+contactStarRay t.b+contactStarRay t.c∈shortTriangleStrictCone hX t := by
    have H := shortTriangleCoord_combination hX t 1 1 1
    simp only [one_smul] at H
    intro i
    rw [H]
    fin_cases i <;> norm_num [Fin.ext_iff]
  exact ⟨shortTriangleProjection hX t ⟨_,hq⟩,
    (shortTriangleProjection_range hX t).subset ⟨_,rfl⟩⟩

#print axioms actualShortTriangleInterior_iff
#print axioms actualShortTriangleClosed_eq
#print axioms actualShortTriangleInterior_isPreconnected
#print axioms actualShortTriangleInterior_nonempty
end
end Erdos1084.PaperBCompletion
