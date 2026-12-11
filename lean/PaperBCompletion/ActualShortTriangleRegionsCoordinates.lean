import PaperBCompletion.SphericalTriangleMeasureActual
import PaperBCompletion.ActualShortGraph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual short three-cycle coordinates, constructed from its genuine Gram
bounds. No independence, registration or facial premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

structure ActualShortTriangle (X : Finset Pt) (o : Pt) where
  a : ContactStarVertex X o
  b : ContactStarVertex X o
  c : ContactStarVertex X o
  ab : (contactShortGraph X o).Adj a b
  ac : (contactShortGraph X o).Adj a c
  bc : (contactShortGraph X o).Adj b c

def shortTriangleVertex {X : Finset Pt} {o : Pt} (t : ActualShortTriangle X o) : Fin 3 → Pt :=
  ![contactStarRay t.a,contactStarRay t.b,contactStarRay t.c]

private theorem shortTriangle_canonical_independent (x y z : ℝ)
    (hz0 : -1<z) (hz1 : z<1) (hG : 0<quadGram x y z) :
    LinearIndependent ℝ ![quadCoord 1 0 0,quadDiagonal z,quadTip x y 1 z] := by
  have h1 := triangleConeNormal1_basis x y z hz0 hz1
  have h2 := triangleConeNormal2_basis x y z hz0 hz1
  have h3 := triangleConeNormal3_basis x y z
  have hd := quadDen_pos z hz0 hz1
  have hr := Real.sqrt_pos.mpr hG
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  rw [Fin.sum_univ_three] at hf
  change f 0 • quadCoord 1 0 0+f 1 • quadDiagonal z+f 2 • quadTip x y 1 z=0 at hf
  have hA := congrArg (fun p : Pt=>⟪triangleConeNormal1 x y z,p⟫) hf
  have hB := congrArg (fun p : Pt=>⟪triangleConeNormal2 x y z,p⟫) hf
  have hC := congrArg (fun p : Pt=>⟪triangleConeNormal3,p⟫) hf
  simp only [Fin.sum_univ_three,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one,Finset.sum_empty,add_zero,inner_add_right,real_inner_smul_right,
    h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2,h3.1,h3.2.1,h3.2.2,
    mul_zero,zero_add,add_zero,inner_zero_right] at hA hB hC
  have hAz : f 0=0 := (mul_eq_zero.mp hA).resolve_right (mul_ne_zero hd.ne' hr.ne')
  have hBz : f 1=0 := (mul_eq_zero.mp hB).resolve_right (mul_ne_zero hd.ne' hr.ne')
  have hCz : f 2=0 := (mul_eq_zero.mp hC).resolve_right (div_ne_zero hr.ne' hd.ne')
  fin_cases i <;> assumption

theorem actual_short_triangle_independent {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    LinearIndependent ℝ (shortTriangleVertex t) := by
  let a := contactStarRay t.a
  let b := contactStarRay t.b
  let c := contactStarRay t.c
  have hab0 := t.ab.2.le
  have hab1 := contactStarRay_inner_le_half hX t.a t.b t.ab.1
  have hac0 := t.ac.2.le
  have hac1 := contactStarRay_inner_le_half hX t.a t.c t.ac.1
  have hbc0 := t.bc.2.le
  have hbc1 := contactStarRay_inner_le_half hX t.b t.c t.bc.1
  obtain ⟨e,he0,he1,he2⟩ := exists_actual_triangle_registration a b c
    (contactStarRay_norm t.a) (contactStarRay_norm t.b) (contactStarRay_norm t.c)
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ (by change (-1:ℝ)<⟪contactStarRay t.a,contactStarRay t.b⟫;linarith only [hab0])
    (by change ⟪contactStarRay t.a,contactStarRay t.b⟫<(1:ℝ);linarith only [hab1]) rfl rfl rfl
  have hG : 0<quadGram ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ := by
    have H := triangle_cube_gram_lower ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ hac0 hac1 hbc0 hbc1 hab0 hab1
    linarith only [H]
  have H := (shortTriangle_canonical_independent ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫
    (by change (-1:ℝ)<⟪contactStarRay t.a,contactStarRay t.b⟫;linarith only [hab0]) (by change ⟪contactStarRay t.a,contactStarRay t.b⟫<(1:ℝ);linarith only [hab1]) hG).map'
      e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have he : (e.toLinearMap ∘ ![quadCoord 1 0 0,quadDiagonal ⟪a,b⟫,quadTip ⟪a,c⟫ ⟪b,c⟫ 1 ⟪a,b⟫])=shortTriangleVertex t := by
    funext i
    fin_cases i
    · exact he0
    · exact he1
    · exact he2
  rwa [he] at H

noncomputable def shortTriangleBasis {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : Module.Basis (Fin 3) ℝ Pt :=
  basisOfLinearIndependentOfCardEqFinrank (actual_short_triangle_independent hX t) (by simp [Pt])

theorem shortTriangleBasis_vertex {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : Fin 3) :
    shortTriangleBasis hX t i=shortTriangleVertex t i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

noncomputable def shortTriangleCoord {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : Pt ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  (shortTriangleBasis hX t).equivFun

theorem shortTriangleCoord_continuous {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : Continuous (shortTriangleCoord hX t) :=
  (shortTriangleCoord hX t).toContinuousLinearEquiv.continuous

theorem shortTriangleCoord_vertex {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i j : Fin 3) :
    shortTriangleCoord hX t (shortTriangleVertex t i) j=if i=j then 1 else 0 := by
  rw [←shortTriangleBasis_vertex hX t i]
  exact (shortTriangleBasis hX t).equivFun_self i j

theorem shortTriangleCoord_reconstruct {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (p : Pt) :
    (∑i : Fin 3,shortTriangleCoord hX t p i • shortTriangleVertex t i)=p := by
  simp_rw [←shortTriangleBasis_vertex hX t]
  exact (shortTriangleBasis hX t).sum_equivFun p

def actualShortTriangleInterior {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : Set UnitDirections :=
  {p|∀i,0<shortTriangleCoord hX t (p:Pt) i}

def actualShortTriangleClosed {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : Set UnitDirections :=
  {p|∀i,0≤shortTriangleCoord hX t (p:Pt) i}

theorem actualShortTriangleInterior_isOpen {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : IsOpen (actualShortTriangleInterior hX t) := by
  have he : actualShortTriangleInterior hX t=(⋂i : Fin 3,{p : UnitDirections|0<shortTriangleCoord hX t (p:Pt) i}) := by ext p;simp [actualShortTriangleInterior]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const ((continuous_apply i).comp
    ((shortTriangleCoord_continuous hX t).comp continuous_subtype_val))

theorem actualShortTriangleClosed_isClosed {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : IsClosed (actualShortTriangleClosed hX t) := by
  have he : actualShortTriangleClosed hX t=(⋂i : Fin 3,{p : UnitDirections|0≤shortTriangleCoord hX t (p:Pt) i}) := by ext p;simp [actualShortTriangleClosed]
  rw [he]
  apply isClosed_iInter
  intro i
  exact isClosed_le continuous_const ((continuous_apply i).comp
    ((shortTriangleCoord_continuous hX t).comp continuous_subtype_val))

#print axioms actual_short_triangle_independent
#print axioms shortTriangleCoord_reconstruct
#print axioms actualShortTriangleInterior_isOpen
end
end Erdos1084.PaperBCompletion
