import PaperBCompletion.ActualProperConeSplitConformingCore
import PaperBCompletion.ActualProperTriangleMeasure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual supporting coordinates for literal common faces. This does not
assume a mesh, an angle closure, or a cap-area formula. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def finiteMeshTripleVertices (t : Pt×Pt×Pt) : Set Pt := {t.1,t.2.1,t.2.2}

theorem finiteMesh_commonFace_missing_coordinate (a b c d e f : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) (k : Fin 3)
    (hm : ![a,b,c] k∉({d,e,f}:Set Pt)) :
    ∃L : Pt →ₗ[ℝ] ℝ,L (![a,b,c] k)=1 ∧
      ∀p∈coneCommonFace a b c d e f,L p=0 := by
  obtain ⟨L,hL⟩ := faceSupport_coordinate ![a,b,c] h k
  have hs (j : Fin 3) : L (if ![a,b,c] j∈({d,e,f}:Set Pt) then ![a,b,c] j else 0)=0 := by
    split_ifs with hj
    · rw [hL,if_neg (by intro he;subst j;exact hm hj)]
    · exact map_zero L
  refine ⟨L,by simpa using hL k,?_⟩
  rintro p ⟨A,B,C,hA,hB,hC,hp⟩
  rw [hp,map_add,map_add,_root_.map_smul,_root_.map_smul,_root_.map_smul]
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  change L (if a∈({d,e,f}:Set Pt) then a else 0)=0 at h0
  change L (if b∈({d,e,f}:Set Pt) then b else 0)=0 at h1
  change L (if c∈({d,e,f}:Set Pt) then c else 0)=0 at h2
  have e : A • L (if a∈({d,e,f}:Set Pt) then a else 0)+B • L (if b∈({d,e,f}:Set Pt) then b else 0)+
      C • L (if c∈({d,e,f}:Set Pt) then c else 0)=0 := by
    rw [h0,h1,h2]
    simp
  convert e using 4 <;> congr!

theorem finiteMesh_original_generator_mem_other (a b c d e f : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) (hconf : ConeTrianglesConforming a b c d e f)
    (u : Pt) (hu : u∈({a,b,c}:Set Pt)) (hp : u∈nonnegativeThreeCone d e f) :
    u∈({d,e,f}:Set Pt) := by
  have hcommon : u∈coneCommonFace a b c d e f := by
    rw [←hconf]
    exact ⟨faceSupport_generator_mem a b c u (Or.inr hu),hp⟩
  have H (k : Fin 3) (he : u=![a,b,c] k) : u∈({d,e,f}:Set Pt) := by
    by_contra hm
    obtain ⟨L,hL,hzero⟩ := finiteMesh_commonFace_missing_coordinate a b c d e f h k (by rwa [←he])
    have hz := hzero u hcommon
    rw [he,hL] at hz
    norm_num at hz
  rcases hu with rfl|rfl|rfl
  · exact H 0 rfl
  · exact H 1 rfl
  · exact H 2 rfl

theorem finiteMesh_linear_hyperplane_null (L : Pt →ₗ[ℝ] ℝ) (hL : L≠0) :
    solidAngle {p:UnitDirections | L (p:Pt)=0}=0 := by
  let n : Pt := (InnerProductSpace.toDual ℝ Pt).symm (LinearMap.toContinuousLinearMap L)
  have hnL (p : Pt) : ⟪n,p⟫=L p := InnerProductSpace.toDual_symm_apply
  have hn : n≠0 := by
    intro he
    apply hL
    ext p
    have H := hnL p
    rw [he,inner_zero_left] at H
    exact H.symm
  apply measure_mono_null (t:=triangleEquator n) _ (solidAngle_equator_zero n hn)
  intro p hp
  change ⟪(p:Pt),n⟫=0
  rw [real_inner_comm,hnL]
  exact hp

#print axioms finiteMesh_commonFace_missing_coordinate
#print axioms finiteMesh_original_generator_mem_other
#print axioms finiteMesh_linear_hyperplane_null
end
end Erdos1084.PaperBCompletion
