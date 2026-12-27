import PaperBCompletion.FiniteProperMeshAnglesNeighborhood

/-! A genuine interior edge midpoint can meet another conforming facet
only when BOTH original endpoints are literal shared vertices. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

private theorem triple_mem_range (a b c u : Pt) (hu : u∈({a,b,c}:Set Pt)) :
    u∈Set.range ![a,b,c] := by
  rcases hu with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem finiteMesh_positive_pair_shared (a b c d e f u v : Pt)
    (h : ActualProperConeTriangle a b c) (hconf : ConeTrianglesConforming a b c d e f)
    (hu : u∈({a,b,c}:Set Pt)) (hv : v∈({a,b,c}:Set Pt))
    (hp : u+v∈nonnegativeThreeCone d e f) : u∈({d,e,f}:Set Pt) := by
  have hparent : u+v∈nonnegativeThreeCone a b c := by
    have H := faceSupport_cone_combination a b c u v 0
      (faceSupport_generator_mem a b c u (Or.inr hu))
      (faceSupport_generator_mem a b c v (Or.inr hv))
      (nonnegativeThreeCone_zero a b c) 1 1 0 (by norm_num) (by norm_num) le_rfl
    simpa only [one_smul,zero_smul,add_zero] using H
  have hcommon : u+v∈coneCommonFace a b c d e f := by rw [←hconf];exact ⟨hparent,hp⟩
  by_contra hm
  have hun : ‖u‖=1 := by rcases hu with rfl|rfl|rfl;exact h.norm_a;exact h.norm_b;exact h.norm_c
  have hu0 : u≠0 := by intro he;rw [he,norm_zero] at hun;norm_num at hun
  let S : Set Pt := {d,e,f}
  let A := if a∈S then a else 0
  let B := if b∈S then b else 0
  let C := if c∈S then c else 0
  have allowed (q : Pt) (hq : q∈({a,b,c}:Set Pt)) :
      (if q∈S then q else 0)=0 ∨ (if q∈S then q else 0)∈Set.range ![a,b,c] := by
    split_ifs
    · exact Or.inr (triple_mem_range a b c q hq)
    · exact Or.inl rfl
  have excluded (q : Pt) : u≠(if q∈S then q else 0) := by
    split_ifs with hq
    · intro he;exact hm (he.symm ▸ hq)
    · exact hu0
  obtain ⟨D,E,F,hD,hE,hF,he⟩ := hcommon
  have hEq : (1:ℝ) • u+(1:ℝ) • v+(0:ℝ) • (0:Pt)=D • A+E • B+F • C := by
    simp only [one_smul,zero_smul,add_zero]
    convert he using 3 <;> congr!
  have H := faceSupport_excluded_coefficient ![a,b,c] h.independent u v 0 A B C
    (Or.inr (triple_mem_range a b c u hu)) (Or.inr (triple_mem_range a b c v hv))
    (Or.inl rfl) (allowed a (by simp)) (allowed b (by simp)) (allowed c (by simp))
    1 1 0 D E F (by norm_num) (by norm_num) le_rfl hEq hu0
    (excluded a) (excluded b) (excluded c)
  norm_num at H

theorem finiteMesh_edge_sum_norm_pos (a b c u v : Pt) (h : ActualProperConeTriangle a b c)
    (hu : u∈({a,b,c}:Set Pt)) (hv : v∈({a,b,c}:Set Pt)) : 0<‖u+v‖ := by
  have hun : ‖u‖=1 := by rcases hu with rfl|rfl|rfl;exact h.norm_a;exact h.norm_b;exact h.norm_c
  have hvn : ‖v‖=1 := by rcases hv with rfl|rfl|rfl;exact h.norm_a;exact h.norm_b;exact h.norm_c
  have huv := properSplit_inner_cone_nonneg a b c u v h.inner_ab h.inner_ac h.inner_bc
    (faceSupport_generator_mem a b c u (Or.inr hu)) (faceSupport_generator_mem a b c v (Or.inr hv))
  simpa only [one_smul] using plane_two_nonnegative_norm_pos u v hun hvn huv
    1 1 (by norm_num) (by norm_num) (by norm_num)

theorem finiteMesh_midpoint_shared_endpoints (a b c d e f u v : Pt)
    (h : ActualProperConeTriangle a b c) (hconf : ConeTrianglesConforming a b c d e f)
    (hu : u∈({a,b,c}:Set Pt)) (hv : v∈({a,b,c}:Set Pt))
    (hp : rayPoint (u+v)∈nonnegativeThreeCone d e f) :
    u∈({d,e,f}:Set Pt) ∧ v∈({d,e,f}:Set Pt) := by
  have hn := finiteMesh_edge_sum_norm_pos a b c u v h hu hv
  have hsum : u+v∈nonnegativeThreeCone d e f := by
    have H := faceSupport_cone_combination d e f (rayPoint (u+v)) 0 0 hp
      (nonnegativeThreeCone_zero d e f) (nonnegativeThreeCone_zero d e f)
      ‖u+v‖ 0 0 (norm_nonneg _) le_rfl le_rfl
    have hreconstruct : ‖u+v‖ • rayPoint (u+v)=u+v := by
      rw [rayPoint,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    simpa only [zero_smul,add_zero,hreconstruct] using H
  exact ⟨finiteMesh_positive_pair_shared a b c d e f u v h hconf hu hv hsum,
    finiteMesh_positive_pair_shared a b c d e f v u h hconf hv hu (by rwa [add_comm])⟩

#print axioms finiteMesh_positive_pair_shared
#print axioms finiteMesh_edge_sum_norm_pos
#print axioms finiteMesh_midpoint_shared_endpoints
end
end Erdos1084.PaperBCompletion
