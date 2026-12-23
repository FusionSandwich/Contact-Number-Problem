import PaperBCompletion.ActualProperConeSplitEmitter
import PaperBCompletion.SphericalTriangleMeasureIsometry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual unit-sphere coverage and exclusion of an all-zero nontrivial cut.
No topological triangulation, conformance, or common-face premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem properSplit_linear_zero (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) (ha : L a=0) (hb : L b=0) (hc : L c=0) : L=0 := by
  have hs : Submodule.span ℝ (Set.range ![a,b,c])=⊤ :=
    h.span_eq_top_of_card_eq_finrank' (by simp [Pt])
  have H : Submodule.span ℝ (Set.range ![a,b,c])≤(LinearMap.ker L) := by
    apply Submodule.span_le.mpr
    rintro p ⟨i,rfl⟩
    change L (![a,b,c] i)=0
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  rw [hs] at H
  ext p
  have hp : p∈(LinearMap.ker L) := H (Submodule.mem_top)
  exact hp

theorem properSplit_nonzero_cut (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (hL : L≠0) :
    L a≠0 ∨ L b≠0 ∨ L c≠0 := by
  by_contra H
  push_neg at H
  exact hL (properSplit_linear_zero L a b c h.independent H.1 H.2.1 H.2.2)

/-- Actual spherical minor triangles are the original cone-direction sets. -/
theorem properSplit_sphere_cover (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) :
    ∃ts : List (Pt×Pt×Pt),ts.length≤3 ∧
      (∀t∈ts,ActualProperConeTriangle t.1 t.2.1 t.2.2) ∧
      sphericalMinorTriangle a b c=⋃t∈ts,sphericalMinorTriangle t.1 t.2.1 t.2.2 ∧
      (∀t∈ts,nonnegativeThreeCone t.1 t.2.1 t.2.2⊆{p | 0≤L p} ∨
        nonnegativeThreeCone t.1 t.2.1 t.2.2⊆{p | L p≤0}) := by
  obtain ⟨ts,hlen,hproper,hcover,hside⟩ := properSplit_packet_all_signs L a b c h
  refine ⟨ts,hlen,hproper,?_,hside⟩
  ext p
  change (p:Pt)∈nonnegativeThreeCone a b c ↔ _
  rw [←hcover,coneClipEmittedUnion_mem]
  simp only [Set.mem_iUnion,sphericalMinorTriangle,Set.mem_setOf_eq,triangleRayCone,
    coneClipTripleCone,nonnegativeThreeCone]
  constructor <;> rintro ⟨t,ht,A,B,C,hA,hB,hC,hp⟩ <;> exact ⟨t,ht,A,B,C,hA,hB,hC,hp⟩

#print axioms properSplit_linear_zero
#print axioms properSplit_nonzero_cut
#print axioms properSplit_sphere_cover
end
end Erdos1084.PaperBCompletion
