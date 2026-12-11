import Chain3D.PaperBCommonHubsCore

/-! Exact raw eligible original-pair predicate and original shell membership.
Full HubIncome imports this core and omits its duplicate definition.
Full WheelGeometry omits its duplicated original_shell_pair_eligible proof. -/
namespace Erdos1084.Chain3D.PaperB
open Finset Classical

noncomputable def hubEligiblePairs (X : Finset Pt) (h : Pt) (v : ℝ) : Finset (Pt × Pt) :=
  (X ×ˢ X).filter (fun p => 1 < ‖p.2-p.1‖ ∧ ‖p.2-p.1‖^2 ≤ v ∧ h ∈ pairCommonHubs X p.1 p.2)
theorem original_shell_pair_eligible (X : Finset Pt) (o a b : Pt) (v : ℝ)
    (ho : o ∈ X) (ha : a ∈ X) (hb : b ∈ X)
    (hoa : dist a o = 1) (hob : dist b o = 1)
    (hs : 1 < ‖b-a‖) (hsv : ‖b-a‖^2 ≤ v) : (a,b) ∈ hubEligiblePairs X o v := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hs,hsv,?_⟩
  simp only [pairCommonHubs,contactNeighbors,Finset.mem_inter,Finset.mem_filter]
  exact ⟨⟨ho,hoa⟩,⟨ho,hob⟩⟩

theorem hubEligiblePairs_core_defeq (X : Finset Pt) (o : Pt) (v : ℝ) :
    hubEligiblePairs X o v=(X ×ˢ X).filter (fun p =>
      1<‖p.2-p.1‖ ∧ ‖p.2-p.1‖^2≤v ∧ o∈pairCommonHubs X p.1 p.2) := rfl

#print axioms original_shell_pair_eligible
#print axioms hubEligiblePairs_core_defeq
end Erdos1084.Chain3D.PaperB
