import Chain3D.PaperBHubIncome
import PaperBCompletion.ActualSortedWheelEligible

/-! Actual constructed sorted wheels fund the raw original paid centre.
The five-neighbour degree and actual rim short edges are local geometric
inputs. Fan closure, eligible counts, physical income and beta are derived.
No marked set, local area price, income premise or crystalline registration occurs. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical

/-- The first raw geometric branch asks for an actual pair, not a count.
Nonemptiness of the exact raw eligible set reconstructs that original pair. -/
theorem raw_short_eligible_to_hub_geometry {X : Finset Pt} {o : Pt}
    (hc : 2≤(hubEligiblePairs X o (32/27)).card) : HubCreditGeometry X o := by
  classical
  have hn : (hubEligiblePairs X o (32/27)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := hn
  obtain ⟨hpx,hs,hbound,hh⟩ := Finset.mem_filter.mp hp
  have hnorm : ‖p.2-p.1‖≤(7/6 : ℝ) := by
    nlinarith only [hbound,norm_nonneg (p.2-p.1)]
  have hz : p.2∈nearNoncontacts X p.1 :=
    Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpx).2,hs,hnorm⟩
  exact Or.inl ⟨p.1,(Finset.mem_product.mp hpx).1,p.2,hz,hh,hbound⟩

theorem actual_sorted_wheel_hub_geometry {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u)=5)
    (hrim : ∀ i : Fin 5,(contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).1
      (actualFiveNeighborEquiv hX u hdeg (i+1)).1) : HubCreditGeometry X o := by
  rcases actual_sorted_wheel_eligible_alternatives hX ho u hdeg hrim with h|h|h
  · exact raw_short_eligible_to_hub_geometry h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Full numeric original common-contact income at paid o, using the one
unchanged simultaneous original ordered-pair allocation. -/
theorem actual_sorted_wheel_funded {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u)=5)
    (hrim : ∀ i : Fin 5,(contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).1
      (actualFiveNeighborEquiv hX u hdeg (i+1)).1) :
    paperBMarkPrice≤commonContactIncome X o := by
  exact actual_hub_income_of_geometry X hX o (actual_sorted_wheel_hub_geometry hX ho u hdeg hrim)

#print axioms raw_short_eligible_to_hub_geometry
#print axioms actual_sorted_wheel_hub_geometry
#print axioms actual_sorted_wheel_funded
end Erdos1084.PaperBCompletion
