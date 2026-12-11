import PaperBCompletion.ActualMarkedHexagonHub
import PaperBUniform.WheelBearings

/-! The marked seven-contact hexagon has an actual five-wheel and exactly
two short pairs from the one remaining vertex. Both pairs go to the rim.
The count uses all twelve edges of the original short graph. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

structure MarkedWheel {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) where
  hub : ContactStarVertex X o
  degree : Fintype.card (ActualShortNeighbor hub) = 5
  rimShort : ∀ i : Fin 5, (contactShortGraph X o).Adj
    (actualFiveNeighborEquiv hX hub degree i).val
    (actualFiveNeighborEquiv hX hub degree (i+1)).val
  outside : ContactStarVertex X o
  outsideDistinct : ∀ i, outside ≠ actualSortedWheelSites hX hub degree i

theorem marked_wheel_exists {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hseven : Fintype.card (ContactStarVertex X o) = 7)
    (hshape : actualNontriangularLengths (o:=o) hX = [6]) : Nonempty (MarkedWheel (o:=o) hX) := by
  obtain ⟨u,v0,htri⟩ := actual_marked_hexagon_has_triangular_hub hX hconn hseven hshape
  let hd := actual_triangular_hub_degree hX u v0 htri
  let S := (Finset.univ : Finset (Fin 6)).image (actualSortedWheelSites hX u hd)
  have hS : S.card = 6 := by
    simp only [S, Finset.card_image_of_injective _ (actualSortedWheelSites_injective hX u hd),
      Finset.card_univ, Fintype.card_fin]
  have hnot : S ≠ Finset.univ := by
    intro H
    have h := congrArg Finset.card H
    rw [hS,Finset.card_univ,hseven] at h
    omega
  obtain ⟨z,hz⟩ : ∃ z, z ∉ S := by
    by_contra H
    push_neg at H
    exact hnot (Finset.eq_univ_of_forall H)
  refine ⟨⟨u,hd,actual_triangular_hub_sorted_rim hX u v0 htri,z,?_⟩⟩
  intro i hi
  exact hz (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩)

def MarkedWheel.rim {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i : Fin 5) : ContactStarVertex X o :=
  (actualFiveNeighborEquiv hX W.hub W.degree i).val

private theorem marked_wheel_outside_not_hub_adj {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : ¬(contactShortGraph X o).Adj W.hub W.outside := by
  intro H
  obtain ⟨i,hi⟩ := (actualFiveNeighborEquiv hX W.hub W.degree).surjective ⟨W.outside,H⟩
  have hp : W.rim i = W.outside := congrArg Subtype.val hi
  exact W.outsideDistinct i.succ hp.symm

private theorem marked_wheel_diagonal_not_adj {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i : Fin 5) : ¬(contactShortGraph X o).Adj (W.rim i) (W.rim (i+2)) := by
  intro H
  have h := sorted_wheel_diagonal_dot_le hX W.hub W.degree i
  change ⟪contactStarRay (W.rim i),contactStarRay (W.rim (i+2))⟫ ≤ -(1/8:ℝ) at h
  linarith only [h,H.2]

private def consecutiveRim (i j : Fin 5) : Prop := j = i+1 ∨ i = j+1

private theorem rim_adjacency_iff {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i j : Fin 5) :
    (contactShortGraph X o).Adj (W.rim i) (W.rim j) ↔ consecutiveRim i j := by
  constructor
  · intro H
    have hc : ∀ i j : Fin 5, j=i ∨ j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 := by decide
    rcases hc i j with rfl | h | h | rfl | h
    · exact False.elim (H.1 rfl)
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (marked_wheel_diagonal_not_adj W i H)
    · subst i
      exact False.elim (marked_wheel_diagonal_not_adj W j H.symm)
  · rintro (rfl | h)
    · exact W.rimShort i
    · subst i
      exact (W.rimShort j).symm

private def wheelInteriorAdj (i j : Fin 6) : Prop :=
  Fin.cases (fun j => j ≠ 0) (fun k => Fin.cases True (consecutiveRim k)) i j

private instance wheelInteriorDecidable : DecidableRel wheelInteriorAdj := by
  intro i j
  refine Fin.cases (motive := fun i => Decidable (wheelInteriorAdj i j)) ?_ ?_ i
  · exact inferInstanceAs (Decidable (j ≠ 0))
  · intro k
    refine Fin.cases (motive := fun j => Decidable (wheelInteriorAdj k.succ j)) ?_ ?_ j
    · exact inferInstanceAs (Decidable True)
    · intro l
      exact inferInstanceAs (Decidable (l=k+1 ∨ k=l+1))

private theorem wheel_interior_iff {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (i j : Fin 6) :
    (contactShortGraph X o).Adj (actualSortedWheelSites hX W.hub W.degree i)
      (actualSortedWheelSites hX W.hub W.degree j) ↔ wheelInteriorAdj i j := by
  refine Fin.cases (Fin.cases ?_ (fun k => ?_) j) (fun k => Fin.cases ?_ (fun l => ?_) j) i
  · simp [wheelInteriorAdj,actualSortedWheelSites]
  · exact iff_of_true (actualFiveNeighborEquiv hX W.hub W.degree k).property (Fin.succ_ne_zero k)
  · exact iff_of_true (actualFiveNeighborEquiv hX W.hub W.degree k).property.symm trivial
  · exact rim_adjacency_iff W k l

private theorem wheel_interior_ordered_count :
    (∑ i : Fin 6, ∑ j : Fin 6, if wheelInteriorAdj i j then (1:ℕ) else 0) = 20 := by
  decide +kernel

def MarkedWheel.enumeration {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (hseven : Fintype.card (ContactStarVertex X o) = 7) :
    Fin 7 ≃ ContactStarVertex X o := by
  let f : Fin 7 → ContactStarVertex X o :=
    Fin.snoc (actualSortedWheelSites hX W.hub W.degree) W.outside
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, (Fintype.card_fin 7).trans hseven.symm⟩
  intro i j H
  obtain ⟨a,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
  · obtain ⟨b,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · exact congrArg Fin.castSucc (actualSortedWheelSites_injective hX W.hub W.degree
        (by simpa [f] using H))
    · exact False.elim (W.outsideDistinct a (by simpa [f,Fin.snoc,Fin.last] using H.symm))
  · obtain ⟨b,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · exact False.elim (W.outsideDistinct b (by simpa [f,Fin.snoc,Fin.last] using H))
    · rfl

theorem marked_wheel_two_outside_short_pairs {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hseven : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected)
    (hshape : actualNontriangularLengths (o:=o) hX = [6]) :
    ((Finset.univ : Finset (Fin 5)).filter
      (fun i => (contactShortGraph X o).Adj W.outside (W.rim i))).card = 2 := by
  let e := W.enumeration hseven
  let G := (contactShortGraph X o).comap e.toEmbedding
  let B : Fin 7 → Fin 7 → ℕ := fun i j => if G.Adj i j then 1 else 0
  have hE : G.edgeFinset.card = 12 := by
    rw [SimpleGraph.edgeFinset_card]
    change Fintype.card ((contactShortGraph X o).comap e).edgeSet = 12
    rw [Fintype.card_congr (SimpleGraph.Iso.comap e (contactShortGraph X o)).mapEdgeSet,
      ← SimpleGraph.edgeFinset_card]
    exact actual_marked_hexagon_edge_count hX hconn hseven hshape
  have he0 (i : Fin 6) : e i.castSucc = actualSortedWheelSites hX W.hub W.degree i := by
    change (Fin.snoc (actualSortedWheelSites hX W.hub W.degree) W.outside :
      Fin 7 → ContactStarVertex X o) i.castSucc = _
    rw [Fin.snoc_castSucc]
  have he1 : e (Fin.last 6) = W.outside := by
    change (Fin.snoc (actualSortedWheelSites hX W.hub W.degree) W.outside :
      Fin 7 → ContactStarVertex X o) (Fin.last 6) = _
    rw [Fin.snoc_last]
  have hin (i j : Fin 6) : G.Adj i.castSucc j.castSucc ↔ wheelInteriorAdj i j := by
    change (contactShortGraph X o).Adj (e i.castSucc) (e j.castSucc) ↔ _
    rw [he0,he0,wheel_interior_iff W i j]
  have hinside : (∑ i : Fin 6, ∑ j : Fin 6, B i.castSucc j.castSucc) = 20 := by
    simpa only [B, hin] using wheel_interior_ordered_count
  have hsymm (i j : Fin 7) : B i j = B j i := by simp only [B, G.adj_comm]
  have hloop : B (Fin.last 6) (Fin.last 6) = 0 := if_neg G.irrefl
  have hcard : 2 * G.edgeFinset.card =
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => G.Adj p.1 p.2)).card := by
    exact G.two_mul_card_edgeFinset
  have hsum : (∑ p : Fin 7 × Fin 7, B p.1 p.2) =
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => G.Adj p.1 p.2)).card := by
    simpa [B] using Finset.sum_boole (R:=ℕ) (fun p : Fin 7 × Fin 7 => G.Adj p.1 p.2) Finset.univ
  rw [hE, ←hsum, Fintype.sum_prod_type] at hcard
  change 24 = ∑ i : Fin 7, ∑ j : Fin 7, B i j at hcard
  have hsplit (i : Fin 7) : (∑ j : Fin 7, B i j) =
      (∑ j : Fin 6, B i j.castSucc) + B i (Fin.last 6) := Fin.sum_univ_castSucc _
  rw [Fin.sum_univ_castSucc (fun i : Fin 7 => ∑ j : Fin 7, B i j)] at hcard
  simp_rw [hsplit] at hcard
  rw [Finset.sum_add_distrib, hinside, hloop] at hcard
  have hout : (∑ i : Fin 6, B (Fin.last 6) i.castSucc) =
      ((Finset.univ : Finset (Fin 5)).filter
        (fun i => (contactShortGraph X o).Adj W.outside (W.rim i))).card := by
    simp only [B, G, SimpleGraph.comap_adj, Equiv.toEmbedding_apply, he0,he1]
    rw [Fin.sum_univ_succ]
    simp only [actualSortedWheelSites, Fin.cons_zero, Fin.cons_succ]
    rw [if_neg (fun h => marked_wheel_outside_not_hub_adj W h.symm), zero_add]
    simp [MarkedWheel.rim] <;> congr
  have hswap : (∑ i : Fin 6, B i.castSucc (Fin.last 6)) =
      ∑ i : Fin 6, B (Fin.last 6) i.castSucc :=
    Finset.sum_congr rfl (fun i _ => hsymm _ _)
  rw [hswap,hout] at hcard
  omega

#print axioms marked_wheel_exists
#print axioms marked_wheel_two_outside_short_pairs

end
end Erdos1084.PaperBUniform
