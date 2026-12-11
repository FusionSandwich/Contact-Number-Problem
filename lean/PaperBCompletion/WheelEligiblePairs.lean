import Chain3D.PaperBEligiblePairsCore
import PaperBCompletion.WheelOriginalPairBridge
import PaperBCompletion.WheelLensLossAlternatives

/-! Actual wheel geometry into the EXACT raw eligible original-pair sets.
The actual short-graph wheel and its angle closure are explicit local inputs.
No favorable eligible count, income, crystalline reconstruction or mark set is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators

/-- Every literal pair previously counted lies in the unchanged raw eligible set. -/
theorem wheelOriginalOrderedPairs_subset_eligible {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (ho : o∈X)
    (hshort : ∀ i,(1/3 : ℝ)≤⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫) :
    wheelOriginalOrderedPairs v ⊆ hubEligiblePairs X o (4/3) := by
  intro p hp
  obtain ⟨ha,hb,ho,hoa,hob,hs,hbound⟩ := wheelOriginalOrderedPairs_data v ho hshort p hp
  exact original_shell_pair_eligible X o p.1 p.2 (4/3) ho ha hb hoa hob hs hbound

theorem wheelOriginalEligiblePairs_card_ge {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (hinj : Function.Injective v) (ho : o∈X)
    (hshort : ∀ i,(1/3 : ℝ)≤⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫) :
    (wheelOriginalDistortions v).card*2≤(hubEligiblePairs X o (4/3)).card := by
  rw [← wheelOriginalOrderedPairs_card v hinj]
  exact Finset.card_le_card (wheelOriginalOrderedPairs_subset_eligible v ho hshort)

/-- Both orientations are distinct actual original occurrences. -/
theorem contactStar_pair_two_eligible {X : Finset Pt} {o : Pt} (ho : o∈X)
    (u v : ContactStarVertex X o) (bound : ℝ)
    (hd : ⟪contactStarRay u,contactStarRay v⟫<(1/2 : ℝ))
    (hs : ‖v.1-u.1‖^2≤bound) : 2≤(hubEligiblePairs X o bound).card := by
  classical
  have hdist := contactStar_pair_distorted u v hd
  have huv : u.1≠v.1 := by intro he; rw [he,sub_self,norm_zero] at hdist; norm_num at hdist
  have hp := original_shell_pair_eligible X o u.1 v.1 bound ho (contactStarVertex_mem u) (contactStarVertex_mem v)
    (contactStarVertex_dist u) (contactStarVertex_dist v) hdist hs
  have hq := original_shell_pair_eligible X o v.1 u.1 bound ho (contactStarVertex_mem v) (contactStarVertex_mem u)
    (contactStarVertex_dist v) (contactStarVertex_dist u)
    (by simpa only [norm_sub_rev] using hdist) (by simpa only [norm_sub_rev] using hs)
  have hne : (u.1,v.1)≠(v.1,u.1) := by intro he; exact huv (congrArg Prod.fst he)
  have hsub : ({(u.1,v.1),(v.1,u.1)} : Finset (Pt×Pt))⊆hubEligiblePairs X o bound := by
    intro p hh
    rcases Finset.mem_insert.mp hh with rfl|hh
    · exact hp
    · exact (Finset.mem_singleton.mp hh) ▸ hq
  have hc := Finset.card_le_card hsub
  simpa [hne] using hc

theorem wheelOriginalSlot_spoke (i : Fin 5) :
    wheelOriginalSlot (Fin.castAdd 5 i)=(0,i.succ) := by fin_cases i <;> rfl

theorem wheelOriginalSlot_rim (i : Fin 5) :
    wheelOriginalSlot (Fin.natAdd 5 i)=(i.succ,(i+1).succ) := by fin_cases i <;> rfl

/-- Actual unit/separation data are derived from the original short graph. -/
noncomputable def contactStarClosedWheelFan {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (v : Fin 6 → ContactStarVertex X o)
    (hsp : ∀ i : Fin 5,(contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5,(contactShortGraph X o).Adj (v i.succ) (v (i+1).succ))
    (hclosed : ∑ i : Fin 5,actualTriangleAngle (contactStarRay (v 0))
      (contactStarRay (v i.succ)) (contactStarRay (v (i+1).succ))=2*Real.pi) : ActualClosedWheelFan where
  hub := contactStarRay (v 0)
  ray i := contactStarRay (v i.succ)
  hub_unit := contactStarRay_norm _
  ray_unit i := contactStarRay_norm _
  spoke_bounds i := ⟨(hsp i).2.le,contactStarRay_inner_le_half hX _ _ (hsp i).1⟩
  rim_bounds i := ⟨(hrim i).2.le,contactStarRay_inner_le_half hX _ _ (hrim i).1⟩
  closed := hclosed

theorem contactStar_pair_distorted_iff {X : Finset Pt} {o : Pt} (u v : ContactStarVertex X o) :
    1<‖v.1-u.1‖ ↔ ⟪contactStarRay u,contactStarRay v⟫<(1/2 : ℝ) := by
  constructor
  · intro h
    have hh := contactStar_pair_distance_sq u v
    nlinarith only [hh,h]
  · exact contactStar_pair_distorted u v

theorem wheel_filter_card (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card=∑ i : Fin n,if p i then (1 : ℕ) else 0 := by
  simpa using (Finset.natCast_card_filter (α:=ℕ) p Finset.univ)

/-- Independent actual-slot identification: the raw ten-slot count is
EXACTLY the five spoke plus five rim count used in the continuous proof. -/
theorem contactStarClosedWheelFan_distortion_count {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (v : Fin 6 → ContactStarVertex X o)
    (hsp : ∀ i : Fin 5,(contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5,(contactShortGraph X o).Adj (v i.succ) (v (i+1).succ))
    (hclosed : ∑ i : Fin 5,actualTriangleAngle (contactStarRay (v 0))
      (contactStarRay (v i.succ)) (contactStarRay (v (i+1).succ))=2*Real.pi) :
    (wheelOriginalDistortions v).card=(contactStarClosedWheelFan hX v hsp hrim hclosed).distortionCount := by
  classical
  simp only [wheelOriginalDistortions,ActualClosedWheelFan.distortionCount,
    ActualClosedWheelFan.rimDistortions,ActualClosedWheelFan.spokeDistortions]
  rw [wheel_filter_card,wheel_filter_card,wheel_filter_card]
  simp only [contactStar_pair_distorted_iff]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  dsimp [wheelOriginalSlot,contactStarClosedWheelFan,ActualClosedWheelFan.rim,ActualClosedWheelFan.spoke,Fin.add_def]
  ring!

set_option maxHeartbeats 800000 in
/-- The exact raw funding-geometry alternatives are derived at the
ORIGINAL paid centre, from the actual short wheel and actual closure.
Physical capacity and simultaneous income allocation remain separate. -/
theorem contactStar_actual_wheel_eligible_alternatives {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (v : Fin 6 → ContactStarVertex X o)
    (hinj : Function.Injective v)
    (hsp : ∀ i : Fin 5,(contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5,(contactShortGraph X o).Adj (v i.succ) (v (i+1).succ))
    (hclosed : ∑ i : Fin 5,actualTriangleAngle (contactStarRay (v 0))
      (contactStarRay (v i.succ)) (contactStarRay (v (i+1).succ))=2*Real.pi) :
    2≤(hubEligiblePairs X o (32/27)).card ∨
    (4≤(hubEligiblePairs X o (4/3)).card ∧ 2≤(hubEligiblePairs X o (5/4)).card) ∨
    6≤(hubEligiblePairs X o (4/3)).card := by
  let F := contactStarClosedWheelFan hX v hsp hrim hclosed
  have hcount : (wheelOriginalDistortions v).card=F.distortionCount :=
    contactStarClosedWheelFan_distortion_count hX v hsp hrim hclosed
  have hshort (i : Fin 10) : (1/3 : ℝ)≤⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫ := by
    fin_cases i
    · exact (hsp 0).2.le
    · exact (hsp 1).2.le
    · exact (hsp 2).2.le
    · exact (hsp 3).2.le
    · exact (hsp 4).2.le
    · exact (hrim 0).2.le
    · exact (hrim 1).2.le
    · exact (hrim 2).2.le
    · exact (hrim 3).2.le
    · exact (hrim 4).2.le

  have hordinary := wheelOriginalEligiblePairs_card_ge v hinj ho hshort
  rcases actual_fan_distortion_product_alternatives F with h|h|h
  · obtain ⟨hc,j,hj⟩ := h
    have he : ⟪contactStarRay (v j.succ),contactStarRay (v (j+1).succ)⟫=(11/27 : ℝ) := hj
    exact Or.inl (contactStar_pair_two_eligible ho _ _ (32/27) (by rw [he]; norm_num)
      (contactStar_pair_single_exact _ _ he).le)
  · obtain ⟨hc,hstrong⟩ := h
    have hfour : 4≤(hubEligiblePairs X o (4/3)).card := by rw [hcount,hc] at hordinary; exact hordinary
    refine Or.inr (Or.inl ⟨hfour,?_⟩)
    rcases hstrong with ⟨i,hlo,hhi⟩|⟨i,hlo,hhi⟩
    · have hlo' : (3/8 : ℝ)<⟪contactStarRay (v 0),contactStarRay (v i.succ)⟫ := hlo
      have hhi' : ⟪contactStarRay (v 0),contactStarRay (v i.succ)⟫<(1/2 : ℝ) := hhi
      exact contactStar_pair_two_eligible ho _ _ (5/4) hhi' (contactStar_pair_strong _ _ hlo').le
    · have hlo' : (3/8 : ℝ)<⟪contactStarRay (v i.succ),contactStarRay (v (i+1).succ)⟫ := hlo
      have hhi' : ⟪contactStarRay (v i.succ),contactStarRay (v (i+1).succ)⟫<(1/2 : ℝ) := hhi
      exact contactStar_pair_two_eligible ho _ _ (5/4) hhi' (contactStar_pair_strong _ _ hlo').le
  · exact Or.inr (Or.inr (by rw [hcount] at hordinary; omega))

#print axioms wheelOriginalOrderedPairs_subset_eligible
#print axioms contactStarClosedWheelFan_distortion_count
#print axioms contactStar_actual_wheel_eligible_alternatives
end Erdos1084.PaperBCompletion
