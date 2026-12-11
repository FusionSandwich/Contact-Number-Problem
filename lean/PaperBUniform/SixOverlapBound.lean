import PaperBUniform.SixOverlapFourNeighbors
import PaperBUniform.FourWheelRays
import PaperBUniform.ShortClique

/-! The geometric obstructions and finite witness census give the
intermediate-cap overlap counts on arbitrary six separated rays. -/
namespace Erdos1084.PaperBUniform
open Classical Finset Chain3D Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 950000

private theorem sixCapAllEdges_card : sixCapAllEdges.card=15 := by decide

private theorem sixCapEdge_mem {a b : Fin 6} (h : a≠b) :
    sixCapEdge a b ∈ sixCapAllEdges := by
  rcases lt_or_gt_of_ne h with hab|hba
  · simp [sixCapAllEdges,sixCapEdge,min_eq_left hab.le,max_eq_right hab.le,hab]
  · simp [sixCapAllEdges,sixCapEdge,min_eq_right hba.le,max_eq_left hba.le,hba]

private theorem sixCapEdge_comm (a b : Fin 6) : sixCapEdge a b = sixCapEdge b a := by
  simp [sixCapEdge,min_comm,max_comm]

private theorem rim_image (a b c d : Fin 6) :
    (univ : Finset (Fin 4)).image (![a,b,c,d] : Fin 4 → Fin 6) = {a,b,c,d} := by
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr (Or.inl hi.symm))
    · exact Or.inr (Or.inr (Or.inr hi.symm))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private theorem injective_rim (a b c d : Fin 6) (h : ({a,b,c,d}:Finset (Fin 6)).card=4) :
    Function.Injective (![a,b,c,d] : Fin 4 → Fin 6) := by
  have h' : ((univ : Finset (Fin 4)).image (![a,b,c,d] : Fin 4 → Fin 6)).card =
      (univ : Finset (Fin 4)).card := by simp [rim_image,h]
  intro i j he
  exact Finset.injOn_of_card_image_eq h' (Finset.mem_univ i) (Finset.mem_univ j) he

private theorem wheel_witness_distinct (h a b c d : Fin 6)
    (hv : (SixOverlapWitness.wheel h a b c d).valid) :
    Function.Injective (![a,b,c,d] : Fin 4 → Fin 6) ∧
      ∀ i : Fin 4, h ≠ (![a,b,c,d] : Fin 4 → Fin 6) i := by
  have hh : (insert h ({a,b,c,d}:Finset (Fin 6))).card=5 := hv
  let R : Finset (Fin 6) := {a,b,c,d}
  have hR : R.card≤4 := by
    change ({a,b,c,d}:Finset (Fin 6)).card≤4
    rw [←rim_image]
    exact Finset.card_image_le.trans (by decide)
  have hn : h∉R := by
    intro hm
    change (insert h R).card=5 at hh
    rw [Finset.insert_eq_of_mem hm] at hh
    omega
  have hr : R.card=4 := by
    change (insert h R).card=5 at hh
    rw [Finset.card_insert_of_notMem hn] at hh
    omega
  refine ⟨injective_rim _ _ _ _ hr,fun i he => hn ?_⟩
  rw [show R={a,b,c,d} from rfl,←rim_image,he]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem clique_witness_all_edges (a b c d : Fin 6) :
    ∀ i j : Fin 4, i≠j →
      sixCapEdge ((![a,b,c,d] : Fin 4 → Fin 6) i) ((![a,b,c,d] : Fin 4 → Fin 6) j) ∈
        (SixOverlapWitness.clique a b c d).edges := by
  intro i j hj
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [SixOverlapWitness.edges,sixCapEdge_comm]

private theorem exact_witness_of_eleven (S : Finset (Fin 6 × Fin 6)) (hS : S ⊆ sixCapAllEdges) (hc : S.card=11) :
    ∃ w : SixOverlapWitness, w.valid ∧ ∀ i j, i≠j → sixCapEdge i j ∈ w.edges → sixCapEdge i j ∈ S := by
  let M := sixCapAllEdges \ S
  have hm : M.card=4 := by rw [show M = _ from rfl,Finset.card_sdiff_of_subset hS,sixCapAllEdges_card,hc]
  obtain ⟨w,hw,hdis⟩ := six_overlap_obstruction M (Finset.sdiff_subset) hm
  refine ⟨w,hw,?_⟩
  intro i j hne hmem
  by_contra H
  exact Finset.disjoint_left.mp hdis hmem (Finset.mem_sdiff.mpr ⟨sixCapEdge_mem hne,H⟩)

def capDotPairs (v : Fin 6 → Pt) (q : ℝ) : Finset (Fin 6 × Fin 6) :=
  sixCapAllEdges.filter (fun e => q < ⟪v e.1,v e.2⟫)

private theorem active_dot_of_mem {v : Fin 6 → Pt} {q : ℝ} {i j : Fin 6}
    (h : sixCapEdge i j∈capDotPairs v q) : q < ⟪v i,v j⟫ := by
  have hg := (Finset.mem_filter.mp h).2
  rcases le_or_gt i j with hij|hji
  · simpa [sixCapEdge,min_eq_left hij,max_eq_right hij] using hg
  · rw [real_inner_comm (v j) (v i)]
    simpa [sixCapEdge,min_eq_right hji.le,max_eq_left hji.le] using hg

theorem cap_overlap_pairs_at_quarter (v : Fin 6 → Pt) (hv : ∀ i, ‖v i‖=1)
    (hp : ∀ i j, i≠j → ⟪v i,v j⟫ ≤ 1/2) : (capDotPairs v (1/4)).card≤10 := by
  by_contra h
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq (show 11≤(capDotPairs v (1/4)).card by omega)
  obtain ⟨w,hw,hmem⟩ := exact_witness_of_eleven S (hS.trans (Finset.filter_subset _ _)) hc
  cases w with
  | clique a b c d =>
    let g : Fin 4 → Fin 6 := ![a,b,c,d]
    have hinj := injective_rim a b c d hw
    exact no_four_clique_above_one_fifth (v ∘ g) (fun i => hv (g i)) (fun i j hne =>
      (by norm_num : (1/5:ℝ)≤1/4).trans (active_dot_of_mem (hS
        (hmem _ _ (hinj.ne hne) (clique_witness_all_edges a b c d i j hne)))).le)
      (fun i j hne => hp _ _ (hinj.ne hne))
  | wheel hub a b c d =>
    let g : Fin 4 → Fin 6 := ![a,b,c,d]
    obtain ⟨hinj,hn⟩ := wheel_witness_distinct hub a b c d hw
    refine impossible_four_wheel_quarter (v hub) (v ∘ g) (hv hub) (fun i => hv (g i)) ?_
      (fun i j hne => hp _ _ (hinj.ne hne)) ?_
    · intro i
      refine ⟨active_dot_of_mem (hS (hmem _ _ (hn i) ?_)),hp _ _ (hn i)⟩
      fin_cases i <;> simp [g,SixOverlapWitness.edges]
    · intro i
      have hne : i≠i+1 := by fin_cases i <;> decide
      apply active_dot_of_mem (hS (hmem _ _ (hinj.ne hne) ?_))
      fin_cases i <;> simp [g,SixOverlapWitness.edges]

#print axioms cap_overlap_pairs_at_quarter

theorem cap_overlap_pairs_at_quarter_of_card_six {n : ℕ} (hn : n = 6)
    (v : Fin n → Pt) (hv : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ 1/2) :
    ((univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ (1/4 : ℝ) < ⟪v p.1,v p.2⟫)).card ≤ 10 := by
  subst n
  simpa only [capDotPairs, sixCapAllEdges, Finset.filter_filter] using
    cap_overlap_pairs_at_quarter v hv hp

/-- Every exact contact is above the smaller overlap threshold. -/
def exactCapPairs (v : Fin 6 → Pt) : Finset (Fin 6 × Fin 6) :=
  sixCapAllEdges.filter (fun e => ⟪v e.1,v e.2⟫ = 1/2)

private theorem exact_dot_of_mem {v : Fin 6 → Pt} {i j : Fin 6}
    (h : sixCapEdge i j∈exactCapPairs v) : ⟪v i,v j⟫ = 1/2 := by
  have hg := (Finset.mem_filter.mp h).2
  rcases le_or_gt i j with hij|hji
  · simpa [sixCapEdge,min_eq_left hij,max_eq_right hij] using hg
  · rw [real_inner_comm (v j) (v i)]
    simpa [sixCapEdge,min_eq_right hji.le,max_eq_left hji.le] using hg

private theorem fourRimEdges_injective (g : Fin 4 → Fin 6) (h : Function.Injective g) :
    Function.Injective (fun i : Fin 4 => sixCapEdge (g i) (g (i+1))) := by
  intro i j he
  rcases sixCapEdge_ne_iff he with H|H
  · exact h H.1
  · have h₁ := h H.1
    have h₂ := h H.2
    exfalso
    have hn : ∀ (i j : Fin 4), i=j+1 → i+1=j → False := by decide
    exact hn i j h₁ h₂

theorem cap_overlap_pairs_at_point21_of_eight_exact (v : Fin 6 → Pt) (hv : ∀ i, ‖v i‖=1)
    (hp : ∀ i j, i≠j → ⟪v i,v j⟫ ≤ 1/2)
    (h8 : 8≤(exactCapPairs v).card) : (capDotPairs v 0.21).card≤10 := by
  by_contra hn
  obtain ⟨E,hE,hcE⟩ := Finset.exists_subset_card_eq h8
  have hQ : E⊆capDotPairs v 0.21 := by
    intro p hp
    have he := Finset.mem_filter.mp (hE hp)
    exact Finset.mem_filter.mpr ⟨he.1,by rw [he.2]; norm_num⟩
  obtain ⟨S,hES,hS,hc⟩ := Finset.exists_subsuperset_card_eq hQ (by rw [hcE]; decide)
    (show 11≤(capDotPairs v 0.21).card by omega)
  obtain ⟨w,hw,hmem⟩ := exact_witness_of_eleven S (hS.trans (Finset.filter_subset _ _)) hc
  cases w with
  | clique a b c d =>
    let g : Fin 4 → Fin 6 := ![a,b,c,d]
    have hinj := injective_rim a b c d hw
    exact no_four_clique_above_one_fifth (v ∘ g) (fun i => hv (g i)) (fun i j hne =>
      (by norm_num : (1/5:ℝ)≤0.21).trans (active_dot_of_mem (hS
        (hmem _ _ (hinj.ne hne) (clique_witness_all_edges a b c d i j hne)))).le)
      (fun i j hne => hp _ _ (hinj.ne hne))
  | wheel hub a b c d =>
    let g : Fin 4 → Fin 6 := ![a,b,c,d]
    obtain ⟨hinj,hn⟩ := wheel_witness_distinct hub a b c d hw
    have hnr : ∀ i : Fin 4, i≠i+1 := by decide
    have hrim (i : Fin 4) : sixCapEdge (g i) (g (i+1))∈S := by
      apply hmem _ _ (hinj.ne (hnr i))
      fin_cases i <;> simp [g,SixOverlapWitness.edges]
    let R := (univ : Finset (Fin 4)).image (fun i => sixCapEdge (g i) (g (i+1)))
    have hR : R⊆S := by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact hrim i
    have hRc : R.card=4 := by
      rw [show R=_ from rfl,Finset.card_image_of_injective _ (fourRimEdges_injective g hinj)]
      decide
    have hcross : (R∩E).Nonempty := by
      by_contra H
      have hd : Disjoint R E := by
        apply Finset.disjoint_left.mpr
        intro e he hE'
        exact H ⟨e,Finset.mem_inter.mpr ⟨he,hE'⟩⟩
      have hC := Finset.card_le_card (Finset.union_subset hR hES)
      rw [Finset.card_union_of_disjoint hd,hRc,hcE,hc] at hC
      omega
    obtain ⟨e,he⟩ := hcross
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).1
    have hcontact : ⟪v (g j),v (g (j+1))⟫=1/2 :=
      exact_dot_of_mem (hj.symm ▸ hE (Finset.mem_inter.mp he).2)
    refine impossible_four_wheel_with_contact (v hub) (v ∘ g) (hv hub) (fun i => hv (g i)) ?_
      (fun i j hij => hp _ _ (hinj.ne hij))
      (fun i => active_dot_of_mem (hS (hrim i))) j hcontact
    intro i
    refine ⟨(active_dot_of_mem (hS (hmem _ _ (hn i) ?_))).le,hp _ _ (hn i)⟩
    fin_cases i <;> simp [g,SixOverlapWitness.edges]

#print axioms cap_overlap_pairs_at_point21_of_eight_exact

theorem cap_overlap_pairs_at_point21_of_card_six {n : ℕ} (hn : n = 6)
    (v : Fin n → Pt) (hv : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ 1/2)
    (h8 : 8 ≤ ((univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ ⟪v p.1,v p.2⟫ = 1/2)).card) :
    ((univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ (0.21 : ℝ) < ⟪v p.1,v p.2⟫)).card ≤ 10 := by
  subst n
  have h8' : 8 ≤ (exactCapPairs v).card := by
    simpa only [exactCapPairs,sixCapAllEdges,Finset.filter_filter] using h8
  simpa only [capDotPairs,sixCapAllEdges,Finset.filter_filter] using
    cap_overlap_pairs_at_point21_of_eight_exact v hv hp h8'

end
end Erdos1084.PaperBUniform

