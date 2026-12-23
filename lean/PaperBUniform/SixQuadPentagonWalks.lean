import PaperBUniform.SixQuadPentagonCensus
import PaperBUniform.SixQuadPentagonWalkGrid
import PaperBUniform.ShortTriangleOrbitAdmission
import PaperBCompletion.ActualOrbitLengthLowerBoundCore

/-! Identify the two literal boundary walks of the surviving graph.
Three bounded triangle turns orient the chain at vertex 5. The local
neighbour permutations then fix the turns on both remaining walks. -/
namespace Erdos1084.PaperBUniform

open Classical Chain3D Chain3D.PaperB PaperBCompletion
open SixQuadPentagonCensusGrid SixQuadPentagonWalkGrid

noncomputable section

variable {X : Finset Pt} {o : Pt}

abbrev QuadPentagonLabelling (v : Fin 6 ≃ ContactStarVertex X o) : Prop :=
  ∀ i j, quadPentagonEdge i j = true ↔ (contactShortGraph X o).Adj (v i) (v j)

private def Turn (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (a u b : Fin 6) : Prop :=
  ∃ (ha : (contactShortGraph X o).Adj (v u) (v a))
    (hb : (contactShortGraph X o).Adj (v u) (v b)),
    actualNeighborRotation hX (v u) ⟨v a,ha⟩ = ⟨v b,hb⟩

private theorem turn_unique_end {hX : UnitSeparated X} {v : Fin 6 ≃ ContactStarVertex X o}
    {a u b c : Fin 6} (h : Turn hX v a u b) (h' : Turn hX v a u c) : b = c := by
  obtain ⟨_,_,h₁⟩ := h
  obtain ⟨_,_,h₂⟩ := h'
  exact v.injective (congrArg Subtype.val (h₁.symm.trans h₂))

private theorem turn_unique_start {hX : UnitSeparated X} {v : Fin 6 ≃ ContactStarVertex X o}
    {a b u c : Fin 6} (h : Turn hX v a u c) (h' : Turn hX v b u c) : a = b := by
  obtain ⟨_,_,h₁⟩ := h
  obtain ⟨_,_,h₂⟩ := h'
  exact v.injective (congrArg Subtype.val ((actualNeighborRotation hX (v u)).injective (h₁.trans h₂.symm)))

private theorem turn_exists (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (a u : Fin 6) (ha : quadPentagonEdge u a = true) :
    ∃ b, quadPentagonEdge u b = true ∧ Turn hX v a u b := by
  let A : ActualShortNeighbor (v u) := ⟨v a,(hEdge u a).mp ha⟩
  let B := actualNeighborRotation hX (v u) A
  let b := v.symm B.val
  have hB : v b = B.val := v.apply_symm_apply _
  have hb : (contactShortGraph X o).Adj (v u) (v b) := by rw [hB]; exact B.property
  exact ⟨b,(hEdge u b).mpr hb,A.property,hb,Subtype.ext hB.symm⟩

private theorem turn_not_fixed {hX : UnitSeparated X} {v : Fin 6 ≃ ContactStarVertex X o}
    {u a b : Fin 6} (hb : (contactShortGraph X o).Adj (v u) (v b)) (hne : a ≠ b)
    (h : Turn hX v a u a) : False := by
  obtain ⟨ha,_,hRot⟩ := h
  let A : ActualShortNeighbor (v u) := ⟨v a,ha⟩
  let B : ActualShortNeighbor (v u) := ⟨v b,hb⟩
  have H := orbitLower_sameCycle_eq_fixed (actualNeighborRotation hX (v u)) A B hRot
    (actualNeighborRotation_sameCycle hX (v u) A B)
  exact hne (v.injective (congrArg Subtype.val H.symm))

private theorem turn_no_two_cycle {hX : UnitSeparated X} {v : Fin 6 ≃ ContactStarVertex X o}
    {u a b c : Fin 6} (hc : (contactShortGraph X o).Adj (v u) (v c))
    (hca : c ≠ a) (hcb : c ≠ b) (hab : Turn hX v a u b) (hba : Turn hX v b u a) : False := by
  obtain ⟨ha,hb,hAB⟩ := hab
  obtain ⟨_,_,hBA⟩ := hba
  let C : ActualShortNeighbor (v u) := ⟨v c,hc⟩
  rcases fourDart_neighbor_two_cycle_exhausts hX (v u)
    (⟨v a,ha⟩ : ActualShortNeighbor (v u)) ⟨v b,hb⟩ hAB hBA C with h | h
  · exact hca (v.injective (congrArg Subtype.val h))
  · exact hcb (v.injective (congrArg Subtype.val h))

private theorem complete_turn_two (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (u a b : Fin 6)
    (ha : quadPentagonEdge u a = true) (hb : quadPentagonEdge u b = true) (hne : a ≠ b)
    (hAll : ∀ j, quadPentagonEdge u j = true → j = a ∨ j = b) :
    Turn hX v a u b := by
  obtain ⟨j,hj,h⟩ := turn_exists hX v hEdge a u ha
  rcases hAll j hj with rfl | rfl
  · exact False.elim (turn_not_fixed ((hEdge u b).mp hb) hne h)
  · exact h

private theorem complete_turn_three (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (u a b c : Fin 6)
    (hb : quadPentagonEdge u b = true) (hc : quadPentagonEdge u c = true)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAll : ∀ j, quadPentagonEdge u j = true → j = a ∨ j = b ∨ j = c)
    (hAB : Turn hX v a u b) :
    Turn hX v b u c ∧ Turn hX v c u a := by
  have hBC : Turn hX v b u c := by
    obtain ⟨j,hj,h⟩ := turn_exists hX v hEdge b u hb
    rcases hAll j hj with rfl | rfl | rfl
    · exact False.elim (turn_no_two_cycle ((hEdge u c).mp hc) hac.symm hbc.symm hAB h)
    · exact False.elim (hab (turn_unique_start hAB h))
    · exact h
  refine ⟨hBC,?_⟩
  obtain ⟨j,hj,h⟩ := turn_exists hX v hEdge c u hc
  rcases hAll j hj with rfl | rfl | rfl
  · exact h
  · exact False.elim (hac (turn_unique_start hAB h))
  · exact False.elim (hbc (turn_unique_start hBC h))

private theorem complete_turn_four (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (u a b c d : Fin 6)
    (hd : quadPentagonEdge u d = true)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hAll : ∀ j, quadPentagonEdge u j = true → j = a ∨ j = b ∨ j = c ∨ j = d)
    (hAB : Turn hX v a u b) (hBC : Turn hX v b u c) (hCD : Turn hX v c u d) :
    Turn hX v d u a := by
  obtain ⟨j,hj,h⟩ := turn_exists hX v hEdge d u hd
  rcases hAll j hj with rfl | rfl | rfl | rfl
  · exact h
  · exact False.elim (had (turn_unique_start hAB h))
  · exact False.elim (hbd (turn_unique_start hBC h))
  · exact False.elim (hcd (turn_unique_start hCD h))

private theorem turn_of_dart_transition {hX : UnitSeparated X} {v : Fin 6 ≃ ContactStarVertex X o}
    {a u b : Fin 6} {ha : (contactShortGraph X o).Adj (v a) (v u)}
    {hb : (contactShortGraph X o).Adj (v u) (v b)}
    (h : actualFaceSuccessor hX (⟨(v a,v u),ha⟩ : ActualStarDart X o) = ⟨(v u,v b),hb⟩) :
    Turn hX v a u b := by
  refine ⟨ha.symm,hb,Subtype.ext ?_⟩
  let d : ActualStarDart X o := ⟨(v a,v u),ha⟩
  exact (congrArg Subtype.val (threeDart_actual_transition hX d)).trans
    (congrArg (fun e : ActualStarDart X o => e.snd) h)

private def TriangleTurns (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (a b c : Fin 6) : Prop :=
  Turn hX v c a b ∧ Turn hX v a b c ∧ Turn hX v b c a

private theorem triangle_turns_of_region (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (a b c : Fin 6) (hab : (contactShortGraph X o).Adj (v a) (v b))
    (hac : (contactShortGraph X o).Adj (v a) (v c)) (hbc : (contactShortGraph X o).Adj (v b) (v c))
    (h : actualDartRightRegion hX (⟨(v c,v a),hac.symm⟩ : ActualStarDart X o) =
      actualShortTriangleFace hX ⟨v a,v b,v c,hab,hac,hbc⟩) :
    TriangleTurns hX v a b c := by
  obtain ⟨h₀,h₁,h₂⟩ := short_triangle_dart_transitions hX ⟨v a,v b,v c,hab,hac,hbc⟩ h
  exact ⟨turn_of_dart_transition h₀,turn_of_dart_transition h₁,turn_of_dart_transition h₂⟩

private theorem two_orientations_of_triangle (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (a b c : Fin 6)
    (hab : quadPentagonEdge a b = true) (hac : quadPentagonEdge a c = true)
    (hbc : quadPentagonEdge b c = true) :
    TriangleTurns hX v a b c ∨ TriangleTurns hX v a c b := by
  let t : ActualShortTriangle X o := ⟨v a,v b,v c,(hEdge _ _).mp hab,(hEdge _ _).mp hac,(hEdge _ _).mp hbc⟩
  rcases threeDart_bounded_corner_transition hX t with ⟨_,hB⟩ | ⟨_,hC⟩
  · right
    have hFace : actualShortTriangleFace hX ⟨t.a,t.c,t.b,t.ac,t.ab,t.bc.symm⟩ =
        actualShortTriangleFace hX t := by
      apply triangle_face_eq_of_vertices_eq
      ext z
      simp only [triangleVertices,Finset.mem_insert,Finset.mem_singleton]
      tauto
    refine triangle_turns_of_region hX v a c b t.ac t.ab t.bc.symm ?_
    rw [hFace]
    exact hB
  · exact Or.inl (triangle_turns_of_region hX v a b c t.ab t.ac t.bc hC)

private theorem orient_quad_pentagon (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) :
    ∃ u : Fin 6 ≃ ContactStarVertex X o, QuadPentagonLabelling u ∧
      TriangleTurns hX u 5 3 2 ∧ TriangleTurns hX u 5 4 3 ∧ TriangleTurns hX u 5 0 4 := by
  have h₀ := two_orientations_of_triangle hX v hEdge 5 3 2 (by decide) (by decide) (by decide)
  have h₁ := two_orientations_of_triangle hX v hEdge 5 4 3 (by decide) (by decide) (by decide)
  have h₂ := two_orientations_of_triangle hX v hEdge 5 0 4 (by decide) (by decide) (by decide)
  rcases h₀ with hp | hp
  · have hq := h₁.resolve_right (fun h => (by decide : (2:Fin 6) ≠ 4) (turn_unique_start hp.1 h.1))
    have hr := h₂.resolve_right (fun h => (by decide : (3:Fin 6) ≠ 0) (turn_unique_start hq.1 h.1))
    exact ⟨v,hEdge,hp,hq,hr⟩
  · have hq := h₁.resolve_left (fun h => (by decide : (2:Fin 6) ≠ 4) (turn_unique_end hp.1 h.1))
    have hr := h₂.resolve_left (fun h => (by decide : (3:Fin 6) ≠ 0) (turn_unique_end hq.1 h.1))
    let e : Fin 6 ≃ Fin 6 := ⟨reflect,reflect,reflect_involutive,reflect_involutive⟩
    let u := e.trans v
    have hU : QuadPentagonLabelling u := by
      intro i j
      change quadPentagonEdge i j = true ↔ (contactShortGraph X o).Adj (v (reflect i)) (v (reflect j))
      rw [←reflect_preserves_edge i j]
      exact hEdge _ _
    exact ⟨u,hU,hr,hq,hp⟩

def quadPentagonDart (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (a b : Fin 6) (hab : quadPentagonEdge a b = true) : ActualStarDart X o :=
  ⟨(v a,v b),(hEdge a b).mp hab⟩

private theorem dart_transition_of_turn {hX : UnitSeparated X} {v : Fin 6 ≃ ContactStarVertex X o}
    (hEdge : QuadPentagonLabelling v) {a u b : Fin 6}
    (ha : quadPentagonEdge a u = true) (hb : quadPentagonEdge u b = true) (h : Turn hX v a u b) :
    actualFaceSuccessor hX (quadPentagonDart v hEdge a u ha) = quadPentagonDart v hEdge u b hb := by
  obtain ⟨_,_,hR⟩ := h
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl ((congrArg Subtype.val (threeDart_actual_transition hX
    (quadPentagonDart v hEdge a u ha))).symm.trans (congrArg Subtype.val hR))

def quadWalkDart (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (i : Fin 4) : ActualStarDart X o :=
  quadPentagonDart v hEdge (quadVertex i) (quadVertex (i+1)) (quad_walk_edge i)

def pentWalkDart (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (i : Fin 5) : ActualStarDart X o :=
  quadPentagonDart v hEdge (pentVertex i) (pentVertex (i+1)) (pent_walk_edge i)

def quadHubShortNeighbor (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (i : Fin 6) (hi : quadPentagonEdge 5 i = true) : ActualShortNeighbor (v 5) :=
  ⟨v i,(hEdge 5 i).mp hi⟩

def QuadPentagonHubTurn (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) : Prop :=
  actualNeighborRotation hX (v 5) (quadHubShortNeighbor v hEdge 0 (by decide)) =
    quadHubShortNeighbor v hEdge 2 (by decide)

/-- After a possible reflection, the quadrilateral `0521` and pentagon
`01234` follow the original actual face successor. -/
theorem six_quad_pentagon_boundary_walks (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5]) :
    ∃ (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v),
      (∀ i : Fin 4, actualFaceSuccessor hX (quadWalkDart v hEdge i) = quadWalkDart v hEdge (i+1)) ∧
      (∀ i : Fin 5, actualFaceSuccessor hX (pentWalkDart v hEdge i) = pentWalkDart v hEdge (i+1)) := by
  obtain ⟨w,hW⟩ := six_quad_pentagon_short_graph_shape hX hd he hMax hShape
  obtain ⟨v,hEdge,h₀,h₁,h₂⟩ := orient_quad_pentagon hX w hW
  have h₅₀₂ := complete_turn_four hX v hEdge 5 2 3 4 0 (by decide)
    (by decide) (by decide) (by decide) (by decide) h₀.1 h₁.1 h₂.1
  obtain ⟨h₀₄₁,h₀₁₅⟩ := complete_turn_three hX v hEdge 0 5 4 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₂.2.1
  obtain ⟨h₂₅₁,h₂₁₃⟩ := complete_turn_three hX v hEdge 2 3 5 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₀.2.2
  obtain ⟨h₃₂₄,_⟩ := complete_turn_three hX v hEdge 3 5 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₀.2.1
  obtain ⟨h₄₃₀,_⟩ := complete_turn_three hX v hEdge 4 5 3 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁.2.1
  have h₁₂₀ := complete_turn_two hX v hEdge 1 2 0 (by decide) (by decide) (by decide) (by decide)
  have h₁₀₂ := complete_turn_two hX v hEdge 1 0 2 (by decide) (by decide) (by decide) (by decide)
  refine ⟨v,hEdge,?_,?_⟩
  · intro i
    fin_cases i
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₅₀₂
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₂₅₁
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₁₂₀
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₀₁₅
  · intro i
    fin_cases i
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₁₀₂
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₂₁₃
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₃₂₄
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₄₃₀
    · exact dart_transition_of_turn hEdge (by decide) (by decide) h₀₄₁

#print axioms six_quad_pentagon_boundary_walks

private theorem boundary_cycle_equiv (hX : UnitSeparated X) {n : ℕ}
    (d : Fin (n+2) → ActualStarDart X o) (hd : Function.Injective d)
    (hStep : ∀ i, actualFaceSuccessor hX (d i) = d (i+1)) :
    ∃ f : ActualDartOrbit (o:=o) hX, ∃ e : Fin (n+2) ≃ ActualOrbitDart hX f,
      ∀ i, (e i).val = d i := by
  classical
  let f := actualDartOrbitClass hX (d 0)
  let S : Finset (ActualStarDart X o) := Finset.univ.image d
  have hClassIndex (k : ℕ) (hk : k < n+2) : actualDartOrbitClass hX (d ⟨k,hk⟩) = f := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let i : Fin (n+2) := ⟨k,by omega⟩
      have hi : i+1 = ⟨k+1,hk⟩ := Fin.ext (by
        rw [Fin.val_add,Fin.val_one]
        exact Nat.mod_eq_of_lt hk)
      rw [←hi,←hStep i,actualDartOrbitClass_successor]
      exact ih i.isLt
  have hClass (i : Fin (n+2)) : actualDartOrbitClass hX (d i) = f := hClassIndex i.val i.isLt
  have hClosed (a : ActualStarDart X o) (ha : a ∈ S) : actualFaceSuccessor hX a ∈ S := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    rw [hStep]
    exact Finset.mem_image.mpr ⟨i+1,Finset.mem_univ _,rfl⟩
  let g (i : Fin (n+2)) : ActualOrbitDart hX f := ⟨d i,hClass i⟩
  have hInjective : Function.Injective g := fun _ _ h => hd (congrArg Subtype.val h)
  have hSurjective : Function.Surjective g := by
    intro a
    have hMem : a.val ∈ S :=
      fourDart_sameCycle_mem_closed (actualFaceSuccessor hX) S (d 0)
        (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩) hClosed a.val
        (Quotient.exact a.property.symm)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hMem
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨f,Equiv.ofBijective g ⟨hInjective,hSurjective⟩,fun _ => rfl⟩

/-- The labelled walks enumerate the entire actual quadrilateral and
pentagon dart fibres. Sums over either face can use these enumerations. -/
theorem six_quad_pentagon_orbit_darts (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5]) :
    ∃ (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
      (q p : ActualDartOrbit (o:=o) hX)
      (eqQ : Fin 4 ≃ ActualOrbitDart hX q) (eqP : Fin 5 ≃ ActualOrbitDart hX p),
      (∀ i, (eqQ i).val = quadWalkDart v hEdge i) ∧
      (∀ i, (eqP i).val = pentWalkDart v hEdge i) ∧
      actualDartOrbitLength hX q = 4 ∧ actualDartOrbitLength hX p = 5 ∧
      QuadPentagonHubTurn hX v hEdge := by
  obtain ⟨v,hEdge,hQ,hP⟩ := six_quad_pentagon_boundary_walks hX hd he hMax hShape
  have hiQ : Function.Injective (quadWalkDart v hEdge) := by
    intro i j h
    exact quad_vertex_injective i j (v.injective (congrArg (fun d => d.toProd.1) h))
  have hiP : Function.Injective (pentWalkDart v hEdge) := by
    intro i j h
    exact pent_vertex_injective i j (v.injective (congrArg (fun d => d.toProd.1) h))
  obtain ⟨q,eqQ,hEqQ⟩ := boundary_cycle_equiv hX (n:=2) (quadWalkDart v hEdge) hiQ hQ
  obtain ⟨p,eqP,hEqP⟩ := boundary_cycle_equiv hX (n:=3) (pentWalkDart v hEdge) hiP hP
  refine ⟨v,hEdge,q,p,eqQ,eqP,hEqQ,hEqP,?_,?_,?_⟩
  · exact (Fintype.card_congr eqQ).symm.trans (Fintype.card_fin 4)
  · exact (Fintype.card_congr eqP).symm.trans (Fintype.card_fin 5)
  · obtain ⟨_,_,H⟩ := turn_of_dart_transition (v:=v) (a:=0) (u:=5) (b:=2) (hQ 0)
    exact H

#print axioms six_quad_pentagon_orbit_darts

end
end Erdos1084.PaperBUniform
