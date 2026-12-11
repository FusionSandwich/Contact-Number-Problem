import PaperBUniform.SixOverlapDegrees

/-! A four-neighbour set with at most two absent edges contains a clean
triangle or a clean four-cycle. The latter is needed only when two absent
edges are disjoint. -/
namespace Erdos1084.PaperBUniform
open Finset
open Classical

private theorem sixCapEdge_eq_sorted {a b : Fin 6} (h : a≤b) : sixCapEdge a b=(a,b) := by
  simp [sixCapEdge,min_eq_left h,max_eq_right h]

private theorem sixCapEdge_eq_sorted_rev {a b : Fin 6} (h : a≤b) : sixCapEdge b a=(a,b) := by
  simp [sixCapEdge,min_eq_right h,max_eq_left h]

theorem sixCapEdge_in_all {a b : Fin 6} (hne : a≠b) : sixCapEdge a b∈sixCapAllEdges := by
  rcases lt_or_gt_of_ne hne with h|h
  · simp [sixCapAllEdges,sixCapEdge_eq_sorted h.le,h]
  · simp [sixCapAllEdges,sixCapEdge_eq_sorted_rev h.le,h]

theorem sixCapEdge_ne_iff {a b c d : Fin 6} :
    sixCapEdge a b = sixCapEdge c d → (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  intro h
  rcases le_or_gt a b with hab|hab <;> rcases le_or_gt c d with hcd|hcd
  · rw [sixCapEdge_eq_sorted hab,sixCapEdge_eq_sorted hcd] at h
    exact Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · rw [sixCapEdge_eq_sorted hab,sixCapEdge_eq_sorted_rev hcd.le] at h
    exact Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · rw [sixCapEdge_eq_sorted_rev hab.le,sixCapEdge_eq_sorted hcd] at h
    exact Or.inr ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
  · rw [sixCapEdge_eq_sorted_rev hab.le,sixCapEdge_eq_sorted_rev hcd.le] at h
    exact Or.inl ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩

private theorem sixCapEdge_support {A : Finset (Fin 6)} {a b : Fin 6}
    (ha : a∈A) (hb : b∈A) : (sixCapEdge a b).1∈A ∧ (sixCapEdge a b).2∈A := by
  rcases le_or_gt a b with h|h
  · simpa [sixCapEdge_eq_sorted h] using And.intro ha hb
  · simpa [sixCapEdge_eq_sorted_rev h.le] using And.intro hb ha

private theorem clique_of_three_clean (M : Finset (Fin 6 × Fin 6)) (h : Fin 6)
    (B : Finset (Fin 6)) (hn : h∉B) (hc : B.card=3)
    (hspoke : ∀ x ∈ B,sixCapEdge h x∉M)
    (hclean : ∀ x∈B,∀ y∈B,x≠y → sixCapEdge x y∉M) :
    ∃ w : SixOverlapWitness, w.valid ∧ Disjoint w.edges M := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  refine ⟨.clique h a b c,?_ ,Finset.disjoint_left.mpr ?_⟩
  · change (insert h ({a,b,c}:Finset (Fin 6))).card=4
    rw [Finset.card_insert_of_notMem hn,hc]
  · intro e he
    simp only [SixOverlapWitness.edges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hspoke _ (by simp)
    · exact hspoke _ (by simp)
    · exact hspoke _ (by simp)
    · exact hclean _ (by simp) _ (by simp) hab
    · exact hclean _ (by simp) _ (by simp) hac
    · exact hclean _ (by simp) _ (by simp) hbc

private theorem clique_of_incident_neighborhood (M : Finset (Fin 6 × Fin 6)) (h j : Fin 6)
    (A : Finset (Fin 6)) (hn : h∉A) (hj : j∈A) (hc : A.card=4)
    (hspoke : ∀ x∈A,sixCapEdge h x∉M)
    (hi : ∀ e∈insideMissing M A, j=e.1 ∨ j=e.2) :
    ∃ w : SixOverlapWitness, w.valid ∧ Disjoint w.edges M := by
  let B := A.erase j
  have hc' : B.card=3 := by rw [show B=_ from rfl,Finset.card_erase_of_mem hj,hc]
  refine clique_of_three_clean M h B (fun H => hn ((Finset.mem_erase.mp H).2)) hc'
    (fun x hx => hspoke x (Finset.mem_erase.mp hx).2) ?_
  intro x hx y hy _ he
  have hE := sixCapEdge_support (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2
  have H := hi _ (Finset.mem_filter.mpr ⟨he,hE⟩)
  have hb := sixCapEdge_support hx hy
  rcases H with h₁|h₂
  · exact (Finset.mem_erase.mp hb.1).1 h₁.symm
  · exact (Finset.mem_erase.mp hb.2).1 h₂.symm

theorem six_overlap_obstruction_of_four (M : Finset (Fin 6 × Fin 6)) (hM : M⊆sixCapAllEdges)
    (h : Fin 6) (A : Finset (Fin 6)) (hn : h∉A) (hc : A.card=4)
    (hspoke : ∀ x∈A,sixCapEdge h x∉M) (hinside : (insideMissing M A).card≤2) :
    ∃ w : SixOverlapWitness, w.valid ∧ Disjoint w.edges M := by
  by_cases hinc : ∃ j∈A, ∀ e∈insideMissing M A, j=e.1 ∨ j=e.2
  · obtain ⟨j,hj,hinc⟩ := hinc
    exact clique_of_incident_neighborhood M h j A hn hj hc hspoke hinc
  · let S := insideMissing M A
    have hn2 : S.card=2 := by
      by_contra H
      have H' : S.card=0 ∨ S.card=1 := by
        change S.card≤2 at hinside
        omega
      rcases H' with H'|H'
      · have he : S=∅ := Finset.card_eq_zero.mp H'
        have hA : A.Nonempty := Finset.card_pos.mp (by rw [hc]; decide)
        obtain ⟨j,hj⟩ := hA
        exact hinc ⟨j,hj,by intro e he'; rw [show insideMissing M A=S from rfl,he] at he'; simp at he'⟩
      · obtain ⟨e,he⟩ := Finset.card_eq_one.mp H'
        have heM : e∈S := by simp [he]
        have ha : e.1∈A := (Finset.mem_filter.mp heM).2.1
        exact hinc ⟨e.1,ha,by
          intro p hp
          change p∈S at hp
          rw [he,Finset.mem_singleton] at hp
          exact Or.inl (congrArg Prod.fst hp).symm⟩
    obtain ⟨p,q,hpq,hS⟩ := Finset.card_eq_two.mp hn2
    have hp : p∈S := by simp [hS]
    have hq : q∈S := by simp [hS]
    have hAp := (Finset.mem_filter.mp hp).2
    have hAq := (Finset.mem_filter.mp hq).2
    have hpl := (Finset.mem_filter.mp (hM (Finset.mem_filter.mp hp).1)).2
    have hql := (Finset.mem_filter.mp (hM (Finset.mem_filter.mp hq).1)).2
    have hpq₁ : p.1≠q.1 ∧ p.1≠q.2 := by
      constructor
      · intro he
        refine hinc ⟨p.1,hAp.1,?_⟩
        intro e he'
        change e∈S at he'
        rw [hS,Finset.mem_insert,Finset.mem_singleton] at he'
        rcases he' with rfl|rfl
        · exact Or.inl rfl
        · exact Or.inl he
      · intro he
        refine hinc ⟨p.1,hAp.1,?_⟩
        intro e he'
        change e∈S at he'
        rw [hS,Finset.mem_insert,Finset.mem_singleton] at he'
        rcases he' with rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr he
    have hpq₂ : p.2≠q.1 ∧ p.2≠q.2 := by
      constructor
      · intro he
        refine hinc ⟨p.2,hAp.2,?_⟩
        intro e he'
        change e∈S at he'
        rw [hS,Finset.mem_insert,Finset.mem_singleton] at he'
        rcases he' with rfl|rfl
        · exact Or.inr rfl
        · exact Or.inl he
      · intro he
        refine hinc ⟨p.2,hAp.2,?_⟩
        intro e he'
        change e∈S at he'
        rw [hS,Finset.mem_insert,Finset.mem_singleton] at he'
        rcases he' with rfl|rfl
        · exact Or.inr rfl
        · exact Or.inr he
    have hcross (x y : Fin 6) (hx : x=p.1 ∨ x=p.2) (hy : y=q.1 ∨ y=q.2) :
        sixCapEdge x y∉M := by
      intro hxy
      have hAx : x∈A := hx.elim (fun He => He.symm ▸ hAp.1) (fun He => He.symm ▸ hAp.2)
      have hAy : y∈A := hy.elim (fun He => He.symm ▸ hAq.1) (fun He => He.symm ▸ hAq.2)
      have hSS : sixCapEdge x y∈S := Finset.mem_filter.mpr ⟨hxy,sixCapEdge_support hAx hAy⟩
      rw [hS,Finset.mem_insert,Finset.mem_singleton] at hSS
      rcases hSS with hSS|hSS
      · change sixCapEdge x y=(p.1,p.2) at hSS
        rw [←sixCapEdge_eq_sorted hpl.le] at hSS
        have Hy := sixCapEdge_ne_iff hSS
        rcases hy with rfl|rfl <;> rcases Hy with Hy|Hy
        · exact hpq₂.1 Hy.2.symm
        · exact hpq₁.1 Hy.2.symm
        · exact hpq₂.2 Hy.2.symm
        · exact hpq₁.2 Hy.2.symm
      · change sixCapEdge x y=(q.1,q.2) at hSS
        rw [←sixCapEdge_eq_sorted hql.le] at hSS
        have Hx := sixCapEdge_ne_iff hSS
        rcases hx with rfl|rfl <;> rcases Hx with Hx|Hx
        · exact hpq₁.1 Hx.1
        · exact hpq₁.2 Hx.1
        · exact hpq₂.1 Hx.1
        · exact hpq₂.2 Hx.1
    refine ⟨.wheel h p.1 q.1 p.2 q.2,?_,Finset.disjoint_left.mpr ?_⟩
    · change (insert h ({p.1,q.1,p.2,q.2}:Finset (Fin 6))).card=5
      have hnot : h∉({p.1,q.1,p.2,q.2}:Finset (Fin 6)) := by
        intro hh
        apply hn
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl|rfl|rfl|rfl
        · exact hAp.1
        · exact hAq.1
        · exact hAp.2
        · exact hAq.2
      have h₂ : q.1 ≠ p.2 := hpq₂.1.symm
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_insert_of_notMem (by simp [hpq₁,ne_of_lt hpl]),
        Finset.card_insert_of_notMem (by simp [h₂,ne_of_lt hql]),
        Finset.card_insert_of_notMem (by simp [hpq₂.2]),Finset.card_singleton]
    · intro e he
      simp only [SixOverlapWitness.edges,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact hspoke _ hAp.1
      · exact hspoke _ hAq.1
      · exact hspoke _ hAp.2
      · exact hspoke _ hAq.2
      · exact hcross _ _ (Or.inl rfl) (Or.inl rfl)
      · rw [sixCapEdge,max_comm q.1 p.2,min_comm q.1 p.2]
        exact hcross _ _ (Or.inr rfl) (Or.inl rfl)
      · exact hcross _ _ (Or.inr rfl) (Or.inr rfl)
      · rw [sixCapEdge,max_comm q.2 p.1,min_comm q.2 p.1]
        exact hcross _ _ (Or.inl rfl) (Or.inr rfl)

#print axioms six_overlap_obstruction_of_four
private theorem endpoint_mem_inside {A : Finset (Fin 6)} {M : Finset (Fin 6 × Fin 6)} {a b : Fin 6}
    (hm : sixCapEdge a b∈insideMissing M A) : a∈A ∧ b∈A := by
  have H := (Finset.mem_filter.mp hm).2
  rcases le_or_gt a b with hab|hab
  · simpa [sixCapEdge_eq_sorted hab] using H
  · rw [sixCapEdge_eq_sorted_rev hab.le] at H
    exact ⟨H.2,H.1⟩

private theorem mk_insideMissing {A : Finset (Fin 6)} {M : Finset (Fin 6 × Fin 6)} {a b : Fin 6}
    (ha : a∈A) (hb : b∈A) (hm : sixCapEdge a b∈M) : sixCapEdge a b∈insideMissing M A :=
  Finset.mem_filter.mpr ⟨hm,sixCapEdge_support ha hb⟩

private theorem inside_all_subset_of_no_clean_edge {A B : Finset (Fin 6)} {M : Finset (Fin 6 × Fin 6)}
    (hAB : B⊆A) (hn : ¬∃ x∈B,∃ y∈B,x≠y ∧ sixCapEdge x y∉M) :
    insideMissing sixCapAllEdges B ⊆ insideMissing M A := by
  push_neg at hn
  intro e he
  have H := Finset.mem_filter.mp he
  have hel := (Finset.mem_filter.mp H.1).2
  have hre : sixCapEdge e.1 e.2=e := by
    exact Prod.ext (min_eq_left hel.le) (max_eq_right hel.le)
  have hm := hn e.1 H.2.1 e.2 H.2.2 (ne_of_lt hel)
  rw [hre] at hm
  exact Finset.mem_filter.mpr ⟨hm,hAB H.2.1,hAB H.2.2⟩

private theorem clique_of_thin_star (M : Finset (Fin 6 × Fin 6)) (h u x y : Fin 6)
    (A : Finset (Fin 6)) (hn : h∉A) (hu : u∈A) (hx : x∈A.erase u) (hy : y∈A.erase u) (hxy : x≠y)
    (hspoke : ∀ v∈A,sixCapEdge h v∉M)
    (hux : sixCapEdge u x∉M) (huy : sixCapEdge u y∉M) (hxy' : sixCapEdge x y∉M) :
    ∃ w : SixOverlapWitness, w.valid ∧ Disjoint w.edges M := by
  have hx' := Finset.mem_erase.mp hx
  have hy' := Finset.mem_erase.mp hy
  refine ⟨.clique h u x y,?_,Finset.disjoint_left.mpr ?_⟩
  · change (insert h (insert u (insert x ({y}:Finset (Fin 6))))).card=4
    have hh : h∉({u,x,y}:Finset (Fin 6)) := by
      intro hp
      apply hn
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact hu
      · exact hx'.2
      · exact hy'.2
    rw [Finset.card_insert_of_notMem hh,
      Finset.card_insert_of_notMem (by simp [hx'.1.symm,hy'.1.symm]),
      Finset.card_insert_of_notMem (by simp [hxy]),Finset.card_singleton]
  · intro e he
    simp only [SixOverlapWitness.edges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hspoke _ hu
    · exact hspoke _ hx'.2
    · exact hspoke _ hy'.2
    · exact hux
    · exact huy
    · exact hxy'

theorem six_overlap_obstruction_of_five (M : Finset (Fin 6 × Fin 6)) (hM : M⊆sixCapAllEdges)
    (h : Fin 6) (A : Finset (Fin 6)) (hn : h∉A) (hA : A.card=5)
    (hspoke : ∀ x∈A,sixCapEdge h x∉M) (hinside : (insideMissing M A).card≤4) :
    ∃ w : SixOverlapWitness, w.valid ∧ Disjoint w.edges M := by
  obtain ⟨u,hu,H⟩ := five_inside_missing_neighborhood M hM A hA hinside
  let B := A.erase u
  have hB : B.card=4 := by rw [show B=_ from rfl,Finset.card_erase_of_mem hu,hA]
  have hBA : B⊆A := Finset.erase_subset _ _
  rcases H with H|⟨v,hv,hmv,H⟩
  · have hex : ∃ x∈B,∃ y∈B,x≠y ∧ sixCapEdge x y∉M := by
      by_contra hz
      have hs := Finset.card_le_card (inside_all_subset_of_no_clean_edge hBA hz)
      have h := card_allInside_twice B
      rw [hB] at h
      omega
    obtain ⟨x,hx,y,hy,hxy,Hxy⟩ := hex
    exact clique_of_thin_star M h u x y A hn hu hx hy hxy hspoke (H x hx) (H y hy) Hxy
  · let C := B.erase v
    have hC : C.card=3 := by rw [show C=_ from rfl,Finset.card_erase_of_mem hv,hB]
    have hCB : C⊆B := Finset.erase_subset _ _
    have hCA := hCB.trans hBA
    by_cases hex : ∃ x∈C,∃ y∈C,x≠y ∧ sixCapEdge x y∉M
    · obtain ⟨x,hx,y,hy,hxy,Hxy⟩ := hex
      exact clique_of_thin_star M h u x y A hn hu (hCB hx) (hCB hy) hxy hspoke (H x hx) (H y hy) Hxy
    · have hs := inside_all_subset_of_no_clean_edge hCA hex
      let F := insideMissing sixCapAllEdges C
      have hF : F.card=3 := by
        have h := card_allInside_twice C
        rw [hC] at h
        change 2*F.card=3*(3-1) at h
        omega
      have huv : u≠v := (Finset.mem_erase.mp hv).1.symm
      have huC : u∉C := fun h => Finset.notMem_erase _ _ (hCB h)
      have hvC : v∉C := Finset.notMem_erase _ _
      have hnot : sixCapEdge u v∉F := fun hm => hvC (endpoint_mem_inside hm).2
      have hsub : insert (sixCapEdge u v) F ⊆ insideMissing M A :=
        Finset.insert_subset_iff.mpr ⟨mk_insideMissing hu (hBA hv) hmv,hs⟩
      have heq : insert (sixCapEdge u v) F = insideMissing M A :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hnot,hF]; exact hinside)
      have hvr (x : Fin 6) (hx : x∈C) : sixCapEdge v x∉M := by
        intro hmx
        have hne : v≠x := fun he => hvC (he ▸ hx)
        have hm := mk_insideMissing (hBA hv) (hCA hx) hmx
        rw [←heq,Finset.mem_insert] at hm
        rcases hm with hem|hm
        · rcases sixCapEdge_ne_iff hem with hEq|hEq
          · exact huv hEq.1.symm
          · exact huC (hEq.2 ▸ hx)
        · exact hvC (endpoint_mem_inside hm).1
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1<C.card by omega)
      have hux : u≠x := fun hc => huC (hc ▸ hx)
      have huy : u≠y := fun hc => huC (hc ▸ hy)
      have hvx : v≠x := fun hc => hvC (hc ▸ hx)
      have hvy : v≠y := fun hc => hvC (hc ▸ hy)
      have hxv : x≠v := hvx.symm
      have hnot : h∉({u,x,v,y}:Finset (Fin 6)) := by
        intro hh
        apply hn
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl|rfl|rfl|rfl
        · exact hu
        · exact hCA hx
        · exact hBA hv
        · exact hCA hy
      refine ⟨.wheel h u x v y,?_,Finset.disjoint_left.mpr ?_⟩
      · change (insert h ({u,x,v,y}:Finset (Fin 6))).card=5
        rw [Finset.card_insert_of_notMem hnot,Finset.card_insert_of_notMem (by simp [hux,huv,huy]),
          Finset.card_insert_of_notMem (by simp [hxv,hxy]),
          Finset.card_insert_of_notMem (by simp [hvy]),Finset.card_singleton]
      · intro e he
        simp only [SixOverlapWitness.edges,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact hspoke _ hu
        · exact hspoke _ (hCA hx)
        · exact hspoke _ (hBA hv)
        · exact hspoke _ (hCA hy)
        · exact H _ hx
        · rw [sixCapEdge,min_comm x v,max_comm x v]
          exact hvr _ hx
        · exact hvr _ hy
        · rw [sixCapEdge,min_comm y u,max_comm y u]
          exact H _ hy

theorem six_overlap_obstruction (M : Finset (Fin 6 × Fin 6))
    (hM : M⊆sixCapAllEdges) (hc : M.card=4) :
    ∃ w : SixOverlapWitness, w.valid ∧ Disjoint w.edges M := by
  obtain ⟨h,A,hn,hspoke,hA|hA⟩ := six_missing_neighborhood M hM hc
  · exact six_overlap_obstruction_of_five M hM h A hn hA.1 hspoke hA.2
  · exact six_overlap_obstruction_of_four M hM h A hn hA.1 hspoke hA.2

#print axioms six_overlap_obstruction

end Erdos1084.PaperBUniform
