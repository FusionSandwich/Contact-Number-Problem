import PaperBUniform.SixOverlapWitness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The complement of eleven edges on six vertices has a vertex whose
neighbours reduce the overlap obstruction to four or five vertices. -/
namespace Erdos1084.PaperBUniform
open Finset BigOperators

private theorem sixCapEdge_swap (a b : Fin 6) : sixCapEdge a b=sixCapEdge b a := by
  simp [sixCapEdge,min_comm,max_comm]

private theorem sixCapEdge_at_inj : ∀ i : Fin 6, Function.Injective (sixCapEdge i) := by decide

private def missingNeighbors (M : Finset (Fin 6 × Fin 6)) (u : Fin 6) : Finset (Fin 6) :=
  univ.filter (fun v => sixCapEdge u v ∈ M)

private def missingIncidence (M : Finset (Fin 6 × Fin 6)) (u : Fin 6) :
    Finset (Fin 6 × Fin 6) := M.filter (fun e => u=e.1 ∨ u=e.2)

private def missingDegree (M : Finset (Fin 6 × Fin 6)) (u : Fin 6) : ℕ :=
  (missingNeighbors M u).card

def insideMissing (M : Finset (Fin 6 × Fin 6)) (A : Finset (Fin 6)) :
    Finset (Fin 6 × Fin 6) := M.filter (fun e => e.1∈A ∧ e.2∈A)

private theorem mem_missingNeighbors {M : Finset (Fin 6 × Fin 6)} {u v : Fin 6} :
    v ∈ missingNeighbors M u ↔ sixCapEdge u v ∈ M := by
  simp only [missingNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem missingNeighbors_no_self {M : Finset (Fin 6 × Fin 6)} (hM : M⊆sixCapAllEdges)
    (u : Fin 6) : u∉missingNeighbors M u := by
  intro hu
  have h := (Finset.mem_filter.mp (hM (mem_missingNeighbors.mp hu))).2
  simpa [sixCapEdge] using h

private theorem incidence_image (M : Finset (Fin 6 × Fin 6)) (hM : M⊆sixCapAllEdges) (u : Fin 6) :
    (missingNeighbors M u).image (sixCapEdge u)=missingIncidence M u := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_filter.mpr ⟨mem_missingNeighbors.mp hv,?_⟩
    rcases le_or_gt u v with h|h
    · exact Or.inl (by simp [sixCapEdge,min_eq_left h])
    · exact Or.inr (by simp [sixCapEdge,max_eq_left h.le])
  · intro h
    have hm := (Finset.mem_filter.mp h).1
    have he := (Finset.mem_filter.mp (hM hm)).2.le
    rcases (Finset.mem_filter.mp h).2 with h|h
    · have He : sixCapEdge u e.2=e := by
        rw [h]
        exact Prod.ext (min_eq_left he) (max_eq_right he)
      exact Finset.mem_image.mpr ⟨e.2,mem_missingNeighbors.mpr (He.symm ▸ hm),He⟩
    · have He : sixCapEdge u e.1=e := by
        rw [h]
        exact Prod.ext (min_eq_right he) (max_eq_left he)
      exact Finset.mem_image.mpr ⟨e.1,mem_missingNeighbors.mpr (He.symm ▸ hm),He⟩

private theorem card_missingIncidence (M : Finset (Fin 6 × Fin 6)) (hM : M⊆sixCapAllEdges) (u : Fin 6) :
    (missingIncidence M u).card=missingDegree M u := by
  rw [←incidence_image M hM u,Finset.card_image_of_injective _ (sixCapEdge_at_inj u)]
  rfl

private theorem sum_missingDegree (M : Finset (Fin 6 × Fin 6)) (hM : M⊆sixCapAllEdges) :
    (∑ i : Fin 6, missingDegree M i)=2*M.card := by
  classical
  have ht (e : Fin 6 × Fin 6) (he : e∈M) :
      (∑ i : Fin 6, if i=e.1 ∨ i=e.2 then (1:ℕ) else 0)=2 := by
    have hf : (univ : Finset (Fin 6)).filter (fun i => i=e.1 ∨ i=e.2) = {e.1,e.2} := by
      ext i
      simp
    have hn := ne_of_lt (Finset.mem_filter.mp (hM he)).2
    have H := Finset.sum_boole (R:=ℕ) (fun i : Fin 6 => i=e.1 ∨ i=e.2) Finset.univ
    simpa [hf,hn] using H
  calc
    _ = ∑ i : Fin 6, ∑ e∈M, if i=e.1 ∨ i=e.2 then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←card_missingIncidence M hM i]
      symm
      simpa [missingIncidence] using
        (Finset.sum_boole (R:=ℕ) (fun e => i=e.1 ∨ i=e.2) M)
    _ = ∑ e∈M, ∑ i : Fin 6, if i=e.1 ∨ i=e.2 then (1:ℕ) else 0 := by rw [Finset.sum_comm]
    _ = ∑ _e∈M, (2:ℕ) := Finset.sum_congr rfl ht
    _ = 2*M.card := by simp [Nat.mul_comm]

private theorem high_missing_has_low_neighbor (M : Finset (Fin 6 × Fin 6))
    (hM : M⊆sixCapAllEdges) (hc : M.card=4) (hpos : ∀ v, 1≤missingDegree M v) :
    ∃ h v : Fin 6, missingDegree M h=1 ∧ 2≤missingDegree M v ∧ sixCapEdge h v∈M := by
  classical
  let H := (univ : Finset (Fin 6)).filter (fun v => 2≤missingDegree M v)
  have hd : (∑ i : Fin 6, missingDegree M i)=8 := by rw [sum_missingDegree M hM,hc]
  have hin (v : Fin 6) : v∈H ↔ 2≤missingDegree M v := by simp [H]
  have Hcard : H.card≤2 := by
    have hlb (v : Fin 6) : 1 + (if v∈H then 1 else 0) ≤ missingDegree M v := by
      split_ifs with h
      · exact (hin v).mp h
      · simpa using hpos v
    have Hsum := Finset.sum_le_sum (s:=(univ : Finset (Fin 6))) (fun v _ => hlb v)
    rw [Finset.sum_add_distrib,hd] at Hsum
    have hf : (univ : Finset (Fin 6)).filter (fun v => v∈H)=H := by ext v; simp
    have hb := Finset.sum_boole (R:=ℕ) (fun v : Fin 6 => v∈H) Finset.univ
    rw [hf] at hb
    change (∑ v : Fin 6, if v∈H then (1:ℕ) else 0)=H.card at hb
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at Hsum
    rw [hb] at Hsum
    omega
  have Hnon : H.Nonempty := by
    by_contra H0
    have Hall (v : Fin 6) : missingDegree M v≤1 := by
      have h : ¬2≤missingDegree M v := fun hv => H0 ⟨v,(hin v).mpr hv⟩
      omega
    have Hsum := Finset.sum_le_sum (s:=(univ : Finset (Fin 6))) (fun v _ => Hall v)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hd] at Hsum
    omega
  obtain ⟨v,hv⟩ := Hnon
  have hhigh := (hin v).mp hv
  have Hnot : ¬ missingNeighbors M v ⊆ H := by
    intro Hsub
    have Herase : missingNeighbors M v ⊆ H.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨fun he => missingNeighbors_no_self hM v (he ▸ hw),Hsub hw⟩
    have Hcard' := Finset.card_le_card Herase
    rw [Finset.card_erase_of_mem hv] at Hcard'
    change 2≤(missingNeighbors M v).card at hhigh
    omega
  obtain ⟨h,hh,hhH⟩ := Finset.not_subset.mp Hnot
  have hl : missingDegree M h=1 := by
    have hnh : ¬ 2≤missingDegree M h := fun hl => hhH ((hin h).mpr hl)
    have hh1 := hpos h
    omega
  exact ⟨h,v,hl,hhigh,by rw [sixCapEdge_swap]; exact mem_missingNeighbors.mp hh⟩

theorem six_missing_neighborhood (M : Finset (Fin 6 × Fin 6))
    (hM : M⊆sixCapAllEdges) (hc : M.card=4) :
    ∃ (h : Fin 6) (A : Finset (Fin 6)), h∉A ∧
      (∀ v∈A,sixCapEdge h v ∉ M) ∧
      (A.card=5 ∧ (insideMissing M A).card≤4 ∨ A.card=4 ∧ (insideMissing M A).card≤2) := by
  classical
  by_cases hzero : ∃ h,missingDegree M h=0
  · obtain ⟨h,hh⟩ := hzero
    let A := (univ : Finset (Fin 6)).erase h
    have hA : A.card=5 := by rw [show A=_ from rfl,Finset.card_erase_of_mem (Finset.mem_univ _)] ; decide
    refine ⟨h,A,Finset.notMem_erase _ _,?_,Or.inl ⟨hA,?_⟩⟩
    · intro v _ hm
      have he : missingNeighbors M h=∅ := Finset.card_eq_zero.mp hh
      exact (Finset.notMem_empty v) (he ▸ mem_missingNeighbors.mpr hm)
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hc.le
  · have hp (v : Fin 6) : 1≤missingDegree M v := by
      have hn : missingDegree M v≠0 := fun H => hzero ⟨v,H⟩
      omega
    obtain ⟨h,v,hh,hv,hhv⟩ := high_missing_has_low_neighbor M hM hc hp
    have hn : h≠v := by
      intro he
      subst v
      exact missingNeighbors_no_self hM h (mem_missingNeighbors.mpr hhv)
    let A := ((univ : Finset (Fin 6)).erase h).erase v
    have hA : A.card=4 := by
      rw [show A=_ from rfl,Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ v⟩),Finset.card_erase_of_mem (Finset.mem_univ h)]
      decide
    have ht : missingNeighbors M h={v} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · exact (Finset.singleton_subset_iff.mpr (mem_missingNeighbors.mpr hhv))
      · simpa only [Finset.card_singleton,missingDegree] using! hh.le
    refine ⟨h,A,fun H => (Finset.mem_erase.mp (Finset.mem_erase.mp H).2).1 rfl,
      ?_,Or.inr ⟨hA,?_⟩⟩
    · intro w hw H
      have hmem := mem_missingNeighbors.mpr H
      rw [ht] at hmem
      exact (Finset.mem_erase.mp hw).1 (Finset.mem_singleton.mp hmem)
    · have hI : Disjoint (insideMissing M A) (missingIncidence M v) := by
        apply Finset.disjoint_left.mpr
        intro e he hI
        obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp he).2
        rcases (Finset.mem_filter.mp hI).2 with h|h
        · exact (Finset.mem_erase.mp h₁).1 h.symm
        · exact (Finset.mem_erase.mp h₂).1 h.symm
      have hsub : insideMissing M A ∪ missingIncidence M v ⊆ M :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hI,card_missingIncidence M hM,hc] at hcard
      omega

#print axioms six_missing_neighborhood
/-- Inside five vertices, at most four absent edges give a vertex with
at most one absent edge incident to it. -/
theorem five_inside_missing_neighborhood (M : Finset (Fin 6 × Fin 6)) (hM : M⊆sixCapAllEdges)
    (A : Finset (Fin 6)) (hA : A.card=5) (hcard : (insideMissing M A).card≤4) :
    ∃ u∈A, (∀ v∈A.erase u,sixCapEdge u v∉M) ∨
      ∃ w∈A.erase u, sixCapEdge u w∈M ∧
        ∀ v∈(A.erase u).erase w,sixCapEdge u v∉M := by
  classical
  let N := insideMissing M A
  have hN : N⊆sixCapAllEdges := (Finset.filter_subset _ _).trans hM
  have hs (u : Fin 6) : missingNeighbors N u ⊆ A := by
    intro v hv
    have H := (Finset.mem_filter.mp (mem_missingNeighbors.mp hv)).2
    rcases le_or_gt u v with h|h
    · simpa [sixCapEdge,max_eq_right h] using H.2
    · simpa [sixCapEdge,min_eq_right h.le] using H.1
  have hs' (u : Fin 6) (hu : u∉A) : missingDegree N u=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨v,hv⟩
    have H := (Finset.mem_filter.mp (mem_missingNeighbors.mp hv)).2
    rcases le_or_gt u v with h|h
    · exact hu (by simpa [sixCapEdge,min_eq_left h] using H.1)
    · exact hu (by simpa [sixCapEdge,max_eq_left h.le] using H.2)
  have hdt := sum_missingDegree N hN
  have hr : (∑ i∈A, missingDegree N i)=∑ i : Fin 6, missingDegree N i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hs' i hi)
  rw [←hr] at hdt
  have hl : ∃ u∈A,missingDegree N u≤1 := by
    by_contra hn
    push_neg at hn
    have H := Finset.sum_le_sum (s:=A) (fun i hi => show (2:ℕ)≤missingDegree N i from hn i hi)
    simp only [Finset.sum_const,nsmul_eq_mul,hA,hdt] at H
    change N.card≤4 at hcard
    omega
  obtain ⟨u,hu,hl⟩ := hl
  refine ⟨u,hu,?_⟩
  have hjoin (v : Fin 6) (hv : v∈A) (hm : sixCapEdge u v∈M) :
      v∈missingNeighbors N u := by
    apply mem_missingNeighbors.mpr
    apply Finset.mem_filter.mpr
    refine ⟨hm,?_⟩
    rcases le_or_gt u v with h|h
    · simpa [sixCapEdge,min_eq_left h,max_eq_right h] using And.intro hu hv
    · simpa [sixCapEdge,min_eq_right h.le,max_eq_left h.le] using And.intro hv hu
  by_cases hz : missingDegree N u=0
  · left
    intro v hv hm
    have he : missingNeighbors N u=∅ := Finset.card_eq_zero.mp hz
    have H := hjoin v (Finset.mem_erase.mp hv).2 hm
    rw [he] at H
    exact Finset.notMem_empty v H
  · right
    have hc' : missingDegree N u=1 := by omega
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc'
    have hmem : w∈missingNeighbors N u := by simp [hw]
    have hwA := hs u hmem
    have hne : w≠u := fun he => missingNeighbors_no_self hN u (he ▸ hmem)
    refine ⟨w,Finset.mem_erase.mpr ⟨hne,hwA⟩,
      (Finset.mem_filter.mp (mem_missingNeighbors.mp hmem)).1,?_⟩
    intro v hv hm
    have H := hjoin v (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2 hm
    rw [hw] at H
    exact (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp H)

theorem card_allInside_twice (A : Finset (Fin 6)) :
    2*(insideMissing sixCapAllEdges A).card=A.card*(A.card-1) := by
  classical
  let M := insideMissing sixCapAllEdges A
  have hM : M⊆sixCapAllEdges := Finset.filter_subset _ _
  have hn (u : Fin 6) : missingNeighbors M u = if u∈A then A.erase u else ∅ := by
    ext v
    simp only [mem_missingNeighbors,M,insideMissing,Finset.mem_filter,Finset.mem_univ,true_and,
      sixCapAllEdges,sixCapEdge]
    rcases le_or_gt u v with h|h
    · rw [min_eq_left h,max_eq_right h]
      by_cases h' : u∈A
      · simp only [h',if_pos,Finset.mem_erase,true_and]
        exact ⟨fun H => ⟨(ne_of_lt H.1).symm,H.2⟩,fun H => ⟨lt_of_le_of_ne h H.1.symm,H.2⟩⟩
      · simp [h']
    · have hne := ne_of_lt h
      rw [min_eq_right h.le,max_eq_left h.le]
      by_cases h' : u∈A
      · simp [h',hne,h]
      · simp [h']
  have hs (u : Fin 6) (hu : u∉A) : missingDegree M u=0 := by
    unfold missingDegree
    simp [hn u,hu]
  have ht (u : Fin 6) (hu : u∈A) : missingDegree M u=A.card-1 := by
    unfold missingDegree
    rw [hn u,if_pos hu,Finset.card_erase_of_mem hu]
  have hsum := sum_missingDegree M hM
  have hr : (∑ i∈A, missingDegree M i)=∑ i : Fin 6, missingDegree M i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hs i hi)
  rw [←hr] at hsum
  have H : (∑ i∈A, missingDegree M i)=∑ _i∈A, (A.card-1) := Finset.sum_congr rfl ht
  simp only [Finset.sum_const,nsmul_eq_mul] at H
  exact hsum.symm.trans H

#print axioms five_inside_missing_neighborhood
#print axioms card_allInside_twice

end Erdos1084.PaperBUniform
