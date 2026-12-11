import PaperBCompletion.ActualConeClippingZero
import Mathlib.Data.List.Basic

/-! An actual finite sign-dispatch emitter. Its union is proved exactly the
clipped cone for every sign pattern; no mesh or triangulation premise occurs. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def coneClipTripleCone (t : V × V × V) : Set V :=
  nonnegativeThreeCone t.1 t.2.1 t.2.2

def coneClipEmittedUnion : List (V × V × V) → Set V
  | [] => ∅
  | t::ts => coneClipTripleCone t ∪ coneClipEmittedUnion ts

def coneClipEmitPositive (L : V →ₗ[ℝ] ℝ) (a b c : V) : List (V × V × V) :=
  if 0≤L b then
    if 0≤L c then [(a,b,c)]
    else if 0<L b then
      [(a,b,coneClipCrossing L a c),(b,coneClipCrossing L a c,coneClipCrossing L b c)]
    else [(a,b,coneClipCrossing L a c)]
  else if 0<L c then
    [(a,c,coneClipCrossing L a b),(c,coneClipCrossing L a b,coneClipCrossing L c b)]
  else if L c=0 then [(a,c,coneClipCrossing L a b)]
  else [(a,coneClipCrossing L a b,coneClipCrossing L a c)]

def coneClipEmit (L : V →ₗ[ℝ] ℝ) (a b c : V) : List (V × V × V) :=
  if 0<L a then coneClipEmitPositive L a b c
  else if 0<L b then coneClipEmitPositive L b a c
  else if 0<L c then coneClipEmitPositive L c a b
  else [(coneClipZeroGenerator L a,coneClipZeroGenerator L b,coneClipZeroGenerator L c)]

theorem coneClipEmitPositive_union (L : V →ₗ[ℝ] ℝ) (a b c : V) (ha : 0<L a) :
    coneClipEmittedUnion (coneClipEmitPositive L a b c)=
      nonnegativeThreeCone a b c ∩ {p | 0≤L p} := by
  by_cases hb0 : 0≤L b
  · by_cases hc0 : 0≤L c
    · simpa only [coneClipEmitPositive,if_pos hb0,if_pos hc0,coneClipEmittedUnion,
        coneClipTripleCone,Set.union_empty] using
        (nonnegativeThreeCone_clip_nonneg L a b c ha.le hb0 hc0).symm
    · have hc : L c<0 := lt_of_not_ge hc0
      by_cases hb : 0<L b
      · simpa only [coneClipEmitPositive,if_pos hb0,if_neg hc0,if_pos hb,
          coneClipEmittedUnion,coneClipTripleCone,Set.union_empty] using
          (nonnegativeThreeCone_clip_two_pos L a b c ha hb hc).symm
      · have hbz : L b=0 := le_antisymm (le_of_not_gt hb) hb0
        simpa only [coneClipEmitPositive,if_pos hb0,if_neg hc0,if_neg hb,
          coneClipEmittedUnion,coneClipTripleCone,Set.union_empty] using
          (nonnegativeThreeCone_clip_pos_zero_neg L a b c ha hbz hc).symm
  · have hb : L b<0 := lt_of_not_ge hb0
    by_cases hc : 0<L c
    · have H := (nonnegativeThreeCone_clip_two_pos L a c b ha hc hb).symm
      rw [←nonnegativeThreeCone_swap_last a b c] at H
      simpa only [coneClipEmitPositive,if_neg hb0,if_pos hc,
        coneClipEmittedUnion,coneClipTripleCone,Set.union_empty] using H
    · by_cases hcz : L c=0
      · have H := (nonnegativeThreeCone_clip_pos_zero_neg L a c b ha hcz hb).symm
        rw [←nonnegativeThreeCone_swap_last a b c] at H
        simpa only [coneClipEmitPositive,if_neg hb0,if_neg hc,if_pos hcz,
          coneClipEmittedUnion,coneClipTripleCone,Set.union_empty] using H
      · have hcn : L c<0 := lt_of_le_of_ne (le_of_not_gt hc) hcz
        simpa only [coneClipEmitPositive,if_neg hb0,if_neg hc,if_neg hcz,
          coneClipEmittedUnion,coneClipTripleCone,Set.union_empty] using
          (nonnegativeThreeCone_clip_one_pos L a b c ha hb hcn).symm

theorem coneClipEmit_union (L : V →ₗ[ℝ] ℝ) (a b c : V) :
    coneClipEmittedUnion (coneClipEmit L a b c)=
      nonnegativeThreeCone a b c ∩ {p | 0≤L p} := by
  by_cases ha : 0<L a
  · simpa only [coneClipEmit,if_pos ha] using coneClipEmitPositive_union L a b c ha
  · by_cases hb : 0<L b
    · have H := coneClipEmitPositive_union L b a c hb
      rw [←nonnegativeThreeCone_swap_first a b c] at H
      simpa only [coneClipEmit,if_neg ha,if_pos hb] using H
    · by_cases hc : 0<L c
      · have H := coneClipEmitPositive_union L c a b hc
        rw [←nonnegativeThreeCone_rotate a b c] at H
        simpa only [coneClipEmit,if_neg ha,if_neg hb,if_pos hc] using H
      · simpa only [coneClipEmit,if_neg ha,if_neg hb,if_neg hc,coneClipEmittedUnion,
          coneClipTripleCone,Set.union_empty] using
          (nonnegativeThreeCone_clip_nonpos L a b c
            (le_of_not_gt ha) (le_of_not_gt hb) (le_of_not_gt hc)).symm

theorem coneClipEmitPositive_length (L : V →ₗ[ℝ] ℝ) (a b c : V) :
    (coneClipEmitPositive L a b c).length≤2 := by
  unfold coneClipEmitPositive
  split_ifs <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem coneClipEmit_length (L : V →ₗ[ℝ] ℝ) (a b c : V) :
    (coneClipEmit L a b c).length≤2 := by
  unfold coneClipEmit
  split_ifs
  · exact coneClipEmitPositive_length L a b c
  · exact coneClipEmitPositive_length L b a c
  · exact coneClipEmitPositive_length L c a b
  · simp only [List.length_cons,List.length_nil]
    decide

theorem coneClipEmittedUnion_append (xs ys : List (V × V × V)) :
    coneClipEmittedUnion (xs++ys)=coneClipEmittedUnion xs ∪ coneClipEmittedUnion ys := by
  induction xs with
  | nil => simp [coneClipEmittedUnion]
  | cons t ts ih =>
    change coneClipTripleCone t ∪ coneClipEmittedUnion (ts++ys)=
      (coneClipTripleCone t ∪ coneClipEmittedUnion ts) ∪ coneClipEmittedUnion ys
    rw [ih]
    exact (Set.union_assoc _ _ _).symm

def coneClipEmitList (L : V →ₗ[ℝ] ℝ) (ts : List (V × V × V)) : List (V × V × V) :=
  ts.flatMap (fun t => coneClipEmit L t.1 t.2.1 t.2.2)

theorem coneClipEmitList_union (L : V →ₗ[ℝ] ℝ) (ts : List (V × V × V)) :
    coneClipEmittedUnion (coneClipEmitList L ts)=
      coneClipEmittedUnion ts ∩ {p | 0≤L p} := by
  induction ts with
  | nil => simp [coneClipEmitList,coneClipEmittedUnion]
  | cons t ts ih =>
    change coneClipEmittedUnion ((coneClipEmit L t.1 t.2.1 t.2.2)++coneClipEmitList L ts)=_
    rw [coneClipEmittedUnion_append,coneClipEmit_union,ih]
    change (coneClipTripleCone t ∩ {p | 0≤L p}) ∪
      (coneClipEmittedUnion ts ∩ {p | 0≤L p})=
        (coneClipTripleCone t ∪ coneClipEmittedUnion ts) ∩ {p | 0≤L p}
    exact (Set.union_inter_distrib_right _ _ _).symm

theorem coneClipEmittedUnion_mem (ts : List (V × V × V)) (p : V) :
    p∈coneClipEmittedUnion ts ↔ ∃t∈ts,p∈coneClipTripleCone t := by
  induction ts with
  | nil => simp [coneClipEmittedUnion]
  | cons t ts ih =>
    change (p∈coneClipTripleCone t ∨ p∈coneClipEmittedUnion ts) ↔
      ∃r∈t::ts,p∈coneClipTripleCone r
    constructor
    · rintro (hp|hp)
      · exact ⟨t,by simp,hp⟩
      · obtain ⟨r,hr,hp⟩ := ih.mp hp
        exact ⟨r,List.mem_cons_of_mem _ hr,hp⟩
    · rintro ⟨r,hr,hp⟩
      rcases List.mem_cons.mp hr with hr|hr
      · left
        simpa only [hr] using hp
      · right
        exact ih.mpr ⟨r,hr,hp⟩

theorem coneClipEmit_member_subset (L : V →ₗ[ℝ] ℝ) (a b c : V) (t : V × V × V)
    (ht : t∈coneClipEmit L a b c) :
    coneClipTripleCone t ⊆ nonnegativeThreeCone a b c ∩ {p | 0≤L p} := by
  intro p hp
  have H := (coneClipEmittedUnion_mem (coneClipEmit L a b c) p).mpr ⟨t,ht,hp⟩
  rw [coneClipEmit_union] at H
  exact H

#print axioms coneClipEmit_union
#print axioms coneClipEmit_length
#print axioms coneClipEmitList_union
#print axioms coneClipEmit_member_subset
end
end Erdos1084.PaperBCompletion
