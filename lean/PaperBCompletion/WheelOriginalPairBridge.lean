import PaperBCompletion.ActualShortGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-! Literal original pairs of an actual contact-star wheel.
No income, physical disk, mark set, or HubCreditGeometry is redefined.
The finite slot definitions and injection proof are exact renamed copies
of the earlier PaperBWheelGeometry development. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

/-- The original labels, not a supplied crystalline reconstruction. -/
theorem contactStar_pair_distance_sq {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) :
    ‖v.1-u.1‖^2=2-2*⟪contactStarRay u,contactStarRay v⟫ := by
  have hh := norm_sub_sq_real (contactStarRay v) (contactStarRay u)
  have he : contactStarRay v-contactStarRay u=v.1-u.1 := by dsimp [contactStarRay]; abel
  rw [he,contactStarRay_norm u,contactStarRay_norm v,real_inner_comm] at hh
  nlinarith only [hh]

theorem contactStar_pair_distorted {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) (h : ⟪contactStarRay u,contactStarRay v⟫<(1/2 : ℝ)) :
    1<‖v.1-u.1‖ := by
  have hh := contactStar_pair_distance_sq u v
  have hn := norm_nonneg (v.1-u.1)
  nlinarith only [hh,hn,h]

theorem contactStar_pair_ordinary {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) (h : (1/3 : ℝ)≤⟪contactStarRay u,contactStarRay v⟫) :
    ‖v.1-u.1‖^2≤(4/3 : ℝ) := by
  rw [contactStar_pair_distance_sq]
  linarith only [h]

theorem contactStar_pair_strong {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) (h : (3/8 : ℝ)<⟪contactStarRay u,contactStarRay v⟫) :
    ‖v.1-u.1‖^2<(5/4 : ℝ) := by
  rw [contactStar_pair_distance_sq]
  linarith only [h]

theorem contactStar_pair_single_exact {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) (h : ⟪contactStarRay u,contactStarRay v⟫=(11/27 : ℝ)) :
    ‖v.1-u.1‖^2=(32/27 : ℝ) := by
  rw [contactStar_pair_distance_sq,h]
  norm_num

/-- The paid centre o is a literal common contact of these original sites. -/
theorem contactStar_pair_original_data {X : Finset Pt} {o : Pt} (ho : o∈X)
    (u v : ContactStarVertex X o) :
    u.1∈X ∧ v.1∈X ∧ o∈X ∧ dist u.1 o=1 ∧ dist v.1 o=1 :=
  ⟨contactStarVertex_mem u,contactStarVertex_mem v,ho,contactStarVertex_dist u,contactStarVertex_dist v⟩

def wheelOriginalSlot : Fin 10 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5),(5,1)]

def wheelOriginalDirectedSlot (p : Fin 10 × Bool) : Fin 6 × Fin 6 :=
  if p.2 then wheelOriginalSlot p.1 else (wheelOriginalSlot p.1).swap

theorem wheelOriginalDirectedSlot_injective : Function.Injective wheelOriginalDirectedSlot := by decide

noncomputable def wheelOriginalDistortions {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) : Finset (Fin 10) := by
  classical
  exact Finset.univ.filter (fun i => 1<‖(v (wheelOriginalSlot i).2).1-(v (wheelOriginalSlot i).1).1‖)

def wheelOriginalOrderedPair {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (p : Fin 10 × Bool) : Pt × Pt :=
  ((v (wheelOriginalDirectedSlot p).1).1,(v (wheelOriginalDirectedSlot p).2).1)

noncomputable def wheelOriginalOrderedPairs {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) : Finset (Pt × Pt) := by
  classical
  exact (wheelOriginalDistortions v ×ˢ (Finset.univ : Finset Bool)).image (wheelOriginalOrderedPair v)

theorem wheelOriginalOrderedPair_injective {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (hinj : Function.Injective v) :
    Function.Injective (wheelOriginalOrderedPair v) := by
  intro p q hpq
  apply wheelOriginalDirectedSlot_injective
  apply Prod.ext
  · apply hinj
    apply Subtype.ext
    exact congrArg Prod.fst hpq
  · apply hinj
    apply Subtype.ext
    exact congrArg Prod.snd hpq

/-- Counting is exact on actual original ordered pairs even with shared endpoints. -/
theorem wheelOriginalOrderedPairs_card {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (hinj : Function.Injective v) :
    (wheelOriginalOrderedPairs v).card=(wheelOriginalDistortions v).card*2 := by
  classical
  rw [wheelOriginalOrderedPairs,Finset.card_image_of_injective _ (wheelOriginalOrderedPair_injective v hinj)]
  simp

/-- Every counted occurrence is a real original pair sharing paid centre o. -/
theorem wheelOriginalOrderedPairs_data {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (ho : o∈X)
    (hshort : ∀ i,(1/3 : ℝ)≤⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫)
    (p : Pt × Pt) (hp : p∈wheelOriginalOrderedPairs v) :
    p.1∈X ∧ p.2∈X ∧ o∈X ∧ dist p.1 o=1 ∧ dist p.2 o=1 ∧
      1<‖p.2-p.1‖ ∧ ‖p.2-p.1‖^2≤(4/3 : ℝ) := by
  classical
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hd := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
  have hs := contactStar_pair_ordinary (v (wheelOriginalSlot q.1).1) (v (wheelOriginalSlot q.1).2) (hshort q.1)
  rcases q with ⟨i,b⟩
  cases b
  · change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 1<‖(v (wheelOriginalSlot i).1).1-(v (wheelOriginalSlot i).2).1‖ ∧ ‖(v (wheelOriginalSlot i).1).1-(v (wheelOriginalSlot i).2).1‖^2≤(4/3 : ℝ)
    exact ⟨contactStarVertex_mem _,contactStarVertex_mem _,ho,contactStarVertex_dist _,contactStarVertex_dist _,
      by simpa only [norm_sub_rev] using hd,by simpa only [norm_sub_rev] using hs⟩
  · change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 1<‖(v (wheelOriginalSlot i).2).1-(v (wheelOriginalSlot i).1).1‖ ∧ ‖(v (wheelOriginalSlot i).2).1-(v (wheelOriginalSlot i).1).1‖^2≤(4/3 : ℝ)
    exact ⟨contactStarVertex_mem _,contactStarVertex_mem _,ho,contactStarVertex_dist _,contactStarVertex_dist _,hd,hs⟩

/-- This lower count is derived on the actual original set; no favorable
eligible-pair count or income premise is supplied. -/
theorem wheelOriginal_three_distortions_six_pairs {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (hinj : Function.Injective v)
    (hthree : 3≤(wheelOriginalDistortions v).card) : 6≤(wheelOriginalOrderedPairs v).card := by
  rw [wheelOriginalOrderedPairs_card v hinj]
  omega

#print axioms contactStar_pair_distance_sq
#print axioms wheelOriginalOrderedPairs_card
#print axioms wheelOriginalOrderedPairs_data
#print axioms wheelOriginal_three_distortions_six_pairs
end Erdos1084.PaperBCompletion
