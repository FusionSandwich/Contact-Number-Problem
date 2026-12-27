import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

/-!
# Exact finite measure account for three hemispheres

These identities hold for any measurable sets, without an area/Girard
premise. The actual hemisphere sets and their actual lune measures are
registered separately. Nothing here declares a spherical area theorem.
-/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory

def hemisphereTriple {α : Type*} (A B C : Set α) : Set α := A ∩ B ∩ C
def hemisphereMajority {α : Type*} (A B C : Set α) : Set α :=
  (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)

theorem hemisphere_pair_indicator {α : Type*} (A B C : Set α) (p : α) :
    (A ∩ B).indicator (fun _ => (1 : ℝ)) p+
      (A ∩ C).indicator (fun _ => (1 : ℝ)) p+
      (B ∩ C).indicator (fun _ => (1 : ℝ)) p =
      (hemisphereMajority A B C).indicator (fun _ => (1 : ℝ)) p+
        2*(hemisphereTriple A B C).indicator (fun _ => (1 : ℝ)) p := by
  classical
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> by_cases hc : p ∈ C <;>
    norm_num [hemisphereTriple,hemisphereMajority,ha,hb,hc]

theorem hemisphere_majority_complement {α : Type*} (A B C : Set α) (f : α → α) (p : α)
    (ha : f p ∈ A ↔ p ∉ A) (hb : f p ∈ B ↔ p ∉ B) (hc : f p ∈ C ↔ p ∉ C) :
    f p ∈ hemisphereMajority A B C ↔ p ∉ hemisphereMajority A B C := by
  simp only [hemisphereMajority,mem_union,mem_inter_iff,ha,hb,hc]
  tauto

theorem hemisphere_pair_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B C : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    μ (A ∩ B)+μ (A ∩ C)+μ (B ∩ C) =
      μ (hemisphereMajority A B C)+2*μ (hemisphereTriple A B C) := by
  have hi1 : (A ∩ B) ∩ (A ∩ C) = hemisphereTriple A B C := by
    ext p
    simp [hemisphereTriple]
    tauto
  have hi2 : ((A ∩ B) ∪ (A ∩ C)) ∩ (B ∩ C) = hemisphereTriple A B C := by
    ext p
    simp [hemisphereTriple]
    tauto
  have h1 := measure_union_add_inter (μ := μ) (A ∩ B) (hA.inter hC)
  have h2 := measure_union_add_inter (μ := μ) ((A ∩ B) ∪ (A ∩ C)) (hB.inter hC)
  rw [hi1] at h1
  rw [hi2] at h2
  change μ (hemisphereMajority A B C)+μ (hemisphereTriple A B C) = _ at h2
  calc
    _ = (μ ((A ∩ B) ∪ (A ∩ C))+μ (hemisphereTriple A B C))+μ (B ∩ C) := by rw [h1]
    _ = (μ ((A ∩ B) ∪ (A ∩ C))+μ (B ∩ C))+μ (hemisphereTriple A B C) := by ac_rfl
    _ = (μ (hemisphereMajority A B C)+μ (hemisphereTriple A B C))+
        μ (hemisphereTriple A B C) := by rw [h2]
    _ = _ := by rw [two_mul]; ac_rfl

theorem finite_measure_union_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S T : Set α) (hT : MeasurableSet T) :
    (μ (S ∪ T)).toReal+(μ (S ∩ T)).toReal = (μ S).toReal+(μ T).toReal := by
  have hh := congrArg ENNReal.toReal (measure_union_add_inter (μ := μ) S hT)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hh
  exact hh

theorem hemisphere_pair_measure_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B C : Set α)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (μ (A ∩ B)).toReal+(μ (A ∩ C)).toReal+(μ (B ∩ C)).toReal =
      (μ (hemisphereMajority A B C)).toReal+2*(μ (hemisphereTriple A B C)).toReal := by
  have hi1 : (A ∩ B) ∩ (A ∩ C) = hemisphereTriple A B C := by
    ext p
    simp [hemisphereTriple]
    tauto
  have hi2 : ((A ∩ B) ∪ (A ∩ C)) ∩ (B ∩ C) = hemisphereTriple A B C := by
    ext p
    simp [hemisphereTriple]
    tauto
  have h1 := finite_measure_union_real μ (A ∩ B) (A ∩ C) (hA.inter hC)
  have h2 := finite_measure_union_real μ ((A ∩ B) ∪ (A ∩ C)) (B ∩ C) (hB.inter hC)
  rw [hi1] at h1
  rw [hi2] at h2
  change (μ (hemisphereMajority A B C)).toReal+(μ (hemisphereTriple A B C)).toReal = _ at h2
  linarith only [h1,h2]

#print axioms hemisphere_pair_indicator
#print axioms hemisphere_pair_measure
#print axioms hemisphere_pair_measure_real

end Erdos1084.PaperBCompletion
