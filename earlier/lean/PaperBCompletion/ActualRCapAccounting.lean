import PaperBCompletion.ActualRCapAccountingGeometry
import PaperBCompletion.ActualRCapAccountingFinite
import Mathlib.Data.Fintype.Card

/-! Exact actual contact-only R-free area. The unordered convention i < j
is applied to a constructed enumeration of all original contact sites. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

abbrev ActualRCapIndex (X : Finset Pt) (o : Pt) := Fin (Fintype.card (ContactStarVertex X o))

def actualRCapEnumeration (X : Finset Pt) (o : Pt) :
    ActualRCapIndex X o ≃ ContactStarVertex X o := (Fintype.equivFin _).symm

def actualRCapUnion (X : Finset Pt) (o : Pt) : Set UnitDirections := ⋃ u : ContactStarVertex X o, actualRCap u

def actualRFree (X : Finset Pt) (o : Pt) : Set UnitDirections := (actualRCapUnion X o)ᶜ

def actualRCapPairLensSum (X : Finset Pt) (o : Pt) : ℝ :=
  finiteCapPairSum solidAngle (fun i => actualRCap (actualRCapEnumeration X o i))

def actualRShortPairs (X : Finset Pt) (o : Pt) : Finset (ActualRCapIndex X o × ActualRCapIndex X o) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧
    (contactShortGraph X o).Adj (actualRCapEnumeration X o p.1) (actualRCapEnumeration X o p.2))

theorem actual_R_cap_real_area {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    solidAngle.real (actualRCap u) = 2*Real.pi*(1-Real.sqrt (2/3)) := by
  apply unitCap_real_area _ (contactStarRay_norm u)
    (Real.sqrt (2/3)) (Real.sqrt_pos.2 (by norm_num))
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  nlinarith [Real.sqrt_nonneg (2/3 : ℝ)]

theorem actual_R_cap_enumerated_union (X : Finset Pt) (o : Pt) :
    (⋃ i : ActualRCapIndex X o, actualRCap (actualRCapEnumeration X o i)) = actualRCapUnion X o := by
  ext p
  simp only [actualRCapUnion,Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨actualRCapEnumeration X o i,hi⟩
  · rintro ⟨u,hu⟩
    obtain ⟨i,rfl⟩ := (actualRCapEnumeration X o).surjective u
    exact ⟨i,hu⟩

theorem actual_R_free_exact_account {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    solidAngle.real (actualRFree X o) = 4*Real.pi-
      (contactDeg X o : ℝ)*(2*Real.pi*(1-Real.sqrt (2/3)))+actualRCapPairLensSum X o := by
  let A : ActualRCapIndex X o → Set UnitDirections := fun i => actualRCap (actualRCapEnumeration X o i)
  have hM : ∀ i, MeasurableSet (A i) := fun i => (unitCap_isClosed _ _).measurableSet
  have hT : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → solidAngle (A i ∩ A j ∩ A k) = 0 := by
    intro i j k hij hik hjk
    exact actual_R_triple_null hX _ _ _
      (fun h => hij ((actualRCapEnumeration X o).injective h))
      (fun h => hik ((actualRCapEnumeration X o).injective h))
      (fun h => hjk ((actualRCapEnumeration X o).injective h))
  have H := finite_union_null_triples_account solidAngle _ A hM hT
  have hC : ∀ i, (solidAngle (A i)).toReal = 2*Real.pi*(1-Real.sqrt (2/3)) :=
    fun i => actual_R_cap_real_area _
  simp_rw [hC] at H
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  replace H := H.trans (congrArg
    (fun d : ℕ => (d : ℝ)*(2*Real.pi*(1-Real.sqrt (2/3)))) (contactStarVertex_card X o))
  change (solidAngle (⋃ i, actualRCap (actualRCapEnumeration X o i))).toReal+
    actualRCapPairLensSum X o = _ at H
  rw [actual_R_cap_enumerated_union] at H
  have hU : MeasurableSet (actualRCapUnion X o) :=
    MeasurableSet.iUnion (fun u => (unitCap_isClosed _ _).measurableSet)
  have hc := congrArg ENNReal.toReal (measure_add_measure_compl (μ := solidAngle) hU)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    solidAngle_univ,ENNReal.toReal_ofReal (by positivity)] at hc
  change (solidAngle (actualRCapUnion X o)).toReal+solidAngle.real (actualRFree X o)=4*Real.pi at hc
  linarith only [H,hc]

theorem actual_R_pair_sum_short_edges {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    actualRCapPairLensSum X o = ∑ p ∈ actualRShortPairs X o,
      lensClosed ⟪contactStarRay (actualRCapEnumeration X o p.1),
        contactStarRay (actualRCapEnumeration X o p.2)⟫ := by
  unfold actualRCapPairLensSum finiteCapPairSum actualRShortPairs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · have hne : actualRCapEnumeration X o i ≠ actualRCapEnumeration X o j :=
      fun h => (ne_of_lt hij) ((actualRCapEnumeration X o).injective h)
    by_cases hadj : (contactShortGraph X o).Adj (actualRCapEnumeration X o i) (actualRCapEnumeration X o j)
    · have H := actual_pair_lens_real_area _ _ (contactStarRay_norm _) (contactStarRay_norm _)
        hadj.2.le (contactStarRay_inner_le_half hX _ _ hne)
      simpa only [hij,hadj,and_self,ite_true,actualRCap,unitLens,Measure.real] using H
    · have H := actual_R_pair_null_of_not_short (actualRCapEnumeration X o i)
        (actualRCapEnumeration X o j) hadj hne
      simp only [hij,hadj,and_false,ite_true,ite_false,H,ENNReal.toReal_zero]
  · simp only [hij,false_and,ite_false]

theorem actual_R_free_short_edge_identity {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    solidAngle.real (actualRFree X o) = 4*Real.pi-
      (contactDeg X o : ℝ)*(2*Real.pi*(1-Real.sqrt (2/3)))+
      ∑ p ∈ actualRShortPairs X o, lensClosed
        ⟪contactStarRay (actualRCapEnumeration X o p.1),contactStarRay (actualRCapEnumeration X o p.2)⟫ := by
  rw [actual_R_free_exact_account hX,actual_R_pair_sum_short_edges hX]

theorem lensClosed_le_contact (b : ℝ) (hb : (1/3 : ℝ) ≤ b) (hb1 : b ≤ 1/2) :
    lensClosed b ≤ lensClosed (1/2) := by
  have hh : Real.arccos (1/2 : ℝ) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hs := Real.arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ 1/3)
    (by norm_num : (1/3 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)
  rw [hh,← lensRadius_double] at hs
  have hd : 0 < 2*lensRadius-Real.pi/3 := by linarith only [hs]
  have hbds := pair_angle_bounds b hb hb1
  have H := lens_angle_chord (Real.arccos b) hbds.1 hbds.2
  rw [Real.cos_arccos (by linarith : -1 ≤ b) (by linarith : b ≤ 1)] at H
  have hnn := lensClosed_nonneg (1/2) (by norm_num) le_rfl
  have hupper : lensClosed (1/2)*(2*lensRadius-Real.arccos b)/(2*lensRadius-Real.pi/3) ≤
      lensClosed (1/2) := by
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_nonneg hnn (sub_nonneg.mpr hbds.1)]
  exact H.trans hupper

theorem actual_R_free_edge_count_upper {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    solidAngle.real (actualRFree X o) ≤ 4*Real.pi-
      (contactDeg X o : ℝ)*(2*Real.pi*(1-Real.sqrt (2/3)))+
      ((actualRShortPairs X o).card : ℝ)*lensClosed (1/2) := by
  rw [actual_R_free_short_edge_identity hX]
  apply add_le_add_right
  have H : (∑ p ∈ actualRShortPairs X o, lensClosed
      ⟪contactStarRay (actualRCapEnumeration X o p.1),contactStarRay (actualRCapEnumeration X o p.2)⟫) ≤
      ∑ _p ∈ actualRShortPairs X o, lensClosed (1/2) := by
    apply Finset.sum_le_sum
    intro p hp
    have hadj := (Finset.mem_filter.mp hp).2.2
    exact lensClosed_le_contact _ hadj.2.le (contactStarRay_inner_le_half hX _ _ hadj.1)
  simpa only [Finset.sum_const,nsmul_eq_mul] using H

#print axioms actual_R_free_exact_account
#print axioms actual_R_pair_sum_short_edges
#print axioms actual_R_free_short_edge_identity
#print axioms actual_R_free_edge_count_upper
end
end Erdos1084.PaperBCompletion
