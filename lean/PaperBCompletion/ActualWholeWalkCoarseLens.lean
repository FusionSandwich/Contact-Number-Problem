import PaperBCompletion.ActualWholeWalkFreeArea
import PaperBCompletion.ActualSparseLocalPricesNumerics
import PaperBCompletion.ActualOrbitLengthLowerBound

/-! Actual per-original-walk coarse lens income and area lower bounds.
The endpoint lens formula and its proved geometric upper bound are REUSED.
No polygon triangulation, favorable area, or admitted price is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actualWholeWalk_side_income_weighted (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) :
    actualRegionRShortSideIncome hX F=
      ∑e : ActualSubdivisionOriginalEdge X o,
        (lensClosed ⟪contactStarRay (actualSubdivisionOriginalDart e).fst,
          contactStarRay (actualSubdivisionOriginalDart e).snd⟫/2)*
            (actualWholeWalkEdgeWeight hX e F:ℝ) := by
  classical
  have H : (∑p∈actualRShortPairs X o,actualRShortPairRegionIncome hX F p)=
      ∑e : ActualSubdivisionOriginalEdge X o,actualRShortPairRegionIncome hX F e.val :=
    Finset.sum_subtype (F:=inferInstance) (actualRShortPairs X o) (fun _=>Iff.rfl)
      (actualRShortPairRegionIncome hX F)
  change (∑p∈actualRShortPairs X o,actualRShortPairRegionIncome hX F p)=_
  rw [H]
  apply Finset.sum_congr rfl
  intro e _
  simp only [actualRShortPairRegionIncome,dif_pos e.property,actualWholeWalkEdgeWeight_cast,
    actualRShortPairDart,actualSubdivisionOriginalDart] <;> first | rfl | (push_cast; rfl) | (congr 1) | (congr; simp)

theorem actualWholeWalk_side_income_le_contact_lens (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) :
    actualRegionRShortSideIncome hX F≤(actualWholeWalkLength hX F:ℝ)*lensClosed (1/2)/2 := by
  rw [actualWholeWalk_side_income_weighted]
  calc
    _≤∑e : ActualSubdivisionOriginalEdge X o,
        (lensClosed (1/2)/2)*(actualWholeWalkEdgeWeight hX e F:ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      let d := actualSubdivisionOriginalDart e
      have H := lensClosed_le_contact ⟪contactStarRay d.fst,contactStarRay d.snd⟫ d.adj.2.le
        (contactStarRay_inner_le_half hX d.fst d.snd d.adj.1)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right H (by norm_num))
        (Nat.cast_nonneg _)
    _=(lensClosed (1/2)/2)*(actualWholeWalkLength hX F:ℝ) := by
      simp only [actualWholeWalkLength,Nat.cast_sum,Finset.mul_sum]
    _=_ := by ring

theorem actualWholeWalk_Rfree_coarse_upper (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)≤Real.sqrt (2/3)*solidAngle.real F.val-
      ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
      (actualWholeWalkLength hX F:ℝ)*lensClosed (1/2)/2 := by
  have H := actualWholeWalk_Rfree_exact hX hconn F
  have HI := actualWholeWalk_side_income_le_contact_lens hX F
  linarith only [H,HI]

private theorem coarse_baseline_identity (A m : ℝ) :
    Real.sqrt (2/3)*A-(m-2)*Real.pi*(1-Real.sqrt (2/3))+m*lensClosed (1/2)/2=
      Real.sqrt (2/3)*(A-(m-2)*(3*Real.arccos (1/3)-Real.pi))-(m-3)*lensClosed (1/2) := by
  simp only [sparse_contact_lens_formula]
  rw [←lensRadius_double]
  ring

/-- All closed-cap and repeated-edge geometry is already derived. The
nonnegative actual free area now supplies the lower-area inequality. -/
theorem actualWholeWalk_area_excess_lower (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    ((actualWholeWalkLength hX F:ℝ)-3)*lensClosed (1/2)≤
      Real.sqrt (2/3)*(solidAngle.real F.val-
        ((actualWholeWalkLength hX F:ℝ)-2)*(3*Real.arccos (1/3)-Real.pi)) := by
  have H := actualWholeWalk_Rfree_coarse_upper hX hconn F
  rw [coarse_baseline_identity] at H
  have HZ : 0≤solidAngle.real (F.val∩actualRFree X o) := ENNReal.toReal_nonneg
  linarith only [H,HZ]

theorem actualWholeWalk_area_ge_triangle_baseline (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) (F : ActualComplementaryFace X o) :
    ((actualWholeWalkLength hX F:ℝ)-2)*(3*Real.arccos (1/3)-Real.pi)≤solidAngle.real F.val := by
  have hm : 3≤actualWholeWalkLength hX F := by
    rw [actualWholeWalkLength_eq_orbitLength hX hconn F]
    exact actualDartOrbitLength_ge_three hX hconn hfour _
  have hmR : (3:ℝ)≤(actualWholeWalkLength hX F:ℝ) := by exact_mod_cast hm
  have hL := lensClosed_nonneg (1/2) (by norm_num) le_rfl
  have hR := mul_nonneg (sub_nonneg.mpr hmR) hL
  have H := hR.trans (actualWholeWalk_area_excess_lower hX hconn F)
  have hγ : 0<Real.sqrt (2/3:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  by_contra hbad
  have hd : solidAngle.real F.val-
      ((actualWholeWalkLength hX F:ℝ)-2)*(3*Real.arccos (1/3)-Real.pi)<0 := by linarith only [hbad]
  exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg hγ hd)

#print axioms actualWholeWalk_side_income_weighted
#print axioms actualWholeWalk_side_income_le_contact_lens
#print axioms actualWholeWalk_Rfree_coarse_upper
#print axioms actualWholeWalk_area_excess_lower
#print axioms actualWholeWalk_area_ge_triangle_baseline
end
end Erdos1084.PaperBCompletion
