import PaperBCompletion.ActualWholeWalkPerimeterInput

/-! Exact original-arc angle bounds and the perimeter sum over EVERY
original face-dart occurrence, including both sides of a bridge. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_original_dart_length_bounds {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    Real.pi/3≤Real.arccos ⟪contactStarRay d.fst,contactStarRay d.snd⟫ ∧
      Real.arccos ⟪contactStarRay d.fst,contactStarRay d.snd⟫<Real.arccos (1/3) := by
  have hc0 := d.adj.2
  have hc1 := contactStarRay_inner_le_half hX d.fst d.snd d.adj.1
  have hmem : ⟪contactStarRay d.fst,contactStarRay d.snd⟫∈Icc (-1:ℝ) 1 := by
    constructor <;> linarith only [hc0,hc1]
  have hHalf : Real.arccos (1/2)=Real.pi/3 := by
    rw [←Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  constructor
  · rw [←hHalf]
    exact Real.strictAntiOn_arccos.antitoneOn hmem (by norm_num) hc1
  · exact Real.strictAntiOn_arccos (by norm_num) hmem hc0

theorem actual_whole_walk_perimeter_bounds {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) :
    (actualWholeWalkLength hX F:ℝ)*(Real.pi/3)≤actualWholeWalkPerimeter hX F ∧
      actualWholeWalkPerimeter hX F≤(actualWholeWalkLength hX F:ℝ)*Real.arccos (1/3) := by
  have hL : (∑_d : ActualWholeWalkFaceDart hX F,Real.pi/3)≤actualWholeWalkPerimeter hX F :=
    Finset.sum_le_sum (fun d _=>(actual_original_dart_length_bounds hX d.val).1)
  have hU : actualWholeWalkPerimeter hX F≤
      ∑_d : ActualWholeWalkFaceDart hX F,Real.arccos (1/3) :=
    Finset.sum_le_sum (fun d _=>(actual_original_dart_length_bounds hX d.val).2.le)
  constructor
  · rw [actualWholeWalkLength_eq_dart_fiber]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hL
  · rw [actualWholeWalkLength_eq_dart_fiber]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hU

theorem actual_whole_walk_perimeter_strict_upper {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    actualWholeWalkPerimeter hX F<(actualWholeWalkLength hX F:ℝ)*Real.arccos (1/3) := by
  obtain ⟨d⟩ := actual_whole_walk_face_dart_nonempty hX hconn F
  have hNonempty : (Finset.univ:Finset (ActualWholeWalkFaceDart hX F)).Nonempty := ⟨d,Finset.mem_univ _⟩
  have H : actualWholeWalkPerimeter hX F<∑_e : ActualWholeWalkFaceDart hX F,Real.arccos (1/3) :=
    Finset.sum_lt_sum_of_nonempty hNonempty (fun e _=>(actual_original_dart_length_bounds hX e.val).2)
  rw [actualWholeWalkLength_eq_dart_fiber]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using H

#print axioms actual_original_dart_length_bounds
#print axioms actual_whole_walk_perimeter_bounds
#print axioms actual_whole_walk_perimeter_strict_upper
end
end Erdos1084.PaperBCompletion
