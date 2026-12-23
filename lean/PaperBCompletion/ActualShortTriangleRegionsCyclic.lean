import PaperBCompletion.ActualShortTriangleRegionsWedge
import PaperBCompletion.ActualDartRegionSurjectiveCoverage

/-! The actual triangular region occurs in the ORIGINAL corner rotation.
Every occurrence lies in the derived intrinsic interior tangent wedge. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actualShortTriangle_near_corner {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    ∃p : UnitDirections,p∈(actualShortTriangleFace hX t).val ∧
      (4/5:ℝ)<⟪contactStarRay t.a,(p:Pt)⟫ := by
  let w := contactStarRay t.a+(1/16:ℝ) • contactStarRay t.b+(1/16:ℝ) • contactStarRay t.c
  have hw : w∈shortTriangleStrictCone hX t := by
    have H := shortTriangleCoord_combination hX t 1 (1/16) (1/16)
    simp only [one_smul] at H
    intro i
    change 0<shortTriangleCoord hX t w i
    rw [H]
    fin_cases i <;> norm_num
  let p := shortTriangleProjection hX t ⟨w,hw⟩
  have hp : p∈actualShortTriangleInterior hX t :=
    (shortTriangleProjection_range hX t).subset ⟨_,rfl⟩
  have hn : 0<‖w‖ := shortTriangleStrictCone_norm_pos hX t ⟨w,hw⟩
  have hN : ‖w‖≤(9/8:ℝ) := by
    calc
      _≤‖contactStarRay t.a+(1/16:ℝ) • contactStarRay t.b‖+‖(1/16:ℝ) • contactStarRay t.c‖ := norm_add_le _ _
      _≤‖contactStarRay t.a‖+‖(1/16:ℝ) • contactStarRay t.b‖+‖(1/16:ℝ) • contactStarRay t.c‖ :=
        add_le_add_left (norm_add_le _ _) _
      _=9/8 := by rw [norm_smul,norm_smul,contactStarRay_norm,contactStarRay_norm,contactStarRay_norm];norm_num
  have hi : 1≤⟪contactStarRay t.a,w⟫ := by
    change 1≤⟪contactStarRay t.a,contactStarRay t.a+(1/16:ℝ) • contactStarRay t.b+(1/16:ℝ) • contactStarRay t.c⟫
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,contactStarRay_norm]
    linarith only [t.ab.2,t.ac.2]
  refine ⟨p,?_,?_⟩
  · rwa [actualShortTriangleFace_val]
  · change (4/5:ℝ)<⟪contactStarRay t.a,‖w‖⁻¹ • w⟫
    rw [real_inner_smul_right,mul_comm,←div_eq_mul_inv]
    exact (lt_div_iff₀ hn).mpr (by nlinarith only [hi,hN])

theorem actualShortTriangle_corner_cyclic_sector_exists {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    ∃i : DartAngleIndex t.a,actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t := by
  obtain ⟨p,hp,hnear⟩ := actualShortTriangle_near_corner hX t
  have hc := actualShortTriangleInterior_subset_complement hX t
    ((actualShortTriangleFace_val hX t) ▸ hp)
  obtain ⟨i,hi⟩ := rightSurjective_point_in_cyclicSector hX t.a ⟨t.b,t.ab⟩ p hc hnear
  refine ⟨i,?_⟩
  by_contra hn
  exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hn) hi hp

theorem actualShortTriangle_cyclic_sector_tangent_wedge {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t)
    (θ : ℝ) (hθ : θ∈Ioo (dartAngleIndexValue t.a i) (dartCyclicSectorEnd t.a i)) :
    dartAngularTangent (contactStarRay t.a) θ∈shortTriangleCornerWedge t := by
  obtain ⟨η,hη,H⟩ := shortTriangleCorner_local_wedge hX t
  let r := min η (1/4:ℝ)/2
  have hm : 0<min η (1/4:ℝ) := lt_min hη (by norm_num)
  have hr : 0<r := half_pos hm
  have hrl : r<η := by have h:=min_le_left η (1/4:ℝ);dsimp [r];linarith only [hm,h]
  have hrhalf : r<(1/2:ℝ) := by have h:=min_le_right η (1/4:ℝ);dsimp [r];linarith only [h]
  let q := r • dartAngularTangent (contactStarRay t.a) θ
  have hq : ⟪contactStarRay t.a,q⟫=0 := by
    change ⟪contactStarRay t.a,r • dartAngularTangent (contactStarRay t.a) θ⟫=0
    rw [real_inner_smul_right,dartAngularTangent_orthogonal _ (contactStarRay_norm t.a) θ,mul_zero]
  have hn : ‖q‖<η := by
    change ‖r • dartAngularTangent (contactStarRay t.a) θ‖<η
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hr,dartAngularTangent_norm,mul_one]
  let s : DartCyclicSectorParameters t.a i := ⟨⟨r,hr,hrhalf⟩,⟨θ,hθ⟩⟩
  have he : shortTriangleCornerPoint t q hq=dartSectorPoint (contactStarRay t.a) (contactStarRay_norm t.a) _ _ s := by
    apply Subtype.ext
    rfl
  have hp : shortTriangleCornerPoint t q hq∈(actualShortTriangleFace hX t).val := by
    rw [he,←hi]
    exact actualCyclicSectorRegion_contains hX t.a i s
  have hqw := (H q hq hn).mp hp
  have hh := (shortTriangleCornerWedge_coordinates hX t q).mp hqw
  apply (shortTriangleCornerWedge_coordinates hX t _).mpr
  refine ⟨dartAngularTangent_orthogonal _ (contactStarRay_norm t.a) θ,?_,?_⟩
  · have hB := hh.2.1
    change 0<shortTriangleCoord hX t (r • dartAngularTangent (contactStarRay t.a) θ) 1 at hB
    rw [map_smul] at hB
    exact (mul_pos_iff_of_pos_left hr).mp hB
  · have hC := hh.2.2
    change 0<shortTriangleCoord hX t (r • dartAngularTangent (contactStarRay t.a) θ) 2 at hC
    rw [map_smul] at hC
    exact (mul_pos_iff_of_pos_left hr).mp hC

#print axioms actualShortTriangle_near_corner
#print axioms actualShortTriangle_corner_cyclic_sector_exists
#print axioms actualShortTriangle_cyclic_sector_tangent_wedge
end
end Erdos1084.PaperBCompletion
