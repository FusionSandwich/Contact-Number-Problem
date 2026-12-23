import PaperBUniform.WheelLatitudeGeometry
import PaperBUniform.WheelBearings
import PaperBCompletion.ActualSparseLocalPricesCosine
import PaperBCompletion.ActualFaceEnvelopeCosine

/-! A complete five-wheel covers its northern hemisphere at the physical
radius. The half-gap bound is applied to the actual principal bearings. -/
namespace Erdos1084.PaperBUniform

open Classical Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

private theorem near_endpoint_cos (a b φ : ℝ) (hg : b-a ≤ 1.46)
    (hφ : φ ∈ Icc a b) : (0.745:ℝ) ≤ Real.cos (φ-a) ∨ (0.745:ℝ) ≤ Real.cos (φ-b) := by
  have hcos : (0.745:ℝ) ≤ Real.cos 0.73 :=
    le_trans (by norm_num) (sparse_cos_lower_fourteen 0.73 (by norm_num))
  have hpi : (0.73:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
  by_cases H : φ-a ≤ 0.73
  · exact Or.inl (hcos.trans (Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hφ.1) hpi H))
  · have h₁ : b-φ ≤ 0.73 := by linarith only [H,hg]
    have h₂ := hcos.trans (Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hφ.2) hpi h₁)
    exact Or.inr (by rwa [← Real.cos_neg (φ-b),neg_sub])

private theorem nearest_principal_wheel_bearing (a : Fin 5 → ℝ)
    (ha : ∀ i, -Real.pi < a i ∧ a i ≤ Real.pi)
    (hgap : ∀ i, fivePositiveGap a i ≤ 1.46)
    (φ : ℝ) (hφ : -Real.pi < φ ∧ φ ≤ Real.pi) :
    ∃ i : Fin 5, (0.745:ℝ) ≤ Real.cos (φ-a i) := by
  by_cases h0 : φ ≤ a 0
  · have H := near_endpoint_cos (a 4) (a 0+2*Real.pi) (φ+2*Real.pi) (hgap 4)
      ⟨by linarith only [(ha 4).2,hφ.1],by linarith only [h0]⟩
    have he : φ+2*Real.pi-a 4 = (φ-a 4)+2*Real.pi := by ring
    have he' : φ+2*Real.pi-(a 0+2*Real.pi) = φ-a 0 := by ring
    rw [he,Real.cos_add_two_pi,he'] at H
    exact H.elim (fun h => ⟨4,h⟩) (fun h => ⟨0,h⟩)
  by_cases h1 : φ ≤ a 1
  · exact (near_endpoint_cos (a 0) (a 1) φ (hgap 0) ⟨le_of_not_ge h0,h1⟩).elim
      (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  by_cases h2 : φ ≤ a 2
  · exact (near_endpoint_cos (a 1) (a 2) φ (hgap 1) ⟨le_of_not_ge h1,h2⟩).elim
      (fun h => ⟨1,h⟩) (fun h => ⟨2,h⟩)
  by_cases h3 : φ ≤ a 3
  · exact (near_endpoint_cos (a 2) (a 3) φ (hgap 2) ⟨le_of_not_ge h2,h3⟩).elim
      (fun h => ⟨2,h⟩) (fun h => ⟨3,h⟩)
  by_cases h4 : φ ≤ a 4
  · exact (near_endpoint_cos (a 3) (a 4) φ (hgap 3) ⟨le_of_not_ge h3,h4⟩).elim
      (fun h => ⟨3,h⟩) (fun h => ⟨4,h⟩)
  · have H := near_endpoint_cos (a 4) (a 0+2*Real.pi) φ (hgap 4)
      ⟨le_of_not_ge h4,by linarith only [hφ.2,(ha 0).1]⟩
    have he : φ-(a 0+2*Real.pi) = (φ-a 0)-2*Real.pi := by ring
    rw [he,Real.cos_sub_two_pi] at H
    exact H.elim (fun h => ⟨4,h⟩) (fun h => ⟨0,h⟩)

theorem sorted_complete_wheel_north_covered {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ)) :
    unitCap (contactStarRay u) 0 ⊆ ⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63 := by
  intro p hp
  by_cases hhub : (0.63:ℝ) ≤ ⟪(p:Pt),contactStarRay u⟫
  · exact Set.mem_iUnion.mpr ⟨u,hhub⟩
  let a := sortedWheelBearing hX u d
  have hgap (i : Fin 5) : fivePositiveGap a i ≤ 1.46 := by
    have hcos : Real.cos (1.46:ℝ) ≤ 1/9 :=
      (faceEnvelope_cos_upper_sixteen 1.46 (by norm_num)).trans (by norm_num)
    have H := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at H
    exact (sorted_complete_wheel_gap_interval hX u d hrim i).2.trans H
  obtain ⟨i,hi⟩ := nearest_principal_wheel_bearing a
    (fun _ => ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩) hgap (wheelLongitude (contactStarRay u) (p:Pt))
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  let v := actualFiveNeighborEquiv hX u d i
  have hLo : (1/3:ℝ) ≤ ⟪contactStarRay u,contactStarRay v.1⟫ := v.2.2.le
  have hHi := contactStarRay_inner_le_half hX u v.1 v.2.1
  have hae : wheelLongitude (contactStarRay u) (contactStarRay v.1) = a i :=
    wheelLongitude_eq_oriented_angle _ _ (contactStarRay_norm u) (contactStarRay_norm v.1) hLo hHi
  apply Set.mem_iUnion.mpr
  refine ⟨v.1,?_⟩
  change (0.63:ℝ) ≤ ⟪(p:Pt),contactStarRay v.1⟫
  rw [unit_dot_from_wheel_coordinates _ _ _ (contactStarRay_norm u) (direction_norm p)
    (contactStarRay_norm v.1),hae,real_inner_comm (contactStarRay u) (contactStarRay v.1)]
  exact latitudeDot_northern_coverage hp (le_of_lt ((lt_of_not_ge hhub).trans (by norm_num)))
    hLo hHi hi

#print axioms sorted_complete_wheel_north_covered

end
end Erdos1084.PaperBUniform
