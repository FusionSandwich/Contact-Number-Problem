import PaperBCompletion.SphericalTriangleMeasureRegistration

/-! Registration of the actual minor-cone set with the original normalized
nonnegative-ray construction and its actual cap coverage. -/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

theorem sphericalMinorTriangle_rayPoint_iff (a b c : QuadPt) (p : TriangleMeasureDirections) :
    p ∈ sphericalMinorTriangle a b c ↔
      ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < A+B+C ∧
        (p : QuadPt) = rayPoint (A • a+B • b+C • c) := by
  have hnorm : ‖(p : QuadPt)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    have hs : 0 < A+B+C := by
      by_contra hn
      have hh : A+B+C ≤ 0 := le_of_not_gt hn
      have hAz : A = 0 := by linarith only [hA,hB,hC,hh]
      have hBz : B = 0 := by linarith only [hA,hB,hC,hh]
      have hCz : C = 0 := by linarith only [hA,hB,hC,hh]
      have hz : (p : QuadPt) = 0 := by simpa only [hAz,hBz,hCz,zero_smul,zero_add] using hp
      rw [hz,norm_zero] at hnorm
      norm_num at hnorm
    refine ⟨A,B,C,hA,hB,hC,hs,?_⟩
    rw [← hp]
    simp only [rayPoint,hnorm,inv_one,one_smul]
  · rintro ⟨A,B,C,hA,hB,hC,hs,hp⟩
    let q := A • a+B • b+C • c
    have hq : q ≠ 0 := by
      intro hz
      have hpz : (p : QuadPt) = 0 := by
        change (p : QuadPt) = rayPoint q at hp
        simpa only [hz,rayPoint,norm_zero,inv_zero,zero_smul] using hp
      rw [hpz,norm_zero] at hnorm
      norm_num at hnorm
    have hi : 0 ≤ ‖q‖⁻¹ := (inv_pos.mpr (norm_pos_iff.mpr hq)).le
    refine ⟨‖q‖⁻¹*A,‖q‖⁻¹*B,‖q‖⁻¹*C,mul_nonneg hi hA,mul_nonneg hi hB,mul_nonneg hi hC,?_⟩
    rw [hp]
    simp only [rayPoint,smul_add,smul_smul,q]

theorem actualSphericalTriangle_cap_coverage (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : (1/3 : ℝ) ≤ ⟪a,b⟫) (hac : (1/3 : ℝ) ≤ ⟪a,c⟫) (hbc : (1/3 : ℝ) ≤ ⟪b,c⟫)
    (p : TriangleMeasureDirections) (hp : p ∈ sphericalMinorTriangle a b c) :
    (2/3 : ℝ) < ⟪a,(p : QuadPt)⟫ ∨ (2/3 : ℝ) < ⟪b,(p : QuadPt)⟫ ∨
      (2/3 : ℝ) < ⟪c,(p : QuadPt)⟫ := by
  obtain ⟨A,B,C,hA,hB,hC,hs,he⟩ := (sphericalMinorTriangle_rayPoint_iff a b c p).mp hp
  rw [he]
  exact short_triangle_coverage a b c ha hb hc hab hac hbc A B C hA hB hC hs

theorem actualSphericalTriangle_no_separated_ray (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : (1/3 : ℝ) ≤ ⟪a,b⟫) (hac : (1/3 : ℝ) ≤ ⟪a,c⟫) (hbc : (1/3 : ℝ) ≤ ⟪b,c⟫)
    (p : TriangleMeasureDirections) (hpa : ⟪a,(p : QuadPt)⟫ ≤ 1/2)
    (hpb : ⟪b,(p : QuadPt)⟫ ≤ 1/2) (hpc : ⟪c,(p : QuadPt)⟫ ≤ 1/2) :
    p ∉ sphericalMinorTriangle a b c := by
  intro hp
  rcases actualSphericalTriangle_cap_coverage a b c ha hb hc hab hac hbc p hp with hh | hh | hh
  · linarith only [hh,hpa]
  · linarith only [hh,hpb]
  · linarith only [hh,hpc]

theorem actualSphericalTriangle_uncovered_empty (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : (1/3 : ℝ) ≤ ⟪a,b⟫) (hac : (1/3 : ℝ) ≤ ⟪a,c⟫) (hbc : (1/3 : ℝ) ≤ ⟪b,c⟫) :
    {p : TriangleMeasureDirections | p ∈ sphericalMinorTriangle a b c ∧
      (158731/100000 : ℝ)*⟪a,(p : QuadPt)⟫ ≤ 1 ∧
      (158731/100000 : ℝ)*⟪b,(p : QuadPt)⟫ ≤ 1 ∧
      (158731/100000 : ℝ)*⟪c,(p : QuadPt)⟫ ≤ 1} = ∅ := by
  ext p
  simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
  rintro ⟨hp,hpa,hpb,hpc⟩
  rcases actualSphericalTriangle_cap_coverage a b c ha hb hc hab hac hbc p hp with hh | hh | hh
  · linarith only [hh,hpa]
  · linarith only [hh,hpb]
  · linarith only [hh,hpc]

#print axioms sphericalMinorTriangle_rayPoint_iff
#print axioms actualSphericalTriangle_cap_coverage
#print axioms actualSphericalTriangle_uncovered_empty

end Erdos1084.PaperBCompletion
