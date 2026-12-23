import PaperBUniform.SparsePrices

/-! The contact-only cap calculation already pays every six-contact star
with at most six short edges at the final degree-six price. -/
namespace Erdos1084.PaperBUniform
open Classical MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

theorem uniform_paid_sparse_six_of_six (hIso : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card ≤ 6) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have hfree : solidAngle.real (actualRFree X o) ≤ (6.154 : ℝ) :=
    (actual_sparse_R_free_rational_upper X hX o 6 6 hd he).trans (by norm_num)
  have hend : holePhi paperBFaceEpsilon (6.154 : ℝ) ≤ 4.461 :=
    actual_hole_endpoint_certificate 6.154 6.28 4.461
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha := actual_contact_area_hole_at_upper hIso X o 6.154 hfree (by norm_num) (by norm_num)
  have hprice : actualContactArea X o ≤ 6 * (1.89035 : ℝ) :=
    (ha.trans (mul_le_mul_of_nonneg_left hend (sq_nonneg _))).trans (by norm_num)
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  have hindex : (0 : DegreeIndex) = ⟨0, by decide⟩ := rfl
  have hbill : missing (0 : DegreeIndex) * price (0 : DegreeIndex) = 6 * (1.89035 : ℝ) := by
    rw [hindex]
    norm_num [missing, price]
  rw [hbill]
  exact hprice.trans (le_add_of_nonneg_right (uniform_commonContactIncome_nonneg X o))

#print axioms uniform_paid_sparse_six_of_six

end
end Erdos1084.PaperBUniform
