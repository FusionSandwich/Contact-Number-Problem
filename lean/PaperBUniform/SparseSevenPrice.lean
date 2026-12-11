import PaperBUniform.SparsePrices

/-! With at most ten short edges the seven-contact star has enough margin
even at the final degree-seven price. The eleven-edge case is separate. -/

namespace Erdos1084.PaperBUniform

open Classical MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

theorem uniform_paid_sparse_seven_of_ten (hIso : GeneralSphericalInnerIsoperimetry)
    (Y : Finset Pt) (hY : UnitSeparated Y) (y : Pt) (hd : contactDegree Y y = 7)
    (he : (contactShortGraph Y y).edgeFinset.card ≤ 10) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  have hfree : solidAngle.real (actualRFree Y y) ≤ (5.338 : ℝ) :=
    (actual_sparse_R_free_rational_upper Y hY y 7 10 hd he).trans (by norm_num)
  have hend : holePhi paperBFaceEpsilon (5.338 : ℝ) ≤ 3.7 := by
    exact actual_hole_endpoint_certificate 5.338 6.21 3.7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha := actual_contact_area_hole_at_upper hIso Y y 5.338 hfree (by norm_num) (by norm_num)
  have hpaid : actualContactArea Y y ≤ 5 * (1.89 : ℝ) :=
    (ha.trans (mul_le_mul_of_nonneg_left hend (sq_nonneg _))).trans (by norm_num)
  rw [degreePriceBill_at_degree Y y (1 : DegreeIndex) hd]
  have hindex : (1 : DegreeIndex) = ⟨1, by decide⟩ := rfl
  have hbill : missing (1 : DegreeIndex) * price (1 : DegreeIndex) = 5 * (1.89 : ℝ) := by
    rw [hindex]
    norm_num [missing, price]
  rw [hbill]
  exact hpaid.trans (le_add_of_nonneg_right (uniform_commonContactIncome_nonneg _ _))

#print axioms uniform_paid_sparse_seven_of_ten

end
end Erdos1084.PaperBUniform
