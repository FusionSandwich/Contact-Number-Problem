import PaperBCompletion.ActualSparseLocalPrices
import PaperBUniform.LocalPriceCases

/-! Four sparse cases at the final prices. Use the older actual star and
hole estimate with the tight endpoint values retained in the older
certificates. No new numerical interval input is needed for these rows. -/

namespace Erdos1084.PaperBUniform

open Classical MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

private theorem paid_from_sparse_endpoint (hIso : GeneralSphericalInnerIsoperimetry)
    (Y : Finset Pt) (y : Pt) (i : DegreeIndex) (hi : contactDegree Y y = 6 + i.val)
    (G W : ℝ) (hG : 0 ≤ G) (hG12 : G ≤ 12)
    (hfree : solidAngle.real (actualRFree Y y) ≤ G)
    (hend : holePhi paperBFaceEpsilon G ≤ W)
    (hprice : (158731 / 100000 : ℝ)^2 * W ≤ missing i * price i) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  rw [degreePriceBill_at_degree Y y i hi]
  have h := actual_contact_area_hole_at_upper hIso Y y G hfree hG hG12
  have hw := mul_le_mul_of_nonneg_left hend (sq_nonneg (158731 / 100000 : ℝ))
  exact (h.trans (hw.trans hprice)).trans (le_add_of_nonneg_right
    (uniform_commonContactIncome_nonneg Y y))

theorem uniform_paid_sparse_8 (hIso : GeneralSphericalInnerIsoperimetry)
    (Y : Finset Pt) (hY : UnitSeparated Y) (y : Pt) (hd : contactDegree Y y = 8)
    (he : (contactShortGraph Y y).edgeFinset.card ≤ 14) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  have hfree : solidAngle.real (actualRFree Y y) ≤ (2260968901 / 500000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper Y hY y 8 14 hd he).trans (by norm_num)
  have hend : holePhi paperBFaceEpsilon (2260968901 / 500000000) ≤ (29569049953 / 10000000000 : ℝ) := by
    simpa [rationalFaceEnvelope] using face_endpoint_051.2
  exact paid_from_sparse_endpoint hIso Y y (2 : DegreeIndex) hd _ _
    (by norm_num) (by norm_num) hfree hend (by norm_num [missing, price])

theorem uniform_paid_sparse_9 (hIso : GeneralSphericalInnerIsoperimetry)
    (Y : Finset Pt) (hY : UnitSeparated Y) (y : Pt) (hd : contactDegree Y y = 9)
    (he : (contactShortGraph Y y).edgeFinset.card ≤ 17) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  have hfree : solidAngle.real (actualRFree Y y) ≤ (3621692189 / 1000000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper Y hY y 9 17 hd he).trans (by norm_num)
  have hend : holePhi paperBFaceEpsilon (3621692189 / 1000000000) ≤ (21820100843 / 10000000000 : ℝ) := by
    simpa [rationalFaceEnvelope] using face_endpoint_052.2
  refine paid_from_sparse_endpoint hIso Y y (3 : DegreeIndex) hd _ _
    (by norm_num) (by norm_num) hfree hend ?_
  change (158731 / 100000 : ℝ)^2 * (21820100843 / 10000000000) ≤ (6 - (3 : ℝ)) * 1.832564
  norm_num

theorem uniform_paid_sparse_10 (hIso : GeneralSphericalInnerIsoperimetry)
    (Y : Finset Pt) (hY : UnitSeparated Y) (y : Pt) (hd : contactDegree Y y = 10)
    (he : (contactShortGraph Y y).edgeFinset.card ≤ 20) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  have hfree : solidAngle.real (actualRFree Y y) ≤ (2721446577 / 1000000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper Y hY y 10 20 hd he).trans (by norm_num)
  have hend : holePhi paperBFaceEpsilon (2721446577 / 1000000000) ≤ (14546636687 / 10000000000 : ℝ) := by
    simpa [rationalFaceEnvelope] using face_endpoint_053.2
  refine paid_from_sparse_endpoint hIso Y y (4 : DegreeIndex) hd _ _
    (by norm_num) (by norm_num) hfree hend ?_
  change (158731 / 100000 : ℝ)^2 * (14546636687 / 10000000000) ≤ (6 - (4 : ℝ)) * 1.832552
  norm_num

theorem uniform_paid_sparse_11 (hIso : GeneralSphericalInnerIsoperimetry)
    (Y : Finset Pt) (hY : UnitSeparated Y) (y : Pt) (hd : contactDegree Y y = 11)
    (he : (contactShortGraph Y y).edgeFinset.card ≤ 22) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  have hfree : solidAngle.real (actualRFree Y y) ≤ (1736954173 / 1000000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper Y hY y 11 22 hd he).trans (by norm_num)
  have hend : holePhi paperBFaceEpsilon (1736954173 / 1000000000) ≤ (458553591 / 625000000 : ℝ) := by
    simpa [rationalFaceEnvelope] using face_endpoint_054.2
  refine paid_from_sparse_endpoint hIso Y y (5 : DegreeIndex) hd _ _
    (by norm_num) (by norm_num) hfree hend ?_
  change (158731 / 100000 : ℝ)^2 * (458553591 / 625000000) ≤ (6 - (5 : ℝ)) * 1.8824
  norm_num

#print axioms uniform_paid_sparse_8
#print axioms uniform_paid_sparse_9
#print axioms uniform_paid_sparse_10
#print axioms uniform_paid_sparse_11

end
end Erdos1084.PaperBUniform
