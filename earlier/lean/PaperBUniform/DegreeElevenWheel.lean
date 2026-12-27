import PaperBCompletion.ActualDenseFacePricesMain
import PaperBCompletion.ActualDenseTriangleGoodVertices
import PaperBCompletion.ActualTriangularHub
import PaperBUniform.LocalPriceCases

/-! The quadrilateral–hexagon row can use the existing wheel credit.
The contact-only upper bound and the wheel credit concern the same site. -/
namespace Erdos1084.PaperBUniform
open Classical Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

/-- A quadrilateral and hexagon use at most ten dart occurrences, while
the eleven-contact star has eleven sites. A site outside these faces
gives a five-wheel and earns its proved original common-contact income. -/
theorem uniform_quad_hex_income (Y : Finset Pt) (hY : UnitSeparated Y) (y : Pt)
    (hy : y ∈ Y) (hconn : (contactShortGraph Y y).Connected)
    (hrow : actualDenseFacePricesRow (o:=y) hY = (11, [4, 6])) :
    paperBMarkPrice ≤ commonContactIncome Y y := by
  have hcard : Fintype.card (ContactStarVertex Y y) = 11 := congrArg Prod.fst hrow
  have hshape : actualNontriangularLengths (o:=y) hY = [4, 6] := congrArg Prod.snd hrow
  have hgood := actualDenseTriangle_good_card_lower_list (o:=y) hY
  rw [hcard, hshape] at hgood
  rw [show max 0 (11 - ([4, 6] : List ℕ).sum) = 1 by decide] at hgood
  have hne : (actualDenseTriangleGoodVertices (o := y) hY).Nonempty :=
    Finset.card_pos.mp hgood
  obtain ⟨u, hu⟩ := hne
  have htri := actualDenseTriangle_good_sectors hY hconn (by omega) u hu
  have hdeg := actualDenseTriangle_good_degree hY hconn (by omega) u hu
  have hnon : Nonempty (ActualShortNeighbor u) := Fintype.card_pos_iff.mp (by omega)
  exact actual_triangular_hub_funded hY hy u (Classical.choice hnon) htri


theorem uniform_paid_quad_hex (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (Y : Finset Pt) (hY : UnitSeparated Y)
    (y : Pt) (hy : y ∈ Y) (hd : contactDegree Y y = 11)
    (hconn : (contactShortGraph Y y).Connected)
    (hdense : 3 * Fintype.card (ContactStarVertex Y y) ≤
      (contactShortGraph Y y).edgeFinset.card +
        (if Fintype.card (ContactStarVertex Y y) = 11 then 10 else 9))
    (hr : actualDenseFacePricesRow (o:=y) hY = (11, [4, 6])) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  have hcard := (contactStarVertex_card Y y).trans (show contactDeg Y y = 11 from hd)
  have hcap := actual_dense_face_physical_price (o:=y) hInner hOuter hY hconn
    (by omega) (by omega) hdense
  rw [hr] at hcap
  have hraw : actualContactArea Y y ≤ (9515939 / 5000000 : ℝ) := by
    norm_num [actualDenseFacePricesTarget] at hcap ⊢
    exact hcap
  have hpaid := uniform_quad_hex_income Y hY y hy hconn hr
  norm_num [paperBMarkPrice] at hpaid
  rw [degreePriceBill_at_degree Y y (5 : DegreeIndex) hd]
  change actualContactArea Y y ≤ (6 - (5 : ℝ)) * 1.8824 + commonContactIncome Y y
  linarith only [hraw, hpaid]

#print axioms uniform_quad_hex_income
#print axioms uniform_paid_quad_hex

end
end Erdos1084.PaperBUniform
