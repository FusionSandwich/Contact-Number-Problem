import PaperBCompletion.ActualSparseLocalPricesNumerics
import PaperBCompletion.ActualGlobalHoleAdmission
import Chain3D.PaperBFaceRows

/-! Actual sparse-graph local prices, including disconnected stars.
Only GENERAL classical spherical isoperimetry is an external input. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB MeasureTheory Classical
noncomputable section

/-- The original graph account is converted to a proved rational envelope. -/
theorem actual_sparse_R_free_rational_upper
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (d m : ℕ)
    (hd : contactDeg X o=d) (he : (contactShortGraph X o).edgeFinset.card≤m) :
    solidAngle.real (actualRFree X o)≤
      4*(314159265358979323847/10^20 : ℝ)-
        (d : ℝ)*(1152985986532/10^12)+(m : ℝ)*(84246791357/10^12) := by
  have H := actual_R_free_graph_edge_upper (o:=o) hX
  rw [hd] at H
  have heR : ((contactShortGraph X o).edgeFinset.card : ℝ)≤(m : ℝ) := by
    exact_mod_cast he
  have hcap := mul_le_mul_of_nonneg_left sparse_R_cap_lower (Nat.cast_nonneg d : (0 : ℝ)≤d)
  have hL0 := lensClosed_nonneg (1/2) (by norm_num) le_rfl
  have hmul := (mul_le_mul_of_nonneg_right heR hL0).trans
    (mul_le_mul_of_nonneg_left sparse_contact_lens_upper (Nat.cast_nonneg m))
  have hp := Real.pi_lt_d20
  linarith only [H,hcap,hmul,hp]

theorem actual_sparse_local_price_7
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (hd : contactDeg X o=7)
    (he : (contactShortGraph X o).edgeFinset.card≤11) :
    actualContactArea X o≤(9515939/5000000 : ℝ)*(12-(contactDeg X o : ℝ)) := by
  have hG : solidAngle.real (actualRFree X o)≤(2711091707/500000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper X hX o 7 11 hd he).trans (by norm_num)
  have hproper : solidAngle.real (actualRFree X o)<4*Real.pi :=
    (hG.trans (by norm_num : (2711091707/500000000 : ℝ)≤12)).trans_lt paperBFaceHole_range.2
  have H := (actual_contact_area_hole_bound hIso X o hproper).trans
    (global_contact_row_7 (solidAngle.real (actualRFree X o)) hG)
  convert H using 1 <;> norm_num [hd]

theorem actual_sparse_local_price_8
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (hd : contactDeg X o=8)
    (he : (contactShortGraph X o).edgeFinset.card≤14) :
    actualContactArea X o≤(9515939/5000000 : ℝ)*(12-(contactDeg X o : ℝ)) := by
  have hG : solidAngle.real (actualRFree X o)≤(2260968901/500000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper X hX o 8 14 hd he).trans (by norm_num)
  have hproper : solidAngle.real (actualRFree X o)<4*Real.pi :=
    (hG.trans (by norm_num : (2260968901/500000000 : ℝ)≤12)).trans_lt paperBFaceHole_range.2
  have H := (actual_contact_area_hole_bound hIso X o hproper).trans
    (global_contact_row_8 (solidAngle.real (actualRFree X o)) hG)
  convert H using 1 <;> norm_num [hd]

theorem actual_sparse_local_price_9
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (hd : contactDeg X o=9)
    (he : (contactShortGraph X o).edgeFinset.card≤17) :
    actualContactArea X o≤(9515939/5000000 : ℝ)*(12-(contactDeg X o : ℝ)) := by
  have hG : solidAngle.real (actualRFree X o)≤(3621692189/1000000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper X hX o 9 17 hd he).trans (by norm_num)
  have hproper : solidAngle.real (actualRFree X o)<4*Real.pi :=
    (hG.trans (by norm_num : (3621692189/1000000000 : ℝ)≤12)).trans_lt paperBFaceHole_range.2
  have H := (actual_contact_area_hole_bound hIso X o hproper).trans
    (global_contact_row_9 (solidAngle.real (actualRFree X o)) hG)
  convert H using 1 <;> norm_num [hd]

theorem actual_sparse_local_price_10
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (hd : contactDeg X o=10)
    (he : (contactShortGraph X o).edgeFinset.card≤20) :
    actualContactArea X o≤(9515939/5000000 : ℝ)*(12-(contactDeg X o : ℝ)) := by
  have hG : solidAngle.real (actualRFree X o)≤(2721446577/1000000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper X hX o 10 20 hd he).trans (by norm_num)
  have hproper : solidAngle.real (actualRFree X o)<4*Real.pi :=
    (hG.trans (by norm_num : (2721446577/1000000000 : ℝ)≤12)).trans_lt paperBFaceHole_range.2
  have H := (actual_contact_area_hole_bound hIso X o hproper).trans
    (global_contact_row_10 (solidAngle.real (actualRFree X o)) hG)
  convert H using 1 <;> norm_num [hd]

theorem actual_sparse_local_price_11
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (hd : contactDeg X o=11)
    (he : (contactShortGraph X o).edgeFinset.card≤22) :
    actualContactArea X o≤(9515939/5000000 : ℝ)*(12-(contactDeg X o : ℝ)) := by
  have hG : solidAngle.real (actualRFree X o)≤(1736954173/1000000000 : ℝ) :=
    (actual_sparse_R_free_rational_upper X hX o 11 22 hd he).trans (by norm_num)
  have hproper : solidAngle.real (actualRFree X o)<4*Real.pi :=
    (hG.trans (by norm_num : (1736954173/1000000000 : ℝ)≤12)).trans_lt paperBFaceHole_range.2
  have H := (actual_contact_area_hole_bound hIso X o hproper).trans
    (global_contact_row_11 (solidAngle.real (actualRFree X o)) hG)
  convert H using 1 <;> norm_num [hd]

/-- Every sparse branch for degrees seven through ten, with the actual
integer cut; no connectedness or face premise is used. -/
theorem actual_sparse_local_price_7_to_10
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (hd : contactDeg X o=7 ∨ contactDeg X o=8 ∨
      contactDeg X o=9 ∨ contactDeg X o=10)
    (he : (contactShortGraph X o).edgeFinset.card≤3*contactDeg X o-10) :
    actualContactArea X o≤(9515939/5000000 : ℝ)*(12-(contactDeg X o : ℝ)) := by
  rcases hd with hd|hd|hd|hd
  · exact actual_sparse_local_price_7 hIso X hX o hd (by omega)
  · exact actual_sparse_local_price_8 hIso X hX o hd (by omega)
  · exact actual_sparse_local_price_9 hIso X hX o hd (by omega)
  · exact actual_sparse_local_price_10 hIso X hX o hd (by omega)

/-- Uniform sparse branch, retaining the degree-eleven stricter cut. -/
theorem actual_sparse_local_price
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (hdlo : 7≤contactDeg X o) (hdhi : contactDeg X o≤11)
    (he : (contactShortGraph X o).edgeFinset.card≤
      if contactDeg X o=11 then 22 else 3*contactDeg X o-10) :
    actualContactArea X o≤(9515939/5000000 : ℝ)*(12-(contactDeg X o : ℝ)) := by
  by_cases hd : contactDeg X o=11
  · exact actual_sparse_local_price_11 hIso X hX o hd (by simpa [hd] using he)
  · apply actual_sparse_local_price_7_to_10 hIso X hX o (by omega)
    simpa [hd] using he

#print axioms actual_sparse_R_free_rational_upper
#print axioms actual_sparse_local_price_7
#print axioms actual_sparse_local_price_8
#print axioms actual_sparse_local_price_9
#print axioms actual_sparse_local_price_10
#print axioms actual_sparse_local_price_11
#print axioms actual_sparse_local_price_7_to_10
#print axioms actual_sparse_local_price
end
end Erdos1084.PaperBCompletion
