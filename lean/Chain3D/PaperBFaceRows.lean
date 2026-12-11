import Chain3D.PaperBFaceEndpoints

/-! Generated scalar certificates, NOT actual graph admission. See generator and status. -/
namespace Erdos1084.Chain3D.PaperB
open Set

theorem face_row_7_4_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (8035913777/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (7151439/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (8035913777/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (8035913777/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (8035913777/1000000000) A0 z0 0 (4406094687/1250000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_003.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_003.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (4406094687/1250000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4406094687/1250000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (8035913777/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (8035913777/1000000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (8035913777/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_7_4_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_7_4_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_7_4_4_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7151439/500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (8021883741/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (8021883741/1000000000) A1 z1 (196886371/10000000000) (33556266806650606089/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_004.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_004.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7027133277/2000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7027133277/2000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (8/5) (8021883741/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (8021883741/1000000000) A0 z0 (1092021061/2000000000) (-8664663581/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_004.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_004.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1092021061/2000000000) (-1350582472718113263/2000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7027133277865469201/2000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7027133277865469201/2000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (8/5) (8021883741/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (8021883741/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (8021883741/1000000000) A0 z0 (1092021061/2000000000) (-8664663581/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_004.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_004.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (8021883741/1000000000) A1 z1 (1092021061/2000000000) (-8664663581/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_004.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_004.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (25956183728060869/7812500000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(25956183728060869/7812500000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (36166629/3906250))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (8021883741/1000000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (8021883741/1000000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (8021883741/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (8021883741/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_7_4_4_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_7_4_4_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (8021883741/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_7_4_4_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_7_4_4_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_7_5_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4313628363/500000000))
    (hA0 : A0 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A0 z0 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (815401087/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(815401087/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_5_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4313628363/500000000))
    (hA0 : A0 ∈ Set.Icc (351253/125000) (4313628363/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (4313628363/500000000) A0 z0 0 (18705246767/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_007.1 face_endpoint_008.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_008.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (18705246767/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(18705246767/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_5 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4313628363/500000000))
    (hA0 : (930109223/500000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1000000) := by
  have hI0 : A0 ∈ Set.Icc (930109223/500000000) (4313628363/500000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (930109223/500000000) (4313628363/500000000) (351253/125000) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_7_5_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_7_5_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_7_4_4_4_piece_0 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (21454317/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(21454317/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4_piece_1 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A2 z2 (196886371/10000000000) (6501628713068755199/2000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (17030560291/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(17030560291/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4_piece_2 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A1 z1 (196886371/10000000000) (6501628713068755199/2000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (17030560291/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(17030560291/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4_piece_3 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (540574691/1000000000) (-668568335294780553/1000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A1 z1 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A2 z2 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (1608455689426387079/500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1608455689426387079/500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4_piece_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A0 z0 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (540574691/1000000000) (-668568335294780553/1000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (540574691/1000000000) (-668568335294780553/1000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (681222411691598721/200000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(681222411691598721/200000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4_piece_5 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A0 z0 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (540574691/1000000000) (-668568335294780553/1000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A2 z2 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (1608455689426387079/500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1608455689426387079/500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4_piece_6 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A0 z0 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A1 z1 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (540574691/1000000000) (-668568335294780553/1000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (1608455689426387079/500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1608455689426387079/500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4_piece_7 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1577536331/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A0 z0 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A1 z1 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1577536331/200000000) A2 z2 (540574691/1000000000) (-8577690149/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_009.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_009.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (3027710699247554711/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(3027710699247554711/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_4_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (10361228221/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    (hA2 : (1236773283/1000000000) ≤ A2) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (1577536331/200000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (1577536331/200000000) := ⟨hA1, by linarith⟩
  have hI2 : A2 ∈ Set.Icc (1236773283/1000000000) (1577536331/200000000) := ⟨hA2, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (1577536331/200000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (1577536331/200000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1577536331/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_0 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_1 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1577536331/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_2 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_3 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (1577536331/200000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1577536331/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_4 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_5 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1577536331/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_6 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_7_4_4_4_piece_7 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))

theorem face_row_7_4_5_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (9809942623/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (425579141/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(425579141/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_5_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (9809942623/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (428658467/50000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (428658467/50000000) A1 z1 (196886371/10000000000) (1763481549633946743/500000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_010.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_010.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (4619696399/1250000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4619696399/1250000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_5_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (9809942623/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (7949724177/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (7949724177/1000000000) A0 z0 (5430907953/10000000000) (-43089739089/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_011.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_011.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 (5430907953/10000000000) (-5051337576349350519/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (34556272439225679681/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(34556272439225679681/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_5_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (9809942623/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (7949724177/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (428658467/50000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (7949724177/1000000000) A0 z0 (383110773/625000000) (-48680654409/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_011.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_011.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (428658467/50000000) A1 z1 (383110773/625000000) (-243656333306513/156250000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_010.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_010.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (2175161188044625579/625000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2175161188044625579/625000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_4_5 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (9809942623/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (930109223/500000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (7949724177/1000000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (930109223/500000000) (428658467/50000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (7949724177/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (428658467/50000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_7_4_5_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_7_4_5_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (428658467/50000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_7_4_5_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_7_4_5_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_7_6_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4609299837/500000000))
    (hA0 : A0 ∈ Set.Icc (251468487/100000000) (4609299837/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (384917/40000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2053231599001/1000000000000) 0 (251468487/100000000) (4609299837/500000000) A0 z0 0 (19096489759/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_012.1 face_endpoint_013.1
    (face_endpoint_012.2.trans (by norm_num)) (face_endpoint_013.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (19096489759/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(19096489759/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_7_6 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4609299837/500000000))
    (hA0 : (251468487/100000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (384917/40000) := by
  have hI0 : A0 ∈ Set.Icc (251468487/100000000) (4609299837/500000000) := ⟨hA0, by linarith⟩
  exact face_row_7_6_piece_0 A0 z0 hbudget hI0 hz0 hF0

theorem face_row_8_4_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (6893285231/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (7151439/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (6893285231/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (6893285231/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (6893285231/1000000000) A0 z0 0 (26494149643/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_014.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_014.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (26494149643/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(26494149643/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (6893285231/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (6893285231/1000000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (6893285231/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_8_4_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_8_4_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_8_4_4_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7151439/500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (216228517/31250000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (216228517/31250000) A1 z1 (196886371/10000000000) (791287192543658193/312500000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_015.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_015.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (13341754249/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(13341754249/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (216228517/31250000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (216228517/31250000) A0 z0 (1000580559/2000000000) (-1586627913/2000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_015.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_015.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1000580559/2000000000) (-1237491302860405197/2000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (166771928130351003/62500000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(166771928130351003/62500000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (216228517/31250000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (216228517/31250000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (216228517/31250000) A0 z0 (1000580559/2000000000) (-1586627913/2000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_015.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_015.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (216228517/31250000) A1 z1 (1000580559/2000000000) (-1586627913/2000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_015.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_015.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (4987565090031637293/2000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4987565090031637293/2000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (8156085827/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (216228517/31250000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (216228517/31250000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (216228517/31250000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (216228517/31250000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_8_4_4_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_8_4_4_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (216228517/31250000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_8_4_4_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_8_4_4_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_8_5_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (7484628179/1000000000))
    (hA0 : A0 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A0 z0 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (815401087/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(815401087/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_5_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (7484628179/1000000000))
    (hA0 : A0 ∈ Set.Icc (351253/125000) (7484628179/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (7484628179/1000000000) A0 z0 0 (5661871363/2000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_007.1 face_endpoint_016.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_016.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (5661871363/2000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5661871363/2000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_5 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (7484628179/1000000000))
    (hA0 : (930109223/500000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have hI0 : A0 ∈ Set.Icc (930109223/500000000) (7484628179/1000000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (930109223/500000000) (7484628179/1000000000) (351253/125000) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_8_5_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_8_5_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_8_4_4_4_piece_0 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (21454317/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(21454317/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4_piece_1 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A2 z2 (196886371/10000000000) (12188098433545116041/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (12856046321/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(12856046321/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4_piece_2 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A1 z1 (196886371/10000000000) (12188098433545116041/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (12856046321/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(12856046321/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4_piece_3 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (4945041759/10000000000) (-6115895530850524797/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A1 z1 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A2 z2 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (23987426270288140419/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(23987426270288140419/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4_piece_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A0 z0 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (4945041759/10000000000) (-6115895530850524797/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (4945041759/10000000000) (-6115895530850524797/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (12856046323418807811/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(12856046323418807811/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4_piece_5 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A0 z0 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (4945041759/10000000000) (-6115895530850524797/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A2 z2 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (23987426270288140419/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(23987426270288140419/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4_piece_6 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A0 z0 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A1 z1 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (4945041759/10000000000) (-6115895530850524797/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (23987426270288140419/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(23987426270288140419/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4_piece_7 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : A0 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (3392555229/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A0 z0 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A1 z1 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3392555229/500000000) A2 z2 (4945041759/10000000000) (-39202809537/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_017.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_017.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (86963905834916661/39062500000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(86963905834916661/39062500000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_4_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (36166629/3906250))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    (hA2 : (1236773283/1000000000) ≤ A2) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/1250000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (3392555229/500000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (3392555229/500000000) := ⟨hA1, by linarith⟩
  have hI2 : A2 ∈ Set.Icc (1236773283/1000000000) (3392555229/500000000) := ⟨hA2, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (3392555229/500000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (3392555229/500000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (3392555229/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_0 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_1 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (3392555229/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_2 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_3 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (3392555229/500000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (3392555229/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_4 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_5 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (3392555229/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_6 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_8_4_4_4_piece_7 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))

theorem face_row_8_4_5_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4353685713/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (425579141/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(425579141/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_5_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4353685713/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (7470598143/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (7470598143/1000000000) A1 z1 (196886371/10000000000) (26732635817425390947/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_018.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_018.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (1128139791/400000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1128139791/400000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_5_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4353685713/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (342357649/50000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (342357649/50000000) A0 z0 (4971867891/10000000000) (-39417418593/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_019.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_019.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 (4971867891/10000000000) (-4624380180956658693/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (1307982816371348259/500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1307982816371348259/500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_5_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4353685713/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (342357649/50000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (7470598143/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (342357649/50000000) A0 z0 (1425398021/2500000000) (-45255212137/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_019.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_019.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (7470598143/1000000000) A1 z1 (1425398021/2500000000) (-449712764289063/312500000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_018.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_018.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (3275503638784921973/1250000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(3275503638784921973/1250000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_4_5 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4353685713/500000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (930109223/500000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/1250000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (342357649/50000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (930109223/500000000) (7470598143/1000000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (342357649/50000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (7470598143/1000000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_8_4_5_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_8_4_5_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (7470598143/1000000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_8_4_5_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_8_4_5_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_8_6_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (8075971127/1000000000))
    (hA0 : A0 ∈ Set.Icc (251468487/100000000) (8075971127/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2053231599001/1000000000000) 0 (251468487/100000000) (8075971127/1000000000) A0 z0 0 (3716948437/1250000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_012.1 face_endpoint_020.1
    (face_endpoint_012.2.trans (by norm_num)) (face_endpoint_020.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (3716948437/1250000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(3716948437/1250000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_8_6 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (8075971127/1000000000))
    (hA0 : (251468487/100000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/1250000) := by
  have hI0 : A0 ∈ Set.Icc (251468487/100000000) (8075971127/1000000000) := ⟨hA0, by linarith⟩
  exact face_row_8_6_piece_0 A0 z0 hbudget hI0 hz0 hF0

theorem face_row_9_4_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1437664171/250000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (7151439/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1437664171/250000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1437664171/250000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1437664171/250000000) A0 z0 0 (9319425331/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_021.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_021.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (9319425331/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(9319425331/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1437664171/250000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (1437664171/250000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (1437664171/250000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_9_4_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_9_4_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_9_4_4_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7013457281/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7151439/500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7013457281/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (2888341999/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (2888341999/500000000) A1 z1 (196886371/10000000000) (8835175472610004371/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_022.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_022.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9403850647/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(9403850647/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7013457281/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (2888341999/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (2888341999/500000000) A0 z0 (4485902309/10000000000) (-35529693937/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_022.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_022.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (4485902309/10000000000) (-5548044125919210447/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9403850648795775691/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(9403850648795775691/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7013457281/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (2888341999/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (2888341999/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (2888341999/500000000) A0 z0 (4485902309/10000000000) (-35529693937/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_022.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_022.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (2888341999/500000000) A1 z1 (4485902309/10000000000) (-35529693937/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_022.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_022.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (17249806636110761829/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(17249806636110761829/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7013457281/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (2888341999/500000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (2888341999/500000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (2888341999/500000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (2888341999/500000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_9_4_4_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_9_4_4_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (2888341999/500000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_9_4_4_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_9_4_4_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_9_5_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (396374977/62500000))
    (hA0 : A0 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A0 z0 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (815401087/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(815401087/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_5_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (396374977/62500000))
    (hA0 : A0 ∈ Set.Icc (351253/125000) (396374977/62500000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (396374977/62500000) A0 z0 0 (20140103971/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_007.1 face_endpoint_023.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_023.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (20140103971/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(20140103971/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_5 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (396374977/62500000))
    (hA0 : (930109223/500000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have hI0 : A0 ∈ Set.Icc (930109223/500000000) (396374977/62500000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (930109223/500000000) (396374977/62500000) (351253/125000) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_9_5_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_9_5_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_9_4_4_4_piece_0 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (21454317/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(21454317/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4_piece_1 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A2 z2 (196886371/10000000000) (17080402462836688169/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (4549804249/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4549804249/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4_piece_2 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A1 z1 (196886371/10000000000) (17080402462836688169/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (4549804249/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4549804249/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4_piece_3 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (4440303187/10000000000) (-5491648350101352921/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A1 z1 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A2 z2 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (520558911142883679/312500000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(520558911142883679/312500000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4_piece_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A0 z0 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (4440303187/10000000000) (-5491648350101352921/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (4440303187/10000000000) (-5491648350101352921/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (18199216998670924807/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(18199216998670924807/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4_piece_5 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A0 z0 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (4440303187/10000000000) (-5491648350101352921/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A2 z2 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (520558911142883679/312500000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(520558911142883679/312500000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4_piece_6 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A0 z0 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A1 z1 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (4440303187/10000000000) (-5491648350101352921/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (520558911142883679/312500000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(520558911142883679/312500000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4_piece_7 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (5682539261/1000000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A0 z0 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A1 z1 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5682539261/1000000000) A2 z2 (4440303187/10000000000) (-35164900961/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_024.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_024.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (15116553314473630649/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(15116553314473630649/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_4_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (8156085827/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    (hA2 : (1236773283/1000000000) ≤ A2) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (28547817/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (5682539261/1000000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (5682539261/1000000000) := ⟨hA1, by linarith⟩
  have hI2 : A2 ∈ Set.Icc (1236773283/1000000000) (5682539261/1000000000) := ⟨hA2, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (5682539261/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (5682539261/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (5682539261/1000000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_0 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_1 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (5682539261/1000000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_2 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_3 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (5682539261/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (5682539261/1000000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_4 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_5 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (5682539261/1000000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_6 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_9_4_4_4_piece_7 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))

theorem face_row_9_4_5_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7604800229/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (425579141/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(425579141/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_5_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7604800229/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (3184013473/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (3184013473/500000000) A1 z1 (196886371/10000000000) (9531101894585923517/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_025.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_025.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (4063196301/2000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4063196301/2000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_5_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7604800229/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (5744581783/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5744581783/1000000000) A0 z0 (2235207943/5000000000) (-35405802553/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_026.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_026.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 (2235207943/5000000000) (-2078987523107158289/2500000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9299754575274702369/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(9299754575274702369/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_5_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7604800229/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (5744581783/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (3184013473/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (5744581783/1000000000) A0 z0 (5251591877/10000000000) (-41655210481/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_026.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_026.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (3184013473/500000000) A1 z1 (5251591877/10000000000) (-1640787134446881/1250000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_025.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_025.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (18479967937049091833/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(18479967937049091833/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_4_5 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (7604800229/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (930109223/500000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (28547817/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (5744581783/1000000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (930109223/500000000) (3184013473/500000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (5744581783/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (3184013473/500000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_9_4_5_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_9_4_5_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (3184013473/500000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_9_4_5_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_9_4_5_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_9_6_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (6933342581/1000000000))
    (hA0 : A0 ∈ Set.Icc (251468487/100000000) (6933342581/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2053231599001/1000000000000) 0 (251468487/100000000) (6933342581/1000000000) A0 z0 0 (2170412959/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_012.1 face_endpoint_027.1
    (face_endpoint_012.2.trans (by norm_num)) (face_endpoint_027.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (2170412959/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2170412959/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_9_6 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (6933342581/1000000000))
    (hA0 : (251468487/100000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (28547817/5000000) := by
  have hI0 : A0 ∈ Set.Icc (251468487/100000000) (6933342581/1000000000) := ⟨hA0, by linarith⟩
  exact face_row_9_6_piece_0 A0 z0 hbudget hI0 hz0 hF0

theorem face_row_10_4_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4608028137/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (7151439/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4608028137/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (4608028137/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (4608028137/1000000000) A0 z0 0 (234347611/200000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_028.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_028.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (234347611/200000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(234347611/200000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4608028137/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (4608028137/1000000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (4608028137/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_10_4_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_10_4_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_10_4_4_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (2935414367/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7151439/500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (2935414367/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (4634055451/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (4634055451/1000000000) A1 z1 (196886371/10000000000) (10951445173239841679/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_029.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_029.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (5931913767/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5931913767/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (2935414367/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (4634055451/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (4634055451/1000000000) A0 z0 (3886653629/10000000000) (-30735704497/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_029.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_029.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (3886653629/10000000000) (-4806909368622194007/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (11863827536216381679/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(11863827536216381679/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (2935414367/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (4634055451/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (4634055451/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (4634055451/1000000000) A0 z0 (3886653629/10000000000) (-30735704497/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_029.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_029.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (4634055451/1000000000) A1 z1 (3886653629/10000000000) (-30735704497/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_029.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_029.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (5261798002719287843/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5261798002719287843/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (2935414367/500000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (4634055451/1000000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (4634055451/1000000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (4634055451/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (4634055451/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_10_4_4_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_10_4_4_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (4634055451/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_10_4_4_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_10_4_4_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_10_5_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1039874217/200000000))
    (hA0 : A0 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A0 z0 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (815401087/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(815401087/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_5_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1039874217/200000000))
    (hA0 : A0 ∈ Set.Icc (351253/125000) (1039874217/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (1039874217/200000000) A0 z0 0 (12906416341/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_007.1 face_endpoint_030.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_030.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (12906416341/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(12906416341/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_5 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1039874217/200000000))
    (hA0 : (930109223/500000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have hI0 : A0 ∈ Set.Icc (930109223/500000000) (1039874217/200000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (930109223/500000000) (1039874217/200000000) (351253/125000) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_10_5_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_10_5_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_10_4_4_4_piece_0 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (21454317/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(21454317/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4_piece_1 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (915993613/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A2 z2 (196886371/10000000000) (2131676758677251577/2000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2312023417/2000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2312023417/2000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4_piece_2 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (915993613/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A1 z1 (196886371/10000000000) (2131676758677251577/2000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2312023417/2000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2312023417/2000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4_piece_3 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (915993613/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (915993613/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (3855280301/10000000000) (-4768107674752998183/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A1 z1 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A2 z2 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2557820296439146437/2500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2557820296439146437/2500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4_piece_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (915993613/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A0 z0 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (3855280301/10000000000) (-4768107674752998183/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (3855280301/10000000000) (-4768107674752998183/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2312023417120717513/2000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2312023417120717513/2000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4_piece_5 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (915993613/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (915993613/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A0 z0 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (3855280301/10000000000) (-4768107674752998183/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A2 z2 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2557820296439146437/2500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2557820296439146437/2500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4_piece_6 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (915993613/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (915993613/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A0 z0 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A1 z1 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (3855280301/10000000000) (-4768107674752998183/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2557820296439146437/2500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2557820296439146437/2500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4_piece_7 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (915993613/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (915993613/200000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (915993613/200000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A0 z0 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A1 z1 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (915993613/200000000) A2 z2 (3855280301/10000000000) (-30484717873/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_031.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_031.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (8902445285909583931/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(8902445285909583931/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_4_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (7053514631/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    (hA2 : (1236773283/1000000000) ≤ A2) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/2500000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (915993613/200000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (915993613/200000000) := ⟨hA1, by linarith⟩
  have hI2 : A2 ∈ Set.Icc (1236773283/1000000000) (915993613/200000000) := ⟨hA2, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (915993613/200000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (915993613/200000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (915993613/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_0 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_1 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (915993613/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_2 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_3 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (915993613/200000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (915993613/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_4 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_5 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (915993613/200000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_6 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_10_4_4_4_piece_7 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))

theorem face_row_10_4_5_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (3231085841/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (425579141/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(425579141/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_5_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (3231085841/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (5225398399/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (5225398399/1000000000) A1 z1 (196886371/10000000000) (12031352340191679971/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_032.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_032.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (3265040517/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(3265040517/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_5_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (3231085841/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1150488309/250000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1150488309/250000000) A0 z0 (3868072887/10000000000) (-30587058561/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_033.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_033.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 (3868072887/10000000000) (-3597730267434936801/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (2920819706803378083/2500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2920819706803378083/2500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_5_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (3231085841/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1150488309/250000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (5225398399/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1150488309/250000000) A0 z0 (295745039/625000000) (-37497840457/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_033.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_033.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (5225398399/1000000000) A1 z1 (295745039/625000000) (-182281380977109/156250000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_032.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_032.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (356653343248424799/312500000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(356653343248424799/312500000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_4_5 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (3231085841/500000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (930109223/500000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/2500000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (1150488309/250000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (930109223/500000000) (5225398399/1000000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (1150488309/250000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (5225398399/1000000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_10_4_5_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_10_4_5_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (5225398399/1000000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_10_4_5_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_10_4_5_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_10_6_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (2895357017/500000000))
    (hA0 : A0 ∈ Set.Icc (251468487/100000000) (2895357017/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2053231599001/1000000000000) 0 (251468487/100000000) (2895357017/500000000) A0 z0 0 (14185680017/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_012.1 face_endpoint_034.1
    (face_endpoint_012.2.trans (by norm_num)) (face_endpoint_034.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (14185680017/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(14185680017/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_10_6 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (2895357017/500000000))
    (hA0 : (251468487/100000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/2500000) := by
  have hI0 : A0 ∈ Set.Icc (251468487/100000000) (2895357017/500000000) := ⟨hA0, by linarith⟩
  exact face_row_10_6_piece_0 A0 z0 hbudget hI0 hz0 hF0

theorem face_row_11_4_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (346539959/100000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (7151439/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (346539959/100000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (346539959/100000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (346539959/100000000) A0 z0 0 (5881608333/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_035.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_035.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (5881608333/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5881608333/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (346539959/100000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (346539959/100000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (346539959/100000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_11_4_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_11_4_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_11_4_4_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4728200187/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7151439/500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4728200187/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (436428363/125000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (436428363/125000000) A1 z1 (196886371/10000000000) (664112684532459327/1250000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_036.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_036.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (6000315849/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(6000315849/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4728200187/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (436428363/125000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (436428363/125000000) A0 z0 (1567285241/5000000000) (-24719039321/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_036.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_036.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1567285241/5000000000) (-1938376512909016203/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (375019740571190483/625000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(375019740571190483/625000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4728200187/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (436428363/125000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (436428363/125000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (436428363/125000000) A0 z0 (1567285241/5000000000) (-24719039321/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_036.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_036.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (436428363/125000000) A1 z1 (1567285241/5000000000) (-24719039321/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_036.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_036.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (2466630505378540067/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2466630505378540067/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (4728200187/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (436428363/125000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (436428363/125000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (436428363/125000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (436428363/125000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_11_4_4_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_11_4_4_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (436428363/125000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_11_4_4_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_11_4_4_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_11_5_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (2028371269/500000000))
    (hA0 : A0 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A0 z0 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (815401087/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(815401087/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_5_piece_1 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (2028371269/500000000))
    (hA0 : A0 ∈ Set.Icc (351253/125000) (2028371269/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2028371269/500000000) A0 z0 0 (6730241131/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_007.1 face_endpoint_037.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_037.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (6730241131/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(6730241131/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_5 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (2028371269/500000000))
    (hA0 : (930109223/500000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (930109223/500000000) (2028371269/500000000) := ⟨hA0, by linarith⟩
  rcases rational_face_piece_coverage (930109223/500000000) (2028371269/500000000) (351253/125000) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_11_5_piece_0 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_left _ _))
  ·
    norm_num at hP0
    exact face_row_11_5_piece_1 A0 z0 hbudget hP0 hz0 (hF0.trans (min_le_right _ _))

theorem face_row_11_4_4_4_piece_0 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (21454317/1000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(21454317/1000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_piece_1 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (869349217/250000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A2 z2 (196886371/10000000000) (1312895655533178493/2500000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (371014667/625000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(371014667/625000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_piece_2 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (869349217/250000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A1 z1 (196886371/10000000000) (1312895655533178493/2500000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (371014667/625000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(371014667/625000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_piece_3 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (869349217/250000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (869349217/250000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (3123862549/10000000000) (-3863509740367478367/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A1 z1 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A2 z2 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (4873069241522574899/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4873069241522574899/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_piece_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (869349217/250000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A0 z0 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (3123862549/10000000000) (-3863509740367478367/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (3123862549/10000000000) (-3863509740367478367/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (1484058668138774133/2500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1484058668138774133/2500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_piece_5 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (869349217/250000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (869349217/250000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A0 z0 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (3123862549/10000000000) (-3863509740367478367/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A2 z2 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (4873069241522574899/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4873069241522574899/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_piece_6 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (869349217/250000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (869349217/250000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A0 z0 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A1 z1 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (3123862549/10000000000) (-3863509740367478367/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (4873069241522574899/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(4873069241522574899/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_piece_7 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (869349217/250000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (869349217/250000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (869349217/250000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A0 z0 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A1 z1 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (869349217/250000000) A2 z2 (3123862549/10000000000) (-24633375857/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_038.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_038.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (1904951905245026633/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1904951905245026633/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (2975471717/500000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    (hA2 : (1236773283/1000000000) ≤ A2) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (869349217/250000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (869349217/250000000) := ⟨hA1, by linarith⟩
  have hI2 : A2 ∈ Set.Icc (1236773283/1000000000) (869349217/250000000) := ⟨hA2, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (869349217/250000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (869349217/250000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (869349217/250000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_0 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_1 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (869349217/250000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_2 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_3 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (869349217/250000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (869349217/250000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_4 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_5 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (869349217/250000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_6 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_4_piece_7 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))

theorem face_row_11_4_5_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1063908627/200000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (425579141/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(425579141/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_5_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1063908627/200000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (1020692463/250000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (1020692463/250000000) A1 z1 (196886371/10000000000) (1513362503802878227/2500000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_039.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_039.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (1371458351/2000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1371458351/2000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_5_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1063908627/200000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (3459324689/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3459324689/1000000000) A0 z0 (622000361/2000000000) (-4904497981/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_040.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_040.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 (622000361/2000000000) (-578528272475429503/1000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (1170801609174212729/2000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1170801609174212729/2000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_5_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1063908627/200000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (3459324689/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (1020692463/250000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3459324689/1000000000) A0 z0 (4106467611/10000000000) (-32494216353/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_040.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_040.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (1020692463/250000000) A1 z1 (4106467611/10000000000) (-1238558800641583/1250000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_039.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_039.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (1087443582692447297/2000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1087443582692447297/2000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_5 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1063908627/200000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (930109223/500000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (3459324689/1000000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (930109223/500000000) (1020692463/250000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (3459324689/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (1020692463/250000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_11_4_5_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_11_4_5_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (1020692463/250000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_11_4_5_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_11_4_5_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_11_6_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4648085487/1000000000))
    (hA0 : A0 ∈ Set.Icc (251468487/100000000) (4648085487/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2053231599001/1000000000000) 0 (251468487/100000000) (4648085487/1000000000) A0 z0 0 (921321339/1250000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_012.1 face_endpoint_041.1
    (face_endpoint_012.2.trans (by norm_num)) (face_endpoint_041.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (921321339/1250000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(921321339/1250000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_6 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (4648085487/1000000000))
    (hA0 : (251468487/100000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (251468487/100000000) (4648085487/1000000000) := ⟨hA0, by linarith⟩
  exact face_row_11_6_piece_0 A0 z0 hbudget hI0 hz0 hF0

theorem face_row_11_4_4_4_4_piece_0 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (7151439/250000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7151439/250000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_1 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (196886371/10000000000) (2338028392412941939/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (5334286273/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5334286273/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_2 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (196886371/10000000000) (2338028392412941939/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (5334286273/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5334286273/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_3 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (430919381999682183/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(430919381999682183/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_4 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (196886371/10000000000) (2338028392412941939/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (5334286273/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5334286273/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_5 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (430919381999682183/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(430919381999682183/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_6 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (430919381999682183/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(430919381999682183/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_7 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (410512670697712267/1250000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(410512670697712267/1250000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_8 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (1333571568602986381/2500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1333571568602986381/2500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_9 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (430919381999682183/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(430919381999682183/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_10 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (430919381999682183/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(430919381999682183/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_11 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (410512670697712267/1250000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(410512670697712267/1250000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_12 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (430919381999682183/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(430919381999682183/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_13 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A2 z2 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (410512670697712267/1250000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(410512670697712267/1250000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_14 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A3 z3 (1509521891/5000000000) (-1866936344892438153/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (410512670697712267/1250000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(410512670697712267/1250000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4_piece_15 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2)
    (hA3 : A3 ∈ Set.Icc (8/5) (1671597391/500000000)) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A0 z0 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A1 z1 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A2 z2 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have H3 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1671597391/500000000) A3 z3 (1509521891/5000000000) (-23794825721/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA3 hz3 hF3 face_endpoint_002.1 face_endpoint_042.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_042.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (1129504455583287221/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1129504455583287221/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_4_4 (A0 A1 A2 A3 z0 z1 z2 z3 : ℝ)
    (hbudget : (A0+A1+A2+A3) ≤ (7053514631/1000000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    (hA2 : (1236773283/1000000000) ≤ A2) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A2) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A2))
    (hA3 : (1236773283/1000000000) ≤ A3) (hz3 : 0 ≤ z3)
    (hF3 : z3 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A3) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A3))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2+holePhi paperBFaceEpsilon z3) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (1671597391/500000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (1671597391/500000000) := ⟨hA1, by linarith⟩
  have hI2 : A2 ∈ Set.Icc (1236773283/1000000000) (1671597391/500000000) := ⟨hA2, by linarith⟩
  have hI3 : A3 ∈ Set.Icc (1236773283/1000000000) (1671597391/500000000) := ⟨hA3, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_0 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_1 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_2 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_3 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_4 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_5 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_6 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_7 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_8 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_9 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_10 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_11 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_12 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_13 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))
      ·
        norm_num at hP2
        rcases rational_face_piece_coverage (1236773283/1000000000) (1671597391/500000000) (8/5) A3 hI3 with hP3 | hP3
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_14 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_left _ _))
        ·
          norm_num at hP3
          exact face_row_11_4_4_4_4_piece_15 A0 A1 A2 A3 z0 z1 z2 z3 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _)) hP3 hz3 (hF3.trans (min_le_right _ _))

theorem face_row_11_4_4_5_piece_0 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 0 (7151439/1000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A2 z2 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (886915477/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(886915477/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5_piece_1 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (351253/125000) (2014341233/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2014341233/500000000) A2 z2 (196886371/10000000000) (2900433282178964557/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_007.1 face_endpoint_043.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_043.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (1318811847/2000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1318811847/2000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5_piece_2 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (3068052669/10000000000) (-3794485571856042327/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A1 z1 (3068052669/10000000000) (-24186896817/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A2 z2 (3068052669/10000000000) (-2853624084086666187/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (5610068032647511707/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5610068032647511707/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5_piece_3 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (351253/125000) (2014341233/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (2036360981/5000000000) (-2518516855844470623/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A1 z1 (2036360981/5000000000) (-32224251161/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2014341233/500000000) A2 z2 (2036360981/5000000000) (-613352770096693/625000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_007.1 face_endpoint_043.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_043.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2593121357572185769/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2593121357572185769/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5_piece_4 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A0 z0 (3068052669/10000000000) (-24186896817/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (3068052669/10000000000) (-3794485571856042327/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A2 z2 (3068052669/10000000000) (-2853624084086666187/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (5610068032647511707/10000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(5610068032647511707/10000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5_piece_5 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1)
    (hA2 : A2 ∈ Set.Icc (351253/125000) (2014341233/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A0 z0 (2036360981/5000000000) (-32224251161/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A1 z1 (2036360981/5000000000) (-2518516855844470623/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2014341233/500000000) A2 z2 (2036360981/5000000000) (-613352770096693/625000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_007.1 face_endpoint_043.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_043.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2593121357572185769/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2593121357572185769/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5_piece_6 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A0 z0 (3068052669/10000000000) (-24186896817/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A1 z1 (3068052669/10000000000) (-24186896817/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A2 z2 (3068052669/10000000000) (-2853624084086666187/5000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (2283587120551777017/5000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(2283587120551777017/5000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5_piece_7 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (8/5) (3405237303/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1)
    (hA2 : A2 ∈ Set.Icc (351253/125000) (2014341233/500000000)) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A2)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A0 z0 (2036360981/5000000000) (-32224251161/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (3405237303/1000000000) A1 z1 (2036360981/5000000000) (-32224251161/50000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_002.1 face_endpoint_044.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_044.2.trans (by norm_num))
  have H2 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2014341233/500000000) A2 z2 (2036360981/5000000000) (-613352770096693/625000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA2 hz2 hF2 face_endpoint_007.1 face_endpoint_043.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_043.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (236151637164582049/625000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(236151637164582049/625000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_4_5 (A0 A1 A2 z0 z1 z2 : ℝ)
    (hbudget : (A0+A1+A2) ≤ (812778629/125000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (1236773283/1000000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A1))
    (hA2 : (930109223/500000000) ≤ A2) (hz2 : 0 ≤ z2)
    (hF2 : z2 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A2) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A2))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1+holePhi paperBFaceEpsilon z2) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (3405237303/1000000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (1236773283/1000000000) (3405237303/1000000000) := ⟨hA1, by linarith⟩
  have hI2 : A2 ∈ Set.Icc (930109223/500000000) (2014341233/500000000) := ⟨hA2, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (3405237303/1000000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (3405237303/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (930109223/500000000) (2014341233/500000000) (351253/125000) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_0 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_1 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (930109223/500000000) (2014341233/500000000) (351253/125000) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_2 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_3 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (1236773283/1000000000) (3405237303/1000000000) (8/5) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (930109223/500000000) (2014341233/500000000) (351253/125000) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_4 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_5 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))
    ·
      norm_num at hP1
      rcases rational_face_piece_coverage (930109223/500000000) (2014341233/500000000) (351253/125000) A2 hI2 with hP2 | hP2
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_6 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_left _ _))
      ·
        norm_num at hP2
        exact face_row_11_4_4_5_piece_7 A0 A1 A2 z0 z1 z2 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _)) hP2 hz2 (hF2.trans (min_le_right _ _))

theorem face_row_11_4_6_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : A0 ∈ Set.Icc (1236773283/1000000000) (8/5)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (251468487/100000000) (4674112801/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-984492403823/1000000000000) 0 (1236773283/1000000000) (8/5) A0 z0 (196886371/10000000000) (-243503803439625993/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_000.1 face_endpoint_001.1
    (face_endpoint_000.2.trans (by norm_num)) (face_endpoint_001.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2053231599001/1000000000000) 0 (251468487/100000000) (4674112801/1000000000) A1 z1 (196886371/10000000000) (6595104381966464829/10000000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_012.1 face_endpoint_045.1
    (face_endpoint_012.2.trans (by norm_num)) (face_endpoint_045.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (7515373489/10000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(7515373489/10000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_6_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : A0 ∈ Set.Icc (8/5) (1698100607/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (251468487/100000000) (4674112801/1000000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) (8/5) (1698100607/500000000) A0 z0 (696052263/2000000000) (-5496913197/10000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_002.1 face_endpoint_046.1
    (face_endpoint_002.2.trans (by norm_num)) (face_endpoint_046.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2053231599001/1000000000000) 0 (251468487/100000000) (4674112801/1000000000) A1 z1 (696052263/2000000000) (-175035209449536081/200000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_012.1 face_endpoint_045.1
    (face_endpoint_012.2.trans (by norm_num)) (face_endpoint_045.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (632275450604023641/1000000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(632275450604023641/1000000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_4_6 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : (1236773283/1000000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-984492403823/1000000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-6075926171/250000000000) (229228166653/1000000000000) A0))
    (hA1 : (251468487/100000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2053231599001/1000000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1236773283/1000000000) (1698100607/500000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (251468487/100000000) (4674112801/1000000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (1236773283/1000000000) (1698100607/500000000) (8/5) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    exact face_row_11_4_6_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hI1 hz1 hF1
  ·
    norm_num at hP0
    exact face_row_11_4_6_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hI1 hz1 hF1

theorem face_row_11_5_5_piece_0 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : A0 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A0 z0 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 0 (815401087/5000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (815401087/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(815401087/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_5_5_piece_1 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : A0 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (2025333819/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A0 z0 (17169853/100000000) (-15969838632854219/50000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2025333819/500000000) A1 z1 (17169853/100000000) (-1271242118158607/50000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_047.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_047.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (3350344183/5000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(3350344183/5000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_5_5_piece_2 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : A0 ∈ Set.Icc (351253/125000) (2025333819/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (930109223/500000000) (351253/125000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2025333819/500000000) A0 z0 (2043248389/5000000000) (-615771992818917/625000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_007.1 face_endpoint_047.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_047.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-379715500353/250000000000) 0 (930109223/500000000) (351253/125000) A1 z1 (2043248389/5000000000) (-1900444171488791747/2500000000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_005.1 face_endpoint_006.1
    (face_endpoint_005.2.trans (by norm_num)) (face_endpoint_006.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (1675172091583299591/2500000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1675172091583299591/2500000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_5_5_piece_3 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : A0 ∈ Set.Icc (351253/125000) (2025333819/500000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0)
    (hA1 : A1 ∈ Set.Icc (351253/125000) (2025333819/500000000)) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2025333819/500000000) A0 z0 (2043248389/5000000000) (-615771992818917/625000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_007.1 face_endpoint_047.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_047.2.trans (by norm_num))
  have H1 := numerical_face_piece_admission (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) (351253/125000) (2025333819/500000000) A1 z1 (2043248389/5000000000) (-615771992818917/625000000000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA1 hz1 hF1 face_endpoint_007.1 face_endpoint_047.1
    (face_endpoint_007.2.trans (by norm_num)) (face_endpoint_047.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (556264145898211669/1250000000000000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(556264145898211669/1250000000000000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_5_5 (A0 A1 z0 z1 : ℝ)
    (hbudget : (A0+A1) ≤ (1477721521/250000000))
    (hA0 : (930109223/500000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A0) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A0))
    (hA1 : (930109223/500000000) ≤ A1) (hz1 : 0 ≤ z1)
    (hF1 : z1 ≤ min (rationalFaceEnvelope (12757759077/15625000000) (-379715500353/250000000000) 0 A1) (rationalFaceEnvelope (12757759077/15625000000) (-2489266621/7812500000) (229228166653/1000000000000) A1))
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0+holePhi paperBFaceEpsilon z1) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (930109223/500000000) (2025333819/500000000) := ⟨hA0, by linarith⟩
  have hI1 : A1 ∈ Set.Icc (930109223/500000000) (2025333819/500000000) := ⟨hA1, by linarith⟩
  rcases rational_face_piece_coverage (930109223/500000000) (2025333819/500000000) (351253/125000) A0 hI0 with hP0 | hP0
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (2025333819/500000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_11_5_5_piece_0 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_11_5_5_piece_1 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_left _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))
  ·
    norm_num at hP0
    rcases rational_face_piece_coverage (930109223/500000000) (2025333819/500000000) (351253/125000) A1 hI1 with hP1 | hP1
    ·
      norm_num at hP1
      exact face_row_11_5_5_piece_2 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_left _ _))
    ·
      norm_num at hP1
      exact face_row_11_5_5_piece_3 A0 A1 z0 z1 hbudget hP0 hz0 (hF0.trans (min_le_right _ _)) hP1 hz1 (hF1.trans (min_le_right _ _))

theorem face_row_11_7_piece_0 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1047885687/200000000))
    (hA0 : A0 ∈ Set.Icc (1584575647/500000000) (1047885687/200000000)) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-258760119659/100000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have H0 := numerical_face_piece_admission (12757759077/15625000000) (-258760119659/100000000000) 0 (1584575647/500000000) (1047885687/200000000) A0 z0 0 (1755461841/2500000000)
    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)
    hA0 hz0 hF0 face_endpoint_048.1 face_endpoint_049.1
    (face_endpoint_048.2.trans (by norm_num)) (face_endpoint_049.2.trans (by norm_num))
  have hsum : (holePhi paperBFaceEpsilon z0) ≤ (1755461841/2500000000) := by linarith
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(1755461841/2500000000) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by norm_num

theorem face_row_11_7 (A0 z0 : ℝ)
    (hbudget : (A0) ≤ (1047885687/200000000))
    (hA0 : (1584575647/500000000) ≤ A0) (hz0 : 0 ≤ z0)
    (hF0 : z0 ≤ rationalFaceEnvelope (12757759077/15625000000) (-258760119659/100000000000) 0 A0)
    : ((158731/100000) : ℝ)^2*(holePhi paperBFaceEpsilon z0) ≤ (9515939/5000000) := by
  have hI0 : A0 ∈ Set.Icc (1584575647/500000000) (1047885687/200000000) := ⟨hA0, by linarith⟩
  exact face_row_11_7_piece_0 A0 z0 hbudget hI0 hz0 hF0

theorem global_contact_row_7 (z : ℝ) (hG : z ≤ (2711091707/500000000)) :
    ((158731/100000) : ℝ)^2*holePhi paperBFaceEpsilon z ≤ (9515939/1000000) := by
  have He : holePhi paperBFaceEpsilon (2711091707/500000000) ≤ (37715461727/10000000000) := by
    simpa [rationalFaceEnvelope] using face_endpoint_050.2
  have H := (actual_hole_le_at_upper z (2711091707/500000000) hG (by norm_num) (by norm_num)).trans He
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(37715461727/10000000000) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := by norm_num

theorem global_contact_row_8 (z : ℝ) (hG : z ≤ (2260968901/500000000)) :
    ((158731/100000) : ℝ)^2*holePhi paperBFaceEpsilon z ≤ (9515939/1250000) := by
  have He : holePhi paperBFaceEpsilon (2260968901/500000000) ≤ (29569049953/10000000000) := by
    simpa [rationalFaceEnvelope] using face_endpoint_051.2
  have H := (actual_hole_le_at_upper z (2260968901/500000000) hG (by norm_num) (by norm_num)).trans He
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(29569049953/10000000000) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := by norm_num

theorem global_contact_row_9 (z : ℝ) (hG : z ≤ (3621692189/1000000000)) :
    ((158731/100000) : ℝ)^2*holePhi paperBFaceEpsilon z ≤ (28547817/5000000) := by
  have He : holePhi paperBFaceEpsilon (3621692189/1000000000) ≤ (21820100843/10000000000) := by
    simpa [rationalFaceEnvelope] using face_endpoint_052.2
  have H := (actual_hole_le_at_upper z (3621692189/1000000000) hG (by norm_num) (by norm_num)).trans He
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(21820100843/10000000000) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := by norm_num

theorem global_contact_row_10 (z : ℝ) (hG : z ≤ (2721446577/1000000000)) :
    ((158731/100000) : ℝ)^2*holePhi paperBFaceEpsilon z ≤ (9515939/2500000) := by
  have He : holePhi paperBFaceEpsilon (2721446577/1000000000) ≤ (14546636687/10000000000) := by
    simpa [rationalFaceEnvelope] using face_endpoint_053.2
  have H := (actual_hole_le_at_upper z (2721446577/1000000000) hG (by norm_num) (by norm_num)).trans He
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(14546636687/10000000000) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := by norm_num

theorem global_contact_row_11 (z : ℝ) (hG : z ≤ (1736954173/1000000000)) :
    ((158731/100000) : ℝ)^2*holePhi paperBFaceEpsilon z ≤ (9515939/5000000) := by
  have He : holePhi paperBFaceEpsilon (1736954173/1000000000) ≤ (458553591/625000000) := by
    simpa [rationalFaceEnvelope] using face_endpoint_054.2
  have H := (actual_hole_le_at_upper z (1736954173/1000000000) hG (by norm_num) (by norm_num)).trans He
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(458553591/625000000) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := by norm_num

theorem marked_hexagon_contact_row (z : ℝ) (hG : z ≤ (2723462703/500000000)) :
    ((158731/100000) : ℝ)^2*holePhi paperBFaceEpsilon z ≤ (764826441/80000000) := by
  have He : holePhi paperBFaceEpsilon (2723462703/500000000) ≤ (37944549161/10000000000) := by
    simpa [rationalFaceEnvelope] using face_endpoint_055.2
  have H := (actual_hole_le_at_upper z (2723462703/500000000) hG (by norm_num) (by norm_num)).trans He
  calc
    _ ≤ ((158731/100000) : ℝ)^2*(37944549161/10000000000) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := by norm_num


#print axioms face_row_11_5_5
#print axioms face_row_11_7
#print axioms global_contact_row_7
#print axioms global_contact_row_11
#print axioms marked_hexagon_contact_row
end Erdos1084.Chain3D.PaperB
