import PaperBUniform.SixQuadPentagonBridge

/-! Closing the actual hub bearings requires at least two distinct
distorted short pairs. This is a property of the original graph. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion SixQuadPentagonCensusGrid
open scoped RealInnerProductSpace

noncomputable section

variable {X : Finset Pt} {o : Pt}

private theorem one_distortion_forces_other_short_contact (hX : UnitSeparated X)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (hFew : (starDistortedShortPairs X o).card ≤ 1)
    {i j k l : Fin 6} (hij : i < j) (hkl : k < l) (hDifferent : (i,j) ≠ (k,l))
    (heij : quadPentagonEdge i j = true) (hekl : quadPentagonEdge k l = true)
    (hd : ⟪contactStarRay (v i),contactStarRay (v j)⟫ ≠ (1/2:ℝ)) :
    ⟪contactStarRay (v k),contactStarRay (v l)⟫ = (1/2:ℝ) := by
  have hMember {a b : Fin 6} (hab : quadPentagonEdge a b = true)
      (hne : ⟪contactStarRay (v a),contactStarRay (v b)⟫ ≠ (1/2:ℝ)) :
      shortIndexPair (v a) (v b) ∈ starDistortedShortPairs X o := by
    have hShort := (hEdge a b).mp hab
    refine Finset.mem_filter.mpr ⟨short_index_pair_mem hShort,?_⟩
    rw [short_index_pair_distortion]
    exact sub_pos.mpr (lt_of_le_of_ne (contactStarRay_inner_le_half hX _ _ hShort.ne) hne)
  by_contra hd'
  have H := Finset.card_le_one.mp hFew _ (hMember heij hd) _ (hMember hekl hd')
  rcases short_index_pair_eq_endpoints H with ⟨hIK,hJL⟩ | ⟨hIL,hJK⟩
  · exact hDifferent (Prod.ext (v.injective hIK) (v.injective hJL))
  · rw [v.injective hIL,v.injective hJK] at hij
    exact (not_lt_of_ge hkl.le) hij

theorem actual_quad_pentagon_at_least_two_distortions (hX : UnitSeparated X)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (hTurn : QuadPentagonHubTurn hX v hEdge) : 2 ≤ (starDistortedShortPairs X o).card := by
  by_contra hFew'
  have hFew : (starDistortedShortPairs X o).card ≤ 1 := by omega
  let V (i : Fin 6) := contactStarRay (v i)
  let U := V 5
  let P (i j : Fin 6) := ⟪V i,V j⟫
  let A := quadPentagonBearing v
  have hAdj {i j : Fin 6} (h : quadPentagonEdge i j = true) :
      (contactShortGraph X o).Adj (v i) (v j) := (hEdge i j).mp h
  obtain ⟨hClosed,hZ,_⟩ := actual_quad_pentagon_bridge_geometry hX v hEdge hTurn
  have hHeight {i : Fin 6} (h : quadPentagonEdge 5 i = true) :
      P 5 i ∈ Icc (1/3:ℝ) (1/2) := by
    have H := hAdj h
    exact ⟨H.2.le,contactStarRay_inner_le_half hX _ _ H.ne⟩
  have hAngleCos (i j : Fin 6) : Real.cos (A i j) = triangleAngleCos (P i j) (P 5 i) (P 5 j) :=
    actualTriangleAngle_cos U (V i) (V j) (contactStarRay_norm _) (contactStarRay_norm _)
      (contactStarRay_norm _)
  have hAngleUpper {i j : Fin 6} {m a : ℝ}
      (hCos : m ≤ Real.cos (A i j)) (hArc : Real.arccos m ≤ a) : A i j ≤ a := by
    have H := (Real.arccos_le_arccos hCos).trans hArc
    have e : A i j = Real.arccos (Real.cos (A i j)) :=
      (Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)).symm
    exact e.le.trans H
  have hRim {i j : Fin 6} (hi : quadPentagonEdge 5 i = true) (hj : quadPentagonEdge 5 j = true)
      (hij : quadPentagonEdge i j = true) : A i j ≤ 1.4595 := by
    apply hAngleUpper _ short_corner_arccos_upper
    exact (actualTriangleAngle_cos_bounds U (V i) (V j)
      (contactStarRay_norm _) (contactStarRay_norm _) (contactStarRay_norm _)
      (hHeight hi).1 (hHeight hi).2 (hHeight hj).1 (hHeight hj).2
      (hAdj hij).2.le (contactStarRay_inner_le_half hX _ _ (hAdj hij).ne)).1
  have hRimExact {i j : Fin 6} (hi : quadPentagonEdge 5 i = true)
      (hj : quadPentagonEdge 5 j = true) (hij : P i j = 1/2) : A i j ≤ 1.231 := by
    apply hAngleUpper _ equilateral_bearing_arccos_upper
    rw [hAngleCos,hij]
    exact exact_rim_bearing_cos_lower (hHeight hi) (hHeight hj)
  have hBridge {i : Fin 6} (hi : quadPentagonEdge 5 i = true)
      (hj : quadPentagonEdge i 1 = true) : A i 1 ≤ 1.394 := by
    apply hAngleUpper (m:=0.176)
    · rw [hAngleCos]
      exact short_bridge_bearing_cos_lower (hAdj hj).2.le (hHeight hi) hZ
    · have H : Real.cos (1.394:ℝ) ≤ 0.176 :=
        (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans (by norm_num)
      have H' := Real.arccos_le_arccos H
      rwa [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at H'
  have hBridgeExact {i : Fin 6} (hi : quadPentagonEdge 5 i = true) (hj : P i 1 = 1/2) :
      A i 1 ≤ 1.160 := by
    apply hAngleUpper _ exact_bridge_bearing_arccos_upper
    rw [hAngleCos,hj]
    exact exact_bridge_bearing_cos_lower (hHeight hi) hZ
  have hRest {i j k l : Fin 6} (hij : i < j) (hkl : k < l) (hDifferent : (i,j) ≠ (k,l))
      (hi : quadPentagonEdge i j = true) (hk : quadPentagonEdge k l = true)
      (hBad : P i j ≠ 1/2) : P k l = 1/2 :=
    one_distortion_forces_other_short_contact hX v hEdge hFew hij hkl hDifferent hi hk hBad
  have hSymm (i j : Fin 6) : P i j = P j i := real_inner_comm _ _
  by_cases h01 : P 0 1 = 1/2
  · by_cases h12 : P 1 2 = 1/2
    · have h01' := hBridgeExact (i:=0) (by decide) h01
      have h21 := hBridgeExact (i:=2) (by decide) ((hSymm 2 1).trans h12)
      have hRimSum : A 2 3+A 3 4+A 4 0 ≤ 2*1.231+1.4595 := by
        by_cases h23 : P 2 3 = 1/2
        · have H := hRimExact (i:=2) (j:=3) (by decide) (by decide) h23
          by_cases h34 : P 3 4 = 1/2
          · have H' := hRimExact (i:=3) (j:=4) (by decide) (by decide) h34
            linarith only [H,H',hRim (i:=4) (j:=0) (by decide) (by decide) (by decide)]
          · have h04 := hRest (i:=3) (j:=4) (k:=0) (l:=4)
              (by decide) (by decide) (by decide) (by decide) (by decide) h34
            have H' := hRimExact (i:=4) (j:=0) (by decide) (by decide) ((hSymm 4 0).trans h04)
            linarith only [H,H',hRim (i:=3) (j:=4) (by decide) (by decide) (by decide)]
        · have h34 := hRest (i:=2) (j:=3) (k:=3) (l:=4)
            (by decide) (by decide) (by decide) (by decide) (by decide) h23
          have h04 := hRest (i:=2) (j:=3) (k:=0) (l:=4)
            (by decide) (by decide) (by decide) (by decide) (by decide) h23
          have H := hRimExact (i:=3) (j:=4) (by decide) (by decide) h34
          have H' := hRimExact (i:=4) (j:=0) (by decide) (by decide) ((hSymm 4 0).trans h04)
          linarith only [H,H',hRim (i:=2) (j:=3) (by decide) (by decide) (by decide)]
      change A 2 3+A 3 4+A 4 0+A 2 1+A 0 1 = 2*Real.pi at hClosed
      linarith only [hClosed,hRimSum,h01',h21,Real.pi_gt_d20]
    · have h23 := hRest (i:=1) (j:=2) (k:=2) (l:=3)
        (by decide) (by decide) (by decide) (by decide) (by decide) h12
      have h34 := hRest (i:=1) (j:=2) (k:=3) (l:=4)
        (by decide) (by decide) (by decide) (by decide) (by decide) h12
      have h04 := hRest (i:=1) (j:=2) (k:=0) (l:=4)
        (by decide) (by decide) (by decide) (by decide) (by decide) h12
      have hA := hRimExact (i:=2) (j:=3) (by decide) (by decide) h23
      have hB := hRimExact (i:=3) (j:=4) (by decide) (by decide) h34
      have hC := hRimExact (i:=4) (j:=0) (by decide) (by decide) ((hSymm 4 0).trans h04)
      have hD := hBridge (i:=2) (by decide) (by decide)
      have hE := hBridgeExact (i:=0) (by decide) h01
      change A 2 3+A 3 4+A 4 0+A 2 1+A 0 1 = 2*Real.pi at hClosed
      linarith only [hClosed,hA,hB,hC,hD,hE,Real.pi_gt_d20]
  · have h12 := hRest (i:=0) (j:=1) (k:=1) (l:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) h01
    have h23 := hRest (i:=0) (j:=1) (k:=2) (l:=3)
      (by decide) (by decide) (by decide) (by decide) (by decide) h01
    have h34 := hRest (i:=0) (j:=1) (k:=3) (l:=4)
      (by decide) (by decide) (by decide) (by decide) (by decide) h01
    have h04 := hRest (i:=0) (j:=1) (k:=0) (l:=4)
      (by decide) (by decide) (by decide) (by decide) (by decide) h01
    have hA := hRimExact (i:=2) (j:=3) (by decide) (by decide) h23
    have hB := hRimExact (i:=3) (j:=4) (by decide) (by decide) h34
    have hC := hRimExact (i:=4) (j:=0) (by decide) (by decide) ((hSymm 4 0).trans h04)
    have hD := hBridgeExact (i:=2) (by decide) ((hSymm 2 1).trans h12)
    have hE := hBridge (i:=0) (by decide) (by decide)
    change A 2 3+A 3 4+A 4 0+A 2 1+A 0 1 = 2*Real.pi at hClosed
    linarith only [hClosed,hA,hB,hC,hD,hE,Real.pi_gt_d20]

#print axioms actual_quad_pentagon_at_least_two_distortions

end
end Erdos1084.PaperBUniform
