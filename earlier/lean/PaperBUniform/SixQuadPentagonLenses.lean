import PaperBUniform.PhysicalCapFrontier
import PaperBUniform.SixHexagonPhysicalLensNumerics
import PaperBUniform.SixQuadPentagonRRegion
import PaperBUniform.ShortFlipPair
import PaperBUniform.SixQuadPentagonBridge
import PaperBUniform.PhysicalActiveDiagonal

/-! Exclude physical lenses using the literal five-dart face and the
actual short flips in the admitted quadrilateral–pentagon graph. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open SixQuadPentagonCensusGrid SixQuadPentagonWalkGrid
open scoped RealInnerProductSpace

noncomputable section

variable {X : Finset Pt} {o : Pt}

local notation "c₀" => (100000/158731:ℝ)

theorem actual_pentagon_physical_cap_five_disjoint (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (r : ActualDartOrbit (o:=o) hX) (e : Fin 5 ≃ ActualOrbitDart hX r)
    (he : ∀ i, (e i).val = pentWalkDart v hEdge i) :
    Disjoint (actualDartOrbitRegion hX r).val (unitCap (contactStarRay (v 5)) c₀) := by
  let g := e.trans (orbitDartsAsRegionDarts hX hconn r)
  apply physical_cap_disjoint_of_no_face_dart hX hconn
  intro d
  obtain ⟨i,hi⟩ := g.surjective d
  have hd : d.val = pentWalkDart v hEdge i := by
    rw [←hi]
    exact he i
  have hne (j : Fin 5) : (5:Fin 6) ≠ pentVertex j := by
    intro h
    have H := congrArg Fin.val h
    change (5:ℕ) = j.val at H
    omega
  rw [hd]
  exact ⟨fun h => hne i (v.injective h),fun h => hne (i+1) (v.injective h)⟩

theorem actual_pentagon_physical_lens_one_five_zero (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (r : ActualDartOrbit (o:=o) hX) (e : Fin 5 ≃ ActualOrbitDart hX r)
    (he : ∀ i, (e i).val = pentWalkDart v hEdge i) :
    solidAngle.real ((actualDartOrbitRegion hX r).val ∩
      unitLens (contactStarRay (v 1)) (contactStarRay (v 5)) c₀) = 0 := by
  have hDisj := actual_pentagon_physical_cap_five_disjoint hX hconn v hEdge r e he
  have H : Disjoint (actualDartOrbitRegion hX r).val
      (unitLens (contactStarRay (v 1)) (contactStarRay (v 5)) c₀) :=
    hDisj.mono_right inter_subset_right
  rw [H.eq_bot]
  simp [Measure.real]

theorem actual_quad_pentagon_flip_lenses_zero (hX : UnitSeparated X)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val ∩ unitLens (contactStarRay (v 0)) (contactStarRay (v 3)) c₀) = 0 ∧
    solidAngle.real (F.val ∩ unitLens (contactStarRay (v 2)) (contactStarRay (v 4)) c₀) = 0 := by
  have hZero {i j : Fin 6} (hDot : ⟪contactStarRay (v i),contactStarRay (v j)⟫ ≤ -(1/4:ℝ)) :
      solidAngle.real (F.val ∩ unitLens (contactStarRay (v i)) (contactStarRay (v j)) c₀) = 0 := by
    have H := actual_physical_lens_null_of_flip (contactStarRay_norm (v i))
      (contactStarRay_norm (v j)) hDot
    exact le_antisymm ((measureReal_mono (μ:=solidAngle) inter_subset_right).trans_eq H)
      ENNReal.toReal_nonneg
  have hAdj (i j : Fin 6) (h : quadPentagonEdge i j = true) :
      (contactShortGraph X o).Adj (v i) (v j) := (hEdge i j).mp h
  refine ⟨hZero (short_flip_pair_dot_le hX (v 4) (v 5) (v 0) (v 3)
    (hAdj 4 5 (by decide)) (hAdj 4 0 (by decide)) (hAdj 5 0 (by decide))
    (hAdj 4 3 (by decide)) (hAdj 5 3 (by decide)) (fun h => (by decide : (0:Fin 6) ≠ 3) (v.injective h))),
    hZero (short_flip_pair_dot_le hX (v 3) (v 5) (v 2) (v 4)
    (hAdj 3 5 (by decide)) (hAdj 3 2 (by decide)) (hAdj 5 2 (by decide))
    (hAdj 3 4 (by decide)) (hAdj 5 4 (by decide)) (fun h => (by decide : (2:Fin 6) ≠ 4) (v.injective h)))⟩

theorem actual_quad_pentagon_bridge_lenses_le (hX : UnitSeparated X)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (hTurn : QuadPentagonHubTurn hX v hEdge) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val ∩ unitLens (contactStarRay (v 1)) (contactStarRay (v 3)) c₀) ≤ 0.0198348 ∧
    solidAngle.real (F.val ∩ unitLens (contactStarRay (v 1)) (contactStarRay (v 4)) c₀) ≤ 0.0198348 := by
  have hDot := actual_quad_pentagon_bridge_dots hX v hEdge hTurn
  have hPrice {i : Fin 6} (hi : ⟪contactStarRay (v 1),contactStarRay (v i)⟫ ≤ -(0.15:ℝ)) :
      solidAngle.real (F.val ∩ unitLens (contactStarRay (v 1)) (contactStarRay (v i)) c₀) ≤ 0.0198348 :=
    (measureReal_mono (μ:=solidAngle) inter_subset_right).trans
      (actual_physical_lens_upper (contactStarRay_norm (v 1)) (contactStarRay_norm (v i))
        (by norm_num) (by norm_num) hi physical_lens_pentagon_skip_upper)
  exact ⟨hPrice hDot.1,hPrice hDot.2⟩

/-- The remaining pentagon lens charge is empty once the active
midpoint is placed in the actual quadrilateral. Inactivity already
gives zero solid angle. -/
theorem actual_quad_pentagon_diagonal_lens_zero_of_midpoint (hX : UnitSeparated X)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (P Q : ActualComplementaryFace X o) (hPQ : P ≠ Q)
    (hMid : 2*c₀^2-1 < ⟪contactStarRay (v 0),contactStarRay (v 2)⟫ →
      ∀ p : UnitDirections, (p:Pt) = rayPoint (contactStarRay (v 0)+contactStarRay (v 2)) →
        p ∈ Q.val) :
    solidAngle.real (P.val ∩ unitLens (contactStarRay (v 0)) (contactStarRay (v 2)) c₀) = 0 := by
  let a := v 0
  let b := v 2
  have hA := contactStarRay_norm a
  have hB := contactStarRay_norm b
  by_cases hActive : 2*c₀^2-1 < ⟪contactStarRay a,contactStarRay b⟫
  · obtain ⟨p,hp,hEq⟩ := physical_active_midpoint_mem_lens hA hB hActive.le
    have hNo : ¬ (contactShortGraph X o).Adj a b :=
      fun h => (by decide : quadPentagonEdge 0 2 ≠ true) ((hEdge 0 2).mpr h)
    exact physical_nonshort_lens_other_face_zero hX a b
      (fun h => (by decide : (0:Fin 6) ≠ 2) (v.injective h))
      hNo P Q hPQ hp (hMid hActive p hEq)
  · have hNull := intermediate_lens_null_below_threshold (contactStarRay a) (contactStarRay b)
      hA hB c₀ (by norm_num) (le_of_not_gt hActive)
    have hSub : solidAngle (P.val ∩ unitLens (contactStarRay a) (contactStarRay b) c₀) = 0 :=
      measure_mono_null inter_subset_right hNull
    change (solidAngle (P.val ∩ unitLens (contactStarRay a) (contactStarRay b) c₀)).toReal = 0
    rw [hSub,ENNReal.toReal_zero]

#print axioms actual_pentagon_physical_lens_one_five_zero
#print axioms actual_quad_pentagon_flip_lenses_zero
#print axioms actual_quad_pentagon_bridge_lenses_le
#print axioms actual_quad_pentagon_diagonal_lens_zero_of_midpoint

end
end Erdos1084.PaperBUniform
