import PaperBUniform.SixQuadPentagonLenses
import PaperBUniform.PhysicalSpokeTriangleInterior

/-! Place the active `02` diagonal in the genuine quadrilateral by
joining its midpoint to a witness in the `05` lens. The alternative
side of that lens is the short triangle `045`, which cannot contain
the interior of `025` because its closure excludes ray 2. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open SixQuadPentagonCensusGrid SixQuadPentagonWalkGrid
open scoped RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

variable {X : Finset Pt} {o : Pt}

private theorem spoke_triangle_lens_witness (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) :
    ∃ p : UnitDirections, p ∈ actualSpokeTriangleInterior hX t ∧
      p ∈ unitLens (t.ray 0) (t.ray 2) c₀ := by
  let a := t.ray 0
  let b := t.ray 1
  let c := t.ray 2
  let W := a+(1/20:ℝ) • b+c
  have hW : 0 < ‖W‖ := by
    apply norm_pos_iff.mpr
    intro h
    have H := activeSpokeCoord_combo hX t 1 (1/20) 1
    simp only [one_smul] at H
    change activeSpokeCoord hX t W = ![1,(1/20:ℝ),1] at H
    rw [h,map_zero] at H
    have H' : (0:ℝ) = 1 := congrFun H 0
    norm_num at H'
  have ha : ‖a‖ = 1 := contactStarRay_norm t.a
  have hb : ‖b‖ = 1 := contactStarRay_norm t.b
  have hc : ‖c‖ = 1 := contactStarRay_norm t.c
  have hNorm : ‖W‖ ≤ 41/20 := by
    have H := (norm_add_le (a+(1/20:ℝ) • b) c).trans
      (add_le_add_left (norm_add_le a ((1/20:ℝ) • b)) ‖c‖)
    change ‖W‖ ≤ _ at H
    refine H.trans_eq ?_
    rw [norm_smul,ha,hb,hc,Real.norm_eq_abs]
    norm_num
  have hCaps : c₀*‖W‖ ≤ (41/20:ℝ)*c₀ := by
    have H := mul_le_mul_of_nonneg_left hNorm (show 0 ≤ c₀ by norm_num)
    linarith only [H]
  have hab : -(11/50:ℝ) ≤ ⟪a,b⟫ := (by norm_num : -(11/50:ℝ) ≤ 2*c₀^2-1).trans t.base.1
  have hac : (1/3:ℝ) ≤ ⟪a,c⟫ := t.ac.2.le
  have hbc : (1/3:ℝ) ≤ ⟪b,c⟫ := t.bc.2.le
  let p : UnitDirections := ⟨rayPoint W,by
    simpa only [Metric.mem_sphere,dist_zero_right] using PaperB.rayPoint_norm_one _ hW⟩
  refine ⟨p,actual_spoke_triangle_positive_ray_mem hX t (A:=1) (B:=1/20) (C:=1)
    (by norm_num) (by norm_num) (by norm_num) p (by simp only [p,W,a,b,c,one_smul]),?_⟩
  change c₀ ≤ ⟪rayPoint W,a⟫ ∧ c₀ ≤ ⟪rayPoint W,c⟫
  rw [real_inner_comm a (rayPoint W),real_inner_comm c (rayPoint W),rayPoint_inner,rayPoint_inner]
  constructor
  · apply (le_div_iff₀ hW).mpr
    unfold W
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha]
    linarith only [hCaps,hab,hac]
  · apply (le_div_iff₀ hW).mpr
    unfold W
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hc,
      real_inner_comm a c,real_inner_comm b c]
    linarith only [hCaps,hac,hbc]

theorem actual_quad_pentagon_diagonal_midpoint_in_quad (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (q : ActualDartOrbit (o:=o) hX) (e : Fin 4 ≃ ActualOrbitDart hX q)
    (he : ∀ i, (e i).val = quadWalkDart v hEdge i) (hq : actualDartOrbitLength hX q = 4)
    (hActive : 2*c₀^2-1 < ⟪contactStarRay (v 0),contactStarRay (v 2)⟫)
    (p : UnitDirections) (hp : (p:Pt) = rayPoint (contactStarRay (v 0)+contactStarRay (v 2))) :
    p ∈ (actualDartOrbitRegion hX q).val := by
  classical
  have hAdj (i j : Fin 6) (h : quadPentagonEdge i j = true) :
      (contactShortGraph X o).Adj (v i) (v j) := (hEdge i j).mp h
  have hNe {i j : Fin 6} (h : i ≠ j) : v i ≠ v j := fun H => h (v.injective H)
  have hNo : ¬ (contactShortGraph X o).Adj (v 0) (v 2) :=
    fun H => (by decide : quadPentagonEdge 0 2 ≠ true) ((hEdge 0 2).mpr H)
  have hBase : ⟪contactStarRay (v 0),contactStarRay (v 2)⟫ ≤ 1/3 :=
    le_of_not_gt (fun h => hNo ⟨hNe (by decide),h⟩)
  let t : ActualSpokeTriangle X o :=
    ⟨v 0,v 2,v 5,⟨hActive.le,hBase⟩,hAdj 0 5 (by decide),hAdj 2 5 (by decide)⟩
  let s : ActualShortTriangle X o :=
    ⟨v 0,v 4,v 5,hAdj 0 4 (by decide),hAdj 0 5 (by decide),hAdj 4 5 (by decide)⟩
  let d := quadWalkDart v hEdge 0
  let Q := actualDartOrbitRegion hX q
  let S := actualShortTriangleFace hX s
  let I := actualSpokeTriangleInterior hX t
  have hd : d = (⟨(s.a,s.c),s.ac⟩ : ActualStarDart X o) := rfl
  have hQ : actualDartRightRegion hX d = Q := by
    have hClass : actualDartOrbitClass hX d = q := by
      rw [show d = (e 0).val from (he 0).symm]
      exact (e 0).property
    rw [←actualDartOrbitRegion_class,hClass]
  have hQS : Q ≠ S := by
    obtain ⟨j,hj,_,hJ⟩ := short_triangle_orbit_first_vertices hX s
    intro h
    let E := actualDartOrbitRegionEquiv hX hconn
    have hEq : q = j := E.injective (h.trans hJ.symm)
    have hLen : actualDartOrbitLength hX j = 3 := (Finset.mem_filter.mp hj).2
    rw [hEq,hLen] at hq
    omega
  have hRev : actualDartRightRegion hX d.symm = S := by
    have H := short_triangle_face_is_one_edge_side hX s
    change actualDartRightRegion hX (⟨(s.a,s.c),s.ac⟩ : ActualStarDart X o) = S ∨
      actualDartRightRegion hX (⟨(s.a,s.c),s.ac⟩ : ActualStarDart X o).symm = S at H
    rw [←hd] at H
    exact H.resolve_left (fun h => hQS (hQ.symm.trans h))
  obtain ⟨w,hwI,hwLens⟩ := spoke_triangle_lens_witness hX t
  let n := actualDartLensNormal d
  have hOff : ⟪(w:Pt),n⟫ ≠ 0 := actual_spoke_interior_off_spoke_plane hX t w hwI n
    (actualDartLensNormal_ne_zero hX d) (rightTransportCross_orthogonal_left _ _)
    (rightTransportCross_orthogonal_right _ _)
  have hSide := physical_edge_lens_point_either_region hX d w hwLens hOff
  rw [hQ,hRev] at hSide
  have hConnected := actual_spoke_triangle_interior_isPreconnected hX t
  have hAvoid := actual_spoke_triangle_interior_subset_complement hX t
  have hPlace (F : ActualComplementaryFace X o) (hwF : w ∈ F.val) : I ⊆ F.val := by
    rw [actualComplementaryFace_eq_region F hwF]
    exact hConnected.subset_connectedComponentIn hwI hAvoid
  have hwQ : w ∈ Q.val := by
    apply hSide.resolve_right
    intro hwS
    have hClose := actual_spoke_triangle_ray_mem_closure hX t
      (A:=0) (B:=1) (C:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (complementaryVertexDirection (v 2)) (by
        change contactStarRay (v 2) = rayPoint ((0:ℝ) • t.ray 0+(1:ℝ) • t.ray 1+(0:ℝ) • t.ray 2)
        change contactStarRay (v 2) = rayPoint ((0:ℝ) • t.ray 0+(1:ℝ) • contactStarRay (v 2)+(0:ℝ) • t.ray 2)
        simp [rayPoint,contactStarRay_norm])
    have hClosed : closure S.val ⊆ actualShortTriangleClosed hX s := by
      apply closure_minimal _ (actualShortTriangleClosed_isClosed hX s)
      change (actualShortTriangleFace hX s).val ⊆ _
      rw [actualShortTriangleFace_val]
      exact fun x hx i => (hx i).le
    exact shortTriangle_no_other_original_ray hX s (v 2)
      (hNe (by decide)) (hNe (by decide)) (hNe (by decide))
      (hClosed (closure_mono (hPlace S hwS) hClose))
  have hpClose : p ∈ closure Q.val := closure_mono (hPlace Q hwQ)
    (actual_spoke_triangle_ray_mem_closure hX t (A:=1) (B:=1) (C:=0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) p (by
        simp only [one_smul,zero_smul,add_zero]
        exact hp))
  obtain ⟨m,hm,hmEq⟩ := physical_active_midpoint_mem_lens
    (contactStarRay_norm (v 0)) (contactStarRay_norm (v 2)) hActive.le
  have hpLens : p ∈ unitLens (contactStarRay (v 0)) (contactStarRay (v 2)) c₀ := by
    rw [show p = m from Subtype.ext (hp.trans hmEq.symm)]
    exact hm
  have hpComp := physical_nonshort_lens_subset_complement hX (v 0) (v 2)
    (hNe (by decide)) hNo hpLens
  by_contra hNot
  exact hpComp (actualRegion_frontier_subset_trace Q ⟨hpClose,fun h => hNot (interior_subset h)⟩)

theorem actual_quad_pentagon_diagonal_lens_zero (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (q p : ActualDartOrbit (o:=o) hX) (e : Fin 4 ≃ ActualOrbitDart hX q)
    (he : ∀ i, (e i).val = quadWalkDart v hEdge i)
    (hq : actualDartOrbitLength hX q = 4) (hp : actualDartOrbitLength hX p = 5) :
    solidAngle.real ((actualDartOrbitRegion hX p).val ∩
      unitLens (contactStarRay (v 0)) (contactStarRay (v 2)) c₀) = 0 := by
  apply actual_quad_pentagon_diagonal_lens_zero_of_midpoint hX v hEdge
    (actualDartOrbitRegion hX p) (actualDartOrbitRegion hX q)
  · intro H
    have heq : p = q := (actualDartOrbitRegionEquiv hX hconn).injective H
    rw [heq,hq] at hp
    omega
  · exact actual_quad_pentagon_diagonal_midpoint_in_quad hX hconn v hEdge q e he hq

#print axioms actual_quad_pentagon_diagonal_midpoint_in_quad
#print axioms actual_quad_pentagon_diagonal_lens_zero

end
end Erdos1084.PaperBUniform
