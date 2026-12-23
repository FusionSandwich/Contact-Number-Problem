import PaperBUniform.PhysicalRegionFree
import PaperBUniform.SixQuadPentagonDiagonal
import PaperBUniform.SixQuadPentagonTriangleArea
import PaperBCompletion.ActualNontriangularHoleBank

/-! Enumerate the original cap pairs once, then combine the measured
pentagon lenses with the area lost to the three short triangles. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open SixQuadPentagonCensusGrid SixQuadPentagonWalkGrid
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {X : Finset Pt} {o : Pt}

local notation "c₀" => (100000/158731:ℝ)

private theorem six_pair_sum_eq (L : Fin 6 → Fin 6 → ℝ) :
    (∑ i, ∑ j, if i < j then L i j else 0) =
      L 0 1+L 0 2+L 0 3+L 0 4+L 0 5+L 1 2+L 1 3+L 1 4+
      L 1 5+L 2 3+L 2 4+L 2 5+L 3 4+L 3 5+L 4 5 := by
  simp only [Fin.sum_univ_six]
  simp +decide only [if_true,if_false,add_zero,zero_add,add_assoc]

def quadPentagonBridgeDistortion (v : Fin 6 ≃ ContactStarVertex X o) : ℝ :=
  quadPentagonEdgeDistortion v 0 1+quadPentagonEdgeDistortion v 1 2

theorem actual_quad_pentagon_total_distortion (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) :
    starTotalShortDistortion X o = quadPentagonBridgeDistortion v+quadPentagonNonbridgeDistortion v := by
  let E := actualRCapEnumeration X o
  let e := v.trans E.symm
  let L (i j : ActualRCapIndex X o) :=
    if (contactShortGraph X o).Adj (E i) (E j) then
      (1/2:ℝ)-⟪contactStarRay (E i),contactStarRay (E j)⟫ else 0
  have hL (i j : ActualRCapIndex X o) : L i j = L j i := by
    have h : (contactShortGraph X o).Adj (E i) (E j) ↔
        (contactShortGraph X o).Adj (E j) (E i) := ⟨SimpleGraph.Adj.symm,SimpleGraph.Adj.symm⟩
    unfold L
    rw [←h,real_inner_comm (contactStarRay (E j)) (contactStarRay (E i))]
  have hUniv : (Finset.univ : Finset (ActualRCapIndex X o × ActualRCapIndex X o)) =
      Finset.univ ×ˢ Finset.univ := by
    ext p
    simp
  have hOld : starTotalShortDistortion X o = ∑ i, ∑ j, if i < j then L i j else 0 := by
    unfold starTotalShortDistortion actualRShortPairs
    rw [Finset.sum_filter,hUniv,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [h,L,E,starShortDistortion,starPairDot]
  rw [hOld,←finite_pair_sum_relabel e L hL,six_pair_sum_eq]
  simp only [L,e,E,Equiv.trans_apply,Equiv.apply_symm_apply,←hEdge]
  norm_num [quadPentagonEdge,quadPentagonBridgeDistortion,quadPentagonNonbridgeDistortion,
    quadPentagonEdgeDistortion,Fin.ext_iff]
  <;> ring

private theorem actual_pentagon_dart_absent (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (p : ActualDartOrbit (o:=o) hX) (e : Fin 5 ≃ ActualOrbitDart hX p)
    (he : ∀ i, (e i).val = pentWalkDart v hEdge i)
    (d : ActualStarDart X o) {i j : Fin 6} (hi : d.fst = v i) (hj : d.snd = v j)
    (hNo : ∀ k : Fin 5, (pentVertex k,pentVertex (k+1)) ≠ (i,j)) :
    actualDartOrbitRegion hX p ≠ actualDartRightRegion hX d := by
  intro h
  let g := e.trans (orbitDartsAsRegionDarts hX hconn p)
  let D : ActualWholeWalkFaceDart hX (actualDartOrbitRegion hX p) := ⟨d,h⟩
  obtain ⟨k,hk⟩ := g.surjective D
  have hd : pentWalkDart v hEdge k = d := (he k).symm.trans
    (congrArg Subtype.val hk)
  exact hNo k (Prod.ext (v.injective ((congrArg (fun d => d.toProd.1) hd).trans hi))
    (v.injective ((congrArg (fun d => d.toProd.2) hd).trans hj)))

private theorem physical_face_lens_swap (F : ActualComplementaryFace X o) (u v : Pt) :
    solidAngle.real (F.val ∩ unitLens u v c₀) =
      solidAngle.real (F.val ∩ unitLens v u c₀) := by
  unfold unitLens
  rw [Set.inter_comm (unitCap u c₀) (unitCap v c₀)]

theorem actual_pentagon_physical_lens_sum_upper (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (hTurn : QuadPentagonHubTurn hX v hEdge)
    (q p : ActualDartOrbit (o:=o) hX) (eQ : Fin 4 ≃ ActualOrbitDart hX q)
    (eP : Fin 5 ≃ ActualOrbitDart hX p)
    (heQ : ∀ i, (eQ i).val = quadWalkDart v hEdge i)
    (heP : ∀ i, (eP i).val = pentWalkDart v hEdge i)
    (hq : actualDartOrbitLength hX q = 4) (hp : actualDartOrbitLength hX p = 5) :
    actualRegionPhysicalLensSum (actualDartOrbitRegion hX p) ≤
      (5/2)*0.7551379+2*0.0198348-quadPentagonBridgeDistortion v/2 := by
  let F := actualDartOrbitRegion hX p
  let L (i j : Fin 6) := solidAngle.real
    (F.val ∩ unitLens (contactStarRay (v i)) (contactStarRay (v j)) c₀)
  have hSide (i j : Fin 6) (hAdj : quadPentagonEdge i j = true)
      (hRev : ∀ k : Fin 5, (pentVertex k,pentVertex (k+1)) ≠ (j,i)) :
      L i j ≤ 0.7551379/2-quadPentagonEdgeDistortion v i j/2 := by
    let d := quadPentagonDart v hEdge i j hAdj
    have hAbsent : F ≠ actualDartRightRegion hX d.symm :=
      actual_pentagon_dart_absent hX hconn v hEdge p eP heP d.symm rfl rfl hRev
    have hHalf := physical_edge_lens_region_le_half hX d F hAbsent
    have hL := actual_physical_short_half_lens_loss
      (contactStarRay_norm d.fst) (contactStarRay_norm d.snd)
      ⟨d.adj.2.le,contactStarRay_inner_le_half hX _ _ d.adj.ne⟩
    have H := hHalf.trans hL
    change L i j ≤ intermediateLensEndpoint c₀ (1/2)/2-quadPentagonEdgeDistortion v i j/2 at H
    linarith only [H,physical_lens_contact_upper]
  have hSidePlain (i j : Fin 6) (hAdj : quadPentagonEdge i j = true)
      (hRev : ∀ k : Fin 5, (pentVertex k,pentVertex (k+1)) ≠ (j,i)) :
      L i j ≤ 0.7551379/2 := by
    have hD : 0 ≤ quadPentagonEdgeDistortion v i j :=
      sub_nonneg.mpr (contactStarRay_inner_le_half hX _ _ ((hEdge i j).mp hAdj).ne)
    linarith only [hSide i j hAdj hRev,hD]
  have hFive (i : Fin 6) : L i 5 = 0 := by
    have hF := actual_pentagon_physical_cap_five_disjoint hX hconn v hEdge p eP heP
    have hI : Disjoint F.val (unitLens (contactStarRay (v i)) (contactStarRay (v 5)) c₀) :=
      hF.mono_right inter_subset_right
    unfold L
    rw [hI.eq_bot]
    simp [Measure.real]
  have h01 := hSide 0 1 (by decide) (by decide)
  have h12 := hSide 1 2 (by decide) (by decide)
  have h23 := hSidePlain 2 3 (by decide) (by decide)
  have h34 := hSidePlain 3 4 (by decide) (by decide)
  have h04 : L 0 4 ≤ 0.7551379/2 := by
    have H := hSidePlain 4 0 (by decide) (by decide)
    change solidAngle.real (F.val ∩ unitLens (contactStarRay (v 4)) (contactStarRay (v 0)) c₀) ≤ _ at H
    rwa [physical_face_lens_swap] at H
  have h02 : L 0 2 = 0 :=
    actual_quad_pentagon_diagonal_lens_zero hX hconn v hEdge q p eQ heQ hq hp
  obtain ⟨h03,h24⟩ := actual_quad_pentagon_flip_lenses_zero hX v hEdge F
  obtain ⟨h13,h14⟩ := actual_quad_pentagon_bridge_lenses_le hX v hEdge hTurn F
  change L 0 3 = 0 at h03
  change L 2 4 = 0 at h24
  change L 1 3 ≤ 0.0198348 at h13
  change L 1 4 ≤ 0.0198348 at h14
  rw [actual_region_physical_lens_sum_relabel F v]
  change (∑ i, ∑ j, if i < j then L i j else 0) ≤ _
  rw [six_pair_sum_eq,h02,h03,h24,hFive 0,hFive 1,hFive 2,hFive 3,hFive 4]
  unfold quadPentagonBridgeDistortion
  linarith only [h01,h12,h23,h34,h04,h13,h14]

def pentagonPhysicalFreeBase : ℝ :=
  c₀*(4*Real.pi-3*triangleBaseArea-
    2*(Real.arccos (1/9)+2*Real.arccos (1/Real.sqrt 6)-Real.pi))-
    3*Real.pi*(1-c₀)+(5/2)*0.7551379+2*0.0198348

theorem actual_pentagon_physical_free_upper (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hFive : 5 ≤ Fintype.card (ContactStarVertex X o))
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (hTurn : QuadPentagonHubTurn hX v hEdge)
    (q p : ActualDartOrbit (o:=o) hX) (eQ : Fin 4 ≃ ActualOrbitDart hX q)
    (eP : Fin 5 ≃ ActualOrbitDart hX p)
    (heQ : ∀ i, (eQ i).val = quadWalkDart v hEdge i)
    (heP : ∀ i, (eP i).val = pentWalkDart v hEdge i)
    (hq : actualDartOrbitLength hX q = 4) (hp : actualDartOrbitLength hX p = 5) :
    solidAngle.real ((actualDartOrbitRegion hX p).val ∩ contactFreeUnitDirections X o) ≤
      pentagonPhysicalFreeBase-c₀*starTotalShortDistortion X o/3 := by
  let F := actualDartOrbitRegion hX p
  have hFree := actual_whole_walk_physical_free_le hX hconn F
  rw [actualWholeWalkLength_eq_orbitLength hX hconn F,
    show (actualDartOrbitRegionEquiv hX hconn).symm F = p from
      (actualDartOrbitRegionEquiv hX hconn).symm_apply_apply p,hp] at hFree
  have hA := actual_quad_pentagon_pentagon_area_le hX hconn hFive v hEdge q p hq hp
  have hArea := mul_le_mul_of_nonneg_left hA (show 0 ≤ c₀ by norm_num)
  change c₀*solidAngle.real F.val ≤ _ at hArea
  have hLens := actual_pentagon_physical_lens_sum_upper hX hconn v hEdge hTurn q p eQ eP heQ heP hq hp
  have hBridge : 0 ≤ quadPentagonBridgeDistortion v := add_nonneg
    (sub_nonneg.mpr (contactStarRay_inner_le_half hX _ _ ((hEdge 0 1).mp (by decide)).ne))
    (sub_nonneg.mpr (contactStarRay_inner_le_half hX _ _ ((hEdge 1 2).mp (by decide)).ne))
  have hLoss := mul_le_mul_of_nonneg_right (show c₀/3 ≤ (1/2:ℝ) by norm_num) hBridge
  unfold pentagonPhysicalFreeBase
  rw [actual_quad_pentagon_total_distortion v hEdge]
  norm_num only [Nat.cast_ofNat] at hFree
  linarith only [hFree,hArea,hLens,hLoss]

private theorem actual_quad_pentagon_two_nontriangular_orbits (hX : UnitSeparated X)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5])
    (q p : ActualDartOrbit (o:=o) hX) (hq : actualDartOrbitLength hX q = 4)
    (hp : actualDartOrbitLength hX p = 5) :
    actualNontriangularOrbits (o:=o) hX = {q,p} := by
  have H := actualDenseTriangle_sorted_list_sum (o:=o) hX (fun _ => 1)
  rw [hShape] at H
  have hCard : (actualNontriangularOrbits (o:=o) hX).card = 2 := by simpa using H.symm
  have hNe : q ≠ p := by intro h; rw [h,hp] at hq; omega
  have hSub : {q,p} ⊆ actualNontriangularOrbits (o:=o) hX := by
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hq]; decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp]; decide⟩
  apply (Finset.eq_of_subset_of_card_le hSub ?_).symm
  rw [hCard]
  simp [hNe]

private theorem actual_quad_walk_distortion_bounds (hX : UnitSeparated X)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v) :
    0 ≤ walkShortDistortion (quadWalkDart v hEdge) ∧
      walkShortDistortion (quadWalkDart v hEdge) ≤ starTotalShortDistortion X o := by
  constructor
  · unfold walkShortDistortion
    exact Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
      (contactStarRay_inner_le_half hX _ _ (quadWalkDart v hEdge i).adj.ne))
  · rw [actual_quad_pentagon_total_distortion v hEdge]
    have hWalk : walkShortDistortion (quadWalkDart v hEdge) =
        quadPentagonBridgeDistortion v+quadPentagonEdgeDistortion v 0 5+quadPentagonEdgeDistortion v 2 5 := by
      norm_num [walkShortDistortion,Fin.sum_univ_succ,Fin.sum_univ_zero,
        quadWalkDart,quadPentagonDart,quadVertex,quadPentagonBridgeDistortion,quadPentagonEdgeDistortion]
      rw [real_inner_comm (contactStarRay (v 2)) (contactStarRay (v 5)),
        real_inner_comm (contactStarRay (v 1)) (contactStarRay (v 2)),
        real_inner_comm (contactStarRay (v 0)) (contactStarRay (v 1))]
      ring
    have hNonneg (i j : Fin 6) (h : quadPentagonEdge i j = true) : 0 ≤ quadPentagonEdgeDistortion v i j :=
      sub_nonneg.mpr (contactStarRay_inner_le_half hX _ _ ((hEdge i j).mp h).ne)
    rw [hWalk,quadPentagonNonbridgeDistortion]
    linarith only [hNonneg 0 4 (by decide),hNonneg 2 3 (by decide),hNonneg 3 4 (by decide),
      hNonneg 3 5 (by decide),hNonneg 4 5 (by decide)]

/-- The complete exposure estimate for the two original nontriangular
faces. The unknown quadrilateral distortion is at most the original
total; the pentagon loss uses that total itself. -/
theorem actual_quad_pentagon_contact_exposure_upper
    (hOuter : GeneralSphericalOuterIsoperimetry) (hInner : GeneralSphericalInnerIsoperimetry)
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5]) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ starTotalShortDistortion X o ∧ 0 ≤ quadRFreeUpper w ∧
      actualContactArea X o ≤ (158731/100000:ℝ)^2 *
        (holePhi paperBFaceEpsilon (quadRFreeUpper w)+
          pentagonPhysicalFreeBase-c₀*starTotalShortDistortion X o/3) := by
  classical
  obtain ⟨v,hEdge,q,p,eQ,eP,heQ,heP,hq,hp,hTurn⟩ :=
    six_quad_pentagon_orbit_darts hX hd he hMax hShape
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have hSmall := actual_quad_pentagon_quad_small hOuter hX hd he hShape q p hq hp
  have hQ := actual_quad_physical_exposure_bound hOuter hInner hX hconn q eQ
    (quadWalkDart v hEdge) heQ hSmall
  have hQR := actual_quad_Rfree_perimeter_bound hOuter hX hconn q eQ
    (quadWalkDart v hEdge) heQ hSmall
  have hP := actual_pentagon_physical_free_upper hX hconn (by omega) v hEdge hTurn q p eQ eP heQ heP hq hp
  have hW := actual_quad_walk_distortion_bounds hX v hEdge
  have hNe : q ≠ p := by intro h; rw [h,hp] at hq; omega
  refine ⟨_,hW.1,hW.2,ENNReal.toReal_nonneg.trans hQR,?_⟩
  rw [actual_contact_area_exact_nontriangular_sum hX hconn (by omega),
    actual_quad_pentagon_two_nontriangular_orbits hX hShape q p hq hp,
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using hNe),Finset.sum_singleton]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hQ,hP]

#print axioms actual_quad_pentagon_total_distortion
#print axioms actual_pentagon_physical_lens_sum_upper
#print axioms actual_pentagon_physical_free_upper
#print axioms actual_quad_pentagon_contact_exposure_upper

end
end Erdos1084.PaperBUniform
