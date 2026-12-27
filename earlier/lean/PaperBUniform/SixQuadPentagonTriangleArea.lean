import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.SixQuadPentagonWalks
import PaperBUniform.ActualTriangleLoss
import PaperBCompletion.ActualDenseTriangleBudget
import PaperBCompletion.ActualFourDartArea
import PaperBCompletion.ActualThreeDartTriangleMeasure

/-! The three short triangles in the admitted graph occupy genuine
faces. Their joint area losses account for all seven nonbridge edges. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion SixQuadPentagonCensusGrid
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {X : Finset Pt} {o : Pt}

private def quadPentagonTriangle (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (i : Fin 3) : ActualShortTriangle X o :=
  ![⟨v 0,v 4,v 5,(hEdge 0 4).mp (by decide),(hEdge 0 5).mp (by decide),(hEdge 4 5).mp (by decide)⟩,
    ⟨v 2,v 3,v 5,(hEdge 2 3).mp (by decide),(hEdge 2 5).mp (by decide),(hEdge 3 5).mp (by decide)⟩,
    ⟨v 3,v 4,v 5,(hEdge 3 4).mp (by decide),(hEdge 3 5).mp (by decide),(hEdge 4 5).mp (by decide)⟩] i

private theorem quadPentagonTriangle_vertices_injective (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) :
    Function.Injective (fun i => triangleVertices (quadPentagonTriangle v hEdge i)) := by
  let K (i : Fin 3) : Finset (Fin 6) := ![{0,4,5},{2,3,5},{3,4,5}] i
  have hKey : ∀ i j, K i = K j → i = j := by decide
  have hV (i : Fin 3) : triangleVertices (quadPentagonTriangle v hEdge i) = (K i).image v := by
    fin_cases i <;> simp [K,quadPentagonTriangle,triangleVertices]
  intro i j h
  dsimp only at h
  rw [hV i,hV j] at h
  apply hKey i j
  have H := congrArg (fun S : Finset (ContactStarVertex X o) => S.image v.symm) h
  simpa [Finset.image_image,Function.comp_apply] using H

def quadPentagonEdgeDistortion (v : Fin 6 ≃ ContactStarVertex X o) (i j : Fin 6) : ℝ :=
  (1/2:ℝ)-⟪contactStarRay (v i),contactStarRay (v j)⟫

def quadPentagonNonbridgeDistortion (v : Fin 6 ≃ ContactStarVertex X o) : ℝ :=
  quadPentagonEdgeDistortion v 0 4+quadPentagonEdgeDistortion v 0 5+
    quadPentagonEdgeDistortion v 2 3+quadPentagonEdgeDistortion v 2 5+
    quadPentagonEdgeDistortion v 3 4+quadPentagonEdgeDistortion v 3 5+
    quadPentagonEdgeDistortion v 4 5

theorem actual_quad_pentagon_triangles_distortion (hX : UnitSeparated X)
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v) :
    3*triangleBaseArea+quadPentagonNonbridgeDistortion v/3 ≤
      ∑ r ∈ actualDenseTriangleOrbits (o:=o) hX, actualDenseTriangleFaceArea hX r := by
  classical
  let t := quadPentagonTriangle v hEdge
  have hOrbits (i : Fin 3) := short_triangle_orbit_first_vertices hX (t i)
  let f (i : Fin 3) := (hOrbits i).choose
  have hf (i : Fin 3) := (hOrbits i).choose_spec
  have hInj : Function.Injective f := by
    intro i j h
    apply quadPentagonTriangle_vertices_injective v hEdge
    exact (hf i).2.1.symm.trans ((congrArg (orbitFirstVertices hX) h).trans (hf j).2.1)
  let W (i : Fin 3) : ℝ :=
    ((1/2:ℝ)-⟪contactStarRay (t i).a,contactStarRay (t i).b⟫)+
      ((1/2:ℝ)-⟪contactStarRay (t i).a,contactStarRay (t i).c⟫)+
      ((1/2:ℝ)-⟪contactStarRay (t i).b,contactStarRay (t i).c⟫)
  have hLoss (i : Fin 3) :
      triangleBaseArea+W i/3 ≤ actualDenseTriangleFaceArea hX (f i) := by
    have hab := contactStarRay_inner_le_half hX _ _ (t i).ab.ne
    have hac := contactStarRay_inner_le_half hX _ _ (t i).ac.ne
    have hbc := contactStarRay_inner_le_half hX _ _ (t i).bc.ne
    have H := short_triangle_joint_distortion_loss (contactStarRay (t i).a)
      (contactStarRay (t i).b) (contactStarRay (t i).c)
      (contactStarRay_norm _) (contactStarRay_norm _) (contactStarRay_norm _)
      (t i).ab.2.le hab (t i).ac.2.le hac (t i).bc.2.le hbc
    rw [triangleArea_equilateral_base,←threeDart_triangle_face_measure_eq_closed hX (t i)] at H
    unfold actualDenseTriangleFaceArea
    rw [(hf i).2.2]
    change triangleBaseArea+W i/3 ≤ (solidAngle (actualShortTriangleFace hX (t i)).val).toReal
    unfold W
    linarith only [H]
  have hSum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hLoss i)
  have hSub : Finset.univ.image f ⊆ actualDenseTriangleOrbits (o:=o) hX := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (hf i).1
  have hArea := Finset.sum_le_sum_of_subset_of_nonneg hSub
    (f := actualDenseTriangleFaceArea hX) (fun _ _ _ => ENNReal.toReal_nonneg)
  rw [Finset.sum_image (fun i _ j _ h => hInj h)] at hArea
  have hW : (∑ i, W i) = quadPentagonNonbridgeDistortion v+
      quadPentagonEdgeDistortion v 3 5+quadPentagonEdgeDistortion v 4 5 := by
    rw [Fin.sum_univ_three]
    simp [W,t,quadPentagonTriangle,quadPentagonNonbridgeDistortion,quadPentagonEdgeDistortion]
    <;> ring
  rw [Finset.sum_add_distrib,←Finset.sum_div,hW] at hSum
  have hBase : (∑ _i : Fin 3,triangleBaseArea) = 3*triangleBaseArea := by
    simp [Finset.sum_const,nsmul_eq_mul]
  rw [hBase] at hSum
  have h35 : 0 ≤ quadPentagonEdgeDistortion v 3 5 :=
    sub_nonneg.mpr (contactStarRay_inner_le_half hX _ _ ((hEdge 3 5).mp (by decide)).ne)
  have h45 : 0 ≤ quadPentagonEdgeDistortion v 4 5 :=
    sub_nonneg.mpr (contactStarRay_inner_le_half hX _ _ ((hEdge 4 5).mp (by decide)).ne)
  linarith only [hSum,hArea,h35,h45]

/-- Remove the genuine quadrilateral and all three paid triangles from
the sphere to bound the pentagon area before cap subtraction. -/
theorem actual_quad_pentagon_pentagon_area_le (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hFive : 5 ≤ Fintype.card (ContactStarVertex X o))
    (v : Fin 6 ≃ ContactStarVertex X o) (hEdge : QuadPentagonLabelling v)
    (q p : ActualDartOrbit (o:=o) hX) (hq : actualDartOrbitLength hX q = 4)
    (hp : actualDartOrbitLength hX p = 5) :
    actualDenseTriangleFaceArea hX p ≤
      4*Real.pi-3*triangleBaseArea-
        2*(Real.arccos (1/9)+2*Real.arccos (1/Real.sqrt 6)-Real.pi)-
        quadPentagonNonbridgeDistortion v/3 := by
  classical
  have hNe : q ≠ p := by intro h; rw [h,hp] at hq; omega
  have hSub : {q,p} ⊆ actualNontriangularOrbits (o:=o) hX := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hq]; decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hp]; decide⟩
  have hArea := Finset.sum_le_sum_of_subset_of_nonneg hSub
    (f := actualDenseTriangleFaceArea hX) (fun _ _ _ => ENNReal.toReal_nonneg)
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hNe),Finset.sum_singleton] at hArea
  have hSplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ActualDartOrbit (o:=o) hX))
    (fun r => actualDartOrbitLength hX r = 3) (actualDenseTriangleFaceArea hX)
  change (∑ r ∈ actualDenseTriangleOrbits (o:=o) hX, actualDenseTriangleFaceArea hX r)+
    (∑ r ∈ actualNontriangularOrbits (o:=o) hX, actualDenseTriangleFaceArea hX r) = _ at hSplit
  rw [actualDenseTriangle_orbit_area_sum hX hconn (by omega)] at hSplit
  have hQuad := actual_length_four_region_area_floor hX hconn hFive q hq
  change _ ≤ actualDenseTriangleFaceArea hX q at hQuad
  linarith only [hArea,hSplit,hQuad,actual_quad_pentagon_triangles_distortion hX v hEdge]

#print axioms actual_quad_pentagon_triangles_distortion
#print axioms actual_quad_pentagon_pentagon_area_le

end
end Erdos1084.PaperBUniform
