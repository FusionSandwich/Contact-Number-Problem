import PaperBCompletion.ActualDenseTriangleGoodVertices
import PaperBCompletion.ActualDenseTriangleJoint
import PaperBCompletion.ActualFiniteHoleAccounting

/-! The actual shared triangle/good-vertex budget. One joint payment sum
over each original triangle is regrouped into disjoint original vertex
fibres by the qualified CornerAccounting theorem. The total spherical area
partition is derived from genuine complementary regions, not supplied. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {X : Finset Pt} {o : Pt}

theorem actualDenseTriangle_orbit_area_sum (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    (∑f : ActualDartOrbit (o:=o) hX,actualDenseTriangleFaceArea hX f)=4*Real.pi := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI := actualComplementaryFaceFintype (o:=o) hX
  have H := (actualDartOrbitRegionEquiv hX hconn).sum_comp
    (fun F : ActualComplementaryFace X o=>solidAngle.real F.val)
  rw [actual_regions_real_area_sum (o:=o) hX] at H
  exact H

theorem actualDenseTriangle_credit_vertex_fibre (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hu : u∈actualDenseTriangleGoodVertices hX) :
    (∑p∈((actualDenseTriangleOrbits (o:=o) hX) ×ˢ (Finset.univ : Finset (ActualStarDart X o))).filter
      (fun p=>p.2.snd=u),actualDenseTriangleCredit hX p)=
      ∑d∈(Finset.univ : Finset (ActualStarDart X o)).filter (fun d=>d.snd=u),
        actualDenseTriangleCornerPayment hX d := by
  calc
    _=∑f∈actualDenseTriangleOrbits (o:=o) hX,∑d : ActualStarDart X o,
        if d.snd=u then actualDenseTriangleCredit hX (f,d) else 0 := by
      rw [Finset.sum_filter,Finset.sum_product]
    _=∑d : ActualStarDart X o,∑f∈actualDenseTriangleOrbits (o:=o) hX,
        if d.snd=u then actualDenseTriangleCredit hX (f,d) else 0 := Finset.sum_comm
    _=∑d : ActualStarDart X o,if d.snd=u then actualDenseTriangleCornerPayment hX d else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.snd=u
      · have hclass : actualDartOrbitClass hX d∈actualDenseTriangleOrbits hX :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(actualDenseTriangle_good_iff hX u).mp hu d hd⟩
        simp only [if_pos hd,actualDenseTriangleCredit,Finset.sum_ite_eq,if_pos hclass]
      · simp only [if_neg hd,Finset.sum_const_zero]
    _=_ := by rw [Finset.sum_filter]

theorem actualDenseTriangle_area_partition (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    (∑f∈actualNontriangularOrbits (o:=o) hX,actualDenseTriangleFaceArea hX f)+
      (∑f∈actualDenseTriangleOrbits (o:=o) hX,actualDenseTriangleFaceArea hX f)=4*Real.pi := by
  have H := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ActualDartOrbit (o:=o) hX))
    (fun f=>actualDartOrbitLength hX f=3) (actualDenseTriangleFaceArea hX)
  change (∑f∈actualDenseTriangleOrbits (o:=o) hX,actualDenseTriangleFaceArea hX f)+
    (∑f∈actualNontriangularOrbits (o:=o) hX,actualDenseTriangleFaceArea hX f)=
      (∑f : ActualDartOrbit (o:=o) hX,actualDenseTriangleFaceArea hX f) at H
  have HA := actualDenseTriangle_orbit_area_sum hX hconn hfour
  linarith only [H,HA]

theorem actualDenseTriangle_shared_actual_budget (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    (∑f∈actualNontriangularOrbits (o:=o) hX,solidAngle.real (actualDartOrbitRegion hX f).val)≤
      4*Real.pi-((actualDenseTriangleOrbits (o:=o) hX).card:ℝ)*triangleBaseArea-
        ((actualDenseTriangleGoodVertices (o:=o) hX).card:ℝ)*cornerPayment wheelLossEta := by
  have H := shared_face_budget (actualDenseTriangleOrbits (o:=o) hX)
    (Finset.univ : Finset (ActualStarDart X o))
    (Finset.univ : Finset (ContactStarVertex X o)) (actualDenseTriangleGoodVertices (o:=o) hX)
    (fun p=>p.2.snd) (actualDenseTriangleFaceArea hX) (actualDenseTriangleCredit hX)
    triangleBaseArea (cornerPayment wheelLossEta)
    (∑f∈actualNontriangularOrbits (o:=o) hX,actualDenseTriangleFaceArea hX f) (4*Real.pi)
    (fun f hf=>actualDenseTriangle_joint_original_corners hX hconn hfour f hf)
    (fun p _=>Finset.mem_univ _)
    (Finset.subset_univ _)
    (fun p hp=>actualDenseTriangle_credit_nonneg hX hconn hfour p.1 (Finset.mem_product.mp hp).1 p.2)
    (fun u hu=>by
      rw [actualDenseTriangle_credit_vertex_fibre hX u hu]
      exact actualDenseTriangle_good_vertex_reserve hX hconn hfour u hu)
    (actualDenseTriangle_area_partition hX hconn hfour)
  exact H

theorem actualDenseTriangle_shared_budget_list_lower_good (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    (∑f∈actualNontriangularOrbits (o:=o) hX,solidAngle.real (actualDartOrbitRegion hX f).val)≤
      4*Real.pi-((actualDenseTriangleOrbits (o:=o) hX).card:ℝ)*triangleBaseArea-
        ((max 0 (Fintype.card (ContactStarVertex X o)-(actualNontriangularLengths (o:=o) hX).sum):ℕ):ℝ)*
          cornerPayment wheelLossEta := by
  have H := actualDenseTriangle_shared_actual_budget hX hconn hfour
  have HI : ((max 0 (Fintype.card (ContactStarVertex X o)-(actualNontriangularLengths (o:=o) hX).sum):ℕ):ℝ)≤
      ((actualDenseTriangleGoodVertices (o:=o) hX).card:ℝ) := by
    exact_mod_cast actualDenseTriangle_good_card_lower_list (o:=o) hX
  have HP := mul_le_mul_of_nonneg_right HI (cornerPayment_nonneg _ actualDenseTriangle_eta_domain)
  linarith only [H,HP]

#print axioms actualDenseTriangle_orbit_area_sum
#print axioms actualDenseTriangle_shared_actual_budget
#print axioms actualDenseTriangle_shared_budget_list_lower_good
end
end Erdos1084.PaperBCompletion
