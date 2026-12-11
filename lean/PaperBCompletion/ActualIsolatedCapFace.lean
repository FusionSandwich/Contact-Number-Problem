import PaperBCompletion.ActualIsolatedCapRestriction
import PaperBCompletion.ActualThreeDartTriangleOrbit
import PaperBCompletion.ActualDartRegionInjectiveAssembly

/-! UNQUALIFIED OFFLINE candidate. A retained short triangle lifts to the
ORIGINAL X without changing any ray. The removed original ray cannot lie
in its true minor face. Hence the derived full-cap region is nontriangular;
for a connected retained graph of order>=4 its actual orbit length is not3.
No supplied component classifier, face placement or orbit shape is used. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

def isolatedCapRestrictedTriangleLift (S : Finset (ContactStarVertex X o))
    (t : ActualShortTriangle (actualContactStarSubsetSites S) o) : ActualShortTriangle X o :=
  ⟨isolatedCapSubsetLift S t.a,isolatedCapSubsetLift S t.b,isolatedCapSubsetLift S t.c,
    isolatedCapSubsetLift_adj S t.a t.b t.ab,
    isolatedCapSubsetLift_adj S t.a t.c t.ac,
    isolatedCapSubsetLift_adj S t.b t.c t.bc⟩

theorem actual_removed_original_ray_not_restricted_triangle_face (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S)
    (t : ActualShortTriangle (actualContactStarSubsetSites S) o) :
    complementaryVertexDirection u∉(actualShortTriangleFace
      (actualContactStarSubsetSites_unitSeparated hX S) t).val := by
  intro hp
  let hY := actualContactStarSubsetSites_unitSeparated hX S
  let tX := isolatedCapRestrictedTriangleLift S t
  have hclosedY : complementaryVertexDirection u∈actualShortTriangleClosed hY t :=
    fun i=>(hp i).le
  rw [actualShortTriangleClosed_eq hY t] at hclosedY
  have hclosedX : complementaryVertexDirection u∈actualShortTriangleClosed hX tX := by
    rw [actualShortTriangleClosed_eq hX tX]
    exact hclosedY
  exact shortTriangle_no_other_original_ray hX tX u
    (isolatedCap_removed_ne_lift S u hu t.a)
    (isolatedCap_removed_ne_lift S u hu t.b)
    (isolatedCap_removed_ne_lift S u hu t.c) hclosedX

theorem actual_isolated_original_cap_nontriangular_region (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S)
    (hns : ∀v∈S,¬(contactShortGraph X o).Adj u v) :
    ∃F : ActualComplementaryFace (actualContactStarSubsetSites S) o,
      actualRCap u⊆F.val ∧2*Real.pi*(1-Real.sqrt (2/3))≤
        solidAngle.real (F.val∩actualRFree (actualContactStarSubsetSites S) o) ∧
      ∀t : ActualShortTriangle (actualContactStarSubsetSites S) o,
        F≠actualShortTriangleFace (actualContactStarSubsetSites_unitSeparated hX S) t := by
  obtain ⟨F,hF,harea⟩ := actual_isolated_original_cap_genuine_region_lower hX S u hu hns
  refine ⟨F,hF,harea,?_⟩
  intro t he
  have huCap : complementaryVertexDirection u∈actualRCap u := by
    change Real.sqrt (2/3)≤⟪contactStarRay u,contactStarRay u⟫
    rw [real_inner_self_eq_norm_sq,contactStarRay_norm]
    have HS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have HN := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith only [HS,HN]
  have H := hF huCap
  rw [he] at H
  exact actual_removed_original_ray_not_restricted_triangle_face hX S u hu t H

theorem actual_isolated_original_cap_nontriangular_orbit (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S)
    (hns : ∀v∈S,¬(contactShortGraph X o).Adj u v)
    (hconn : (contactShortGraph (actualContactStarSubsetSites S) o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex (actualContactStarSubsetSites S) o)) :
    ∃f : ActualDartOrbit (o:=o) (actualContactStarSubsetSites_unitSeparated hX S),
      actualDartOrbitLength (actualContactStarSubsetSites_unitSeparated hX S) f≠3 ∧
      actualRCap u⊆(actualDartOrbitRegion (actualContactStarSubsetSites_unitSeparated hX S) f).val ∧
      2*Real.pi*(1-Real.sqrt (2/3))≤solidAngle.real
        ((actualDartOrbitRegion (actualContactStarSubsetSites_unitSeparated hX S) f).val∩
          actualRFree (actualContactStarSubsetSites S) o) := by
  let hY := actualContactStarSubsetSites_unitSeparated hX S
  letI : Nontrivial (ContactStarVertex (actualContactStarSubsetSites S) o) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨F,hF,harea,hneq⟩ := actual_isolated_original_cap_nontriangular_region hX S u hu hns
  let E := actualDartOrbitRegionEquiv hY hconn
  let f := E.symm F
  have HF : actualDartOrbitRegion hY f=F := E.apply_symm_apply F
  refine ⟨f,?_,?_,?_⟩
  · intro hlen
    obtain ⟨t,ht⟩ := actual_length_three_orbit_is_short_triangle hY hconn hfour f hlen
    exact hneq t (HF.symm.trans ht)
  · rw [HF]
    exact hF
  · rw [HF]
    exact harea

#print axioms actual_removed_original_ray_not_restricted_triangle_face
#print axioms actual_isolated_original_cap_nontriangular_region
#print axioms actual_isolated_original_cap_nontriangular_orbit
end
end Erdos1084.PaperBCompletion
