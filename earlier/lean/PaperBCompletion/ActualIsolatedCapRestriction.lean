import PaperBCompletion.ActualIsolatedCapGeometry
import PaperBCompletion.ActualContactStarRestriction
import PaperBCompletion.ActualRegionCapShortPairs

/-! UNQUALIFIED OFFLINE candidate. An ORIGINAL removed contact's closed Rcap
avoids the ENTIRE restricted trace, hence is in one genuine region. If the
removed original contact is nonshort to every retained contact, null lens
removal retains its FULL measured Rfree area. No supplied face placement,
free-area inequality, reduced packing registration or geometry premise. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

def isolatedCapSubsetLift (S : Finset (ContactStarVertex X o))
    (v : ContactStarVertex (actualContactStarSubsetSites S) o) : ContactStarVertex X o :=
  (actualContactStarSubsetVertexEquiv S v).val

theorem isolatedCapSubsetLift_mem (S : Finset (ContactStarVertex X o))
    (v : ContactStarVertex (actualContactStarSubsetSites S) o) : isolatedCapSubsetLift S v∈S :=
  (actualContactStarSubsetVertexEquiv S v).property

theorem isolatedCapSubsetLift_ray (S : Finset (ContactStarVertex X o))
    (v : ContactStarVertex (actualContactStarSubsetSites S) o) :
    contactStarRay (isolatedCapSubsetLift S v)=contactStarRay v := rfl

theorem isolatedCap_removed_ne_lift (S : Finset (ContactStarVertex X o))
    (u : ContactStarVertex X o) (hu : u∉S)
    (v : ContactStarVertex (actualContactStarSubsetSites S) o) : u≠isolatedCapSubsetLift S v := by
  intro he
  exact hu (he.symm ▸ isolatedCapSubsetLift_mem S v)

theorem isolatedCapSubsetLift_adj (S : Finset (ContactStarVertex X o))
    (v w : ContactStarVertex (actualContactStarSubsetSites S) o)
    (hvw : (contactShortGraph (actualContactStarSubsetSites S) o).Adj v w) :
    (contactShortGraph X o).Adj (isolatedCapSubsetLift S v) (isolatedCapSubsetLift S w) := by
  refine ⟨?_,hvw.2⟩
  intro he
  exact hvw.1 (Subtype.ext (congrArg (fun q : ContactStarVertex X o=>q.val) he))

/-- Even an arbitrary removed original contact (not necessarily isolated)
has its whole closed Rcap disjoint from every retained vertex and arc. -/
theorem actual_removed_original_cap_avoids_restricted_trace (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S) :
    actualRCap u⊆actualComplement (actualContactStarSubsetSites S) o := by
  intro p hp ht
  have HS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have HN := Real.sqrt_nonneg (2/3:ℝ)
  rcases ht with ht|ht
  · obtain ⟨v,rfl⟩ := ht
    have Hle := contactStarRay_inner_le_half hX u (isolatedCapSubsetLift S v)
      (isolatedCap_removed_ne_lift S u hu v)
    have Hle' : ⟪contactStarRay v,contactStarRay u⟫≤(1/2:ℝ) := by
      simpa only [isolatedCapSubsetLift_ray,real_inner_comm] using Hle
    change Real.sqrt (2/3)≤⟪contactStarRay v,contactStarRay u⟫ at hp
    nlinarith only [HS,HN,Hle',hp]
  · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp ht
    have Hphys := actual_nonincident_physical_cap_clearance hX
      (isolatedCapSubsetLift S d.fst) (isolatedCapSubsetLift S d.snd) u
      (isolatedCapSubsetLift_adj S d.fst d.snd d.adj)
      (isolatedCap_removed_ne_lift S u hu d.fst)
      (isolatedCap_removed_ne_lift S u hu d.snd) (p:Pt) hd
    have Hcap : Real.sqrt (2/3)≤⟪contactStarRay u,(p:Pt)⟫ := by
      simpa only [actualRCap,unitCap,Set.mem_setOf_eq,real_inner_comm] using hp
    have Hprod := mul_le_mul_of_nonneg_left Hcap
      (by norm_num : (0:ℝ)≤158731/100000)
    nlinarith only [HS,HN,Hphys,Hprod]

theorem actual_removed_original_cap_in_one_region (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S) :
    ∃F : ActualComplementaryFace (actualContactStarSubsetSites S) o,actualRCap u⊆F.val :=
  isolatedCap_subset_one_actual_region (actualContactStarSubsetSites S) o
    (complementaryVertexDirection u)
    (actual_removed_original_cap_avoids_restricted_trace hX S u hu)

theorem actual_isolated_cap_restricted_union_null
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S)
    (hns : ∀v∈S,¬(contactShortGraph X o).Adj u v) :
    solidAngle (actualRCap u∩actualRCapUnion (actualContactStarSubsetSites S) o)=0 := by
  unfold actualRCapUnion
  rw [Set.inter_iUnion]
  apply measure_iUnion_null
  intro v
  change solidAngle (actualRCap u∩actualRCap (isolatedCapSubsetLift S v))=0
  exact actual_R_pair_null_of_not_short u (isolatedCapSubsetLift S v)
    (hns _ (isolatedCapSubsetLift_mem S v)) (isolatedCap_removed_ne_lift S u hu v)

theorem actual_isolated_cap_retains_full_Rfree_area
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S)
    (hns : ∀v∈S,¬(contactShortGraph X o).Adj u v) :
    solidAngle.real (actualRCap u∩actualRFree (actualContactStarSubsetSites S) o)=
      2*Real.pi*(1-Real.sqrt (2/3)) := by
  have Hnull := actual_isolated_cap_restricted_union_null S u hu hns
  have HE : actualRCap u∩actualRFree (actualContactStarSubsetSites S) o=
      actualRCap u \ (actualRCap u∩actualRCapUnion (actualContactStarSubsetSites S) o) := by
    ext p
    simp only [Set.mem_inter_iff,Set.mem_diff,actualRFree,Set.mem_compl_iff]
    tauto
  have H := measure_diff_null (s:=actualRCap u) Hnull
  rw [←HE] at H
  have HR : solidAngle.real (actualRCap u∩actualRFree (actualContactStarSubsetSites S) o)=
      solidAngle.real (actualRCap u) := congrArg ENNReal.toReal H
  exact HR.trans (actual_R_cap_real_area u)

/-- Original-isolate geometric payload. Nonshortness is literal original
adjacency, and ALL placement/area conclusions above are derived. -/
theorem actual_isolated_original_cap_genuine_region_lower (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S)
    (hns : ∀v∈S,¬(contactShortGraph X o).Adj u v) :
    ∃F : ActualComplementaryFace (actualContactStarSubsetSites S) o,
      actualRCap u⊆F.val ∧2*Real.pi*(1-Real.sqrt (2/3))≤
        solidAngle.real (F.val∩actualRFree (actualContactStarSubsetSites S) o) := by
  obtain ⟨F,hF⟩ := actual_removed_original_cap_in_one_region hX S u hu
  refine ⟨F,hF,?_⟩
  rw [←actual_isolated_cap_retains_full_Rfree_area S u hu hns]
  apply measureReal_mono
  · intro p hp
    exact ⟨hF hp.1,hp.2⟩
  · exact measure_ne_top _ _

#print axioms actual_removed_original_cap_avoids_restricted_trace
#print axioms actual_removed_original_cap_in_one_region
#print axioms actual_isolated_cap_retains_full_Rfree_area
#print axioms actual_isolated_original_cap_genuine_region_lower
end
end Erdos1084.PaperBCompletion
