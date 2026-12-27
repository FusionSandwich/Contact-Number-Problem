import PaperBCompletion.ActualDartSidesAngular

/-! Actual adjacent sorted-argument gaps, derived from the original finite
angle set rather than admitted sector avoidance. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

abbrev DartAngleIndex {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :=
  Fin (orientedIncidentAngleSet u).card

def dartAngleIndexValue {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : ℝ := ((orientedIncidentAngleSet u).orderIsoOfFin rfl i).val

theorem dartAngleIndexValue_exists {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (v : ActualShortNeighbor u) : ∃i : DartAngleIndex u,dartAngleIndexValue u i=orientedIncidentAngle u v := by
  classical
  let a : orientedIncidentAngleSet u := ⟨orientedIncidentAngle u v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  refine ⟨((orientedIncidentAngleSet u).orderIsoOfFin rfl).symm a,?_⟩
  change (((orientedIncidentAngleSet u).orderIsoOfFin rfl)
    (((orientedIncidentAngleSet u).orderIsoOfFin rfl).symm a)).val=a.val
  rw [OrderIso.apply_symm_apply]

theorem dartAngleIndexValue_principal {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : dartAngleIndexValue u i∈Ioc (-Real.pi) Real.pi := by
  classical
  have hm := ((orientedIncidentAngleSet u).orderIsoOfFin rfl i).property
  change dartAngleIndexValue u i∈Finset.univ.image (orientedIncidentAngle u) at hm
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp hm
  rw [←he]
  exact Complex.arg_mem_Ioc _

theorem dartAngleIndexValue_strictMono {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    StrictMono (dartAngleIndexValue u) :=
  (fun _ _ h=>((orientedIncidentAngleSet u).orderIsoOfFin rfl).strictMono h)

/-- No original edge ray lies strictly between consecutive actual indices. -/
theorem actualDart_nonwrapping_gap {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i j : DartAngleIndex u) (hij : j.val=i.val+1) (v : ActualShortNeighbor u) :
    ¬(dartAngleIndexValue u i<orientedIncidentAngle u v ∧
      orientedIncidentAngle u v<dartAngleIndexValue u j) := by
  obtain ⟨k,hk⟩ := dartAngleIndexValue_exists u v
  rw [←hk]
  intro h
  have hik : i < k := (dartAngleIndexValue_strictMono u).lt_iff_lt.mp h.1
  have hkj : k < j := (dartAngleIndexValue_strictMono u).lt_iff_lt.mp h.2
  have h1 : i.val+1≤k.val := Nat.succ_le_of_lt hik
  have h2 : k.val < i.val+1 := by rw [←hij];exact hkj
  exact (not_lt_of_ge h1) h2

/-- Every original argument lies between the actual first and last indices. -/
theorem actualDart_extreme_angle_bounds {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i j : DartAngleIndex u) (hi : i.val=0) (hj : j.val+1=(orientedIncidentAngleSet u).card)
    (v : ActualShortNeighbor u) : dartAngleIndexValue u i≤orientedIncidentAngle u v ∧
      orientedIncidentAngle u v≤dartAngleIndexValue u j := by
  obtain ⟨k,hk⟩ := dartAngleIndexValue_exists u v
  rw [←hk]
  have hik : i≤k := by change i.val≤k.val;rw [hi];exact Nat.zero_le _
  have hkj : k≤j := by
    change k.val≤j.val
    have H : k.val < j.val+1 := lt_of_lt_of_eq k.isLt hj.symm
    exact Nat.le_of_lt_succ H
  exact ⟨(dartAngleIndexValue_strictMono u).monotone hik,(dartAngleIndexValue_strictMono u).monotone hkj⟩

#print axioms actualDart_nonwrapping_gap
#print axioms actualDart_extreme_angle_bounds
end
end Erdos1084.PaperBCompletion
