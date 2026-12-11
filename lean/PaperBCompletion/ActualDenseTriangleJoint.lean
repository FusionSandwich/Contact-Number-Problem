import PaperBCompletion.ActualDenseTriangleCounts
import PaperBCompletion.ActualDenseTrianglePayment

/-! The genuine three-corner inequality is transported to the THREE literal
incoming darts of each actual triangular orbit. The same corner occurrence
credits are then used by every vertex fibre; no separate copies of a face's
whole excess are paid to its vertices. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {X : Finset Pt} {o : Pt}

def actualDenseTriangleFaceArea (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX) : ℝ :=
  solidAngle.real (actualDartOrbitRegion hX f).val

def actualDenseTriangleCredit (hX : UnitSeparated X)
    (p : ActualDartOrbit (o:=o) hX × ActualStarDart X o) : ℝ :=
  if actualDartOrbitClass hX p.2=p.1 then actualDenseTriangleCornerPayment hX p.2 else 0

theorem actualDenseTriangle_credit_sum_eq_orbit (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX) :
    (∑d : ActualStarDart X o,actualDenseTriangleCredit hX (f,d))=
      ∑d : ActualOrbitDart hX f,actualDenseTriangleCornerPayment hX d.val := by
  calc
    _=∑d∈(Finset.univ : Finset (ActualStarDart X o)).filter (fun d=>actualDartOrbitClass hX d=f),
      actualDenseTriangleCornerPayment hX d := by
      unfold actualDenseTriangleCredit
      rw [Finset.sum_filter]
    _=_ := Finset.sum_subtype _ (fun d=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
      (actualDenseTriangleCornerPayment hX)

theorem actualDenseTriangle_credit_nonneg (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hf : f∈actualDenseTriangleOrbits hX) (d : ActualStarDart X o) :
    0≤actualDenseTriangleCredit hX (f,d) := by
  by_cases hd : actualDartOrbitClass hX d=f
  · rw [actualDenseTriangleCredit,if_pos hd]
    apply actualDenseTriangle_payment_nonneg hX hconn hfour d
    rw [hd]
    exact (Finset.mem_filter.mp hf).2
  · simp only [actualDenseTriangleCredit,if_neg hd,le_rfl]

theorem actualDenseTriangle_joint_original_corners (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hf : f∈actualDenseTriangleOrbits hX) :
    triangleBaseArea+(∑d : ActualStarDart X o,actualDenseTriangleCredit hX (f,d))≤
      actualDenseTriangleFaceArea hX f := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlen : actualDartOrbitLength hX f=3 := (Finset.mem_filter.mp hf).2
  obtain ⟨t,ht,Hjoint⟩ := actual_length_three_orbit_joint_corner hX hconn hfour f hlen
  obtain ⟨ia,ib,ic,ha,hb,hc,hga,hgb,hgc⟩ := actualShortTriangle_three_corner_gaps hX t
  let make (u : ContactStarVertex X o) (i : DartAngleIndex u)
      (hi : actualCyclicSectorRegion hX u i=actualShortTriangleFace hX t) : ActualOrbitDart hX f := by
    let d := fourDartIncomingEquiv hX ⟨u,i⟩
    refine ⟨d,?_⟩
    apply (actualDartOrbitRegion_bijective_of_connected hX hconn).1
    calc
      actualDartOrbitRegion hX (actualDartOrbitClass hX d)=actualDartRightRegion hX d := rfl
      _=actualCyclicSectorRegion hX u i := (fourDartIncomingEquiv_corner hX u i).2
      _=actualShortTriangleFace hX t := hi
      _=actualDartOrbitRegion hX f := ht.symm
  let ea := make t.a ia ha
  let eb := make t.b ib hb
  let ec := make t.c ic hc
  have hab : ea≠eb := by
    intro H
    exact t.ab.1 (congrArg (fun d : ActualOrbitDart hX f=>d.val.snd) H)
  have hac : ea≠ec := by
    intro H
    exact t.ac.1 (congrArg (fun d : ActualOrbitDart hX f=>d.val.snd) H)
  have hbc : eb≠ec := by
    intro H
    exact t.bc.1 (congrArg (fun d : ActualOrbitDart hX f=>d.val.snd) H)
  have Hthree : ({ea,eb,ec}:Finset (ActualOrbitDart hX f)).card=3 := by simp [hab,hac,hbc]
  have Hfull : ({ea,eb,ec}:Finset (ActualOrbitDart hX f))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Hthree]
    change actualDartOrbitLength hX f≤3
    exact hlen.le
  have HA : actualDenseTriangleCornerPayment hX ea.val=
      cornerPayment (max (actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b)
        (contactStarRay t.c)-triangleThreshold) 0) := by
    change cornerPayment (max (fourDartIncomingGap hX (fourDartIncomingEquiv hX ⟨t.a,ia⟩)-triangleThreshold) 0)=_
    rw [(fourDartIncomingEquiv_corner hX t.a ia).1,hga]
  have HB : actualDenseTriangleCornerPayment hX eb.val=
      cornerPayment (max (actualTriangleAngle (contactStarRay t.b) (contactStarRay t.a)
        (contactStarRay t.c)-triangleThreshold) 0) := by
    have hswap : actualTriangleAngle (contactStarRay t.b) (contactStarRay t.c) (contactStarRay t.a)=
        actualTriangleAngle (contactStarRay t.b) (contactStarRay t.a) (contactStarRay t.c) :=
      InnerProductGeometry.angle_comm _ _
    change cornerPayment (max (fourDartIncomingGap hX (fourDartIncomingEquiv hX ⟨t.b,ib⟩)-triangleThreshold) 0)=_
    rw [(fourDartIncomingEquiv_corner hX t.b ib).1,hgb,hswap]
  have HC : actualDenseTriangleCornerPayment hX ec.val=
      cornerPayment (max (actualTriangleAngle (contactStarRay t.c) (contactStarRay t.a)
        (contactStarRay t.b)-triangleThreshold) 0) := by
    change cornerPayment (max (fourDartIncomingGap hX (fourDartIncomingEquiv hX ⟨t.c,ic⟩)-triangleThreshold) 0)=_
    rw [(fourDartIncomingEquiv_corner hX t.c ic).1,hgc]
  have Hsum : (∑d : ActualOrbitDart hX f,actualDenseTriangleCornerPayment hX d.val)=
      actualDenseTriangleCornerPayment hX ea.val+
        (actualDenseTriangleCornerPayment hX eb.val+actualDenseTriangleCornerPayment hX ec.val) := by
    rw [←Hfull]
    simp [hab,hac,hbc]
  unfold actualDenseTriangleFaceArea
  rw [actualDenseTriangle_credit_sum_eq_orbit,Hsum,HA,HB,HC]
  linarith only [Hjoint]

#print axioms actualDenseTriangle_credit_sum_eq_orbit
#print axioms actualDenseTriangle_credit_nonneg
#print axioms actualDenseTriangle_joint_original_corners
end
end Erdos1084.PaperBCompletion
