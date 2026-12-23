import PaperBCompletion.ActualFiniteHoleAccounting
import PaperBCompletion.ActualThreeDartTriangleOrbit
import PaperBCompletion.ActualDenseOrbitShapes

/-! The physical contact-area bank over ALL actual nontriangular original
dart orbits. Actual triangular regions contribute zero because their CLOSED
minor triangles are physically covered. No value of holePhi on triangular
R-free sets is assumed. Universal inner isoperimetry remains explicit, and
the physical scale factor occurs exactly once, outside the angular sum. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

/-- Physical coverage includes the closed minor triangle, so no boundary
convention or discarded null boundary is needed for this vanishing. -/
theorem actual_short_triangle_closed_contactFree_empty
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleClosed hX t ∩ contactFreeUnitDirections X o=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨hp,hfree⟩
  rw [actualShortTriangleClosed_eq hX t] at hp
  rcases hp with ⟨A,B,C,hA,hB,hC,he⟩
  have hs : 0<A+B+C := by
    by_contra hn
    have hA0 : A=0 := by linarith
    have hB0 : B=0 := by linarith
    have hC0 : C=0 := by linarith
    have hz : (p:Pt)=0 := by simpa only [hA0,hB0,hC0,zero_smul,zero_add] using he
    have Hnorm := direction_norm p
    rw [hz,norm_zero] at Hnorm
    norm_num at Hnorm
  have Hray : rayPoint (A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c)=(p:Pt) := by
    rw [←he]
    simp only [rayPoint,direction_norm p,inv_one,one_smul]
  have Hcov := actual_short_triangle_physical_coverage t.a t.b t.c t.ab t.ac t.bc
    A B C hA hB hC hs
  dsimp only at Hcov
  rw [Hray] at Hcov
  have Hupper (u : ContactStarVertex X o) :
      ⟪contactStarRay u,(p:Pt)⟫≤(100000/158731:ℝ) := by
    have H := physical_contact_free_inner_upper p hfree u
    rw [real_inner_comm (contactStarRay u) (p:Pt)] at H
    exact H
  rcases Hcov with Ha|Hb|Hc
  · nlinarith only [Ha,Hupper t.a]
  · nlinarith only [Hb,Hupper t.b]
  · nlinarith only [Hc,Hupper t.c]

theorem actual_short_triangle_face_contactFree_empty
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    (actualShortTriangleFace hX t).val ∩ contactFreeUnitDirections X o=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨hp,hfree⟩
  rw [actualShortTriangleFace_val hX t] at hp
  have hc : p∈actualShortTriangleClosed hX t := fun i=>(hp i).le
  have Hmem : p∈(∅:Set UnitDirections) := by
    rw [←actual_short_triangle_closed_contactFree_empty hX t]
    exact ⟨hc,hfree⟩
  exact Hmem

/-- The at-least-four guard is necessary: the exterior region of an
isolated three-cycle also has a length-three boundary orbit. -/
theorem actual_length_three_orbit_contactFree_empty
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=3) :
    (actualDartOrbitRegion hX f).val ∩ contactFreeUnitDirections X o=∅ := by
  obtain ⟨t,ht⟩ := actual_length_three_orbit_is_short_triangle hX hconn hfour f hlen
  rw [ht]
  exact actual_short_triangle_face_contactFree_empty hX t

theorem actual_length_three_orbit_contactFree_real_zero
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=3) :
    solidAngle.real ((actualDartOrbitRegion hX f).val ∩ contactFreeUnitDirections X o)=0 := by
  simp only [actual_length_three_orbit_contactFree_empty hX hconn hfour f hlen,
    Measure.real,measure_empty,ENNReal.toReal_zero]

/-- Exact physical bank: only actual zero triangular terms are removed
from the full genuine-region partition. All other original orbits occur once. -/
theorem actual_contact_area_exact_nontriangular_sum
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    actualContactArea X o=(158731/100000:ℝ)^2*
      ∑f∈actualNontriangularOrbits (o:=o) hX,
        solidAngle.real ((actualDartOrbitRegion hX f).val ∩ contactFreeUnitDirections X o) := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI := actualComplementaryFaceFintype (o:=o) hX
  have Hsum := (actualDartOrbitRegionEquiv hX hconn).sum_comp
    (fun F : ActualComplementaryFace X o=>solidAngle.real (F.val ∩ contactFreeUnitDirections X o))
  have Hfilter :
      (∑f∈actualNontriangularOrbits (o:=o) hX,
        solidAngle.real ((actualDartOrbitRegion hX f).val ∩ contactFreeUnitDirections X o))=
      ∑f : ActualDartOrbit (o:=o) hX,
        solidAngle.real ((actualDartOrbitRegion hX f).val ∩ contactFreeUnitDirections X o) := by
    rw [actualNontriangularOrbits,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : actualDartOrbitLength hX f=3
    · rw [if_neg (not_not_intro h)]
      exact (actual_length_three_orbit_contactFree_real_zero hX hconn hfour f h).symm
    · rw [if_pos h]
  rw [actual_contact_area_exact_region_sum hX,Hfilter]
  exact congrArg (fun z : ℝ=>(158731/100000:ℝ)^2*z) Hsum.symm

/-- The physical nontriangular hole bank. The only external geometric
input is the UNIVERSAL classical inner-isoperimetric proposition. -/
theorem actual_contact_area_le_nontriangular_hole_bank
    (hIso : GeneralSphericalInnerIsoperimetry)
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    actualContactArea X o≤(158731/100000:ℝ)^2*
      ∑f∈actualNontriangularOrbits (o:=o) hX,
        holePhi paperBFaceEpsilon
          (solidAngle.real ((actualDartOrbitRegion hX f).val ∩ actualRFree X o)) := by
  rw [actual_contact_area_exact_nontriangular_sum hX hconn hfour]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.sum_le_sum (fun f _=>actual_region_contact_hole_of_contact hIso
    (actualDartOrbitRegion hX f) (Classical.choice hconn.nonempty))

#print axioms actual_short_triangle_closed_contactFree_empty
#print axioms actual_short_triangle_face_contactFree_empty
#print axioms actual_length_three_orbit_contactFree_empty
#print axioms actual_length_three_orbit_contactFree_real_zero
#print axioms actual_contact_area_exact_nontriangular_sum
#print axioms actual_contact_area_le_nontriangular_hole_bank
end
end Erdos1084.PaperBCompletion
