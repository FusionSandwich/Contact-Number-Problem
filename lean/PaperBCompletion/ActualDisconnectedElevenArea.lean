import PaperBCompletion.ActualIsolatedCapException
import PaperBCompletion.ActualWholeWalkCoarseLens
import PaperBCompletion.TriangleCalculus

/-! UNQUALIFIED OFFLINE candidate. Exact ALL-genuine-region real area
partition reindexed by actual original orbits. Fourteen actual triangular
orbits give the exceptional quad small-area branch; no area/partition or
facial-shape premise is supplied to the final exception consumer. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem disconnectedEleven_wholeWalkLength_orbit (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (f : ActualDartOrbit (o:=o) hX) :
    actualWholeWalkLength hX (actualDartOrbitRegion hX f)=actualDartOrbitLength hX f := by
  let E := actualDartOrbitRegionEquiv hX hconn
  have H := actualWholeWalkLength_eq_orbitLength hX hconn (E f)
  change actualWholeWalkLength hX (E f)=actualDartOrbitLength hX (E.symm (E f)) at H
  rw [Equiv.symm_apply_apply] at H
  exact H

theorem disconnectedEleven_orbit_area_sum (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected) :
    (∑f : ActualDartOrbit (o:=o) hX,solidAngle.real (actualDartOrbitRegion hX f).val)=4*Real.pi := by
  letI : Fintype (ActualComplementaryFace X o) := actualComplementaryFaceFintype (o:=o) hX
  have H := congrArg ENNReal.toReal (actualComplementaryFace_solidAngle_finite_sum (o:=o) hX)
  rw [ENNReal.toReal_sum (fun F _=>measure_ne_top solidAngle _),
    ENNReal.toReal_ofReal (by positivity)] at H
  change (∑F : ActualComplementaryFace X o,solidAngle.real F.val)=4*Real.pi at H
  let E := actualDartOrbitRegionEquiv hX hconn
  exact (E.sum_comp (fun F : ActualComplementaryFace X o=>solidAngle.real F.val)).trans H

theorem disconnectedEleven_actual_triangle_baseline (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hf : actualDartOrbitLength hX f=3) :
    triangleBaseArea≤solidAngle.real (actualDartOrbitRegion hX f).val := by
  have H := actualWholeWalk_area_ge_triangle_baseline hX hconn hfour (actualDartOrbitRegion hX f)
  change ((actualWholeWalkLength hX (actualDartOrbitRegion hX f):ℝ)-2)*triangleBaseArea≤
    solidAngle.real (actualDartOrbitRegion hX f).val at H
  rw [disconnectedEleven_wholeWalkLength_orbit hX hconn f,hf] at H
  norm_num at H
  exact H

/-- Generic accounting on literal actual orbits. The final public exclusion
DERIVES both length4 and the fourteen-triangle cardinality from original X. -/
theorem disconnectedEleven_quad_area_after_fourteen_triangles (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hf : actualDartOrbitLength hX f=4)
    (htri : ((Finset.univ : Finset (ActualDartOrbit (o:=o) hX)).filter
      (fun g=>actualDartOrbitLength hX g=3)).card=14) :
    solidAngle.real (actualDartOrbitRegion hX f).val≤4*Real.pi-14*triangleBaseArea := by
  let area : ActualDartOrbit (o:=o) hX→ℝ := fun g=>solidAngle.real (actualDartOrbitRegion hX g).val
  let tri := (Finset.univ : Finset (ActualDartOrbit (o:=o) hX)).filter
    (fun g=>actualDartOrbitLength hX g=3)
  have Htri : tri.card=14 := htri
  have Hconst : (∑g∈tri,triangleBaseArea)=(14:ℝ)*triangleBaseArea := by
    simp [Finset.sum_const,Htri,nsmul_eq_mul]
  have Hlower : (14:ℝ)*triangleBaseArea≤∑g∈tri,area g := by
    rw [←Hconst]
    apply Finset.sum_le_sum
    intro g hg
    exact disconnectedEleven_actual_triangle_baseline hX hconn hfour g (Finset.mem_filter.mp hg).2
  have Hsub : tri⊆(Finset.univ : Finset (ActualDartOrbit (o:=o) hX)).erase f := by
    intro g hg
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro hgf
    have H3 := (Finset.mem_filter.mp hg).2
    rw [hgf,hf] at H3
    norm_num at H3
  have Hle : (∑g∈tri,area g)≤∑g∈(Finset.univ : Finset (ActualDartOrbit (o:=o) hX)).erase f,area g := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Hsub
    intro g _ _
    exact ENNReal.toReal_nonneg
  have Hall : (∑g : ActualDartOrbit (o:=o) hX,area g)=4*Real.pi :=
    disconnectedEleven_orbit_area_sum hX hconn
  have Hpartition : (∑g∈(Finset.univ : Finset (ActualDartOrbit (o:=o) hX)).erase f,area g)+area f=4*Real.pi :=
    (Finset.sum_erase_add (Finset.univ : Finset (ActualDartOrbit (o:=o) hX)) area (Finset.mem_univ f)).trans Hall
  change area f≤4*Real.pi-14*triangleBaseArea
  linarith only [Hlower,Hle,Hpartition]

#print axioms disconnectedEleven_wholeWalkLength_orbit
#print axioms disconnectedEleven_orbit_area_sum
#print axioms disconnectedEleven_actual_triangle_baseline
#print axioms disconnectedEleven_quad_area_after_fourteen_triangles
end
end Erdos1084.PaperBCompletion
