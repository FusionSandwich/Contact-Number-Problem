import PaperBCompletion.ActualComplementaryFiniteNormals

/-! Actual finite complementary components, via constructed original equator
arrangements. No Euler, finite-face, or favorable graph admission premise. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem complementary_off_planes_mem_sign {ι : Type*} (N : ι→Pt) (p : UnitDirections)
    (hp : p∈⋂i,complementaryOffPlane (N i)) :
    ∃σ : ι→Bool,p∈complementaryStrictChamber N σ := by
  classical
  let σ : ι→Bool := fun i=>if 0<⟪N i,(p:Pt)⟫ then true else false
  refine ⟨σ,?_⟩
  intro i
  have hi : ⟪N i,(p:Pt)⟫≠0 := Set.mem_iInter.mp hp i
  by_cases hpos : 0<⟪N i,(p:Pt)⟫
  · have hs : σ i=true := if_pos hpos
    change 0<⟪(if σ i then N i else -(N i)),(p:Pt)⟫
    rw [hs]
    exact hpos
  · have hneg : ⟪N i,(p:Pt)⟫<0 := lt_of_le_of_ne (le_of_not_gt hpos) hi
    have hs : σ i=false := if_neg hpos
    change 0<⟪(if σ i then N i else -(N i)),(p:Pt)⟫
    rw [hs]
    change 0<⟪-(N i),(p:Pt)⟫
    rw [inner_neg_left]
    exact neg_pos.mpr hneg

theorem actualComplementaryFace_eq_region {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) {p : UnitDirections} (hp : p∈F.val) :
    F.val=actualComplementaryRegion X o p := by
  obtain ⟨q,_,he⟩ := F.property
  rw [he] at hp
  exact he.trans (connectedComponentIn_eq hp)

theorem actualComplementaryFace_meets_strictChamber {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    ∃σ : ActualComplementaryPlaneIndex X o→Bool,
      (F.val ∩ complementaryStrictChamber (actualComplementaryPlaneNormal (o:=o) hX) σ).Nonempty := by
  have hd := complementaryOffPlanes_dense (actualComplementaryPlaneNormal (o:=o) hX)
    (actualComplementaryPlaneNormal_ne_zero (o:=o) hX)
  obtain ⟨p,hp,hpF⟩ := hd.exists_mem_open (actualComplementaryFace_isOpen F)
    (actualComplementaryFace_nonempty F)
  obtain ⟨σ,hσ⟩ := complementary_off_planes_mem_sign (actualComplementaryPlaneNormal (o:=o) hX) p hp
  exact ⟨σ,p,hpF,hσ⟩

/-- The actual faces inject into finitely many sign patterns. Every original
vertex and edge is covered by the planes used here, including isolated vertices. -/
theorem actualComplementaryFace_finite {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Finite (ActualComplementaryFace X o) := by
  classical
  let f : ActualComplementaryFace X o→(ActualComplementaryPlaneIndex X o→Bool) :=
    fun F=>(actualComplementaryFace_meets_strictChamber hX F).choose
  have hf : Function.Injective f := by
    intro F G he
    obtain ⟨p,hpF,hpC⟩ := (actualComplementaryFace_meets_strictChamber hX F).choose_spec
    obtain ⟨q,hqG,hqC⟩ := (actualComplementaryFace_meets_strictChamber hX G).choose_spec
    change p∈complementaryStrictChamber (actualComplementaryPlaneNormal (o:=o) hX) (f F) at hpC
    change q∈complementaryStrictChamber (actualComplementaryPlaneNormal (o:=o) hX) (f G) at hqC
    rw [←he] at hqC
    have hs := (complementaryStrictChamber_isPreconnected (actualComplementaryPlaneNormal (o:=o) hX) (f F)).subset_connectedComponentIn hpC (actualStrictChamber_subset_complement hX (f F))
    have hq := hs hqC
    have hreg := connectedComponentIn_eq hq
    exact Subtype.ext ((actualComplementaryFace_eq_region F hpF).trans
      (hreg.trans (actualComplementaryFace_eq_region G hqG).symm))
  exact Finite.of_injective f hf

def actualComplementaryFaceFintype {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Fintype (ActualComplementaryFace X o) := by
  letI := actualComplementaryFace_finite (o:=o) hX
  exact Fintype.ofFinite _

theorem actualComplementaryFace_solidAngle_finite_sum {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    (∑F : ActualComplementaryFace X o,solidAngle F.val)=ENNReal.ofReal (4*Real.pi) := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  simpa only [tsum_fintype] using actualComplementaryFace_solidAngle_sum (o:=o) hX

theorem actualComplementaryFace_contactFree_finite_sum {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    (∑F : ActualComplementaryFace X o,solidAngle (F.val ∩ contactFreeUnitDirections X o))=
      solidAngle (contactFreeUnitDirections X o) := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  simpa only [tsum_fintype] using actualComplementaryFace_contactFree_sum X o

theorem actualComplementaryFace_contactFree_real_finite_sum {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    (∑F : ActualComplementaryFace X o,solidAngle.real (F.val ∩ contactFreeUnitDirections X o))=
      solidAngle.real (contactFreeUnitDirections X o) := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  have H := congrArg ENNReal.toReal (actualComplementaryFace_contactFree_finite_sum (o:=o) hX)
  rw [ENNReal.toReal_sum (fun F _=>measure_ne_top solidAngle _)] at H
  exact H

#print axioms actualComplementaryFace_finite
#print axioms actualComplementaryFace_solidAngle_finite_sum
#print axioms actualComplementaryFace_contactFree_finite_sum
#print axioms actualComplementaryFace_contactFree_real_finite_sum
end
end Erdos1084.PaperBCompletion
