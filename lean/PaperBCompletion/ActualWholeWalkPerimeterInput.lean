import PaperBCompletion.ActualOriginalFaceFrontierMain
import PaperBCompletion.ActualGlobalHoleAdmission

/-! Explicit GENERAL classical outer spherical isoperimetry input. The
actual frontier cover is proved separately; it is not an admission premise.
This declaration is a Prop definition, NOT a declared axiom or a claim that
outer isoperimetry/Hausdorff arc length has been proved internally. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

/-- Universal classical sphere isoperimetry plus finite boundary-arc
subadditivity. Repeated and coincident endpoint pairs are allowed; antipodes
are excluded so the minor arc has its unambiguous arccos length. The empty
set and whole sphere are allowed and have zero isoperimetric profile. -/
def GeneralSphericalOuterIsoperimetry : Prop :=
  ∀G : Set UnitDirections,IsOpen G →
    ∀{ι : Type} [Fintype ι] (a b : ι→Pt),
      (∀i,‖a i‖=1) → (∀i,‖b i‖=1) → (∀i,-1<⟪a i,b i⟫) →
      frontier G⊆⋃i,sphericalMinorArc (a i) (b i) →
      Real.sqrt (solidAngle.real G*(4*Real.pi-solidAngle.real G))≤
        ∑i,Real.arccos ⟪a i,b i⟫

def actualWholeWalkPerimeter {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : ℝ :=
  ∑d : ActualWholeWalkFaceDart hX F,Real.arccos ⟪contactStarRay d.val.fst,contactStarRay d.val.snd⟫

theorem actual_original_dart_nonantipodal {X : Finset Pt} {o : Pt}
    (d : ActualStarDart X o) : -1<⟪contactStarRay d.fst,contactStarRay d.snd⟫ := by
  linarith only [d.adj.2]

theorem actual_region_spherical_area_bounds {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) :
    0≤solidAngle.real F.val ∧ solidAngle.real F.val≤4*Real.pi := by
  have hU : solidAngle.real (Set.univ:Set UnitDirections)=4*Real.pi := by
    rw [Measure.real,solidAngle_univ,ENNReal.toReal_ofReal (by positivity)]
  exact ⟨ENNReal.toReal_nonneg,by
    rw [←hU]
    exact measureReal_mono (Set.subset_univ F.val)⟩

#print axioms actual_original_dart_nonantipodal
#print axioms actual_region_spherical_area_bounds
end
end Erdos1084.PaperBCompletion
