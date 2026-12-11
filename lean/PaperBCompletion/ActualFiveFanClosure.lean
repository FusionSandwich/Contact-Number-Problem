import PaperBCompletion.FiveSortedPrincipalClosure
import PaperBCompletion.ActualRotationSystem
import PaperBCompletion.ActualShortValence

/-! Closure for the complete degree-five ACTUAL neighbour cycle in the
existing increasing oriented-argument order. Rim short adjacency is not
asserted: wheel consumers must retain that separate condition. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actualFiveAngleSet_card {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) :
    (orientedIncidentAngleSet u).card = 5 := by
  have H := Fintype.card_congr (actualNeighborAngleEquiv hX u)
  simpa using H.symm.trans hdeg

def actualFiveNeighborEquiv {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) :
    Fin 5 ≃ ActualShortNeighbor u :=
  ((orientedIncidentAngleSet u).orderIsoOfFin (actualFiveAngleSet_card hX u hdeg)).toEquiv.trans
    (actualNeighborAngleEquiv hX u).symm

theorem actualFiveNeighborEquiv_angle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) :
    orientedIncidentAngle u (actualFiveNeighborEquiv hX u hdeg i) =
      (orientedIncidentAngleSet u).orderEmbOfFin (actualFiveAngleSet_card hX u hdeg) i := by
  have H := (actualNeighborAngleEquiv hX u).apply_symm_apply
    ((orientedIncidentAngleSet u).orderIsoOfFin (actualFiveAngleSet_card hX u hdeg) i)
  exact congrArg Subtype.val H

theorem actualShortTangentComplex_abs {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v : ActualShortNeighbor u) :
    norm (actualShortTangentComplex u v) = 1 := by
  have H := actualShortTangentComplex_unit hX u v
  have Hs := (Complex.normSq_eq_norm_sq (actualShortTangentComplex u v)).symm
  rw [Complex.normSq_apply] at Hs
  have Hn := norm_nonneg (actualShortTangentComplex u v)
  nlinarith

theorem actualNeighbor_argument_cos {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v w : ActualShortNeighbor u) :
    Real.cos (orientedIncidentAngle u w-orientedIncidentAngle u v) =
      (actualShortTangentComplex u v).re*(actualShortTangentComplex u w).re+
      (actualShortTangentComplex u v).im*(actualShortTangentComplex u w).im := by
  have hv := actualShortTangentComplex_abs hX u v
  have hw := actualShortTangentComplex_abs hX u w
  have hv0 : actualShortTangentComplex u v ≠ 0 := by intro H; simpa [H] using hv
  have hw0 : actualShortTangentComplex u w ≠ 0 := by intro H; simpa [H] using hw
  change Real.cos (Complex.arg (actualShortTangentComplex u w)-
    Complex.arg (actualShortTangentComplex u v)) = _
  rw [Real.cos_sub,Complex.cos_arg hw0,Complex.cos_arg hv0,
    Complex.sin_arg,Complex.sin_arg,hw,hv]
  ring

theorem actualNeighbor_principal_argument_angle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v w : ActualShortNeighbor u) :
    actualTriangleAngle (contactStarRay u) (contactStarRay v.1) (contactStarRay w.1) =
      Real.arccos (Real.cos (orientedIncidentAngle u w-orientedIncidentAngle u v)) := by
  rw [actualNeighbor_argument_cos hX u v w]
  have H := orientedTangentComplex_inner (contactStarRay u)
    (Erdos1084.Chain3D.PaperB.rayPoint (shortTangent (contactStarRay u) (contactStarRay v.1)))
    (Erdos1084.Chain3D.PaperB.rayPoint (shortTangent (contactStarRay u) (contactStarRay w.1)))
    (contactStarRay_norm u)
    (shortTangent_ray_orthogonal _ _ (contactStarRay_norm u))
    (shortTangent_ray_orthogonal _ _ (contactStarRay_norm u))
  change (actualShortTangentComplex u v).re*(actualShortTangentComplex u w).re+
    (actualShortTangentComplex u v).im*(actualShortTangentComplex u w).im = _ at H
  rw [H,normalized_shortTangent_inner _ _ _ (contactStarRay_norm u)
    (contactStarRay_norm v.1) (contactStarRay_norm w.1),
    ← actualTriangleAngle_cos _ _ _ (contactStarRay_norm u)
      (contactStarRay_norm v.1) (contactStarRay_norm w.1)]
  exact (Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _)).symm

/-- The closure is derived for the complete sorted neighbour cycle; it is
not an assumption and does not imply rim adjacency. -/
theorem actual_five_neighbor_fan_closed {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) :
    ∑ i : Fin 5, actualTriangleAngle (contactStarRay u)
      (contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1)
      (contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).1) = 2*Real.pi := by
  let v := actualFiveNeighborEquiv hX u hdeg
  let a : Fin 5 → ℝ := fun i => orientedIncidentAngle u (v i)
  have ha : StrictMono a := by
    intro i j hij
    change orientedIncidentAngle u (actualFiveNeighborEquiv hX u hdeg i) <
      orientedIncidentAngle u (actualFiveNeighborEquiv hX u hdeg j)
    rw [actualFiveNeighborEquiv_angle,actualFiveNeighborEquiv_angle]
    exact ((orientedIncidentAngleSet u).orderEmbOfFin
      (actualFiveAngleSet_card hX u hdeg)).strictMono hij
  have hrange : ∀ i, -Real.pi < a i ∧ a i ≤ Real.pi := by
    intro i
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have hc : ∀ i, Real.cos (a (i+1)-a i) ≤ (7/16 : ℝ) := by
    intro i
    rw [show a (i+1)-a i = orientedIncidentAngle u (v (i+1))-
      orientedIncidentAngle u (v i) from rfl,actualNeighbor_argument_cos hX]
    apply actualShortTangentComplex_separation hX u
    intro H
    have HH := v.injective H
    have : i ≠ i+1 := by fin_cases i <;> decide
    exact this HH
  have H := five_sorted_args_principal_closure a ha hrange hc
  convert H using 1
  apply Finset.sum_congr rfl
  intro i _
  exact actualNeighbor_principal_argument_angle hX u (v i) (v (i+1))

#print axioms actual_five_neighbor_fan_closed
end
end Erdos1084.PaperBCompletion
