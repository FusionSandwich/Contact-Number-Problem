import PaperBCompletion.ActualAuxiliaryTraceCapMain
import Mathlib.Topology.LocallyConstant.Basic

/-! Derived overlap of actual strict halfcaps identifies their genuine
region labels. No uniform threshold or side-registration premise is used. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem auxiliary_positive_labels_near {X : Finset Pt} {o : Pt}
    (a b : UnitDirections) (n : Pt) (hn : n≠0) (hnb : ⟪n,(b:Pt)⟫=0)
    (cA cB : ℝ) (hcB0 : 0<cB) (hcB1 : cB<1)
    (FA FB : ActualComplementaryFace X o)
    (hA : auxiliaryCapStrictPos a.val n cA⊆FA.val)
    (hB : auxiliaryCapStrictPos b.val n cB⊆FB.val)
    (hnear : cA<⟪(b:Pt),(a:Pt)⟫) : FA=FB := by
  let O : Set UnitDirections := {q|cA<⟪(q:Pt),(a:Pt)⟫}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  obtain ⟨C,hC0,hC1,Hcap⟩ := finiteMesh_closed_cap_subset_open b O hO hnear
  let c := max cB C
  have hc0 : 0<c := hcB0.trans_le (le_max_left _ _)
  have hc1 : c<1 := max_lt hcB1 hC1
  have hb : ‖(b:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using b.property
  obtain ⟨q,hq⟩ := auxiliaryCapStrictPos_nonempty b.val n hb hn hnb c hc0 hc1
  have hqNear : cA<⟪(q:Pt),(a:Pt)⟫ := Hcap q ((le_max_right cB C).trans hq.1)
  have hqA : q∈auxiliaryCapStrictPos a.val n cA :=
    ⟨hqNear.le,hq.2⟩
  have hqB : q∈auxiliaryCapStrictPos b.val n cB := ⟨(le_max_left cB C).trans hq.1,hq.2⟩
  by_contra hne
  exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hne) (hA hqA) (hB hqB)

theorem auxiliary_negative_labels_near {X : Finset Pt} {o : Pt}
    (a b : UnitDirections) (n : Pt) (hn : n≠0) (hnb : ⟪n,(b:Pt)⟫=0)
    (cA cB : ℝ) (hcB0 : 0<cB) (hcB1 : cB<1)
    (FA FB : ActualComplementaryFace X o)
    (hA : auxiliaryCapStrictNeg a.val n cA⊆FA.val)
    (hB : auxiliaryCapStrictNeg b.val n cB⊆FB.val)
    (hnear : cA<⟪(b:Pt),(a:Pt)⟫) : FA=FB := by
  rw [auxiliaryCapStrictNeg_eq] at hA hB
  exact auxiliary_positive_labels_near a b (-n) (neg_ne_zero.mpr hn)
    (by rw [inner_neg_left,hnb,neg_zero]) cA cB hcB0 hcB1 FA FB hA hB hnear

theorem auxiliary_positive_labels_unique {X : Finset Pt} {o : Pt}
    (a : UnitDirections) (n : Pt) (hn : n≠0) (hna : ⟪n,(a:Pt)⟫=0)
    (cA cB : ℝ) (hcA1 : cA<1) (hcB0 : 0<cB) (hcB1 : cB<1)
    (FA FB : ActualComplementaryFace X o)
    (hA : auxiliaryCapStrictPos a.val n cA⊆FA.val)
    (hB : auxiliaryCapStrictPos a.val n cB⊆FB.val) : FA=FB := by
  apply auxiliary_positive_labels_near a a n hn hna cA cB hcB0 hcB1 FA FB hA hB
  have ha : ‖(a:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.property
  rwa [real_inner_self_eq_norm_sq,ha,one_pow]

theorem auxiliary_negative_labels_unique {X : Finset Pt} {o : Pt}
    (a : UnitDirections) (n : Pt) (hn : n≠0) (hna : ⟪n,(a:Pt)⟫=0)
    (cA cB : ℝ) (hcA1 : cA<1) (hcB0 : 0<cB) (hcB1 : cB<1)
    (FA FB : ActualComplementaryFace X o)
    (hA : auxiliaryCapStrictNeg a.val n cA⊆FA.val)
    (hB : auxiliaryCapStrictNeg a.val n cB⊆FB.val) : FA=FB := by
  apply auxiliary_negative_labels_near a a n hn hna cA cB hcB0 hcB1 FA FB hA hB
  have ha : ‖(a:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.property
  rwa [real_inner_self_eq_norm_sq,ha,one_pow]

#print axioms auxiliary_positive_labels_near
#print axioms auxiliary_negative_labels_near
#print axioms auxiliary_positive_labels_unique
#print axioms auxiliary_negative_labels_unique
end
end Erdos1084.PaperBCompletion
