import PaperBCompletion.ActualAuxiliaryTraceCapLocal
import PaperBCompletion.ActualAuxiliaryTraceCapRegions

/-! Actual small-cap area in every genuine region at an ORIGINAL strict
edge point. No local trace, placement, area or region premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem actual_auxiliary_trace_cap_account {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : UnitDirections)
    (hp : (p:Pt)∈contactShortArc d.fst d.snd)
    (hp0 : (p:Pt)≠contactStarRay d.fst) (hp1 : (p:Pt)≠contactStarRay d.snd) :
    ∃c0 : ℝ,∃Fp Fn : ActualComplementaryFace X o,0<c0 ∧ c0<1 ∧
      (∀c : ℝ,c0≤c → c≤1 → ∀q : UnitDirections,c≤⟪(q:Pt),(p:Pt)⟫ →
        (q∈actualSphericalTrace X o ↔ ⟪complementaryEdgeNormal hX d,(q:Pt)⟫=0)) ∧
      (auxiliaryCapStrictPos p.val (complementaryEdgeNormal hX d) c0⊆Fp.val ∧
        auxiliaryCapStrictNeg p.val (complementaryEdgeNormal hX d) c0⊆Fn.val) ∧
      (∀c : ℝ,c0≤c → c≤1 → ∀F : ActualComplementaryFace X o,
        solidAngle.real (F.val∩unitCap p.val c)=(1-c)*Real.pi*
          ((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0))) := by
  obtain ⟨c0,hc0,hc1,Htrace⟩ := actual_auxiliary_trace_cap_local hX d p hp hp0 hp1
  have hn : complementaryEdgeNormal hX d≠0 := (complementaryEdgeNormal_spec hX d).1
  have hnp : ⟪complementaryEdgeNormal hX d,(p:Pt)⟫=0 := (complementaryEdgeNormal_spec hX d).2 hp
  have H0 : ∀q : UnitDirections,c0≤⟪(q:Pt),(p:Pt)⟫ →
      (q∈actualSphericalTrace X o ↔ ⟪(q:Pt),complementaryEdgeNormal hX d⟫=0) := by
    intro q hq
    simpa only [real_inner_comm] using Htrace c0 le_rfl hc1.le q hq
  obtain ⟨Fp,Fn,hPos,hNeg⟩ := auxiliary_halfcaps_in_genuine_regions p (complementaryEdgeNormal hX d)
    hn hnp c0 hc0 hc1 H0
  refine ⟨c0,Fp,Fn,hc0,hc1,Htrace,⟨hPos,hNeg⟩,?_⟩
  intro c hc hc' F
  exact auxiliary_region_cap_account p (complementaryEdgeNormal hX d) hn hnp c0 hc0 Fp Fn hPos hNeg c hc hc' F

theorem actual_auxiliary_parameter_cap_account {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : ComplementaryArcInterval) (ht0 : 0<(t:ℝ)) (ht1 : (t:ℝ)<1) :
    let p := complementarySphereArcPoint (contactStarRay d.fst) (contactStarRay d.snd)
      (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le t
    ∃c0 : ℝ,∃Fp Fn : ActualComplementaryFace X o,0<c0 ∧ c0<1 ∧
      ∀c : ℝ,c0≤c → c≤1 → ∀F : ActualComplementaryFace X o,
        solidAngle.real (F.val∩unitCap p.val c)=(1-c)*Real.pi*
          ((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0)) := by
  let p := complementarySphereArcPoint (contactStarRay d.fst) (contactStarRay d.snd)
    (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le t
  have hinj := complementaryArcPoint_injective (contactStarRay d.fst) (contactStarRay d.snd)
    (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1)
  have hp : (p:Pt)∈contactShortArc d.fst d.snd := (complementaryArcPoint_range _ _).subset ⟨t,rfl⟩
  have hp0 : (p:Pt)≠contactStarRay d.fst := by
    intro H
    have H' : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t=
        complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) ⟨0,by norm_num⟩ := by
      rw [complementaryArcPoint_zero _ _ (contactStarRay_norm _)];exact H
    have H'' := congrArg (fun z : ComplementaryArcInterval=>(z:ℝ)) (hinj H')
    exact (ne_of_gt ht0) H''
  have hp1 : (p:Pt)≠contactStarRay d.snd := by
    intro H
    have H' : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t=
        complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) ⟨1,by norm_num⟩ := by
      rw [complementaryArcPoint_one _ _ (contactStarRay_norm _)];exact H
    have H'' := congrArg (fun z : ComplementaryArcInterval=>(z:ℝ)) (hinj H')
    exact (ne_of_lt ht1) H''
  obtain ⟨c0,Fp,Fn,hc0,hc1,_,_,H⟩ := actual_auxiliary_trace_cap_account hX d p hp hp0 hp1
  exact ⟨c0,Fp,Fn,hc0,hc1,H⟩

#print axioms actual_auxiliary_trace_cap_account
#print axioms actual_auxiliary_parameter_cap_account
end
end Erdos1084.PaperBCompletion
