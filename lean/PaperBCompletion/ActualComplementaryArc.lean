import PaperBCompletion.IncidentArcs
import Mathlib.Topology.Separation.Basic

/-! Actual closed interval embeddings of the short spherical edges.
No graph drawing, complementary-face identification or Euler premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

abbrev ComplementaryArcInterval := Icc (0 : ℝ) 1
noncomputable def complementaryArcVector (u v : Pt) (t : ComplementaryArcInterval) : Pt :=
  (1-(t:ℝ)) • u+(t:ℝ) • v
noncomputable def complementaryArcPoint (u v : Pt) (t : ComplementaryArcInterval) : Pt :=
  rayPoint (complementaryArcVector u v t)

theorem complementaryArcVector_norm_pos (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : (1/3 : ℝ)≤⟪u,v⟫) (t : ComplementaryArcInterval) :
    0<‖complementaryArcVector u v t‖ := by
  have H := short_arc_norm_lower u v hu hv hc (1-(t:ℝ)) (t:ℝ)
    (sub_nonneg.mpr t.2.2) t.2.1 (by linarith)
  change 0<‖(1-(t:ℝ)) • u+(t:ℝ) • v‖
  linarith only [H]

theorem complementaryArcVector_continuous (u v : Pt) : Continuous (complementaryArcVector u v) :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

theorem complementaryArcPoint_continuous (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : (1/3 : ℝ)≤⟪u,v⟫) : Continuous (complementaryArcPoint u v) := by
  have H := complementaryArcVector_continuous u v
  exact (H.norm.inv₀ (fun t => (complementaryArcVector_norm_pos u v hu hv hc t).ne')).smul H

theorem complementaryArcPoint_range (u v : Pt) : Set.range (complementaryArcPoint u v)=minorArc u v := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨1-(t:ℝ),(t:ℝ),sub_nonneg.mpr t.2.2,t.2.1,by linarith,rfl⟩
  · rintro ⟨a,b,ha,hb,hs,rfl⟩
    let t : ComplementaryArcInterval := ⟨b/(a+b),div_nonneg hb hs.le,(div_le_one hs).mpr (by linarith)⟩
    refine ⟨t,?_⟩
    have h1 : 1-b/(a+b)=(a+b)⁻¹*a := by field_simp [hs.ne'] <;> ring
    have h2 : b/(a+b)=(a+b)⁻¹*b := by ring
    have he : complementaryArcVector u v t=(a+b)⁻¹ • (a • u+b • v) := by
      change (1-b/(a+b)) • u+(b/(a+b)) • v=_
      rw [h1,h2,← smul_smul,← smul_smul,← smul_add]
    change rayPoint (complementaryArcVector u v t)=rayPoint (a • u+b • v)
    rw [he]
    exact rayPoint_pos_smul _ (inv_pos.mpr hs) _

theorem complementaryArcPoint_zero (u v : Pt) (hu : ‖u‖=1) :
    complementaryArcPoint u v ⟨0,by norm_num⟩=u := by
  simp [complementaryArcPoint,complementaryArcVector,rayPoint,hu]

theorem complementaryArcPoint_one (u v : Pt) (hv : ‖v‖=1) :
    complementaryArcPoint u v ⟨1,by norm_num⟩=v := by
  simp [complementaryArcPoint,complementaryArcVector,rayPoint,hv]

theorem complementaryArcPoint_injective (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3 : ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤1/2) : Function.Injective (complementaryArcPoint u v) := by
  intro s t he
  have huu : ⟪u,u⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hvv : ⟪v,v⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hv]; norm_num
  have hs := complementaryArcVector_norm_pos u v hu hv hc0 s
  have ht := complementaryArcVector_norm_pos u v hu hv hc0 t
  have hsum (k : ComplementaryArcInterval) :
      ⟪u+v,complementaryArcVector u v k⟫=1+⟪u,v⟫ := by
    simp only [complementaryArcVector,inner_add_right,inner_add_left,
      real_inner_smul_right,huu,hvv,real_inner_comm v u]
    ring
  have hleft (k : ComplementaryArcInterval) :
      ⟪u,complementaryArcVector u v k⟫=1-(k:ℝ)+(k:ℝ)*⟪u,v⟫ := by
    simp only [complementaryArcVector,inner_add_right,real_inner_smul_right,huu]
    ring
  have H := congrArg (fun p : Pt => ⟪u+v,p⟫) he
  change ⟪u+v,rayPoint (complementaryArcVector u v s)⟫=
    ⟪u+v,rayPoint (complementaryArcVector u v t)⟫ at H
  rw [rayPoint_inner,rayPoint_inner,hsum s,hsum t] at H
  have Hcross := (div_eq_div_iff hs.ne' ht.ne').mp H
  have hC : 1+⟪u,v⟫≠(0:ℝ) := by linarith only [hc0]
  have hnorm : ‖complementaryArcVector u v s‖=‖complementaryArcVector u v t‖ :=
    (mul_left_cancel₀ hC Hcross).symm
  have K := congrArg (fun p : Pt => ⟪u,p⟫) he
  change ⟪u,rayPoint (complementaryArcVector u v s)⟫=
    ⟪u,rayPoint (complementaryArcVector u v t)⟫ at K
  rw [rayPoint_inner,rayPoint_inner,hleft s,hleft t,hnorm] at K
  have Knum := mul_right_cancel₀ ht.ne' ((div_eq_div_iff ht.ne' ht.ne').mp K)
  have Hfactor : ((s:ℝ)-(t:ℝ))*(1-⟪u,v⟫)=0 := by nlinarith only [Knum]
  have Hne : 1-⟪u,v⟫≠(0:ℝ) := by linarith only [hc1]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp Hfactor).resolve_right Hne))

theorem complementaryArcPoint_closedEmbedding (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3 : ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤1/2) :
    Topology.IsClosedEmbedding (complementaryArcPoint u v) :=
  (complementaryArcPoint_continuous u v hu hv hc0).isClosedEmbedding
    (complementaryArcPoint_injective u v hu hv hc0 hc1)

theorem complementary_minorArc_isCompact (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : (1/3 : ℝ)≤⟪u,v⟫) : IsCompact (minorArc u v) := by
  rw [← complementaryArcPoint_range u v]
  exact isCompact_range (complementaryArcPoint_continuous u v hu hv hc)

theorem complementary_minorArc_comm (u v : Pt) : minorArc u v=minorArc v u := by
  ext p
  constructor <;> rintro ⟨a,b,ha,hb,hs,he⟩
  · exact ⟨b,a,hb,ha,by linarith,by simpa only [add_comm] using he⟩
  · exact ⟨b,a,hb,ha,by linarith,by simpa only [add_comm] using he⟩

#print axioms complementaryArcPoint_closedEmbedding
#print axioms complementary_minorArc_isCompact
end Erdos1084.PaperBCompletion
