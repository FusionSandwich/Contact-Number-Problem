import PaperBCompletion.ActualStrictArcSideLabelsConstant
import PaperBCompletion.ActualLensRegionAssignmentRegions

/-! The actual chosen supporting normal is a DERIVED nonzero multiple of
the actual dart cross normal. Its sign is not assumed. -/
namespace Erdos1084.PaperBCompletion
open Set Submodule Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

theorem auxiliary_normals_parallel (u v n m : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : ⟪u,v⟫^2<1) (hn : n≠0) (hm : m≠0)
    (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0) (hmu : ⟪m,u⟫=0) (hmv : ⟪m,v⟫=0) :
    ∃k : ℝ,k≠0 ∧ n=k • m := by
  have hli := arcPair_normal_independent u v m hu hv hc hm hmu hmv
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp [Pt])
  have hnSpan : n∈Submodule.span ℝ (Set.range ![u,v,m]) := by rw [htop];trivial
  obtain ⟨f,hf⟩ := (mem_span_range_iff_exists_fun ℝ).mp hnSpan
  have hrep : n=f 0 • u+f 1 • v+f 2 • m := by
    simpa [Fin.sum_univ_succ,add_assoc] using hf.symm
  have huu : ⟪u,u⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hu];norm_num
  have hvv : ⟪v,v⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hv];norm_num
  have hun : ⟪u,n⟫=0 := by rwa [real_inner_comm]
  have hvn : ⟪v,n⟫=0 := by rwa [real_inner_comm]
  have hum : ⟪u,m⟫=0 := by rwa [real_inner_comm]
  have hvm : ⟪v,m⟫=0 := by rwa [real_inner_comm]
  have Hu := congrArg (fun p : Pt=>⟪u,p⟫) hrep
  have Hv := congrArg (fun p : Pt=>⟪v,p⟫) hrep
  simp only [inner_add_right,real_inner_smul_right,hun,hvn,hum,hvm,huu,hvv,
    mul_zero,add_zero,mul_one] at Hu Hv
  rw [real_inner_comm u v] at Hv
  have hfactor : f 1*(1-⟪u,v⟫^2)=0 := by
    nlinarith [congrArg (fun r : ℝ=>r*⟪u,v⟫) Hu]
  have hf1 : f 1=0 := (mul_eq_zero.mp hfactor).resolve_right (sub_pos.mpr hc).ne'
  have hf0 : f 0=0 := by simpa [hf1] using Hu.symm
  have he : n=f 2 • m := by simpa only [hf0,hf1,zero_smul,zero_add] using hrep
  refine ⟨f 2,?_,he⟩
  intro hz
  exact hn (by rw [he,hz,zero_smul])

theorem actual_supporting_normal_cross_multiple {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : ∃k : ℝ,k≠0 ∧ complementaryEdgeNormal hX d=
      k • actualDartLensNormal d := by
  obtain ⟨hnu,hnv⟩ := auxiliary_normal_endpoint hX d
  apply auxiliary_normals_parallel (contactStarRay d.fst) (contactStarRay d.snd)
    (complementaryEdgeNormal hX d) (actualDartLensNormal d) (contactStarRay_norm _) (contactStarRay_norm _)
    _ (complementaryEdgeNormal_spec hX d).1 (actualDartLensNormal_ne_zero hX d) hnu hnv
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_left _ _)
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_right _ _)
  nlinarith [d.adj.2.le,contactStarRay_inner_le_half hX _ _ d.adj.1]

#print axioms auxiliary_normals_parallel
#print axioms actual_supporting_normal_cross_multiple
end
end Erdos1084.PaperBCompletion
