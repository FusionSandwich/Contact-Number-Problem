import PaperBCompletion.ActualDartRegionInjectiveMeshSkeleton

/-! Actual short arcs as an equator cut by endpoint halfspaces. The planar
span is proved from Euclidean independence, not assumed as a geometric
registration. Endpoint functionals will be selected from the two existing
actual vertex planes in the subsequent original-edge specialization. -/
namespace Erdos1084.PaperBCompletion
open Set Submodule Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem arcPair_normal_independent (u v n : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : ⟪u,v⟫^2<1) (hn : n≠0) (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0) :
    LinearIndependent ℝ ![u,v,n] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hnn : 0<⟪n,n⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have Hn := congrArg (fun p : Pt=>⟪n,p⟫) he
  simp only [inner_add_right,real_inner_smul_right,hnu,hnv,mul_zero,zero_add,inner_zero_right] at Hn
  have hC0 : C=0 := (mul_eq_zero.mp Hn).resolve_right hnn.ne'
  have huu : ⟪u,u⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hu];norm_num
  have hvv : ⟪v,v⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hv];norm_num
  have Hu := congrArg (fun p : Pt=>⟪u,p⟫) he
  have Hv := congrArg (fun p : Pt=>⟪v,p⟫) he
  simp only [hC0,zero_smul,add_zero,inner_add_right,real_inner_smul_right,huu,hvv,mul_one,
    inner_zero_right] at Hu Hv
  rw [real_inner_comm u v] at Hv
  have hBfactor : B*(1-⟪u,v⟫^2)=0 := by
    nlinarith [congrArg (fun r : ℝ=>r*⟪u,v⟫) Hu]
  have hB0 : B=0 := (mul_eq_zero.mp hBfactor).resolve_right (sub_pos.mpr hc).ne'
  have hA0 : A=0 := by simpa [hB0] using Hu
  exact ⟨hA0,hB0,hC0⟩

theorem arcPair_normal_span (u v n p : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : ⟪u,v⟫^2<1) (hn : n≠0) (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0)
    (hnp : ⟪n,p⟫=0) : ∃A B : ℝ,p=A • u+B • v := by
  have hli := arcPair_normal_independent u v n hu hv hc hn hnu hnv
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp [Pt])
  have hp : p∈Submodule.span ℝ (Set.range ![u,v,n]) := by rw [htop];trivial
  obtain ⟨f,hf⟩ := (mem_span_range_iff_exists_fun ℝ).mp hp
  have hp' : p=f 0 • u+f 1 • v+f 2 • n := by
    simpa [Fin.sum_univ_succ,add_assoc] using hf.symm
  have H := congrArg (fun q : Pt=>⟪n,q⟫) hp'
  simp only [hnp,inner_add_right,real_inner_smul_right,hnu,hnv,mul_zero,zero_add] at H
  have hnn : ⟪n,n⟫≠0 := by
    rw [real_inner_self_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
  have hf2 : f 2=0 := (mul_eq_zero.mp H.symm).resolve_right hnn
  exact ⟨f 0,f 1,by simpa [hf2] using hp'⟩

theorem arcPair_halfspaces (u v n : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : ⟪u,v⟫^2<1) (hn : n≠0) (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0)
    (M N : Pt →ₗ[ℝ] ℝ) (hMu : M u=0) (hMv : 0<M v) (hNv : N v=0) (hNu : 0<N u)
    (p : UnitDirections) : (p:Pt)∈minorArc u v ↔
      ⟪n,(p:Pt)⟫=0 ∧ 0≤M (p:Pt) ∧ 0≤N (p:Pt) := by
  constructor
  · rintro ⟨A,B,hA,hB,hs,hp⟩
    rw [hp]
    change ⟪n,‖A • u+B • v‖⁻¹ • (A • u+B • v)⟫=0 ∧
      0≤M (‖A • u+B • v‖⁻¹ • (A • u+B • v)) ∧
      0≤N (‖A • u+B • v‖⁻¹ • (A • u+B • v))
    simp only [real_inner_smul_right,inner_add_right,hnu,hnv,mul_zero,add_zero,
      map_smul,map_add,smul_eq_mul,hMu,hNv,zero_add]
    exact ⟨trivial,mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hB hMv.le),
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hA hNu.le)⟩
  · rintro ⟨hplane,hM,hN⟩
    obtain ⟨A,B,hp⟩ := arcPair_normal_span u v n (p:Pt) hu hv hc hn hnu hnv hplane
    have HB : 0≤B*M v := by simpa only [hp,map_add,map_smul,smul_eq_mul,hMu,mul_zero,zero_add] using hM
    have HA : 0≤A*N u := by simpa only [hp,map_add,map_smul,smul_eq_mul,hNv,mul_zero,add_zero] using hN
    have hA : 0≤A := (mul_nonneg_iff_of_pos_right hNu).mp HA
    have hB : 0≤B := (mul_nonneg_iff_of_pos_right hMv).mp HB
    exact meshUnit_mem_minorArc p u v A B hA hB hp

#print axioms arcPair_normal_span
#print axioms arcPair_halfspaces
end
end Erdos1084.PaperBCompletion
