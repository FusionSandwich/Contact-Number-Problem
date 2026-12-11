import Chain3D.PaperBCommonContactCredit
import Chain3D.PaperBCircleKernel
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Exact polynomial certificates on a genuine Euclidean unit circle.
The application to every original common-contact circle is separate. -/
namespace Erdos1084.Chain3D.PaperB
open Finset Classical
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
theorem commonHubs_circle_coordinates (X : Finset Pt) (hX : UnitSeparated X)
    (x z : Pt) (hs : 1 ≤ ‖z-x‖) (hs1 : ‖z-x‖ ≤ 7/6) :
    ∃ a b : Pt → ℝ,
      (∀ h ∈ pairCommonHubs X x z, (a h)^2+(b h)^2 = 1) ∧
      (∀ h ∈ pairCommonHubs X x z, ∀ k ∈ pairCommonHubs X x z, h ≠ k →
        a h*a k+b h*b k ≤ 1-1/(2*(1-‖z-x‖^2/4))) := by
  let s := ‖z-x‖
  have hs0 : 0 < s := by dsimp [s]; linarith
  let u := s⁻¹ • (z-x)
  have hu : ‖u‖ = 1 := by
    rw [show u = s⁻¹ • (z-x) from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs0]
    exact inv_mul_cancel₀ hs0.ne'
  let e0 : Pt := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let f : Pt ≃ₗᵢ[ℝ] Pt := Submodule.reflection ((ℝ ∙ (e0-u))ᗮ)
  have hf : f e0 = u := Submodule.reflection_sub (he0.trans hu.symm)
  let q : Pt → Pt := fun h => f.symm (h-x)
  let r := Real.sqrt (1-s^2/4)
  have hr2 : r^2 = 1-s^2/4 := Real.sq_sqrt (by dsimp [s]; nlinarith)
  have hr : 0 < r := Real.sqrt_pos.mpr (by dsimp [s]; nlinarith)
  have hn (p : Pt) : ‖p‖^2 = (p 0)^2+(p 1)^2+(p 2)^2 := by
    have hh : ‖p‖^2=∑ i,p i^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    rw [hh]
    simp [Fin.sum_univ_succ]
    ring
  have hq (h : Pt) (hh : h ∈ pairCommonHubs X x z) :
      ‖q h‖ = 1 ∧ q h 0 = s/2 ∧ (q h 1)^2+(q h 2)^2 = r^2 := by
    have H := Finset.mem_inter.mp hh
    have hx := (Finset.mem_filter.mp H.1).2
    have hz := (Finset.mem_filter.mp H.2).2
    have hnx : ‖h-x‖ = 1 := by simpa [dist_eq_norm,norm_sub_rev] using hx
    have hnz : ‖h-z‖ = 1 := by simpa [dist_eq_norm,norm_sub_rev] using hz
    have hp := norm_sub_sq_real (h-x) (z-x)
    have he : h-x-(z-x) = h-z := by abel
    rw [he,hnx,hnz] at hp
    have hi : ⟪h-x,z-x⟫ = s^2/2 := by
      change ⟪h-x,z-x⟫=‖z-x‖^2/2
      nlinarith only [hp]
    have hinner := f.inner_map_map (q h) e0
    have hinner' : ⟪q h,e0⟫ = ⟪h-x,u⟫ := by simpa [q,hf] using hinner.symm
    have hfirst : q h 0 = s/2 := by
      have H : q h 0 = s⁻¹*(s^2/2) := by
        simpa only [e0,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul,
          u,real_inner_smul_right,hi] using hinner'
      rw [H]
      field_simp [hs0.ne']
      <;> ring
    have hnorm : ‖q h‖ = 1 := by
      change ‖f.symm (h-x)‖ = 1
      rw [f.symm.norm_map]
      exact hnx
    exact ⟨hnorm,hfirst,by nlinarith [hn (q h)]⟩
  refine ⟨fun h => q h 1/r,fun h => q h 2/r,?_,?_⟩
  · intro h hh
    have H := (hq h hh).2.2
    dsimp
    field_simp
    exact H
  · intro h hh k hk hne
    have Hh := hq h hh
    have Hk := hq k hk
    have hsep := hX h (pairCommonHubs_subset X x z hh) k (pairCommonHubs_subset X x z hk) hne
    have hd : ‖q h-q k‖ = dist h k := by
      simp only [q,← f.symm.map_sub,f.symm.norm_map,sub_sub_sub_cancel_right,dist_eq_norm]
    have Hn := hn (q h-q k)
    change ‖q h-q k‖^2 = (q h 0-q k 0)^2+(q h 1-q k 1)^2+(q h 2-q k 2)^2 at Hn
    rw [Hh.2.1,Hk.2.1,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,hd] at Hn
    have hdist : (1 : ℝ) ≤ (dist h k)^2 := by nlinarith only [hsep,sq_nonneg (dist h k-1)]
    dsimp
    have hden : 0 < r^2 := sq_pos_of_pos hr
    have hcommon : q h 1*q k 1+q h 2*q k 2 ≤ r^2-1/2 := by nlinarith only [Hn,hdist,Hh.2.2,Hk.2.2]
    calc
      _ = (q h 1*q k 1+q h 2*q k 2)/r^2 := by ring
      _ ≤ (r^2-1/2)/r^2 := (div_le_div_iff_of_pos_right hden).mpr hcommon
      _ = _ := by rw [← hr2]; field_simp [hr.ne',hden.ne'] <;> ring

theorem actual_commonHubs_le_five (X : Finset Pt) (hX : UnitSeparated X)
    (x z : Pt) (hs : 1 ≤ ‖z-x‖) (hs1 : ‖z-x‖ ≤ 7/6) :
    (pairCommonHubs X x z).card ≤ 5 := by
  obtain ⟨a,b,hu,hsep⟩ := commonHubs_circle_coordinates X hX x z hs hs1
  have hd : 0 < 2*(1-‖z-x‖^2/4) := by nlinarith [norm_nonneg (z-x)]
  have hc : 1-1/(2*(1-‖z-x‖^2/4)) ≤ (1/3 : ℝ) := by
    have H : (2/3 : ℝ) ≤ 1/(2*(1-‖z-x‖^2/4)) :=
      (le_div_iff₀ hd).mpr (by nlinarith [norm_nonneg (z-x)])
    linarith
  exact circle_card_le_five _ a b hu (fun h hh k hk hne => (hsep h hh k hk hne).trans hc)

theorem actual_commonHubs_le_four (X : Finset Pt) (hX : UnitSeparated X)
    (x z : Pt) (hs : 16/15 ≤ ‖z-x‖) (hs1 : ‖z-x‖ ≤ 7/6) :
    (pairCommonHubs X x z).card ≤ 4 := by
  obtain ⟨a,b,hu,hsep⟩ := commonHubs_circle_coordinates X hX x z (by linarith) hs1
  have hd : 0 < 2*(1-‖z-x‖^2/4) := by nlinarith [norm_nonneg (z-x)]
  have hc : 1-1/(2*(1-‖z-x‖^2/4)) ≤ (97/322 : ℝ) := by
    have H : (225/322 : ℝ) ≤ 1/(2*(1-‖z-x‖^2/4)) :=
      (le_div_iff₀ hd).mpr (by nlinarith [norm_nonneg (z-x)])
    linarith
  exact circle_card_le_four _ a b hu (fun h hh k hk hne => (hsep h hh k hk hne).trans hc)

theorem actual_commonContactCredit_lower_five (X : Finset Pt) (hX : UnitSeparated X)
    (h x z : Pt) (hz : z ∈ nearNoncontacts X x) (hh : h ∈ pairCommonHubs X x z) :
    endpointDiskArea x z/5 ≤ commonContactCredit X h x z := by
  have hd := (Finset.mem_filter.mp hz).2
  have hc := actual_commonHubs_le_five X hX x z hd.1.le hd.2
  have hn : (0 : ℝ) < (pairCommonHubs X x z).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨h,hh⟩
  rw [commonContactCredit,if_pos hh]
  exact div_le_div_of_nonneg_left (endpointDiskArea_nonneg X x z hz) hn (by exact_mod_cast hc)

theorem actual_commonContactCredit_lower_four (X : Finset Pt) (hX : UnitSeparated X)
    (h x z : Pt) (hz : z ∈ nearNoncontacts X x) (hs : 16/15 ≤ ‖z-x‖)
    (hh : h ∈ pairCommonHubs X x z) :
    endpointDiskArea x z/4 ≤ commonContactCredit X h x z := by
  have hc := actual_commonHubs_le_four X hX x z hs (Finset.mem_filter.mp hz).2.2
  have hn : (0 : ℝ) < (pairCommonHubs X x z).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨h,hh⟩
  rw [commonContactCredit,if_pos hh]
  exact div_le_div_of_nonneg_left (endpointDiskArea_nonneg X x z hz) hn (by exact_mod_cast hc)
theorem commonContactIncome_ge_pair (X : Finset Pt) (h x z : Pt)
    (hx : x ∈ X) (hz : z ∈ nearNoncontacts X x) :
    2*commonContactCredit X h x z ≤ commonContactIncome X h := by
  classical
  have hzX := (Finset.mem_filter.mp hz).1
  have hd := (Finset.mem_filter.mp hz).2
  have hxz : x ≠ z := by intro he; subst z; norm_num at hd
  have hrev : x ∈ nearNoncontacts X z := by
    simp only [nearNoncontacts,Finset.mem_filter]
    exact ⟨hx,by simpa only [norm_sub_rev] using hd⟩
  have he : commonContactCredit X h z x = commonContactCredit X h x z := by
    simp only [commonContactCredit,pairCommonHubs,Finset.inter_comm,endpointDiskArea,norm_sub_rev]
  have hi (y : Pt) (t : Pt) (ht : t ∈ nearNoncontacts X y) :
      commonContactCredit X h y t ≤ ∑ z ∈ nearNoncontacts X y, commonContactCredit X h y z :=
    Finset.single_le_sum (fun z hz => commonContactCredit_nonneg X h y z hz) ht
  have hsub : ({x,z} : Finset Pt) ⊆ X := by intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y =>
      ∑ t ∈ nearNoncontacts X y, commonContactCredit X h y t) hsub
      (fun y _ _ => Finset.sum_nonneg (fun t ht => commonContactCredit_nonneg X h y t ht))
  rw [Finset.sum_pair hxz] at H
  have hxI := hi x z hz
  have hzI := hi z x hrev
  rw [he] at hzI
  exact (by dsimp [commonContactIncome]; linarith : 2*commonContactCredit X h x z ≤ commonContactIncome X h)

theorem actual_commonContactIncome_pair_four (X : Finset Pt) (hX : UnitSeparated X)
    (h x z : Pt) (hx : x ∈ X) (hz : z ∈ nearNoncontacts X x)
    (hs : 16/15 ≤ ‖z-x‖) (hh : h ∈ pairCommonHubs X x z) :
    endpointDiskArea x z/2 ≤ commonContactIncome X h := by
  have H := commonContactIncome_ge_pair X h x z hx hz
  have H' := actual_commonContactCredit_lower_four X hX h x z hz hs hh
  linarith
#print axioms actual_commonHubs_le_five
#print axioms actual_commonHubs_le_four
#print axioms actual_commonContactIncome_pair_four
end Erdos1084.Chain3D.PaperB
