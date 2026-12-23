import Chain3D.PaperBCircleCertificate
import Chain3D.PaperBEligiblePairsCore
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact physical disk floors and actual hub funding.
Marked-wheel existence and the full face admission remain separate. -/
namespace Erdos1084.Chain3D.PaperB
open Finset Classical

noncomputable def physicalDiskArea (s : ℝ) : ℝ :=
  2*Real.pi*(158731/100000 : ℝ)^2*(1-physicalDiskCos s)

theorem physicalDiskCos_monotone : MonotoneOn physicalDiskCos (Set.Icc (1 : ℝ) (7/6)) := by
  intro s hs t ht hst
  let k : ℝ := (158731/100000 : ℝ)^2-1
  let a := Real.sqrt ((4-s^2)*k)
  let b := Real.sqrt ((4-t^2)*k)
  have ha2 : a^2 = (4-s^2)*k := Real.sq_sqrt (by dsimp [k]; nlinarith [hs.1,hs.2])
  have hb2 : b^2 = (4-t^2)*k := Real.sq_sqrt (by dsimp [k]; nlinarith [ht.1,ht.2])
  have ha : 2 ≤ a := by
    have H : 4 ≤ (4-s^2)*k := by dsimp [k]; nlinarith [hs.1,hs.2]
    nlinarith [Real.sqrt_nonneg ((4-s^2)*k)]
  have hb : 2 ≤ b := by
    have H : 4 ≤ (4-t^2)*k := by dsimp [k]; nlinarith [ht.1,ht.2]
    nlinarith [Real.sqrt_nonneg ((4-t^2)*k)]
  have hk : k*(s+t) ≤ a+b := by dsimp [k]; linarith [hs.2,ht.2]
  have H := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hst)
  have he : (a-b)*(a+b) = (t-s)*(k*(s+t)) := by nlinarith [ha2,hb2]
  have hd : a-b ≤ t-s := (mul_le_mul_iff_of_pos_right (by linarith : 0 < a+b)).mp (by nlinarith [H,he])
  unfold physicalDiskCos
  change (s+a)/(2*(158731/100000 : ℝ)) ≤ (t+b)/(2*(158731/100000 : ℝ))
  exact (div_le_div_iff_of_pos_right (by norm_num)).mpr (by linarith)

theorem physicalDiskArea_antitone : AntitoneOn physicalDiskArea (Set.Icc (1 : ℝ) (7/6)) := by
  intro s hs t ht hst
  have H := physicalDiskCos_monotone hs ht hst
  unfold physicalDiskArea
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem endpointDiskArea_eq_physical (x z : Pt) : endpointDiskArea x z = physicalDiskArea ‖z-x‖ := by
  unfold endpointDiskArea physicalDiskArea
  ring

/-- Rational upper envelopes for BOTH square roots certify a physical area floor. -/
theorem physicalDiskArea_floor (v t u q L : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hvt : v ≤ t^2) (hu : 0 ≤ u)
    (hroot : (4-v)*((158731/100000 : ℝ)^2-1) ≤ u^2)
    (hq : (t+u)/(2*(158731/100000 : ℝ)) ≤ q) (hq1 : q ≤ 1)
    (hL : L ≤ 2*(3.14159265358979323846 : ℝ)*(158731/100000 : ℝ)^2*(1-q)) :
    L ≤ physicalDiskArea (Real.sqrt v) := by
  have hs : Real.sqrt v ≤ t := by nlinarith [Real.sq_sqrt hv,Real.sqrt_nonneg v]
  have hr : Real.sqrt ((4-v)*((158731/100000 : ℝ)^2-1)) ≤ u :=
    Real.sqrt_le_iff.mpr ⟨hu,hroot⟩
  have hcos : physicalDiskCos (Real.sqrt v) ≤ q := by
    unfold physicalDiskCos
    rw [Real.sq_sqrt hv]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2*(158731/100000 : ℝ))).mpr
    have H := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2*(158731/100000 : ℝ))).mp hq
    linarith
  unfold physicalDiskArea
  have hpi := Real.pi_gt_d20.le
  have hn : 0 ≤ 1-q := by linarith
  calc
    L ≤ 2*(3.14159265358979323846 : ℝ)*(158731/100000 : ℝ)^2*(1-q) := hL
    _ ≤ 2*Real.pi*(158731/100000 : ℝ)^2*(1-q) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem physicalDiskArea_single_floor : (3551321/40000000 : ℝ) ≤ physicalDiskArea (Real.sqrt (32/27 : ℝ)) := by
  apply physicalDiskArea_floor (32/27 : ℝ) (2721655269759087/2500000000000000 : ℝ) (4136307724486229/2000000000000000 : ℝ) (31568159701467493/31746200000000000 : ℝ) (3551321/40000000 : ℝ) <;> norm_num

theorem physicalDiskArea_strong_floor : (3/50 : ℝ) ≤ physicalDiskArea (Real.sqrt (5/4 : ℝ)) := by
  apply physicalDiskArea_floor (5/4 : ℝ) (11180339887498949/10000000000000000 : ℝ) (20442042092890329/10000000000000000 : ℝ) (15811190990194639/15873100000000000 : ℝ) (3/50 : ℝ) <;> norm_num

theorem physicalDiskArea_ordinary_floor : (69/2000 : ℝ) ≤ physicalDiskArea (Real.sqrt (4/3 : ℝ)) := by
  apply physicalDiskArea_floor (4/3 : ℝ) (2886751345948129/2500000000000000 : ℝ) (50324828797523/25000000000000 : ℝ) (7919234225700429/7936550000000000 : ℝ) (69/2000 : ℝ) <;> norm_num

theorem physicalDiskArea_split_floor : (111/1000 : ℝ) ≤ physicalDiskArea (Real.sqrt (256/225 : ℝ)) := by
  apply physicalDiskArea_floor (256/225 : ℝ) (10666666666666667/10000000000000000 : ℝ) (20854971752008361/10000000000000000 : ℝ) (7880409604668757/7936550000000000 : ℝ) (111/1000 : ℝ) <;> norm_num

noncomputable def paperBMarkPrice : ℝ := 443915125/10^10

theorem physicalDiskArea_floor_of_sq (s v L : ℝ) (hs : 1 ≤ s) (hv : v ≤ 49/36)
    (hsv : s^2 ≤ v) (hfloor : L ≤ physicalDiskArea (Real.sqrt v)) : L ≤ physicalDiskArea s := by
  have hv0 : 0 ≤ v := (sq_nonneg s).trans hsv
  have ht : s ≤ Real.sqrt v := by nlinarith [Real.sq_sqrt hv0,Real.sqrt_nonneg v]
  have ht1 : Real.sqrt v ≤ 7/6 := by nlinarith [Real.sq_sqrt hv0,Real.sqrt_nonneg v]
  exact hfloor.trans (physicalDiskArea_antitone ⟨hs,ht.trans ht1⟩ ⟨hs.trans ht,ht1⟩ ht)

theorem actual_hub_credit_single_floor (X : Finset Pt) (hX : UnitSeparated X)
    (h x z : Pt) (hz : z ∈ nearNoncontacts X x) (hh : h ∈ pairCommonHubs X x z)
    (hs : ‖z-x‖^2 ≤ 32/27) : paperBMarkPrice/2 ≤ commonContactCredit X h x z := by
  have hn := (Finset.mem_filter.mp hz).2.1.le
  by_cases hsplit : 16/15 ≤ ‖z-x‖
  · have H := actual_commonContactCredit_lower_four X hX h x z hz hsplit hh
    have F := physicalDiskArea_floor_of_sq ‖z-x‖ (32/27) (3551321/40000000) hn
      (by norm_num) hs physicalDiskArea_single_floor
    rw [← endpointDiskArea_eq_physical] at F
    unfold paperBMarkPrice
    linarith
  · have H := actual_commonContactCredit_lower_five X hX h x z hz hh
    have F := physicalDiskArea_floor_of_sq ‖z-x‖ (256/225) (111/1000) hn
      (by norm_num) (by nlinarith) physicalDiskArea_split_floor
    rw [← endpointDiskArea_eq_physical] at F
    unfold paperBMarkPrice
    linarith

theorem actual_hub_credit_strong_floor (X : Finset Pt) (hX : UnitSeparated X)
    (h x z : Pt) (hz : z ∈ nearNoncontacts X x) (hh : h ∈ pairCommonHubs X x z)
    (hs : ‖z-x‖^2 ≤ 5/4) : 3/200 ≤ commonContactCredit X h x z := by
  have hn := (Finset.mem_filter.mp hz).2.1.le
  by_cases hsplit : 16/15 ≤ ‖z-x‖
  · have H := actual_commonContactCredit_lower_four X hX h x z hz hsplit hh
    have F := physicalDiskArea_floor_of_sq ‖z-x‖ (5/4) (3/50) hn
      (by norm_num) hs physicalDiskArea_strong_floor
    rw [← endpointDiskArea_eq_physical] at F
    linarith
  · have H := actual_commonContactCredit_lower_five X hX h x z hz hh
    have F := physicalDiskArea_floor_of_sq ‖z-x‖ (256/225) (111/1000) hn
      (by norm_num) (by nlinarith) physicalDiskArea_split_floor
    rw [← endpointDiskArea_eq_physical] at F
    linarith

theorem actual_hub_credit_ordinary_floor (X : Finset Pt) (hX : UnitSeparated X)
    (h x z : Pt) (hz : z ∈ nearNoncontacts X x) (hh : h ∈ pairCommonHubs X x z)
    (hs : ‖z-x‖^2 ≤ 4/3) : 69/8000 ≤ commonContactCredit X h x z := by
  have hn := (Finset.mem_filter.mp hz).2.1.le
  by_cases hsplit : 16/15 ≤ ‖z-x‖
  · have H := actual_commonContactCredit_lower_four X hX h x z hz hsplit hh
    have F := physicalDiskArea_floor_of_sq ‖z-x‖ (4/3) (69/2000) hn
      (by norm_num) hs physicalDiskArea_ordinary_floor
    rw [← endpointDiskArea_eq_physical] at F
    linarith
  · have H := actual_commonContactCredit_lower_five X hX h x z hz hh
    have F := physicalDiskArea_floor_of_sq ‖z-x‖ (256/225) (111/1000) hn
      (by norm_num) (by nlinarith) physicalDiskArea_split_floor
    rw [← endpointDiskArea_eq_physical] at F
    linarith

theorem actual_hub_funded_by_short_pair (X : Finset Pt) (hX : UnitSeparated X)
    (h x z : Pt) (hx : x ∈ X) (hz : z ∈ nearNoncontacts X x)
    (hh : h ∈ pairCommonHubs X x z) (hs : ‖z-x‖^2 ≤ 32/27) :
    paperBMarkPrice ≤ commonContactIncome X h := by
  have H := commonContactIncome_ge_pair X h x z hx hz
  have F := actual_hub_credit_single_floor X hX h x z hz hh hs
  linarith

noncomputable def originalOrderedNearPairs (X : Finset Pt) : Finset (Pt × Pt) :=
  (X ×ˢ X).filter (fun p => 1 < ‖p.2-p.1‖ ∧ ‖p.2-p.1‖ ≤ 7/6)

theorem commonContactIncome_eq_ordered (X : Finset Pt) (h : Pt) :
    commonContactIncome X h = ∑ p ∈ originalOrderedNearPairs X, commonContactCredit X h p.1 p.2 := by
  classical
  simp only [commonContactIncome,originalOrderedNearPairs,Finset.sum_filter,Finset.sum_product,
    nearNoncontacts]

theorem hubEligiblePairs_subset_ordered (X : Finset Pt) (h : Pt) (v : ℝ) (hv : v ≤ 49/36) :
    hubEligiblePairs X h v ⊆ originalOrderedNearPairs X := by
  intro p hp
  obtain ⟨hpx,hs,hsv,hh⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpx,hs,by nlinarith [norm_nonneg (p.2-p.1)]⟩

theorem hubEligiblePairs_income (X : Finset Pt) (h : Pt) (v : ℝ) (hv : v ≤ 49/36) :
    (∑ p ∈ hubEligiblePairs X h v, commonContactCredit X h p.1 p.2) ≤ commonContactIncome X h := by
  rw [commonContactIncome_eq_ordered]
  apply Finset.sum_le_sum_of_subset_of_nonneg (hubEligiblePairs_subset_ordered X h v hv)
  intro p hp _
  have H := Finset.mem_filter.mp hp
  exact commonContactCredit_nonneg X h p.1 p.2 (Finset.mem_filter.mpr
    ⟨(Finset.mem_product.mp H.1).2,H.2⟩)

theorem actual_hub_income_three_pairs (X : Finset Pt) (hX : UnitSeparated X) (h : Pt)
    (hc : 6 ≤ (hubEligiblePairs X h (4/3)).card) : paperBMarkPrice ≤ commonContactIncome X h := by
  have H := hubEligiblePairs_income X h (4/3) (by norm_num)
  have L : (69/8000 : ℝ)*(hubEligiblePairs X h (4/3)).card ≤
      ∑ p ∈ hubEligiblePairs X h (4/3), commonContactCredit X h p.1 p.2 := by
    have F := Finset.sum_le_sum (s := hubEligiblePairs X h (4/3)) (f := fun _ => (69/8000 : ℝ))
      (g := fun p => commonContactCredit X h p.1 p.2) (fun p hp => by
        obtain ⟨hpx,hs,hsv,hh⟩ := Finset.mem_filter.mp hp
        exact actual_hub_credit_ordinary_floor X hX h p.1 p.2
          (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpx).2,hs,by nlinarith [norm_nonneg (p.2-p.1)]⟩) hh hsv)
    simpa [mul_comm] using F
  have hcR : (6 : ℝ) ≤ (hubEligiblePairs X h (4/3)).card := by exact_mod_cast hc
  unfold paperBMarkPrice
  linarith
theorem hubEligiblePairs_mono (X : Finset Pt) (h : Pt) (v w : ℝ) (hvw : v ≤ w) :
    hubEligiblePairs X h v ⊆ hubEligiblePairs X h w := by
  intro p hp
  obtain ⟨hx,hs,hv,hh⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hx,hs,hv.trans hvw,hh⟩

theorem actual_hub_income_two_pairs (X : Finset Pt) (hX : UnitSeparated X) (h : Pt)
    (hc : 4 ≤ (hubEligiblePairs X h (4/3)).card)
    (hc' : 2 ≤ (hubEligiblePairs X h (5/4)).card) : paperBMarkPrice ≤ commonContactIncome X h := by
  classical
  let E := hubEligiblePairs X h (4/3)
  let S := hubEligiblePairs X h (5/4)
  have hSE : S ⊆ E := hubEligiblePairs_mono X h (5/4) (4/3) (by norm_num)
  have hfil : E.filter (fun p => p ∈ S) = S := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun hp => hp.2,fun hp => ⟨hSE hp,hp⟩⟩
  have hmark : (∑ p ∈ E, if p ∈ S then (51/8000 : ℝ) else 0) = (51/8000)*(S.card : ℝ) := by
    rw [← Finset.sum_filter,hfil,Finset.sum_const,nsmul_eq_mul]
    ring
  have L := Finset.sum_le_sum (s := E)
    (f := fun p => (69/8000 : ℝ)+(if p ∈ S then 51/8000 else 0))
    (g := fun p => commonContactCredit X h p.1 p.2) (fun p hp => by
      obtain ⟨hpx,hs,hsv,hh⟩ := Finset.mem_filter.mp hp
      have hz : p.2 ∈ nearNoncontacts X p.1 := Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp hpx).2,hs,by nlinarith [norm_nonneg (p.2-p.1)]⟩
      change (69/8000 : ℝ)+(if p∈S then 51/8000 else 0)≤commonContactCredit X h p.1 p.2
      by_cases hps : p ∈ S
      · rw [if_pos hps]
        have H := actual_hub_credit_strong_floor X hX h p.1 p.2 hz hh (Finset.mem_filter.mp hps).2.2.1
        linarith
      · rw [if_neg hps,add_zero]
        exact actual_hub_credit_ordinary_floor X hX h p.1 p.2 hz hh hsv)
  rw [Finset.sum_add_distrib,hmark,Finset.sum_const,nsmul_eq_mul] at L
  have H := hubEligiblePairs_income X h (4/3) (by norm_num)
  have hcR : (4 : ℝ) ≤ E.card := by exact_mod_cast hc
  have hcR' : (2 : ℝ) ≤ S.card := by exact_mod_cast hc'
  unfold paperBMarkPrice
  change (443915125/10^10 : ℝ) ≤ _
  change _ ≤ ∑ p ∈ E, commonContactCredit X h p.1 p.2 at L
  change (∑ p ∈ E, commonContactCredit X h p.1 p.2) ≤ _ at H
  nlinarith

/-- Finite actual geometric alternatives sufficient for the FULL numeric
marked price. The theorem does not claim every marked hub meets an alternative. -/
def HubCreditGeometry (X : Finset Pt) (h : Pt) : Prop :=
  (∃ x ∈ X, ∃ z ∈ nearNoncontacts X x, h ∈ pairCommonHubs X x z ∧ ‖z-x‖^2 ≤ 32/27) ∨
  (4 ≤ (hubEligiblePairs X h (4/3)).card ∧ 2 ≤ (hubEligiblePairs X h (5/4)).card) ∨
  6 ≤ (hubEligiblePairs X h (4/3)).card

theorem actual_hub_income_of_geometry (X : Finset Pt) (hX : UnitSeparated X) (h : Pt)
    (hg : HubCreditGeometry X h) : paperBMarkPrice ≤ commonContactIncome X h := by
  rcases hg with ⟨x,hx,z,hz,hh,hs⟩ | ⟨hc,hc'⟩ | hc
  · exact actual_hub_funded_by_short_pair X hX h x z hx hz hh hs
  · exact actual_hub_income_two_pairs X hX h hc hc'
  · exact actual_hub_income_three_pairs X hX h hc

theorem pstar_of_local_prices_and_hub_geometry (X : Finset Pt) (hX : UnitSeparated X)
    (M : Finset Pt) (hM : M ⊆ X) (B : ℝ)
    (hlocal : ∀ x ∈ X, actualContactArea X x ≤
      B*(12-(contactDeg X x : ℝ))+(if x ∈ M then paperBMarkPrice else 0))
    (hgeometry : ∀ h ∈ M, HubCreditGeometry X h) : actualOutsideArea X ≤ 2*B*deficit X := by
  exact pstar_of_local_prices_and_commonContactIncome X hX M hM B paperBMarkPrice hlocal
    (fun h hh => actual_hub_income_of_geometry X hX h (hgeometry h hh))
#print axioms actual_hub_income_three_pairs
#print axioms actual_hub_income_two_pairs
#print axioms actual_hub_income_of_geometry
end Erdos1084.Chain3D.PaperB
