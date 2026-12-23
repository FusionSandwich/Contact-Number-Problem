import Mathlib.Algebra.BigOperators.Field
import PaperBCompletion.ActualFourDartCornerBank
import PaperBCompletion.ActualThreeDartTriangleOrbit
import PaperBCompletion.WheelLensLossParameters
import PaperBCompletion.CornerAccounting

/-! Actual incoming triangle-corner payments and the exact five-corner
reserve. The reserve proof reuses the large-coordinate/concave-chord
argument of WheelLensLossFan.wheelLossCurve_simultaneous. There is no
supplied exact truncation. Payment-domain premises for actual occurrences
are derived from the proved acute original triangle-sector registration. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualDenseTriangleCornerPayment (hX : UnitSeparated X) (d : ActualStarDart X o) : ℝ :=
  cornerPayment (max (fourDartIncomingGap hX d-triangleThreshold) 0)

theorem actualDenseTriangle_eta_domain : wheelLossEta∈cornerPaymentDomain := by
  have ha : Real.arccos (1/9:ℝ)<Real.pi/2 := by
    rw [←Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hm : wheelLossMax<Real.pi/2-triangleThreshold := by
    dsimp only [wheelLossMax]
    linarith only [ha]
  exact ⟨wheelLossEta_pos.le,(wheelLossEta_lt_max.trans hm).le⟩

theorem actualDenseTriangle_eta_payment_formula :
    cornerPayment wheelLossEta=2*Real.arctan (14*Real.sqrt 2/65)-triangleBaseArea := by
  have hsin : Real.sin triangleThreshold=2*Real.sqrt 2/3 := by
    have hs := Real.sin_sq_add_cos_sq triangleThreshold
    rw [triangleThreshold_cos] at hs
    have hs0 : 0≤Real.sin triangleThreshold := Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg _) (by linarith [triangleThreshold_bounds.2,Real.pi_pos])
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hr0 := Real.sqrt_nonneg (2:ℝ)
    nlinarith only [hs,hs0,hr,hr0]
  have he : triangleThreshold+wheelLossEta=2*Real.pi-4*triangleThreshold := by
    unfold wheelLossEta
    ring
  have hc : Real.cos (triangleThreshold+wheelLossEta)=(17/81:ℝ) := by
    rw [he,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,wheel_cos_four_threshold]
    ring
  have hs : Real.sin (triangleThreshold+wheelLossEta)=(56/81:ℝ)*Real.sqrt 2 := by
    rw [he,Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi,wheel_sin_four_threshold,hsin]
    ring
  have hratio : ((56/81:ℝ)*Real.sqrt 2)/(3+17/81)=14*Real.sqrt 2/65 := by
    norm_num <;> ring
  unfold cornerPayment isoCornerArea
  rw [hc,hs,hratio]

theorem actualDenseTriangle_payment_domain (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (d : ActualStarDart X o) (hlen : actualDartOrbitLength hX (actualDartOrbitClass hX d)=3) :
    max (fourDartIncomingGap hX d-triangleThreshold) 0∈cornerPaymentDomain := by
  have H := actual_length_three_orbit_occurrence_acute hX hconn hfour _ hlen ⟨d,rfl⟩
  change Real.pi/3<fourDartIncomingGap hX d ∧ fourDartIncomingGap hX d<Real.pi/2 at H
  change 0≤max (fourDartIncomingGap hX d-triangleThreshold) 0 ∧
    max (fourDartIncomingGap hX d-triangleThreshold) 0≤Real.pi/2-triangleThreshold
  exact ⟨le_max_right _ _,max_le (sub_le_sub_right H.2.le _)
    (sub_nonneg.mpr triangleThreshold_bounds.2.le)⟩

theorem actualDenseTriangle_payment_nonneg (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (d : ActualStarDart X o) (hlen : actualDartOrbitLength hX (actualDartOrbitClass hX d)=3) :
    0≤actualDenseTriangleCornerPayment hX d :=
  cornerPayment_nonneg _ (actualDenseTriangle_payment_domain hX hconn hfour d hlen)

theorem actualDenseTriangle_payment_simultaneous {A : Type*} (s : Finset A) (q : A→ℝ)
    (hq : ∀i∈s,q i∈cornerPaymentDomain) (hbudget : wheelLossEta≤∑i∈s,q i) :
    cornerPayment wheelLossEta≤∑i∈s,cornerPayment (q i) := by
  have heta := actualDenseTriangle_eta_domain
  by_cases hex : ∃i∈s,wheelLossEta≤q i
  · obtain ⟨i,hi,hqi⟩ := hex
    exact (cornerPayment_monotone heta (hq i hi) hqi).trans
      (Finset.single_le_sum (fun j hj=>cornerPayment_nonneg _ (hq j hj)) hi)
  · have hqeta : ∀i∈s,q i∈Icc 0 wheelLossEta := by
      intro i hi
      exact ⟨(hq i hi).1,le_of_lt (lt_of_not_ge (fun H=>hex ⟨i,hi,H⟩))⟩
    have hc : ConcaveOn ℝ (Icc 0 wheelLossEta) cornerPayment := by
      refine ⟨convex_Icc _ _,?_⟩
      intro a ha b hb t u ht hu htu
      exact cornerPayment_concave.2 ⟨ha.1,ha.2.trans heta.2⟩
        ⟨hb.1,hb.2.trans heta.2⟩ ht hu htu
    have Hsum := Finset.sum_le_sum (fun i hi=>
      concave_reserve_chord cornerPayment wheelLossEta (q i) wheelLossEta_pos hc
        cornerPayment_zero (hqeta i hi))
    have hn := cornerPayment_nonneg _ heta
    have hr : 1≤(∑i∈s,q i)/wheelLossEta := (le_div_iff₀ wheelLossEta_pos).2 (by simpa using hbudget)
    calc
      cornerPayment wheelLossEta≤((∑i∈s,q i)/wheelLossEta)*cornerPayment wheelLossEta := by
        nlinarith only [hr,hn]
      _=∑i∈s,(q i/wheelLossEta)*cornerPayment wheelLossEta := by
        rw [Finset.sum_div,Finset.sum_mul]
      _≤∑i∈s,cornerPayment (q i) := Hsum

theorem actualDenseTriangle_incoming_snd (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : (fourDartIncomingEquiv hX ⟨u,i⟩).snd=u := rfl

/-- Exact actual incoming-fibre sum, transported through the EXISTING generic
incoming equivalence. This does not reconstruct an angle order or dart map. -/
theorem actualDenseTriangle_sum_incoming_fibre (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (f : ActualStarDart X o→ℝ) :
    (∑d∈(Finset.univ : Finset (ActualStarDart X o)).filter (fun d=>d.snd=u),f d)=
      ∑i : DartAngleIndex u,f (fourDartIncomingEquiv hX ⟨u,i⟩) := by
  have Hsigma := (fourDartIncomingEquiv hX).sum_comp (fun d=>if d.snd=u then f d else 0)
  have H : (∑v : ContactStarVertex X o,∑i : DartAngleIndex v,
      if (fourDartIncomingEquiv hX ⟨v,i⟩).snd=u then f (fourDartIncomingEquiv hX ⟨v,i⟩) else 0)=
      ∑d : ActualStarDart X o,if d.snd=u then f d else 0 := by
    calc
      _=∑s : (Σv : ContactStarVertex X o,DartAngleIndex v),
          if (fourDartIncomingEquiv hX s).snd=u then f (fourDartIncomingEquiv hX s) else 0 := by
        simpa only [Finset.univ_sigma_univ] using
          (Finset.sum_sigma' (Finset.univ : Finset (ContactStarVertex X o))
            (fun v=>(Finset.univ : Finset (DartAngleIndex v)))
            (fun v i=>if (fourDartIncomingEquiv hX ⟨v,i⟩).snd=u then
              f (fourDartIncomingEquiv hX ⟨v,i⟩) else 0))
      _=_ := Hsigma
  have HL : (∑v : ContactStarVertex X o,∑i : DartAngleIndex v,
      if (fourDartIncomingEquiv hX ⟨v,i⟩).snd=u then f (fourDartIncomingEquiv hX ⟨v,i⟩) else 0)=
      ∑i : DartAngleIndex u,f (fourDartIncomingEquiv hX ⟨u,i⟩) := by
    simp_rw [actualDenseTriangle_incoming_snd]
    calc
      _=∑v : ContactStarVertex X o,if v=u then
        (∑i : DartAngleIndex v,f (fourDartIncomingEquiv hX ⟨v,i⟩)) else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v=u
        · simp [hv]
        · simp [hv]
      _=_ := by simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [HL] at H
  rw [Finset.sum_filter]
  exact H.symm

#print axioms actualDenseTriangle_eta_domain
#print axioms actualDenseTriangle_eta_payment_formula
#print axioms actualDenseTriangle_payment_domain
#print axioms actualDenseTriangle_payment_simultaneous
#print axioms actualDenseTriangle_sum_incoming_fibre
end
end Erdos1084.PaperBCompletion
