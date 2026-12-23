import PaperBCompletion.ActualProperConeSplitLinear

/-! Exact sibling intersections in a bilateral proper cone split.
These are equalities of actual cones, including their boundary rays and zero.
They are not an assumption that the resulting drawing is a mesh. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem properSplit_common_face_abx_bxy (a b c : V)
    (h : LinearIndependent ℝ ![a,b,c]) (k s t : ℝ)
    (hk : 0<k) (hs : 0<s) (ht : 0<t) :
    nonnegativeThreeCone a b (k • a+s • c) ∩
      nonnegativeThreeCone b (k • a+s • c) (k • b+t • c)=
        nonnegativeThreeCone b (k • a+s • c) 0 := by
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,⟨D,E,F,hD,hE,hF,hq⟩⟩
    have he : (A+C*k) • a+B • b+(C*s) • c=
        (E*k) • a+(D+F*k) • b+(E*s+F*t) • c := by
      calc
        _=p := by rw [hp]; module
        _=_ := by rw [hq]; module
    obtain ⟨h1,h2,h3⟩ := properSplit_coeff_unique a b c h _ _ _ _ _ _ he
    have hz : A*s+F*(t*k)=0 := by
      nlinarith [congrArg (fun r : ℝ => r*s) h1,
        congrArg (fun r : ℝ => r*k) h3]
    have hAs := mul_nonneg hA hs.le
    have hFt := mul_nonneg hF (mul_pos ht hk).le
    have hA0 : A=0 := (mul_eq_zero.mp (show A*s=0 by linarith)).resolve_right hs.ne'
    refine ⟨B,C,0,hB,hC,le_rfl,?_⟩
    simpa only [hA0,zero_smul,zero_add,zero_smul,add_zero] using hp
  · rintro ⟨B,C,Z,hB,hC,hZ,hp⟩
    have hp' : p=B • b+C • (k • a+s • c) := by simpa using hp
    constructor
    · exact ⟨0,B,C,le_rfl,hB,hC,by simpa using hp'⟩
    · exact ⟨B,C,0,hB,hC,le_rfl,by simpa using hp'⟩

theorem properSplit_common_face_abx_cxy (a b c : V)
    (h : LinearIndependent ℝ ![a,b,c]) (k s t : ℝ)
    (hk : 0<k) (hs : 0<s) (ht : 0<t) :
    nonnegativeThreeCone a b (k • a+s • c) ∩
      nonnegativeThreeCone c (k • a+s • c) (k • b+t • c)=
        nonnegativeThreeCone (k • a+s • c) 0 0 := by
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,⟨D,E,F,hD,hE,hF,hq⟩⟩
    have he : (A+C*k) • a+B • b+(C*s) • c=
        (E*k) • a+(F*k) • b+(D+E*s+F*t) • c := by
      calc
        _=p := by rw [hp]; module
        _=_ := by rw [hq]; module
    obtain ⟨h1,h2,h3⟩ := properSplit_coeff_unique a b c h _ _ _ _ _ _ he
    have hz : A*s+D*k+F*(t*k)=0 := by
      nlinarith [congrArg (fun r : ℝ => r*s) h1,
        congrArg (fun r : ℝ => r*k) h3]
    have hAs := mul_nonneg hA hs.le
    have hDk := mul_nonneg hD hk.le
    have hFt := mul_nonneg hF (mul_pos ht hk).le
    have hA0 : A=0 := (mul_eq_zero.mp (show A*s=0 by linarith)).resolve_right hs.ne'
    have hF0 : F=0 := (mul_eq_zero.mp (show F*(t*k)=0 by linarith)).resolve_right
      (mul_pos ht hk).ne'
    have hB0 : B=0 := by simpa only [hF0,zero_mul] using h2
    exact ⟨C,0,0,hC,le_rfl,le_rfl,by simpa [hA0,hB0] using hp⟩
  · rintro ⟨C,Z,W,hC,hZ,hW,hp⟩
    have hp' : p=C • (k • a+s • c) := by simpa using hp
    exact ⟨⟨0,0,C,le_rfl,le_rfl,hC,by simpa using hp'⟩,
      ⟨0,C,0,le_rfl,hC,le_rfl,by simpa using hp'⟩⟩

theorem properSplit_common_face_bxy_cxy (a b c : V)
    (h : LinearIndependent ℝ ![a,b,c]) (k s t : ℝ)
    (hk : 0<k) (hs : 0<s) (ht : 0<t) :
    nonnegativeThreeCone b (k • a+s • c) (k • b+t • c) ∩
      nonnegativeThreeCone c (k • a+s • c) (k • b+t • c)=
        nonnegativeThreeCone (k • a+s • c) (k • b+t • c) 0 := by
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,⟨D,E,F,hD,hE,hF,hq⟩⟩
    have he : (B*k) • a+(A+C*k) • b+(B*s+C*t) • c=
        (E*k) • a+(F*k) • b+(D+E*s+F*t) • c := by
      calc
        _=p := by rw [hp]; module
        _=_ := by rw [hq]; module
    obtain ⟨h1,h2,h3⟩ := properSplit_coeff_unique a b c h _ _ _ _ _ _ he
    have hBE : B=E := (mul_right_cancel₀ hk.ne' h1)
    rw [hBE] at h3
    have hz : A*t+D*k=0 := by
      nlinarith [congrArg (fun r : ℝ => r*t) h2,
        congrArg (fun r : ℝ => r*k) h3]
    have hAt := mul_nonneg hA ht.le
    have hDk := mul_nonneg hD hk.le
    have hA0 : A=0 := (mul_eq_zero.mp (show A*t=0 by linarith)).resolve_right ht.ne'
    exact ⟨B,C,0,hB,hC,le_rfl,by simpa [hA0] using hp⟩
  · rintro ⟨B,C,Z,hB,hC,hZ,hp⟩
    have hp' : p=B • (k • a+s • c)+C • (k • b+t • c) := by simpa using hp
    exact ⟨⟨0,B,C,le_rfl,hB,hC,by simpa using hp'⟩,
      ⟨0,B,C,le_rfl,hB,hC,by simpa using hp'⟩⟩

theorem properSplit_common_face_zero (a b c : V)
    (h : LinearIndependent ℝ ![a,b,c]) (k s : ℝ) (hk : 0<k) (hs : 0<s) :
    nonnegativeThreeCone a b (k • a+s • c) ∩
      nonnegativeThreeCone c b (k • a+s • c)=
        nonnegativeThreeCone b (k • a+s • c) 0 := by
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,⟨D,E,F,hD,hE,hF,hq⟩⟩
    have he : (A+C*k) • a+B • b+(C*s) • c=
        (F*k) • a+E • b+(D+F*s) • c := by
      calc
        _=p := by rw [hp]; module
        _=_ := by rw [hq]; module
    obtain ⟨h1,h2,h3⟩ := properSplit_coeff_unique a b c h _ _ _ _ _ _ he
    have hz : A*s+D*k=0 := by
      nlinarith [congrArg (fun r : ℝ => r*s) h1,
        congrArg (fun r : ℝ => r*k) h3]
    have hAs := mul_nonneg hA hs.le
    have hDk := mul_nonneg hD hk.le
    have hA0 : A=0 := (mul_eq_zero.mp (show A*s=0 by linarith)).resolve_right hs.ne'
    exact ⟨B,C,0,hB,hC,le_rfl,by simpa [hA0] using hp⟩
  · rintro ⟨B,C,Z,hB,hC,hZ,hp⟩
    have hp' : p=B • b+C • (k • a+s • c) := by simpa using hp
    exact ⟨⟨0,B,C,le_rfl,hB,hC,by simpa using hp'⟩,
      ⟨0,B,C,le_rfl,hB,hC,by simpa using hp'⟩⟩

#print axioms properSplit_common_face_abx_bxy
#print axioms properSplit_common_face_abx_cxy
#print axioms properSplit_common_face_bxy_cxy
#print axioms properSplit_common_face_zero
end Erdos1084.PaperBCompletion
