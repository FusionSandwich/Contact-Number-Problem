import PaperBCompletion.ActualDartSidesWrap

/-! A genuine complementary region constructed for EVERY actual cyclic sector,
including the wrapping and one-ray cases. This does not yet transport sides
along an edge or assert global successor invariance. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

def dartNextAngleIndex {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩

theorem dartNextAngleIndex_eq_finRotate {n : ℕ} (i : Fin n) : dartNextAngleIndex i=finRotate n i := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    by_cases hi : i.val<n
    · have hn : i.val+1<n+1 := Nat.succ_lt_succ hi
      rw [dartNextAngleIndex,dif_pos hn]
      exact (finRotate_of_lt hi).symm
    · have he : i.val=n := Nat.eq_of_le_of_lt_succ (le_of_not_gt hi) i.isLt
      have he' : i=Fin.last n := Fin.ext he
      subst i
      simp [dartNextAngleIndex,finRotate_last]

def dartCyclicSectorEnd {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : ℝ :=
  if i.val+1<(orientedIncidentAngleSet u).card then dartAngleIndexValue u (dartNextAngleIndex i)
  else dartAngleIndexValue u (dartNextAngleIndex i)+2*Real.pi

abbrev DartCyclicSectorParameters {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) := DartSectorParameters (dartAngleIndexValue u i) (dartCyclicSectorEnd u i)

theorem dartCyclicSectorEnd_gt {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : dartAngleIndexValue u i<dartCyclicSectorEnd u i := by
  by_cases h : i.val+1<(orientedIncidentAngleSet u).card
  · rw [dartCyclicSectorEnd,if_pos h]
    apply dartAngleIndexValue_strictMono u
    change i.val<(dartNextAngleIndex i).val
    simp only [dartNextAngleIndex,dif_pos h]
    exact Nat.lt_succ_self _
  · rw [dartCyclicSectorEnd,if_neg h]
    have h1 := (dartAngleIndexValue_principal u i).2
    have h2 := (dartAngleIndexValue_principal u (dartNextAngleIndex i)).1
    linarith

theorem actualDart_cyclic_sector_in_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u)
    (s : DartCyclicSectorParameters u i) :
    dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplement X o := by
  by_cases h : i.val+1<(orientedIncidentAngleSet u).card
  · have he : dartCyclicSectorEnd u i=dartAngleIndexValue u (dartNextAngleIndex i) := if_pos h
    have hs : (s.2:ℝ)∈Ioo (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)) :=
      he ▸ s.2.property
    let t : DartSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)) :=
      ⟨s.1,⟨(s.2:ℝ),hs⟩⟩
    have hij : (dartNextAngleIndex i).val=i.val+1 := by simp only [dartNextAngleIndex,dif_pos h]
    exact actualDart_nonwrapping_sector_in_complement hX u i (dartNextAngleIndex i) hij t
  · have he : dartCyclicSectorEnd u i=dartAngleIndexValue u (dartNextAngleIndex i)+2*Real.pi := if_neg h
    have hs : (s.2:ℝ)∈Ioo (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)+2*Real.pi) :=
      he ▸ s.2.property
    let t : DartSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)+2*Real.pi) :=
      ⟨s.1,⟨(s.2:ℝ),hs⟩⟩
    have hi : (dartNextAngleIndex i).val=0 := by simp only [dartNextAngleIndex,dif_neg h]
    have hj : i.val+1=(orientedIncidentAngleSet u).card :=
      le_antisymm (Nat.succ_le_of_lt i.isLt) (le_of_not_gt h)
    exact actualDart_wrapping_sector_in_complement hX u (dartNextAngleIndex i) i hi hj t

def dartCyclicSectorCenter {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : DartCyclicSectorParameters u i :=
  ⟨⟨1/4,by norm_num⟩,⟨(dartAngleIndexValue u i+dartCyclicSectorEnd u i)/2,by
    have H := dartCyclicSectorEnd_gt u i
    constructor <;> linarith⟩⟩

def actualCyclicSectorRegion {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (i : DartAngleIndex u) : ActualComplementaryFace X o :=
  ⟨actualComplementaryRegion X o
    (dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ (dartCyclicSectorCenter u i)),
    ⟨_,actualDart_cyclic_sector_in_complement hX u i (dartCyclicSectorCenter u i),rfl⟩⟩

theorem actualCyclicSectorRegion_contains {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (i : DartAngleIndex u) (s : DartCyclicSectorParameters u i) :
    dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈(actualCyclicSectorRegion hX u i).val := by
  have H := dartSectorPoint_range_isPreconnected (contactStarRay u) (contactStarRay_norm u)
    (dartAngleIndexValue u i) (dartCyclicSectorEnd u i)
  apply H.subset_connectedComponentIn (Set.mem_range_self (dartCyclicSectorCenter u i)) ?_ (Set.mem_range_self s)
  rintro p ⟨r,rfl⟩
  exact actualDart_cyclic_sector_in_complement hX u i r

/-- The actual local right-hand sector at the terminal vertex. Transport along
the entire original edge, and successor invariance, are further theorems. -/
def actualDartTerminalRightSectorRegion {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : ActualComplementaryFace X o :=
  actualCyclicSectorRegion hX d.snd (actualNeighborIndexEquiv hX d.snd ⟨d.fst,(contactShortGraph X o).adj_symm d.adj⟩)

#print axioms actualDart_cyclic_sector_in_complement
#print axioms actualCyclicSectorRegion_contains
#print axioms actualDartTerminalRightSectorRegion
end
end Erdos1084.PaperBCompletion
