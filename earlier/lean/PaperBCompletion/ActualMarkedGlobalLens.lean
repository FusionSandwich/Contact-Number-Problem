import PaperBCompletion.ActualMarkedHexagonHub
import PaperBCompletion.ActualTraceSubdivisionOriginalEdges
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A single actual triangular hub's five distinct ORIGINAL unordered rim
edges enter the FULL global lens sum once. All other original edges retain
their own nonnegative deficits. No global saving or favourable budget is
supplied. Physical r^2 is absent: this packet is angular R-free geometry. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

/-- The already qualified canonical original-edge cover supplies the edge
of any genuine original dart, with no new geometric choice or relabelling. -/
def actualMarkedOriginalEdge (d : ActualStarDart X o) : ActualSubdivisionOriginalEdge X o :=
  Classical.choose (actualSubdivisionOriginalDart_covers d)

theorem actualMarkedOriginalEdge_spec (d : ActualStarDart X o) :
    ((actualSubdivisionOriginalDart (actualMarkedOriginalEdge d)).fst=d.fst ∧
      (actualSubdivisionOriginalDart (actualMarkedOriginalEdge d)).snd=d.snd) ∨
    ((actualSubdivisionOriginalDart (actualMarkedOriginalEdge d)).fst=d.snd ∧
      (actualSubdivisionOriginalDart (actualMarkedOriginalEdge d)).snd=d.fst) :=
  Classical.choose_spec (actualSubdivisionOriginalDart_covers d)

theorem actualMarkedOriginalEdge_eq_imp (d e : ActualStarDart X o)
    (h : actualMarkedOriginalEdge d=actualMarkedOriginalEdge e) :
    (d.fst=e.fst ∧ d.snd=e.snd) ∨ (d.fst=e.snd ∧ d.snd=e.fst) := by
  have Hd := actualMarkedOriginalEdge_spec d
  have He := actualMarkedOriginalEdge_spec e
  rw [h] at Hd
  rcases Hd with Hd|Hd <;> rcases He with He|He
  · exact Or.inl ⟨Hd.1.symm.trans He.1,Hd.2.symm.trans He.2⟩
  · exact Or.inr ⟨Hd.1.symm.trans He.1,Hd.2.symm.trans He.2⟩
  · exact Or.inr ⟨Hd.2.symm.trans He.2,Hd.1.symm.trans He.1⟩
  · exact Or.inl ⟨Hd.2.symm.trans He.2,Hd.1.symm.trans He.1⟩

def actualMarkedOriginalEdgeLens (e : ActualSubdivisionOriginalEdge X o) : ℝ :=
  lensClosed ⟪contactStarRay (actualSubdivisionOriginalDart e).fst,
    contactStarRay (actualSubdivisionOriginalDart e).snd⟫

theorem actualMarkedOriginalEdge_lens (d : ActualStarDart X o) :
    actualMarkedOriginalEdgeLens (actualMarkedOriginalEdge d)=
      lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫ := by
  rcases actualMarkedOriginalEdge_spec d with H|H
  · simp only [actualMarkedOriginalEdgeLens,H.1,H.2]
  · simp only [actualMarkedOriginalEdgeLens,H.1,H.2]
    exact congrArg lensClosed (real_inner_comm (contactStarRay d.fst) (contactStarRay d.snd))

def actualMarkedRimDart (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u)=5)
    (hrim : ∀i : Fin 5,(contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).val (actualFiveNeighborEquiv hX u hdeg (i+1)).val)
    (i : Fin 5) : ActualStarDart X o :=
  ⟨((actualFiveNeighborEquiv hX u hdeg i).val,
    (actualFiveNeighborEquiv hX u hdeg (i+1)).val),hrim i⟩

def actualMarkedRimOriginalEdge (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u)=5)
    (hrim : ∀i : Fin 5,(contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).val (actualFiveNeighborEquiv hX u hdeg (i+1)).val)
    (i : Fin 5) : ActualSubdivisionOriginalEdge X o :=
  actualMarkedOriginalEdge (actualMarkedRimDart hX u hdeg hrim i)

/-- Literal unoriented edge injectivity, including the closing edge.
The reverse-endpoint alternative cannot identify two edges of a 5-cycle. -/
theorem actualMarkedRimOriginalEdge_injective (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u)=5)
    (hrim : ∀i : Fin 5,(contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).val (actualFiveNeighborEquiv hX u hdeg (i+1)).val) :
    Function.Injective (actualMarkedRimOriginalEdge hX u hdeg hrim) := by
  intro i j hij
  have H := actualMarkedOriginalEdge_eq_imp
    (actualMarkedRimDart hX u hdeg hrim i) (actualMarkedRimDart hX u hdeg hrim j) hij
  have hinj : Function.Injective (fun k : Fin 5=>(actualFiveNeighborEquiv hX u hdeg k).val) := by
    intro k l hkl
    exact (actualFiveNeighborEquiv hX u hdeg).injective (Subtype.ext hkl)
  change ((actualFiveNeighborEquiv hX u hdeg i).val=(actualFiveNeighborEquiv hX u hdeg j).val ∧
      (actualFiveNeighborEquiv hX u hdeg (i+1)).val=(actualFiveNeighborEquiv hX u hdeg (j+1)).val) ∨
    ((actualFiveNeighborEquiv hX u hdeg i).val=(actualFiveNeighborEquiv hX u hdeg (j+1)).val ∧
      (actualFiveNeighborEquiv hX u hdeg (i+1)).val=(actualFiveNeighborEquiv hX u hdeg j).val) at H
  rcases H with H|H
  · exact hinj H.1
  · have H1 : i=j+1 := hinj H.1
    have H2 : i+1=j := hinj H.2
    have H1v := congrArg Fin.val H1
    have H2v := congrArg Fin.val H2
    fin_cases i <;> fin_cases j <;> first | (norm_num [Fin.val_add] at H1v; done) | (norm_num [Fin.val_add] at H2v; done) | (norm_num [Fin.val_add] at H1v H2v ⊢)

theorem actualMarked_wheelLensClosed_eq (b : ℝ) : wheelLensClosed b=lensClosed b := rfl

/-- Global original-edge saving from ONE actual hub. Five original rim
edges are injected into all original short edges; every other deficit is
nonnegative, so the simultaneous local saving is deducted exactly once. -/
theorem actual_triangular_hub_global_lens_saving (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u)
    (htri : ActualTriangularHubSectors hX u) :
    (∑p∈actualRShortPairs X o,lensClosed
      ⟪contactStarRay (actualRCapEnumeration X o p.1),contactStarRay (actualRCapEnumeration X o p.2)⟫)≤
      ((actualRShortPairs X o).card:ℝ)*lensClosed (1/2)-
        (lensClosed (1/2)-lensClosed (11/27)) := by
  let hdeg := actual_triangular_hub_degree hX u v0 htri
  let hrim := actual_triangular_hub_sorted_rim hX u v0 htri
  let rim := actualMarkedRimOriginalEdge hX u hdeg hrim
  let deficit : ActualSubdivisionOriginalEdge X o→ℝ :=
    fun e=>lensClosed (1/2)-actualMarkedOriginalEdgeLens e
  have hnonneg (e : ActualSubdivisionOriginalEdge X o) : 0≤deficit e := by
    have hadj := (actualSubdivisionOriginalDart e).adj
    exact sub_nonneg.mpr (lensClosed_le_contact _ hadj.2.le
      (contactStarRay_inner_le_half hX _ _ hadj.1))
  have Hloss := actual_triangular_hub_measured_lens_loss hX u v0 htri
  dsimp only at Hloss
  simp_rw [actualMarked_wheelLensClosed_eq] at Hloss
  have Hterm (i : Fin 5) : deficit (rim i)=lensClosed (1/2)-solidAngle.real
      (unitLens (contactStarRay (actualFiveNeighborEquiv hX u hdeg i).val)
        (contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).val) (Real.sqrt (2/3))) := by
    change lensClosed (1/2)-actualMarkedOriginalEdgeLens
      (actualMarkedOriginalEdge (actualMarkedRimDart hX u hdeg hrim i))=_
    rw [actualMarkedOriginalEdge_lens]
    have Hmeasure := actual_pair_lens_real_area
      (contactStarRay (actualFiveNeighborEquiv hX u hdeg i).val)
      (contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).val)
      (contactStarRay_norm _) (contactStarRay_norm _) (hrim i).2.le
      (contactStarRay_inner_le_half hX _ _ (hrim i).1)
    exact congrArg (fun z : ℝ=>lensClosed (1/2)-z) Hmeasure.symm
  have Hlocal : lensClosed (1/2)-lensClosed (11/27)≤∑i : Fin 5,deficit (rim i) := by
    simpa only [Hterm] using Hloss
  have Hinj : Function.Injective rim := actualMarkedRimOriginalEdge_injective hX u hdeg hrim
  have Himage : (∑e∈(Finset.univ : Finset (Fin 5)).image rim,deficit e)=
      ∑i : Fin 5,deficit (rim i) :=
    Finset.sum_image (fun i _ j _ hij=>Hinj hij)
  have Hle : (∑e∈(Finset.univ : Finset (Fin 5)).image rim,deficit e)≤
      ∑e : ActualSubdivisionOriginalEdge X o,deficit e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _=>hnonneg e)
  have Htotal := Hlocal.trans (Himage.symm.le.trans Hle)
  change lensClosed (1/2)-lensClosed (11/27)≤
    ∑e : ActualSubdivisionOriginalEdge X o,
      (lensClosed (1/2)-actualMarkedOriginalEdgeLens e) at Htotal
  rw [Finset.sum_sub_distrib] at Htotal
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe] at Htotal
  have Hsum : (∑e : ActualSubdivisionOriginalEdge X o,actualMarkedOriginalEdgeLens e)=
      ∑p∈actualRShortPairs X o,lensClosed
        ⟪contactStarRay (actualRCapEnumeration X o p.1),contactStarRay (actualRCapEnumeration X o p.2)⟫ := by
    change (∑e : ↥(actualRShortPairs X o),lensClosed
      ⟪contactStarRay (actualRCapEnumeration X o e.val.1),contactStarRay (actualRCapEnumeration X o e.val.2)⟫)=_
    exact Finset.sum_coe_sort (actualRShortPairs X o)
      (fun p => lensClosed ⟪contactStarRay (actualRCapEnumeration X o p.1),
        contactStarRay (actualRCapEnumeration X o p.2)⟫)
  rw [Hsum] at Htotal
  linarith only [Htotal]

/-- The marked seven-contact [6] global angular R-free bound. There are
exactly twelve original edges. One simultaneous saving changes 12 L0 to
11 L0 + L(11/27); no original edge or repeated facial side is omitted. -/
theorem actual_marked_hexagon_global_Rfree_upper (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hseven : Fintype.card (ContactStarVertex X o)=7)
    (hshape : actualNontriangularLengths (o:=o) hX=[6]) :
    solidAngle.real (actualRFree X o)≤4*Real.pi-
      7*(2*Real.pi*(1-Real.sqrt (2/3)))+11*lensClosed (1/2)+lensClosed (11/27) := by
  obtain ⟨u,v0,htri⟩ := actual_marked_hexagon_has_triangular_hub hX hconn hseven hshape
  have Hsave := actual_triangular_hub_global_lens_saving hX u v0 htri
  have HE := actual_marked_hexagon_edge_count hX hconn hseven hshape
  rw [actual_R_short_pairs_card,HE] at Hsave
  have Hdegree : contactDeg X o=7 := (contactStarVertex_card X o).symm.trans hseven
  rw [actual_R_free_short_edge_identity hX,Hdegree]
  norm_num only [Nat.cast_ofNat] at Hsave ⊢
  linarith only [Hsave]

#print axioms actualMarkedOriginalEdge_spec
#print axioms actualMarkedRimOriginalEdge_injective
#print axioms actualMarked_wheelLensClosed_eq
#print axioms actual_triangular_hub_global_lens_saving
#print axioms actual_marked_hexagon_global_Rfree_upper
end
end Erdos1084.PaperBCompletion
