import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod

/-! The two small graph obstructions used by the six-ray overlap bound. -/
namespace Erdos1084.PaperBUniform
open Finset

inductive SixOverlapWitness
  | clique (a b c d : Fin 6)
  | wheel (hub a b c d : Fin 6)
  deriving DecidableEq

def sixCapEdge (a b : Fin 6) : Fin 6 × Fin 6 := (min a b,max a b)

def sixCapAllEdges : Finset (Fin 6 × Fin 6) := univ.filter fun e => e.1<e.2

def SixOverlapWitness.edges : SixOverlapWitness → Finset (Fin 6 × Fin 6)
  | .clique a b c d => {sixCapEdge a b,sixCapEdge a c,sixCapEdge a d,
      sixCapEdge b c,sixCapEdge b d,sixCapEdge c d}
  | .wheel h a b c d => {sixCapEdge h a,sixCapEdge h b,sixCapEdge h c,sixCapEdge h d,
      sixCapEdge a b,sixCapEdge b c,sixCapEdge c d,sixCapEdge d a}

def SixOverlapWitness.valid : SixOverlapWitness → Prop
  | .clique a b c d =>
    ({a,b,c,d} : Finset (Fin 6)).card=4
  | .wheel h a b c d =>
    ({h,a,b,c,d} : Finset (Fin 6)).card=5

instance (w : SixOverlapWitness) : Decidable w.valid := by
  cases w <;> unfold SixOverlapWitness.valid <;> infer_instance

end Erdos1084.PaperBUniform
