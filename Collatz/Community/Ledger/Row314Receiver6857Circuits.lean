import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857Circuits
open ThreeHeightSixGateCertificates (Form value)
open Row314Receiver6857PrimitiveTest (gate0 helper1 helper2 helper3)
open AffineHelperChain (Chain Hop)
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
def rebase (f : Form) (r e : ℕ) : Form :=
  ⟨f.constant+f.slope*r,f.slope*2^e⟩

theorem value_rebase (f : Form) (r e j : ℕ) :
    value (rebase f r e) j=value f (r+2^e*j) := by
  unfold rebase value
  dsimp only
  ring

structure Section where
  r : ℕ
  e : ℕ
  path : Chain

def firstSection : Section := ⟨0,5,⟨rebase gate0 0 5,39,[⟨rebase helper2 0 5,true,33,33⟩, ⟨rebase helper1 0 5,false,33,33⟩],39⟩⟩

def sections : List Section := firstSection :: [
  ⟨8,6,⟨rebase gate0 8 6,40,[⟨rebase helper2 8 6,true,34,34⟩, ⟨rebase helper1 8 6,false,34,34⟩],40⟩⟩,
  ⟨152,8,⟨rebase gate0 152 8,42,[⟨rebase helper2 152 8,true,36,36⟩, ⟨rebase helper1 152 8,false,36,36⟩],42⟩⟩,
  ⟨120,7,⟨rebase gate0 120 7,41,[⟨rebase helper2 120 7,true,35,35⟩, ⟨rebase helper1 120 7,false,35,35⟩],41⟩⟩,
  ⟨4,4,⟨rebase gate0 4 4,38,[⟨rebase helper2 4 4,true,32,32⟩, ⟨rebase helper1 4 4,false,32,32⟩],38⟩⟩,
  ⟨252,8,⟨rebase gate0 252 8,42,[⟨rebase helper1 252 8,false,36,36⟩],42⟩⟩,
  ⟨2,3,⟨rebase gate0 2 3,37,[⟨rebase helper2 2 3,true,31,31⟩, ⟨rebase helper1 2 3,false,31,31⟩],37⟩⟩,
  ⟨38,6,⟨rebase gate0 38 6,40,[⟨rebase helper1 38 6,false,34,34⟩],40⟩⟩,
  ⟨22,7,⟨rebase gate0 22 7,41,[⟨rebase helper1 22 7,false,35,35⟩],41⟩⟩,
  ⟨182,8,⟨rebase gate0 182 8,42,[⟨rebase helper1 182 8,false,36,36⟩],42⟩⟩,
  ⟨30,5,⟨rebase gate0 30 5,39,[⟨rebase helper1 30 5,false,33,33⟩],39⟩⟩,
  ⟨129,8,⟨rebase gate0 129 8,42,[⟨rebase helper2 129 8,true,36,36⟩, ⟨rebase helper1 129 8,false,36,36⟩],42⟩⟩,
  ⟨81,7,⟨rebase gate0 81 7,41,[⟨rebase helper3 81 7,false,37,37⟩, ⟨rebase helper2 81 7,true,35,35⟩, ⟨rebase helper1 81 7,false,35,35⟩],41⟩⟩,
  ⟨177,8,⟨rebase gate0 177 8,42,[⟨rebase helper3 177 8,false,38,38⟩, ⟨rebase helper2 177 8,true,36,36⟩, ⟨rebase helper1 177 8,false,36,36⟩],42⟩⟩,
  ⟨5,3,⟨rebase gate0 5 3,37,[⟨rebase helper1 5 3,false,31,31⟩],37⟩⟩,
  ⟨3,2,⟨rebase gate0 3 2,36,[⟨rebase helper2 3 2,true,30,30⟩, ⟨rebase helper1 3 2,false,30,30⟩],36⟩⟩]

def test (s : Section) : Bool :=
  decide (s.path.caller = rebase gate0 s.r s.e) && decide s.path.Valid &&
    decide s.path.Small && s.path.hops.all fun g =>
    [helper1,helper2,helper3].any fun f => decide (g.form = rebase f s.r s.e)

theorem catalogue : sections.all test=true := by decide +kernel

theorem facts {s : Section} (mem : s∈sections) :
    s.path.caller = rebase gate0 s.r s.e ∧ s.path.Valid ∧ s.path.Small ∧
    ∀g∈s.path.hops, ∃ f∈[helper1,helper2,helper3], g.form=rebase f s.r s.e := by
  have h := List.all_eq_true.mp catalogue _ mem
  simp only [test,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def Granted (t : ℕ) : Prop :=
  ∃s∈sections, ∃j, t=s.r+2^s.e*j

theorem first (j : ℕ) : Granted (32*j) := by
  refine ⟨firstSection, List.mem_cons_self, j, ?_⟩
  exact (Nat.zero_add (32*j)).symm
#print axioms catalogue
#print axioms facts
#print axioms first
end CollatzConjecture.Row314Receiver6857Circuits
