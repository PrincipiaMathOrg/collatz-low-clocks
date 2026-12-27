import Collatz.Ledger.PowerResidueDescent
import Collatz.Ledger.PowerResidueThree
import Collatz.Ledger.PowerResidueFour
import Collatz.Ledger.PowerOddBoundary

/-!
# A finite comparison prefix with a linear interval

The checker proofs for 27 and 81 enter through the same interface.
At both depths the prefix consists of actual valid Q comparisons.
The two visits may occur at different times.
-/
namespace CollatzConjecture.PowerResidueBoundary
open PowerPairTransfer (Inv)
open PowerOddPrefix (Deal Before fee)
open PowerOddBoundary (Rest)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Valid)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 6000000
set_option maxRecDepth 68000

def Depth (s : ℕ) := s=3 ∨ s=4
def K (s : ℕ) := 2*10000000*fee s
def buyer (s v : ℕ) := 1+4*(3^(s-1)*v)
def Visit (s v x : ℕ) :=
  ∃ j, 0 < shortcutStep^[j] x ∧ K s*shortcutStep^[j] x < v
def Pair (s v x y : ℕ) := Visit s v x ∧ Visit s v y
def Need (s v : ℕ) :=
  Rest s v ∧ ¬Pair s v (1+3^s*v) (1+3^s*(2*v))

variable {P : ℕ → Prop} {s v V x y d : ℕ}

theorem Depth.pos (h : Depth s) : 1 ≤ s := by unfold Depth at h;omega

theorem valid (h : Depth s) (v : ℕ) : Valid (buyer s v) := by
  rcases h with rfl|rfl <;> unfold Valid buyer <;> norm_num <;> omega

theorem as_Q (h : Depth s) (i : Inv P) (v : ℕ) :
    Q P (buyer s v) ↔ Deal P s v := by
  let u:=3^(s-1)*v
  have e : 3^s*v=3*u := by
    unfold u
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel h.pos]
  have l:=PowerRayUniversal.two i u
  have r:=PowerRayUniversal.two i (2*u)
  have b:=PowerSixTriple.lift i (by omega : 0<1+4*u)
  have c:=PowerSixTriple.hit i (x:=3*(1+4*u)) (by omega)
  rw [show 2*(1+4*u)-1=1+4*(2*u) by omega] at b
  have j:=(b.trans c).symm.trans r
  rw [show 3*(3*(1+4*u))=9*(1+4*u) by omega] at j
  unfold Q Deal PowerOddPrefix.F
  rw [mul_left_comm (3^s) 2 v,e,show 2*(3*u)=3*(2*u) by omega]
  exact iff_congr l j

theorem prefix_iff (h : Depth s) (i : Inv P) :
    Before P s V ↔ ∀ v, v<V → Q P (buyer s v) :=
  ⟨fun b v l => (as_Q h i v).mpr (b v l),fun b v l => (as_Q h i v).mp (b v l)⟩

theorem interval (h : Depth s) (i : Inv P) (l : Before P s v)
    (p : 0<x) (b : K s*x<v) : P x ↔ P 1 := by
  rcases h with rfl|rfl
  · exact PowerResidueDescent.interval PowerResidueThree.verified i (by decide) l p b
  exact PowerResidueDescent.interval PowerResidueFour.verified i (by decide) l p b

theorem visit (h : Depth s) (i : Inv P) (l : Before P s v)
    (b : Visit s v x) : P x ↔ P 1 := by
  obtain ⟨j,p,e⟩:=b
  exact (iterate i j x).trans (interval h i l p e)

theorem pair (h : Depth s) (i : Inv P) (l : Before P s v)
    (b : Pair s v x y) : P x ↔ P y :=
  (visit h i l b.1).trans (visit h i l b.2).symm

theorem no_pair (h : Depth s) (i : Inv P) (l : Before P s v)
    (b : ¬Q P d) : ¬Pair s v d (9*d-1) := fun g => b (pair h i l g)

theorem cut (h : Depth s) (i : Inv P) (l : Before P s v)
    (b : ¬Deal P s v) : Need s v :=
  ⟨Classical.byContradiction fun r => b (PowerOddBoundary.covered i h.pos l r),
    fun g => b (pair (P:=P) h i l g)⟩

theorem open_steps_iff (h : Depth s) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ P : ℕ → Prop, Inv P → ∀ v, Need s v → Before P s v → Q P (buyer s v) := by
  rw [PowerOddBoundary.open_steps_iff h.pos]
  constructor
  · exact fun g P i v n l => (as_Q h i v).mpr (g P i v n.1 l)
  intro g P i v _ l
  by_contra b
  exact b ((as_Q h i v).mp (g P i v (cut h i l b) l))

#print axioms valid
#print axioms as_Q
#print axioms prefix_iff
#print axioms interval
#print axioms visit
#print axioms pair
#print axioms no_pair
#print axioms cut
#print axioms open_steps_iff
end CollatzConjecture.PowerResidueBoundary
