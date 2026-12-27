import Collatz.Community.Ledger.PairChainIdentification

/-!
# Closed three-pair joint chain

Formalizes §1 of findings note n-669c7c6ca8. The pair states
lower `(0,1)` init `(2,-1)`, donor-sync `(0,2)` init `(7,136)`
and buyer-sync `(1,3)` init `(3,88)` form a closed joint Markov
chain driven by the single fair coin `p0`: lower and donor-sync
are driven by `p0`, buyer-sync by `p1 = p0 xor (M_01 mod 2)`.
Each merge is the pair state `(0,0)`, absorbing; the three merges
form a spanning tree, so all three merging implies all four lifts
equal, hence lower and upper contact.
-/

namespace CollatzConjecture.ThreePairJointChain

open CollatzConjecture.AbstractMDPSoundness
open CollatzConjecture.PairChainIdentification

/-- Joint state: (lower, donor-sync, buyer-sync), each `(e, M)`. -/
abbrev JointState := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

/-- Buyer driver `p1 = p0 xor (M_01 mod 2)`, as a `0/1` coin. -/
def buyerDriver (p0 : ℕ) (M01 : ℤ) : ℕ :=
  if M01 % 2 = 0 then p0 else 1 - p0

theorem buyerDriver_mem {p0 : ℕ} (hp : p0 = 0 ∨ p0 = 1) (M01 : ℤ) :
    buyerDriver p0 M01 = 0 ∨ buyerDriver p0 M01 = 1 := by
  unfold buyerDriver
  split
  · exact hp
  · rcases hp with rfl | rfl <;> simp

/-- One step of a pair state. -/
def stepPair (s : ℤ × ℤ) (p : ℕ) : ℤ × ℤ :=
  (stepE s.1 s.2 p, stepM s.1 s.2 p)

/-- Joint transition, closed in the three pair states and driven
by the single coin `p0`. -/
def stepJoint (s : JointState) (p0 : ℕ) : JointState :=
  (stepPair s.1 p0, stepPair s.2.1 p0,
    stepPair s.2.2 (buyerDriver p0 s.1.2))

/-- Initial joint state. -/
def initial : JointState := ((2, -1), (7, 136), (3, 88))

theorem initial_lower : initial.1 = (2, -1) := rfl
theorem initial_donor : initial.2.1 = (7, 136) := rfl
theorem initial_buyer : initial.2.2 = (3, 88) := rfl

/-- A merged pair `(0,0)` stays merged under either driver. -/
theorem stepPair_merged (p : ℕ) (hp : p = 0 ∨ p = 1) :
    stepPair (0, 0) p = (0, 0) := by
  unfold stepPair
  obtain ⟨h1, h2⟩ := absorbing p hp
  simp [h1, h2]

/-- All-merged joint state is absorbing. -/
theorem stepJoint_all_merged (p0 : ℕ) (hp : p0 = 0 ∨ p0 = 1) :
    stepJoint ((0, 0), (0, 0), (0, 0)) p0 = ((0, 0), (0, 0), (0, 0)) := by
  show (stepPair (0, 0) p0, stepPair (0, 0) p0,
      stepPair (0, 0) (buyerDriver p0 0)) = ((0, 0), (0, 0), (0, 0))
  rw [stepPair_merged p0 hp, stepPair_merged _ (buyerDriver_mem hp 0)]

/-- Iterated joint chain from the initial state along a coin
sequence; closed by construction. -/
def jointOrbit : ℕ → (ℕ → ℕ) → JointState
  | 0, _ => initial
  | t + 1, coins => stepJoint (jointOrbit t coins) (coins t)

/-- Spanning-tree sufficiency in state form: if the three pair
merges hold as state equalities `x = y`, `x = xu`, `y = yu`, then
all four lifts are equal, in particular lower and upper contact. -/
theorem all_merge_contact {x y xu yu : ℤ}
    (h_lower : x = y) (h_donor : x = xu) (h_buyer : y = yu) :
    x = y ∧ xu = yu ∧ x = xu ∧ y = yu ∧ x = yu := by
  refine ⟨h_lower, by omega, h_donor, h_buyer, by omega⟩

/-- Merge of each of the three pairs is `(e,M) = (0,0)`, via
`merged_iff` of `PairChainIdentification`. -/
theorem merge_iff_zero (si sj oi oj σ : ℤ) :
    Merged si sj oi oj σ ↔
      pairE oi oj σ = 0 ∧ pairM si sj (pairE oi oj σ) = 0 :=
  merged_iff si sj oi oj σ

end CollatzConjecture.ThreePairJointChain
