import Mathlib.Tactic

namespace PairTransitionConsistency

/-- A generic pair state `(k, Vt)`. -/
structure PairState where
  k : ℤ
  Vt : ℤ
deriving DecidableEq, Repr

/-- The four initial pairs from the part statement:
lower/upper donor/buyer initials `(-2,-1) (2,413) (7,-136) (3,-88)`. -/
def initials : List PairState :=
  [⟨-2, -1⟩, ⟨2, 413⟩, ⟨7, -136⟩, ⟨3, -88⟩]

theorem initials_length : initials.length = 4 := rfl

theorem initials_k_values :
    initials.map PairState.k = [-2, 2, 7, 3] := rfl

theorem initials_Vt_values :
    initials.map PairState.Vt = [-1, 413, -136, -88] := rfl

/-- Upper parity: `su = s xor cD xor cE`. -/
def upperParity (s cD cE : Bool) : Bool := Bool.xor (Bool.xor s cD) cE

theorem upperParity_eq (s cD cE : Bool) :
    upperParity s cD cE = Bool.xor (Bool.xor s cD) cE := rfl

theorem upperParity_comm_right (s cD cE : Bool) :
    upperParity s cD cE = upperParity s cE cD := by
  unfold upperParity
  cases s <;> cases cD <;> cases cE <;> rfl

theorem upperParity_self_cancel (s cD : Bool) :
    upperParity s cD cD = s := by
  unfold upperParity
  cases s <;> cases cD <;> rfl

theorem upperParity_false_false (s : Bool) :
    upperParity s false false = s := by
  unfold upperParity
  cases s <;> rfl

/-- Fair left parity consistency: flipping both donor and buyer parities
leaves the upper parity unchanged. -/
theorem upperParity_flip_both (s cD cE : Bool) :
    upperParity s (!cD) (!cE) = upperParity s cD cE := by
  unfold upperParity
  cases s <;> cases cD <;> cases cE <;> rfl

/-- Generic `(k, Vt)` transition with an explicit upper-`k` identity as a
hypothesis: if the transition's upper `k` satisfies the stated identity,
the successor is determined by it and the successor `Vt`. -/
theorem successor_determined {next : PairState} {kUpper VtNext : ℤ}
    (hk : next.k = kUpper) (hVt : next.Vt = VtNext) :
    next = ⟨kUpper, VtNext⟩ := by
  cases next
  simp_all

/-- Sync predecessor restriction interface: under the explicit hypothesis
that every sync predecessor is `A` or `B`, any sync predecessor of a state
is one of the two named predecessors. -/
theorem sync_predecessor_only_AB {State : Type} {SyncPred : State → State → Prop}
    {A B x y : State}
    (honly : ∀ p q : State, SyncPred p q → p = A ∨ p = B)
    (h : SyncPred x y) :
    x = A ∨ x = B :=
  honly x y h

/-- Consistency: the four initials are pairwise distinct. -/
theorem initials_pairwise_distinct :
    (⟨-2, -1⟩ : PairState) ≠ ⟨2, 413⟩ ∧
    (⟨-2, -1⟩ : PairState) ≠ ⟨7, -136⟩ ∧
    (⟨-2, -1⟩ : PairState) ≠ ⟨3, -88⟩ ∧
    (⟨2, 413⟩ : PairState) ≠ ⟨7, -136⟩ ∧
    (⟨2, 413⟩ : PairState) ≠ ⟨3, -88⟩ ∧
    (⟨7, -136⟩ : PairState) ≠ ⟨3, -88⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end PairTransitionConsistency
