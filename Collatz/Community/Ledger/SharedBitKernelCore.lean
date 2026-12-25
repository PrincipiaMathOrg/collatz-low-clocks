import Collatz.Community.Ledger.TernaryConductorCore

/- Shared-bit three-pair kernel (lean-796154a86981), staged abstract core
   from note n-b7aea796cc. NOT established: instantiation of the marginal
   update F from affine arms, conditional fairness of p, extremal Shield
   start verification, or the K-bit residue obstruction. Collatz not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SharedBitKernelCore

/-- Normalized pair state (exponent, M). -/
structure PairState where
  e : ℤ
  M : ℤ
deriving DecidableEq, Repr

/-- Full six-integer state: lower, upper and cross pair states. -/
structure FullState where
  L : PairState
  R : PairState
  C : PairState
deriving DecidableEq, Repr

/-- Four-integer projection forgetting the cross state. -/
def proj (s : FullState) : PairState × PairState := (s.L, s.R)

/-- Upper donor parity from lower donor parity p and cross state. -/
def upperParity (p : ℕ) (c : PairState) : ℕ := p ^^^ (c.M.natAbs % 2)

/-- Exact joint update, for an abstract marginal update F. The cross
    update uses the lower donor parity p unchanged. -/
def jointUpdate (F : PairState → ℕ → PairState) (s : FullState) (p : ℕ) : FullState :=
  { L := F s.L p
    R := F s.R (upperParity p s.C)
    C := F s.C p }

theorem jointUpdate_L (F : PairState → ℕ → PairState) (s : FullState) (p : ℕ) :
    (jointUpdate F s p).L = F s.L p := rfl

theorem jointUpdate_C (F : PairState → ℕ → PairState) (s : FullState) (p : ℕ) :
    (jointUpdate F s p).C = F s.C p := rfl

theorem jointUpdate_R (F : PairState → ℕ → PairState) (s : FullState) (p : ℕ) :
    (jointUpdate F s p).R = F s.R (p ^^^ (s.C.M.natAbs % 2)) := rfl

/-- When the cross M is even, both donors share the same parity bit. -/
theorem upperParity_of_even {p : ℕ} {c : PairState} (h : c.M.natAbs % 2 = 0) :
    upperParity p c = p := by
  unfold upperParity; rw [h]; simp

/-- When the cross M is odd, the upper parity is the flipped bit
    (for a genuine bit p < 2). -/
theorem upperParity_of_odd {p : ℕ} {c : PairState} (hp : p < 2)
    (h : c.M.natAbs % 2 = 1) : upperParity p c = 1 - p := by
  unfold upperParity; rw [h]
  interval_cases p <;> decide

/-- Depth-9 witness states from n-b7aea796cc: z = 82 and z = 138 mod 512
    share the projection ((2,28),(1,22)) but have distinct cross states. -/
def witness82 : FullState := ⟨⟨2, 28⟩, ⟨1, 22⟩, ⟨5, 784⟩⟩
def witness138 : FullState := ⟨⟨2, 28⟩, ⟨1, 22⟩, ⟨4, 269⟩⟩

theorem witness_same_projection : proj witness82 = proj witness138 := rfl

theorem witness_cross_ne : witness82.C ≠ witness138.C := by decide

theorem witness_ne : witness82 ≠ witness138 := by decide

/-- The projected successor pairs in the witness table are distinct as
    unordered pairs: z=82 gives {((2,14),(1,11)), ((2,46),(1,34))} while
    z=138 gives {((2,14),(1,34)), ((2,46),(1,11))}. Hence no kernel
    depending only on the projection can give both successor laws. -/
theorem witness_successors_ne :
    ({((⟨2, 14⟩ : PairState), (⟨1, 11⟩ : PairState)),
      ((⟨2, 46⟩ : PairState), (⟨1, 34⟩ : PairState))} :
      Finset (PairState × PairState)) ≠
    {((⟨2, 14⟩ : PairState), (⟨1, 34⟩ : PairState)),
     ((⟨2, 46⟩ : PairState), (⟨1, 11⟩ : PairState))} := by
  decide

/-- Abstract non-Markov consequence: if two full states share a projection
    but their projected successor sets differ, there is no function of the
    projection alone returning both successor sets. -/
theorem no_projection_kernel {α β : Type*} {s₁ s₂ : α} {p : α → β}
    {succ : α → Finset β} (hp : p s₁ = p s₂) (hs : succ s₁ ≠ succ s₂) :
    ¬ ∃ K : β → Finset β, ∀ s, K (p s) = succ s := by
  rintro ⟨K, hK⟩
  apply hs
  rw [← hK s₁, ← hK s₂, hp]

/-- One-surviving-marginal quotient, abstract form: after one contact is
    absorbed, the retained state is a single pair state plus an arm tag,
    and its update depends only on that retained state and the next bit. -/
inductive ArmTag | lower | upper
deriving DecidableEq, Repr

def survivingUpdate (F : PairState → ℕ → PairState)
    (s : PairState × ArmTag) (p : ℕ) : PairState × ArmTag :=
  (F s.1 p, s.2)

theorem survivingUpdate_tag (F : PairState → ℕ → PairState)
    (s : PairState × ArmTag) (p : ℕ) :
    (survivingUpdate F s p).2 = s.2 := rfl

end CollatzConjecture.SharedBitKernelCore
