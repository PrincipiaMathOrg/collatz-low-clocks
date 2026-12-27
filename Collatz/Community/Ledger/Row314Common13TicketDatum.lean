import Mathlib.Init

namespace CollatzConjecture.Row314Common13TicketData

/-- The archive index is supplied by the lookup. The four trit/binary
coordinates are exactly those of the source in the original donor tape. -/
structure Entry where
  word : Nat
  modulus : Nat
  offset : Nat
  binaryStride : Nat
  signs : Nat
  donorBase : Nat
  donorStep : Nat
  fee : Nat
  crossed : Bool
  sourceClock : Nat
  donorClock : Nat
  configuration : Nat
  wallet : Nat
  deriving DecidableEq

def Entry.first (e : Entry) : Nat := e.offset+e.binaryStride*e.word
def Entry.stride (e : Entry) : Nat := e.binaryStride*e.modulus
def Entry.residue (e : Entry) : Nat := e.first%e.modulus

/-- Integer tests for the two affine coefficients of the strict original price. -/
def Entry.valid (a b : Nat) (e : Entry) : Bool := decide
  (e.word < e.modulus ∧ e.offset < e.binaryStride ∧ 0 < e.donorBase ∧
   e.donorBase % 9 = 1 ∧ e.donorStep % 9 = 0 ∧
   e.fee * e.donorBase < 2^65 * (a + b * e.first) ∧
   e.fee * e.donorStep ≤ 2^65 * (b * e.stride))

theorem Entry.facts {a b : Nat} {e : Entry} (h : Entry.valid a b e = true) :
    e.word < e.modulus ∧ e.offset < e.binaryStride ∧ 0 < e.donorBase ∧
    e.donorBase % 9 = 1 ∧ e.donorStep % 9 = 0 ∧
    e.fee * e.donorBase < 2^65 * (a + b * e.first) ∧
    e.fee * e.donorStep ≤ 2^65 * (b * e.stride) := of_decide_eq_true h

/-- A tape indexed by its exact length. Adjacent pages are concatenated in original order. -/
inductive Store (a b : Nat) : Nat → Type where
  | leaf (rows : Array Entry) (n : Nat)
      (certificate : rows.size = n ∧ rows.all (Entry.valid a b) = true) : Store a b n
  | join (split : Nat) {rest : Nat} (left : Store a b split) (right : Store a b rest) :
      Store a b (split + rest)

def Store.readFin {a b n : Nat} (s : Store a b n) (i : Fin n) :
    {e : Entry // Entry.valid a b e = true} :=
  match s, i with
  | .leaf rows _ hc, j =>
    let ix : j.val < rows.size := by rw [hc.1]; exact j.isLt
    ⟨rows[j.val]'ix, Array.all_eq_true.mp hc.2 j.val ix⟩
  | .join split left right, j =>
    if h : j.val < split then left.readFin ⟨j.val, h⟩
    else right.readFin ⟨j.val - split, by have := j.isLt; omega⟩

def Store.read {a b n : Nat} (s : Store a b n) (i : Nat) : Option Entry :=
  if h : i < n then some (s.readFin ⟨i, h⟩).val else none

theorem Store.domain {a b n : Nat} (s : Store a b n) (i : Nat) :
    (s.read i).isSome = decide (i < n) := by
  by_cases h : i < n <;> simp [Store.read, h]

theorem Store.valid_read {a b n : Nat} (s : Store a b n) {i : Nat} {e : Entry}
    (he : s.read i = some e) : Entry.valid a b e = true := by
  by_cases h : i < n
  · have eqn : (s.readFin ⟨i, h⟩).val = e := by simpa [Store.read, h] using he
    exact eqn ▸ (s.readFin ⟨i, h⟩).property
  · simp [Store.read, h] at he

end CollatzConjecture.Row314Common13TicketData
