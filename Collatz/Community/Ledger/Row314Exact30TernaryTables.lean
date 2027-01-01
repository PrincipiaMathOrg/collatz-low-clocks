import Collatz.Community.Ledger.Row314Exact30SignedPortfolio
import Collatz.Community.Ledger.Row314OriginalTernaryCover

namespace CollatzConjecture.Row314Exact30TernaryTables

open Row314Common13TicketData (Entry)
open Row314OriginalTernaryCover (Grant Cover Applies)
open Row314Exact30SignedPortfolio (Verified Available physical)
open Row314Exact30OriginalClient (buyer)

/-- The address refers to the same table entry as the registered donor. -/
def key (e : Entry) : Grant :=
  ⟨e.word, e.modulus, e.signs.testBit⟩

/-- A pure ternary table uses the native parameter t = word + modulus*k.
    Direct contacts can use their original source clock. -/
structure Table where
  read : Nat → Option Entry
  authentic : ∀ i e, read i = some e →
    e.offset = 0 ∧ e.binaryStride = 1 ∧ Verified e

def Table.lookup (table : Table) (i : Nat) : Option Grant :=
  (table.read i).map key

def Covers (sign base step : Nat) : Prop :=
  ∀ k, Available (base + step * k) sign

theorem Table.sound (table : Table) (tree : Cover) (sg b d : Nat)
    (checked : tree.check table.lookup sg b d = true) : Covers sg b d := by
  intro n
  refine tree.useTickets (paid := fun t => Available t sg) checked ?_ n
  intro id g t found allowed
  cases record : table.read id with
  | none => simp [Table.lookup, record] at found
  | some e =>
    have equal : key e = g := by simpa [Table.lookup, record] using found
    subst g
    obtain ⟨_, signOk, residue⟩ := allowed
    obtain ⟨offset, step, correct⟩ := table.authentic id e record
    change t % e.modulus = e.word at residue
    have address := Nat.mod_add_div t e.modulus
    rw [residue] at address
    refine ⟨e, t / e.modulus, correct, ?_, signOk⟩
    simpa [Entry.first, Entry.stride, offset, step] using address.symm

/-- Independently checked subtrees can use different physical data pages. -/
theorem split {sg b d : Nat} (zero : Covers sg b (3*d))
    (one : Covers sg (b+d) (3*d)) (two : Covers sg (b+d+d) (3*d)) :
    Covers sg b d := by
  intro n
  have eqn : b+d*n = b+d*(n%3)+(3*d)*(n/3) := by
    calc
      _ = b+d*(n%3+3*(n/3)) := congrArg (fun v => b+d*v) (Nat.mod_add_div n 3).symm
      _ = _ := by ring
  rw [eqn]
  rcases Nat.lt_trichotomy (n%3) 1 with z | o | t
  · have h : n%3=0 := by omega
    simpa [h] using zero (n/3)
  · simpa [o] using one (n/3)
  · have h : n%3=2 := by omega
    simpa [h, Nat.mul_succ, Nat.add_assoc] using two (n/3)

theorem original (expand : Covers 1 0 1) (contract : Covers 0 0 1)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : Nat)
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer n)) :
    ThreeLowPairRank.Q P (buyer n) := by
  apply Row314Exact30SignedPortfolio.whole _ _ inv n prior
  · intro t _
    simpa using expand t
  · intro t _
    simpa using contract t

#print axioms Table.sound
#print axioms split
#print axioms original
end CollatzConjecture.Row314Exact30TernaryTables
