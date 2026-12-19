import Collatz.Community.Ledger.Row314Common13EvenPhaseCore

namespace CollatzConjecture.Row314Exact29SignUnion

open Row314Common13TicketData (Entry)
open Row314CommonSignTrie (Trie)
open Row314Common13EvenPhase (Usable clipped lift_entry)
open Row314Exact29PhysicalSigns (caseAt)

/-- Read the original signed tickets attached to one ternary progression. -/
def grants {size : Nat} (ticket : Fin size → Entry) (ids : List (Fin size)) : Trie :=
  .leaf (ids.map fun i => clipped (ticket i) i.val)

/-- A single packed mask covers all 104 physical signs. The recovered donor applies
at the specified natural lift, including the first lift of the progression. -/
theorem cofactor {size base stride : Nat} (ticket : Fin size → Entry) (ids : List (Fin size))
    (full : (grants ticket ids).score base stride = 2^104-1)
    (usable : ∀ i, Usable (ticket i))
    (bounds : ∀ i, (ticket i).word < (ticket i).modulus ∧
      (ticket i).offset < (ticket i).binaryStride)
    (n : Nat) (j : Fin 104) (phase : (caseAt j).1 = (base+stride*n)%16) :
    ∃ i ∈ ids, ∃ k, base+stride*n = (ticket i).first + (ticket i).stride*k ∧
      (ticket i).signs.testBit j.val = true := by
  have bit : ((grants ticket ids).score base stride).testBit j.val = true := by
    rw [full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true j.isLt
  obtain ⟨g, mem, applies⟩ := (grants ticket ids).sound bit n
  change g ∈ ids.map (fun i => clipped (ticket i) i.val) at mem
  obtain ⟨i, h, rfl⟩ := List.mem_map.mp mem
  obtain ⟨k, atIndex, signs⟩ :=
    lift_entry (usable i) (bounds i).1 (bounds i).2 phase applies
  exact ⟨i, h, k, atIndex, signs⟩

#print axioms cofactor
end CollatzConjecture.Row314Exact29SignUnion
