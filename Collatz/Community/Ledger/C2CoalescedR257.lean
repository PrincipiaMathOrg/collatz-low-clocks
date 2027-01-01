import Collatz.Community.Ledger.C2ArmCoalescence

/-!
# A coalesced row-0 cylinder at clock 257 (`r257 mod 2^257`)

Part `think-672a3604a8cb`. The residue `r257 < 2^257` has `r257 ≡ 10 (mod 16)` (the binary part of
row 0, `B ≡ 10 (mod 144)`) and `r257 ≡ 2874 (mod 4096)`; it is NOT inside `1370 (mod 4096)`.
For every `B ≡ r257 (mod 2^257)` the two arms `B` and `9B - 1` coalesce at clock 257 with odd counts
`164 = 162 + 2`, and the strict prefix floors hold for every `j ≤ 257`.

An exhaustive exact search (not formalized) found no such residue with `B ≡ 10 (mod 16)` at any
clock `J ≤ 256`.
-/

namespace CollatzConjecture.C2CoalescedR257

open Function C2LowerArm C2ArmCoalescence

/-- Explicit residue `r257 < 2^257`, `r257 ≡ 10 (mod 16)`, coalescing `B` and `9B - 1` at clock 257. -/
def r257 : ℕ := 0x14f0217311c3f1769c04ae000b98fb9f976c80ee1ff9262180b03df90ffe36b3a

theorem r257_lt : r257 < 2 ^ 257 := by decide +kernel

theorem r257_mod_16 : r257 % 16 = 10 := by decide +kernel

theorem r257_mod_4096 : r257 % 4096 = 2874 := by decide +kernel

theorem check_r257 : checkTrace r257 257 r257 (9 * r257 - 1) 0 0 1 1 1 = true := by
  decide +kernel

/-- Coalescence at clock 257 on the whole cylinder `B ≡ r257 (mod 2^257)`. -/
theorem coalesce_257 (B : ℕ) (hB : B % 2 ^ 257 = r257) :
    shortcutStep^[257] B = shortcutStep^[257] (9 * B - 1) ∧
    oc 257 B = oc 257 (9 * B - 1) + 2 ∧
    (∀ j ≤ 257, B < 196609 * shortcutStep^[j] B ∧ 4 * B - 1 < shortcutStep^[j] (9 * B - 1)) :=
  coalesce_of_trace (by decide +kernel) check_r257 B hB

/-- The cylinder lies in the binary row-0 class `B ≡ 10 (mod 16)`. -/
theorem mod_16_of_r257 (B : ℕ) (hB : B % 2 ^ 257 = r257) : B % 16 = 10 := by
  have hd : 16 ∣ 2 ^ 257 := ⟨2 ^ 253, by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]⟩
  have := Nat.mod_mod_of_dvd B hd
  rw [hB, r257_mod_16] at this
  exact this.symm

#print axioms coalesce_257
#print axioms mod_16_of_r257

end CollatzConjecture.C2CoalescedR257
