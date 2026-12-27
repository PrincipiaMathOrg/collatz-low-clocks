import Collatz.Community.Ledger.ModNineSteeringSlice0a
import Collatz.Community.Ledger.ModNineSteeringSlice0b
import Collatz.Community.Ledger.ModNineSteeringSlice1
import Collatz.Community.Ledger.ModNineSteeringSlice2
import Collatz.Community.Ledger.ModNineSteeringSlice3a
import Collatz.Community.Ledger.ModNineSteeringSlice3b
import Collatz.Community.Ledger.ModNineSteeringSlice4
import Collatz.Community.Ledger.ModNineSteeringSlice5
import Collatz.Community.Ledger.ModNineSteeringSlice6a
import Collatz.Community.Ledger.ModNineSteeringSlice6b
import Collatz.Community.Ledger.ModNineSteeringSlice7
import Collatz.Community.Ledger.ModNineSteeringSlice8

/-! The steering lemma of n-b38a176968 for affine arms with `9 ∣ u`, `9 ∣ w` and an arbitrary
offset between the arms. For arms `a + u r`, `b + w r` with `u, w` odd and divisible by 9 there are
`R < 64`, `j ≤ 6` and an arm such that for every `r ≡ R (mod 64)` the first `⌈j/2⌉` pair-steps are
good (`T^(2i)` of neither arm is `3 mod 4`) and `T^j` of the chosen arm is `1 mod 9`. -/
namespace CollatzConjecture.ModNineSteering

theorem cells : ∀ ra < 9, ∀ rb < 9, cellOK ra rb = true := by
  intro ra hra rb hrb
  have split : rb < 5 ∨ ∃ k, k < 4 ∧ rb = k + 5 := by
    rcases Nat.lt_or_ge rb 5 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rb - 5, by omega, by omega⟩
  interval_cases ra
  · rcases split with h | ⟨k, hk, rfl⟩
    · exact ModNineSteeringSlice0a.slice rb h
    · exact ModNineSteeringSlice0b.slice k hk
  · exact ModNineSteeringSlice1.slice rb hrb
  · exact ModNineSteeringSlice2.slice rb hrb
  · rcases split with h | ⟨k, hk, rfl⟩
    · exact ModNineSteeringSlice3a.slice rb h
    · exact ModNineSteeringSlice3b.slice k hk
  · exact ModNineSteeringSlice4.slice rb hrb
  · exact ModNineSteeringSlice5.slice rb hrb
  · rcases split with h | ⟨k, hk, rfl⟩
    · exact ModNineSteeringSlice6a.slice rb h
    · exact ModNineSteeringSlice6b.slice k hk
  · exact ModNineSteeringSlice7.slice rb hrb
  · exact ModNineSteeringSlice8.slice rb hrb

/-- **Steering lemma.** -/
theorem steering {a u b w : ℕ} (hu : u % 2 = 1) (hw : w % 2 = 1) (h9u : 9 ∣ u) (h9w : 9 ∣ w) :
    ∃ R < 64, ∃ j ≤ 6, ∃ px : Bool, ∀ r, r % 64 = R →
      (∀ i < (j+1)/2, (shortcutStep^[2*i] (a+u*r)) % 4 ≠ 3 ∧ (shortcutStep^[2*i] (b+w*r)) % 4 ≠ 3) ∧
      (shortcutStep^[j] (if px then a+u*r else b+w*r)) % 9 = 1 :=
  steering_of_cells cells hu hw h9u h9w

#print axioms steering
end CollatzConjecture.ModNineSteering
