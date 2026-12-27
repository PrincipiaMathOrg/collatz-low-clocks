-- Direct root 40 via ray 30: the unique ordinary-gated joining helper f* has no Floor receipt.
-- Part lean-d270bd7db6b0.  f* = 170816915851570 + 133590662774784 z (slope 2^39 3^5).
-- Its lower arm normalizes to ray 30's lower label (361131095294, 3^24) and its 9f-1 arm to
-- direct root 40's lower label (40125677255, 3^22).  Exact reverse census (findings note):
-- f* is the only ordinary-gated form joining these labels up to 1024x root 40's slope.
-- Here: for every z, ¬ Floor LowDonors (f* z), hence f* is never Eligible.
import Mathlib
import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.RayComponentReduction

namespace CollatzConjecture.DirectRoot40RayThirty
open RayComponentCore (norm)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

/-- Uniform modulus: 2^18 3^5 divides the slope of f*, so every f* z is A* mod M. -/
def M : ℕ := 63700992

theorem fstar_arms :
    norm (170816915851570, 133590662774784) 39 = (361131095294, 3 ^ 24) ∧
    norm (9 * 170816915851570 - 1, 9 * 133590662774784) 39 = (40125677255, 3 ^ 22) := by
  decide +kernel

theorem fstar_mod (z : ℕ) :
    (170816915851570 + 133590662774784 * z) % M = 170816915851570 % M := by
  unfold M
  omega

/-- Generic miss: if `b ≡ A (mod M)` and `A ≢ c (mod gcd M y)` then `b ≢ c (mod y)`. -/
theorem miss {b A y c : ℕ} (hb : b % M = A % M)
    (hg : A % Nat.gcd M y ≠ c % Nat.gcd M y) : b % y ≠ c % y := by
  intro h
  apply hg
  have e1 := Nat.mod_mod_of_dvd b (Nat.gcd_dvd_left M y)
  have e2 := Nat.mod_mod_of_dvd A (Nat.gcd_dvd_left M y)
  have e3 := Nat.mod_mod_of_dvd b (Nat.gcd_dvd_right M y)
  have e4 := Nat.mod_mod_of_dvd c (Nat.gcd_dvd_right M y)
  rw [hb] at e1
  rw [h] at e3
  exact (e2.symm.trans e1).trans (e3.symm.trans e4)

/-- Every Interior gate (all 71 PathData books) misses `A*` modulo `gcd M slope`. -/
theorem interior_gates : ∀ rs, Row314JointInterior.PathData rs → ∀ r ∈ rs,
    170816915851570 % Nat.gcd M r.gate.form.slope ≠
      r.gate.form.constant % Nat.gcd M r.gate.form.slope := by
  intro rs h
  cases h <;> unfold M <;> decide +kernel

/-- Every Known JointCheap gate (all 199 books) misses `A*` modulo `gcd M slope`. -/
theorem cheap_gates : ∀ gs, Row314JointCheap.Known gs → ∀ g ∈ gs,
    170816915851570 % Nat.gcd M g.form.slope ≠
      g.form.constant % Nat.gcd M g.form.slope := by
  intro gs h
  cases h <;> unfold M <;> decide +kernel

theorem not_extraCheap (z : ℕ) :
    ¬ Row314JointCheap.ExtraCheap (170816915851570 + 133590662774784 * z) := by
  rintro ⟨gs, known, g, mem, h⟩
  exact miss (fstar_mod z) (cheap_gates gs known g mem) h

theorem not_interior (z : ℕ) :
    ¬ Row314JointInterior.Donors (170816915851570 + 133590662774784 * z) := by
  rintro ⟨rs, pd, r, mem, h⟩
  exact miss (fstar_mod z) (interior_gates rs pd r mem) h

theorem not_lowDonors (z : ℕ) : ¬ LowDonors (170816915851570 + 133590662774784 * z) := by
  rintro (h | h | h | h)
  · exact not_extraCheap z (Row314FootCallerCheap.called_in_original h)
  · exact not_interior z h
  · exact not_extraCheap z (Row314DirectSupport.subset_cheap h)
  · exact not_extraCheap z (Row314VirtualLocalRays.donors_are_extraCheap h)

/-- f* never carries a Floor receipt: no LowDonors hit, no `parent (127+288t)` hit,
    and no `Image` hit (`parent h = 82 + 288 h`). -/
theorem fstar_not_floor (z : ℕ) : ¬ Floor LowDonors (170816915851570 + 133590662774784 * z) := by
  rintro (h | ⟨t, ht, _⟩ | ⟨t, ht, _⟩)
  · exact not_lowDonors z h
  · have ht' : 170816915851570 + 133590662774784 * z = 82 + 288 * (127 + 288 * t) := ht
    omega
  · have ht' : 170816915851570 + 133590662774784 * z = 82 + 288 * (1007 + 1728 * t) := ht
    omega

/-- Consequently f* is never an Eligible helper, for any buyer. -/
theorem fstar_not_eligible (b z : ℕ) :
    ¬ NativeProfileFlow.Eligible b (170816915851570 + 133590662774784 * z) :=
  fun h => fstar_not_floor z h.1

theorem fstar_not_ready (A S : ℕ) :
    ¬ NativeProfileFlow.Ready A S 170816915851570 133590662774784 :=
  fun h => fstar_not_eligible (A + S * 0) 0 (h 0)

#print axioms fstar_not_floor
#print axioms fstar_not_ready
end CollatzConjecture.DirectRoot40RayThirty
