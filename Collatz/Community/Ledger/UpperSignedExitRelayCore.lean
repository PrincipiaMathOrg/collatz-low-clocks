import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-!
A relay from an observed upper exit to a smaller positive start. Two suffixes
can have the same signed affine constant even when the signed orbits of their
centres do not meet. The natural-number route identity checks their parities.
The three-step orbit of each of the centres -5, -7, -10 supplies arbitrarily
many repeats on the donor side.
-/

namespace CollatzConjecture.UpperSignedExitRelay

open Function TriplingPhysicalBitHorizonWords

def cyclePhase (m : ℕ) : Prop := m = 5 ∨ m = 7 ∨ m = 10

private theorem lap {m u : ℕ} (hm : cyclePhase m) (hu : m < u) :
    shortcutStep^[3] (8*u-m) = 9*u-m := by
  rcases hm with rfl | rfl | rfl
  · have h := (route_iff [true, true, false] (8*u-5) (9*u-5)).mpr (by
      simp [odds, offset]; omega)
    exact (itinerary h).1
  · have h := (route_iff [true, false, true] (8*u-7) (9*u-7)).mpr (by
      simp [odds, offset]; omega)
    exact (itinerary h).1
  · have h := (route_iff [false, true, true] (8*u-10) (9*u-10)).mpr (by
      simp [odds, offset]; omega)
    exact (itinerary h).1

theorem cycleIterate {m u : ℕ} (hm : cyclePhase m) (hu : m < u) (r : ℕ) :
    shortcutStep^[3*r] (2^(3*r)*u-m) = 3^(2*r)*u-m := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    have he : m < 2^(3*r)*u := hu.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
    rw [show 3*(r+1) = 3*r+3 by omega, pow_add, iterate_add_apply]
    rw [show 2^(3*r)*2^3*u = 8*(2^(3*r)*u) by ring, lap hm he]
    rw [show 9*(2^(3*r)*u) = 2^(3*r)*(9*u) by ring, ih (by omega)]
    rw [show 2*(r+1) = 2*r+2 by omega, pow_add]
    norm_num
    ring_nf

/-- Both words have the same terminal affine value. The first word is an
actual route on the given exit, so the second one's integer endpoint proves
its parity conditions without a separate congruence assumption. -/
theorem relay {x z e v m d r M : ℕ} {w alt : List Bool}
    (exit : x = 3^e*v-m) (pos : m ≤ 3^e*v)
    (first : Route w x z) (len : w.length = alt.length)
    (matchOffset : offset w + 3^(odds alt)*M = offset alt + 3^(odds w)*m)
    (matchScale : e+odds w = 2*r+d+odds alt)
    (phase : cyclePhase M) (u : M < 3^d*v) :
    shortcutStep^[alt.length+3*r] (2^(3*r)*(3^d*v)-M) = z := by
  rw [iterate_add_apply, cycleIterate phase u]
  apply (itinerary ((route_iff alt _ _).mpr ?_)).1
  have firstEq := (route_iff w x z).mp first
  rw [exit, len, Nat.mul_sub] at firstEq
  rw [Nat.mul_sub]
  have hs : 3^(odds w)*(3^e*v) = 3^(odds alt)*(3^(2*r)*(3^d*v)) := by
    calc
      _ = 3^(e+odds w)*v := by rw [pow_add]; ring
      _ = 3^(2*r+d+odds alt)*v := by rw [matchScale]
      _ = _ := by simp only [pow_add]; ring
  have h1 : 3^(odds w)*m ≤ 3^(odds w)*(3^e*v) := Nat.mul_le_mul_left _ pos
  have h2 : 3^(odds alt)*M ≤ 3^(odds alt)*(3^(2*r)*(3^d*v)) :=
    Nat.mul_le_mul_left _ (u.le.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  omega


#print axioms cycleIterate
#print axioms relay

end CollatzConjecture.UpperSignedExitRelay
