import Mathlib

/-!
# Affine slot identity `2 ^ G4 * b0 = b4 + C(word4)`

Abstract formalization of the thinking-n run59 paper identity
(note n-647140076f).  For odd `b0, …, b4` and exponents `g1, …, g4`
with the exact-division relations

  `2 ^ g_i * b_{i-1} = b_i + 3 ^ (i - 1)`   (i = 1, …, 4),

equivalently `b_{i-1} = (b_i + 3 ^ (i-1)) / 2 ^ g_i` with exact
division (the form in which `g_i = v2 (b_i + 3 ^ (i-1))` is used),
writing `G4 = g1 + g2 + g3 + g4` and
`C(word4) = 27 + 9 * 2 ^ g4 + 3 * 2 ^ (g4 + g3) + 2 ^ (g4 + g3 + g2)`,
one has `2 ^ G4 * b0 = b4 + C(word4)`.  Hence `b0` is read off the
slot `(word4, b4)`: two starts with the same word and the same `b4`
coincide (`eq_of_same_slot`).

The hypotheses are kept explicit as the exact-division equations;
oddness is not needed for the identity and is not assumed.  Abstract
only: no census numbers, window diversity, or Collatz dynamics are
claimed.  (mu0.525 is paper+finite, not Lean; mu0.53 do-not-cite.)
-/

namespace AffineSlotIdentity

/-- The slot constant `C(word4)`. -/
def slotC (g2 g3 g4 : ℕ) : ℕ :=
  27 + 9 * 2 ^ g4 + 3 * 2 ^ (g4 + g3) + 2 ^ (g4 + g3 + g2)

/-- Two-step identity: composing the first two exact divisions. -/
theorem two_step {b0 b1 b2 g1 g2 : ℕ}
    (h1 : 2 ^ g1 * b0 = b1 + 1)
    (h2 : 2 ^ g2 * b1 = b2 + 3) :
    2 ^ (g1 + g2) * b0 = b2 + 3 + 2 ^ g2 := by
  have e : 2 ^ (g1 + g2) * b0 = 2 ^ g2 * (2 ^ g1 * b0) := by
    rw [pow_add]; ring
  rw [e, h1]
  have : 2 ^ g2 * (b1 + 1) = (b2 + 3) + 2 ^ g2 := by
    rw [mul_add, mul_one, h2]
  exact this

/-- Three-step identity. -/
theorem three_step {b0 b1 b2 b3 g1 g2 g3 : ℕ}
    (h1 : 2 ^ g1 * b0 = b1 + 1)
    (h2 : 2 ^ g2 * b1 = b2 + 3)
    (h3 : 2 ^ g3 * b2 = b3 + 9) :
    2 ^ (g1 + g2 + g3) * b0 = b3 + 9 + 3 * 2 ^ g3 + 2 ^ (g3 + g2) := by
  have e : 2 ^ (g1 + g2 + g3) * b0 = 2 ^ g3 * (2 ^ (g1 + g2) * b0) := by
    rw [pow_add]; ring
  rw [e, two_step h1 h2]
  have hp : 2 ^ (g3 + g2) = 2 ^ g3 * 2 ^ g2 := pow_add 2 g3 g2
  rw [hp]
  have : 2 ^ g3 * (b2 + 3 + 2 ^ g2)
      = (b3 + 9) + 3 * 2 ^ g3 + 2 ^ g3 * 2 ^ g2 := by
    have h3' : 2 ^ g3 * b2 = b3 + 9 := h3
    linear_combination h3'
  exact this

/-- Main identity: `2 ^ G4 * b0 = b4 + C(word4)`. -/
theorem slot_identity {b0 b1 b2 b3 b4 g1 g2 g3 g4 : ℕ}
    (h1 : 2 ^ g1 * b0 = b1 + 1)
    (h2 : 2 ^ g2 * b1 = b2 + 3)
    (h3 : 2 ^ g3 * b2 = b3 + 9)
    (h4 : 2 ^ g4 * b3 = b4 + 27) :
    2 ^ (g1 + g2 + g3 + g4) * b0 = b4 + slotC g2 g3 g4 := by
  have e : 2 ^ (g1 + g2 + g3 + g4) * b0
      = 2 ^ g4 * (2 ^ (g1 + g2 + g3) * b0) := by
    rw [pow_add]; ring
  rw [e, three_step h1 h2 h3]
  unfold slotC
  have hp1 : 2 ^ (g4 + g3) = 2 ^ g4 * 2 ^ g3 := pow_add 2 g4 g3
  have hp2 : 2 ^ (g4 + g3 + g2) = 2 ^ g4 * 2 ^ (g3 + g2) := by
    rw [show g4 + g3 + g2 = g4 + (g3 + g2) by ring, pow_add]
  rw [hp1, hp2]
  linear_combination h4

/-- Slot uniqueness: same word `(g1, g2, g3, g4)` and same `b4`
force the same start `b0`. -/
theorem eq_of_same_slot {b0 b0' b1 b2 b3 b4 b1' b2' b3' g1 g2 g3 g4 : ℕ}
    (h1 : 2 ^ g1 * b0 = b1 + 1) (h2 : 2 ^ g2 * b1 = b2 + 3)
    (h3 : 2 ^ g3 * b2 = b3 + 9) (h4 : 2 ^ g4 * b3 = b4 + 27)
    (h1' : 2 ^ g1 * b0' = b1' + 1) (h2' : 2 ^ g2 * b1' = b2' + 3)
    (h3' : 2 ^ g3 * b2' = b3' + 9) (h4' : 2 ^ g4 * b3' = b4 + 27) :
    b0 = b0' := by
  have e := slot_identity h1 h2 h3 h4
  have e' := slot_identity h1' h2' h3' h4'
  have hpos : 0 < 2 ^ (g1 + g2 + g3 + g4) := pow_pos (by norm_num) _
  exact Nat.eq_of_mul_eq_mul_left hpos (e.trans e'.symm)

/-- The slot constant is positive and at least 27. -/
theorem slotC_ge (g2 g3 g4 : ℕ) : 27 ≤ slotC g2 g3 g4 := by
  unfold slotC
  exact le_trans (Nat.le_add_right 27 _)
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- Consequently `b4 < 2 ^ G4 * b0` whenever the slot relations hold. -/
theorem b4_lt {b0 b1 b2 b3 b4 g1 g2 g3 g4 : ℕ}
    (h1 : 2 ^ g1 * b0 = b1 + 1)
    (h2 : 2 ^ g2 * b1 = b2 + 3)
    (h3 : 2 ^ g3 * b2 = b3 + 9)
    (h4 : 2 ^ g4 * b3 = b4 + 27) :
    b4 < 2 ^ (g1 + g2 + g3 + g4) * b0 := by
  rw [slot_identity h1 h2 h3 h4]
  have := slotC_ge g2 g3 g4
  omega

end AffineSlotIdentity
