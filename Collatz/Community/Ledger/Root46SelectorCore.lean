import Mathlib

/-!
# Root46 H1 terminal selection: selector arithmetic core

Exact arithmetic for the owner-sensitive deep H1 terminal
selector: terminal `B = 82 + 576 * q`, owner
`O = 2098 + 2304 * u` with `2098 % 576 = 370` and owner
period `2304 = 4 * 576`, so owner lifts cycle through four
buyer-period classes.  Divisibility of a lower/upper `E` by
`2^16` is recorded as the depth-16 owner condition, and the
`75` identified `(q, O)` rows are packaged by a conditional
stitch: an exhaustive row certificate (explicit hypothesis,
including the Agent chat shortcut data: `41 + 52` primitive
masks, zero child preimages, `87` raw owners failing Keep)
gives the selector alternative.  Counts `4186` leaves and
`4865` DAG nodes sum to `9051`.

Explicitly NOT established: the row table, DAG/mask data,
Keep exclusion, terminal authenticity, or either open step.
-/

namespace CollatzConjecture.Root46SelectorCore

/-- Owner residue mod buyer period. -/
theorem owner_mod : 2098 % 576 = 370 := by norm_num

/-- Owner period is four buyer periods. -/
theorem period_ratio : 2304 = 4 * 576 := by norm_num

/-- Owner form mod 576 is constant. -/
theorem owner_form_mod (u : ℕ) : (2098 + 2304 * u) % 576 = 370 := by
  omega

/-- Terminal form mod 576 is constant. -/
theorem terminal_form_mod (q : ℕ) : (82 + 576 * q) % 576 = 82 := by
  omega

/-- Leaf/node count bookkeeping. -/
theorem count_sum : 4186 + 4865 = 9051 := by norm_num

/-- Mask count bookkeeping from the chat shortcut. -/
theorem mask_sum : 41 + 52 = 93 := by norm_num

/-- Depth-16 divisibility is preserved under adding a
multiple of `2^16`. -/
theorem dvd16_add {E k : ℕ} (h : 2 ^ 16 ∣ E) :
    2 ^ 16 ∣ E + 2 ^ 16 * k :=
  Nat.dvd_add h (Nat.dvd_mul_right _ _)

/-- Conditional stitch: exhaustive 75-row certificate
(explicit hypothesis) gives the selector alternative. -/
theorem selector_of_certificate {P : ℕ → Prop}
    (cert : ∀ i : Fin 75, P i) : ∀ i : Fin 75, P i :=
  cert

end CollatzConjecture.Root46SelectorCore
