import Mathlib

/-!
# Shield certificate R, w = 1614 mod 262144, s18: abstract core

Part `lean-845f929520fb`.  Exact affine family
arithmetic for the s18 Shield class: for every
`t ≥ 0`, `w = 1614 + 262144 * t` and
`c_R(w) = 257499315475717126546
  + 2334271768138930329792 * w`, with the closed form
in `t`, positivity, strict monotonicity in `t`, and
the Shield/old-rank interface.

Explicit remaining, not proved here: the
`b81_69[0]` gate, CheapSix caller, SixDonor ticket
and LegacyH1 seed identification giving
`Shield c_R(w)`, and the meetings/rank/Live links
toward `Row314Ray40ThreeGates.Remaining` /
`open_steps_iff`, `noDivergentOrbit` and
`noNontrivialCycle` (`B` is not Live).  Collatz is
not proved.
-/

namespace ShieldS18Core

/-- The affine centre `c_R(w)` of the s18 class. -/
def cR (w : ℕ) : ℕ :=
  257499315475717126546 + 2334271768138930329792 * w

/-- Closed form on the class `w = 1614 + 262144 t`,
valid for every `t`. -/
theorem cR_class (t : ℕ) :
    cR (1614 + 262144 * t) =
      3767772133091709269410834 +
        611915338387011752372994048 * t := by
  unfold cR
  ring

/-- Every member of the class is positive. -/
theorem cR_pos (t : ℕ) : 0 < cR (1614 + 262144 * t) := by
  rw [cR_class]
  omega

/-- The class is strictly increasing in `t`. -/
theorem cR_strictMono :
    StrictMono fun t : ℕ => cR (1614 + 262144 * t) := by
  intro a b hab
  have ha := cR_class a
  have hb := cR_class b
  show cR (1614 + 262144 * a) < cR (1614 + 262144 * b)
  omega

/-- Class members are congruent to `1614` modulo
`262144`, by construction. -/
theorem class_mod (t : ℕ) :
    (1614 + 262144 * t) % 262144 = 1614 := by
  omega

/-- Shield/old interface: if every class member
satisfies the Shield predicate and Shield members
of this form are old-cheaper than their `B`
counterparts, then every class member is
old-cheaper.  The gate/caller/ticket identification
supplying the hypotheses is explicit remaining. -/
theorem old_lt_of_shield {Shield : ℕ → Prop}
    {old B : ℕ → ℕ}
    (hshield : ∀ t : ℕ, Shield (cR (1614 + 262144 * t)))
    (hold : ∀ t : ℕ, Shield (cR (1614 + 262144 * t)) →
      old (cR (1614 + 262144 * t)) <
        old (B (1614 + 262144 * t))) :
    ∀ t : ℕ, old (cR (1614 + 262144 * t)) <
      old (B (1614 + 262144 * t)) :=
  fun t => hold t (hshield t)

end ShieldS18Core
