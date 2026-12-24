/- Ray-40 caller representation (lean-b7f96923e56b).
   Classification n-0b16f3c3b0. Standalone, no imports.

   Explicit affine identity: the post-boundary family
   B(z) = 5576921113398906744762130 + 2^69 * 3^9 * z
   is exactly the Row314Ray40ThreeGates caller value
   27023769890578 + 21134460321792 * t
   at t(z) = 263878094281 + 2^39 * z.
   Also B(z) has parent form 82 + 288 * h(z) with h(z) % 8 = 6,
   and t(z) is odd.  Membership/rank/Funded links at actual
   buyers remain explicit unproved inputs; no callback is
   discharged by this identity alone. -/
namespace Row314Ray40CallerRepresentation

/-- Ray-40 caller value at parameter `t`. -/
def callerValue (t : Nat) : Nat :=
  27023769890578 + 21134460321792 * t

/-- Post-boundary family parameter. -/
def tOf (z : Nat) : Nat :=
  263878094281 + 2 ^ 39 * z

/-- Post-boundary family value. -/
def B (z : Nat) : Nat :=
  5576921113398906744762130 + 2 ^ 69 * 3 ^ 9 * z

/-- Parent index in `B = 82 + 288 * h`. -/
def hOf (z : Nat) : Nat :=
  19364309421523981752646 + 40343029289202789384192 * z

theorem B_eq_callerValue (z : Nat) : B z = callerValue (tOf z) := by
  unfold B callerValue tOf
  omega

theorem B_eq_parent (z : Nat) : B z = 82 + 288 * hOf z := by
  unfold B hOf
  omega

theorem hOf_mod_eight (z : Nat) : hOf z % 8 = 6 := by
  unfold hOf
  omega

theorem tOf_odd (z : Nat) : tOf z % 2 = 1 := by
  unfold tOf
  omega

theorem B_pos (z : Nat) : 0 < B z := by
  unfold B
  omega

/-- Any predicate on caller values transports to `B z` at `tOf z`;
    in particular a Funded/Remaining antecedent stated at the
    caller value is non-vacuous on this family once proved at
    `tOf z`.  The antecedent itself is not proved here. -/
theorem predicate_transport {P : Nat -> Prop} (z : Nat)
    (h : P (callerValue (tOf z))) : P (B z) := by
  rw [B_eq_callerValue]
  exact h

end Row314Ray40CallerRepresentation

#print axioms Row314Ray40CallerRepresentation.B_eq_callerValue
#print axioms Row314Ray40CallerRepresentation.B_eq_parent
#print axioms Row314Ray40CallerRepresentation.predicate_transport
