import Collatz.Community.Ledger.HeavyLockOriginalPrice

/-! # Exact-depth-24 original H1 ray (part lean-b5e25ddc68c7)

On `t = 3028 + 65536*v` the heavy-lock buyer `HeavyLockShieldWitness.buyer t` is the affine
ray `115384843080080722 + 2495937495082991616*v`, the lock value `940 + 6561*q t` has 2-adic
valuation exactly 24, the buyer is Shield, and its original price is the full retained wallet
`K*(2^30*buyer)`. Exact depth 24 makes this ray disjoint from the native depth-25 family. -/

namespace CollatzConjecture.ExactDepth24Ray
open HeavyLockShieldWitness (buyer q)

/-- The lock value on this ray is `2^24` times an odd number. -/
theorem lock_eq (v : ℕ) :
    940+6561*q (3028+65536*v)=2^24*(78338711155+2*847288609443*v) := by
  show 940+6561*(110264380372+66119763456*(3028+65536*v))=_
  ring

theorem form (v : ℕ) :
    buyer (3028+65536*v)=115384843080080722+2495937495082991616*v := by
  show 82+576*(110264380372+66119763456*(3028+65536*v))=_
  ring

theorem depth24 (v : ℕ) : 2^24 ∣ 940+6561*q (3028+65536*v) :=
  ⟨_, lock_eq v⟩

theorem not_depth25 (v : ℕ) : ¬ 2^25 ∣ 940+6561*q (3028+65536*v) := by
  rw [lock_eq v]
  rintro ⟨c, hc⟩
  have h : (2:ℕ)^24*(78338711155+2*847288609443*v)=2^24*(2*c) := by
    rw [hc]; ring
  have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
  omega

theorem hit (v : ℕ) : 4096 ∣ 940+6561*q (3028+65536*v) :=
  (pow_dvd_pow 2 (by norm_num : 12 ≤ 24)).trans (depth24 v)

/-- The exact-depth-24 ray: affine form, exact 2-adic depth 24, original price and Shield. -/
theorem ray (extra : ℕ → Prop) (v : ℕ) :
    buyer (3028+65536*v)=115384843080080722+2495937495082991616*v ∧
    2^24 ∣ 940+6561*q (3028+65536*v) ∧
    ¬ 2^25 ∣ 940+6561*q (3028+65536*v) ∧
    HeavyLockOriginalPrice.cost extra (buyer (3028+65536*v))=
      Row314CostedPointed.K*(2^30*buyer (3028+65536*v)) ∧
    Row314TwoFamilyIndependentFootprints.Shield (buyer (3028+65536*v)) :=
  ⟨form v, depth24 v, not_depth25 v, HeavyLockOriginalPrice.price extra (hit v),
    HeavyLockShieldWitness.shield _⟩

#print axioms ray

end CollatzConjecture.ExactDepth24Ray
