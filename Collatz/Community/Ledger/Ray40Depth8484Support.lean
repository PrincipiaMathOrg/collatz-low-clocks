import Collatz.Community.Ledger.Ray40PricedSelectorFork

/-! # Ray-40 depth-8484 original-wallet support, from the depth-8480 fork

Part lean-e86872c1d0b0 asked for old-wallet support on the ray-40 cylinder `terminal v % 2^8484 = 1`
(n-1ebc5fd1e9). `Ray40PricedSelectorFork.old_support_8480` (@uimspeedrun, from n-b4d38f74c0) covers the larger
cylinder `terminal v % 2^8480 = 1`; this file records the inclusion of residue cylinders and the depth-8484
corollary, so the packed two-stage replay is not needed for the support statement. -/

namespace CollatzConjecture.Ray40Depth8484Support
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old)
open ThreeLowPairRank (Q)

/-- Residue cylinders of `1` are nested: `x ≡ 1 (mod 2^b)` gives `x ≡ 1 (mod 2^a)` for `1 ≤ a ≤ b`. -/
theorem cylinder_mono {x a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (h : x % 2^b = 1) : x % 2^a = 1 := by
  have hd : 2^a ∣ 2^b := Nat.pow_dvd_pow 2 hab
  have h1 : 1 < 2^a := Nat.one_lt_two_pow (by omega)
  rw [← Nat.mod_mod_of_dvd x hd, h]
  exact Nat.mod_eq_of_lt h1

/-- Original-wallet support on the ray-40 depth-8484 cylinder. -/
theorem old_support_8484 (v : ℕ) (phase : terminal v % 2^8484 = 1) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ y, 0 < y → y % 9 = 1 → old y < old (buyer v) → Q P y) → Q P (buyer v) :=
  Ray40PricedSelectorFork.old_support_8480 v (cylinder_mono (by norm_num) (by norm_num) phase)

#print axioms old_support_8484

end CollatzConjecture.Ray40Depth8484Support
