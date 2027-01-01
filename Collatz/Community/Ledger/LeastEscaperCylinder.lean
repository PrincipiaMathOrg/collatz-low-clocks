import Mathlib
import Collatz.Community.Ledger.DescentIff

/-!
# The least escaper's residue mod `2^L`, `L = ⌊log₃ a⌋`, has every prefix odd-heavy

`T = shortcutStep`. Let `a` be the least positive start outside a `T`-invariant property.
If `3^L ≤ a`, then for every `t ≤ L`, `2^t < 2·3^(oddCount t (a mod 2^L))`: the residue
`a mod 2^L` lies in the set of residues whose coefficient stopping time exceeds `L`
(up to one step at each prefix).
-/

namespace CollatzConjecture.LeastEscaperCylinder

open Function CollatzConjecture.SignedPrefixGate

theorem oc_le : ∀ (t x : ℕ), oddCount t x ≤ t
  | 0, x => by simp [oddCount]
  | t + 1, x => by
    rw [CylinderBlockMoments.oc_succ]
    have h1 := oc_le t (shortcutStep x)
    have h2 := Nat.mod_lt x (show 0 < 2 by norm_num)
    omega

theorem oc_mod_le {t L : ℕ} (ht : t ≤ L) (x : ℕ) :
    oddCount t (x % 2 ^ L) = oddCount t x := by
  have hx : x = x % 2 ^ L + 2 ^ t * (2 ^ (L - t) * (x / 2 ^ L)) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht]
    exact (Nat.mod_add_div x _).symm
  conv_rhs => rw [hx]
  rw [ShortWordCollision.oddCount_add_mul]

theorem least_mem_prefix {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a : ℕ}
    (ha : 0 < a) (hna : ¬ P a) (hmin : ∀ y, 0 < y → y < a → P y) {L : ℕ} (hL : 3 ^ L ≤ a)
    (t : ℕ) (ht : t ≤ L) : 2 ^ t < 2 * 3 ^ (oddCount t (a % 2 ^ L)) := by
  rw [oc_mod_le ht]
  apply LeastEscaperRecord.least_prefix inv ha hna hmin t
  calc 3 ^ oddCount t a ≤ 3 ^ L :=
        Nat.pow_le_pow_right (by norm_num) ((oc_le t a).trans ht)
    _ ≤ a := hL

end CollatzConjecture.LeastEscaperCylinder
