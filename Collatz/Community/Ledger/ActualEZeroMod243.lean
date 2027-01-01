import Mathlib

/-!
# Modulo-243 residue forced by an actual e = 0 join

This is a necessary congruence obtained from the exact quotient identity and
the sparse-parent congruence. It is purely arithmetic: it does not assume a
fixed word or any size bound.
-/

namespace ActualEZeroMod243

/-- The exact e = 0 quotient and the parent congruence force the beta residue
modulo 243, once the power of three is divisible by 243. -/
theorem beta_residue
    (h m s a w beta : ℕ)
    (ha : 5 ≤ a)
    (hgap : 3 ^ a < 2 ^ (m + s))
    (hparent : Nat.ModEq 243 (2 ^ h * w) 17)
    (hquot : w * (2 ^ (m + s) - 3 ^ a) = 2 ^ s + beta) :
    Nat.ModEq 243 (2 ^ h * (2 ^ s + beta)) (17 * 2 ^ (m + s)) := by
  have hdiv243 : 243 ∣ 3 ^ a := by
    exact dvd_trans (by norm_num : 243 ∣ 3 ^ 5) (Nat.pow_dvd_pow 3 ha)
  have h3mod : 3 ^ a % 243 = 0 := Nat.mod_eq_zero_of_dvd hdiv243
  have hsum : 2 ^ (m + s) = (2 ^ (m + s) - 3 ^ a) + 3 ^ a := by
    omega
  have hgapMod :
      (2 ^ (m + s) - 3 ^ a) % 243 = (2 ^ (m + s)) % 243 := by
    rw [hsum, Nat.add_mod, h3mod]
    simp
  have hparent' : (2 ^ h * w) % 243 = 17 % 243 := hparent
  change (2 ^ h * (2 ^ s + beta)) % 243 =
    (17 * 2 ^ (m + s)) % 243
  calc
    (2 ^ h * (2 ^ s + beta)) % 243
        = (2 ^ h * (w * (2 ^ (m + s) - 3 ^ a))) % 243 := by
            rw [← hquot]
    _ = ((2 ^ h * w) * (2 ^ (m + s) - 3 ^ a)) % 243 := by
          congr 1
          ring
    _ = (((2 ^ h * w) % 243) *
          ((2 ^ (m + s) - 3 ^ a) % 243)) % 243 := by
          rw [Nat.mul_mod]
    _ = ((17 % 243) * ((2 ^ (m + s)) % 243)) % 243 := by
          rw [hparent', hgapMod]
    _ = (17 * 2 ^ (m + s)) % 243 := by
          simp [Nat.mul_mod]

end ActualEZeroMod243
