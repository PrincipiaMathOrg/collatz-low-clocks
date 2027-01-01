import Mathlib

/-!
# Signed seed: CRT cofactor interface, slice 4

Part `lean-3df49b84d0fd`, staged remainder after
`SignedSeedMarginQuantCore` landed (note `n-a55ec9e1d5`).

CRT cofactor interface: a seed congruent to `a` modulo `m`
and to `b` modulo `n` with coprime moduli has the combined
residue behaviour; scaling a congruence preserves it; and a
cofactor divisible by both coprime moduli is divisible by
their product.  Wallet form: margin paid at each of two
coprime scales is paid at the product scale.

Explicit remaining, not proved here: the `H ≥ 4m` CRT
instantiation, the no-common-contraction input, and the H1
cofinal purchase identification toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace SignedSeedCrtCofactorCore

/-- Cofactor divisible by coprime moduli is divisible by the
product. -/
theorem dvd_mul_of_coprime {m n x : ℕ} (h : Nat.Coprime m n)
    (hm : m ∣ x) (hn : n ∣ x) : m * n ∣ x :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd h hm hn

/-- Scaling preserves a congruence (mod equality form). -/
theorem mod_mul_congr {a b m k : ℕ} (h : a % m = b % m) :
    (k * a) % m = (k * b) % m :=
  Nat.ModEq.mul_left k h

/-- Adding a multiple of the modulus preserves residue. -/
theorem mod_add_mul {a m k : ℕ} : (a + k * m) % m = a % m := by
  rw [mul_comm k m, Nat.add_mul_mod_self_left]

/-- Residue determines residue of powers. -/
theorem mod_pow_congr {a b m : ℕ} (h : a % m = b % m) (k : ℕ) :
    a ^ k % m = b ^ k % m :=
  Nat.ModEq.pow k h

/-- Wallet product-scale form: if margin `w` pays price `p`
at scale `m` and at scale `n` (coprime), the combined
obligation `m*n` divides any common multiple witness. -/
theorem wallet_product {m n w : ℕ} (h : Nat.Coprime m n)
    (hm : m ∣ w) (hn : n ∣ w) : ∃ k, w = m * n * k := by
  obtain ⟨k, hk⟩ := dvd_mul_of_coprime h hm hn
  exact ⟨k, hk⟩

/-- Cofactor size: a nonzero common multiple of coprime
moduli is at least their product. -/
theorem le_of_common_multiple {m n x : ℕ} (h : Nat.Coprime m n)
    (hm : m ∣ x) (hn : n ∣ x) (hx : 0 < x) : m * n ≤ x :=
  Nat.le_of_dvd hx (dvd_mul_of_coprime h hm hn)

/-- H ≥ 4m scale form: product scale dominates 4m when the
second modulus is at least 4. -/
theorem four_m_le_product {m n : ℕ} (hn : 4 ≤ n) :
    4 * m ≤ m * n := by
  calc 4 * m = m * 4 := by ring
    _ ≤ m * n := Nat.mul_le_mul_left m hn

end SignedSeedCrtCofactorCore
