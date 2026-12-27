import Mathlib

/-!
# Signed seed: H-scale / CRT modulus interface, slice 8

Part `lean-3df49b84d0fd`, staged remainder after
`SignedSeedDonorCore` landed (note `n-ca0dd0a90a`).

Scale interface: `H ≥ 4m` gives `m ≤ H / 4` and margin
room at scale `H`; coprime CRT moduli stay coprime under
products; a cofactor dividing both moduli divides their
gcd; wallet margin scales with `H`.  Concrete seed values
are not proved here.

Explicit remaining, not proved here: `H ≥ 4m` CRT
instantiation on the concrete seed, seed/donor
verification, Source guard, H1 cofinal purchase toward
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace SignedSeedScaleCore

/-- Scale room: `4m ≤ H` gives `m ≤ H / 4`. -/
theorem scale_room {m H : ℝ} (h : 4 * m ≤ H) : m ≤ H / 4 := by
  linarith

/-- Margin at scale: wallet at least `H / 4` exceeds `m`
when `4m < H`. -/
theorem margin_at_scale {m H w : ℝ} (h : 4 * m < H)
    (hw : H / 4 ≤ w) : m < w := by linarith

/-- Coprime moduli: product coprime to a third modulus. -/
theorem coprime_product {a b c : ℕ} (ha : Nat.Coprime a c)
    (hb : Nat.Coprime b c) : Nat.Coprime (a * b) c :=
  Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩

/-- A common divisor of two moduli divides their gcd. -/
theorem dvd_gcd {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ Nat.gcd a b :=
  Nat.dvd_gcd ha hb

/-- Cofactor bound: a positive divisor is at most the
number it divides. -/
theorem cofactor_le {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    d ≤ n :=
  Nat.le_of_dvd hn hd

/-- Wallet margin scales linearly with horizon. -/
theorem margin_scale {w m k : ℝ} (hk : 0 ≤ k) (hw : m ≤ w) :
    k * m ≤ k * w :=
  mul_le_mul_of_nonneg_left hw hk

/-- Fourfold horizon room in naturals. -/
theorem fourfold_room {m H : ℕ} (h : 4 * m ≤ H) : m ≤ H := by
  omega

end SignedSeedScaleCore
