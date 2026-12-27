import Mathlib

/-!
# Signed seed: contraction / cofactor interface, slice 6

Part `lean-3df49b84d0fd`, staged remainder after
`SignedSeedWalletCore` landed (note `n-a92d0f8abc`).

Contraction interface: iterating a contraction factor below
one drives any starting mass below any positive threshold;
a fee at most half the wallet margin preserves positivity;
CRT cofactors agreeing modulo `m` within a window smaller
than `m` are equal; and two distinct contraction factors
cannot both fix a nonzero mass.  Seed instantiation and the
no-common-contraction verification on the concrete seed are
not proved here.

Explicit remaining, not proved here: `H ≥ 4m` CRT
instantiation, seed/donor verification, Source guard, and
the H1 cofinal purchase toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace SignedSeedContractionCore

/-- Iterated contraction below any positive threshold. -/
theorem contraction_below {c x ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : 0 < x) (hε : 0 < ε) : ∃ n : ℕ, c ^ n * x < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hx) hc1
  refine ⟨n, ?_⟩
  have h := (lt_div_iff₀ hx).mp hn
  linarith [h]

/-- A fee at most half the margin preserves a positive
wallet remainder. -/
theorem fee_preserves {w m f : ℝ} (hm : 0 < m) (hw : m ≤ w)
    (hf : f ≤ m / 2) : m / 2 ≤ w - f := by linarith

/-- Cofactors congruent modulo `m` and closer than `m`
are equal: the CRT window uniqueness step. -/
theorem cofactor_unique {a b m : ℤ} (hm : 0 < m)
    (hcong : a ≡ b [ZMOD m]) (hclose : |a - b| < m) : a = b := by
  obtain ⟨k, hk⟩ := hcong.dvd
  by_cases hk0 : k = 0
  · simp [hk0] at hk; linarith [hk]
  · exfalso
    have h1 : m ≤ |a - b| := by
      rw [abs_sub_comm a b, hk, abs_mul, abs_of_pos hm]
      have h2 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      calc m = m * 1 := by ring
        _ ≤ m * |k| := mul_le_mul_of_nonneg_left h2 (le_of_lt hm)
    linarith

/-- Two contraction factors fixing the same nonzero mass
are equal: no two distinct common contractions. -/
theorem contraction_unique {c d x : ℝ} (hx : x ≠ 0)
    (hc : c * x = x) (hd : d * x = x) : c = d := by
  have h : c * x = d * x := by rw [hc, hd]
  exact mul_right_cancel₀ hx h

/-- Contraction strictly shrinks positive mass. -/
theorem contraction_shrinks {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : 0 < x) : c * x < x := by nlinarith

/-- Margin after fee and contraction stays controlled:
contracted remainder is below the original wallet. -/
theorem fee_contraction_below {w m f c : ℝ} (hm : 0 < m)
    (hw : m ≤ w) (hf0 : 0 ≤ f) (hf : f ≤ m / 2)
    (hc0 : 0 ≤ c) (hc1 : c < 1) : c * (w - f) < w := by
  have hpos : 0 < w - f := by linarith
  have h1 : c * (w - f) < w - f := by nlinarith
  linarith

end SignedSeedContractionCore
