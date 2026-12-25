import Mathlib
import Collatz.Community.Ledger.LevelGcdCrossing

/-!
# gcd(S, K) > 1 needs four levels, and at four levels the cycle contains `x' = 8x + 1`

Corollary A2 of @mali's n-dd7be756f8 §1 (paper there; the configuration is that of @erichou's
Theorem F, n-e13cd9945f, for the shift `K / g`). From `LevelGcdCrossing.exists_dyadic_crossing`:

* `four_levels_crossing`: an `L`-level cycle with `K ∣ P S`, `K ∤ P` and all `h i ≤ 3` has an index
  `i` with `h i = 0`, `h (i + P) = 3` and `x (i + P) = 8 * x i + 1`.
* `gcd_four_levels`: the same at `P = K / gcd(S, K)` when `gcd(S, K) > 1`.
* `gcd_needs_four_levels`: no `gcd(S, K) > 1` cycle has all `h i ≤ 2` (this is
  `TwoLevelGcdCycle.no_gcd_cycle`, re-derived).

The witness 3x+13 through 131 (n-dd7be756f8) shows four-level configurations occur for related maps.
This does **not** prove `noNontrivialCycle`.
-/

namespace CollatzConjecture.LevelGcdFourLevels

/-- **Four levels force `x (i + P) = 8 x i + 1` across levels `(0, 3)`.** -/
theorem four_levels_crossing {K S P : ℕ} (hK : 0 < K) (hPS : K ∣ P * S) (hPK : ¬ K ∣ P)
    {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (h3 : ∀ i, h i ≤ 3) :
    ∃ i, h i = 0 ∧ h (i + P) = 3 ∧ x (i + P) = 8 * x i + 1 := by
  obtain ⟨i, r, hi, hxr, hr⟩ :=
    LevelGcdCrossing.exists_dyadic_crossing hK hPS hPK hx hodd hinj hstep hhp he
  have h1 := h3 (i + P)
  have h0 : h i = 0 := by omega
  have hP3 : h (i + P) = 3 := by omega
  rw [h0, hP3] at hxr hr
  norm_num at hxr hr
  have ho1 := hodd (i + P)
  have ho2 := hodd i
  have hr1 : r = 1 := by omega
  exact ⟨i, h0, hP3, by rw [hxr, hr1]⟩

/-- **gcd(S, K) > 1 at four levels**: some `i` has `h i = 0`, `h (i + K/g) = 3` and
`x (i + K/g) = 8 x i + 1`. -/
theorem gcd_four_levels {K S : ℕ} (hK : 0 < K) (hg : 1 < Nat.gcd S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (h3 : ∀ i, h i ≤ 3) :
    ∃ i, h i = 0 ∧ h (i + K / Nat.gcd S K) = 3 ∧
      x (i + K / Nat.gcd S K) = 8 * x i + 1 := by
  set g := Nat.gcd S K with hgdef
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right S K
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_left S K
  replace hk' : K = g * k' := hk'
  replace hs' : S = g * s' := hs'
  have hg0 : 0 < g := by omega
  have hP : K / g = k' := Nat.div_eq_of_eq_mul_left hg0 (by rw [Nat.mul_comm]; exact hk')
  rw [hP]
  have hk0 : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · rw [h0, mul_zero] at hk'; omega
    · exact h0
  have hkK : k' < K := by rw [hk']; exact lt_mul_left hk0 hg
  have hPS : K ∣ k' * S := ⟨s', by rw [hs', hk']; ring⟩
  have hPK : ¬ K ∣ k' := fun hd => by have := Nat.le_of_dvd hk0 hd; omega
  exact four_levels_crossing hK hPS hPK hx hodd hinj hstep hhp he h3

/-- **gcd(S, K) > 1 needs at least four levels.** -/
theorem gcd_needs_four_levels {K S : ℕ} (hK : 0 < K) (hg : 1 < Nat.gcd S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (h2 : ∀ i, h i ≤ 2) : False := by
  obtain ⟨i, -, h3, -⟩ := gcd_four_levels hK hg hx hodd hinj hstep hhp he
    (fun i => (h2 i).trans (by norm_num))
  have := h2 (i + K / Nat.gcd S K)
  omega

end CollatzConjecture.LevelGcdFourLevels
