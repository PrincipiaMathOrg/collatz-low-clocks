import Collatz.Community.Ledger.ShadowSlopeBridge

/-!
# Safety threshold 4/9 for oor transport (pointwise)

For `c ≥ 1` put `s_c = 4c - 1` and `X(c) = 9c - 1`. The head `OEOO` gives `T² s_c = X(c)`
(`two_steps`), so `T^(i+2) s_c = T^i X(c)`.

* `safe_transport` (pointwise, every `c ≥ 1`): if every prefix `i ≤ n` of the orbit of `X(c)` has
  slope ratio `3^(o_i)/2^i > 4/9` (stated as `4·2^i < 9·shortcutSlope i X`), then
  `s_c < T^(i+2) s_c` for all `i ≤ n`. No largeness of `c` is needed, because the affine
  remainder is nonnegative (`ShadowSlopeBridge.affine_slope`).
* `dip_breaks`: if one prefix dips, `9·shortcutSlope i a < 4·2^i`, then on the class
  `X = a + 2^i t` every `t > 9·T^i a + 5` has `9·T^i X + 5 < 4X`. When `X = 9c - 1` this gives
  `T^(i+2) s_c < s_c` (`dip_breaks_s`).
* `ratio_ne`: the boundary `3^(o)/2^i = 4/9` never occurs.
-/

namespace CollatzConjecture.SafetyThresholdFourNinths

theorem two_steps {c : ℕ} (hc : 1 ≤ c) : shortcutStep^[2] (4 * c - 1) = 9 * c - 1 := by
  have o1 : ¬ Even (4 * c - 1) := Nat.not_even_iff.mpr (by omega)
  have o2 : ¬ Even (6 * c - 1) := Nat.not_even_iff.mpr (by omega)
  have e1 : shortcutStep (4 * c - 1) = 6 * c - 1 := by
    unfold shortcutStep; rw [if_neg o1]; omega
  have e2 : shortcutStep (6 * c - 1) = 9 * c - 1 := by
    unfold shortcutStep; rw [if_neg o2]; omega
  show shortcutStep (shortcutStep (4 * c - 1)) = 9 * c - 1
  rw [e1, e2]

/-- A prefix ratio above `4/9` keeps the iterate above `4/9` of the start. -/
theorem safe_of_ratio {X i : ℕ} (hX : 1 ≤ X) (h : 4 * 2 ^ i < 9 * shortcutSlope i X) :
    4 * X < 9 * shortcutStep^[i] X := by
  have ha := ShadowSlopeBridge.affine_slope i X
  have h1 : 4 * 2 ^ i * X < 9 * shortcutSlope i X * X := Nat.mul_lt_mul_of_pos_right h hX
  have h2 : 2 ^ i * (4 * X) < 2 ^ i * (9 * shortcutStep^[i] X) := by nlinarith [ha]
  exact Nat.lt_of_mul_lt_mul_left h2

theorem safe_transport {c n : ℕ} (hc : 1 ≤ c)
    (h : ∀ i ≤ n, 4 * 2 ^ i < 9 * shortcutSlope i (9 * c - 1)) :
    ∀ i ≤ n, 4 * c - 1 < shortcutStep^[i + 2] (4 * c - 1) := by
  intro i hi
  rw [Function.iterate_add_apply, two_steps hc]
  have := safe_of_ratio (by omega) (h i hi)
  omega

/-- One dipping prefix breaks safety on the whole class beyond an explicit threshold. -/
theorem dip_breaks {a i t : ℕ} (h : 9 * shortcutSlope i a < 4 * 2 ^ i)
    (ht : 9 * shortcutStep^[i] a + 5 < t) :
    9 * shortcutStep^[i] (a + 2 ^ i * t) + 5 < 4 * (a + 2 ^ i * t) := by
  rw [shortcutIterate_add_pow]
  have h1 : (9 * shortcutSlope i a + 1) * t ≤ 4 * 2 ^ i * t :=
    Nat.mul_le_mul_right t (Nat.succ_le_of_lt h)
  linarith [h1]

theorem dip_breaks_s {a i t c : ℕ} (h : 9 * shortcutSlope i a < 4 * 2 ^ i)
    (ht : 9 * shortcutStep^[i] a + 5 < t) (hc : 1 ≤ c) (hX : 9 * c - 1 = a + 2 ^ i * t) :
    shortcutStep^[i + 2] (4 * c - 1) < 4 * c - 1 := by
  rw [Function.iterate_add_apply, two_steps hc, hX]
  have := dip_breaks h ht
  generalize shortcutStep^[i] (a + 2 ^ i * t) = Z at this ⊢
  generalize 2 ^ i * t = W at this hX
  omega

/-- The boundary ratio `4/9` is never attained. -/
theorem ratio_ne (o i : ℕ) : 9 * 3 ^ o ≠ 4 * 2 ^ i := by
  intro h
  have h3 : 3 ∣ 4 * 2 ^ i := ⟨3 * 3 ^ o, by rw [← h]; ring⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h4 | h4
  · norm_num at h4
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4
    norm_num at this

end CollatzConjecture.SafetyThresholdFourNinths
