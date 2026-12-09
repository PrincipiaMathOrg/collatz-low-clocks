import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.SignedShortcutClock

/-! # Strictly rising endpoints with variable middle order -/

namespace CollatzConjecture

open Function

/-- Every nonempty prefix and suffix has strict homogeneous gain. -/
def ShortcutStrictRecordBridge (h n : ℕ) : Prop :=
  (∀ i, 0 < i → i ≤ h → 2^i < (3 : ℕ)^shortcutOddCount i n) ∧
    ∀ i < h, 2^(h-i) < (3 : ℕ)^shortcutOddCount (h-i) (shortcutStep^[i] n)

private theorem strict_bridge_gain_add {a b n : ℕ}
    (ha : 2^a < (3 : ℕ)^shortcutOddCount a n)
    (hb : 2^b < (3 : ℕ)^shortcutOddCount b (shortcutStep^[a] n)) :
    2^(a+b) < (3 : ℕ)^shortcutOddCount (a+b) n := by
  rw [pow_add (2 : ℕ), shortcutOddCount_add, pow_add (3 : ℕ)]
  exact (Nat.mul_lt_mul_of_pos_right ha (by positivity)).trans_le (Nat.mul_le_mul_left _ hb.le)

/-- The strict bridge property composes at the actual intermediate state. -/
theorem shortcutStrictRecordBridge_add {h k n : ℕ}
    (hh : ShortcutStrictRecordBridge h n)
    (hk : ShortcutStrictRecordBridge k (shortcutStep^[h] n)) :
    ShortcutStrictRecordBridge (h+k) n := by
  by_cases hz : h = 0
  · subst h
    simpa using hk
  by_cases hw : k = 0
  · subst k
    simpa using hh
  constructor
  · intro i hi hib
    by_cases hg : i ≤ h
    · exact hh.1 i hi hg
    · have H := strict_bridge_gain_add (hh.1 h (by omega) le_rfl)
        (hk.1 (i-h) (by omega) (by omega))
      simpa only [Nat.add_sub_of_le (show h ≤ i by omega)] using H
  · intro i hi
    by_cases hg : h ≤ i
    · have hstate : shortcutStep^[i-h] (shortcutStep^[h] n) = shortcutStep^[i] n := by
        rw [← iterate_add_apply, Nat.sub_add_cancel hg]
      have H := hk.2 (i-h) (by omega)
      simpa only [hstate, show k-(i-h)=h+k-i by omega] using H
    · have hstate : shortcutStep^[h-i] (shortcutStep^[i] n) = shortcutStep^[h] n := by
        rw [← iterate_add_apply, Nat.sub_add_cancel (show i ≤ h by omega)]
      have H := strict_bridge_gain_add (hh.2 i (by omega))
        (by simpa only [hstate] using hk.1 k (by omega) le_rfl)
      simpa only [show h-i+k=h+k-i by omega] using H

private theorem bridge_count_add_pow_of_le {h i n : ℕ} (hi : i ≤ h) (q : ℕ) :
    shortcutOddCount i (n+2^h*q) = shortcutOddCount i n := by
  have hp : (2 : ℕ)^h = 2^i*2^(h-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hp, mul_assoc, shortcutOddCount_add_pow]

private theorem bridge_suffix_count {h i n : ℕ} (hi : i ≤ h) :
    shortcutOddCount (h-i) (shortcutStep^[i] n) =
      shortcutOddCount h n - shortcutOddCount i n := by
  have hd := shortcutOddCount_add i (h-i) n
  rw [Nat.add_sub_of_le hi] at hd
  omega

/-- Lifting a complete binary residue retains all prefix and suffix gains. -/
theorem shortcutStrictRecordBridge_add_pow {h n : ℕ}
    (H : ShortcutStrictRecordBridge h n) (q : ℕ) : ShortcutStrictRecordBridge h (n+2^h*q) := by
  constructor
  · intro i hi hg
    rw [bridge_count_add_pow_of_le hg]
    exact H.1 i hi hg
  · intro i hi
    rw [bridge_suffix_count hi.le, bridge_count_add_pow_of_le le_rfl,
      bridge_count_add_pow_of_le hi.le, ← bridge_suffix_count hi.le]
    exact H.2 i hi

/-- The actual five-step word OOEOO begins at exactly this binary class. -/
theorem shortcutStrictRecordBridge_five (q : ℕ) :
    ShortcutStrictRecordBridge 5 (27+2^5*q) ∧ shortcutOddCount 5 (27+2^5*q) = 4 := by
  refine ⟨shortcutStrictRecordBridge_add_pow ?_ q, ?_⟩
  · constructor
    · intro i hi hg
      interval_cases i <;> decide
    · intro i hi
      interval_cases i <;> decide
  · rw [shortcutOddCount_add_pow]
    decide

/-- The actual six-step word OOEOOO begins at exactly this binary class. -/
theorem shortcutStrictRecordBridge_six (q : ℕ) :
    ShortcutStrictRecordBridge 6 (27+2^6*q) ∧ shortcutOddCount 6 (27+2^6*q) = 5 := by
  refine ⟨shortcutStrictRecordBridge_add_pow ?_ q, ?_⟩
  · constructor
    · intro i hi hg
      interval_cases i <;> decide
    · intro i hi
      interval_cases i <;> decide
  · rw [shortcutOddCount_add_pow]
    decide

private theorem shortcut_lt_iterate_of_bridge_gain {i n : ℕ}
    (hn : 0 < n) (H : 2^i < (3 : ℕ)^shortcutOddCount i n) :
    n < shortcutStep^[i] n := by
  rw [← shortcutSlope_eq_three_pow] at H
  exact Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_lt_mul_of_pos_right H hn).trans_le (shortcutSlope_mul_le_shortcutIterate i n))

/-- On a genuine shortcut path every interior height of a strict bridge
lies strictly between the two endpoints. -/
theorem shortcutStrictRecordBridge_interior_height {h n i : ℕ}
    (hn : 0 < n) (H : ShortcutStrictRecordBridge h n) (hi : 0 < i) (hh : i < h) :
    n < shortcutStep^[i] n ∧ shortcutStep^[i] n < shortcutStep^[h] n := by
  have hlo := shortcut_lt_iterate_of_bridge_gain hn (H.1 i hi hh.le)
  refine ⟨hlo, ?_⟩
  have H' := shortcut_lt_iterate_of_bridge_gain (hn.trans hlo) (H.2 i hh)
  simpa only [← iterate_add_apply, Nat.sub_add_cancel hh.le] using H'

/-- The two orders have the same clock and odd count and different
exact affine numerators. -/
theorem shortcutRecordBridge_two_order_affine (q : ℕ) :
    (shortcutOddCount 11 (667+2^11*q) = 9 ∧
      2^11*shortcutStep^[11] (667+2^11*q) = 3^9*(667+2^11*q)+29839) ∧
    (shortcutOddCount 11 (1051+2^11*q) = 9 ∧
      2^11*shortcutStep^[11] (1051+2^11*q) = 3^9*(1051+2^11*q)+28687) := by
  have hc₁ : shortcutOddCount 11 667 = 9 := by decide
  have hc₂ : shortcutOddCount 11 1051 = 9 := by decide
  have hy₁ : shortcutStep^[11] 667 = 6425 := by decide
  have hy₂ : shortcutStep^[11] 1051 = 10115 := by decide
  rw [shortcutOddCount_add_pow, shortcutOddCount_add_pow, hc₁, hc₂,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow, hc₁, hc₂, hy₁, hy₂]
  constructor <;> constructor
  · rfl
  · omega
  · rfl
  · omega

#print axioms shortcutStrictRecordBridge_add
#print axioms shortcutStrictRecordBridge_add_pow
#print axioms shortcutStrictRecordBridge_five
#print axioms shortcutStrictRecordBridge_six
#print axioms shortcutStrictRecordBridge_interior_height
#print axioms shortcutRecordBridge_two_order_affine

end CollatzConjecture
