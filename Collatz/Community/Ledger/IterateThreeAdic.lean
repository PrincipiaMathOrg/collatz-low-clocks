import Mathlib
import Collatz.Community.Ledger.InverseTreeAverage
import Collatz.Community.Ledger.PreimageCounts

/-! # The iterates forget the start modulo powers of three

`T = shortcutStep`. The first `L` parities of `m` depend on `m` modulo `2^L` (Terras). Once these
`L` steps contain `j` odd ones, the residue of `T^L m` modulo `3^j` depends on those parities
only: for `m' = m + 2^L d` the affine formula `T^L m' = T^L m + 3^e d`
(`InverseTreeAverage.iterate_add`) has `3^j ∣ 3^e`.

* `iterate_mod_three_pow`: `m ≡ m' (mod 2^L)` and `j ≤ e` give `T^L m ≡ T^L m' (mod 3^j)`;
* `iterate_mod_three_pow_mod`: `T^L m ≡ T^L (m mod 2^L) (mod 3^j)`;
* modulo `3` the residue is explicit: an odd step lands in the class `2`
  (`shortcutStep_mod_three_of_odd`), an even step doubles the class
  (`shortcutStep_mod_three_of_even`), so `g` even steps after an odd one give `2^(g+1)`:
  the class is `2` for `g` even and `1` for `g` odd (`iterate_mod_three_eq`). -/

namespace CollatzConjecture.IterateThreeAdic

open CollatzConjecture Finset TerrasBadCount

theorem iterate_mod_three_pow_of_le {L m m' j : ℕ} (hle : m ≤ m')
    (h : m % 2 ^ L = m' % 2 ^ L) (hj : j ≤ odd L m) :
    shortcutStep^[L] m % 3 ^ j = shortcutStep^[L] m' % 3 ^ j := by
  have h' : Nat.ModEq (2 ^ L) m m' := h
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 h'
  have hmd : m' = m + 2 ^ L * d := by omega
  have e : 3 ^ odd L m * d = 3 ^ j * (3 ^ (odd L m - j) * d) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  rw [hmd, InverseTreeAverage.iterate_add, e, Nat.add_mul_mod_self_left]

/-- **3-adic memory loss.** Two starts with the same first `L` parities, `j` of them odd, have
`L`-th iterates congruent modulo `3^j`. -/
theorem iterate_mod_three_pow {L m m' j : ℕ} (h : m % 2 ^ L = m' % 2 ^ L)
    (hj : j ≤ odd L m) : shortcutStep^[L] m % 3 ^ j = shortcutStep^[L] m' % 3 ^ j := by
  rcases le_total m m' with hle | hle
  · exact iterate_mod_three_pow_of_le hle h hj
  · have ho : odd L m' = odd L m := PreimageCounts.odd_congr h.symm
    have hj' : j ≤ odd L m' := by
      rw [ho]
      exact hj
    exact (iterate_mod_three_pow_of_le hle h.symm hj').symm

theorem iterate_mod_three_pow_mod {L m j : ℕ} (hj : j ≤ odd L m) :
    shortcutStep^[L] m % 3 ^ j = shortcutStep^[L] (m % 2 ^ L) % 3 ^ j :=
  iterate_mod_three_pow (Nat.mod_mod m (2 ^ L)).symm hj

/-- An odd step lands in the class `2` modulo `3`. -/
theorem shortcutStep_mod_three_of_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n % 3 = 2 := by
  have h1 := two_mul_shortcutStep_of_mod_two_eq_one h
  omega

/-- An even step doubles the class modulo `3`. -/
theorem shortcutStep_mod_three_of_even {n : ℕ} (h : n % 2 = 0) :
    shortcutStep n % 3 = 2 * n % 3 := by
  have h1 := two_mul_shortcutStep_of_mod_two_eq_zero h
  omega

/-- After an odd step followed by `g` even steps the value is `2^(g+1)` modulo `3`. -/
theorem iterate_mod_three_of_gap {n i : ℕ} (hodd : shortcutStep^[i] n % 2 = 1) :
    ∀ g, (∀ t, i < t → t < i + 1 + g → shortcutStep^[t] n % 2 = 0) →
      shortcutStep^[i + 1 + g] n % 3 = 2 ^ (g + 1) % 3 := by
  intro g
  induction g with
  | zero =>
    intro _
    have h1 : shortcutStep^[i + 1] n % 3 = 2 := by
      rw [Function.iterate_succ_apply']
      exact shortcutStep_mod_three_of_odd hodd
    have h2 : (2 : ℕ) ^ (0 + 1) % 3 = 2 := by norm_num
    exact h1.trans h2.symm
  | succ g ih =>
    intro hev
    have hx : shortcutStep^[i + 1 + g] n % 3 = 2 ^ (g + 1) % 3 :=
      ih fun t h1 h2 => hev t h1 (by omega)
    have hxe : shortcutStep^[i + 1 + g] n % 2 = 0 := hev (i + 1 + g) (by omega) (by omega)
    have h1 : shortcutStep^[i + 1 + g + 1] n % 3 = 2 * shortcutStep^[i + 1 + g] n % 3 := by
      rw [Function.iterate_succ_apply']
      exact shortcutStep_mod_three_of_even hxe
    have hp : (2 : ℕ) ^ (g + 1 + 1) = 2 * 2 ^ (g + 1) := by ring
    have h2 : 2 * shortcutStep^[i + 1 + g] n % 3 = 2 ^ (g + 1 + 1) % 3 := by omega
    exact h1.trans h2

theorem two_pow_succ_mod_three (g : ℕ) : 2 ^ (g + 1) % 3 = if g % 2 = 0 then 2 else 1 := by
  induction g with
  | zero => decide
  | succ g ih =>
    have hp : (2 : ℕ) ^ (g + 1 + 1) = 2 * 2 ^ (g + 1) := by ring
    rw [hp]
    split_ifs at ih ⊢ <;> omega

/-- After an odd step followed by `g` even steps the class modulo `3` is `2` for `g` even and
`1` for `g` odd. -/
theorem iterate_mod_three_eq {n i g : ℕ} (hodd : shortcutStep^[i] n % 2 = 1)
    (hev : ∀ t, i < t → t < i + 1 + g → shortcutStep^[t] n % 2 = 0) :
    shortcutStep^[i + 1 + g] n % 3 = if g % 2 = 0 then 2 else 1 := by
  rw [iterate_mod_three_of_gap hodd g hev, two_pow_succ_mod_three]

end CollatzConjecture.IterateThreeAdic
