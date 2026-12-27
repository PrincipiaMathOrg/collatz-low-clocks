import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity
import Collatz.Community.Ledger.UnequalClockUpperArm
import Collatz.Community.Ledger.UnequalClockSize
import Collatz.Community.Ledger.UnequalClockNonfall

/-!
# The unbounded halving family is nonempty at every height (n-4ee0ace044 §4)

For every `h` and `r ≥ 1` there is `w > 0` with `2^h w ≡ 17 (mod 243)` and
`3^(h+2) w ≡ 1 + 2^r (mod 2^(r+1))` (`exists_w`, by CRT). Then `v = 2^h w ≡ 2 (mod 3)` and
`v₂(X) = r` exactly for `X = 3^(h+2) w - 1`. With `r` the least clock (`h ≥ 75`), every
height carries a member on which the upper arm reaches `X/2^r` at step `h+4+r` and the
start `N₂ = 2^(h-2) w - 1` does not fall through the clock (`family_nonempty`).
-/

namespace CollatzConjecture.UnequalClockNonempty

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm
  CollatzConjecture.UnequalClockSize CollatzConjecture.UnequalClockNonfall

theorem inv_exists {a n : ℕ} (h : Nat.Coprime a n) (hn : 1 < n) : ∃ m, a * m % n = 1 := by
  refine ⟨a ^ (Nat.totient n - 1), ?_⟩
  have ht : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have e : a * a ^ (Nat.totient n - 1) = a ^ Nat.totient n := by
    rw [← pow_succ']; congr 1; omega
  rw [e]
  have := Nat.ModEq.pow_totient h
  unfold Nat.ModEq at this
  rw [this]; exact Nat.mod_eq_of_lt hn

theorem exists_w (h r : ℕ) (hr : 1 ≤ r) :
    ∃ w, 0 < w ∧ 2 ^ h * w % 243 = 17 ∧ 3 ^ (h + 2) * w % 2 ^ (r + 1) = 1 + 2 ^ r := by
  obtain ⟨m1, hm1⟩ := inv_exists
    (Nat.Coprime.pow_left h (by norm_num : Nat.Coprime 2 243)) (by norm_num : 1 < 243)
  have hP : 1 < 2 ^ (r + 1) := Nat.one_lt_two_pow (by omega)
  obtain ⟨m2, hm2⟩ := inv_exists
    (Nat.Coprime.pow (h + 2) (r + 1) (by norm_num : Nat.Coprime 3 2)) hP
  let c := Nat.chineseRemainder (Nat.Coprime.pow_right (r + 1) (by norm_num : Nat.Coprime 243 2))
    (17 * m1) ((1 + 2 ^ r) * m2)
  refine ⟨c.1 + 243 * 2 ^ (r + 1), by positivity, ?_, ?_⟩
  · have hc : (c.1 + 243 * 2 ^ (r + 1)) % 243 = (17 * m1) % 243 := by
      rw [Nat.add_mul_mod_self_left]; exact c.2.1
    have h1 : 2 ^ h * (c.1 + 243 * 2 ^ (r + 1)) ≡ 2 ^ h * (17 * m1) [MOD 243] :=
      Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    rw [h1, show 2 ^ h * (17 * m1) = 17 * (2 ^ h * m1) by ring, Nat.mul_mod, hm1]
    all_goals norm_num
  · have hc : (c.1 + 243 * 2 ^ (r + 1)) % 2 ^ (r + 1) = ((1 + 2 ^ r) * m2) % 2 ^ (r + 1) := by
      rw [show 243 * 2 ^ (r + 1) = 2 ^ (r + 1) * 243 by ring, Nat.add_mul_mod_self_left]
      exact c.2.2
    have h1 : 3 ^ (h + 2) * (c.1 + 243 * 2 ^ (r + 1)) ≡ 3 ^ (h + 2) * ((1 + 2 ^ r) * m2)
        [MOD 2 ^ (r + 1)] := Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    have hlt : 1 + 2 ^ r < 2 ^ (r + 1) := by
      have : 1 < 2 ^ r := Nat.one_lt_two_pow (by omega)
      rw [pow_succ]; omega
    rw [h1, show 3 ^ (h + 2) * ((1 + 2 ^ r) * m2) = (1 + 2 ^ r) * (3 ^ (h + 2) * m2) by ring,
      Nat.mul_mod, hm2, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
    all_goals norm_num

theorem valuation {h r w : ℕ} (hw : 3 ^ (h + 2) * w % 2 ^ (r + 1) = 1 + 2 ^ r) :
    2 ^ r ∣ 3 ^ (h + 2) * w - 1 ∧ ¬ 2 ^ (r + 1) ∣ 3 ^ (h + 2) * w - 1 := by
  have hd := Nat.div_add_mod (3 ^ (h + 2) * w) (2 ^ (r + 1))
  rw [hw] at hd
  set q := 3 ^ (h + 2) * w / 2 ^ (r + 1)
  have e1 : 2 ^ (r + 1) * q = 2 * (2 ^ r * q) := by ring
  have hX : 3 ^ (h + 2) * w - 1 = 2 ^ r * (2 * q + 1) := by
    rw [show 2 ^ r * (2 * q + 1) = 2 * (2 ^ r * q) + 2 ^ r by ring]; omega
  refine ⟨⟨2 * q + 1, hX⟩, ?_⟩
  rintro ⟨u, hu⟩
  rw [hX, pow_succ] at hu
  have h2 : 0 < 2 ^ r := by positivity
  have : 2 * q + 1 = 2 * u := by
    apply Nat.eq_of_mul_eq_mul_left h2; rw [hu]; ring
  omega

/-- **Every height carries a member of the family.** -/
theorem family_nonempty (h : ℕ) (hh : 75 ≤ h) :
    ∃ w r, 0 < w ∧ 2 ^ h * w % 243 = 17 ∧ r < h ∧ 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r) ∧
      2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h) ∧
      2 ^ r ∣ 3 ^ (h + 2) * w - 1 ∧ ¬ 2 ^ (r + 1) ∣ 3 ^ (h + 2) * w - 1 ∧
      T^[h + 4 + r] ((16 * (2 ^ h * w) - 5) / 3) = (3 ^ (h + 2) * w - 1) / 2 ^ r ∧
      ∀ i ≤ r, 2 ^ (h - 2) * w ≤ T^[i + (h - 2)] (2 ^ (h - 2) * w - 1) := by
  obtain ⟨r, hr, hmin, hrh⟩ := least_clock h hh
  have hr1 : 1 ≤ r := by
    by_contra h0
    have h0' : r = 0 := by omega
    subst h0'
    rw [add_zero] at hr
    have : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
    have : 0 < 3 ^ h := by positivity
    omega
  obtain ⟨w, hw, h243, h2⟩ := exists_w h r hr1
  obtain ⟨hd, hnd⟩ := valuation h2
  have hv : 2 ^ h * w % 3 = 2 := by omega
  exact ⟨w, r, hw, h243, hrh, hr, hmin, hd, hnd, upper_arm hw hv hd,
    fun i hi => nonfall_N2 (by omega) hw hrh hd hi⟩

end CollatzConjecture.UnequalClockNonempty
