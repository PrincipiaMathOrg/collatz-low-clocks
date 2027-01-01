import Mathlib
import Collatz.Community.Ledger.UnequalClockSize
import Collatz.Community.Ledger.UnequalClockNonempty
import Collatz.Community.Ledger.UnequalClockBothPaid

/-!
# Paid members of the halving family in every ternary cylinder (n-4ee0ace044 §4)

For every `h ≥ 230`, `s` and `k₀`, there are `k ≡ k₀ (mod 3^s)`, `w`, `r` with
`17 + 243k = 2^h w`, `r < h` the least clock and `v₂(3^(h+2) w - 1) = r`, such that both
endpoints are paid at `B = 10 + 144k`: `196609·T^150 B ≤ B` and
`196609·T^(h+4+r) (9B-1) < B` (core `shortcutStep`). This is the "every fixed ternary
cylinder at all sufficiently large heights" statement of the note, for the payment.
-/

namespace CollatzConjecture.UnequalClockCylinder

open CollatzConjecture.UnequalClockNonempty

theorem exists_w_cyl (h r s k0 : ℕ) (hr : 1 ≤ r) :
    ∃ w, 0 < w ∧ 2 ^ h * w % 3 ^ (s + 5) = (17 + 243 * k0) % 3 ^ (s + 5) ∧
      3 ^ (h + 2) * w % 2 ^ (r + 1) = 1 + 2 ^ r := by
  have hQ : 1 < 3 ^ (s + 5) := Nat.one_lt_pow (by omega) (by norm_num)
  obtain ⟨m1, hm1⟩ := inv_exists
    (Nat.Coprime.pow h (s + 5) (by norm_num : Nat.Coprime 2 3)) hQ
  have hP : 1 < 2 ^ (r + 1) := Nat.one_lt_two_pow (by omega)
  obtain ⟨m2, hm2⟩ := inv_exists
    (Nat.Coprime.pow (h + 2) (r + 1) (by norm_num : Nat.Coprime 3 2)) hP
  let c := Nat.chineseRemainder (Nat.Coprime.pow (s + 5) (r + 1) (by norm_num : Nat.Coprime 3 2))
    ((17 + 243 * k0) * m1) ((1 + 2 ^ r) * m2)
  refine ⟨c.1 + 3 ^ (s + 5) * 2 ^ (r + 1), by positivity, ?_, ?_⟩
  · have hc : (c.1 + 3 ^ (s + 5) * 2 ^ (r + 1)) % 3 ^ (s + 5) =
        ((17 + 243 * k0) * m1) % 3 ^ (s + 5) := by
      rw [Nat.add_mul_mod_self_left]; exact c.2.1
    have h1 : 2 ^ h * (c.1 + 3 ^ (s + 5) * 2 ^ (r + 1)) ≡ 2 ^ h * ((17 + 243 * k0) * m1)
        [MOD 3 ^ (s + 5)] := Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    rw [h1, show 2 ^ h * ((17 + 243 * k0) * m1) = (17 + 243 * k0) * (2 ^ h * m1) by ring,
      Nat.mul_mod, hm1, mul_one, Nat.mod_mod]
  · have hc : (c.1 + 3 ^ (s + 5) * 2 ^ (r + 1)) % 2 ^ (r + 1) = ((1 + 2 ^ r) * m2) % 2 ^ (r + 1) := by
      rw [show 3 ^ (s + 5) * 2 ^ (r + 1) = 2 ^ (r + 1) * 3 ^ (s + 5) by ring,
        Nat.add_mul_mod_self_left]
      exact c.2.2
    have h1 : 3 ^ (h + 2) * (c.1 + 3 ^ (s + 5) * 2 ^ (r + 1)) ≡ 3 ^ (h + 2) * ((1 + 2 ^ r) * m2)
        [MOD 2 ^ (r + 1)] := Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    have hlt : 1 + 2 ^ r < 2 ^ (r + 1) := by
      have : 1 < 2 ^ r := Nat.one_lt_two_pow (by omega)
      rw [pow_succ]; omega
    rw [h1, show 3 ^ (h + 2) * ((1 + 2 ^ r) * m2) = (1 + 2 ^ r) * (3 ^ (h + 2) * m2) by ring,
      Nat.mul_mod, hm2, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

/-- **Paid members in every ternary cylinder.** -/
theorem paid_in_cylinder (h s k0 : ℕ) (hh : 230 ≤ h) :
    ∃ k w r, k % 3 ^ s = k0 % 3 ^ s ∧ 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧ r < h ∧
      18 * 196609 * 3 ^ h ≤ 2 ^ (h + r) ∧ 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h) ∧
      2 ^ r ∣ 3 ^ (h + 2) * w - 1 ∧ ¬ 2 ^ (r + 1) ∣ 3 ^ (h + 2) * w - 1 ∧
      196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
      196609 * shortcutStep^[h + 4 + r] (89 + 1296 * k) < 10 + 144 * k := by
  obtain ⟨r, hr, hmin, hrh⟩ := UnequalClockSize.least_clock h (by omega)
  have hr1 : 1 ≤ r := by
    by_contra h0
    have h0' : r = 0 := by omega
    subst h0'
    rw [add_zero] at hr
    have : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
    have : 0 < 3 ^ h := by positivity
    omega
  obtain ⟨w, hw, hcyl, h2⟩ := exists_w_cyl h r s k0 hr1
  obtain ⟨hd, hnd⟩ := valuation h2
  have hsplit : 3 ^ (s + 5) = 243 * 3 ^ s := by rw [pow_add]; ring
  rw [hsplit] at hcyl
  have h243 : 2 ^ h * w % 243 = 17 := by
    have := congrArg (· % 243) hcyl
    simp only [Nat.mod_mod_of_dvd _ (Dvd.intro (3 ^ s) rfl)] at this
    omega
  have hk : 2 ^ h * w = 17 + 243 * ((2 ^ h * w) / 243) := by omega
  have hkmod : (2 ^ h * w) / 243 % 3 ^ s = k0 % 3 ^ s := by
    have e1 : (17 + 243 * ((2 ^ h * w) / 243)) % (243 * 3 ^ s) = (17 + 243 * k0) % (243 * 3 ^ s) := by
      rw [← hk]; exact hcyl
    have e2 : 243 * ((2 ^ h * w) / 243) ≡ 243 * k0 [MOD 243 * 3 ^ s] :=
      Nat.ModEq.add_left_cancel' 17 e1
    exact Nat.ModEq.mul_left_cancel' (by norm_num) e2
  obtain ⟨p1, p2⟩ := UnequalClockBothPaid.both_paid hh hw hk hr hd
  exact ⟨_, w, r, hkmod, hw, hk, hrh, hr, hmin, hd, hnd, p1, p2⟩

end CollatzConjecture.UnequalClockCylinder
