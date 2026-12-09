import Collatz.Ledger.ProtectedShortcutClocks

namespace CollatzConjecture.ProgressionDelay

open Function

/-- A shortcut iterate loses at most one binary factor per clock. -/
theorem le_two_pow_mul_shortcut_iterate (k n : ℕ) :
    n ≤ 2 ^ k * shortcutStep^[k] n := by
  calc
    n = 1 * n := by omega
    _ ≤ shortcutSlope k n * n :=
      Nat.mul_le_mul_right n (Nat.succ_le_of_lt (shortcutSlope_pos k n))
    _ ≤ 2 ^ k * shortcutStep^[k] n := shortcutSlope_mul_le_shortcutIterate k n

/-- The multiplicative reserve of an all-odd prefix protects its following clocks. -/
theorem all_odd_prefix_delays_descent {F d n : ℕ}
    (hodd : AllOddShortcutPrefix F n) (hclock : 2 ^ (F + d) ≤ 3 ^ F) :
    ∀ j ≤ F + d, n ≤ shortcutStep^[j] n := by
  let y := shortcutStep^[F] n
  have hid := shortcutIterate_add_one_of_allOdd hodd
  have hscaled : 2 ^ F * (2 ^ d * (n + 1)) ≤ 2 ^ F * (y + 1) := by
    calc
      _ = 2 ^ (F + d) * (n + 1) := by rw [pow_add]; ring
      _ ≤ 3 ^ F * (n + 1) := Nat.mul_le_mul_right (n + 1) hclock
      _ = _ := hid.symm
  have hshift : 2 ^ d * (n + 1) ≤ y + 1 :=
    Nat.le_of_mul_le_mul_left hscaled (by positivity : 0 < (2 : ℕ) ^ F)
  have hreserve : 2 ^ d * n ≤ y := by
    have hp : 0 < (2 : ℕ) ^ d := by positivity
    nlinarith
  intro j hj
  by_cases hjF : j ≤ F
  · exact le_shortcutIterate_of_allOdd (fun k hk => hodd k (by omega))
  · have hk : j - F ≤ d := by omega
    have hbound := le_two_pow_mul_shortcut_iterate (j - F) y
    have hmul : 2 ^ (j - F) * n ≤ 2 ^ (j - F) * shortcutStep^[j - F] y := by
      calc
        _ ≤ 2 ^ d * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) hk)
        _ ≤ y := hreserve
        _ ≤ _ := hbound
    have hsmall := Nat.le_of_mul_le_mul_left hmul
      (by positivity : 0 < (2 : ℕ) ^ (j - F))
    rw [show j = (j - F) + F by omega, iterate_add_apply]
    exact hsmall

/-- A concrete rational approximation to the full logarithmic delay. -/
theorem twelve_seven_delay {k n : ℕ} (hodd : AllOddShortcutPrefix (12 * k) n) :
    ∀ j ≤ 19 * k, n ≤ shortcutStep^[j] n := by
  have hbase : (2 : ℕ) ^ 19 ≤ 3 ^ 12 := by decide
  have hp := Nat.pow_le_pow_left hbase k
  have hclock : 2 ^ (12 * k + 7 * k) ≤ 3 ^ (12 * k) := by
    rw [show 12 * k + 7 * k = 19 * k by omega, pow_mul, pow_mul]
    exact hp
  simpa only [show 12 * k + 7 * k = 19 * k by omega] using
    all_odd_prefix_delays_descent hodd hclock

/-- Every odd-modulus progression contains a quantitatively small start with
an arbitrarily prescribed all-odd shortcut prefix. -/
theorem exists_allOdd_in_odd_progression (m r F : ℕ) (hm : Odd m) (hmpos : 0 < m) :
    ∃ n, m * 2 ^ F ≤ n ∧ n < 2 * m * 2 ^ F ∧ n % m = r % m ∧
      2 ^ F ∣ n + 1 ∧ AllOddShortcutPrefix F n := by
  have hc : Nat.Coprime ((2 : ℕ) ^ F) m :=
    (Nat.coprime_two_left.mpr hm).pow_left F
  let c := Nat.chineseRemainder hc (2 ^ F - 1) r
  let M := m * 2 ^ F
  have hclt : (c : ℕ) < M := by
    simpa only [M, Nat.mul_comm] using
      Nat.chineseRemainder_lt_mul hc (2 ^ F - 1) r (by positivity) hmpos.ne'
  have hcmod : (c : ℕ) % m = r % m := c.property.2
  have hcdiv : 2 ^ F ∣ (c : ℕ) + 1 := by
    have hmod := c.property.1.add_right 1
    have hp : 0 < (2 : ℕ) ^ F := by positivity
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hp)] at hmod
    exact Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  let n := (c : ℕ) + M
  have hnmod : n % m = r % m := by
    dsimp only [n, M]
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod,
      add_zero, Nat.mod_mod] using hcmod
  have hndiv : 2 ^ F ∣ n + 1 := by
    change 2 ^ F ∣ (c : ℕ) + M + 1
    rw [show (c : ℕ) + M + 1 = ((c : ℕ) + 1) + M by ring]
    exact dvd_add hcdiv ⟨m, by dsimp [M]; ring⟩
  refine ⟨n, ?_, ?_, hnmod, hndiv, allOddShortcutPrefix_of_dvd_add_one hndiv⟩
  · dsimp only [n, M]
    omega
  · have he : 2 * m * 2 ^ F = 2 * M := by dsimp [M]; ring
    rw [he]
    dsimp only [n]
    omega

/-- Exact descent delay in every progression with a positive odd modulus. -/
theorem exists_delayed_progression_start (m r F d : ℕ)
    (hm : Odd m) (hmpos : 0 < m) (hclock : 2 ^ (F + d) ≤ 3 ^ F) :
    ∃ n, m * 2 ^ F ≤ n ∧ n < 2 * m * 2 ^ F ∧ n % m = r % m ∧
      AllOddShortcutPrefix F n ∧ ∀ j ≤ F + d, n ≤ shortcutStep^[j] n := by
  obtain ⟨n, hlo, hhi, hmod, _, hodd⟩ := exists_allOdd_in_odd_progression m r F hm hmpos
  exact ⟨n, hlo, hhi, hmod, hodd, all_odd_prefix_delays_descent hodd hclock⟩

/-- An unconditional explicit family: nineteen clocks of delay per twelve binary scales. -/
theorem exists_nineteen_clock_delay (m r k : ℕ) (hm : Odd m) (hmpos : 0 < m) :
    ∃ n, m * 4096 ^ k ≤ n ∧ n < 2 * m * 4096 ^ k ∧ n % m = r % m ∧
      ∀ j ≤ 19 * k, n ≤ shortcutStep^[j] n := by
  obtain ⟨n, hlo, hhi, hmod, _, hodd⟩ :=
    exists_allOdd_in_odd_progression m r (12 * k) hm hmpos
  have hscale : (2 : ℕ) ^ (12 * k) = 4096 ^ k := by rw [pow_mul]; rfl
  exact ⟨n, by simpa only [hscale] using hlo, by simpa only [hscale] using hhi,
    hmod, twelve_seven_delay hodd⟩

end CollatzConjecture.ProgressionDelay
