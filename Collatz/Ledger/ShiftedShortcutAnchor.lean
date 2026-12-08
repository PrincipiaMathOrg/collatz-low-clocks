import Collatz.Ledger.ProtectedShortcutClocks

/-!
# Shifted anchors for shortcut mergers

Subtracting the common affine part at a positive anchor gives a bounded
interval for the remaining visitor. At anchor one the orbit (1,2)
settles the only exceptional small remainder.
-/

namespace CollatzConjecture

open Function

private theorem shortcutIterate_zero_value (k : ℕ) : shortcutStep^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih]; decide

private theorem shortcutIterate_one_mem (k : ℕ) :
    shortcutStep^[k] 1 = 1 ∨ shortcutStep^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h]
      exact Or.inr (by decide)
    · rw [h]
      exact Or.inl (by decide)

/-- Pull back the affine change from `n` to an anchor `c` through a visitor.
The remaining terminal state lies in a single interval of length `d`. -/
theorem exists_shifted_shortcutMerger_block {f i n z c : ℕ} (hc : c ≤ n)
    (hfi : f ≤ i) (hodd : AllOddShortcutPrefix f n)
    (hmeet : shortcutStep^[i] z = shortcutStep^[f] n)
    (hdiv : shortcutSlope i z ∣ 3 ^ f * (n - c)) :
    let k := i - f
    let d := 3 ^ (f - shortcutOddCount f (shortcutStep^[k] z))
    ∃ w u : ℕ, z = w + 2 ^ k * u ∧ shortcutSlope k w * u = d * (n - c) ∧
      d * c ≤ shortcutStep^[k] w ∧ shortcutStep^[k] w + 1 ≤ d * (c + 1) := by
  let k := i - f
  let x := shortcutStep^[k] z
  let a := shortcutSlope k z
  let b := shortcutSlope f x
  let d := 3 ^ (f - shortcutOddCount f x)
  have hk : k + f = i := Nat.sub_add_cancel hfi
  have hb : 0 < b := shortcutSlope_pos f x
  have hbd : b * d = 3 ^ f := by
    dsimp [b, d]
    rw [shortcutSlope_eq_three_pow, ← pow_add, Nat.add_sub_of_le (shortcutOddCount_le f x)]
  have hcommon : 2 ^ f * (shortcutStep^[f] x + 1) = 3 ^ f * (n + 1) := by
    dsimp [x]
    rw [← iterate_add_apply, Nat.add_comm f k, hk, hmeet]
    exact shortcutIterate_add_one_of_allOdd hodd
  obtain ⟨u, hu⟩ := hdiv
  have hMass : d * (n - c) = a * u := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc
      b * (d * (n - c)) = 3 ^ f * (n - c) := by rw [← Nat.mul_assoc, hbd]
      _ = shortcutSlope i z * u := hu
      _ = b * (a * u) := by
        rw [← hk, shortcutSlope_add]
        change (a * b) * u = b * (a * u)
        ac_rfl
  obtain ⟨hxlow, hxhigh⟩ := shortcutIterate_add_one_bounds f x
  rw [hcommon] at hxlow hxhigh
  change b * (x + 1) ≤ 3 ^ f * (n + 1) at hxlow
  change 3 ^ f * (n + 1) ≤ b * x + 3 ^ f at hxhigh
  have hLo : d * n ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← Nat.mul_assoc, hbd]
    rw [Nat.mul_add, Nat.mul_one] at hxhigh
    omega
  have hHi : x + 1 ≤ d * (n + 1) := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← Nat.mul_assoc, hbd]
    exact hxlow
  have hdecomp : d * n = d * (n - c) + d * c := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hc]
  have hdecomp' : d * (n + 1) = d * (n - c) + d * (c + 1) := by
    rw [← Nat.mul_add, ← Nat.add_assoc, Nat.sub_add_cancel hc]
  rw [hdecomp, hMass] at hLo
  rw [hdecomp', hMass] at hHi
  have hcap : a * u ≤ x := le_trans (Nat.le_add_right _ _) hLo
  have hzBlock : 2 ^ k * u ≤ z := Nat.le_of_not_gt fun hz =>
    (Nat.not_lt_of_ge hcap) ((shortcutIterate_lt_slope_mul_iff k z u).mpr hz)
  let w := z - 2 ^ k * u
  obtain ⟨hs, hw⟩ := shortcutIterate_sub_pow_block k z u hcap
  change shortcutSlope k w = a at hs
  change shortcutStep^[k] w = x - a * u at hw
  refine ⟨w, u, (Nat.sub_add_cancel hzBlock).symm, ?_, ?_, ?_⟩
  · change shortcutSlope k w * u = d * (n - c)
    rw [hs, hMass]
  · change d * c ≤ shortcutStep^[k] w
    rw [hw]
    omega
  · change shortcutStep^[k] w + 1 ≤ d * (c + 1)
    rw [hw]
    omega

/-- A smaller visitor to an all-odd target cannot absorb the shifted ternary factor. -/
theorem le_of_shortcutMerger_allOdd_of_shift_one_dvd {f i n z : ℕ} (hn : 0 < n)
    (hodd : AllOddShortcutPrefix f n) (hmeet : shortcutStep^[i] z = shortcutStep^[f] n)
    (hdiv : shortcutSlope i z ∣ 3 ^ f * (n - 1)) : n ≤ z := by
  by_cases hfi : f ≤ i
  · let k := i - f
    let x := shortcutStep^[k] z
    let e := f - shortcutOddCount f x
    let d := 3 ^ e
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨w, u, hzEq, hMass, hLo, hHi⟩ :=
      exists_shifted_shortcutMerger_block (by omega : 1 ≤ n) hfi hodd hmeet hdiv
    change z = w + 2 ^ k * u at hzEq
    change shortcutSlope k w * u = d * (n - 1) at hMass
    have hmin : d ≤ shortcutStep^[k] w := by simpa [k, d, e, x] using hLo
    change shortcutStep^[k] w + 1 ≤ d * 2 at hHi
    have hwpos : 0 < w := by
      by_contra hnpos
      have hw0 : w = 0 := by omega
      rw [hw0, shortcutIterate_zero_value] at hmin
      omega
    let a := shortcutSlope k w
    have hlin : a * w ≤ 2 ^ k * shortcutStep^[k] w := shortcutSlope_mul_le_shortcutIterate k w
    have ha : a ≤ 2 ^ k * d := by
      by_cases hwOne : w = 1
      · have hwSmall : shortcutStep^[k] w ≤ 2 := by
          rw [hwOne]
          rcases shortcutIterate_one_mem k with h | h <;> omega
        have hdOne : d = 1 := by
          by_cases he : e = 0
          · simp [d, he]
          · have hdLarge : 3 ≤ d := by
              dsimp [d]
              simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ e by omega))
            omega
        have hwEnd : shortcutStep^[k] w = 1 := by rw [hdOne] at hmin hHi; omega
        rw [hwEnd, Nat.mul_one] at hlin
        rw [hdOne, Nat.mul_one]
        simpa only [hwOne, Nat.mul_one] using hlin
      · have hwLarge : 2 ≤ w := by omega
        have hv : shortcutStep^[k] w ≤ d * 2 := by omega
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        calc
          2 * a = a * 2 := Nat.mul_comm _ _
          _ ≤ a * w := Nat.mul_le_mul_left _ hwLarge
          _ ≤ 2 ^ k * shortcutStep^[k] w := hlin
          _ ≤ 2 ^ k * (d * 2) := Nat.mul_le_mul_left _ hv
          _ = 2 * (2 ^ k * d) := by ring
    have hle : n - 1 ≤ 2 ^ k * u := by
      apply Nat.le_of_mul_le_mul_left _ (shortcutSlope_pos k w)
      change a * (n - 1) ≤ a * (2 ^ k * u)
      calc
        a * (n - 1) ≤ (2 ^ k * d) * (n - 1) := Nat.mul_le_mul_right _ ha
        _ = 2 ^ k * (d * (n - 1)) := by ring
        _ = a * (2 ^ k * u) := by rw [← hMass]; change 2 ^ k * (a * u) = _; ring
    calc
      n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      _ ≤ 2 ^ k * u + w := Nat.add_le_add hle (Nat.succ_le_of_lt hwpos)
      _ = z := by rw [Nat.add_comm, ← hzEq]
  · have hs : shortcutSlope i z ∣ (3 : ℕ) ^ f := by
      rw [shortcutSlope_eq_three_pow]
      exact pow_dvd_pow 3 (le_trans (shortcutOddCount_le i z) (by omega))
    exact le_of_shortcutMerger_allOdd_of_dvd hodd hmeet (hs.trans ⟨n, rfl⟩)

/-- The all-odd visitor obstruction holds with the valuation of `n - 1` as well. -/
theorem oddCount_gt_of_smaller_shortcutMerger_allOdd_shift_one {f i n z : ℕ}
    (hn : 1 < n) (hz : z < n) (hodd : AllOddShortcutPrefix f n)
    (hmeet : shortcutStep^[i] z = shortcutStep^[f] n) :
    f + multiplicity 3 (n - 1) < shortcutOddCount i z := by
  by_contra h
  have hcount : shortcutOddCount i z ≤ f + multiplicity 3 (n - 1) := by omega
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn' : n - 1 ≠ 0 := by omega
  have hmul : multiplicity 3 (3 ^ f * (n - 1)) = f + multiplicity 3 (n - 1) := by
    rw [Nat.multiplicity_mul (by positivity : (3 : ℕ) ^ f ≠ 0) hn', Nat.multiplicity_prime_pow]
  have hdiv : shortcutSlope i z ∣ 3 ^ f * (n - 1) := by
    rw [shortcutSlope_eq_three_pow, Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1)
      (Nat.mul_ne_zero (by positivity) hn'), hmul]
    exact hcount
  exact (Nat.not_le_of_gt hz)
    (le_of_shortcutMerger_allOdd_of_shift_one_dvd (by omega) hodd hmeet hdiv)

theorem shortcutClockProtected_of_shift_one_dvd {F J n : ℕ} (hn : 1 < n)
    (h₂ : 2 ^ F ∣ n + 1) (h₃ : 3 ^ J ∣ n - 1) : ShortcutClockProtected F J n := by
  intro f hf i z hz hmeet
  have hodd : AllOddShortcutPrefix f n :=
    allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 hf).trans h₂)
  have hlev : J ≤ multiplicity 3 (n - 1) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1) (by omega)).mp h₃
  exact lt_of_le_of_lt (Nat.add_le_add_left hlev _)
    (oddCount_gt_of_smaller_shortcutMerger_allOdd_shift_one hn hz hodd hmeet)

/-- A positive remainder of the terminal state gives a finite anchor with the same gain. -/
theorem shortcutSlope_le_of_mod_anchor {k n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hmod : shortcutStep^[k] n % shortcutSlope k n = c) :
    shortcutSlope k n ≤ 2 ^ k * c := by
  obtain ⟨r, _, hrEnd, hrSlope, _, _⟩ :=
    (exists_shortcutPreimage_lt_iff k (shortcutStep^[k] n) (n + 1) (shortcutSlope k n)).mp
      ⟨n, hn, by omega, rfl, rfl⟩
  rw [hmod] at hrEnd
  have hrPos : 0 < r := by
    by_contra h
    have hr₀ : r = 0 := by omega
    rw [hr₀, shortcutIterate_zero_value] at hrEnd
    omega
  have hlin := shortcutSlope_mul_le_shortcutIterate k r
  rw [hrSlope, hrEnd] at hlin
  exact le_trans (Nat.le_mul_of_pos_right _ hrPos) hlin

/-- A nonempty shortcut prefix compatible with terminal anchor one has gain below one. -/
theorem shortcutSlope_lt_pow_of_mod_anchor_one {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hmod : shortcutStep^[k] n ≡ 1 [MOD shortcutSlope k n]) :
    shortcutSlope k n < 2 ^ k := by
  have hTwo : 2 ≤ (2 : ℕ) ^ k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega))
  by_cases hs : shortcutSlope k n = 1
  · rw [hs]
    exact lt_of_lt_of_le (by decide : 1 < 2) hTwo
  · have hsPos := shortcutSlope_pos k n
    change shortcutStep^[k] n % shortcutSlope k n = 1 % shortcutSlope k n at hmod
    have hrem : shortcutStep^[k] n % shortcutSlope k n = 1 :=
      hmod.trans (Nat.mod_eq_of_lt (by omega))
    have hle : shortcutSlope k n ≤ 2 ^ k := by
      simpa using shortcutSlope_le_of_mod_anchor hn (by decide : 0 < 1) hrem
    have hne : shortcutSlope k n ≠ 2 ^ k := by
      intro hEq
      have hcop : Nat.Coprime ((2 : ℕ) ^ k) ((3 : ℕ) ^ shortcutOddCount k n) :=
        ((by decide : Nat.Coprime 2 3).pow_left k).pow_right _
      rw [← shortcutSlope_eq_three_pow, hEq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop
      omega
    exact lt_of_le_of_ne hle hne

end CollatzConjecture
