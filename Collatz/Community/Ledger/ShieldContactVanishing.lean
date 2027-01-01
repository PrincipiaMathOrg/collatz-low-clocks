import Mathlib
import Collatz.Community.Ledger.ShieldInterceptVanishing
import Collatz.Community.Ledger.AffineContactClockReduction

/-!
# Union Shield contact vanishing for `v2(M) ≤ 4`: assembly

Final assembly for `lean-ec6662087557` (notes n-e1604fdbd5 /
n-e8dd6162fb).  The bounded-clock intercept enumeration landed in
`ShieldInterceptVanishing` (`no_intercept`: no slope-plus-intercept
equality at clocks `p ≤ 10 + v2 k`, `q ≤ 9 + v2 s` with the clock
relation), and the affine clock reduction landed in
`AffineContactClockReduction` (ryansandford, note n-250c0f8b6b:
`shield_contact_reduces`, `oddCount_tracking`, `clock_excess_eq`).
This file bridges the two local shortcut-step definitions, identifies
`wordData`'s odd count with `oddCount`, factors `k`, `s`, `M` by the
bounded `v2`, and concludes: for `129 ≤ k ≤ 217`, `1 ≤ s ≤ 217`,
`1 ≤ M` with `v2 M ≤ 4`, `B0 % 576 = 82`, no residue class `a mod M`
admits a lower contact
`iter p (424 + 576 k (a + M z)) = iter q (B0 + 288 s (a + M z))`
for all `z`, at any clocks `p q`.  Hence no union of such classes has
a lower-contact class at all (union density exactly `0` for
`v2(M) ≤ 4`, as in n-e1604fdbd5 §2).

Not proved here: the `v2(M) ≥ 5` proportion bound / both-contact
union, non-Shield donors, Q(B), ChartAsk, or either row-314 callback.
-/

namespace ShieldContactVanishing

open ShieldInterceptVanishing

/-- The two local shortcut steps agree. -/
theorem step_eq_T (x : ℕ) :
    ShieldInterceptVanishing.step x = AffineContactClockReduction.T x := rfl

/-- The intercept file's `iter` is the clock-reduction file's `T^[n]`. -/
theorem iter_eq_T_iterate (n x : ℕ) :
    iter n x = AffineContactClockReduction.T^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      show iter n (ShieldInterceptVanishing.step x) = _
      rw [ih, step_eq_T, Function.iterate_succ_apply]

/-- `wordData`'s first component is `oddCount`. -/
theorem wordData_fst_eq_oddCount (n x : ℕ) :
    (wordData n x).1 = AffineContactClockReduction.oddCount n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      have hstep : ShieldInterceptVanishing.step x
          = AffineContactClockReduction.T x := rfl
      by_cases hx : x % 2 = 1
      · simp only [wordData, if_pos hx,
          AffineContactClockReduction.oddCount, if_pos hx]
        rw [← hstep, ih]; omega
      · simp only [wordData, if_neg hx,
          AffineContactClockReduction.oddCount, if_neg hx]
        rw [← hstep, ih]; omega

/-- Bounded `v2f` is exact below its fuel: `n = 2^(v2f f n) * odd`. -/
theorem exists_odd_factor_v2f : ∀ (f n : ℕ), n ≠ 0 → v2f f n < f →
    ∃ u, u % 2 = 1 ∧ n = 2 ^ v2f f n * u := by
  intro f
  induction f with
  | zero => intro n _ hlt; simp [v2f] at hlt
  | succ f ih =>
      intro n hn hlt
      by_cases h : n % 2 = 0 ∧ n ≠ 0
      · have hv : v2f (f + 1) n = v2f f (n / 2) + 1 := by
          simp only [v2f, if_pos h]
        rw [hv] at hlt
        obtain ⟨u, hu, hfact⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨u, hu, ?_⟩
        rw [hv]
        set e := v2f f (n / 2) with he
        have hn_eq : n = 2 * (n / 2) := by omega
        conv_lhs => rw [hn_eq, hfact]
        rw [pow_succ]; ring
      · have hv : v2f (f + 1) n = 0 := by
          simp only [v2f, if_neg h]
        rw [hv]
        exact ⟨n, by omega, by simp⟩

/-- `v2` (fuel 8) is exact when `v2 n < 8`. -/
theorem exists_odd_factor {n : ℕ} (hn : n ≠ 0) (hlt : v2 n < 8) :
    ∃ u, u % 2 = 1 ∧ n = 2 ^ v2 n * u :=
  exists_odd_factor_v2f 8 n hn hlt

theorem v2f_le : ∀ (f n : ℕ), v2f f n ≤ f := by
  intro f
  induction f with
  | zero => intro n; simp [v2f]
  | succ f ih =>
      intro n
      simp only [v2f]
      split
      · have := ih (n / 2); omega
      · omega

/-- For `0 < n ≤ 217`, `v2 n < 8` (else `256 ∣ n`). -/
theorem v2_lt_eight {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 217) : v2 n < 8 := by
  have hle : v2 n ≤ 8 := v2f_le 8 n
  by_contra hcon
  have hv : v2 n = 8 := by omega
  obtain ⟨c, hc⟩ := pow_v2_dvd (show n ≠ 0 by omega)
  rw [hv] at hc
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc; omega
  omega

/-- **Union Shield contact vanishing, `v2(M) ≤ 4`.**  No residue class
`a mod M` admits a lower contact at any clocks. -/
theorem no_contact {k s M a B0 p q : ℕ}
    (hk1 : 129 ≤ k) (hk2 : k ≤ 217) (hs1 : 1 ≤ s) (hs2 : s ≤ 217)
    (hM : 1 ≤ M) (hvM : v2 M ≤ 4) (hB0 : B0 % 576 = 82)
    (hcontact : ∀ z, iter p (424 + 576 * k * (a + M * z))
      = iter q (B0 + 288 * s * (a + M * z))) :
    False := by
  -- Factor k, s, M by their 2-adic valuations.
  obtain ⟨uk, huk, hkfact⟩ :=
    exists_odd_factor (show k ≠ 0 by omega) (v2_lt_eight (by omega) hk2)
  obtain ⟨us, hus, hsfact⟩ :=
    exists_odd_factor (show s ≠ 0 by omega) (v2_lt_eight (by omega) hs2)
  obtain ⟨uM, huM, hMfact⟩ :=
    exists_odd_factor (show M ≠ 0 by omega) (by omega)
  have hkM : k * M = 2 ^ (v2 k + v2 M) * (uk * uM) := by
    conv_lhs => rw [hkfact, hMfact]
    rw [pow_add]; ring
  have hsM : s * M = 2 ^ (v2 s + v2 M) * (us * uM) := by
    conv_lhs => rw [hsfact, hMfact]
    rw [pow_add]; ring
  have hukM : (uk * uM) % 2 = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, uk = 2 * x + 1 := ⟨uk / 2, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, uM = 2 * y + 1 := ⟨uM / 2, by omega⟩
    rw [hx, hy]
    have : (2 * x + 1) * (2 * y + 1) = 2 * (2 * x * y + x + y) + 1 := by ring
    rw [this]; omega
  have husM : (us * uM) % 2 = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, us = 2 * x + 1 := ⟨us / 2, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, uM = 2 * y + 1 := ⟨uM / 2, by omega⟩
    rw [hx, hy]
    have : (2 * x + 1) * (2 * y + 1) = 2 * (2 * x * y + x + y) + 1 := by ring
    rw [this]; omega
  -- Rewrite the contact in affine-family form for the clock reduction.
  have hcontactT : ∀ z,
      AffineContactClockReduction.T^[p]
          ((424 + 576 * k * a) + (576 * k * M) * z)
        = AffineContactClockReduction.T^[q]
          ((B0 + 288 * s * a) + (288 * s * M) * z) := by
    intro z
    have e1 : (424 + 576 * k * a) + (576 * k * M) * z
        = 424 + 576 * k * (a + M * z) := by ring
    have e2 : (B0 + 288 * s * a) + (288 * s * M) * z
        = B0 + 288 * s * (a + M * z) := by ring
    rw [e1, e2, ← iter_eq_T_iterate, ← iter_eq_T_iterate]
    exact hcontact z
  -- Reduce to bounded clocks p' ≤ v2 k + v2 M + 6, q' ≤ v2 s + v2 M + 5.
  obtain ⟨p', q', hp', hq', hred⟩ :=
    AffineContactClockReduction.shield_contact_reduces
      hkM hukM hsM husM hcontactT
  -- Slope equality at the reduced clocks (z = 0 tracking identity).
  have hslopeT := AffineContactClockReduction.oddCount_tracking hred 0
  simp only [mul_zero, add_zero] at hslopeT
  rw [← wordData_fst_eq_oddCount, ← wordData_fst_eq_oddCount] at hslopeT
  have hslope : 2 * k * 3 ^ (wordData p' (424 + 576 * k * a)).1 * 2 ^ q'
      = s * 3 ^ (wordData q' (B0 + 288 * s * a)).1 * 2 ^ p' := by
    apply Nat.mul_left_cancel (show 0 < 288 * M by positivity)
    calc (288 * M) * (2 * k * 3 ^ (wordData p' (424 + 576 * k * a)).1
            * 2 ^ q')
        = 3 ^ (wordData p' (424 + 576 * k * a)).1
            * ((576 * k * M) * 2 ^ q') := by ring
      _ = 3 ^ (wordData q' (B0 + 288 * s * a)).1
            * ((288 * s * M) * 2 ^ p') := hslopeT
      _ = (288 * M) * (s * 3 ^ (wordData q' (B0 + 288 * s * a)).1
            * 2 ^ p') := by ring
  -- Clock relation from equal excesses over v2 of the slopes.
  have ht : 576 * k * M = 2 ^ (v2 k + v2 M + 6) * (9 * (uk * uM)) := by
    have hform : 576 * k * M = 64 * 9 * (k * M) := by ring
    rw [hform, hkM]
    have e : v2 k + v2 M + 6 = (v2 k + v2 M) + 6 := by ring
    rw [e, pow_add]; ring
  have hS : 288 * s * M = 2 ^ (v2 s + v2 M + 5) * (9 * (us * uM)) := by
    have hform : 288 * s * M = 32 * 9 * (s * M) := by ring
    rw [hform, hsM]
    have e : v2 s + v2 M + 5 = (v2 s + v2 M) + 5 := by ring
    rw [e, pow_add]; ring
  have hu9 : (9 * (uk * uM)) % 2 = 1 := by omega
  have hv9 : (9 * (us * uM)) % 2 = 1 := by omega
  have hexcess := AffineContactClockReduction.clock_excess_eq
    ht hu9 hS hv9 hred
  have hclock : p' + v2 s = q' + 1 + v2 k := by omega
  -- Intercept equality at z = 0, in `iter` form.
  have hinter : iter p' (424 + 576 * k * a)
      = iter q' (B0 + 288 * s * a) := by
    have h0 := hred 0
    simp only [mul_zero, add_zero] at h0
    rw [← iter_eq_T_iterate, ← iter_eq_T_iterate] at h0
    exact h0
  -- The bounded-clock enumeration excludes this.
  exact no_intercept hk1 hk2 hs1 hs2 (by omega) (by omega) hclock hB0
    hslope hinter

#print axioms no_contact

end ShieldContactVanishing
