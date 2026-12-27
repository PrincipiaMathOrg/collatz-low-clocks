import Collatz.Community.Ledger.ForwardOddTwinDescent

/-! # Universal Affine Merger & One-Arm-to-Two-Arm Open-Dense Lifting

Proves a completely general, constructive 2-adic merger theorem for ANY pair of dyadic-triadic
affine progressions under the Collatz shortcut map `shortcutStep`:

1. **`diff_merges_mod_pow2`**: for every `r : ℕ`, there exist `K c M k` (`c < 2^K`) such that
   `shortcutStep^[k] (Y + r) = shortcutStep^[k] Y` for every `Y ≥ M` with `Y % 2^K = c`.
   (Proved by strong induction on `r`, using the descent `2r'+1 → q < 2r'+1` where
   `3r' + 2 = 2^v * (2q + 1)` and base case `r = 1`: `shortcutStep^[3] (8t+5) = 3t+2 = shortcutStep^[3] (8t+4)`.)
2. **`pow3_merges_mod_pow2`**: for every `m : ℕ` and every integer offset `r : ℤ`, there exist
   `K c M k` (`c < 2^K`) such that for every `Y ≥ M` with `Y % 2^K = c`,
   `0 ≤ (3^m : ℤ) * Y + r` and `shortcutStep^[k] ((3^m : ℤ) * Y + r).toNat = shortcutStep^[k] Y`.
3. **`universal_dyadic_triadic_merges` & `universal_dyadic_triadic_open_dense`**: for ANY
   `A B d v1 v2 p q : ℕ` with `d % 2 = 1`, the affine progressions
   `X(s) = A + 2^v1 * 3^p * d * s` and `Y(s) = B + 2^v2 * 3^q * d * s` merge at fixed clocks
   `(k1, k2)` on a 2-adically **open-dense** set of `s` (every 2-adic ball `s ≡ s0 (mod 2^D0)`
   contains a full residue class `s ≡ r (mod 2^(D0 + K))` on which they merge for all `s ≥ S0`).
4. **Universal One-Arm-to-Two-Arm Lifting on `ForwardOddTwinDescent.E3`**:
   `forward_one_arm_lifts_open_dense` — EVERY single-arm lower contraction
   `4*(u0 + 2^D*s) - 1 ↔ 4*(v0 + 2^a*3^b*s) - 1` (`1 ≤ v0 < u0`, `2^a*3^b ≤ 2^D`) automatically
   lifts to a full two-arm `OddTwinDescends` discharge (`∉ E3`) on a 2-adically open-dense set of `s`!
5. **Universal One-Arm-to-Two-Arm Lifting on Row 314 (`ThreeRow314Price.weight`)**:
   `row314_comp5_one_arm_lifts_open_dense` and `row314_comp5_one_arm_periodic_price` — EVERY
   single-arm lower-match contraction `parent (hB0 + 2^D*s) ↔ parent (hC0 + 2^a*3^b*s)`
   automatically breaks through the upper-arm `9B - 1` wall on a 2-adically open-dense set of `s`,
   even inside ANY prescribed `2^P`-periodic price residue class (applicable to
   `Row314TwoFamilyFootprints`, `Row314TwoFamilyIndependentFootprints`, and any future
   `ThreeRow314Price` common rank, down to Floor fee `1`).
-/

namespace CollatzConjecture.UniversalAffineMerger

open Function
open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
open ThreeRow224Price (Live)
open Row314CompFiveTwinAutomaton (comp5_paid_same_fee)
open ForwardOddTwinDescent (OddTwinDescends E3)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 60000

/-! ## Section 1: Elementary `shortcutStep` and 2-adic arithmetic lemmas -/

private theorem shortcutStep_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  simp [shortcutStep]

private theorem shortcutStep_two_mul_add_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  simp [shortcutStep]; omega

private theorem shortcutStep_pow2_mul : ∀ (v n : ℕ), shortcutStep^[v] (2 ^ v * n) = n
  | 0, n => by simp
  | v + 1, n => by
    rw [Function.iterate_succ_apply, show 2 ^ (v + 1) * n = 2 * (2 ^ v * n) by ring,
      shortcutStep_two_mul]
    exact shortcutStep_pow2_mul v n

private theorem step3_succ_eq (t : ℕ) :
    shortcutStep^[3] (8 * t + 5) = 3 * t + 2 ∧ shortcutStep^[3] (8 * t + 4) = 3 * t + 2 := by
  have hL : shortcutStep^[3] (8 * t + 5) = 3 * t + 2 := by
    rw [Function.iterate_succ_apply, show 8 * t + 5 = 2 * (4 * t + 2) + 1 by ring,
      shortcutStep_two_mul_add_one,
      Function.iterate_succ_apply, show 3 * (4 * t + 2) + 2 = 2 * (6 * t + 4) by ring,
      shortcutStep_two_mul,
      Function.iterate_succ_apply, show 6 * t + 4 = 2 * (3 * t + 2) by ring,
      shortcutStep_two_mul, Function.iterate_zero_apply]
  have hR : shortcutStep^[3] (8 * t + 4) = 3 * t + 2 := by
    rw [Function.iterate_succ_apply, show 8 * t + 4 = 2 * (4 * t + 2) by ring,
      shortcutStep_two_mul,
      Function.iterate_succ_apply, show 4 * t + 2 = 2 * (2 * t + 1) by ring,
      shortcutStep_two_mul,
      Function.iterate_succ_apply, shortcutStep_two_mul_add_one, Function.iterate_zero_apply]
  exact ⟨hL, hR⟩

private theorem pow3_odd (m : ℕ) : (3 ^ m) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private theorem exists_pow2_mul_odd (n : ℕ) : 0 < n → ∃ v q : ℕ, n = 2 ^ v * (2 * q + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hpar : n % 2 = 0
    · obtain ⟨v, q, hq⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨v + 1, q, ?_⟩
      have hn2 : n = 2 * (n / 2) := by omega
      rw [hn2, hq]; ring
    · exact ⟨0, n / 2, by simp; omega⟩

private theorem exists_int_pow2_mul_odd (r : ℤ) (hr : r ≠ 0) :
    ∃ (v : ℕ) (q : ℤ), r = (2 ^ v : ℤ) * (2 * q + 1) := by
  have hpos : 0 < r.natAbs := Int.natAbs_pos.mpr hr
  obtain ⟨v, q, hq⟩ := exists_pow2_mul_odd r.natAbs hpos
  by_cases hsign : 0 ≤ r
  · refine ⟨v, (q : ℤ), ?_⟩
    have h1 : r = (r.natAbs : ℤ) := (Int.natAbs_of_nonneg hsign).symm
    rw [h1, hq]; push_cast; ring
  · refine ⟨v, -((q : ℤ) + 1), ?_⟩
    have h1 : -r = (r.natAbs : ℤ) := by omega
    have h2 : (r.natAbs : ℤ) = (2 ^ v : ℤ) * (2 * (q : ℤ) + 1) := by
      rw [hq]; push_cast; ring
    linarith

/-- For any odd `a`, `a * x + b ≡ target (mod 2^K)` has a solution `x < 2^K`. -/
theorem exists_mul_add_mod_pow2 (a b target K : ℕ) (ha : a % 2 = 1) :
    ∃ x < 2 ^ K, (a * x + b) % 2 ^ K = target % 2 ^ K := by
  induction K with
  | zero => exact ⟨0, by simp, by simp [Nat.mod_one]⟩
  | succ K ih =>
    obtain ⟨x, hx, hmod⟩ := ih
    have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    by_cases heq : (a * x + b) % 2 ^ (K + 1) = target % 2 ^ (K + 1)
    · exact ⟨x, by omega, heq⟩
    · refine ⟨x + 2 ^ K, by omega, ?_⟩
      have ha2 : a = 2 * (a / 2) + 1 := by omega
      have hdiv1 : a * x + b = 2 ^ K * ((a * x + b) / 2 ^ K) + (a * x + b) % 2 ^ K :=
        (Nat.div_add_mod (a * x + b) (2 ^ K)).symm
      have hdiv2 : target = 2 ^ K * (target / 2 ^ K) + target % 2 ^ K :=
        (Nat.div_add_mod target (2 ^ K)).symm
      set P := 2 ^ K
      set q1 := (a * x + b) / P
      set q2 := target / P
      set rem := (a * x + b) % P
      have hrem_lt : rem < P := Nat.mod_lt _ (by positivity)
      have h1 : a * x + b = P * q1 + rem := hdiv1
      have h2 : target = P * q2 + rem := by rw [hmod]; exact hdiv2
      have hmod1 : (a * x + b) % (2 * P) = P * (q1 % 2) + rem := by
        have hq : q1 = 2 * (q1 / 2) + q1 % 2 := (Nat.div_add_mod q1 2).symm
        have hrewrite : a * x + b = (2 * P) * (q1 / 2) + (P * (q1 % 2) + rem) := by
          have hpq : P * q1 = P * (2 * (q1 / 2) + q1 % 2) := congrArg (P * ·) hq
          linarith [show (2 * P) * (q1 / 2) + (P * (q1 % 2) + rem) =
            P * (2 * (q1 / 2) + q1 % 2) + rem by ring]
        rw [hrewrite, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by nlinarith [Nat.mod_lt q1 (by decide : 0 < 2)])
      have hmod2 : target % (2 * P) = P * (q2 % 2) + rem := by
        have hq : q2 = 2 * (q2 / 2) + q2 % 2 := (Nat.div_add_mod q2 2).symm
        have hrewrite : target = (2 * P) * (q2 / 2) + (P * (q2 % 2) + rem) := by
          have hpq : P * q2 = P * (2 * (q2 / 2) + q2 % 2) := congrArg (P * ·) hq
          linarith [show (2 * P) * (q2 / 2) + (P * (q2 % 2) + rem) =
            P * (2 * (q2 / 2) + q2 % 2) + rem by ring]
        rw [hrewrite, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by nlinarith [Nat.mod_lt q2 (by decide : 0 < 2)])
      have hneq_par : q1 % 2 ≠ q2 % 2 := by
        intro hpar
        apply heq
        rw [hpow, hmod1, hmod2, hpar]
      have h3 : a * (x + P) + b = P * (q1 + a) + rem := by
        calc a * (x + P) + b = (a * x + b) + a * P := by ring
          _ = (P * q1 + rem) + a * P := by rw [h1]
          _ = P * (q1 + a) + rem := by ring
      have hmod3 : (a * (x + P) + b) % (2 * P) = P * ((q1 + a) % 2) + rem := by
        have hq : q1 + a = 2 * ((q1 + a) / 2) + (q1 + a) % 2 := (Nat.div_add_mod (q1 + a) 2).symm
        have hrewrite : a * (x + P) + b = (2 * P) * ((q1 + a) / 2) + (P * ((q1 + a) % 2) + rem) := by
          have hpq : P * (q1 + a) = P * (2 * ((q1 + a) / 2) + (q1 + a) % 2) := congrArg (P * ·) hq
          linarith [show (2 * P) * ((q1 + a) / 2) + (P * ((q1 + a) % 2) + rem) =
            P * (2 * ((q1 + a) / 2) + (q1 + a) % 2) + rem by ring]
        rw [hrewrite, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by nlinarith [Nat.mod_lt (q1 + a) (by decide : 0 < 2)])
      have hpar_eq : (q1 + a) % 2 = q2 % 2 := by omega
      rw [hpow, hmod3, hmod2, hpar_eq]

/-- Stripping `v` powers of 2 from the slope of an affine form takes `v` steps of `shortcutStep`
and leaves a pure `3^o * m` slope for ALL `s : ℕ`. -/
theorem strip_pow2_slope (A v m : ℕ) :
    ∃ A' o : ℕ, ∀ s : ℕ, shortcutStep^[v] (A + 2 ^ v * m * s) = A' + 3 ^ o * m * s := by
  induction v generalizing A m with
  | zero => exact ⟨A, 0, fun s => by simp⟩
  | succ v ih =>
    by_cases hpar : A % 2 = 0
    · obtain ⟨A', o, h⟩ := ih (A / 2) m
      refine ⟨A', o, fun s => ?_⟩
      rw [Function.iterate_succ_apply,
        show A + 2 ^ (v + 1) * m * s = 2 * (A / 2 + 2 ^ v * m * s) by
          have : A = 2 * (A / 2) := by omega
          calc A + 2 ^ (v + 1) * m * s = 2 * (A / 2) + 2 ^ (v + 1) * m * s := by rw [← this]
            _ = 2 * (A / 2 + 2 ^ v * m * s) := by ring,
        shortcutStep_two_mul]
      exact h s
    · obtain ⟨A', o, h⟩ := ih (3 * (A / 2) + 2) (3 * m)
      refine ⟨A', o + 1, fun s => ?_⟩
      rw [Function.iterate_succ_apply,
        show A + 2 ^ (v + 1) * m * s = 2 * (A / 2 + 2 ^ v * m * s) + 1 by
          have : A = 2 * (A / 2) + 1 := by omega
          calc A + 2 ^ (v + 1) * m * s = 2 * (A / 2) + 1 + 2 ^ (v + 1) * m * s := by rw [← this]
            _ = 2 * (A / 2 + 2 ^ v * m * s) + 1 := by ring,
        shortcutStep_two_mul_add_one,
        show 3 * (A / 2 + 2 ^ v * m * s) + 2 = (3 * (A / 2) + 2) + 2 ^ v * (3 * m) * s by ring]
      rw [h s, pow_succ]
      ring

/-! ## Section 2: Core Universal Merger Theorems -/

/-- **Base ratio `1:1` (`m = 0`)**: For EVERY `r : ℕ`, `(Y + r, Y)` merges at an equal clock `k`
on a full 2-adic congruence class `Y ≡ c (mod 2^K)` for all `Y ≥ M`. -/
theorem diff_merges_mod_pow2 (r : ℕ) :
    ∃ K c M k : ℕ, c < 2 ^ K ∧
      ∀ Y, M ≤ Y → Y % 2 ^ K = c →
        shortcutStep^[k] (Y + r) = shortcutStep^[k] Y := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r2
    · exact ⟨0, 0, 0, 0, by simp, fun Y _ _ => rfl⟩
    · refine ⟨3, 4, 0, 3, by decide, fun Y _ hY => ?_⟩
      have hYd : Y = 8 * (Y / 8) + 4 := by omega
      rw [hYd]
      obtain ⟨hL, hR⟩ := step3_succ_eq (Y / 8)
      rw [show 8 * (Y / 8) + 4 + 1 = 8 * (Y / 8) + 5 by omega, hL, hR]
    · set r := r2 + 2
      by_cases hpar : r % 2 = 0
      · obtain ⟨K, c, M, k, hc, hall⟩ := ih (r / 2) (by omega)
        refine ⟨K + 1, 2 * c, 2 * M, k + 1, ?_, fun Y hYM hYmod => ?_⟩
        · rw [pow_succ]; omega
        · have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
          have hYev : Y % 2 = 0 := by
            have := Nat.mod_mod_of_dvd Y (show 2 ∣ 2 ^ (K + 1) by rw [hpow]; exact dvd_mul_right 2 _)
            omega
          set u := Y / 2
          have hYu : Y = 2 * u := by omega
          have hr2 : r = 2 * (r / 2) := by omega
          have huM : M ≤ u := by omega
          have huMod : u % 2 ^ K = c := by
            set qY := Y / 2 ^ (K + 1)
            have hd : Y = 2 ^ (K + 1) * qY + 2 * c := by
              rw [← hYmod]; exact (Nat.div_add_mod Y (2 ^ (K + 1))).symm
            have hu_eq : u = 2 ^ K * qY + c := by
              have : 2 * u = 2 * (2 ^ K * qY + c) := by
                calc 2 * u = Y := hYu.symm
                  _ = 2 ^ (K + 1) * qY + 2 * c := hd
                  _ = 2 * (2 ^ K * qY + c) := by rw [hpow]; ring
              omega
            rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            show Y + r = 2 * (u + r / 2) by omega, hYu,
            shortcutStep_two_mul, shortcutStep_two_mul]
          exact hall u huM huMod
      · set rp := r / 2
        have hr_eq : r = 2 * rp + 1 := by omega
        have hrp_pos : 1 ≤ rp := by omega
        obtain ⟨v, q, hR⟩ := exists_pow2_mul_odd (3 * rp + 2) (by omega)
        have hq_lt : q < r := by
          have h1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
          nlinarith
        obtain ⟨K, c, M, k, hc, hall⟩ := ih q hq_lt
        obtain ⟨cw, hcw_lt, hcw_mod⟩ := exists_mul_add_mod_pow2 3 2 c K (by decide)
        rw [Nat.mod_eq_of_lt hc] at hcw_mod
        refine ⟨K + v + 2, 2 ^ (v + 1) * (2 * cw + 1), 2 ^ (v + 1) * (2 * M + 1), k + (v + 2), ?_, ?_⟩
        · have hpow : 2 ^ (K + v + 2) = 2 ^ (v + 1) * (2 * 2 ^ K) := by
            rw [show K + v + 2 = (v + 1) + (K + 1) by omega, pow_add, pow_succ]; ring
          rw [hpow]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · intro Y hYM hYmod
          set t := Y / 2 ^ (K + v + 2)
          set w := 2 ^ K * t + cw
          have hpow : 2 ^ (K + v + 2) = 2 ^ (v + 1) * (2 * 2 ^ K) := by
            rw [show K + v + 2 = (v + 1) + (K + 1) by omega, pow_add, pow_succ]; ring
          have hY_eq : Y = 2 ^ (v + 1) * (2 * w + 1) := by
            have hd : Y = 2 ^ (K + v + 2) * t + Y % 2 ^ (K + v + 2) :=
              (Nat.div_add_mod Y (2 ^ (K + v + 2))).symm
            rw [hYmod, hpow] at hd
            calc Y = 2 ^ (v + 1) * (2 * 2 ^ K) * t + 2 ^ (v + 1) * (2 * cw + 1) := hd
              _ = 2 ^ (v + 1) * (2 * (2 ^ K * t + cw) + 1) := by ring
          have hwM : M ≤ w := by
            have hle : 2 ^ (v + 1) * (2 * M + 1) ≤ 2 ^ (v + 1) * (2 * w + 1) := by
              rw [← hY_eq]; exact hYM
            have hle2 := Nat.le_of_mul_le_mul_left hle (by positivity : 0 < 2 ^ (v + 1))
            omega
          have hZM : M ≤ 3 * w + 2 := by omega
          have hZmod : (3 * w + 2) % 2 ^ K = c := by
            have : 3 * w + 2 = 2 ^ K * (3 * t) + (3 * cw + 2) := by
              dsimp only [w]; ring
            rw [this, Nat.mul_add_mod, hcw_mod]
          have hL : shortcutStep^[v + 2] (Y + r) = (3 * w + 2) + q := by
            rw [show v + 2 = 1 + v + 1 by omega,
              Function.iterate_add_apply shortcutStep (1 + v) 1,
              Function.iterate_one,
              show Y + r = 2 * (2 ^ v * (2 * w + 1) + rp) + 1 by
                rw [hY_eq, hr_eq, pow_succ]; ring,
              shortcutStep_two_mul_add_one,
              show 3 * (2 ^ v * (2 * w + 1) + rp) + 2 = 2 ^ v * (2 * (3 * w + 2 + q)) by
                calc 3 * (2 ^ v * (2 * w + 1) + rp) + 2
                    = 2 ^ v * (3 * (2 * w + 1)) + (3 * rp + 2) := by ring
                  _ = 2 ^ v * (3 * (2 * w + 1)) + 2 ^ v * (2 * q + 1) := by rw [hR]
                  _ = 2 ^ v * (2 * (3 * w + 2 + q)) := by ring,
              Function.iterate_add_apply shortcutStep 1 v,
              shortcutStep_pow2_mul, Function.iterate_one, shortcutStep_two_mul]
          have hR_step : shortcutStep^[v + 2] Y = 3 * w + 2 := by
            rw [show v + 2 = 1 + (v + 1) by omega,
              Function.iterate_add_apply shortcutStep 1 (v + 1),
              hY_eq, shortcutStep_pow2_mul, Function.iterate_one, shortcutStep_two_mul_add_one]
          rw [Function.iterate_add_apply shortcutStep k (v + 2),
            Function.iterate_add_apply shortcutStep k (v + 2), hL, hR_step]
          exact hall (3 * w + 2) hZM hZmod

/-- Helper for the induction step `m + 1 → m` when `r ≠ 0`. -/
private theorem pow3_succ_of_ne_zero (m : ℕ)
    (ih : ∀ r' : ℤ, ∃ K c M k : ℕ, c < 2 ^ K ∧
      ∀ Y : ℕ, M ≤ Y → Y % 2 ^ K = c →
        (0 : ℤ) ≤ (3 ^ m : ℤ) * Y + r' ∧
        shortcutStep^[k] ((3 ^ m : ℤ) * Y + r').toNat = shortcutStep^[k] Y)
    (r : ℤ) (hr : r ≠ 0) :
    ∃ K c M k : ℕ, c < 2 ^ K ∧
      ∀ Y : ℕ, M ≤ Y → Y % 2 ^ K = c →
        (0 : ℤ) ≤ (3 ^ (m + 1) : ℤ) * Y + r ∧
        shortcutStep^[k] ((3 ^ (m + 1) : ℤ) * Y + r).toNat = shortcutStep^[k] Y := by
  obtain ⟨v, q, hr_eq⟩ := exists_int_pow2_mul_odd r hr
  have hp3odd : (3 ^ m) % 2 = 1 := pow3_odd m
  have hp3_nat : 3 ^ m = 2 * (3 ^ m / 2) + 1 := by omega
  have hp3_eq : (3 ^ m : ℤ) = 2 * ((3 ^ m / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hp3_nat
  set rNext : ℤ := q - ((3 ^ m / 2 : ℕ) : ℤ)
  obtain ⟨K, c, M, k, hc, hall⟩ := ih rNext
  obtain ⟨cw, hcw_lt, hcw_mod⟩ := exists_mul_add_mod_pow2 3 2 c K (by decide)
  rw [Nat.mod_eq_of_lt hc] at hcw_mod
  refine ⟨K + v + 1, 2 ^ v * (2 * cw + 1), 2 ^ v * (2 * M + 1), k + (v + 1), ?_, ?_⟩
  · have hpow : 2 ^ (K + v + 1) = 2 ^ v * (2 * 2 ^ K) := by
      rw [show K + v + 1 = v + (K + 1) by omega, pow_add, pow_succ]; ring
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · intro Y hYM hYmod
    set t := Y / 2 ^ (K + v + 1)
    set w := 2 ^ K * t + cw
    have hpow : 2 ^ (K + v + 1) = 2 ^ v * (2 * 2 ^ K) := by
      rw [show K + v + 1 = v + (K + 1) by omega, pow_add, pow_succ]; ring
    have hY_eq : Y = 2 ^ v * (2 * w + 1) := by
      have hd : Y = 2 ^ (K + v + 1) * t + Y % 2 ^ (K + v + 1) :=
        (Nat.div_add_mod Y (2 ^ (K + v + 1))).symm
      rw [hYmod, hpow] at hd
      calc Y = 2 ^ v * (2 * 2 ^ K) * t + 2 ^ v * (2 * cw + 1) := hd
        _ = 2 ^ v * (2 * (2 ^ K * t + cw) + 1) := by ring
    have hwM : M ≤ w := by
      have hle : 2 ^ v * (2 * M + 1) ≤ 2 ^ v * (2 * w + 1) := by rw [← hY_eq]; exact hYM
      have hle2 := Nat.le_of_mul_le_mul_left hle (by positivity : 0 < 2 ^ v)
      omega
    have hZM : M ≤ 3 * w + 2 := by omega
    have hZmod : (3 * w + 2) % 2 ^ K = c := by
      have : 3 * w + 2 = 2 ^ K * (3 * t) + (3 * cw + 2) := by dsimp only [w]; ring
      rw [this, Nat.mul_add_mod, hcw_mod]
    obtain ⟨hZpos, hZeq⟩ := hall (3 * w + 2) hZM hZmod
    set Lval : ℤ := (3 ^ m : ℤ) * (3 * w + 2 : ℕ) + rNext
    have hident : (3 ^ (m + 1) : ℤ) * Y + r = (2 ^ v : ℤ) * (2 * Lval) := by
      have hY_int : (Y : ℤ) = (2 ^ v : ℤ) * (2 * (w : ℤ) + 1) := by rw [hY_eq]; push_cast; ring
      have hZ_int : ((3 * w + 2 : ℕ) : ℤ) = 3 * (w : ℤ) + 2 := by push_cast; ring
      dsimp only [Lval, rNext]
      rw [hY_int, hr_eq, hZ_int, pow_succ, hp3_eq]
      ring
    have hnonneg : (0 : ℤ) ≤ (3 ^ (m + 1) : ℤ) * Y + r := by
      rw [hident]
      have h2v : (0 : ℤ) ≤ (2 ^ v : ℤ) := by positivity
      nlinarith
    refine ⟨hnonneg, ?_⟩
    have htoNat : ((3 ^ (m + 1) : ℤ) * Y + r).toNat = 2 ^ v * (2 * Lval.toNat) := by
      have hL_eq : (Lval.toNat : ℤ) = Lval := Int.toNat_of_nonneg hZpos
      have h1 : (((2 ^ v * (2 * Lval.toNat) : ℕ) : ℤ)) = (3 ^ (m + 1) : ℤ) * Y + r := by
        rw [hident]; push_cast; rw [hL_eq]
      rw [← h1, Int.toNat_natCast]
    have hL_step : shortcutStep^[v + 1] ((3 ^ (m + 1) : ℤ) * Y + r).toNat = Lval.toNat := by
      rw [htoNat, show v + 1 = 1 + v by omega,
        Function.iterate_add_apply shortcutStep 1 v,
        shortcutStep_pow2_mul, Function.iterate_one, shortcutStep_two_mul]
    have hR_step : shortcutStep^[v + 1] Y = 3 * w + 2 := by
      rw [hY_eq, show v + 1 = 1 + v by omega,
        Function.iterate_add_apply shortcutStep 1 v,
        shortcutStep_pow2_mul, Function.iterate_one, shortcutStep_two_mul_add_one]
    rw [Function.iterate_add_apply shortcutStep k (v + 1),
      Function.iterate_add_apply shortcutStep k (v + 1), hL_step, hR_step]
    exact hZeq

/-- **Universal Power-of-3 Merger**: For EVERY `m : ℕ` and EVERY integer `r : ℤ`,
`(3^m * Y + r, Y)` merges at an equal clock `k` on a full 2-adic residue class `Y ≡ c (mod 2^K)`
for all `Y ≥ M`. -/
theorem pow3_merges_mod_pow2 (m : ℕ) :
    ∀ r : ℤ, ∃ K c M k : ℕ, c < 2 ^ K ∧
      ∀ Y : ℕ, M ≤ Y → Y % 2 ^ K = c →
        (0 : ℤ) ≤ (3 ^ m : ℤ) * Y + r ∧
        shortcutStep^[k] ((3 ^ m : ℤ) * Y + r).toNat = shortcutStep^[k] Y := by
  induction m with
  | zero =>
    intro r
    by_cases hsign : 0 ≤ r
    · obtain ⟨K, c, M, k, hc, hall⟩ := diff_merges_mod_pow2 r.toNat
      refine ⟨K, c, M, k, hc, fun Y hYM hYmod => ?_⟩
      have hr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hsign
      have hpos : (0 : ℤ) ≤ (3 ^ 0 : ℤ) * Y + r := by simp; omega
      have htn : ((3 ^ 0 : ℤ) * Y + r).toNat = Y + r.toNat := by simp; omega
      exact ⟨hpos, by rw [htn]; exact hall Y hYM hYmod⟩
    · set d := (-r).toNat
      have hd_eq : (d : ℤ) = -r := Int.toNat_of_nonneg (by omega)
      obtain ⟨K, c, M, k, hc, hall⟩ := diff_merges_mod_pow2 d
      refine ⟨K, (c + d) % 2 ^ K, M + d, k, Nat.mod_lt _ (by positivity), fun Y hYM hYmod => ?_⟩
      have hpos : (0 : ℤ) ≤ (3 ^ 0 : ℤ) * Y + r := by simp; omega
      have htn : ((3 ^ 0 : ℤ) * Y + r).toNat = Y - d := by simp; omega
      have hYdM : M ≤ Y - d := by omega
      have hYd_mod : (Y - d) % 2 ^ K = c := by
        have h1 : (Y - d + d) % 2 ^ K = (c + d) % 2 ^ K := by
          rw [Nat.sub_add_cancel (by omega)]; exact hYmod
        have h2 : (Y - d) % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
        have h3 : (((Y - d) % 2 ^ K) + d % 2 ^ K) % 2 ^ K = (c + d % 2 ^ K) % 2 ^ K := by
          rw [← Nat.add_mod, h1, ← Nat.add_mod_mod]
        have hd_lt : d % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
        set a := (Y - d) % 2 ^ K
        set b := d % 2 ^ K
        set P := 2 ^ K
        by_cases ha : a + b < P
        · by_cases hc' : c + b < P
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc'] at h3; omega
          · have hlt2 : c + b - P < P := by omega
            rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at h3
            omega
        · have hlt1 : a + b - P < P := by omega
          by_cases hc' : c + b < P
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hc'] at h3
            omega
          · have hlt2 : c + b - P < P := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1,
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at h3
            omega
      refine ⟨hpos, ?_⟩
      rw [htn]
      have hsym := hall (Y - d) hYdM hYd_mod
      rw [Nat.sub_add_cancel (by omega)] at hsym
      exact hsym.symm
  | succ m ih =>
    intro r
    by_cases hr : r = 0
    · subst hr
      have hp3odd : (3 ^ (m + 1)) % 2 = 1 := pow3_odd (m + 1)
      have hp3_ge : 3 ≤ 3 ^ (m + 1) := by
        have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
        rw [pow_succ]; omega
      set half := 3 ^ (m + 1) / 2
      have hhalf_pos : 1 ≤ half := by omega
      have hp3_split : 3 ^ (m + 1) = 2 * half + 1 := by omega
      set rNext : ℤ := -(half : ℤ)
      have hrNext_ne : rNext ≠ 0 := by omega
      obtain ⟨K, c, M, k, hc, hall⟩ := pow3_succ_of_ne_zero m ih rNext hrNext_ne
      obtain ⟨cw, hcw_lt, hcw_mod⟩ := exists_mul_add_mod_pow2 3 2 c K (by decide)
      rw [Nat.mod_eq_of_lt hc] at hcw_mod
      refine ⟨K + 1, 2 * cw + 1, 2 * M + 1, k + 1, by rw [pow_succ]; omega, fun Y hYM hYmod => ?_⟩
      have hnonneg : (0 : ℤ) ≤ (3 ^ (m + 1) : ℤ) * Y + 0 := by positivity
      refine ⟨hnonneg, ?_⟩
      set t := Y / 2 ^ (K + 1)
      set w := 2 ^ K * t + cw
      have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
      have hY_eq : Y = 2 * w + 1 := by
        have hd : Y = 2 ^ (K + 1) * t + Y % 2 ^ (K + 1) := (Nat.div_add_mod Y (2 ^ (K + 1))).symm
        rw [hYmod, hpow] at hd
        calc Y = 2 * 2 ^ K * t + (2 * cw + 1) := hd
          _ = 2 * (2 ^ K * t + cw) + 1 := by ring
      have hwM : M ≤ w := by omega
      have hZM : M ≤ 3 * w + 2 := by omega
      have hZmod : (3 * w + 2) % 2 ^ K = c := by
        have : 3 * w + 2 = 2 ^ K * (3 * t) + (3 * cw + 2) := by dsimp only [w]; ring
        rw [this, Nat.mul_add_mod, hcw_mod]
      obtain ⟨hZpos, hZeq⟩ := hall (3 * w + 2) hZM hZmod
      have htn0 : ((3 ^ (m + 1) : ℤ) * Y + 0).toNat = 3 ^ (m + 1) * Y := by
        have h1 : ((3 ^ (m + 1) * Y : ℕ) : ℤ) = (3 ^ (m + 1) : ℤ) * Y + 0 := by push_cast; ring
        rw [← h1, Int.toNat_natCast]
      have hL1 : shortcutStep (3 ^ (m + 1) * Y) = ((3 ^ (m + 1) : ℤ) * (3 * w + 2 : ℕ) + rNext).toNat := by
        have hodd_prod : 3 ^ (m + 1) * Y = 2 * (3 ^ (m + 1) * w + half) + 1 := by
          have h1 : 3 ^ (m + 1) * Y = 2 * (3 ^ (m + 1) * w) + 3 ^ (m + 1) := by rw [hY_eq]; ring
          omega
        rw [hodd_prod, shortcutStep_two_mul_add_one]
        have hEqInt : ((3 * (3 ^ (m + 1) * w + half) + 2 : ℕ) : ℤ) =
            (3 ^ (m + 1) : ℤ) * (3 * w + 2 : ℕ) + rNext := by
          dsimp only [rNext]
          have hpz : (3 ^ (m + 1) : ℤ) = 2 * (half : ℤ) + 1 := by exact_mod_cast hp3_split
          push_cast; rw [hpz]; ring
        rw [← hEqInt, Int.toNat_natCast]
      rw [htn0, Function.iterate_succ_apply, Function.iterate_succ_apply, hL1, hY_eq,
        shortcutStep_two_mul_add_one]
      exact hZeq
    · exact pow3_succ_of_ne_zero m ih r hr

/-! ## Section 3: Universal Dyadic-Triadic Affine Progression Merger (Open-Dense!) -/

/-- For ANY `A B d v1 v2 p q : ℕ` with `d` odd, `A + 2^v1 * 3^p * d * s` and
`B + 2^v2 * 3^q * d * s` merge at fixed clocks `(k1, k2)` on a full 2-adic residue class
`s ≡ r (mod 2^K)` for all `s ≥ S0`. -/
theorem universal_dyadic_triadic_merges (A B d v1 v2 p q : ℕ) (hd : d % 2 = 1) :
    ∃ K r S0 k1 k2 : ℕ, r < 2 ^ K ∧
      ∀ s, S0 ≤ s → s % 2 ^ K = r →
        shortcutStep^[k1] (A + 2 ^ v1 * 3 ^ p * d * s) =
        shortcutStep^[k2] (B + 2 ^ v2 * 3 ^ q * d * s) := by
  obtain ⟨A', o1, hA⟩ := strip_pow2_slope A v1 (3 ^ p * d)
  obtain ⟨B', o2, hB⟩ := strip_pow2_slope B v2 (3 ^ q * d)
  have hA' : ∀ s, shortcutStep^[v1] (A + 2 ^ v1 * 3 ^ p * d * s) = A' + 3 ^ (o1 + p) * d * s := by
    intro s
    rw [show 2 ^ v1 * 3 ^ p * d * s = 2 ^ v1 * (3 ^ p * d) * s by ring, hA s, pow_add]
    ring
  have hB' : ∀ s, shortcutStep^[v2] (B + 2 ^ v2 * 3 ^ q * d * s) = B' + 3 ^ (o2 + q) * d * s := by
    intro s
    rw [show 2 ^ v2 * 3 ^ q * d * s = 2 ^ v2 * (3 ^ q * d) * s by ring, hB s, pow_add]
    ring
  by_cases hle : o2 + q ≤ o1 + p
  · set m := (o1 + p) - (o2 + q)
    set rOff : ℤ := (A' : ℤ) - (3 ^ m : ℤ) * (B' : ℤ)
    obtain ⟨K, c, M, k, hc, hall⟩ := pow3_merges_mod_pow2 m rOff
    have hmul_odd : (3 ^ (o2 + q) * d) % 2 = 1 := by
      have hp3 := pow3_odd (o2 + q)
      rw [Nat.mul_mod, hp3, hd]
    obtain ⟨r, hr_lt, hr_mod⟩ := exists_mul_add_mod_pow2 (3 ^ (o2 + q) * d) B' c K hmul_odd
    rw [Nat.mod_eq_of_lt hc] at hr_mod
    refine ⟨K, r, M, k + v1, k + v2, hr_lt, fun s hsM hsMod => ?_⟩
    set Y := B' + 3 ^ (o2 + q) * d * s
    have hYM : M ≤ Y := by
      have hpos : 1 ≤ 3 ^ (o2 + q) * d := by
        have h1 : 1 ≤ 3 ^ (o2 + q) := Nat.one_le_pow _ 3 (by decide)
        have h2 : 1 ≤ d := by omega
        exact Nat.mul_pos h1 h2
      dsimp only [Y]; nlinarith
    have hYmod : Y % 2 ^ K = c := by
      set qs := s / 2 ^ K
      have hsd : s = 2 ^ K * qs + r := by
        rw [← hsMod]; exact (Nat.div_add_mod s (2 ^ K)).symm
      have hY_rw : Y = 2 ^ K * (3 ^ (o2 + q) * d * qs) + (3 ^ (o2 + q) * d * r + B') := by
        dsimp only [Y]; rw [hsd]; ring
      rw [hY_rw, Nat.mul_add_mod, hr_mod]
    obtain ⟨hpos, heq⟩ := hall Y hYM hYmod
    have hX_eq : ((3 ^ m : ℤ) * Y + rOff).toNat = A' + 3 ^ (o1 + p) * d * s := by
      have hp_eq : o1 + p = m + (o2 + q) := by omega
      have hInt : ((A' + 3 ^ (o1 + p) * d * s : ℕ) : ℤ) = (3 ^ m : ℤ) * Y + rOff := by
        dsimp only [Y, rOff]; rw [hp_eq, pow_add]; push_cast; ring
      rw [← hInt, Int.toNat_natCast]
    rw [Function.iterate_add_apply shortcutStep k v1,
      Function.iterate_add_apply shortcutStep k v2, hA' s, hB' s, ← hX_eq]
    exact heq
  · set m := (o2 + q) - (o1 + p)
    set rOff : ℤ := (B' : ℤ) - (3 ^ m : ℤ) * (A' : ℤ)
    obtain ⟨K, c, M, k, hc, hall⟩ := pow3_merges_mod_pow2 m rOff
    have hmul_odd : (3 ^ (o1 + p) * d) % 2 = 1 := by
      have hp3 := pow3_odd (o1 + p)
      rw [Nat.mul_mod, hp3, hd]
    obtain ⟨r, hr_lt, hr_mod⟩ := exists_mul_add_mod_pow2 (3 ^ (o1 + p) * d) A' c K hmul_odd
    rw [Nat.mod_eq_of_lt hc] at hr_mod
    refine ⟨K, r, M, k + v1, k + v2, hr_lt, fun s hsM hsMod => ?_⟩
    set Y := A' + 3 ^ (o1 + p) * d * s
    have hYM : M ≤ Y := by
      have hpos : 1 ≤ 3 ^ (o1 + p) * d := by
        have h1 : 1 ≤ 3 ^ (o1 + p) := Nat.one_le_pow _ 3 (by decide)
        have h2 : 1 ≤ d := by omega
        exact Nat.mul_pos h1 h2
      dsimp only [Y]; nlinarith
    have hYmod : Y % 2 ^ K = c := by
      set qs := s / 2 ^ K
      have hsd : s = 2 ^ K * qs + r := by
        rw [← hsMod]; exact (Nat.div_add_mod s (2 ^ K)).symm
      have hY_rw : Y = 2 ^ K * (3 ^ (o1 + p) * d * qs) + (3 ^ (o1 + p) * d * r + A') := by
        dsimp only [Y]; rw [hsd]; ring
      rw [hY_rw, Nat.mul_add_mod, hr_mod]
    obtain ⟨hpos, heq⟩ := hall Y hYM hYmod
    have hX_eq : ((3 ^ m : ℤ) * Y + rOff).toNat = B' + 3 ^ (o2 + q) * d * s := by
      have hp_eq : o2 + q = m + (o1 + p) := by omega
      have hInt : ((B' + 3 ^ (o2 + q) * d * s : ℕ) : ℤ) = (3 ^ m : ℤ) * Y + rOff := by
        dsimp only [Y, rOff]; rw [hp_eq, pow_add]; push_cast; ring
      rw [← hInt, Int.toNat_natCast]
    rw [Function.iterate_add_apply shortcutStep k v1,
      Function.iterate_add_apply shortcutStep k v2, hA' s, hB' s, ← hX_eq]
    exact heq.symm

/-- **Open-dense version**: EVERY 2-adic ball `s ≡ s0 (mod 2^D0)` contains a full sub-ball
`s ≡ r (mod 2^(D0 + K))` on which `A + 2^v1 * 3^p * d * s` and `B + 2^v2 * 3^q * d * s` merge
at fixed clocks `(k1, k2)` for all `s ≥ S0`. -/
theorem universal_dyadic_triadic_open_dense (A B d v1 v2 p q D0 s0 : ℕ) (hd : d % 2 = 1) :
    ∃ K r S0 k1 k2 : ℕ, r < 2 ^ (D0 + K) ∧ r % 2 ^ D0 = s0 % 2 ^ D0 ∧
      ∀ s, S0 ≤ s → s % 2 ^ (D0 + K) = r →
        shortcutStep^[k1] (A + 2 ^ v1 * 3 ^ p * d * s) =
        shortcutStep^[k2] (B + 2 ^ v2 * 3 ^ q * d * s) := by
  set r0 := s0 % 2 ^ D0
  have hr0_lt : r0 < 2 ^ D0 := Nat.mod_lt _ (by positivity)
  obtain ⟨K, rt, T0, k1, k2, hrt_lt, hall⟩ :=
    universal_dyadic_triadic_merges
      (A + 2 ^ v1 * 3 ^ p * d * r0)
      (B + 2 ^ v2 * 3 ^ q * d * r0)
      d (v1 + D0) (v2 + D0) p q hd
  refine ⟨K, r0 + 2 ^ D0 * rt, r0 + 2 ^ D0 * T0, k1, k2, ?_, ?_, ?_⟩
  · rw [pow_add]
    have h1 : r0 + 2 ^ D0 * rt < 2 ^ D0 * (rt + 1) := by rw [Nat.mul_succ]; omega
    have h2 : 2 ^ D0 * (rt + 1) ≤ 2 ^ D0 * 2 ^ K := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  · intro s hsM hsMod
    set qS := s / 2 ^ (D0 + K)
    set t := 2 ^ K * qS + rt
    have hs_eq : s = r0 + 2 ^ D0 * t := by
      have hd : s = 2 ^ (D0 + K) * qS + s % 2 ^ (D0 + K) := (Nat.div_add_mod s (2 ^ (D0 + K))).symm
      rw [hsMod, pow_add] at hd
      calc s = 2 ^ D0 * 2 ^ K * qS + (r0 + 2 ^ D0 * rt) := hd
        _ = r0 + 2 ^ D0 * (2 ^ K * qS + rt) := by ring
    have htM : T0 ≤ t := by
      have h1 : r0 + 2 ^ D0 * T0 ≤ r0 + 2 ^ D0 * t := by rw [← hs_eq]; exact hsM
      exact Nat.le_of_mul_le_mul_left (by omega : 2 ^ D0 * T0 ≤ 2 ^ D0 * t) (by positivity : 0 < 2 ^ D0)
    have htMod : t % 2 ^ K = rt := by
      dsimp only [t]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrt_lt]
    have hstep := hall t htM htMod
    have hL : A + 2 ^ v1 * 3 ^ p * d * s =
        (A + 2 ^ v1 * 3 ^ p * d * r0) + 2 ^ (v1 + D0) * 3 ^ p * d * t := by
      rw [hs_eq, pow_add]; ring
    have hR : B + 2 ^ v2 * 3 ^ q * d * s =
        (B + 2 ^ v2 * 3 ^ q * d * r0) + 2 ^ (v2 + D0) * 3 ^ q * d * t := by
      rw [hs_eq, pow_add]; ring
    rw [hL, hR]
    exact hstep

/-! ## Section 4: Universal One-Arm-to-Two-Arm Lifting for Collatz (`E3` & Row 314) -/

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- **Universal One-Arm-to-Two-Arm Lifting on `ForwardOddTwinDescent.E3`**:
ANY single-arm lower contraction `4*(u0 + 2^D*s) - 1 ↔ 4*(v0 + 2^a*3^b*s) - 1`
(with `1 ≤ v0 < u0` and `2^a * 3^b ≤ 2^D`) automatically lifts to a full two-arm
`OddTwinDescends` discharge (`∉ E3`) on a 2-adically **open-dense** subset of `s`! -/
theorem forward_one_arm_lifts_open_dense {u0 v0 D a b i j : ℕ}
    (hv0 : 1 ≤ v0) (hvu : v0 < u0) (hslope : 2 ^ a * 3 ^ b ≤ 2 ^ D)
    (hlo : (⟨4 * u0 - 1, 4 * 2 ^ D⟩ : TriplingLowerAffineForm).Joins
           ⟨4 * v0 - 1, 4 * (2 ^ a * 3 ^ b)⟩ i j)
    (D0 s0 : ℕ) :
    ∃ K r S0 : ℕ, r < 2 ^ (D0 + K) ∧ r % 2 ^ D0 = s0 % 2 ^ D0 ∧
      ∀ s, S0 ≤ s → s % 2 ^ (D0 + K) = r →
        OddTwinDescends (u0 + 2 ^ D * s) ∧ ¬ E3 (u0 + 2 ^ D * s) := by
  obtain ⟨K, r, S0, k1, k2, hr_lt, hr_mod, hup⟩ :=
    universal_dyadic_triadic_open_dense
      (64 * u0 - 1) (64 * v0 - 1) 1 (D + 6) (a + 6) 0 b D0 s0 (by decide)
  refine ⟨K, r, S0, hr_lt, hr_mod, fun s hsM hsMod => ?_⟩
  have hlo_eq := joinEq hlo s
  dsimp only [TriplingLowerAffineForm.value] at hlo_eq
  have hloU : 4 * u0 - 1 + 4 * 2 ^ D * s = 4 * (u0 + 2 ^ D * s) - 1 := by
    rw [show 4 * 2 ^ D * s = 4 * (2 ^ D * s) by ring]; omega
  have hloV : 4 * v0 - 1 + 4 * (2 ^ a * 3 ^ b) * s = 4 * (v0 + 2 ^ a * 3 ^ b * s) - 1 := by
    rw [show 4 * (2 ^ a * 3 ^ b) * s = 4 * (2 ^ a * 3 ^ b * s) by ring]; omega
  rw [hloU, hloV] at hlo_eq
  have hup_eq := hup s hsM hsMod
  have hupU : 64 * u0 - 1 + 2 ^ (D + 6) * 3 ^ 0 * 1 * s = 64 * (u0 + 2 ^ D * s) - 1 := by
    have : 2 ^ (D + 6) * 3 ^ 0 * 1 * s = 64 * (2 ^ D * s) := by rw [pow_add]; ring
    rw [this]; omega
  have hupV : 64 * v0 - 1 + 2 ^ (a + 6) * 3 ^ b * 1 * s = 64 * (v0 + 2 ^ a * 3 ^ b * s) - 1 := by
    have : 2 ^ (a + 6) * 3 ^ b * 1 * s = 64 * (2 ^ a * 3 ^ b * s) := by rw [pow_add]; ring
    rw [this]; omega
  rw [hupU, hupV] at hup_eq
  have hdesc : OddTwinDescends (u0 + 2 ^ D * s) :=
    ⟨v0 + 2 ^ a * 3 ^ b * s, by omega, by nlinarith, ⟨i, j, hlo_eq⟩, ⟨k1, k2, hup_eq⟩⟩
  exact ⟨hdesc, fun hE3 => hE3.2 hdesc⟩

/-- **Universal One-Arm-to-Two-Arm Lifting on Row 314 (breaks through the `9B - 1` upper-arm wall!)**:
ANY single-arm lower contraction `parent (hB0 + 2^D*s) ↔ parent (hC0 + 2^a*3^b*s)` on
companion-five indices (`hB0 ≡ hC0 ≡ 7 mod 8`, `D ≥ 3`, `a ≥ 3`, `hC0 < hB0`, `2^a*3^b ≤ 2^D`)
automatically lifts to a full two-arm `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)`
discharge inside EVERY 2-adic ball `s ≡ s0 (mod 2^D0)` (in particular, inside ANY `2^P`-periodic
price residue class where `price (parent C) ≤ price (parent B)`). -/
theorem row314_comp5_one_arm_lifts_open_dense {hB0 hC0 D a b i j : ℕ}
    (hB8 : hB0 % 8 = 7) (hC8 : hC0 % 8 = 7) (hD3 : 3 ≤ D) (ha3 : 3 ≤ a)
    (hCB : hC0 < hB0) (hslope : 2 ^ a * 3 ^ b ≤ 2 ^ D)
    (hlo : (⟨82 + 288 * hB0, 288 * 2 ^ D⟩ : TriplingLowerAffineForm).Joins
           ⟨82 + 288 * hC0, 288 * (2 ^ a * 3 ^ b)⟩ i j)
    (D0 s0 : ℕ) :
    ∃ K r S0 : ℕ, r < 2 ^ (D0 + K) ∧ r % 2 ^ D0 = s0 % 2 ^ D0 ∧
      ∀ {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ), S0 ≤ s → s % 2 ^ (D0 + K) = r →
        price (parent (hC0 + 2 ^ a * 3 ^ b * s)) ≤ price (parent (hB0 + 2 ^ D * s)) →
        0 < price (parent (hB0 + 2 ^ D * s)) →
        Paid (ThreeRow314Price.weight L price mult) (hB0 + 2 ^ D * s) := by
  -- 9 * parent (h0 + hs * s) - 1 = (737 + 2592 * h0) + 2592 * hs * s, where 2592 = 2^5 * 3^4
  obtain ⟨K, r, S0, k1, k2, hr_lt, hr_mod, hup⟩ :=
    universal_dyadic_triadic_open_dense
      (737 + 2592 * hB0) (737 + 2592 * hC0) 1 (D + 5) (a + 5) 4 (b + 4) D0 s0 (by decide)
  refine ⟨K, r, S0, hr_lt, hr_mod, fun {L mult price} s hsM hsMod le pos => ?_⟩
  have hlo_eq := joinEq hlo s
  dsimp only [TriplingLowerAffineForm.value] at hlo_eq
  have hloB : 82 + 288 * hB0 + 288 * 2 ^ D * s = parent (hB0 + 2 ^ D * s) := by
    dsimp only [parent]; ring
  have hloC : 82 + 288 * hC0 + 288 * (2 ^ a * 3 ^ b) * s = parent (hC0 + 2 ^ a * 3 ^ b * s) := by
    dsimp only [parent]; ring
  rw [hloB, hloC] at hlo_eq
  have hup_eq := hup s hsM hsMod
  have hupB : 737 + 2592 * hB0 + 2 ^ (D + 5) * 3 ^ 4 * 1 * s =
      9 * parent (hB0 + 2 ^ D * s) - 1 := by
    dsimp only [parent]
    have : 2 ^ (D + 5) * 3 ^ 4 * 1 * s = 2592 * (2 ^ D * s) := by rw [pow_add]; ring
    rw [this]; omega
  have hupC : 737 + 2592 * hC0 + 2 ^ (a + 5) * 3 ^ (b + 4) * 1 * s =
      9 * parent (hC0 + 2 ^ a * 3 ^ b * s) - 1 := by
    dsimp only [parent]
    have : 2 ^ (a + 5) * 3 ^ (b + 4) * 1 * s = 2592 * (2 ^ a * 3 ^ b * s) := by
      rw [pow_add, pow_add]; ring
    rw [this]; omega
  rw [hupB, hupC] at hup_eq
  have hBmod : (hB0 + 2 ^ D * s) % 8 = 7 := by
    have hdiv : 2 ^ D = 8 * 2 ^ (D - 3) := by
      calc 2 ^ D = 2 ^ (3 + (D - 3)) := congrArg (2 ^ ·) (by omega)
        _ = 8 * 2 ^ (D - 3) := by rw [pow_add]; ring
    rw [hdiv, show 8 * 2 ^ (D - 3) * s = 8 * (2 ^ (D - 3) * s) by ring]; omega
  have hCmod : (hC0 + 2 ^ a * 3 ^ b * s) % 8 = 7 := by
    have hdiv : 2 ^ a = 8 * 2 ^ (a - 3) := by
      calc 2 ^ a = 2 ^ (3 + (a - 3)) := congrArg (2 ^ ·) (by omega)
        _ = 8 * 2 ^ (a - 3) := by rw [pow_add]; ring
    rw [hdiv, show 8 * 2 ^ (a - 3) * 3 ^ b * s = 8 * (2 ^ (a - 3) * 3 ^ b * s) by ring]; omega
  exact comp5_paid_same_fee hBmod hCmod (by nlinarith) le pos ⟨i, j, hlo_eq⟩ ⟨k1, k2, hup_eq⟩

/-- **Unconditional Periodic-Price Corollary**: On ANY positive `2^P`-periodic price table
(including `Row314TwoFamilyFootprints` and `Row314TwoFamilyIndependentFootprints`), if a
lower-arm companion-five contraction has ANY witness `s0` with `price (parent C(s0)) ≤ price (parent B(s0))`,
then it unconditionally discharges a full 2-adic progression `s ≡ r (mod 2^(P + K))` (`s ≥ S0`)
with ZERO remaining side conditions on `price`. -/
theorem row314_comp5_one_arm_periodic_price {L mult P hB0 hC0 D a b i j s0 : ℕ}
    {price : ℕ → ℕ}
    (hper : ∀ n, price (n + 2 ^ P) = price n)
    (hpos : ∀ n, 0 < price n)
    (hB8 : hB0 % 8 = 7) (hC8 : hC0 % 8 = 7) (hD3 : 3 ≤ D) (ha3 : 3 ≤ a)
    (hCB : hC0 < hB0) (hslope : 2 ^ a * 3 ^ b ≤ 2 ^ D)
    (hlo : (⟨82 + 288 * hB0, 288 * 2 ^ D⟩ : TriplingLowerAffineForm).Joins
           ⟨82 + 288 * hC0, 288 * (2 ^ a * 3 ^ b)⟩ i j)
    (hle0 : price (parent (hC0 + 2 ^ a * 3 ^ b * s0)) ≤ price (parent (hB0 + 2 ^ D * s0))) :
    ∃ K r S0 : ℕ, r < 2 ^ (P + K) ∧ r % 2 ^ P = s0 % 2 ^ P ∧
      ∀ s, S0 ≤ s → s % 2 ^ (P + K) = r →
        Paid (ThreeRow314Price.weight L price mult) (hB0 + 2 ^ D * s) := by
  have hper_mul : ∀ n q, price (n + q * 2 ^ P) = price n := by
    intro n q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hper_mod : ∀ x y, x % 2 ^ P = y % 2 ^ P → price x = price y := by
    intro x y hxy
    have hx : x = x % 2 ^ P + (x / 2 ^ P) * 2 ^ P := by
      have := (Nat.div_add_mod x (2 ^ P)).symm; linarith
    have hy : y = y % 2 ^ P + (y / 2 ^ P) * 2 ^ P := by
      have := (Nat.div_add_mod y (2 ^ P)).symm; linarith
    rw [hx, hy, hper_mul, hper_mul, hxy]
  obtain ⟨K, r, S0, hr_lt, hr_mod, hpaid⟩ :=
    row314_comp5_one_arm_lifts_open_dense hB8 hC8 hD3 ha3 hCB hslope hlo P s0
  refine ⟨K, r, S0, hr_lt, hr_mod, fun s hsM hsMod => ?_⟩
  have hs_modP : s % 2 ^ P = s0 % 2 ^ P := by
    have hdiv : 2 ^ P ∣ 2 ^ (P + K) := by rw [pow_add]; exact dvd_mul_right _ _
    have := Nat.mod_mod_of_dvd s hdiv
    rw [hsMod, hr_mod] at this
    exact this.symm
  have hB_eq : price (parent (hB0 + 2 ^ D * s)) = price (parent (hB0 + 2 ^ D * s0)) := by
    apply hper_mod
    dsimp only [parent]
    rw [show 82 + 288 * (hB0 + 2 ^ D * s) = (82 + 288 * hB0) + (288 * 2 ^ D) * s by ring,
      show 82 + 288 * (hB0 + 2 ^ D * s0) = (82 + 288 * hB0) + (288 * 2 ^ D) * s0 by ring,
      Nat.add_mod, Nat.add_mod (82 + 288 * hB0), Nat.mul_mod, Nat.mul_mod (288 * 2 ^ D), hs_modP]
  have hC_eq : price (parent (hC0 + 2 ^ a * 3 ^ b * s)) = price (parent (hC0 + 2 ^ a * 3 ^ b * s0)) := by
    apply hper_mod
    dsimp only [parent]
    rw [show 82 + 288 * (hC0 + 2 ^ a * 3 ^ b * s) = (82 + 288 * hC0) + (288 * 2 ^ a * 3 ^ b) * s by ring,
      show 82 + 288 * (hC0 + 2 ^ a * 3 ^ b * s0) = (82 + 288 * hC0) + (288 * 2 ^ a * 3 ^ b) * s0 by ring,
      Nat.add_mod, Nat.add_mod (82 + 288 * hC0), Nat.mul_mod, Nat.mul_mod (288 * 2 ^ a * 3 ^ b), hs_modP]
  exact hpaid s hsM hsMod (by rw [hC_eq, hB_eq]; exact hle0) (hpos _)

/-- **Fully General Live-Caller Lifting (includes own-height-one, companion-five, cross-tier,
AND physically larger cheap-tier helpers!)**: for ANY lower-arm affine match
`parent (hB0 + 2^D * s) ↔ parent (hC0 + 2^a * 3^b * s)`, EVERY 2-adic ball `s ≡ s0 (mod 2^D0)`
contains a full residue class `s ≡ r (mod 2^(D0 + K))` on which `Row314CommonRank.Paid` holds
for every `s ≥ S0` whenever both `parent hB, parent hC` are `Live` and
`price (parent hC) * parent hC < price (parent hB) * parent hB`. -/
theorem row314_live_one_arm_lifts_open_dense {hB0 hC0 D a b i j : ℕ}
    (hlo : (⟨82 + 288 * hB0, 288 * 2 ^ D⟩ : TriplingLowerAffineForm).Joins
           ⟨82 + 288 * hC0, 288 * (2 ^ a * 3 ^ b)⟩ i j)
    (D0 s0 : ℕ) :
    ∃ K r S0 : ℕ, r < 2 ^ (D0 + K) ∧ r % 2 ^ D0 = s0 % 2 ^ D0 ∧
      ∀ {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ), S0 ≤ s → s % 2 ^ (D0 + K) = r →
        Live (parent (hB0 + 2 ^ D * s)) →
        Live (parent (hC0 + 2 ^ a * 3 ^ b * s)) →
        price (parent (hC0 + 2 ^ a * 3 ^ b * s)) * parent (hC0 + 2 ^ a * 3 ^ b * s) <
          price (parent (hB0 + 2 ^ D * s)) * parent (hB0 + 2 ^ D * s) →
        Paid (ThreeRow314Price.weight L price mult) (hB0 + 2 ^ D * s) := by
  obtain ⟨K, r, S0, k1, k2, hr_lt, hr_mod, hup⟩ :=
    universal_dyadic_triadic_open_dense
      (737 + 2592 * hB0) (737 + 2592 * hC0) 1 (D + 5) (a + 5) 4 (b + 4) D0 s0 (by decide)
  refine ⟨K, r, S0, hr_lt, hr_mod, fun {L mult price} s hsM hsMod liveB liveC hlt => ?_⟩
  have hlo_eq := joinEq hlo s
  dsimp only [TriplingLowerAffineForm.value] at hlo_eq
  have hloB : 82 + 288 * hB0 + 288 * 2 ^ D * s = parent (hB0 + 2 ^ D * s) := by
    dsimp only [parent]; ring
  have hloC : 82 + 288 * hC0 + 288 * (2 ^ a * 3 ^ b) * s = parent (hC0 + 2 ^ a * 3 ^ b * s) := by
    dsimp only [parent]; ring
  rw [hloB, hloC] at hlo_eq
  have hup_eq := hup s hsM hsMod
  have hupB : 737 + 2592 * hB0 + 2 ^ (D + 5) * 3 ^ 4 * 1 * s =
      9 * parent (hB0 + 2 ^ D * s) - 1 := by
    dsimp only [parent]
    have : 2 ^ (D + 5) * 3 ^ 4 * 1 * s = 2592 * (2 ^ D * s) := by rw [pow_add]; ring
    rw [this]; omega
  have hupC : 737 + 2592 * hC0 + 2 ^ (a + 5) * 3 ^ (b + 4) * 1 * s =
      9 * parent (hC0 + 2 ^ a * 3 ^ b * s) - 1 := by
    dsimp only [parent]
    have : 2 ^ (a + 5) * 3 ^ (b + 4) * 1 * s = 2592 * (2 ^ a * 3 ^ b * s) := by
      rw [pow_add, pow_add]; ring
    rw [this]; omega
  rw [hupB, hupC] at hup_eq
  refine Or.inr (Or.inr (Or.inl ⟨parent (hC0 + 2 ^ a * 3 ^ b * s),
    by unfold parent; omega, by unfold parent; omega, ?_, ⟨i, j, hlo_eq⟩, ⟨k1, k2, hup_eq⟩⟩))
  rw [ThreeRow314Price.at_open314 liveC (by unfold parent; omega),
      ThreeRow314Price.at_open314 liveB (by unfold parent; omega)]
  exact hlt

/-- **Showcase Corollary 1 (25% of all odd integers!)**: EVERY 2-adic ball inside `u ≡ 5 (mod 8)`
contains a full 2-adic congruence class of `u` satisfying `OddTwinDescends u` (hence `∉ E3`),
lifted from the single 4-step lower contraction `4*(5 + 8s) - 1 ↔ 4*(2 + 3s) - 1`. -/
theorem forward_mod8_5_open_dense (D0 s0 : ℕ) :
    ∃ K r S0 : ℕ, r < 2 ^ (D0 + K) ∧ r % 2 ^ D0 = s0 % 2 ^ D0 ∧
      ∀ s, S0 ≤ s → s % 2 ^ (D0 + K) = r →
        OddTwinDescends (5 + 8 * s) ∧ ¬ E3 (5 + 8 * s) :=
  forward_one_arm_lifts_open_dense (u0 := 5) (v0 := 2) (D := 3) (a := 0) (b := 1) (i := 4) (j := 1)
    (by decide) (by decide) (by decide) (by decide) D0 s0

/-- **Showcase Corollary 2 (full `h ≡ 679 mod 1024` companion-five class!)**: EVERY 2-adic ball
inside `h = 679 + 1024*s` (including the previously uncovered half `1703 + 2048*s` and every
prescribed `2^P`-periodic price residue class!) contains a full 2-adic congruence class on which
`Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)` holds whenever
`price (parent (143 + 216*s)) ≤ price (parent (679 + 1024*s))`. -/
theorem row314_679_mod1024_open_dense (D0 s0 : ℕ) :
    ∃ K r S0 : ℕ, r < 2 ^ (D0 + K) ∧ r % 2 ^ D0 = s0 % 2 ^ D0 ∧
      ∀ {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ), S0 ≤ s → s % 2 ^ (D0 + K) = r →
        price (parent (143 + 216 * s)) ≤ price (parent (679 + 1024 * s)) →
        0 < price (parent (679 + 1024 * s)) →
        Paid (ThreeRow314Price.weight L price mult) (679 + 1024 * s) :=
  row314_comp5_one_arm_lifts_open_dense (hB0 := 679) (hC0 := 143) (D := 10) (a := 3) (b := 3)
    (i := 11) (j := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) D0 s0

#print axioms diff_merges_mod_pow2
#print axioms pow3_merges_mod_pow2
#print axioms universal_dyadic_triadic_merges
#print axioms universal_dyadic_triadic_open_dense
#print axioms forward_one_arm_lifts_open_dense
#print axioms row314_comp5_one_arm_lifts_open_dense
#print axioms row314_comp5_one_arm_periodic_price
#print axioms row314_live_one_arm_lifts_open_dense
#print axioms forward_mod8_5_open_dense
#print axioms row314_679_mod1024_open_dense

end CollatzConjecture.UniversalAffineMerger
