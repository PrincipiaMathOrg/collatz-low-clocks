import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity
import Collatz.Community.Ledger.UnequalClockUpperArm

/-!
# The third reduced start `N₂ = v/4 - 1` of the halving family (n-4ee0ace044 §2)

With `v = 2^h w`, `E = h+2`, `X = 3^E w - 1`, the start `N₂ = 2^(h-2) w - 1` takes `h-2` odd
steps to `Z = 3^(h-2) w - 1 = (X-80)/81`. If `2^r ∣ X` with `r ≥ 11`, then from `Z`:
* `T^[11] Z = X/2^11 + 1` (the forced rational trace `-80/81, …, 1/3, 1` of the note);
* afterwards the constant alternates `1, 2`: for `11 + 2k ≤ r`,
  `T^[11+2k] Z = 3^k · X/2^(11+2k) + 1`, and for `12 + 2k ≤ r`,
  `T^[12+2k] Z = 3^(k+1) · X/2^(12+2k) + 2`.
This is the exact trajectory `T^i Z = 3^(⌊i/2⌋-5) X/2^i + c_i` with `c_i ∈ {1, 2}` used in
the survival estimate of §2. `shift` is the general fact
`T^[j] (z + 2^j t) = T^[j] z + 3^(oc z j) t`.
-/

namespace CollatzConjecture.UnequalClockLowerTrace

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm

theorem shift (j : ℕ) : ∀ z t : ℕ, T^[j] (z + 2 ^ j * t) = T^[j] z + 3 ^ oc z j * t := by
  induction j with
  | zero => intro z t; simp [oc]
  | succ j ih =>
    intro z t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hz : z % 2 = 0
    · have e1 : oc z (j + 1) = oc (T z) j := by simp [oc, hz]
      have hT : T (z + 2 ^ (j + 1) * t) = T z + 2 ^ j * t := by
        have : 2 ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
        rw [this]; unfold T; split_ifs <;> omega
      rw [hT, ih, e1]
    · have e1 : oc z (j + 1) = oc (T z) j + 1 := by simp [oc, hz]
      have hT : T (z + 2 ^ (j + 1) * t) = T z + 2 ^ j * (3 * t) := by
        have h1 : 2 ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
        have h2 : 2 ^ j * (3 * t) = 3 * (2 ^ j * t) := by ring
        rw [h1, h2]; unfold T; split_ifs <;> omega
      rw [hT, ih, e1, pow_succ]; ring

theorem base_trace : T^[11] 176 = 8 ∧ oc 176 11 = 4 := by
  constructor <;> rfl

theorem eleven_affine (t : ℕ) : T^[11] (176 + 2048 * t) = 8 + 81 * t := by
  have h := shift 11 176 t
  rw [show (2 : ℕ) ^ 11 = 2048 by norm_num] at h
  rw [h, base_trace.1, base_trace.2]; norm_num

/-- **First eleven steps.** If `2^11 ∣ X` and `X ≡ 80 (mod 81)` then
`T^[11] ((X-80)/81) = X/2^11 + 1`. -/
theorem eleven {X : ℕ} (h2 : X % 2048 = 0) (h3 : X % 81 = 80) :
    T^[11] ((X - 80) / 81) = X / 2048 + 1 := by
  have hX : X = 14336 + 165888 * (X / 165888) := by omega
  have hZ : (X - 80) / 81 = 176 + 2048 * (X / 165888) := by omega
  have hY : X / 2048 + 1 = 8 + 81 * (X / 165888) := by omega
  rw [hZ, hY, eleven_affine]

theorem two_step (u : ℕ) : T^[2] (4 * u + 1) = 3 * u + 1 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_zero_apply]
  have h1 : T (4 * u + 1) = 6 * u + 2 := by unfold T; split_ifs <;> omega
  have h2 : T (6 * u + 2) = 3 * u + 1 := by unfold T; split_ifs <;> omega
  rw [h1, h2]

theorem even_run (k : ℕ) : ∀ u, T^[2 * k] (4 ^ k * u + 1) = 3 ^ k * u + 1 := by
  induction k with
  | zero => intro u; simp
  | succ k ih =>
    intro u
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply,
      show 4 ^ (k + 1) * u = 4 * (4 ^ k * u) by ring, two_step,
      show 3 * (4 ^ k * u) = 4 ^ k * (3 * u) by ring, ih]
    ring

theorem one_step (s : ℕ) : T (2 * s + 1) = 3 * s + 2 := by
  unfold T; split_ifs <;> omega

/-- **The alternating trace, even offsets.** -/
theorem trace_even {X r k : ℕ} (hd : 2 ^ r ∣ X) (h3 : X % 81 = 80) (hk : 11 + 2 * k ≤ r) :
    T^[11 + 2 * k] ((X - 80) / 81) = 3 ^ k * (X / 2 ^ (11 + 2 * k)) + 1 := by
  obtain ⟨q, rfl⟩ := hd
  have hsplit : 2 ^ r = 2 ^ (11 + 2 * k) * 2 ^ (r - (11 + 2 * k)) := by
    rw [← pow_add]; congr 1; omega
  have hY : 2 ^ r * q / 2 ^ (11 + 2 * k) = 2 ^ (r - (11 + 2 * k)) * q := by
    rw [hsplit, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  have h2 : 2 ^ r * q % 2048 = 0 := by
    have : 2048 ∣ 2 ^ r * q := by
      rw [show (2048 : ℕ) = 2 ^ 11 by norm_num]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    omega
  have h11 : 2 ^ r * q / 2048 = 4 ^ k * (2 ^ (r - (11 + 2 * k)) * q) := by
    have e : 2 ^ r = 2048 * (4 ^ k * 2 ^ (r - (11 + 2 * k))) := by
      rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, show (4 : ℕ) ^ k = 2 ^ (2 * k) by
        rw [pow_mul]; norm_num, ← pow_add, ← pow_add]; congr 1; omega
    rw [e, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), mul_assoc]
  rw [show T^[11 + 2 * k] ((2 ^ r * q - 80) / 81) = T^[2 * k] (T^[11] ((2 ^ r * q - 80) / 81)) by
      rw [← Function.iterate_add_apply, Nat.add_comm (2 * k) 11],
    eleven h2 h3, h11, even_run, hY]

/-- **The alternating trace, odd offsets.** -/
theorem trace_odd {X r k : ℕ} (hd : 2 ^ r ∣ X) (h3 : X % 81 = 80) (hk : 12 + 2 * k ≤ r) :
    T^[12 + 2 * k] ((X - 80) / 81) = 3 ^ (k + 1) * (X / 2 ^ (12 + 2 * k)) + 2 := by
  have he := trace_even hd h3 (k := k) (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨q, rfl⟩ := hd
  have hA : 2 ^ (12 + 2 * k + m) * q / 2 ^ (11 + 2 * k) = 2 * (2 ^ m * q) :=
    Nat.div_eq_of_eq_mul_left (by positivity) (by
      rw [show 12 + 2 * k + m = (11 + 2 * k) + 1 + m by ring, pow_add, pow_add]; ring)
  have hB : 2 ^ (12 + 2 * k + m) * q / 2 ^ (12 + 2 * k) = 2 ^ m * q :=
    Nat.div_eq_of_eq_mul_left (by positivity) (by rw [pow_add]; ring)
  rw [hA] at he
  rw [hB]
  generalize 2 ^ (12 + 2 * k + m) * q = X at he ⊢
  rw [show 12 + 2 * k = (11 + 2 * k) + 1 by ring, Function.iterate_succ_apply', he,
    show 3 ^ k * (2 * (2 ^ m * q)) = 2 * (3 ^ k * (2 ^ m * q)) by ring, one_step]
  ring

/-- **From `N₂`.** `T^[h-2] (2^(h-2) w - 1) = 3^(h-2) w - 1 = (X - 80)/81`, `X = 3^(h+2) w - 1`. -/
theorem from_N2 {h w : ℕ} (hw : 0 < w) (hh : 2 ≤ h) :
    T^[h - 2] (2 ^ (h - 2) * w - 1) = (3 ^ (h + 2) * w - 1 - 80) / 81 := by
  rw [odd_chain (h - 2) w hw]
  have e : 3 ^ (h + 2) = 81 * 3 ^ (h - 2) := by
    rw [show h + 2 = 4 + (h - 2) by omega, pow_add]; norm_num
  have hp : 1 ≤ 3 ^ (h - 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [e, mul_assoc]
  omega

theorem X_mod {h w : ℕ} (hw : 0 < w) (hh : 2 ≤ h) : (3 ^ (h + 2) * w - 1) % 81 = 80 := by
  have e : 3 ^ (h + 2) = 81 * 3 ^ (h - 2) := by
    rw [show h + 2 = 4 + (h - 2) by omega, pow_add]; norm_num
  have hp : 1 ≤ 3 ^ (h - 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [e, mul_assoc]
  omega

end CollatzConjecture.UnequalClockLowerTrace
