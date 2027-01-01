import Collatz.Ledger.MixedResiduesMore

/-!
# Zero and one even step in a shortcut parity word (struct-pade reduction, critic-261 item 1)

With the core shortcut map `shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2`, the
parity word of `m` over `t` steps is `j ↦ shortcutStep^[j] m % 2` for `j < t`.

* `allOdd_iff`: the first `a` letters are all `1` iff `2 ^ a ∣ m + 1`, and then
  `iterate_of_allOdd`: `m + 1 = 2 ^ a * u` gives `T^[a] m + 1 = 3 ^ a * u`.
* `no_zero_even`: for `K ≥ 2` and `m ≤ 2 ^ (K + 1)`, the word of length `2K` is not `1^{2K}`.
* `oneZero_iff` / `oneZero_word_iff`: the word of length `a + 1 + b` is `1^a 0 1^b` iff
  `m + 1 = 2 ^ a * u` with `u` odd and `2 ^ (b + 1) ∣ 3 ^ a * u + 1`
  (so `2 ^ (t - a) ∣ 3 ^ a u + 1`); `oneZero_identity` gives the exact orbit values.
* `small_exceptions`: for `1 ≤ K ≤ 6`, the only `m ∈ (2^K, 2^{K+1}]` with at most one zero
  in the first `2K` letters are `m = 3` (K = 1), `7` (K = 2) and `27` (K = 4).

The analytic (Padé) part of the struct-pade theorem is not formalised here.
-/

namespace CollatzConjecture.OneZeroDictionary

open Function

theorem step_of_odd {n : ℕ} (h : n % 2 = 1) : 2 * (shortcutStep n + 1) = 3 * (n + 1) := by
  have he : ¬ Even n := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, he, ite_false]
  omega

theorem step_of_even {n : ℕ} (h : n % 2 = 0) : 2 * shortcutStep n = n := by
  have he : Even n := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, he, ite_true]
  omega

theorem dvd_iff_two_mul (b z : ℕ) : 2 ^ b ∣ z ↔ 2 ^ (b + 1) ∣ 2 * z := by
  rw [pow_succ, mul_comm (2 ^ b) 2]
  exact (Nat.mul_dvd_mul_iff_left (by norm_num)).symm

/-- (a) The first `a` letters of the parity word are all odd iff `m ≡ -1 (mod 2 ^ a)`. -/
theorem allOdd_iff (a m : ℕ) :
    (∀ j < a, shortcutStep^[j] m % 2 = 1) ↔ 2 ^ a ∣ m + 1 := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    have hcop : Nat.Coprime (2 ^ (a + 1)) 3 := Nat.Coprime.pow_left _ (by norm_num)
    constructor
    · intro h
      have h0 : m % 2 = 1 := h 0 (by omega)
      have h' : ∀ j < a, shortcutStep^[j] (shortcutStep m) % 2 = 1 := fun j hj => by
        have := h (j + 1) (by omega)
        rwa [iterate_succ_apply] at this
      have hd := (dvd_iff_two_mul a _).1 ((ih _).1 h')
      rw [step_of_odd h0] at hd
      exact hcop.dvd_of_dvd_mul_left hd
    · intro h
      have h2 : 2 ∣ m + 1 := (pow_dvd_pow 2 (by omega : 1 ≤ a + 1)).trans (by simpa using h)
      have h0 : m % 2 = 1 := by omega
      have hT : 2 ^ a ∣ shortcutStep m + 1 := by
        rw [dvd_iff_two_mul, step_of_odd h0]
        exact h.mul_left 3
      intro j hj
      rcases j with _ | j
      · simpa using h0
      · rw [iterate_succ_apply]
        exact (ih _).2 hT j (by omega)

/-- The all-odd prefix: `m + 1 = 2 ^ a * u` gives `T^[a] m + 1 = 3 ^ a * u`,
i.e. `T^[a] m = 3 ^ a (m + 1) / 2 ^ a - 1`. -/
theorem iterate_of_allOdd (a : ℕ) : ∀ m u : ℕ, m + 1 = 2 ^ a * u →
    shortcutStep^[a] m + 1 = 3 ^ a * u := by
  induction a with
  | zero => intro m u h; simpa using h
  | succ a ih =>
    intro m u h
    generalize hw : 2 ^ a * u = w
    have hm : m + 1 = 2 * w := by rw [h, ← hw, pow_succ]; ring
    have hs := step_of_odd (n := m) (by omega)
    have hT : shortcutStep m + 1 = 2 ^ a * (3 * u) := by
      have : shortcutStep m + 1 = 3 * w := by omega
      rw [this, ← hw]; ring
    rw [iterate_succ_apply, ih _ _ hT, pow_succ]; ring

theorem iterate_sub_of_allOdd {a m u : ℕ} (h : m + 1 = 2 ^ a * u) :
    shortcutStep^[a] m = 3 ^ a * u - 1 := by
  have := iterate_of_allOdd a m u h
  omega

/-- (a) Zero even steps among the first `t` force `2 ^ t ∣ m + 1`, hence `2 ^ t ≤ m + 1`. -/
theorem pow_le_of_allOdd {t m : ℕ} (h : ∀ j < t, shortcutStep^[j] m % 2 = 1) :
    2 ^ t ∣ m + 1 ∧ 2 ^ t ≤ m + 1 := by
  have hd := (allOdd_iff t m).1 h
  exact ⟨hd, Nat.le_of_dvd (by omega) hd⟩

/-- (a) For `K ≥ 2` and `m ≤ 2 ^ (K + 1)` the word of length `2K` has an even letter. -/
theorem no_zero_even {K m : ℕ} (hK : 2 ≤ K) (hm : m ≤ 2 ^ (K + 1)) :
    ¬ ∀ j < 2 * K, shortcutStep^[j] m % 2 = 1 := by
  intro h
  have hle := (pow_le_of_allOdd h).2
  have h1 : 2 ^ (K + 2) ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [pow_succ]; ring
  have h3 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
  omega

theorem three_pow_mul_mod_two (a u : ℕ) : 3 ^ a * u % 2 = u % 2 := by
  have h3 : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod]

/-- (b) The one-zero dictionary: the parity word of `m` over `a + 1 + b` steps is
`1^a 0 1^b` iff `m + 1 = 2 ^ a * u`, `u` odd, and `2 ^ (b + 1) ∣ 3 ^ a * u + 1`. -/
theorem oneZero_iff (m a b : ℕ) :
    ((∀ j < a, shortcutStep^[j] m % 2 = 1) ∧ shortcutStep^[a] m % 2 = 0 ∧
        (∀ i < b, shortcutStep^[a + 1 + i] m % 2 = 1)) ↔
      ∃ u, m + 1 = 2 ^ a * u ∧ u % 2 = 1 ∧ 2 ^ (b + 1) ∣ 3 ^ a * u + 1 := by
  have hsuf : (∀ i < b, shortcutStep^[a + 1 + i] m % 2 = 1) ↔
      2 ^ b ∣ shortcutStep^[a + 1] m + 1 := by
    rw [← allOdd_iff]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rw [show a + 1 + i = i + (a + 1) by omega, iterate_add_apply]
  rw [hsuf, allOdd_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, hev, hd⟩
    have hy := iterate_of_allOdd a m u hu
    have hs := step_of_even hev
    rw [iterate_succ_apply'] at hd
    refine ⟨u, hu, ?_, ?_⟩
    · rw [← three_pow_mul_mod_two a u]; omega
    · rw [dvd_iff_two_mul] at hd
      have : 2 * (shortcutStep (shortcutStep^[a] m) + 1) = 3 ^ a * u + 1 := by omega
      rwa [this] at hd
  · rintro ⟨u, hu, hodd, hd⟩
    have hy := iterate_of_allOdd a m u hu
    have hp := three_pow_mul_mod_two a u
    have hev : shortcutStep^[a] m % 2 = 0 := by omega
    have hs := step_of_even hev
    refine ⟨⟨u, hu⟩, hev, ?_⟩
    rw [iterate_succ_apply', dvd_iff_two_mul]
    have : 2 * (shortcutStep (shortcutStep^[a] m) + 1) = 3 ^ a * u + 1 := by omega
    rwa [this]

/-- (b) Word form: letters `j < a + 1 + b` equal `if j = a then 0 else 1`. -/
theorem oneZero_word_iff (m a b : ℕ) :
    (∀ j < a + 1 + b, shortcutStep^[j] m % 2 = if j = a then 0 else 1) ↔
      ∃ u, m + 1 = 2 ^ a * u ∧ u % 2 = 1 ∧ 2 ^ (b + 1) ∣ 3 ^ a * u + 1 := by
  rw [← oneZero_iff]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_, fun i hi => ?_⟩
    · simpa [show j ≠ a by omega] using h j (by omega)
    · simpa using h a (by omega)
    · simpa [show a + 1 + i ≠ a by omega] using h (a + 1 + i) (by omega)
  · rintro ⟨h1, h2, h3⟩ j hj
    rcases lt_trichotomy j a with hlt | rfl | hgt
    · simpa [show j ≠ a by omega] using h1 j hlt
    · simpa using h2
    · obtain ⟨i, rfl⟩ : ∃ i, j = a + 1 + i := ⟨j - (a + 1), by omega⟩
      simpa [show a + 1 + i ≠ a by omega] using h3 i (by omega)

/-- (b) Same, with `t = a + 1 + b` and the modulus `2 ^ (t - a)`. -/
theorem oneZero_word_iff' (m a t : ℕ) (hat : a < t) :
    (∀ j < t, shortcutStep^[j] m % 2 = if j = a then 0 else 1) ↔
      ∃ u, m + 1 = 2 ^ a * u ∧ u % 2 = 1 ∧ 2 ^ (t - a) ∣ 3 ^ a * u + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, t = a + 1 + b := ⟨t - (a + 1), by omega⟩
  rw [oneZero_word_iff, show a + 1 + b - a = b + 1 by omega]

/-- (b) The exact orbit along `1^a 0 1^b`: with `m + 1 = 2 ^ a * u`, `u` odd and
`2 ^ (b + 1) ∣ 3 ^ a * u + 1`,
`T^[a] m = 3^a u - 1`, `2 (T^[a+1] m + 1) = 3^a u + 1`, and
`2 ^ (b + 1) (T^[a+1+b] m + 1) = 3 ^ b (3 ^ a u + 1)`. -/
theorem oneZero_identity {m a b u : ℕ} (hu : m + 1 = 2 ^ a * u) (hodd : u % 2 = 1)
    (hd : 2 ^ (b + 1) ∣ 3 ^ a * u + 1) :
    shortcutStep^[a] m = 3 ^ a * u - 1 ∧
      2 * (shortcutStep^[a + 1] m + 1) = 3 ^ a * u + 1 ∧
      2 ^ (b + 1) * (shortcutStep^[a + 1 + b] m + 1) = 3 ^ b * (3 ^ a * u + 1) := by
  have hy := iterate_of_allOdd a m u hu
  have hp := three_pow_mul_mod_two a u
  have hev : shortcutStep^[a] m % 2 = 0 := by omega
  have hs := step_of_even hev
  have h2 : 2 * (shortcutStep^[a + 1] m + 1) = 3 ^ a * u + 1 := by
    rw [iterate_succ_apply']; omega
  refine ⟨by omega, h2, ?_⟩
  obtain ⟨v, hv⟩ := hd
  have hz : shortcutStep^[a + 1] m + 1 = 2 ^ b * v := by
    rw [hv, pow_succ] at h2
    have : 2 * (shortcutStep^[a + 1] m + 1) = 2 * (2 ^ b * v) := by rw [h2]; ring
    omega
  have hb := iterate_of_allOdd b _ v hz
  rw [show a + 1 + b = b + (a + 1) by omega, iterate_add_apply, hb, hv]
  ring

/-- Number of even letters among the first `t`. -/
def zeroCount (m t : ℕ) : ℕ := (List.range t).countP fun j => shortcutStep^[j] m % 2 = 0

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- (c) Finite exceptions: for `1 ≤ K ≤ 6`, the `m ∈ (2^K, 2^{K+1}]` with at most one even
letter among the first `2K` are exactly `3` (K = 1, word `11`), `7` (K = 2, word `1110`)
and `27` (K = 4, word `11011111`). -/
theorem small_exceptions :
    ∀ K < 7, 1 ≤ K → ∀ m < 2 ^ (K + 1) + 1, 2 ^ K < m →
      (zeroCount m (2 * K) ≤ 1 ↔ (K = 1 ∧ m = 3) ∨ (K = 2 ∧ m = 7) ∨ (K = 4 ∧ m = 27)) := by
  decide +kernel

end CollatzConjecture.OneZeroDictionary
