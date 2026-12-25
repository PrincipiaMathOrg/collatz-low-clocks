import Mathlib

/-! # Bad digits and bad runs for pair steps

`T x = if x odd then (3x+1)/2 else x/2`; a pair step is `T ∘ T`. Residue `3 mod 4` is the bad
digit: there `4 (T (T x) + 1) = 9 (x + 1)`, so `v2(x+1)` drops by two and the run of bad pair
steps from `x` has length `⌊v2(x+1)/2⌋` (`bad_run`). On every other residue `4 T(T x) ≤ 3x + 2`.
An odd-slope affine arm `a + u d` hits the bad digit for exactly one `d mod 4`
(`one_bad_digit`), so two arms leave at least two good digits (`two_good_digits`).
Source: n-165a01e968. -/

namespace CollatzConjecture.PairStepBadDigits

/-- The shortcut map. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

theorem tt0 (x : ℕ) (h : x % 4 = 0) : 4 * T (T x) = x := by unfold T; split_ifs <;> omega
theorem tt1 (x : ℕ) (h : x % 4 = 1) : 4 * T (T x) = 3 * x + 1 := by unfold T; split_ifs <;> omega
theorem tt2 (x : ℕ) (h : x % 4 = 2) : 4 * T (T x) = 3 * x + 2 := by unfold T; split_ifs <;> omega
theorem tt3 (x : ℕ) (h : x % 4 = 3) : 4 * T (T x) = 9 * x + 5 := by unfold T; split_ifs <;> omega

/-- A pair step never shrinks below a quarter. -/
theorem tt_ge (x : ℕ) : x ≤ 4 * T (T x) := by unfold T; split_ifs <;> omega

theorem bad_iff (x : ℕ) : x % 4 = 3 ↔ 4 ∣ x + 1 := by omega

/-- On the bad digit: `4 (T(T x) + 1) = 9 (x + 1)`. -/
theorem bad_step (x : ℕ) (h : x % 4 = 3) : 4 * (T (T x) + 1) = 9 * (x + 1) := by
  have := tt3 x h; omega

/-- On the bad digit the dyadic part of `x + 1` drops by exactly `2^2` (odd part times 9). -/
theorem bad_v2 (x v m : ℕ) (h : x + 1 = 2 ^ (v + 2) * m) : T (T x) + 1 = 2 ^ v * (9 * m) := by
  have hx : x % 4 = 3 := by
    have h1 : x + 1 = 4 * (2 ^ v * m) := by rw [h, pow_add]; ring
    generalize 2 ^ v * m = q at h1
    omega
  have e := bad_step x hx
  rw [h] at e
  have h2 : 4 * (T (T x) + 1) = 4 * (2 ^ v * (9 * m)) := by rw [e, pow_add]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

/-- Bad run: if `4^k ∣ x + 1` then `k` pair steps give `4^k (T^[2k] x + 1) = 9^k (x + 1)`. -/
theorem bad_run (k x : ℕ) (h : 4 ^ k ∣ x + 1) : 4 ^ k * (T^[2 * k] x + 1) = 9 ^ k * (x + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 4 ^ k ∣ x + 1 := (pow_dvd_pow 4 (Nat.le_succ k)).trans h
    have e := ih hk
    obtain ⟨m, hm⟩ := h
    set y := T^[2 * k] x with hy
    have hy4 : y % 4 = 3 := by
      have h1 : 4 ^ k * (y + 1) = 4 ^ k * (4 * (9 ^ k * m)) := by
        rw [e, hm, pow_succ]; ring
      have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h1
      generalize 9 ^ k * m = q at h2
      omega
    have it : T^[2 * (k + 1)] x = T (T y) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply]; rfl
    rw [it, pow_succ, pow_succ]
    calc 4 ^ k * 4 * (T (T y) + 1) = 4 ^ k * (4 * (T (T y) + 1)) := by ring
      _ = 4 ^ k * (9 * (y + 1)) := by rw [bad_step y hy4]
      _ = 9 * (4 ^ k * (y + 1)) := by ring
      _ = 9 ^ k * 9 * (x + 1) := by rw [e]; ring

/-- An odd-slope affine arm `a + u d` is bad (`≡ 3 mod 4`) for exactly one digit `d < 4`. -/
theorem one_bad_digit (a u : ℕ) (hu : u % 2 = 1) :
    ∃ d, d < 4 ∧ (a + u * d) % 4 = 3 ∧ ∀ e, e < 4 → (a + u * e) % 4 = 3 → e = d := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hu4 with h2 | h2 <;>
  first
    | exact ⟨0, by omega, by omega, fun e he h => by interval_cases e <;> omega⟩
    | exact ⟨1, by omega, by omega, fun e he h => by interval_cases e <;> omega⟩
    | exact ⟨2, by omega, by omega, fun e he h => by interval_cases e <;> omega⟩
    | exact ⟨3, by omega, by omega, fun e he h => by interval_cases e <;> omega⟩

/-- Two odd-slope arms leave at least two digits good for both. -/
theorem two_good_digits (a u b w : ℕ) (hu : u % 2 = 1) (hw : w % 2 = 1) :
    ∃ d1 d2, d1 < 4 ∧ d2 < 4 ∧ d1 ≠ d2 ∧
      (a + u * d1) % 4 ≠ 3 ∧ (b + w * d1) % 4 ≠ 3 ∧
      (a + u * d2) % 4 ≠ 3 ∧ (b + w * d2) % 4 ≠ 3 := by
  obtain ⟨da, hda, -, ua⟩ := one_bad_digit a u hu
  obtain ⟨db, hdb, -, ub⟩ := one_bad_digit b w hw
  have ga : ∀ e, e < 4 → e ≠ da → (a + u * e) % 4 ≠ 3 := fun e he hne h => hne (ua e he h)
  have gb : ∀ e, e < 4 → e ≠ db → (b + w * e) % 4 ≠ 3 := fun e he hne h => hne (ub e he h)
  interval_cases da <;> interval_cases db <;>
  first
    | exact ⟨0, 1, by omega, by omega, by omega, ga 0 (by omega) (by omega),
        gb 0 (by omega) (by omega), ga 1 (by omega) (by omega), gb 1 (by omega) (by omega)⟩
    | exact ⟨0, 2, by omega, by omega, by omega, ga 0 (by omega) (by omega),
        gb 0 (by omega) (by omega), ga 2 (by omega) (by omega), gb 2 (by omega) (by omega)⟩
    | exact ⟨0, 3, by omega, by omega, by omega, ga 0 (by omega) (by omega),
        gb 0 (by omega) (by omega), ga 3 (by omega) (by omega), gb 3 (by omega) (by omega)⟩
    | exact ⟨1, 2, by omega, by omega, by omega, ga 1 (by omega) (by omega),
        gb 1 (by omega) (by omega), ga 2 (by omega) (by omega), gb 2 (by omega) (by omega)⟩
    | exact ⟨1, 3, by omega, by omega, by omega, ga 1 (by omega) (by omega),
        gb 1 (by omega) (by omega), ga 3 (by omega) (by omega), gb 3 (by omega) (by omega)⟩
    | exact ⟨2, 3, by omega, by omega, by omega, ga 2 (by omega) (by omega),
        gb 2 (by omega) (by omega), ga 3 (by omega) (by omega), gb 3 (by omega) (by omega)⟩

#print axioms bad_run
#print axioms two_good_digits

end CollatzConjecture.PairStepBadDigits
