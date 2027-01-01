import Mathlib

/-!
# Odd successors on a ninefold interval preserve the dyadic order

Rossi, part 34 §1 (n-bbcd8f9aa0). Let `O` be a set of odd naturals inside `[a, 9a]`, closed under an
odd successor `f` (`3z+1 = 2^e f z` with `f z ∈ O`) that is injective on `O` (for example the
union of the odd states of some cycles). Then `G(2^t x) = 2^t (3x+1)` is strictly increasing
on `{2^t x : x ∈ O}`: `2^t x < 2^s y → 2^t (3x+1) < 2^s (3y+1)`.
-/

namespace CollatzConjecture.NinefoldOrder

theorem odd_part_unique {a b u w : ℕ} (hu : u % 2 = 1) (hw : w % 2 = 1)
    (h : 2 ^ a * u = 2 ^ b * w) : u = w := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show a + c + 1 = a + (c + 1) by ring, pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) a) h
    rw [pow_succ] at h2
    have : u % 2 = 0 := by rw [h2]; simp [Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm]
    omega
  · exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show b + c + 1 = b + (c + 1) by ring, pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) b) h
    rw [pow_succ] at h2
    have : w % 2 = 0 := by rw [← h2]; simp [Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm]
    omega

/-- **The dyadic order is preserved** (Rossi part 34, §1). -/
theorem order_mono {O : Set ℕ} {a : ℕ} {f : ℕ → ℕ}
    (hO : ∀ z ∈ O, z % 2 = 1 ∧ a ≤ z ∧ z ≤ 9 * a)
    (hf : ∀ z ∈ O, f z ∈ O ∧ ∃ e, 3 * z + 1 = 2 ^ e * f z)
    (hinj : ∀ z ∈ O, ∀ w ∈ O, f z = f w → z = w)
    {x y : ℕ} (hx : x ∈ O) (hy : y ∈ O) {t s : ℕ} (hlt : 2 ^ t * x < 2 ^ s * y) :
    2 ^ t * (3 * x + 1) < 2 ^ s * (3 * y + 1) := by
  obtain ⟨hxo, hxa, hx9⟩ := hO x hx
  obtain ⟨hyo, hya, hy9⟩ := hO y hy
  rcases le_or_gt t s with hts | hts
  · have hp : 2 ^ t ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hts
    nlinarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hts
  -- t = s + r + 1; reduce to `2^(r+1) x < y`
  have key : 2 ^ (r + 1) * x < y := by
    have : 2 ^ s * (2 ^ (r + 1) * x) < 2 ^ s * y := by
      rw [show s + r + 1 = s + (r + 1) by ring, pow_add] at hlt; linarith [hlt]
    exact Nat.lt_of_mul_lt_mul_left this
  suffices h : 2 ^ (r + 1) * (3 * x + 1) < 3 * y + 1 by
    rw [show s + r + 1 = s + (r + 1) by ring, pow_add, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  have apos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; omega
    · exact h0
  -- write y = 2^(r+1) x + h with h odd
  obtain ⟨h, hh⟩ := Nat.exists_eq_add_of_lt key
  set P := 2 ^ (r + 1) with hP
  have hPeven : P % 2 = 0 := by rw [hP, pow_succ]; simp
  have hhodd : h % 2 = 0 := by
    have : (P * x + h + 1) % 2 = 1 := by rw [← hh]; exact hyo
    have h2 : (P * x) % 2 = 0 := by rw [Nat.mul_mod, hPeven]; simp
    omega
  -- y = P x + (h+1), h+1 odd
  rcases Nat.lt_or_ge r 3 with hr | hr
  · interval_cases r
    · -- P = 2
      have h2 : P = 2 := by rw [hP]; norm_num
      rw [h2] at hh ⊢; omega
    · -- P = 4: equality case y = 4x+1 excluded by injectivity
      have h2 : P = 4 := by rw [hP]; norm_num
      rw [h2] at hh ⊢
      by_contra hcon
      have hy' : y = 4 * x + 1 := by omega
      obtain ⟨hfx, ex, hex⟩ := hf x hx
      obtain ⟨hfy, ey, hey⟩ := hf y hy
      have hfxo := (hO _ hfx).1
      have hfyo := (hO _ hfy).1
      have : f y = f x := by
        apply odd_part_unique hfyo hfxo (a := ey) (b := ex + 2)
        have e4 : 2 ^ (ex + 2) * f x = 4 * (3 * x + 1) := by
          rw [pow_add, mul_comm (2 ^ ex), mul_assoc, ← hex]; norm_num
        rw [← hey, e4, hy']; ring
      have := hinj y hy x hx this
      omega
    · -- P = 8: only y = 8x+1 can fail, excluded by closure
      have h2 : P = 8 := by rw [hP]; norm_num
      rw [h2] at hh ⊢
      by_contra hcon
      have hy' : y = 8 * x + 1 := by omega
      obtain ⟨hfy, ey, hey⟩ := hf y hy
      have hfyo := (hO _ hfy).1
      have h1 : f y = 6 * x + 1 := by
        apply odd_part_unique hfyo (by omega) (a := ey) (b := 2)
        rw [← hey, hy']; ring
      obtain ⟨hffy, e2, he2⟩ := hf (f y) hfy
      have hffyo := (hO _ hffy).1
      have h2 : f (f y) = 9 * x + 2 := by
        apply odd_part_unique hffyo (by omega) (a := e2) (b := 1)
        rw [← he2, h1]; ring
      have := (hO _ hffy).2.2
      omega
  · -- P ≥ 16: y > 16 x ≥ 16 a > 9 a
    exfalso
    have h16 : 16 ≤ P := by
      rw [hP]
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith

end CollatzConjecture.NinefoldOrder
