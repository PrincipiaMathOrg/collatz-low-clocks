import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Int.GCD
import Mathlib.Logic.Function.Iterate

/-!
# Bounded-clock merge minima

`merge_ge`: if `N ≥ 1`, `N ≡ -1 (mod 2^(i+1))`, `N ≡ 1 (mod 3^j)` and `T^[j] z = T^[i] N` for the
shortcut map `T`, then `N ≤ z`. This is the mechanism of the S43 obstruction in
PrincipiaMathOrg/collatz-approach-rating `docs/lean/s43.md` ("variable clocks are essential",
extending P049 p. 2): follow the inverse word of `z` applied to the affine function
`X ↦ (3/2)^i (X+1) - 1`; its value at `-1` stays `≤ -1`, its value at `1` stays `≥ 1` (integral
from step `i` on), so its slope is `≥ 1`.

`no_smaller_middle_merge` applies it to the S46 auxiliary target `6w+1` (n-63d00b87dc).
-/

namespace CollatzConjecture.MergeMinimum

/-- Shortcut map on `ℤ`. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : ℤ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T; rw [if_pos h]; omega

theorem T_odd {n : ℤ} (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

/-- Along an all-odd stretch: `2^i (T^[i] N + 1) = 3^i (N + 1)`. -/
theorem iter_allOdd : ∀ (i : ℕ) (N : ℤ), (2 : ℤ) ^ (i + 1) ∣ N + 1 →
    (2 : ℤ) ^ i * (T^[i] N + 1) = 3 ^ i * (N + 1)
  | 0, N, _ => by simp
  | i + 1, N, h => by
      have hodd : N % 2 = 1 := by
        have : (2 : ℤ) ∣ N + 1 := dvd_trans (dvd_pow_self 2 (by omega)) h
        omega
      have hT := T_odd hodd
      have h' : (2 : ℤ) ^ (i + 1) ∣ T N + 1 := by
        obtain ⟨c, hc⟩ := h
        refine ⟨3 * c, ?_⟩
        have e : (2:ℤ) * (T N + 1) = 2 * (2 ^ (i + 1) * (3 * c)) := by
          rw [pow_succ] at hc; linear_combination hT + 3 * hc
        linarith
      have ih := iter_allOdd i (T N) h'
      rw [Function.iterate_succ_apply]
      have e2 : (2:ℤ) * (T N + 1) = 3 * (N + 1) := by linear_combination hT
      calc (2:ℤ) ^ (i + 1) * (T^[i] (T N) + 1) = 2 * (2 ^ i * (T^[i] (T N) + 1)) := by ring
        _ = 2 * (3 ^ i * (T N + 1)) := by rw [ih]
        _ = 3 ^ i * (2 * (T N + 1)) := by ring
        _ = 3 ^ (i + 1) * (N + 1) := by rw [e2]; ring

theorem int_slope (N : ℤ) (i k r j : ℕ) (hik : i ≤ k) (hr : r ≤ j) (h3 : (3 : ℤ) ^ j ∣ N - 1) :
    ∃ m : ℤ, (m : ℚ) = (3 : ℚ) ^ i * 2 ^ k / (2 ^ i * 3 ^ r) * ((N : ℚ) - 1) := by
  obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow 3 hr) h3
  refine ⟨3 ^ i * 2 ^ (k - i) * q, ?_⟩
  have hq' : ((N : ℚ) - 1) = 3 ^ r * q := by exact_mod_cast hq
  have h2 : (2 : ℚ) ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [hq', h2]; push_cast; field_simp

/-- The backward invariant along a path of length `k` into `T^[i] N`. -/
theorem invariant (N : ℤ) (i j : ℕ) (h2 : (2 : ℤ) ^ (i + 1) ∣ N + 1) (h3 : (3 : ℤ) ^ j ∣ N - 1) :
    ∀ k, k ≤ j → ∀ x : ℤ, T^[k] x = T^[i] N →
      ∃ (B s : ℚ) (r : ℕ), r ≤ k ∧ s = (3 : ℚ) ^ i * 2 ^ k / (2 ^ i * 3 ^ r) ∧
        (x : ℚ) = B + s * ((N : ℚ) - 1) ∧ B - 2 * s ≤ -1 ∧
        (k ≤ i → 2 * (3 / 2 : ℚ) ^ (i - k) - 1 ≤ B) ∧ (i ≤ k → 1 ≤ B)
  | 0, _, x, hx => by
      simp only [Function.iterate_zero, id] at hx
      have e := iter_allOdd i N h2
      rw [← hx] at e
      have e' : (2 : ℚ) ^ i * ((x : ℚ) + 1) = 3 ^ i * ((N : ℚ) + 1) := by exact_mod_cast e
      have hp : (0 : ℚ) < 2 ^ i := by positivity
      refine ⟨2 * (3 / 2 : ℚ) ^ i - 1, (3 : ℚ) ^ i * 2 ^ 0 / (2 ^ i * 3 ^ 0), 0, le_refl _, rfl, ?_, ?_, ?_, ?_⟩
      · rw [div_pow]; field_simp; linear_combination e'
      · rw [div_pow]; field_simp; linarith
      · intro _; simp
      · intro hi
        have : i = 0 := by omega
        subst this; norm_num
  | k + 1, hk, x, hx => by
      rw [Function.iterate_succ_apply] at hx
      obtain ⟨B, s, r, hr, hs, hxB, hneg, hlow, hhigh⟩ := invariant N i j h2 h3 k (by omega) (T x) hx
      have hcast : ∀ y : ℤ, ∃ m : ℤ, (m : ℚ) = (y : ℚ) := fun y => ⟨y, rfl⟩
      rcases Int.emod_two_eq_zero_or_one x with he | ho
      · -- even step: x = 2 * T x
        have ex := T_even he
        have ex' : (x : ℚ) = 2 * (T x : ℚ) := by exact_mod_cast ex.symm
        refine ⟨2 * B, 2 * s, r, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs, pow_succ]; ring
        · rw [ex', hxB]; ring
        · linarith
        · intro hki
          have hl := hlow (by omega)
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, pow_succ] at hl
          have : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ (i - (k + 1)) := one_le_pow₀ (by norm_num)
          nlinarith
        · intro hik
          rcases Nat.lt_or_ge k i with hlt | hge
          · have hl := hlow (by omega)
            have e : i - k = 1 := by omega
            rw [e] at hl; norm_num at hl; linarith
          · linarith [hhigh hge]
      · -- odd step: 3 x + 1 = 2 * T x
        have ex := T_odd ho
        have ex' : (x : ℚ) = (2 * (T x : ℚ) - 1) / 3 := by
          have : (2 : ℚ) * (T x : ℚ) = 3 * x + 1 := by exact_mod_cast ex
          linarith
        refine ⟨(2 * B - 1) / 3, 2 * s / 3, r + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs, pow_succ, pow_succ]; field_simp
        · rw [ex', hxB]; ring
        · linarith
        · intro hki
          have hl := hlow (by omega)
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, pow_succ] at hl
          linarith
        · intro hik
          -- integrality of the new B
          obtain ⟨m, hm⟩ := int_slope N i (k + 1) (r + 1) j hik (by omega) h3
          have hB' : ((x - m : ℤ) : ℚ) = (2 * B - 1) / 3 := by
            push_cast; rw [hm, ex', hxB, hs, pow_succ, pow_succ]; field_simp; ring
          rcases Nat.lt_or_ge k i with hlt | hge
          · have hl := hlow (by omega)
            have e : i - k = 1 := by omega
            rw [e] at hl; norm_num at hl; linarith
          · have h1 := hhigh hge
            have hpos : (0 : ℚ) < ((x - m : ℤ) : ℚ) := by rw [hB']; linarith
            have hpos' : 0 < x - m := by exact_mod_cast hpos
            have : (1 : ℚ) ≤ ((x - m : ℤ) : ℚ) := by exact_mod_cast hpos'
            linarith

/-- **Bounded-clock merge minimum.** If `N ≥ 1`, `N ≡ -1 (mod 2^(i+1))`, `N ≡ 1 (mod 3^j)` and
`T^[j] z = T^[i] N`, then `N ≤ z`: nothing smaller meets the orbit of `N` within these clocks. -/
theorem merge_ge (N z : ℤ) (i j : ℕ) (hN : 1 ≤ N) (h2 : (2 : ℤ) ^ (i + 1) ∣ N + 1)
    (h3 : (3 : ℤ) ^ j ∣ N - 1) (hm : T^[j] z = T^[i] N) : N ≤ z := by
  obtain ⟨B, s, r, -, -, hz, hneg, hlow, hhigh⟩ := invariant N i j h2 h3 j le_rfl z hm
  have hB : 1 ≤ B := by
    rcases le_total j i with h | h
    · have := hlow h
      have : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ (i - j) := one_le_pow₀ (by norm_num)
      linarith
    · exact hhigh h
  have hs : 1 ≤ s := by linarith
  have hN' : (0 : ℚ) ≤ (N : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    linarith
  have : (N : ℚ) ≤ (z : ℚ) := by rw [hz]; nlinarith
  exact_mod_cast this


/-- S46 auxiliary target (n-63d00b87dc): on the class `2^K ∣ 6w+2`, `3^K ∣ 6w`, no `6r+1` with
`r < w` meets the orbit of `6w+1` within clocks `a ≤ K`, `b < K`. -/
theorem no_smaller_middle_merge (w r : ℤ) (K a b : ℕ) (hw : 0 ≤ w)
    (h2 : (2 : ℤ) ^ K ∣ 6 * w + 2) (h3 : (3 : ℤ) ^ K ∣ 6 * w) (ha : a ≤ K) (hb : b + 1 ≤ K)
    (hm : T^[a] (6 * r + 1) = T^[b] (6 * w + 1)) : w ≤ r := by
  have h2' : (2 : ℤ) ^ (b + 1) ∣ 6 * w + 1 + 1 := by
    have := dvd_trans (pow_dvd_pow 2 hb) h2; simpa [add_assoc] using this
  have h3' : (3 : ℤ) ^ a ∣ 6 * w + 1 - 1 := by
    have := dvd_trans (pow_dvd_pow 3 ha) h3; simpa using this
  have := merge_ge (6 * w + 1) (6 * r + 1) b a (by omega) h2' h3' hm
  omega

end CollatzConjecture.MergeMinimum
