import Mathlib
import Collatz.Community.Ledger.TriplingMersenneClockCore
import Collatz.Community.Ledger.Mersenne9013LetterSemantics

/-!
# Merge-certified classes are dense on the 9013 cylinder (n-db66fcc9e9)

Family: `E_t = 1238170 + 3188646 t`, `B_t = 144·2^E_t - 134`, `K = 196609`.
Write `Z_t = 2^(E_t - 15)`, so `B_t = 4718592·Z_t - 134`.

* `tower_B`, `tower_U` (and `tower_B_E`, `tower_U_E`): for every `t`,
  `T^[14](B_t) = 3^9·2^(E_t-10) - 17` and `T^[19](9B_t - 1) = 3^11·2^(E_t-15) - 5`
  (`T = shortcutStep`), by explicit parity chains valid for every `Z ≥ 1`.
* `merge_density`: for EVERY `m`, `r` there are `m' ≥ m`, `r' ≡ r [MOD 3^m]` and fixed
  inverse words `w_B = D^{d_B} I^{n_B}`, `w_U = D^{d_U} I^{n_U}` (`Mersenne9013Letters`)
  such that for EVERY `t` with `t % 3^m' = r'`, the rational endpoints of `w_B` at
  `T^[14](B_t)` and of `w_U` at `T^[19](9B_t-1)` are positive naturals `y_B`, `y_U` with
  `T^[|w_B|] y_B = T^[14](B_t)`, `T^[|w_U|] y_U = T^[19](9B_t-1)`, `K·y_B ≤ B_t`, `K·y_U ≤ B_t`.
  No lower bound on `E_t` in terms of the word lengths is needed.

Proof: `2` is a primitive root mod every `3^N` (`exists_two_pow`, 3-adic digit lifting
with `4^(3^k) = 1 + 3^(k+1) u`, `3 ∤ u`), which fixes `d` from the class `t mod 3^m`;
then higher ternary digits of `t` are chosen one at a time (`digit_kill`, using
`(2^3188646)^(3^k) = 1 + 3^(14+k) u`, `3 ∤ u`) until `3^n ∣ 2^d·root + 1` with `n`
large, uniformly on a subclass (`Fv_congr`). The word `D^d I^n` sends the root `R` to
`y = 2^n a - 1` where `3^n a = 2^d R + 1`, and `K·y·3^n ≤ K·2^(n+d)·R ≤ 3^n·B_t`
once `n ≥ 2(d+37)`.

Barrier statement only: a certificate on a thin subclass inside every class, not on any
whole class; it proves no link of the (2;1,4) chain.
-/

namespace CollatzConjecture.Mersenne9013MergeDensity

open Mersenne9013Letters Function

def E (t : ℕ) : ℕ := 1238170 + 3188646 * t
def B (t : ℕ) : ℕ := 144 * 2 ^ E t - 134
def Z (t : ℕ) : ℕ := 2 ^ (1238155 + 3188646 * t)
def K : ℕ := 196609

theorem two_pow_E (t : ℕ) : 2 ^ E t = 2 ^ 15 * Z t := by
  unfold E Z; rw [← pow_add]; congr 1; omega

theorem B_eq (t : ℕ) : B t = 4718592 * Z t - 134 := by
  unfold B; rw [two_pow_E, ← mul_assoc]; norm_num

theorem Z_pos (t : ℕ) : 1 ≤ Z t := Nat.one_le_two_pow

private theorem even_step {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem odd_step {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem tower_B (t : ℕ) : shortcutStep^[14] (B t) = 629856 * Z t - 17 := by
  have hz := Z_pos t
  rw [B_eq]
  generalize Z t = z at hz ⊢
  have s0 : shortcutStep (4718592 * z - 134) = 2359296 * z - 67 := by
    rw [even_step (by omega)]; omega
  have s1 : shortcutStep (2359296 * z - 67) = 3538944 * z - 100 := by
    rw [odd_step (by omega)]; omega
  have s2 : shortcutStep (3538944 * z - 100) = 1769472 * z - 50 := by
    rw [even_step (by omega)]; omega
  have s3 : shortcutStep (1769472 * z - 50) = 884736 * z - 25 := by
    rw [even_step (by omega)]; omega
  have s4 : shortcutStep (884736 * z - 25) = 1327104 * z - 37 := by
    rw [odd_step (by omega)]; omega
  have s5 : shortcutStep (1327104 * z - 37) = 1990656 * z - 55 := by
    rw [odd_step (by omega)]; omega
  have s6 : shortcutStep (1990656 * z - 55) = 2985984 * z - 82 := by
    rw [odd_step (by omega)]; omega
  have s7 : shortcutStep (2985984 * z - 82) = 1492992 * z - 41 := by
    rw [even_step (by omega)]; omega
  have s8 : shortcutStep (1492992 * z - 41) = 2239488 * z - 61 := by
    rw [odd_step (by omega)]; omega
  have s9 : shortcutStep (2239488 * z - 61) = 3359232 * z - 91 := by
    rw [odd_step (by omega)]; omega
  have s10 : shortcutStep (3359232 * z - 91) = 5038848 * z - 136 := by
    rw [odd_step (by omega)]; omega
  have s11 : shortcutStep (5038848 * z - 136) = 2519424 * z - 68 := by
    rw [even_step (by omega)]; omega
  have s12 : shortcutStep (2519424 * z - 68) = 1259712 * z - 34 := by
    rw [even_step (by omega)]; omega
  have s13 : shortcutStep (1259712 * z - 34) = 629856 * z - 17 := by
    rw [even_step (by omega)]; omega
  repeat rw [Function.iterate_succ_apply']
  rw [Function.iterate_zero_apply]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]

theorem tower_U (t : ℕ) : shortcutStep^[19] (9 * B t - 1) = 177147 * Z t - 5 := by
  have hz := Z_pos t
  rw [B_eq, show 9 * (4718592 * Z t - 134) - 1 = 42467328 * Z t - 1207 by omega]
  generalize Z t = z at hz ⊢
  have s0 : shortcutStep (42467328 * z - 1207) = 63700992 * z - 1810 := by
    rw [odd_step (by omega)]; omega
  have s1 : shortcutStep (63700992 * z - 1810) = 31850496 * z - 905 := by
    rw [even_step (by omega)]; omega
  have s2 : shortcutStep (31850496 * z - 905) = 47775744 * z - 1357 := by
    rw [odd_step (by omega)]; omega
  have s3 : shortcutStep (47775744 * z - 1357) = 71663616 * z - 2035 := by
    rw [odd_step (by omega)]; omega
  have s4 : shortcutStep (71663616 * z - 2035) = 107495424 * z - 3052 := by
    rw [odd_step (by omega)]; omega
  have s5 : shortcutStep (107495424 * z - 3052) = 53747712 * z - 1526 := by
    rw [even_step (by omega)]; omega
  have s6 : shortcutStep (53747712 * z - 1526) = 26873856 * z - 763 := by
    rw [even_step (by omega)]; omega
  have s7 : shortcutStep (26873856 * z - 763) = 40310784 * z - 1144 := by
    rw [odd_step (by omega)]; omega
  have s8 : shortcutStep (40310784 * z - 1144) = 20155392 * z - 572 := by
    rw [even_step (by omega)]; omega
  have s9 : shortcutStep (20155392 * z - 572) = 10077696 * z - 286 := by
    rw [even_step (by omega)]; omega
  have s10 : shortcutStep (10077696 * z - 286) = 5038848 * z - 143 := by
    rw [even_step (by omega)]; omega
  have s11 : shortcutStep (5038848 * z - 143) = 7558272 * z - 214 := by
    rw [odd_step (by omega)]; omega
  have s12 : shortcutStep (7558272 * z - 214) = 3779136 * z - 107 := by
    rw [even_step (by omega)]; omega
  have s13 : shortcutStep (3779136 * z - 107) = 5668704 * z - 160 := by
    rw [odd_step (by omega)]; omega
  have s14 : shortcutStep (5668704 * z - 160) = 2834352 * z - 80 := by
    rw [even_step (by omega)]; omega
  have s15 : shortcutStep (2834352 * z - 80) = 1417176 * z - 40 := by
    rw [even_step (by omega)]; omega
  have s16 : shortcutStep (1417176 * z - 40) = 708588 * z - 20 := by
    rw [even_step (by omega)]; omega
  have s17 : shortcutStep (708588 * z - 20) = 354294 * z - 10 := by
    rw [even_step (by omega)]; omega
  have s18 : shortcutStep (354294 * z - 10) = 177147 * z - 5 := by
    rw [even_step (by omega)]; omega
  repeat rw [Function.iterate_succ_apply']
  rw [Function.iterate_zero_apply]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem tower_B_E (t : ℕ) : shortcutStep^[14] (B t) = 3 ^ 9 * 2 ^ (E t - 10) - 17 := by
  rw [tower_B, show E t - 10 = 5 + (1238155 + 3188646 * t) by unfold E; omega, pow_add]
  unfold Z; congr 1 <;> ring

theorem tower_U_E (t : ℕ) : shortcutStep^[19] (9 * B t - 1) = 3 ^ 11 * 2 ^ (E t - 15) - 5 := by
  rw [tower_U, show E t - 15 = 1238155 + 3188646 * t by unfold E; omega]
  unfold Z; congr 1 <;> ring

theorem iterate_double (d x : ℕ) : shortcutStep^[d] (2 ^ d * x) = x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have e : 2 ^ (d + 1) * x = 2 * (2 ^ d * x) := by ring
    rw [iterate_succ_apply, e]
    generalize hy : 2 ^ d * x = y
    rw [even_step (by omega), show 2 * y / 2 = y by omega, ← hy]
    exact ih x

theorem iterate_oddRun (n a : ℕ) (ha : 0 < a) :
    shortcutStep^[n] (2 ^ n * a - 1) = 3 ^ n * a - 1 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hy : 0 < 2 ^ n * a := by positivity
    have e1 : 2 ^ (n + 1) * a = 2 * (2 ^ n * a) := by ring
    have e2 : 2 ^ n * (3 * a) = 3 * (2 ^ n * a) := by ring
    have e3 : 3 ^ (n + 1) * a = 3 ^ n * (3 * a) := by ring
    have hs : shortcutStep (2 ^ (n + 1) * a - 1) = 2 ^ n * (3 * a) - 1 := by
      rw [e1, e2]
      generalize 2 ^ n * a = y at hy ⊢
      rw [odd_step (by omega)]; omega
    rw [iterate_succ_apply, hs, ih (3 * a) (by omega), e3]

theorem endpoint_append' (w w' : List Letter) (c : ℚ) :
    endpoint (w ++ w') c = endpoint w' (endpoint w c) := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih => exact ih _

theorem endpoint_D (d : ℕ) (c : ℚ) :
    endpoint (List.replicate d Letter.D) c = 2 ^ d * c := by
  induction d generalizing c with
  | zero => simp [endpoint]
  | succ d ih =>
    rw [List.replicate_succ]
    change endpoint (List.replicate d Letter.D) (Letter.inv Letter.D c) = _
    rw [ih]; simp only [Letter.inv]; ring

theorem endpoint_I (n : ℕ) (a : ℚ) :
    endpoint (List.replicate n Letter.I) (3 ^ n * a - 1) = 2 ^ n * a - 1 := by
  induction n generalizing a with
  | zero => simp [endpoint]
  | succ n ih =>
    rw [List.replicate_succ]
    change endpoint (List.replicate n Letter.I) (Letter.inv Letter.I (3 ^ (n + 1) * a - 1)) = _
    have h : Letter.inv Letter.I (3 ^ (n + 1) * a - 1) = 3 ^ n * (2 * a) - 1 := by
      simp only [Letter.inv]
      rw [div_eq_iff (by norm_num)]
      ring
    rw [h, ih]; ring

/-- The certificate of one arm: from `3^n ∣ 2^d R + 1`, the word `D^d I^n` sends `R`
to a positive natural `y` with `T^[d+n] y = R` and `y·3^n ≤ 2^(n+d) R`. -/
theorem cert (R d n : ℕ) (hn : 1 ≤ n) (h : (3:ℤ) ^ n ∣ 2 ^ d * (R : ℤ) + 1) :
    ∃ y : ℕ, 0 < y ∧
      endpoint (List.replicate d Letter.D ++ List.replicate n Letter.I) (R : ℚ) = y ∧
      shortcutStep^[(List.replicate d Letter.D ++ List.replicate n Letter.I).length] y = R ∧
      y * 3 ^ n ≤ 2 ^ (n + d) * R := by
  have h' : 3 ^ n ∣ 2 ^ d * R + 1 := by exact_mod_cast h
  obtain ⟨a, ha⟩ := h'
  have hpos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · simp at ha
    · exact h0
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hPa : 2 ≤ 2 ^ n * a := le_trans h2n (Nat.le_mul_of_pos_right _ hpos)
  refine ⟨2 ^ n * a - 1, by omega, ?_, ?_, ?_⟩
  · rw [endpoint_append', endpoint_D]
    have hq : (2:ℚ) ^ d * (R : ℚ) = 3 ^ n * (a : ℚ) - 1 := by
      have := congrArg (fun x : ℕ => (x : ℚ)) ha
      push_cast at this
      linarith
    rw [hq, endpoint_I, Nat.cast_sub (by omega)]
    push_cast <;> ring
  · rw [List.length_append, List.length_replicate, List.length_replicate, iterate_add_apply,
      iterate_oddRun n a hpos, show 3 ^ n * a - 1 = 2 ^ d * R by rw [← ha, Nat.add_sub_cancel],
      iterate_double]
  · have e1 : (2 ^ n * a - 1) * 3 ^ n + 3 ^ n = 2 ^ n * a * 3 ^ n := by
      have h1 : 2 ^ n * a - 1 + 1 = 2 ^ n * a := by omega
      calc (2 ^ n * a - 1) * 3 ^ n + 3 ^ n = (2 ^ n * a - 1 + 1) * 3 ^ n :=
            (Nat.add_one_mul _ _).symm
        _ = 2 ^ n * a * 3 ^ n := by rw [h1]
    have key : (2 ^ n * a - 1) * 3 ^ n + 3 ^ n = 2 ^ n * (2 ^ d * R) + 2 ^ n := by
      rw [e1, show 2 ^ n * a * 3 ^ n = 2 ^ n * (3 ^ n * a) by ring, ← ha]
      ring
    have hle : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
    rw [show 2 ^ (n + d) * R = 2 ^ n * (2 ^ d * R) by rw [pow_add]; ring]
    generalize (2 ^ n * a - 1) * 3 ^ n = Y at key ⊢
    generalize 2 ^ n * (2 ^ d * R) = W at key ⊢
    generalize 3 ^ n = Q at key hle
    generalize 2 ^ n = P at key hle
    omega

theorem cube_step (b : ℕ) (u : ℤ) (hu : ¬ (3:ℤ) ∣ u) :
    ∃ u' : ℤ, ¬ (3:ℤ) ∣ u' ∧ (1 + 3 ^ (b + 1) * u) ^ 3 = 1 + 3 ^ (b + 1 + 1) * u' := by
  refine ⟨u + 3 ^ (b + 1) * u ^ 2 + 3 ^ (2 * b + 1) * u ^ 3, ?_, by ring⟩
  intro h
  apply hu
  have h2 : (3:ℤ) ∣ 3 ^ (b + 1) * u ^ 2 + 3 ^ (2 * b + 1) * u ^ 3 :=
    ⟨3 ^ b * u ^ 2 + 3 ^ (2 * b) * u ^ 3, by ring⟩
  have e : u = (u + 3 ^ (b + 1) * u ^ 2 + 3 ^ (2 * b + 1) * u ^ 3) -
      (3 ^ (b + 1) * u ^ 2 + 3 ^ (2 * b + 1) * u ^ 3) := by ring
  rw [e]
  exact dvd_sub h h2

theorem four_pow (k : ℕ) : ∃ u : ℤ, ¬ (3:ℤ) ∣ u ∧ (4:ℤ) ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  induction k with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨u', hu', h'⟩ := cube_step k u hu
    refine ⟨u', hu', ?_⟩
    have e1 : (4:ℤ) ^ (3 ^ (k + 1)) = ((4:ℤ) ^ (3 ^ k)) ^ 3 := by
      rw [show (3:ℕ) ^ (k + 1) = 3 ^ k * 3 from pow_succ 3 k, pow_mul]
    rw [e1, h, h']

theorem Y_base : ∃ u : ℤ, ¬ (3:ℤ) ∣ u ∧ (2:ℤ) ^ 3188646 = 1 + 3 ^ 14 * u := by
  have h1 := Mersenne9013Constants.pow_period
  have h2 := Mersenne9013Constants.val_exact
  have cast : (2:ℤ) ^ 3188646 = (((2:ℕ) ^ 3188646 : ℕ) : ℤ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [cast]
  generalize (2:ℕ) ^ 3188646 = Y at h1 h2 ⊢
  norm_num at h1 h2
  refine ⟨((Y / 4782969 : ℕ) : ℤ), ?_, ?_⟩
  · intro h
    have h' : 3 ∣ Y / 4782969 := by exact_mod_cast h
    omega
  · have e : Y = 1 + 4782969 * (Y / 4782969) := by omega
    conv_lhs => rw [e]
    push_cast <;> ring

theorem Y_pow (k : ℕ) :
    ∃ u : ℤ, ¬ (3:ℤ) ∣ u ∧ ((2:ℤ) ^ 3188646) ^ (3 ^ k) = 1 + 3 ^ (14 + k) * u := by
  induction k with
  | zero =>
    obtain ⟨u, hu, h⟩ := Y_base
    exact ⟨u, hu, by simp only [pow_zero, pow_one, Nat.add_zero]; exact h⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    rw [show 14 + k = 13 + k + 1 by omega] at h
    obtain ⟨u', hu', h'⟩ := cube_step (13 + k) u hu
    refine ⟨u', hu', ?_⟩
    have e1 : ((2:ℤ) ^ 3188646) ^ (3 ^ (k + 1)) = (((2:ℤ) ^ 3188646) ^ (3 ^ k)) ^ 3 := by
      rw [show (3:ℕ) ^ (k + 1) = 3 ^ k * 3 from pow_succ 3 k, pow_mul]
    rw [e1, h, h', show 13 + k + 1 + 1 = 14 + (k + 1) by omega]

/-- One ternary digit can always be killed by one of three corrections. -/
theorem digit_kill (F V u c : ℤ) (e a : ℕ) (ha : 1 ≤ a) (hF : F = 3 ^ (e + a) * c)
    (hV : ¬ (3:ℤ) ∣ V) (hu : ¬ (3:ℤ) ∣ u) :
    ∃ i : ℕ, i < 3 ∧ (3:ℤ) ^ (e + a + 1) ∣ F + 3 ^ e * V * ((1 + 3 ^ a * u) ^ i - 1) := by
  have hP : ¬ (3:ℤ) ∣ V * u := fun h => by
    rcases Int.prime_three.dvd_mul.mp h with h | h
    · exact hV h
    · exact hu h
  have hQ : (3:ℤ) ∣ 3 ^ a * V * u ^ 2 := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    exact ⟨3 ^ b * V * u ^ 2, by ring⟩
  have key : ∀ (i : ℕ) (X : ℤ), F + 3 ^ e * V * ((1 + 3 ^ a * u) ^ i - 1) = 3 ^ (e + a) * X →
      (3:ℤ) ∣ X → (3:ℤ) ^ (e + a + 1) ∣ F + 3 ^ e * V * ((1 + 3 ^ a * u) ^ i - 1) := by
    intro i X h hX
    rw [h, pow_succ]
    exact mul_dvd_mul_left _ hX
  have h0 : F + 3 ^ e * V * ((1 + 3 ^ a * u) ^ 0 - 1) = 3 ^ (e + a) * c := by rw [hF]; ring
  have h1 : F + 3 ^ e * V * ((1 + 3 ^ a * u) ^ 1 - 1) = 3 ^ (e + a) * (c + V * u) := by
    rw [hF]; ring
  have h2 : F + 3 ^ e * V * ((1 + 3 ^ a * u) ^ 2 - 1) =
      3 ^ (e + a) * (c + 2 * (V * u) + 3 ^ a * V * u ^ 2) := by
    rw [hF]; ring
  generalize V * u = P at hP h1 h2
  generalize 3 ^ a * V * u ^ 2 = Q at hQ h2
  have hc : (3:ℤ) ∣ c ∨ (3:ℤ) ∣ c + P ∨ (3:ℤ) ∣ c + 2 * P + Q := by
    obtain ⟨q, rfl⟩ := hQ
    have hp3 : P % 3 = 1 ∨ P % 3 = 2 := by omega
    have hc3 : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hp3 with hp | hp <;> rcases hc3 with hc' | hc' | hc' <;> omega
  rcases hc with h | h | h
  · exact ⟨0, by norm_num, key 0 _ h0 h⟩
  · exact ⟨1, by norm_num, key 1 _ h1 h⟩
  · exact ⟨2, by norm_num, key 2 _ h2 h⟩

/-- `2` is a primitive root modulo every power of `3`. -/
theorem exists_two_pow (N : ℕ) (R : ℤ) (hR : ¬ (3:ℤ) ∣ R) :
    ∃ d : ℕ, (3:ℤ) ^ N ∣ 2 ^ d * R + 1 := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨d, c, hc⟩ := ih
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : R % 3 = 1 ∨ R % 3 = 2 := by omega
      rcases this with h | h
      · exact ⟨1, by norm_num; omega⟩
      · exact ⟨0, by norm_num; omega⟩
    · obtain ⟨u, hu, hG⟩ := four_pow (N - 1)
      rw [Nat.sub_add_cancel hN] at hG
      have hV : ¬ (3:ℤ) ∣ 2 ^ d * R := by
        intro h
        rcases Int.prime_three.dvd_mul.mp h with h | h
        · have := Int.prime_three.dvd_of_dvd_pow h
          norm_num at this
        · exact hR h
      obtain ⟨i, -, hi⟩ := digit_kill (2 ^ d * R + 1) (2 ^ d * R) u c 0 N hN
        (by rw [hc, Nat.zero_add]) hV hu
      refine ⟨d + 2 * 3 ^ (N - 1) * i, ?_⟩
      have e : (2:ℤ) ^ (d + 2 * 3 ^ (N - 1) * i) * R + 1 =
          2 ^ d * R + 1 + 3 ^ 0 * (2 ^ d * R) * ((1 + 3 ^ N * u) ^ i - 1) := by
        rw [pow_add, pow_mul, pow_mul, show ((2:ℤ) ^ 2) = 4 by norm_num, hG]
        ring
      have e2 : 0 + N + 1 = N + 1 := by omega
      rw [e2] at hi
      rw [e]
      exact hi

theorem Z_shift (s M q : ℕ) :
    ((Z (s + 3 ^ M * q) : ℕ) : ℤ) = (Z s : ℤ) * (((2:ℤ) ^ 3188646) ^ (3 ^ M)) ^ q := by
  unfold Z
  push_cast
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- `F(t) = 2^d (3^j A' Z_t - β) + 1`. -/
def Fv (j : ℕ) (A' β : ℤ) (d t : ℕ) : ℤ := 2 ^ d * (3 ^ j * A' * (Z t : ℤ) - β) + 1

theorem Fv_shift (j : ℕ) (A' β : ℤ) (d s M q : ℕ) :
    (3:ℤ) ^ (j + 14 + M) ∣ Fv j A' β d (s + 3 ^ M * q) - Fv j A' β d s := by
  obtain ⟨u, -, hG⟩ := Y_pow M
  have h1 : Fv j A' β d (s + 3 ^ M * q) - Fv j A' β d s =
      3 ^ j * (2 ^ d * A' * (Z s : ℤ)) * ((((2:ℤ) ^ 3188646) ^ (3 ^ M)) ^ q - 1) := by
    unfold Fv; rw [Z_shift]; ring
  have h2 : (3:ℤ) ^ (14 + M) ∣ (((2:ℤ) ^ 3188646) ^ (3 ^ M)) ^ q - 1 := by
    have hd : (3:ℤ) ^ (14 + M) ∣ ((2:ℤ) ^ 3188646) ^ (3 ^ M) - 1 := by
      rw [hG, add_sub_cancel_left]; exact dvd_mul_right _ _
    have := sub_dvd_pow_sub_pow (((2:ℤ) ^ 3188646) ^ (3 ^ M)) 1 q
    rw [one_pow] at this
    exact hd.trans this
  rw [h1, show j + 14 + M = j + (14 + M) by ring, pow_add]
  exact mul_dvd_mul (dvd_mul_right _ _) h2

theorem Fv_congr (j : ℕ) (A' β : ℤ) (d M t s : ℕ) (h : t % 3 ^ M = s % 3 ^ M) :
    (3:ℤ) ^ (j + 14 + M) ∣ Fv j A' β d t - Fv j A' β d s := by
  have ht := Fv_shift j A' β d (t % 3 ^ M) M (t / 3 ^ M)
  have hs := Fv_shift j A' β d (s % 3 ^ M) M (s / 3 ^ M)
  rw [Nat.mod_add_div] at ht hs
  rw [h] at ht
  have := dvd_sub ht hs
  rwa [sub_sub_sub_cancel_right] at this

/-- One arm: the exponent `d` depends only on `t mod 3^m`; for every `L` a subclass
mod `3^(m+L)` has `3^(j+14+m+L) ∣ 2^d (3^j A' Z_t - β) + 1`. -/
theorem arm (j : ℕ) (hj : 1 ≤ j) (A' β : ℤ) (hA : ¬ (3:ℤ) ∣ A') (hβ : ¬ (3:ℤ) ∣ β)
    (m r : ℕ) :
    ∃ d : ℕ, ∀ L : ℕ, ∃ r' : ℕ, r' % 3 ^ m = r % 3 ^ m ∧
      ∀ t, t % 3 ^ (m + L) = r' % 3 ^ (m + L) →
        (3:ℤ) ^ (j + 14 + (m + L)) ∣ Fv j A' β d t := by
  have hZ3 : ∀ t, ¬ (3:ℤ) ∣ (Z t : ℤ) := by
    intro t h
    unfold Z at h
    push_cast at h
    have := Int.prime_three.dvd_of_dvd_pow h
    norm_num at this
  have hR : ¬ (3:ℤ) ∣ 3 ^ j * A' * (Z r : ℤ) - β := by
    intro h
    apply hβ
    have h2 : (3:ℤ) ∣ 3 ^ j * A' * (Z r : ℤ) := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact ⟨3 ^ i * A' * (Z r : ℤ), by ring⟩
    have := dvd_sub h2 h
    rwa [sub_sub_cancel] at this
  obtain ⟨d, hd⟩ := exists_two_pow (j + 14 + m) _ hR
  refine ⟨d, fun L => ?_⟩
  have claim : ∃ r' : ℕ, r' % 3 ^ m = r % 3 ^ m ∧
      (3:ℤ) ^ (j + 14 + (m + L)) ∣ Fv j A' β d r' := by
    induction L with
    | zero =>
      refine ⟨r, rfl, ?_⟩
      show (3:ℤ) ^ (j + 14 + (m + 0)) ∣ 2 ^ d * (3 ^ j * A' * (Z r : ℤ) - β) + 1
      rw [Nat.add_zero]
      exact hd
    | succ L ih =>
      obtain ⟨r', hr', c, hc⟩ := ih
      obtain ⟨u, hu, hG⟩ := Y_pow (m + L)
      have hV : ¬ (3:ℤ) ∣ 2 ^ d * A' * (Z r' : ℤ) := by
        intro h
        rcases Int.prime_three.dvd_mul.mp h with h | h
        · rcases Int.prime_three.dvd_mul.mp h with h | h
          · have := Int.prime_three.dvd_of_dvd_pow h
            norm_num at this
          · exact hA h
        · exact hZ3 r' h
      obtain ⟨i, -, hi⟩ := digit_kill (Fv j A' β d r') (2 ^ d * A' * (Z r' : ℤ)) u c j
        (14 + (m + L)) (by omega)
        (by rw [hc, show j + 14 + (m + L) = j + (14 + (m + L)) by omega]) hV hu
      refine ⟨r' + 3 ^ (m + L) * i, ?_, ?_⟩
      · rw [show 3 ^ (m + L) * i = 3 ^ m * (3 ^ L * i) by ring, Nat.add_mul_mod_self_left]
        exact hr'
      · have e : Fv j A' β d (r' + 3 ^ (m + L) * i) = Fv j A' β d r' +
            3 ^ j * (2 ^ d * A' * (Z r' : ℤ)) * ((1 + 3 ^ (14 + (m + L)) * u) ^ i - 1) := by
          unfold Fv; rw [Z_shift, hG]; ring
        rw [e, show j + 14 + (m + (L + 1)) = j + (14 + (m + L)) + 1 by omega]
        exact hi
  obtain ⟨r', hr', hdiv⟩ := claim
  refine ⟨r', hr', fun t ht => ?_⟩
  have h := Fv_congr j A' β d (m + L) t r' ht
  have := dvd_add h hdiv
  rwa [sub_add_cancel] at this

theorem growth (n : ℕ) : 2 ^ n * 2 ^ (n / 2) ≤ 3 ^ n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k / 2 = k by omega, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) k
  · rw [show (2 * k + 1) / 2 = k by omega, pow_succ, pow_succ, pow_mul, pow_mul]
    have h := Nat.pow_le_pow_left (show 2 ^ 2 * 2 ≤ 3 ^ 2 by norm_num) k
    rw [mul_pow] at h
    rw [show (2 ^ 2) ^ k * 2 * 2 ^ k = 2 * ((2 ^ 2) ^ k * 2 ^ k) by ring]
    generalize (2 ^ 2) ^ k * 2 ^ k = X at h ⊢
    generalize ((3:ℕ) ^ 2) ^ k = Y at h ⊢
    omega

theorem slope (C d n : ℕ) (hC : C ≤ 2 ^ 37) (hn : 2 * (d + 37) ≤ n) :
    C * 2 ^ (n + d) ≤ 3 ^ n := by
  have h1 := growth n
  have h2 : 2 ^ (d + 37) ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc C * 2 ^ (n + d) ≤ 2 ^ 37 * 2 ^ (n + d) := Nat.mul_le_mul_right _ hC
    _ = 2 ^ n * 2 ^ (d + 37) := by ring
    _ ≤ 2 ^ n * 2 ^ (n / 2) := Nat.mul_le_mul_left _ h2
    _ ≤ 3 ^ n := h1

theorem arm_bound (A β R Zt Bt y d n : ℕ) (hR : R + β = A * Zt) (hKA : K * A ≤ 2 ^ 37)
    (hn : 2 * (d + 37) ≤ n) (hZB : Zt ≤ Bt) (hy : y * 3 ^ n ≤ 2 ^ (n + d) * R) :
    K * y ≤ Bt := by
  have hs := slope (K * A) d n hKA hn
  have h3 : 0 < 3 ^ n := by positivity
  have hRle : R ≤ A * Zt := by omega
  have main : K * y * 3 ^ n ≤ Bt * 3 ^ n := by
    calc K * y * 3 ^ n = K * (y * 3 ^ n) := by ring
      _ ≤ K * (2 ^ (n + d) * R) := Nat.mul_le_mul_left _ hy
      _ ≤ K * (2 ^ (n + d) * (A * Zt)) := by gcongr
      _ = (K * A * 2 ^ (n + d)) * Zt := by ring
      _ ≤ 3 ^ n * Zt := Nat.mul_le_mul_right _ hs
      _ ≤ 3 ^ n * Bt := Nat.mul_le_mul_left _ hZB
      _ = Bt * 3 ^ n := by ring
  exact Nat.le_of_mul_le_mul_right main h3

/-- **Density of merge-certified classes on the 9013 cylinder.** Inside every class
`t ≡ r mod 3^m` there is a subclass `t ≡ r' mod 3^m'` and two fixed inverse words, one per
arm, whose endpoints at the roots `T^[14](B_t)` and `T^[19](9B_t - 1)` are positive naturals
merging into the roots with `K·y ≤ B_t`, for every `t` of the subclass. -/
theorem merge_density (m r : ℕ) :
    ∃ m' r' : ℕ, m ≤ m' ∧ r' ≡ r [MOD 3 ^ m] ∧ ∃ wB wU : List Letter,
      ∀ t, t % 3 ^ m' = r' →
        ∃ yB yU : ℕ, 0 < yB ∧ 0 < yU ∧
          endpoint wB ((shortcutStep^[14] (B t) : ℕ) : ℚ) = yB ∧
          endpoint wU ((shortcutStep^[19] (9 * B t - 1) : ℕ) : ℚ) = yU ∧
          shortcutStep^[wB.length] yB = shortcutStep^[14] (B t) ∧
          shortcutStep^[wU.length] yU = shortcutStep^[19] (9 * B t - 1) ∧
          K * yB ≤ B t ∧ K * yU ≤ B t := by
  obtain ⟨dB, hB⟩ := arm 9 (by norm_num) 32 17 (by norm_num) (by norm_num) m r
  obtain ⟨r1, hr1, hB'⟩ := hB (2 * (dB + 37))
  obtain ⟨dU, hU⟩ := arm 11 (by norm_num) 1 5 (by norm_num) (by norm_num)
    (m + 2 * (dB + 37)) r1
  obtain ⟨r2, hr2, hU'⟩ := hU (2 * (dU + 37))
  have hdvd0 : 3 ^ m ∣ 3 ^ (m + 2 * (dB + 37)) := pow_dvd_pow 3 (by omega)
  have hdvd1 : 3 ^ (m + 2 * (dB + 37)) ∣ 3 ^ (m + 2 * (dB + 37) + 2 * (dU + 37)) :=
    pow_dvd_pow 3 (by omega)
  refine ⟨m + 2 * (dB + 37) + 2 * (dU + 37), r2 % 3 ^ (m + 2 * (dB + 37) + 2 * (dU + 37)),
    by omega, ?_,
    List.replicate dB Letter.D ++ List.replicate (9 + 14 + (m + 2 * (dB + 37))) Letter.I,
    List.replicate dU Letter.D ++
      List.replicate (11 + 14 + (m + 2 * (dB + 37) + 2 * (dU + 37))) Letter.I,
    fun t ht => ?_⟩
  · unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (hdvd0.trans hdvd1), ← Nat.mod_mod_of_dvd r2 hdvd0, hr2,
      Nat.mod_mod_of_dvd r1 hdvd0, hr1]
  · have htB : t % 3 ^ (m + 2 * (dB + 37)) = r1 % 3 ^ (m + 2 * (dB + 37)) := by
      rw [← Nat.mod_mod_of_dvd t hdvd1, ht, Nat.mod_mod_of_dvd _ hdvd1, hr2]
    have hdB := hB' t htB
    have hdU := hU' t ht
    have hz := Z_pos t
    have castB : ((shortcutStep^[14] (B t) : ℕ) : ℤ) = 3 ^ 9 * 32 * (Z t : ℤ) - 17 := by
      rw [tower_B, Nat.cast_sub (by omega)]; push_cast <;> ring
    have castU : ((shortcutStep^[19] (9 * B t - 1) : ℕ) : ℤ) = 3 ^ 11 * 1 * (Z t : ℤ) - 5 := by
      rw [tower_U, Nat.cast_sub (by omega)]; push_cast <;> ring
    obtain ⟨yB, pB, eB, fB, bB⟩ := cert (shortcutStep^[14] (B t)) dB
      (9 + 14 + (m + 2 * (dB + 37))) (by omega) (by rw [castB]; exact hdB)
    obtain ⟨yU, pU, eU, fU, bU⟩ := cert (shortcutStep^[19] (9 * B t - 1)) dU
      (11 + 14 + (m + 2 * (dB + 37) + 2 * (dU + 37))) (by omega) (by rw [castU]; exact hdU)
    refine ⟨yB, yU, pB, pU, eB, eU, fB, fU, ?_, ?_⟩
    · exact arm_bound 629856 17 _ (Z t) (B t) yB dB _ (by rw [tower_B]; omega)
        (by unfold K; norm_num) (by omega) (by rw [B_eq]; omega) bB
    · exact arm_bound 177147 5 _ (Z t) (B t) yU dU _ (by rw [tower_U]; omega)
        (by unfold K; norm_num) (by omega) (by rw [B_eq]; omega) bU

#print axioms tower_B_E
#print axioms tower_U_E
#print axioms exists_two_pow
#print axioms merge_density

end CollatzConjecture.Mersenne9013MergeDensity
