import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Cell-15 steering chart `R_d`

Steering half of n-68269237ea (part lean-38ce2d5661a4), on the landed
`CollatzConjecture.shortcutStep`. Companion of `Cell15Anchor`.

* `rd_iterate`: if `2^(d+1) x ≡ 1 (mod 3)` then `R_d = (2^(d+1) x - 1)/3` satisfies
  `shortcutStep^[d+1] R_d = x`; `rd_dvd_iff` (`3 ∣ 2^(d+1)x - 1 ↔ 2^(d+1)x % 3 = 1`);
  `rd_bound` (`3 R_d ≤ 16 x` for `d ≤ 3`) and `two_pow_le_sixteen_iff` (`2^(d+1) ≤ 16 ↔ d ≤ 3`).
* `steerD`: the mod-9 table `x ≡ 1,2,4,5,7,8 ↦ d = 1,0,1,2,3,0`; `steer_spec`: for `3 ∤ x`,
  `3 steerR x + 1 = 2^(steerD x+1) x`, `steerR x` is a unit mod 3, `steerD x ≤ 3`, and
  `shortcutStep^[steerD x + 1] (steerR x) = x`.
* `steer_affine`: on `Z0 + Z1 s` with `3 ∤ Z0`, `9 ∣ Z1`, the clock `steerD` is constant and
  `steerR (Z0 + Z1 s) = steerR Z0 + S s` with `S = 2^(d+1) (Z1/3)`, `3 ∣ S`;
  if `Z1 = 3^(e+1) w`, `3 ∤ w`, then `S = 3^e (2^(d+1) w)` with `3 ∤ 2^(d+1) w`
  (the slope loses exactly one factor 3).
* `steer_iterate`: after `m` steerings of `Z0 + 3^(m+1) w s` there are `k` and a unit `C`
  with `m ≤ k ≤ 4m`, `3^m C ≤ 2^k Z0` (so `C ≤ (16/3)^m Z0`, `steer_iterate_bound`) and
  `shortcutStep^[k] (C + 3·2^k w s) = Z0 + 3^(m+1) w s` for every `s`.
-/

namespace CollatzConjecture.Cell15Steer

/-! ### Halving and the general `R_d` identity -/

theorem halve_mul (d x : ℕ) : shortcutStep^[d] (2 ^ d * x) = x := by
  induction d with
  | zero => simp
  | succ k ih =>
    show shortcutStep^[k] (shortcutStep (2 ^ (k + 1) * x)) = x
    have e : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by ring
    have he : Even (2 ^ (k + 1) * x) := by
      rw [Nat.even_iff, e]; omega
    have hs : shortcutStep (2 ^ (k + 1) * x) = 2 ^ k * x := by
      show (if Even (2 ^ (k + 1) * x) then 2 ^ (k + 1) * x / 2
        else (3 * (2 ^ (k + 1) * x) + 1) / 2) = 2 ^ k * x
      rw [if_pos he, e]
      omega
    rw [hs]
    exact ih

/-- If `3R + 1 = 2^(d+1) x` then `shortcutStep^[d+1] R = x`. -/
theorem iter_of_eq (R x d : ℕ) (h : 3 * R + 1 = 2 ^ (d + 1) * x) :
    shortcutStep^[d + 1] R = x := by
  have e : 2 ^ (d + 1) * x = 2 * (2 ^ d * x) := by ring
  have hodd : ¬ Even R := by
    rw [Nat.even_iff]
    omega
  show shortcutStep^[d] (shortcutStep R) = x
  have hs : shortcutStep R = 2 ^ d * x := by
    show (if Even R then R / 2 else (3 * R + 1) / 2) = 2 ^ d * x
    rw [if_neg hodd]
    omega
  rw [hs]
  exact halve_mul d x

theorem rd_dvd_iff (d x : ℕ) (hx : 0 < x) :
    3 ∣ 2 ^ (d + 1) * x - 1 ↔ 2 ^ (d + 1) * x % 3 = 1 := by
  have hp : 0 < 2 ^ (d + 1) * x := by positivity
  generalize 2 ^ (d + 1) * x = P at hp ⊢
  omega

/-- `R_d = (2^(d+1) x - 1)/3` returns to `x` after `d+1` shortcut steps. -/
theorem rd_iterate (d x : ℕ) (h : 2 ^ (d + 1) * x % 3 = 1) :
    shortcutStep^[d + 1] ((2 ^ (d + 1) * x - 1) / 3) = x := by
  apply iter_of_eq
  generalize 2 ^ (d + 1) * x = P at h ⊢
  omega

theorem two_pow_le_sixteen_iff (d : ℕ) : 2 ^ (d + 1) ≤ 16 ↔ d ≤ 3 := by
  constructor
  · intro h
    by_contra hd
    push_neg at hd
    have h32 : (32 : ℕ) ≤ 2 ^ (d + 1) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 5 ≤ d + 1 by omega))
    omega
  · intro hd
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (show d + 1 ≤ 4 by omega)) (by norm_num)

/-- Size bound `R_d ≤ (16/3) x` for `d ≤ 3`. -/
theorem rd_bound (d x : ℕ) (hd : d ≤ 3) : 3 * ((2 ^ (d + 1) * x - 1) / 3) ≤ 16 * x := by
  have h16 := (two_pow_le_sixteen_iff d).mpr hd
  have hm : 2 ^ (d + 1) * x ≤ 16 * x := Nat.mul_le_mul h16 le_rfl
  generalize 2 ^ (d + 1) * x = P at hm ⊢
  omega

/-! ### The mod-9 steering table -/

/-- `x ≡ 1,2,4,5,7,8 (mod 9) ↦ d = 1,0,1,2,3,0`. -/
def steerD (x : ℕ) : ℕ :=
  if x % 9 = 1 then 1 else if x % 9 = 4 then 1 else if x % 9 = 5 then 2
  else if x % 9 = 7 then 3 else 0

/-- `R = (2^(steerD x + 1) x - 1)/3`. -/
def steerR (x : ℕ) : ℕ := (2 ^ (steerD x + 1) * x - 1) / 3

theorem steerD_mod (x y : ℕ) (h : x % 9 = y % 9) : steerD x = steerD y := by
  unfold steerD
  rw [h]

theorem steerD_le (x : ℕ) : steerD x ≤ 3 := by
  unfold steerD
  split_ifs <;> norm_num

/-- The multiplier `2^(steerD x + 1)` on each unit class mod 9. -/
theorem steer_mul (x : ℕ) (hx : x % 3 ≠ 0) :
    (x % 9 = 1 ∧ 2 ^ (steerD x + 1) = 4) ∨ (x % 9 = 2 ∧ 2 ^ (steerD x + 1) = 2) ∨
    (x % 9 = 4 ∧ 2 ^ (steerD x + 1) = 4) ∨ (x % 9 = 5 ∧ 2 ^ (steerD x + 1) = 8) ∨
    (x % 9 = 7 ∧ 2 ^ (steerD x + 1) = 16) ∨ (x % 9 = 8 ∧ 2 ^ (steerD x + 1) = 2) := by
  have hc : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by
    omega
  rcases hc with h | h | h | h | h | h <;> simp [steerD, h]

/-- **Steering spec.** For `3 ∤ x`: `3 R + 1 = 2^(d+1) x`, `R` a unit mod 3, `d ≤ 3`,
`shortcutStep^[d+1] R = x`, and `3 R ≤ 16 x`. -/
theorem steer_spec (x : ℕ) (hx : x % 3 ≠ 0) :
    3 * steerR x + 1 = 2 ^ (steerD x + 1) * x ∧ steerR x % 3 ≠ 0 ∧ steerD x ≤ 3 ∧
      shortcutStep^[steerD x + 1] (steerR x) = x ∧ 3 * steerR x ≤ 16 * x := by
  have key : 3 * steerR x + 1 = 2 ^ (steerD x + 1) * x ∧ steerR x % 3 ≠ 0 := by
    unfold steerR
    rcases steer_mul x hx with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ <;>
      rw [hm] <;> omega
  refine ⟨key.1, key.2, steerD_le x, iter_of_eq _ _ _ key.1, ?_⟩
  have h16 := (two_pow_le_sixteen_iff (steerD x)).mpr (steerD_le x)
  have hm : 2 ^ (steerD x + 1) * x ≤ 16 * x := Nat.mul_le_mul h16 le_rfl
  have := key.1
  omega

/-! ### Affine families -/

theorem not_three_dvd_two_pow_mul (k w : ℕ) (hw : ¬ 3 ∣ w) : ¬ 3 ∣ 2 ^ k * w := by
  intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h2 | h2
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
    omega
  · exact hw h2

/-- **Affine steering.** On `Z0 + Z1 s` with `3 ∤ Z0`, `9 ∣ Z1`, the clock is constant and the
steered family is affine with slope `S = 2^(d+1) (Z1/3)`, `3 ∣ S`. -/
theorem steer_affine (Z0 Z1 : ℕ) (h0 : Z0 % 3 ≠ 0) (h9 : 9 ∣ Z1) (s : ℕ) :
    steerD (Z0 + Z1 * s) = steerD Z0 ∧
      steerR (Z0 + Z1 * s) = steerR Z0 + 2 ^ (steerD Z0 + 1) * (Z1 / 3) * s ∧
      3 ∣ 2 ^ (steerD Z0 + 1) * (Z1 / 3) := by
  obtain ⟨c, rfl⟩ := h9
  have hmod : (Z0 + 9 * c * s) % 9 = Z0 % 9 := by
    have e : Z0 + 9 * c * s = Z0 + 9 * (c * s) := by ring
    rw [e]
    omega
  have hD := steerD_mod _ _ hmod
  have h93 : 9 * c / 3 = 3 * c := by omega
  have hspec := (steer_spec Z0 h0).1
  refine ⟨hD, ?_, ⟨2 ^ (steerD Z0 + 1) * c, by rw [h93]; ring⟩⟩
  unfold steerR
  rw [hD, h93]
  unfold steerR at hspec
  have e1 : 2 ^ (steerD Z0 + 1) * (Z0 + 9 * c * s)
      = 2 ^ (steerD Z0 + 1) * Z0 + 9 * (2 ^ (steerD Z0 + 1) * (c * s)) := by ring
  have e2 : 2 ^ (steerD Z0 + 1) * (3 * c) * s = 3 * (2 ^ (steerD Z0 + 1) * (c * s)) := by ring
  rw [e1, e2]
  generalize 2 ^ (steerD Z0 + 1) * (c * s) = Q
  generalize 2 ^ (steerD Z0 + 1) * Z0 = P at hspec ⊢
  omega

/-- The slope loses exactly one factor 3. -/
theorem steer_slope_val (Z0 e w : ℕ) (hw : ¬ 3 ∣ w) :
    2 ^ (steerD Z0 + 1) * (3 ^ (e + 1) * w / 3) = 3 ^ e * (2 ^ (steerD Z0 + 1) * w) ∧
      ¬ 3 ∣ 2 ^ (steerD Z0 + 1) * w := by
  refine ⟨?_, not_three_dvd_two_pow_mul _ _ hw⟩
  have he : 3 ^ (e + 1) * w / 3 = 3 ^ e * w := by
    rw [show 3 ^ (e + 1) * w = 3 * (3 ^ e * w) by ring]
    omega
  rw [he]
  ring

/-! ### Iterated steering -/

/-- **Iterated steering.** `m` steerings of `Z0 + 3^(m+1) w s` (`3 ∤ Z0`): a clock `k` with
`m ≤ k ≤ 4m`, a unit constant `C` with `3^m C ≤ 2^k Z0`, and
`shortcutStep^[k] (C + 3·2^k w s) = Z0 + 3^(m+1) w s` for all `s`. -/
theorem steer_iterate (m : ℕ) :
    ∀ Z0 w : ℕ, Z0 % 3 ≠ 0 → ∃ k C : ℕ, m ≤ k ∧ k ≤ 4 * m ∧ C % 3 ≠ 0 ∧
      3 ^ m * C ≤ 2 ^ k * Z0 ∧
      ∀ s, shortcutStep^[k] (C + 3 * 2 ^ k * w * s) = Z0 + 3 ^ (m + 1) * w * s := by
  induction m with
  | zero =>
    intro Z0 w h0
    refine ⟨0, Z0, le_rfl, by norm_num, h0, by simp, ?_⟩
    intro s
    simp
  | succ m ih =>
    intro Z0 w h0
    obtain ⟨hC1, hU, hd3, -, -⟩ := steer_spec Z0 h0
    obtain ⟨k', C, hk1, hk2, hCu, hCb, hit⟩ := ih (steerR Z0) (2 ^ (steerD Z0 + 1) * w) hU
    refine ⟨(steerD Z0 + 1) + k', C, by omega, by omega, hCu, ?_, ?_⟩
    · have h2 : 3 * steerR Z0 ≤ 2 ^ (steerD Z0 + 1) * Z0 := by omega
      calc 3 ^ (m + 1) * C = 3 * (3 ^ m * C) := by ring
        _ ≤ 3 * (2 ^ k' * steerR Z0) := Nat.mul_le_mul le_rfl hCb
        _ = 2 ^ k' * (3 * steerR Z0) := by ring
        _ ≤ 2 ^ k' * (2 ^ (steerD Z0 + 1) * Z0) := Nat.mul_le_mul le_rfl h2
        _ = 2 ^ ((steerD Z0 + 1) + k') * Z0 := by ring
    · intro s
      rw [Function.iterate_add_apply]
      have e : C + 3 * 2 ^ ((steerD Z0 + 1) + k') * w * s
          = C + 3 * 2 ^ k' * (2 ^ (steerD Z0 + 1) * w) * s := by ring
      rw [e, hit s]
      apply iter_of_eq
      have e2 : 3 * (steerR Z0 + 3 ^ (m + 1) * (2 ^ (steerD Z0 + 1) * w) * s) + 1
          = (3 * steerR Z0 + 1) + 3 ^ (m + 2) * (2 ^ (steerD Z0 + 1) * w) * s := by ring
      rw [e2, hC1]
      ring

/-- With `k ≤ 4m`: `3^m C ≤ 16^m Z0`, i.e. `C ≤ (16/3)^m Z0`. -/
theorem steer_iterate_bound (m Z0 w : ℕ) (h0 : Z0 % 3 ≠ 0) :
    ∃ k C : ℕ, m ≤ k ∧ k ≤ 4 * m ∧ C % 3 ≠ 0 ∧ 3 ^ m * C ≤ 16 ^ m * Z0 ∧
      ∀ s, shortcutStep^[k] (C + 3 * 2 ^ k * w * s) = Z0 + 3 ^ (m + 1) * w * s := by
  obtain ⟨k, C, hk1, hk2, hCu, hCb, hit⟩ := steer_iterate m Z0 w h0
  refine ⟨k, C, hk1, hk2, hCu, ?_, hit⟩
  have hp : 2 ^ k ≤ 16 ^ m :=
    calc 2 ^ k ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by norm_num) hk2
      _ = 16 ^ m := by rw [pow_mul]; norm_num
  exact le_trans hCb (Nat.mul_le_mul hp le_rfl)

end CollatzConjecture.Cell15Steer

#print axioms CollatzConjecture.Cell15Steer.rd_iterate
#print axioms CollatzConjecture.Cell15Steer.steer_spec
#print axioms CollatzConjecture.Cell15Steer.steer_affine
#print axioms CollatzConjecture.Cell15Steer.steer_iterate
#print axioms CollatzConjecture.Cell15Steer.steer_iterate_bound
