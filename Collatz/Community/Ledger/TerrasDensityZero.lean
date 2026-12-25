import Collatz.Community.Ledger.IntegerDropDensity

/-!
# Terras's theorem with an explicit rate: few starts survive `m` steps above themselves

Say `n` *survives* `m` steps when `n ≤ T^[i] n` for every `i ≤ m` (its stopping time
exceeds `m`).  Survivors satisfy `n ≤ T^[m] n`, so `IntegerDropDensity.card_rise` bounds them:

* `card_survive`: `#{n < 2^m N | n survives m steps} ≤ 2^m + N * 3^m / 2^⌈5(m-1)/8⌉ + 1`.
* `card_survive_ratio`: for `N ≥ 2^m`, `#{…} * 2^⌈5(m-1)/8⌉ ≤ 3 * N * 3^m`, a share of the
  `2^m N` starts below `3 · 3^m / 2^(m + ⌈5(m-1)/8⌉)`, which tends to `0` exponentially
  (`3 / 2^(13/8) < 0.973`).

This is Terras's 1976 "almost every integer has finite stopping time", made explicit.
It does not touch any individual orbit, so it does not bear on `noDivergentOrbit` directly.
-/

namespace CollatzConjecture.TerrasStopping

open Finset CollatzConjecture.ParityWordCount CollatzConjecture.IntegerDropDensity

/-- `n` stays at or above itself for the first `m` shortcut steps. -/
def Survives (m n : ℕ) : Prop := ∀ i ≤ m, n ≤ T^[i] n

instance (m n : ℕ) : Decidable (Survives m n) := by unfold Survives; infer_instance

theorem card_survive (m N : ℕ) :
    ((range (2 ^ m * N)).filter (Survives m)).card
      ≤ 2 ^ m + N * 3 ^ m / 2 ^ ((5 * (m - 1) + 7) / 8) + 1 := by
  have h := card_rise m N
  have hc : 0 < 2 ^ ((5 * (m - 1) + 7) / 8) := by positivity
  have h2 := Nat.le_of_mul_le_mul_right h hc
  refine le_trans (card_le_card ?_) h2
  intro n hn
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2 m le_rfl⟩

theorem card_survive_ratio (m N : ℕ) (hN : 2 ^ m ≤ N) :
    ((range (2 ^ m * N)).filter (Survives m)).card * 2 ^ ((5 * (m - 1) + 7) / 8)
      ≤ 3 * N * 3 ^ m := by
  set c := 2 ^ ((5 * (m - 1) + 7) / 8)
  have hc : 0 < c := by positivity
  have h := card_survive m N
  have hcm : c ≤ 3 ^ m := by
    calc c ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have hdiv : N * 3 ^ m / c * c ≤ N * 3 ^ m := Nat.div_mul_le_self _ _
  have h1 : 1 ≤ N := le_trans (Nat.one_le_two_pow) hN
  calc _ ≤ (2 ^ m + N * 3 ^ m / c + 1) * c := Nat.mul_le_mul_right _ h
    _ = 2 ^ m * c + N * 3 ^ m / c * c + c := by ring
    _ ≤ N * 3 ^ m + N * 3 ^ m + N * 3 ^ m := by
        have a : 2 ^ m * c ≤ N * 3 ^ m := Nat.mul_le_mul hN hcm
        have b : c ≤ N * 3 ^ m := le_trans hcm (Nat.le_mul_of_pos_left _ h1)
        omega
    _ = 3 * N * 3 ^ m := by ring

/-- Non-vacuity: `27` survives 10 steps, `3` does not survive 3 steps (`T^[3] 3 = 4`, but
`T^[4] 3 = 2 < 3`). -/
example : Survives 10 27 ∧ ¬ Survives 4 3 := by decide

end CollatzConjecture.TerrasStopping

/-!
# The starts that never drop below themselves have natural density zero (Terras–Everett)

`NeverDrops n` means `n ≤ T^[i] n` for every `i` (infinite stopping time). Every
counterexample-type start of minimal size in its orbit's tail would be of this kind for
divergence, so this is the classical "almost all" statement, here with a complete
elementary proof: for every `ε > 0` there is `X₀` with
`#{n < X | NeverDrops n} ≤ ε X` for all `X ≥ X₀`.

The rate comes from `card_survive_ratio` at `m = 8t + 1`, where the share is
at most `9 · (6561/8192)^t` (because `3^8 = 6561 < 8192 = 2^13`).
This says nothing about any individual orbit; it is not a step toward `noDivergentOrbit`
beyond what density methods already give.
-/

namespace CollatzConjecture.TerrasDensityZero

open Finset CollatzConjecture.ParityWordCount CollatzConjecture.TerrasStopping

def NeverDrops (n : ℕ) : Prop := ∀ i, n ≤ T^[i] n

open Classical in
/-- Count bound at `m = 8t+1`: for `X ≥ 4^(8t+1)`,
`#{n < X | NeverDrops n} * 2^(13t+1) ≤ 18 * 6561^t * X`. -/
theorem card_never_le (t X : ℕ) (hX : 4 ^ (8 * t + 1) ≤ X) :
    ((range X).filter NeverDrops).card * 2 ^ (13 * t + 1) ≤ 18 * 6561 ^ t * X := by
  set m := 8 * t + 1
  set N := X / 2 ^ m + 1
  have hpos : 0 < 2 ^ m := by positivity
  have hXN : X ≤ 2 ^ m * N := le_of_lt (Nat.lt_mul_div_succ X hpos)
  have hN : 2 ^ m ≤ N := by
    have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    have : 2 ^ m ≤ X / 2 ^ m := (Nat.le_div_iff_mul_le hpos).mpr (by rw [← h4]; exact hX)
    omega
  have hc : (5 * (m - 1) + 7) / 8 = 5 * t := by omega
  have hr := card_survive_ratio m N hN
  rw [hc] at hr
  have hsub : (range X).filter NeverDrops ⊆ (range (2 ^ m * N)).filter (Survives m) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    exact ⟨by omega, fun i _ => hn.2 i⟩
  have hcard := card_le_card hsub
  -- N ≤ 2 X / 2^m, i.e. 2^m N ≤ 2 X
  have hN2 : 2 ^ m * N ≤ 2 * X := by
    have h1 : 2 ^ m * (X / 2 ^ m) ≤ X := Nat.mul_div_le X _
    have h2 : 2 ^ m ≤ X := le_trans (Nat.pow_le_pow_left (by norm_num) m) hX
    show 2 ^ m * (X / 2 ^ m + 1) ≤ 2 * X
    rw [mul_add, mul_one]; omega
  have e3 : 3 ^ m = 3 * 6561 ^ t := by
    rw [show m = 8 * t + 1 from rfl, pow_succ, pow_mul]; norm_num; ring
  calc ((range X).filter NeverDrops).card * 2 ^ (13 * t + 1)
      = (((range X).filter NeverDrops).card * 2 ^ (5 * t)) * 2 ^ m := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ (((range (2 ^ m * N)).filter (Survives m)).card * 2 ^ (5 * t)) * 2 ^ m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
    _ ≤ (3 * N * 3 ^ m) * 2 ^ m := Nat.mul_le_mul_right _ hr
    _ = 9 * 6561 ^ t * (2 ^ m * N) := by rw [e3]; ring
    _ ≤ 9 * 6561 ^ t * (2 * X) := Nat.mul_le_mul_left _ hN2
    _ = 18 * 6561 ^ t * X := by ring

open Classical in
/-- **Density zero.** For every `ε > 0`, eventually `#{n < X | NeverDrops n} ≤ ε X`. -/
theorem density_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((((range X).filter NeverDrops).card : ℕ) : ℝ) ≤ ε * X := by
  have hq : (6561 / 8192 : ℝ) < 1 := by norm_num
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 9 by positivity) hq
  refine ⟨4 ^ (8 * t + 1), fun X hX => ?_⟩
  have h := card_never_le t X hX
  have hR : ((((range X).filter NeverDrops).card : ℕ) : ℝ) * 2 ^ (13 * t + 1)
      ≤ 18 * 6561 ^ t * X := by exact_mod_cast h
  have h2pos : (0 : ℝ) < 2 ^ (13 * t + 1) := by positivity
  have key : (18 * 6561 ^ t : ℝ) = 9 * (6561 / 8192) ^ t * 2 ^ (13 * t + 1) := by
    rw [div_pow, pow_succ, pow_mul]; field_simp; ring
  rw [key] at hR
  have hXnn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  set C : ℝ := ((((range X).filter NeverDrops).card : ℕ) : ℝ)
  set q : ℝ := (6561 / 8192 : ℝ) ^ t
  have hR' : C * 2 ^ (13 * t + 1) ≤ (9 * q * X) * 2 ^ (13 * t + 1) := by
    rw [show (9 * q * X) * (2 : ℝ) ^ (13 * t + 1) = 9 * q * 2 ^ (13 * t + 1) * X by ring]
    exact hR
  have h1 : C ≤ 9 * q * X := le_of_mul_le_mul_right hR' h2pos
  calc C ≤ 9 * q * X := h1
    _ ≤ 9 * (ε / 9) * X := by
        apply mul_le_mul_of_nonneg_right _ hXnn
        linarith
    _ = ε * X := by ring

/-- Non-vacuity of the hypothesis: `1` never drops below itself (the trivial cycle). -/
example : NeverDrops 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have h : ∀ k, T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        rcases ihk with h | h <;> rw [h] <;> decide
    rcases h (i + 1) with h | h <;> omega

end CollatzConjecture.TerrasDensityZero
