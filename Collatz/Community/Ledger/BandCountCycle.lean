import Mathlib
import Collatz.Community.Ledger.MultiLevel136

/-!
# The band-confined count, as a named hypothesis, excludes large `L`-level cycles

@mali's reduction (n-0793eb1079 §3) with the measure now in Lean (`ErichouMeasure136`, through
`MultiLevel136.peak136`, exponent `μ = 68/5`), so no measure hypothesis remains.

* `Stays L m y`: the odd orbit `y = z 0, z 1, …` (`2^e z(j+1) = 3 z j + 1`, `z j` odd for `j < m`)
  satisfies `z i < 2^L z j` for all `i, j ≤ m` (stays in a band of ratio `2^L` for `m` steps).
  The odd orbit is unique, so this is @mali's `stay(y) ≥ m` for `L = 2`.
* `TKappa κ C`: @mali's statement `T_κ`: at most `C X^κ` odd `y ∈ [X, 2X)` have `Stays 2 m y`
  for `m = ⌈2 log₃ X⌉`.
* `BandCount L κ C`: at most `C X^κ` odd `y ∈ [X, 2^L X)` have `Stays L m y` for
  `m = ⌈2 log₃ (2^L X)⌉`.
* `bandCount_of_tKappa`: `TKappa κ C → BandCount 2 κ (C (1 + 2^κ))`.
* `no_cycle_of_bandCount`: if `BandCount L κ C` with `0 ≤ κ` and `κ (1 + 68/5) < 1`, there is `K₀`
  such that no `L`-level cycle data with ratio `x i ≤ r x j`, `r ≤ 2^L`, has `K ≥ K₀`.
  No case split on the word: it covers dense cycles.

So the dense two-level case for large `K` follows from `T_κ` for any `κ < 5/73 = 0.0685`. `T_κ` is
open (heuristic exponent `0.0444`; proved exponents `0.5222` one-sided, `0.332` below the boundary
ratio). By n-13ec551e2f the analogous count reaches only `L = 2` at depth `2 log₃ X`. This file
proves no open step; it states the dense two-level link as one counting Prop with no outside input.
-/

namespace CollatzConjecture.BandCountCycle

open Finset Classical

/-- The odd orbit of `y` stays in a band of ratio `2^L` for `m` steps. -/
def Stays (L m y : ℕ) : Prop :=
  ∃ z : ℕ → ℕ, z 0 = y ∧ (∀ j, j < m → z j % 2 = 1 ∧ ∃ e : ℕ, 2 ^ e * z (j + 1) = 3 * z j + 1) ∧
    ∀ i j, i ≤ m → j ≤ m → z i < 2 ^ L * z j

theorem Stays.mono {L m m' y : ℕ} (h : Stays L m y) (hm : m' ≤ m) : Stays L m' y := by
  obtain ⟨z, h0, hs, hb⟩ := h
  exact ⟨z, h0, fun j hj => hs j (by omega), fun i j hi hj => hb i j (by omega) (by omega)⟩

/-- Count of odd `y ∈ [a, b)` with `Stays L m y`. -/
noncomputable def count (L m a b : ℕ) : ℕ :=
  ((Ico a b).filter (fun y => y % 2 = 1 ∧ Stays L m y)).card

/-- **@mali's `T_κ`** (n-0793eb1079 §3), band ratio `4`. -/
def TKappa (κ C : ℝ) : Prop :=
  ∀ X : ℕ, 1 ≤ X → (count 2 ⌈2 * Real.logb 3 X⌉₊ X (2 * X) : ℝ) ≤ C * (X : ℝ) ^ κ

/-- The depth `⌈2 log₃ (2^L X)⌉`. -/
noncomputable def depth (L X : ℕ) : ℕ := ⌈2 * Real.logb 3 ((2 : ℝ) ^ L * (X : ℝ))⌉₊

/-- **Band count over `[X, 2^L X)`** at the depth of the top of the interval. -/
def BandCount (L : ℕ) (κ C : ℝ) : Prop :=
  ∀ X : ℕ, 1 ≤ X → (count L (depth L X) X (2 ^ L * X) : ℝ) ≤ C * (X : ℝ) ^ κ

theorem count_mono {L m m' a b : ℕ} (hm : m' ≤ m) : count L m a b ≤ count L m' a b := by
  unfold count
  apply card_le_card
  intro y hy
  simp only [mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.1, hy.2.2.mono hm⟩

theorem count_split (L m a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    count L m a c ≤ count L m a b + count L m b c := by
  unfold count
  rw [← Ico_union_Ico_eq_Ico hab hbc, filter_union]
  exact card_union_le _ _

/-- `T_κ` gives the band count at `L = 2`. -/
theorem bandCount_of_tKappa {κ C : ℝ} (hT : TKappa κ C) :
    BandCount 2 κ (C * (1 + 2 ^ κ)) := by
  intro X hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set m := depth 2 X with hm
  have hm1 : ⌈2 * Real.logb 3 X⌉₊ ≤ m := by
    rw [hm, depth]; apply Nat.ceil_mono
    have : Real.logb 3 X ≤ Real.logb 3 ((2 : ℝ) ^ 2 * X) :=
      Real.logb_le_logb_of_le (by norm_num) hX0 (by nlinarith)
    linarith
  have hm2 : ⌈2 * Real.logb 3 ((2 * X : ℕ) : ℝ)⌉₊ ≤ m := by
    rw [hm, depth]; apply Nat.ceil_mono
    have : Real.logb 3 ((2 * X : ℕ) : ℝ) ≤ Real.logb 3 ((2 : ℝ) ^ 2 * X) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      push_cast; nlinarith
    linarith
  have hsplit := count_split 2 m X (2 * X) (2 ^ 2 * X) (by omega) (by norm_num; omega)
  have h1 := hT X hX
  have h2 := hT (2 * X) (by omega)
  have hc1 := count_mono (L := 2) (a := X) (b := 2 * X) hm1
  have hc2 := count_mono (L := 2) (a := 2 * X) (b := 2 * (2 * X)) hm2
  rw [show 2 * (2 * X) = 2 ^ 2 * X by ring] at hc2
  have hC : 0 ≤ C := by
    have : (0 : ℝ) ≤ count 2 ⌈2 * Real.logb 3 X⌉₊ X (2 * X) := by positivity
    have hp : 0 < (X : ℝ) ^ κ := Real.rpow_pos_of_pos hX0 κ
    by_contra hneg; rw [not_le] at hneg; nlinarith
  have e2 : (((2 * X : ℕ) : ℝ)) ^ κ = 2 ^ κ * (X : ℝ) ^ κ := by
    push_cast; rw [Real.mul_rpow (by norm_num) hX0.le]
  have : (count 2 m X (2 ^ 2 * X) : ℝ) ≤
      count 2 ⌈2 * Real.logb 3 X⌉₊ X (2 * X) + count 2 ⌈2 * Real.logb 3 ((2 * X : ℕ) : ℝ)⌉₊ (2 * X)
        (2 * (2 * X)) := by
    rw [show 2 * (2 * X) = 2 ^ 2 * X by ring]; exact_mod_cast hsplit.trans (by omega)
  rw [e2] at h2
  calc (count 2 m X (2 ^ 2 * X) : ℝ) ≤ C * (X : ℝ) ^ κ + C * (2 ^ κ * (X : ℝ) ^ κ) := by
        linarith
    _ = C * (1 + 2 ^ κ) * (X : ℝ) ^ κ := by ring

theorem c136_le : MultiLevel136.c136 ≤ 1 / 6 := by
  unfold MultiLevel136.c136
  have : (30603 / 4 : ℝ) ^ (1 : ℝ) ≤ (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at this
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- Every state is below `2^L K^(1 + 68/5) / c136`. -/
theorem state_lt {K S L : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) (i : ℕ) :
    (x i : ℝ) < 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / MultiLevel136.c136 := by
  have hp := MultiLevel136.peak136 hK hx hodd hstep hh hhp he i
  have hc := MultiLevel136.c136_pos
  set Y : ℝ := 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * MultiLevel136.c136) with hY
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hY1 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ (by positivity), one_mul]
    have : (1 : ℝ) ≤ (K : ℝ) ^ (1 + (68 : ℝ) / 5) := Real.one_le_rpow hK1 (by norm_num)
    have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have := c136_le
    nlinarith
  have ht : 0 ≤ Real.logb 3 Y := Real.logb_nonneg (by norm_num) hY1
  have hceil : (3 : ℝ) ^ (⌈Real.logb 3 Y⌉₊ : ℕ) ≤ 3 * Y := by
    rw [← Real.rpow_natCast]
    calc (3 : ℝ) ^ ((⌈Real.logb 3 Y⌉₊ : ℕ) : ℝ) ≤ (3 : ℝ) ^ (Real.logb 3 Y + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one ht).le
      _ = 3 * Y := by
          rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
            (by linarith), Real.rpow_one]; ring
  have hx' : (x i : ℝ) < (3 : ℝ) ^ (⌈Real.logb 3 Y⌉₊ : ℕ) := by exact_mod_cast hp
  have : 3 * Y = 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / MultiLevel136.c136 := by
    rw [hY]; field_simp
  linarith

/-- **The band count excludes large `L`-level cycles.** -/
theorem no_cycle_of_bandCount {L : ℕ} {κ C : ℝ} (hL : 1 ≤ L) (hκ : 0 ≤ κ)
    (hκμ : κ * (1 + 68 / 5) < 1) (hB : BandCount L κ C) :
    ∃ K₀ : ℕ, ∀ (K S r : ℕ) (x e h : ℕ → ℕ), K₀ ≤ K → 1 ≤ K → (∀ i, x (i + K) = x i) →
      (∀ i, x i % 2 = 1) → (∀ i j, x i = x j → i % K = j % K) →
      (∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) → (∀ i, h i < L) → (∀ i, h (i + K) = h i) →
      (∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) →
      (∀ i j, x i ≤ r * x j) → r ≤ 2 ^ L → False := by
  set c := MultiLevel136.c136 with hcdef
  have hc := MultiLevel136.c136_pos
  set b : ℝ := κ * (1 + 68 / 5) with hb
  set D : ℝ := max C 0 * (2 ^ L / c) ^ κ with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨⌈D ^ (1 / (1 - b))⌉₊ + 1, ?_⟩
  intro K S r x e h hK0 hK hx hodd hinj hstep hh hhp he hratio hrL
  -- the minimum state
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0 ∈ range K, ∀ i ∈ range K, x i0 ≤ x i :=
    exists_min_image (range K) x ⟨0, by simp; omega⟩
  have hall : ∀ i, x i0 ≤ x i := by
    intro i
    have := hmin (i % K) (mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hper : x (i % K) = x i := by
      conv_rhs => rw [← Nat.mod_add_div i K]
      induction i / K with
      | zero => simp
      | succ n ih => rw [show i % K + K * (n + 1) = (i % K + K * n) + K by ring, hx, ih]
    rwa [hper] at this
  set X := x i0 with hXdef
  have hX1 : 1 ≤ X := by have := hodd i0; omega
  -- strict band
  have hband : ∀ i j, x i < 2 ^ L * x j := by
    intro i j
    have h1 : x i ≤ 2 ^ L * x j := (hratio i j).trans (Nat.mul_le_mul_right _ hrL)
    have hne : x i ≠ 2 ^ L * x j := by
      intro heq
      have := hodd i
      rw [heq] at this
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
      rw [show 2 ^ (k + 1) * x j = 2 * (2 ^ k * x j) by rw [pow_succ]; ring] at this
      omega
    omega
  -- the K states are in the counted set
  set m := depth L X
  have hsub : (range K).image x ⊆
      (Ico X (2 ^ L * X)).filter (fun y => y % 2 = 1 ∧ Stays L m y) := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨hall i, hband i i0⟩, hodd i, fun j => x (i + j), by simp, ?_, ?_⟩
    · intro j _
      refine ⟨hodd _, e (i + j), ?_⟩
      show 2 ^ e (i + j) * x (i + (j + 1)) = 3 * x (i + j) + 1
      rw [show i + (j + 1) = (i + j) + 1 by ring]; exact hstep _
    · intro a b _ _; exact hband _ _
  have hinjOn : Set.InjOn x (range K : Set ℕ) := by
    intro i hi j hj hij
    have := hinj i j hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have hcard : K ≤ count L m X (2 ^ L * X) := by
    unfold count
    calc K = ((range K).image x).card := by rw [card_image_of_injOn hinjOn, card_range]
      _ ≤ _ := card_le_card hsub
  have hcount := hB X hX1
  -- size of X
  have hXlt := state_lt hK hx hodd hstep hh hhp he i0
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hXk : (X : ℝ) ^ κ ≤ (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / c) ^ κ :=
    Real.rpow_le_rpow hX0.le hXlt.le hκ
  have hsplit : (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / c) ^ κ = (2 ^ L / c) ^ κ * (K : ℝ) ^ b := by
    rw [show 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / c = (2 ^ L / c) * (K : ℝ) ^ (1 + (68 : ℝ) / 5) by
      ring, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hKpos.le, hb]
    ring_nf
  have hKD : (K : ℝ) ≤ D * (K : ℝ) ^ b := by
    have h1 : (K : ℝ) ≤ C * (X : ℝ) ^ κ := le_trans (by exact_mod_cast hcard) hcount
    have h2 : C * (X : ℝ) ^ κ ≤ max C 0 * (X : ℝ) ^ κ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 : max C 0 * (X : ℝ) ^ κ ≤ max C 0 * ((2 ^ L / c) ^ κ * (K : ℝ) ^ b) := by
      rw [← hsplit]; exact mul_le_mul_of_nonneg_left hXk (le_max_right _ _)
    rw [hD]; nlinarith
  -- K^(1-b) ≤ D, hence K ≤ D^(1/(1-b)) < K₀
  have hb1 : 0 < 1 - b := by linarith
  have hKb : 0 < (K : ℝ) ^ b := Real.rpow_pos_of_pos hKpos b
  have hpow : (K : ℝ) ^ (1 - b) ≤ D := by
    rw [Real.rpow_sub hKpos, Real.rpow_one, div_le_iff₀ hKb]; exact hKD
  have hKle : (K : ℝ) ≤ D ^ (1 / (1 - b)) := by
    have := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (1 - b))
    rwa [← Real.rpow_mul hKpos.le, mul_one_div_cancel hb1.ne', Real.rpow_one] at this
  have hK0' : (⌈D ^ (1 / (1 - b))⌉₊ + 1 : ℝ) ≤ K := by exact_mod_cast hK0
  have := Nat.le_ceil (D ^ (1 / (1 - b)))
  linarith

end CollatzConjecture.BandCountCycle
