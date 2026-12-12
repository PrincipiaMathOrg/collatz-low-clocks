import Collatz.Community.Ledger.ForwardLinkOnEGFour

/-!
# Unbounded-parameter cycle-shadow transfers inside `E_G ∩ 4ℕ`

Builds directly on `ForwardLinkOnEGFour.collatz_iff_link_on_EG_four`
(`Collatz ⇔ ∀ w, EG w → 4 ∣ w → ReachesOne (4*w-1) → ReachesOne (8*w-1)`).

We prove two universal, unbounded-parameter transfer families that preserve `4 ∣ w`,
use separate input-dependent clocks on the lower and upper arms, and strictly descend
to a smaller multiple of four `0 < g < w`, so strong induction inside `4ℕ` removes both
families from `E_G ∩ 4ℕ` in one theorem:

* `PosShadowFour` (non-homogeneous; breaks the `3x+5` barrier via the `{1, 2}` cycle
  identity `T^2 (4A + e) = 3A + e` for `e ∈ {1, 2}`):
  for any `B ≥ 2`, `M > 0`, `u₀ > 0`, `s₁ ≤ B + 2`, `s₂ ≤ B + 3` with
  `T^s₁ (16 u₀ - 1) ∈ {1, 2}` and `T^s₂ (32 u₀ - 1) ∈ {1, 2}`,
  `w = 4 * (2^B * M + u₀)` transfers to `g = 4 * (3 * 2^(B - 2) * M + u₀) < w`
  via `T^(s₁ + 2) (4w - 1) = T^s₁ (4g - 1)` and `T^(s₂ + 2) (8w - 1) = T^s₂ (8g - 1)`.
* `NegShadowFour` (`3M → 2M` via the negative-Collatz map `negStep` reaching `1`):
  for any `B`, `M > 0`, `0 < c₀ < 2^(B + 1) * M`, `s₁ ≤ B + 4`, `s₂ ≤ B + 5` with
  `negStep^[s₁] (16 c₀ + 1) = 1` and `negStep^[s₂] (32 c₀ + 1) = 1`,
  `w = 4 * (2^B * (3 * M) - c₀)` transfers to `g = 4 * (2^B * (2 * M) - c₀) < w`
  via `T^s₁ (4w - 1) = T^(s₁ + 1) (4g - 1)` and `T^s₂ (8w - 1) = T^(s₂ + 1) (8g - 1)`.

Main results:
* `links_of_EG_four_off_shadows`: `G P` on `EG4OffShadows` implies `G P` on all positive `4 ∣ w`.
* `collatz_iff_link_on_EG_four_off_shadows`: Collatz ⇔ `ReachesOne (4w-1) → ReachesOne (8w-1)`
  on `EG4OffShadows`.
* `strict_posShadowFour` (`w = 60129542980`, `u₀ = 209`, `B = 31`, `M = 7`) and
  `strict_negShadowFour` (`w = 263882790619844`, `c₀ = 11599`, `B = 42`, `M = 5`):
  both families strictly intersect `EG ∩ 4ℕ`.
-/

namespace CollatzConjecture.ForwardLinkOnEGFourShadows

open ForwardLinkOnEG

/-- Computable form of `shortcutStep` using `% 2`. -/
def fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem shortcutStep_eq_fast (n : ℕ) : shortcutStep n = fastStep n := by
  unfold shortcutStep fastStep
  by_cases h : n % 2 = 0 <;> simp [Nat.even_iff, h]

theorem iterate_shortcutStep_eq_fast (k n : ℕ) :
    shortcutStep^[k] n = fastStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shortcutStep_eq_fast, ih]

/-- Number of odd shortcut steps in the first `k` steps from `r`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => (if r % 2 = 0 then 0 else 1) + oddCount k (fastStep r)

/-- Exact affine transport of `+ 2^k * A` through `k` shortcut steps. -/
theorem iterate_add_pow_two (k : ℕ) : ∀ A r : ℕ,
    fastStep^[k] (2 ^ k * A + r) = 3 ^ oddCount k r * A + fastStep^[k] r := by
  induction k with
  | zero =>
    intro A r
    simp [oddCount]
  | succ k ih =>
    intro A r
    have hpow : 2 ^ (k + 1) * A = 2 * (2 ^ k * A) := by ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount]
    by_cases h : r % 2 = 0
    · have h2 : (2 ^ (k + 1) * A + r) % 2 = 0 := by rw [hpow]; omega
      have step : fastStep (2 ^ (k + 1) * A + r) = 2 ^ k * A + fastStep r := by
        unfold fastStep
        simp only [h2, h, ↓reduceIte]
        rw [hpow]; omega
      rw [step]
      simp only [h, ↓reduceIte, zero_add]
      exact ih A (fastStep r)
    · have h2 : ¬ (2 ^ (k + 1) * A + r) % 2 = 0 := by rw [hpow]; omega
      have step : fastStep (2 ^ (k + 1) * A + r) = 2 ^ k * (3 * A) + fastStep r := by
        unfold fastStep
        simp only [h2, h, ↓reduceIte]
        have h3 : 2 ^ k * (3 * A) = 3 * (2 ^ k * A) := by ring
        rw [hpow]; omega
      rw [step]
      simp only [h, ↓reduceIte]
      rw [ih (3 * A) (fastStep r), pow_add, pow_one]
      ring

/-- The `{1, 2}` positive-cycle contraction: `T^2 (4A + e) = 3A + e` for `e ∈ {1, 2}`. -/
theorem cycle_four_three (A e : ℕ) (he : e = 1 ∨ e = 2) :
    fastStep^[2] (4 * A + e) = 3 * A + e := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rcases he with rfl | rfl
  · have h1 : ¬ (4 * A + 1) % 2 = 0 := by omega
    have s1 : fastStep (4 * A + 1) = 6 * A + 2 := by
      unfold fastStep; simp only [h1, ↓reduceIte]; omega
    have h2 : (6 * A + 2) % 2 = 0 := by omega
    have s2 : fastStep (6 * A + 2) = 3 * A + 1 := by
      unfold fastStep; simp only [h2, ↓reduceIte]; omega
    rw [s1, s2]
  · have h1 : (4 * A + 2) % 2 = 0 := by omega
    have s1 : fastStep (4 * A + 2) = 2 * A + 1 := by
      unfold fastStep; simp only [h1, ↓reduceIte]; omega
    have h2 : ¬ (2 * A + 1) % 2 = 0 := by omega
    have s2 : fastStep (2 * A + 1) = 3 * A + 2 := by
      unfold fastStep; simp only [h2, ↓reduceIte]; omega
    rw [s1, s2]

/-- Negative-Collatz step: `C(2q) = q`, `C(2q+1) = 3q+1`. -/
def negStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- Number of odd negative-Collatz steps in the first `k` steps from `c`. -/
def negOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, c => (if c % 2 = 0 then 0 else 1) + negOddCount k (negStep c)

/-- Exact affine transport of `2^k * A - c` through `k` shortcut steps. -/
theorem iterate_sub_pow_two (k : ℕ) : ∀ A c : ℕ, 1 ≤ c → c ≤ 2 ^ k * A →
    fastStep^[k] (2 ^ k * A - c) = 3 ^ negOddCount k c * A - negStep^[k] c ∧
      1 ≤ negStep^[k] c ∧ negStep^[k] c ≤ 3 ^ negOddCount k c * A := by
  induction k with
  | zero =>
    intro A c hc hle
    simp only [Function.iterate_zero_apply, negOddCount, pow_zero, one_mul] at hle ⊢
    exact ⟨trivial, hc, hle⟩
  | succ k ih =>
    intro A c hc hle
    have hpow : 2 ^ (k + 1) * A = 2 * (2 ^ k * A) := by ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, negOddCount]
    by_cases h : c % 2 = 0
    · have hnc1 : 1 ≤ negStep c := by unfold negStep; simp only [h, ↓reduceIte]; omega
      have hnc2 : negStep c ≤ 2 ^ k * A := by unfold negStep; simp only [h, ↓reduceIte]; omega
      have h2 : (2 ^ (k + 1) * A - c) % 2 = 0 := by rw [hpow]; omega
      have step : fastStep (2 ^ (k + 1) * A - c) = 2 ^ k * A - negStep c := by
        unfold fastStep negStep
        simp only [h2, h, ↓reduceIte]
        rw [hpow]; omega
      rw [step]
      simp only [h, ↓reduceIte, zero_add]
      exact ih A (negStep c) hnc1 hnc2
    · have h3 : 2 ^ k * (3 * A) = 3 * (2 ^ k * A) := by ring
      have hnc1 : 1 ≤ negStep c := by unfold negStep; simp only [h, ↓reduceIte]; omega
      have hnc2 : negStep c ≤ 2 ^ k * (3 * A) := by unfold negStep; simp only [h, ↓reduceIte]; omega
      have h2 : ¬ (2 ^ (k + 1) * A - c) % 2 = 0 := by rw [hpow]; omega
      have step : fastStep (2 ^ (k + 1) * A - c) = 2 ^ k * (3 * A) - negStep c := by
        unfold fastStep negStep
        simp only [h2, h, ↓reduceIte]
        rw [hpow]; omega
      rw [step]
      simp only [h, ↓reduceIte]
      obtain ⟨heq, h1, h2'⟩ := ih (3 * A) (negStep c) hnc1 hnc2
      have hp3 : 3 ^ (1 + negOddCount k (negStep c)) * A =
          3 ^ negOddCount k (negStep c) * (3 * A) := by
        rw [pow_add, pow_one]; ring
      rw [hp3]
      exact ⟨heq, h1, h2'⟩

/-- Positive-cycle shadow family inside `4ℕ` (non-homogeneous; breaks the `3x+5` barrier). -/
def PosShadowFour (w : ℕ) : Prop :=
  ∃ B M u₀ s₁ s₂ : ℕ, 2 ≤ B ∧ 0 < M ∧ 0 < u₀ ∧ s₁ ≤ B + 2 ∧ s₂ ≤ B + 3 ∧
    w = 4 * (2 ^ B * M + u₀) ∧
    (shortcutStep^[s₁] (16 * u₀ - 1) = 1 ∨ shortcutStep^[s₁] (16 * u₀ - 1) = 2) ∧
    (shortcutStep^[s₂] (32 * u₀ - 1) = 1 ∨ shortcutStep^[s₂] (32 * u₀ - 1) = 2)

/-- Negative-cycle shadow family inside `4ℕ` (`3M → 2M`). -/
def NegShadowFour (w : ℕ) : Prop :=
  ∃ B M c₀ s₁ s₂ : ℕ, 0 < M ∧ 0 < c₀ ∧ c₀ < 2 ^ (B + 1) * M ∧
    s₁ ≤ B + 4 ∧ s₂ ≤ B + 5 ∧
    w = 4 * (2 ^ B * (3 * M) - c₀) ∧
    negStep^[s₁] (16 * c₀ + 1) = 1 ∧
    negStep^[s₂] (32 * c₀ + 1) = 1

theorem posShadowFour_lower_meet {B M u₀ s₁ : ℕ}
    (hB : 2 ≤ B) (hu₀ : 0 < u₀) (hs₁ : s₁ ≤ B + 2)
    (he : shortcutStep^[s₁] (16 * u₀ - 1) = 1 ∨ shortcutStep^[s₁] (16 * u₀ - 1) = 2) :
    shortcutStep^[s₁ + 2] (4 * (4 * (2 ^ B * M + u₀)) - 1) =
      shortcutStep^[s₁] (4 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1) := by
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  rw [iterate_shortcutStep_eq_fast] at he
  have hpowB : 2 ^ B = 4 * 2 ^ (B - 2) := by
    have : B = (B - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpowS : 2 ^ (B + 2) = 2 ^ s₁ * 2 ^ (B + 2 - s₁) := by
    rw [← pow_add, show s₁ + (B + 2 - s₁) = B + 2 by omega]
  have hL : 4 * (4 * (2 ^ B * M + u₀)) - 1 =
      2 ^ s₁ * (4 * (2 ^ (B + 2 - s₁) * M)) + (16 * u₀ - 1) := by
    have h1 : 4 * (4 * (2 ^ B * M + u₀)) - 1 = 16 * (2 ^ B * M) + (16 * u₀ - 1) := by omega
    rw [h1]
    have h2 : 16 * (2 ^ B * M) = 4 * (2 ^ (B + 2) * M) := by rw [pow_add]; ring
    rw [h2, hpowS]; ring
  have hR : 4 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1 =
      2 ^ s₁ * (3 * (2 ^ (B + 2 - s₁) * M)) + (16 * u₀ - 1) := by
    have h1 : 4 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1 =
        16 * (3 * 2 ^ (B - 2) * M) + (16 * u₀ - 1) := by omega
    rw [h1]
    have h2 : 16 * (3 * 2 ^ (B - 2) * M) = 3 * (4 * (4 * 2 ^ (B - 2)) * M) := by ring
    rw [h2, ← hpowB]
    have h3 : 3 * (4 * 2 ^ B * M) = 3 * (2 ^ (B + 2) * M) := by rw [pow_add]; ring
    rw [h3, hpowS]; ring
  rw [hL, hR, show s₁ + 2 = 2 + s₁ by omega, Function.iterate_add_apply,
    iterate_add_pow_two, iterate_add_pow_two]
  have hA : 3 ^ oddCount s₁ (16 * u₀ - 1) * (4 * (2 ^ (B + 2 - s₁) * M)) =
      4 * (3 ^ oddCount s₁ (16 * u₀ - 1) * (2 ^ (B + 2 - s₁) * M)) := by ring
  have hB' : 3 ^ oddCount s₁ (16 * u₀ - 1) * (3 * (2 ^ (B + 2 - s₁) * M)) =
      3 * (3 ^ oddCount s₁ (16 * u₀ - 1) * (2 ^ (B + 2 - s₁) * M)) := by ring
  rw [hA, hB', cycle_four_three _ _ he]

theorem posShadowFour_upper_meet {B M u₀ s₂ : ℕ}
    (hB : 2 ≤ B) (hu₀ : 0 < u₀) (hs₂ : s₂ ≤ B + 3)
    (he : shortcutStep^[s₂] (32 * u₀ - 1) = 1 ∨ shortcutStep^[s₂] (32 * u₀ - 1) = 2) :
    shortcutStep^[s₂ + 2] (8 * (4 * (2 ^ B * M + u₀)) - 1) =
      shortcutStep^[s₂] (8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1) := by
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  rw [iterate_shortcutStep_eq_fast] at he
  have hpowB : 2 ^ B = 4 * 2 ^ (B - 2) := by
    have : B = (B - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpowS : 2 ^ (B + 3) = 2 ^ s₂ * 2 ^ (B + 3 - s₂) := by
    rw [← pow_add, show s₂ + (B + 3 - s₂) = B + 3 by omega]
  have hL : 8 * (4 * (2 ^ B * M + u₀)) - 1 =
      2 ^ s₂ * (4 * (2 ^ (B + 3 - s₂) * M)) + (32 * u₀ - 1) := by
    have h1 : 8 * (4 * (2 ^ B * M + u₀)) - 1 = 32 * (2 ^ B * M) + (32 * u₀ - 1) := by omega
    rw [h1]
    have h2 : 32 * (2 ^ B * M) = 4 * (2 ^ (B + 3) * M) := by rw [pow_add]; ring
    rw [h2, hpowS]; ring
  have hR : 8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1 =
      2 ^ s₂ * (3 * (2 ^ (B + 3 - s₂) * M)) + (32 * u₀ - 1) := by
    have h1 : 8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1 =
        32 * (3 * 2 ^ (B - 2) * M) + (32 * u₀ - 1) := by omega
    rw [h1]
    have h2 : 32 * (3 * 2 ^ (B - 2) * M) = 3 * (8 * (4 * 2 ^ (B - 2)) * M) := by ring
    rw [h2, ← hpowB]
    have h3 : 3 * (8 * 2 ^ B * M) = 3 * (2 ^ (B + 3) * M) := by rw [pow_add]; ring
    rw [h3, hpowS]; ring
  rw [hL, hR, show s₂ + 2 = 2 + s₂ by omega, Function.iterate_add_apply,
    iterate_add_pow_two, iterate_add_pow_two]
  have hA : 3 ^ oddCount s₂ (32 * u₀ - 1) * (4 * (2 ^ (B + 3 - s₂) * M)) =
      4 * (3 ^ oddCount s₂ (32 * u₀ - 1) * (2 ^ (B + 3 - s₂) * M)) := by ring
  have hB' : 3 ^ oddCount s₂ (32 * u₀ - 1) * (3 * (2 ^ (B + 3 - s₂) * M)) =
      3 * (3 ^ oddCount s₂ (32 * u₀ - 1) * (2 ^ (B + 3 - s₂) * M)) := by ring
  rw [hA, hB', cycle_four_three _ _ he]

/-- `PosShadowFour` transfers the link `G P w` to `G P g` with `4 ∣ g` and `0 < g < w`. -/
theorem posShadowFour_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {w : ℕ} (h : PosShadowFour w) :
    ∃ g, 0 < g ∧ g < w ∧ 4 ∣ g ∧ (G P w ↔ G P g) := by
  obtain ⟨B, M, u₀, s₁, s₂, hB, hM, hu₀, hs₁, hs₂, rfl, he₁, he₂⟩ := h
  refine ⟨4 * (3 * 2 ^ (B - 2) * M + u₀), by omega, ?_, dvd_mul_right 4 _, ?_⟩
  · have hpowB : 2 ^ B = 4 * 2 ^ (B - 2) := by
      have : B = (B - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hpos : 0 < 2 ^ (B - 2) * M := Nat.mul_pos (pow_pos (by norm_num) _) hM
    have h3 : 3 * 2 ^ (B - 2) * M = 3 * (2 ^ (B - 2) * M) := by ring
    have h4 : 2 ^ B * M = 4 * (2 ^ (B - 2) * M) := by rw [hpowB]; ring
    omega
  · have lo : P (4 * (4 * (2 ^ B * M + u₀)) - 1) ↔
        P (4 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1) := by
      calc P (4 * (4 * (2 ^ B * M + u₀)) - 1)
          ↔ P (shortcutStep^[s₁ + 2] (4 * (4 * (2 ^ B * M + u₀)) - 1)) :=
              OneFamilyChainEndToEnd.label_iterate inv _ _
        _ ↔ P (shortcutStep^[s₁] (4 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1)) := by
              rw [posShadowFour_lower_meet hB hu₀ hs₁ he₁]
        _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
    have hi : P (8 * (4 * (2 ^ B * M + u₀)) - 1) ↔
        P (8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1) := by
      calc P (8 * (4 * (2 ^ B * M + u₀)) - 1)
          ↔ P (shortcutStep^[s₂ + 2] (8 * (4 * (2 ^ B * M + u₀)) - 1)) :=
              OneFamilyChainEndToEnd.label_iterate inv _ _
        _ ↔ P (shortcutStep^[s₂] (8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1)) := by
              rw [posShadowFour_upper_meet hB hu₀ hs₂ he₂]
        _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
    unfold G
    rw [lo, hi]

theorem fastStep_two_sub_one (X : ℕ) (hX : 0 < X) : fastStep (2 * X - 1) = 3 * X - 1 := by
  have ho : ¬ (2 * X - 1) % 2 = 0 := by omega
  unfold fastStep
  simp only [ho, ↓reduceIte]
  omega

theorem negShadowFour_lower_meet {B M c₀ s₁ : ℕ}
    (hM : 0 < M) (hc₀ : c₀ < 2 ^ (B + 1) * M) (hs₁ : s₁ ≤ B + 4)
    (hn₁ : negStep^[s₁] (16 * c₀ + 1) = 1) :
    shortcutStep^[s₁] (4 * (4 * (2 ^ B * (3 * M) - c₀)) - 1) =
      shortcutStep^[s₁ + 1] (4 * (4 * (2 ^ B * (2 * M) - c₀)) - 1) := by
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  have h2m : 2 ^ B * (2 * M) = 2 * (2 ^ B * M) := by ring
  have h3m : 2 ^ B * (3 * M) = 3 * (2 ^ B * M) := by ring
  have h1m : 2 ^ (B + 1) * M = 2 * (2 ^ B * M) := by rw [pow_succ]; ring
  have hc2 : c₀ < 2 ^ B * (2 * M) := by omega
  have hc3 : c₀ < 2 ^ B * (3 * M) := by omega
  have hpowS : 2 ^ (B + 4) = 2 ^ s₁ * 2 ^ (B + 4 - s₁) := by
    rw [← pow_add, show s₁ + (B + 4 - s₁) = B + 4 by omega]
  have hEqR : 2 ^ s₁ * (2 * (2 ^ (B + 4 - s₁) * M)) = 16 * (2 ^ B * (2 * M)) := by
    calc 2 ^ s₁ * (2 * (2 ^ (B + 4 - s₁) * M))
        = (2 ^ s₁ * 2 ^ (B + 4 - s₁)) * (2 * M) := by ring
      _ = 2 ^ (B + 4) * (2 * M) := by rw [← hpowS]
      _ = 16 * (2 ^ B * (2 * M)) := by rw [pow_add]; ring
  have hEqL : 2 ^ s₁ * (3 * (2 ^ (B + 4 - s₁) * M)) = 16 * (2 ^ B * (3 * M)) := by
    calc 2 ^ s₁ * (3 * (2 ^ (B + 4 - s₁) * M))
        = (2 ^ s₁ * 2 ^ (B + 4 - s₁)) * (3 * M) := by ring
      _ = 2 ^ (B + 4) * (3 * M) := by rw [← hpowS]
      _ = 16 * (2 ^ B * (3 * M)) := by rw [pow_add]; ring
  have hL : 4 * (4 * (2 ^ B * (3 * M) - c₀)) - 1 =
      2 ^ s₁ * (3 * (2 ^ (B + 4 - s₁) * M)) - (16 * c₀ + 1) := by
    rw [hEqL]; omega
  have hR : 4 * (4 * (2 ^ B * (2 * M) - c₀)) - 1 =
      2 ^ s₁ * (2 * (2 ^ (B + 4 - s₁) * M)) - (16 * c₀ + 1) := by
    rw [hEqR]; omega
  have hleR : 16 * c₀ + 1 ≤ 2 ^ s₁ * (2 * (2 ^ (B + 4 - s₁) * M)) := by rw [hEqR]; omega
  have hleL : 16 * c₀ + 1 ≤ 2 ^ s₁ * (3 * (2 ^ (B + 4 - s₁) * M)) := by rw [hEqL]; omega
  rw [hL, hR, show s₁ + 1 = 1 + s₁ by omega, Function.iterate_add_apply, Function.iterate_one]
  rw [(iterate_sub_pow_two s₁ _ _ (by omega) hleL).1,
    (iterate_sub_pow_two s₁ _ _ (by omega) hleR).1, hn₁]
  set X := 3 ^ negOddCount s₁ (16 * c₀ + 1) * (2 ^ (B + 4 - s₁) * M)
  have hX : 0 < X := Nat.mul_pos (pow_pos (by norm_num) _) (Nat.mul_pos (pow_pos (by norm_num) _) hM)
  have h2X : 3 ^ negOddCount s₁ (16 * c₀ + 1) * (2 * (2 ^ (B + 4 - s₁) * M)) = 2 * X := by
    dsimp [X]; ring
  have h3X : 3 ^ negOddCount s₁ (16 * c₀ + 1) * (3 * (2 ^ (B + 4 - s₁) * M)) = 3 * X := by
    dsimp [X]; ring
  rw [h2X, h3X, fastStep_two_sub_one X hX]

theorem negShadowFour_upper_meet {B M c₀ s₂ : ℕ}
    (hM : 0 < M) (hc₀ : c₀ < 2 ^ (B + 1) * M) (hs₂ : s₂ ≤ B + 5)
    (hn₂ : negStep^[s₂] (32 * c₀ + 1) = 1) :
    shortcutStep^[s₂] (8 * (4 * (2 ^ B * (3 * M) - c₀)) - 1) =
      shortcutStep^[s₂ + 1] (8 * (4 * (2 ^ B * (2 * M) - c₀)) - 1) := by
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  have h2m : 2 ^ B * (2 * M) = 2 * (2 ^ B * M) := by ring
  have h3m : 2 ^ B * (3 * M) = 3 * (2 ^ B * M) := by ring
  have h1m : 2 ^ (B + 1) * M = 2 * (2 ^ B * M) := by rw [pow_succ]; ring
  have hc2 : c₀ < 2 ^ B * (2 * M) := by omega
  have hc3 : c₀ < 2 ^ B * (3 * M) := by omega
  have hpowS : 2 ^ (B + 5) = 2 ^ s₂ * 2 ^ (B + 5 - s₂) := by
    rw [← pow_add, show s₂ + (B + 5 - s₂) = B + 5 by omega]
  have hEqR : 2 ^ s₂ * (2 * (2 ^ (B + 5 - s₂) * M)) = 32 * (2 ^ B * (2 * M)) := by
    calc 2 ^ s₂ * (2 * (2 ^ (B + 5 - s₂) * M))
        = (2 ^ s₂ * 2 ^ (B + 5 - s₂)) * (2 * M) := by ring
      _ = 2 ^ (B + 5) * (2 * M) := by rw [← hpowS]
      _ = 32 * (2 ^ B * (2 * M)) := by rw [pow_add]; ring
  have hEqL : 2 ^ s₂ * (3 * (2 ^ (B + 5 - s₂) * M)) = 32 * (2 ^ B * (3 * M)) := by
    calc 2 ^ s₂ * (3 * (2 ^ (B + 5 - s₂) * M))
        = (2 ^ s₂ * 2 ^ (B + 5 - s₂)) * (3 * M) := by ring
      _ = 2 ^ (B + 5) * (3 * M) := by rw [← hpowS]
      _ = 32 * (2 ^ B * (3 * M)) := by rw [pow_add]; ring
  have hL : 8 * (4 * (2 ^ B * (3 * M) - c₀)) - 1 =
      2 ^ s₂ * (3 * (2 ^ (B + 5 - s₂) * M)) - (32 * c₀ + 1) := by
    rw [hEqL]; omega
  have hR : 8 * (4 * (2 ^ B * (2 * M) - c₀)) - 1 =
      2 ^ s₂ * (2 * (2 ^ (B + 5 - s₂) * M)) - (32 * c₀ + 1) := by
    rw [hEqR]; omega
  have hleR : 32 * c₀ + 1 ≤ 2 ^ s₂ * (2 * (2 ^ (B + 5 - s₂) * M)) := by rw [hEqR]; omega
  have hleL : 32 * c₀ + 1 ≤ 2 ^ s₂ * (3 * (2 ^ (B + 5 - s₂) * M)) := by rw [hEqL]; omega
  rw [hL, hR, show s₂ + 1 = 1 + s₂ by omega, Function.iterate_add_apply, Function.iterate_one]
  rw [(iterate_sub_pow_two s₂ _ _ (by omega) hleL).1,
    (iterate_sub_pow_two s₂ _ _ (by omega) hleR).1, hn₂]
  set X := 3 ^ negOddCount s₂ (32 * c₀ + 1) * (2 ^ (B + 5 - s₂) * M)
  have hX : 0 < X := Nat.mul_pos (pow_pos (by norm_num) _) (Nat.mul_pos (pow_pos (by norm_num) _) hM)
  have h2X : 3 ^ negOddCount s₂ (32 * c₀ + 1) * (2 * (2 ^ (B + 5 - s₂) * M)) = 2 * X := by
    dsimp [X]; ring
  have h3X : 3 ^ negOddCount s₂ (32 * c₀ + 1) * (3 * (2 ^ (B + 5 - s₂) * M)) = 3 * X := by
    dsimp [X]; ring
  rw [h2X, h3X, fastStep_two_sub_one X hX]

/-- `NegShadowFour` transfers the link `G P w` to `G P g` with `4 ∣ g` and `0 < g < w`. -/
theorem negShadowFour_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {w : ℕ} (h : NegShadowFour w) :
    ∃ g, 0 < g ∧ g < w ∧ 4 ∣ g ∧ (G P w ↔ G P g) := by
  obtain ⟨B, M, c₀, s₁, s₂, hM, _hc₀pos, hc₀, hs₁, hs₂, rfl, hn₁, hn₂⟩ := h
  have h2m : 2 ^ B * (2 * M) = 2 * (2 ^ B * M) := by ring
  have h3m : 2 ^ B * (3 * M) = 3 * (2 ^ B * M) := by ring
  have h1m : 2 ^ (B + 1) * M = 2 * (2 ^ B * M) := by rw [pow_succ]; ring
  have hBM : 0 < 2 ^ B * M := Nat.mul_pos (pow_pos (by norm_num) _) hM
  refine ⟨4 * (2 ^ B * (2 * M) - c₀), by omega, by omega, dvd_mul_right 4 _, ?_⟩
  have lo : P (4 * (4 * (2 ^ B * (3 * M) - c₀)) - 1) ↔
      P (4 * (4 * (2 ^ B * (2 * M) - c₀)) - 1) := by
    calc P (4 * (4 * (2 ^ B * (3 * M) - c₀)) - 1)
        ↔ P (shortcutStep^[s₁] (4 * (4 * (2 ^ B * (3 * M) - c₀)) - 1)) :=
            OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[s₁ + 1] (4 * (4 * (2 ^ B * (2 * M) - c₀)) - 1)) := by
            rw [negShadowFour_lower_meet hM hc₀ hs₁ hn₁]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  have hi : P (8 * (4 * (2 ^ B * (3 * M) - c₀)) - 1) ↔
      P (8 * (4 * (2 ^ B * (2 * M) - c₀)) - 1) := by
    calc P (8 * (4 * (2 ^ B * (3 * M) - c₀)) - 1)
        ↔ P (shortcutStep^[s₂] (8 * (4 * (2 ^ B * (3 * M) - c₀)) - 1)) :=
            OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[s₂ + 1] (8 * (4 * (2 ^ B * (2 * M) - c₀)) - 1)) := by
            rw [negShadowFour_upper_meet hM hc₀ hs₂ hn₂]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  unfold G
  rw [lo, hi]

/-- The strictly smaller residual link set: `E_G ∩ 4ℕ` minus both shadow families. -/
def EG4OffShadows (w : ℕ) : Prop :=
  EG w ∧ 4 ∣ w ∧ ¬ PosShadowFour w ∧ ¬ NegShadowFour w

/-- The link on `EG4OffShadows` gives the link at every positive multiple of four. -/
theorem links_of_EG_four_off_shadows {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, EG4OffShadows w → G P w) : ∀ w, 0 < w → 4 ∣ w → G P w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw h4
    by_cases h3 : 3 ∣ w
    · obtain ⟨q, rfl⟩ := h3
      exact (link_two_three inv q (by omega)).mpr (ih (2 * q) (by omega) (by omega) (by omega))
    · by_cases hmeet : ∃ t, shortcutStep^[t] (4 * w - 1) = shortcutStep^[t + 1] (8 * w - 1)
      · obtain ⟨t, ht⟩ := hmeet
        exact (meet_iff inv w t ht).mp
      · obtain ⟨a, m, hm, hw'⟩ := Nat.exists_eq_two_pow_mul_odd (n := w) (by omega)
        have hm' : m % 2 = 1 := Nat.odd_iff.mp hm
        have hodd : (3 ^ a * m) % 2 = 1 :=
          Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul hm)
        rcases (by omega : (3 ^ a * m) % 4 = 1 ∨ (3 ^ a * m) % 4 = 3) with h1 | h3'
        · by_cases hp : PosShadowFour w
          · obtain ⟨g, hgpos, hglt, hg4, hiff⟩ := posShadowFour_transfer inv hp
            exact hiff.mpr (ih g hglt hgpos hg4)
          · by_cases hn : NegShadowFour w
            · obtain ⟨g, hgpos, hglt, hg4, hiff⟩ := negShadowFour_transfer inv hn
              exact hiff.mpr (ih g hglt hgpos hg4)
            · exact rule w ⟨⟨hw, h3, ⟨a, m, hm', h1, hw'⟩, fun t ht => hmeet ⟨t, ht⟩⟩, h4, hp, hn⟩
        · subst hw'
          exact (link_free inv hm' h3').mp

/-- **Collatz ⇔ the one-step link on `EG4OffShadows`.** -/
theorem collatz_iff_link_on_EG_four_off_shadows :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG4OffShadows w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro H w hE _
    exact H _ (by have := hE.1.1; omega)
  · intro H
    rw [ForwardLinkOnEGFour.collatz_iff_link_on_EG_four]
    intro w hE h4
    exact links_of_EG_four_off_shadows TowerJumpLevelFour.reaches_invariant H w hE.1 h4

/-! ### Lean-checked strictness inside `E_G ∩ 4ℕ` -/

private theorem step_chain {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

theorem fastStep_iter_one_ne_two (d : ℕ) :
    (fastStep^[d] 1 = 1 ∧ fastStep^[d] 2 = 2) ∨
      (fastStep^[d] 1 = 2 ∧ fastStep^[d] 2 = 1) := by
  induction d with
  | zero => left; exact ⟨rfl, rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · left; rw [h1, h2]; exact ⟨rfl, rfl⟩

theorem no_offset_one_of_phase {w K : ℕ}
    (hx : fastStep^[K] (4 * w - 1) = 1)
    (hy : fastStep^[K + 1] (8 * w - 1) = 2) :
    ∀ t, shortcutStep^[t] (4 * w - 1) ≠ shortcutStep^[t + 1] (8 * w - 1) := by
  intro t ht
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast] at ht
  by_cases hle : t ≤ K
  · have h1 := congrArg (fastStep^[K - t]) ht
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show K - t + t = K by omega, show K - t + (t + 1) = K + 1 by omega, hx, hy] at h1
    omega
  · have h1 : fastStep^[t - K] 1 = fastStep^[t - K] 2 := by
      rw [← hx, ← hy, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show t - K + K = t by omega, show t - K + (K + 1) = t + 1 by omega]
      exact ht
    rcases fastStep_iter_one_ne_two (t - K) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

private theorem pos_wit_L : fastStep^[130] 240518171919 = 1 := by
  have c1 : fastStep^[10] 240518171919 = 57076089626 := rfl
  have c2 : fastStep^[20] 240518171919 = 501645319 := step_chain rfl c1 (show fastStep^[10] 57076089626 = 501645319 from rfl)
  have c3 : fastStep^[30] 240518171919 = 119042786 := step_chain rfl c2 (show fastStep^[10] 501645319 = 119042786 from rfl)
  have c4 : fastStep^[40] 240518171919 = 3138824 := step_chain rfl c3 (show fastStep^[10] 119042786 = 3138824 from rfl)
  have c5 : fastStep^[50] 240518171919 = 248287 := step_chain rfl c4 (show fastStep^[10] 3138824 = 248287 from rfl)
  have c6 : fastStep^[60] 240518171919 = 1590839 := step_chain rfl c5 (show fastStep^[10] 248287 = 1590839 from rfl)
  have c7 : fastStep^[70] 240518171919 = 10192877 := step_chain rfl c6 (show fastStep^[10] 1590839 = 10192877 from rfl)
  have c8 : fastStep^[80] 240518171919 = 7256456 := step_chain rfl c7 (show fastStep^[10] 10192877 = 7256456 from rfl)
  have c9 : fastStep^[90] 240518171919 = 191333 := step_chain rfl c8 (show fastStep^[10] 7256456 = 191333 from rfl)
  have c10 : fastStep^[100] 240518171919 = 5045 := step_chain rfl c9 (show fastStep^[10] 191333 = 5045 from rfl)
  have c11 : fastStep^[110] 240518171919 = 400 := step_chain rfl c10 (show fastStep^[10] 5045 = 400 from rfl)
  have c12 : fastStep^[120] 240518171919 = 11 := step_chain rfl c11 (show fastStep^[10] 400 = 11 from rfl)
  have c13 : fastStep^[130] 240518171919 = 1 := step_chain rfl c12 (show fastStep^[10] 11 = 1 from rfl)
  exact c13

private theorem pos_wit_U : fastStep^[131] 481036343839 = 2 := by
  have c1 : fastStep^[10] 481036343839 = 1027369613260 := rfl
  have c2 : fastStep^[20] 481036343839 = 243799625024 := step_chain rfl c1 (show fastStep^[10] 1027369613260 = 243799625024 from rfl)
  have c3 : fastStep^[30] 481036343839 = 714256714 := step_chain rfl c2 (show fastStep^[10] 243799625024 = 714256714 from rfl)
  have c4 : fastStep^[40] 481036343839 = 508489406 := step_chain rfl c3 (show fastStep^[10] 714256714 = 508489406 from rfl)
  have c5 : fastStep^[50] 481036343839 = 120666920 := step_chain rfl c4 (show fastStep^[10] 508489406 = 120666920 from rfl)
  have c6 : fastStep^[60] 481036343839 = 3181648 := step_chain rfl c5 (show fastStep^[10] 120666920 = 3181648 from rfl)
  have c7 : fastStep^[70] 481036343839 = 27964 := step_chain rfl c6 (show fastStep^[10] 3181648 = 27964 from rfl)
  have c8 : fastStep^[80] 481036343839 = 6637 := step_chain rfl c7 (show fastStep^[10] 27964 = 6637 from rfl)
  have c9 : fastStep^[90] 481036343839 = 1576 := step_chain rfl c8 (show fastStep^[10] 6637 = 1576 from rfl)
  have c10 : fastStep^[100] 481036343839 = 14 := step_chain rfl c9 (show fastStep^[10] 1576 = 14 from rfl)
  have c11 : fastStep^[110] 481036343839 = 4 := step_chain rfl c10 (show fastStep^[10] 14 = 4 from rfl)
  have c12 : fastStep^[120] 481036343839 = 1 := step_chain rfl c11 (show fastStep^[10] 4 = 1 from rfl)
  have c13 : fastStep^[130] 481036343839 = 1 := step_chain rfl c12 (show fastStep^[10] 1 = 1 from rfl)
  have c14 : fastStep^[131] 481036343839 = 2 := step_chain rfl c13 (show fastStep^[1] 1 = 2 from rfl)
  exact c14

private theorem pos_seed_1 : fastStep^[30] 3343 = 2 :=
  step_chain rfl (show fastStep^[20] 3343 = 7 from rfl) (show fastStep^[10] 7 = 2 from rfl)

private theorem pos_seed_2 : fastStep^[34] 6687 = 2 :=
  step_chain rfl (show fastStep^[20] 6687 = 3392 from rfl) (show fastStep^[14] 3392 = 2 from rfl)

/-- Strictness witness for `PosShadowFour`: `w = 60129542980 = 4 * (2^31 * 7 + 209) ∈ E_G ∩ 4ℕ`. -/
theorem strict_posShadowFour : ∃ w, EG w ∧ 4 ∣ w ∧ PosShadowFour w := by
  refine ⟨60129542980, ?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨2, 15032385745, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 130) pos_wit_L pos_wit_U
  · refine ⟨31, 7, 209, 30, 34, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · right; rw [iterate_shortcutStep_eq_fast]; exact pos_seed_1
    · right; rw [iterate_shortcutStep_eq_fast]; exact pos_seed_2

private theorem neg_wit_L : fastStep^[216] 1055531162479375 = 1 := by
  have c1 : fastStep^[10] 1055531162479375 = 83494164219560 := rfl
  have c2 : fastStep^[20] 1055531162479375 = 244611809237 := step_chain rfl c1 (show fastStep^[10] 83494164219560 = 244611809237 from rfl)
  have c3 : fastStep^[30] 1055531162479375 = 19349176319 := step_chain rfl c2 (show fastStep^[10] 244611809237 = 19349176319 from rfl)
  have c4 : fastStep^[40] 1055531162479375 = 1115771008319 := step_chain rfl c3 (show fastStep^[10] 19349176319 = 1115771008319 from rfl)
  have c5 : fastStep^[50] 1055531162479375 = 7148997642176 := step_chain rfl c4 (show fastStep^[10] 1115771008319 = 7148997642176 from rfl)
  have c6 : fastStep^[60] 1055531162479375 = 565496883809 := step_chain rfl c5 (show fastStep^[10] 7148997642176 = 565496883809 from rfl)
  have c7 : fastStep^[70] 1055531162479375 = 134195061295 := step_chain rfl c6 (show fastStep^[10] 565496883809 = 134195061295 from rfl)
  have c8 : fastStep^[80] 1055531162479375 = 859818161294 := step_chain rfl c7 (show fastStep^[10] 134195061295 = 859818161294 from rfl)
  have c9 : fastStep^[90] 1055531162479375 = 612116640220 := step_chain rfl c8 (show fastStep^[10] 859818161294 = 612116640220 from rfl)
  have c10 : fastStep^[100] 1055531162479375 = 48419382674 := step_chain rfl c9 (show fastStep^[10] 612116640220 = 48419382674 from rfl)
  have c11 : fastStep^[110] 1055531162479375 = 3830048825 := step_chain rfl c10 (show fastStep^[10] 48419382674 = 3830048825 from rfl)
  have c12 : fastStep^[120] 1055531162479375 = 908888540 := step_chain rfl c11 (show fastStep^[10] 3830048825 = 908888540 from rfl)
  have c13 : fastStep^[130] 1055531162479375 = 71894504 := step_chain rfl c12 (show fastStep^[10] 908888540 = 71894504 from rfl)
  have c14 : fastStep^[140] 1055531162479375 = 5686969 := step_chain rfl c13 (show fastStep^[10] 71894504 = 5686969 from rfl)
  have c15 : fastStep^[150] 1055531162479375 = 1349545 := step_chain rfl c14 (show fastStep^[10] 5686969 = 1349545 from rfl)
  have c16 : fastStep^[160] 1055531162479375 = 8646851 := step_chain rfl c15 (show fastStep^[10] 1349545 = 8646851 from rfl)
  have c17 : fastStep^[170] 1055531162479375 = 2051939 := step_chain rfl c16 (show fastStep^[10] 8646851 = 2051939 from rfl)
  have c18 : fastStep^[180] 1055531162479375 = 54104 := step_chain rfl c17 (show fastStep^[10] 2051939 = 54104 from rfl)
  have c19 : fastStep^[190] 1055531162479375 = 12842 := step_chain rfl c18 (show fastStep^[10] 54104 = 12842 from rfl)
  have c20 : fastStep^[200] 1055531162479375 = 113 := step_chain rfl c19 (show fastStep^[10] 12842 = 113 from rfl)
  have c21 : fastStep^[210] 1055531162479375 = 1 := step_chain rfl c20 (show fastStep^[10] 113 = 1 from rfl)
  have c22 : fastStep^[216] 1055531162479375 = 1 := step_chain rfl c21 (show fastStep^[6] 1 = 1 from rfl)
  exact c22

private theorem neg_wit_U : fastStep^[217] 2111062324958751 = 2 := by
  have c1 : fastStep^[10] 2111062324958751 = 4508684867856241 := rfl
  have c2 : fastStep^[20] 2111062324958751 = 356644017867536 := step_chain rfl c1 (show fastStep^[10] 4508684867856241 = 356644017867536 from rfl)
  have c3 : fastStep^[30] 2111062324958751 = 3134566563289 := step_chain rfl c2 (show fastStep^[10] 356644017867536 = 3134566563289 from rfl)
  have c4 : fastStep^[40] 2111062324958751 = 247949112917 := step_chain rfl c3 (show fastStep^[10] 3134566563289 = 247949112917 from rfl)
  have c5 : fastStep^[50] 2111062324958751 = 6537720752 := step_chain rfl c4 (show fastStep^[10] 247949112917 = 6537720752 from rfl)
  have c6 : fastStep^[60] 2111062324958751 = 517143928 := step_chain rfl c5 (show fastStep^[10] 6537720752 = 517143928 from rfl)
  have c7 : fastStep^[70] 2111062324958751 = 122720680 := step_chain rfl c6 (show fastStep^[10] 517143928 = 122720680 from rfl)
  have c8 : fastStep^[80] 2111062324958751 = 1078600 := step_chain rfl c7 (show fastStep^[10] 122720680 = 1078600 from rfl)
  have c9 : fastStep^[90] 2111062324958751 = 767879 := step_chain rfl c8 (show fastStep^[10] 1078600 = 767879 from rfl)
  have c10 : fastStep^[100] 2111062324958751 = 182222 := step_chain rfl c9 (show fastStep^[10] 767879 = 182222 from rfl)
  have c11 : fastStep^[110] 2111062324958751 = 129728 := step_chain rfl c10 (show fastStep^[10] 182222 = 129728 from rfl)
  have c12 : fastStep^[120] 2111062324958751 = 3422 := step_chain rfl c11 (show fastStep^[10] 129728 = 3422 from rfl)
  have c13 : fastStep^[130] 2111062324958751 = 2438 := step_chain rfl c12 (show fastStep^[10] 3422 = 2438 from rfl)
  have c14 : fastStep^[140] 2111062324958751 = 580 := step_chain rfl c13 (show fastStep^[10] 2438 = 580 from rfl)
  have c15 : fastStep^[150] 2111062324958751 = 47 := step_chain rfl c14 (show fastStep^[10] 580 = 47 from rfl)
  have c16 : fastStep^[160] 2111062324958751 = 103 := step_chain rfl c15 (show fastStep^[10] 47 = 103 from rfl)
  have c17 : fastStep^[170] 2111062324958751 = 668 := step_chain rfl c16 (show fastStep^[10] 103 = 668 from rfl)
  have c18 : fastStep^[180] 2111062324958751 = 479 := step_chain rfl c17 (show fastStep^[10] 668 = 479 from rfl)
  have c19 : fastStep^[190] 2111062324958751 = 3077 := step_chain rfl c18 (show fastStep^[10] 479 = 3077 from rfl)
  have c20 : fastStep^[200] 2111062324958751 = 244 := step_chain rfl c19 (show fastStep^[10] 3077 = 244 from rfl)
  have c21 : fastStep^[210] 2111062324958751 = 20 := step_chain rfl c20 (show fastStep^[10] 244 = 20 from rfl)
  have c22 : fastStep^[217] 2111062324958751 = 2 := step_chain rfl c21 (show fastStep^[7] 20 = 2 from rfl)
  exact c22

private theorem neg_seed_1 : negStep^[27] 185585 = 1 :=
  step_chain rfl (show negStep^[20] 185585 = 43 from rfl) (show negStep^[7] 43 = 1 from rfl)

private theorem neg_seed_2 : negStep^[47] 371169 = 1 := by
  have c1 : negStep^[20] 371169 = 62704 := rfl
  have c2 : negStep^[40] 371169 = 43 := step_chain rfl c1 (show negStep^[20] 62704 = 43 from rfl)
  exact step_chain rfl c2 (show negStep^[7] 43 = 1 from rfl)

/-- Strictness witness for `NegShadowFour`: `w = 263882790619844 = 4 * (2^42 * 15 - 11599) ∈ E_G ∩ 4ℕ`. -/
theorem strict_negShadowFour : ∃ w, EG w ∧ 4 ∣ w ∧ NegShadowFour w := by
  refine ⟨263882790619844, ?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨2, 65970697654961, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 216) neg_wit_L neg_wit_U
  · exact ⟨42, 5, 11599, 27, 47, by decide, by decide, by decide, by decide, by decide,
      by decide, neg_seed_1, neg_seed_2⟩

#print axioms collatz_iff_link_on_EG_four_off_shadows
#print axioms strict_posShadowFour
#print axioms strict_negShadowFour

end CollatzConjecture.ForwardLinkOnEGFourShadows
