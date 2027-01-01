import Mathlib
import Collatz.Community.Ledger.LauDefinitionSanity

/-!
# LAU_min from Lau's generalized theorem, as an explicit hypothesis (n-c2677fd210)

`LauGeneralized` is Lau's generalized statement (Challenge/Basic.lean at c2e1f71e5ac8,
definitions from `LauDefinitionSanity`), taken as a hypothesis — nothing is assumed
as an axiom.

`lauMin_of_lau`: for every target `x` coprime to `6`, LAU_min holds at the scales
`N = 2^(j-13125)` with `δ_x = c(x)/2` and an explicit threshold `J`.

Correction to the requested form: `δ_x = c(x)` with `J = 0` does not follow, since the
theorem only gives `⌊c(x) N⌋`, which is `0` while `c(x) N < 1`. Halving `δ` and taking
`J` with `c(x) 2^(J-13125) ≥ 2` absorbs the floor.
-/

namespace LauMinFromLau

open Finset LauDefinitionSanity

-- keep the tetrational constant folded during unification
attribute [local irreducible] collatzDensityDep

open Classical in
/-- Lau's generalized explicit density theorem (both clocks, targets coprime to 6). -/
def LauGeneralized : Prop :=
  ∀ t : ℕ, t.Coprime 6 → ∀ N : ℕ,
    ⌊collatzDensityDep t * N⌋₊ ≤
      ((range N).filter fun n => Odd n ∧
        ReachWithin collatz t n ⌊(10.46 : ℝ) * Real.log (n / t)⌋₊ ∧
        ReachWithin collatzAccel t n ⌊(3.4881 : ℝ) * Real.log (n / t)⌋₊).card

open Classical in
/-- Number of odd `n < N` whose Collatz orbit reaches `x`. -/
noncomputable def reachCount (x N : ℕ) : ℕ :=
  ((range N).filter fun n => Odd n ∧ ∃ r, collatz^[r] n = x).card

/-- LAU_min for target `x` at scales `2^(j-13125)`. -/
def LauMin (x : ℕ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ J : ℕ, ∀ j ≥ J, δ * 2 ^ (j - 13125) ≤ (reachCount x (2 ^ (j - 13125)) : ℝ)

theorem lau_le_reachCount (hL : LauGeneralized) (x : ℕ) (hx : x.Coprime 6) (N : ℕ) :
    ⌊collatzDensityDep x * N⌋₊ ≤ reachCount x N := by
  classical
  refine (hL x hx N).trans ?_
  unfold reachCount
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  obtain ⟨hmem, hodd, ⟨r, _, hr⟩, _⟩ := hn
  exact ⟨hmem, hodd, r, hr⟩

/-- Floor absorption: `⌊c N⌋ ≤ f N` for all `N` gives `(c/2) 2^(j-13125) ≤ f (2^(j-13125))`
for all large `j`. -/
theorem floor_absorb (c : ℝ) (hc : 0 < c) (f : ℕ → ℕ) (hf : ∀ N : ℕ, ⌊c * N⌋₊ ≤ f N) :
    ∃ δ > (0 : ℝ), ∃ J : ℕ, ∀ j ≥ J, δ * 2 ^ (j - 13125) ≤ (f (2 ^ (j - 13125)) : ℝ) := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / c) (by norm_num : (1 : ℝ) < 2)
  refine ⟨c / 2, by positivity, M + 13125, fun j hj => ?_⟩
  have hpow : (2 : ℝ) ^ M ≤ 2 ^ (j - 13125) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : 2 < (2 : ℝ) ^ M * c := (div_lt_iff₀ hc).mp hM
  clear hj
  have hN : 2 ≤ c * (2 : ℝ) ^ (j - 13125) := by
    have h3 := mul_le_mul_of_nonneg_left hpow hc.le
    rw [mul_comm] at h2
    linarith
  have hfl := Nat.lt_floor_add_one (c * ((2 ^ (j - 13125) : ℕ) : ℝ))
  have hle := hf (2 ^ (j - 13125))
  have hle' : (⌊c * ((2 ^ (j - 13125) : ℕ) : ℝ)⌋₊ : ℝ) ≤ (f (2 ^ (j - 13125)) : ℝ) := by
    exact_mod_cast hle
  push_cast at hfl hle'
  linarith

theorem lauMin_of_lau (hL : LauGeneralized) (x : ℕ) (hx : x.Coprime 6) : LauMin x := by
  have hc : 0 < collatzDensityDep x := collatzDensityDep_pos x (pos_of_coprime_six x hx)
  have hf : ∀ N : ℕ, ⌊collatzDensityDep x * N⌋₊ ≤ reachCount x N := lau_le_reachCount hL x hx
  unfold LauMin
  exact floor_absorb (collatzDensityDep x) hc (reachCount x) hf

end LauMinFromLau
