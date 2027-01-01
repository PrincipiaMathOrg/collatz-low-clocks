import Mathlib
import Collatz.Community.Ledger.OrbitRunChain

/-!
# (U′) for segments that start and end at run starts (n-8b5095fe8f)

`T = shortcutStep`, `δ = log₂ 3`. For `y` odd and `N > 0` with `T^{N-1} y` even and `T^N y` odd
(the segment `[0, N)` is a union of complete runs, each odd stretch followed by halvings),
`odds N y ≤ (δ^{runs N y} - 1)/(δ - 1) · log₂(y + 1)`, where `odds` counts odd values and `runs`
counts odd-to-even switches. For a positive cycle `T^p x = x` with `x` its minimum, `x` is odd and
`T^{p-1} x` is even, so this is (U′) with `K = odds p x` and `m = runs p x`.
-/

namespace CollatzConjecture.SegmentRunChain

open Function Finset Real

/-- Odd-to-even switch indicator. -/
def sw (z : ℕ) : ℕ := if z % 2 = 1 ∧ shortcutStep z % 2 = 0 then 1 else 0

def odds (N y : ℕ) : ℕ := ∑ i ∈ range N, shortcutStep^[i] y % 2
def runs (N y : ℕ) : ℕ := ∑ i ∈ range N, sw (shortcutStep^[i] y)

theorem sum_shift (g : ℕ → ℕ) (a b y : ℕ) :
    ∑ i ∈ range (a + b), g (shortcutStep^[i] y) =
      ∑ i ∈ range a, g (shortcutStep^[i] y) +
        ∑ i ∈ range b, g (shortcutStep^[i] (shortcutStep^[a] y)) := by
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← iterate_add_apply, add_comm]

/-- A run of `k ≥ 1` odd values then even values up to date `l`: `odds l y = k`, `runs l y = 1`. -/
theorem first_run (y k l : ℕ) (hk : 1 ≤ k) (hkl : k < l)
    (hodd : ∀ i < k, shortcutStep^[i] y % 2 = 1)
    (hev : ∀ i, k ≤ i → i < l → shortcutStep^[i] y % 2 = 0) :
    odds l y = k ∧ runs l y = 1 := by
  constructor
  · unfold odds
    rw [show l = k + (l - k) by omega, sum_range_add]
    have h1 : ∑ i ∈ range k, shortcutStep^[i] y % 2 = ∑ _i ∈ range k, 1 :=
      sum_congr rfl fun i hi => hodd i (mem_range.mp hi)
    have h2 : ∑ i ∈ range (l - k), shortcutStep^[k + i] y % 2 = ∑ _i ∈ range (l - k), 0 :=
      sum_congr rfl fun i hi => hev (k + i) (by omega) (by have := mem_range.mp hi; omega)
    rw [h1, h2]; simp
  · unfold runs
    have term : ∀ i ∈ range l, sw (shortcutStep^[i] y) = if i = k - 1 then 1 else 0 := by
      intro i hi
      have hi' := mem_range.mp hi
      unfold sw
      rw [← iterate_succ_apply' shortcutStep i y]
      by_cases e : i = k - 1
      · rw [if_pos e, if_pos ⟨hodd i (by omega), hev (i + 1) (by omega) (by omega)⟩]
      · rw [if_neg e]
        by_cases h : i + 1 < k
        · rw [if_neg]; intro ⟨_, b⟩
          have hb : shortcutStep^[i + 1] y % 2 = 0 := b
          have := hodd (i + 1) h; omega
        · rw [if_neg]; intro ⟨a, _⟩; have := hev i (by omega) hi'; omega
    rw [sum_congr rfl term, sum_ite_eq' (range l) (k - 1) (fun _ => 1)]
    simp only [mem_range]; rw [if_pos (by omega)]

theorem segment_chain : ∀ (N y : ℕ), y % 2 = 1 → 0 < N →
    shortcutStep^[N] y % 2 = 1 → shortcutStep^[N - 1] y % 2 = 0 →
    (odds N y : ℝ) ≤ (Real.logb 2 3 ^ runs N y - 1) / (Real.logb 2 3 - 1) *
      Real.logb 2 ((y : ℝ) + 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro y hy hN hend hpen
  set δ := Real.logb 2 3
  have hδ : 1 < δ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have ex1 : ∃ k, shortcutStep^[k] y % 2 = 0 := ⟨N - 1, hpen⟩
  set k := Nat.find ex1 with hkdef
  have hkev : shortcutStep^[k] y % 2 = 0 := Nat.find_spec ex1
  have hkodd : ∀ i < k, shortcutStep^[i] y % 2 = 1 := fun i hi => by
    have := Nat.find_min ex1 hi; omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hkev; simp at hkev; omega
    · exact h0
  have hkN : k ≤ N - 1 := Nat.find_min' ex1 hpen
  have ex2 : ∃ l, k < l ∧ shortcutStep^[l] y % 2 = 1 := ⟨N, by omega, hend⟩
  set l := Nat.find ex2 with hldef
  have hl := Nat.find_spec ex2
  have hlN : l ≤ N := Nat.find_min' ex2 ⟨by omega, hend⟩
  have hev : ∀ i, k ≤ i → i < l → shortcutStep^[i] y % 2 = 0 := by
    intro i h1 h2
    rcases Nat.lt_or_ge k i with h | h
    · have := Nat.find_min ex2 h2; push_neg at this; have := this h; omega
    · have : i = k := by omega
      rw [this]; exact hkev
  obtain ⟨hodds, hruns⟩ := first_run y k l hk1 hl.1 hkodd hev
  -- the run step
  obtain ⟨h, hh, he⟩ := RunDecomp.run_decomp k y hkodd hkev
  have L0 : (0 : ℝ) ≤ Real.logb 2 ((y : ℝ) + 1) := by
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ y := by positivity
    linarith
  have kle : (k : ℝ) ≤ Real.logb 2 ((y : ℝ) + 1) := by
    have s := OddRunExact.start_ge k h (by omega)
    rw [← he] at s
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast s
  set y' := shortcutStep^[l] y
  have mono : y' ≤ shortcutStep^[k + 1] (2 ^ k * h - 1) := by
    rw [← he]
    have hm := OrbitRunChain.halvings_mono y (k + 1) (l - (k + 1))
      (fun s h1 h2 => hev s (by omega) (by omega))
    rw [show k + 1 + (l - (k + 1)) = l by omega] at hm
    exact hm
  have b := RunStepOrbit.orbit_step_le k h y' hh mono
  rw [← he] at b
  have e := RunChainBound.succ_le b (RunChainBound.rpow_ge_two (by omega))
  have step : Real.logb 2 ((y' : ℝ) + 1) ≤ δ * Real.logb 2 ((y : ℝ) + 1) :=
    calc Real.logb 2 ((y' : ℝ) + 1) ≤ Real.logb 2 (((y : ℝ) + 1) ^ δ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) e
      _ = δ * Real.logb 2 ((y : ℝ) + 1) := Real.logb_rpow_eq_mul_logb_of_pos (by positivity)
  -- split the segment at l
  have so : odds N y = k + odds (N - l) y' := by
    unfold odds; rw [show N = l + (N - l) by omega, sum_shift (fun z => z % 2)]
    unfold odds at hodds; rw [hodds]; simp only [y', Nat.add_sub_cancel_left]
  have sr : runs N y = 1 + runs (N - l) y' := by
    unfold runs; rw [show N = l + (N - l) by omega, sum_shift sw]
    unfold runs at hruns; rw [hruns]; simp only [y', Nat.add_sub_cancel_left]
  rw [so, sr]
  rcases Nat.eq_or_lt_of_le hlN with hlN' | hlN'
  · -- the segment is one run
    rw [hlN', Nat.sub_self]
    simp only [odds, runs, range_zero, sum_empty, Nat.add_zero, Nat.cast_zero, pow_one]
    rw [div_self (by linarith), one_mul]; exact kle
  · have hrest := ih (N - l) (by omega) y' hl.2 (by omega)
      (by show shortcutStep^[N - l] (shortcutStep^[l] y) % 2 = 1
          rw [← iterate_add_apply, show N - l + l = N by omega]; exact hend)
      (by show shortcutStep^[N - l - 1] (shortcutStep^[l] y) % 2 = 0
          rw [← iterate_add_apply, show N - l - 1 + l = N - 1 by omega]; exact hpen)
    set m := runs (N - l) y'
    have c0 : 0 ≤ (δ ^ m - 1) / (δ - 1) := by
      apply div_nonneg _ (by linarith)
      have : 1 ≤ δ ^ m := one_le_pow₀ hδ.le
      linarith
    push_cast
    calc (k : ℝ) + (odds (N - l) y' : ℝ)
        ≤ Real.logb 2 ((y : ℝ) + 1) + (δ ^ m - 1) / (δ - 1) * Real.logb 2 ((y' : ℝ) + 1) :=
          add_le_add kle hrest
      _ ≤ Real.logb 2 ((y : ℝ) + 1) + (δ ^ m - 1) / (δ - 1) * (δ * Real.logb 2 ((y : ℝ) + 1)) := by
          gcongr
      _ = (δ ^ (1 + m) - 1) / (δ - 1) * Real.logb 2 ((y : ℝ) + 1) := by
          have : δ - 1 ≠ 0 := by linarith
          field_simp
          ring

end CollatzConjecture.SegmentRunChain
