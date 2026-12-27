import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analogue discrepancy bound `1/W + 3^(-s)`

Part lean-dfee106a49fd, from n-2ef7887b94. This is a **scaled analogue only**: it says nothing
about genuine Fits, actual payments or the prescribed trits of the real problem.

For a lift `w < 3^M`, the high part `h(w) = ⌊w / 3^(M-s)⌋ ∈ [0, 3^s)` is its top `s` trits, and the
analogue excess is `R_a(w) = lo + (h(w) mod W)`. Then for every `R`
`#{w < 3^M : R_a(w) = R} / 3^M ≤ 1/W + 3^(-s)` (`analogue_discrepancy`).

The proof is exact counting:
* `card_filter_div`: `#{w < A B : P (w / A)} = A · #{h < B : P h}`.
* `card_mod_eq_le`, `le_card_mod_eq`: each residue class mod `W` holds `⌊B/W⌋` or `⌊B/W⌋ + 1` values
  `h < B`.
* `fiber_fraction_le`: hence each fibre has density `≤ 1/W + 1/B`. The lower bound
  `fiber_card_ge` gives near-equidistribution.

`scaled_analogue` instantiates the design of n-2ef7887b94: `s = ⌈M/2⌉`, `lo = ⌊1.523 M⌋ + 1` and
`W = 2^(M/2) - lo + 1`, assuming `lo ≤ 2^(M/2)`. For example `M = 12` gives `W = 46`.
-/

namespace CollatzConjecture.AnalogueDiscrepancy

open Finset

/-- Each high part has exactly `A` lifts: `#{w < A B : P (w / A)} = A · #{h < B : P h}`. -/
theorem card_filter_div (A : ℕ) (hA : 0 < A) (P : ℕ → Prop) [DecidablePred P] (B : ℕ) :
    ((range (A * B)).filter (fun w => P (w / A))).card = A * ((range B).filter P).card := by
  simp only [card_filter]
  induction B with
  | zero => simp
  | succ B ih =>
      rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      have hc : ∀ x ∈ range A,
          (if P ((A * B + x) / A) then 1 else 0) = (if P B then 1 else 0) := by
        intro x hx
        rw [Nat.mul_add_div hA, Nat.div_eq_of_lt (mem_range.mp hx), Nat.add_zero]
      rw [sum_congr rfl hc, sum_const, card_range, smul_eq_mul]

/-- A residue class mod `W` contains at most `⌊B/W⌋ + 1` values below `B`. -/
theorem card_mod_eq_le (B W r : ℕ) (hW : 0 < W) :
    ((range B).filter (fun h => h % W = r)).card ≤ B / W + 1 := by
  calc ((range B).filter (fun h => h % W = r)).card
      ≤ ((range (B / W + 1)).image (fun k => r + W * k)).card := by
        apply card_le_card
        intro h hh
        rw [mem_filter, mem_range] at hh
        rw [mem_image]
        refine ⟨h / W, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hh.1.le)), ?_⟩
        rw [← hh.2]
        exact Nat.mod_add_div h W
    _ ≤ (range (B / W + 1)).card := card_image_le
    _ = B / W + 1 := card_range _

/-- A residue class `r < W` contains at least `⌊B/W⌋` values below `B`. -/
theorem le_card_mod_eq (B W r : ℕ) (hr : r < W) :
    B / W ≤ ((range B).filter (fun h => h % W = r)).card := by
  have hW : 0 < W := by omega
  calc B / W = ((range (B / W)).image (fun k => r + W * k)).card := by
        rw [card_image_of_injective _ (fun a b hab => by simpa [hW.ne'] using hab), card_range]
    _ ≤ _ := by
        apply card_le_card
        intro h hh
        rw [mem_image] at hh
        obtain ⟨k, hk, rfl⟩ := hh
        rw [mem_range] at hk
        rw [mem_filter, mem_range]
        constructor
        · have h1 : W * (k + 1) ≤ W * (B / W) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hk)
          have h2 : W * (B / W) ≤ B := Nat.mul_div_le B W
          nlinarith
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem fiber_card_le (A B W r : ℕ) (hA : 0 < A) (hW : 0 < W) :
    ((range (A * B)).filter (fun w => (w / A) % W = r)).card ≤ A * (B / W + 1) := by
  rw [card_filter_div A hA (fun h => h % W = r) B]
  exact Nat.mul_le_mul_left _ (card_mod_eq_le B W r hW)

theorem fiber_card_ge (A B W r : ℕ) (hA : 0 < A) (hr : r < W) :
    A * (B / W) ≤ ((range (A * B)).filter (fun w => (w / A) % W = r)).card := by
  rw [card_filter_div A hA (fun h => h % W = r) B]
  exact Nat.mul_le_mul_left _ (le_card_mod_eq B W r hr)

/-- Density form: every fibre of `w ↦ (w / A) mod W` on `[0, A B)` has density `≤ 1/W + 1/B`. -/
theorem fiber_fraction_le (A B W r : ℕ) (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) :
    (((range (A * B)).filter (fun w => (w / A) % W = r)).card : ℝ) / ((A : ℝ) * B) ≤
      1 / W + 1 / B := by
  have h := fiber_card_le A B W r hA hW
  have hdiv : ((B / W : ℕ) : ℝ) ≤ (B : ℝ) / W := Nat.cast_div_le
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hc : (((range (A * B)).filter (fun w => (w / A) % W = r)).card : ℝ) ≤
      A * ((B : ℝ) / W + 1) := by
    calc (((range (A * B)).filter (fun w => (w / A) % W = r)).card : ℝ)
        ≤ ((A * (B / W + 1) : ℕ) : ℝ) := by exact_mod_cast h
      _ = A * (((B / W : ℕ) : ℝ) + 1) := by push_cast; ring
      _ ≤ A * ((B : ℝ) / W + 1) := mul_le_mul_of_nonneg_left (by linarith) hAr.le
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * ((B : ℝ) / W + 1) := hc
    _ = (1 / W + 1 / B) * ((A : ℝ) * B) := by field_simp

/-- The analogue excess of n-2ef7887b94: `R_a(w) = lo + (⌊w / 3^(M-s)⌋ mod W)`. -/
def analogueExcess (M s lo W w : ℕ) : ℕ := lo + (w / 3 ^ (M - s)) % W

/-- **Analogue discrepancy bound** (n-2ef7887b94): for every `R`,
`#{w < 3^M : R_a(w) = R} / 3^M ≤ 1/W + 3^(-s)`. -/
theorem analogue_discrepancy (M s lo W R : ℕ) (hs : s ≤ M) (hW : 0 < W) :
    (((range (3 ^ M)).filter (fun w => analogueExcess M s lo W w = R)).card : ℝ) / 3 ^ M ≤
      1 / W + 1 / 3 ^ s := by
  have hsplit : 3 ^ M = 3 ^ (M - s) * 3 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have hsub : (range (3 ^ M)).filter (fun w => analogueExcess M s lo W w = R) ⊆
      (range (3 ^ (M - s) * 3 ^ s)).filter (fun w => (w / 3 ^ (M - s)) % W = R - lo) := by
    intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨by rw [← hsplit]; exact hw.1, ?_⟩
    have h2 := hw.2
    unfold analogueExcess at h2
    generalize (w / 3 ^ (M - s)) % W = t at h2 ⊢
    omega
  have hcard := card_le_card hsub
  have hfrac := fiber_fraction_le (3 ^ (M - s)) (3 ^ s) W (R - lo) (by positivity)
    (by positivity) hW
  have h3 : (0 : ℝ) < 3 ^ M := by positivity
  have hcast : ((3 ^ (M - s) : ℕ) : ℝ) * ((3 ^ s : ℕ) : ℝ) = (3 : ℝ) ^ M := by
    rw [← Nat.cast_mul, ← hsplit]; push_cast; ring
  calc (((range (3 ^ M)).filter (fun w => analogueExcess M s lo W w = R)).card : ℝ) / 3 ^ M
      ≤ (((range (3 ^ (M - s) * 3 ^ s)).filter
          (fun w => (w / 3 ^ (M - s)) % W = R - lo)).card : ℝ) / 3 ^ M :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) h3.le
    _ ≤ 1 / W + 1 / ((3 ^ s : ℕ) : ℝ) := by rw [← hcast]; exact hfrac
    _ = 1 / W + 1 / 3 ^ s := by push_cast; ring

/-- The scaled design of n-2ef7887b94: `s = ⌈M/2⌉`, `lo = ⌊1.523 M⌋ + 1`, `U_a = 2^(M/2)` and
`W = U_a - lo + 1`, assuming the range is nonempty (`lo ≤ U_a`). -/
theorem scaled_analogue (M R : ℕ) (hlo : 1523 * M / 1000 + 1 ≤ 2 ^ (M / 2)) :
    (((range (3 ^ M)).filter (fun w =>
        analogueExcess M ((M + 1) / 2) (1523 * M / 1000 + 1)
          (2 ^ (M / 2) + 1 - (1523 * M / 1000 + 1)) w = R)).card : ℝ) / 3 ^ M ≤
      1 / ((2 ^ (M / 2) + 1 - (1523 * M / 1000 + 1) : ℕ) : ℝ) + 1 / 3 ^ ((M + 1) / 2) :=
  analogue_discrepancy _ _ _ _ _ (by omega) (by omega)

/-- At `M = 12` the scaled range is `(18.276, 64]`, of width `46`. -/
example : 2 ^ (12 / 2) + 1 - (1523 * 12 / 1000 + 1) = 46 := by norm_num

#print axioms card_filter_div
#print axioms card_mod_eq_le
#print axioms le_card_mod_eq
#print axioms fiber_card_le
#print axioms fiber_card_ge
#print axioms fiber_fraction_le
#print axioms analogue_discrepancy
#print axioms scaled_analogue

end CollatzConjecture.AnalogueDiscrepancy
