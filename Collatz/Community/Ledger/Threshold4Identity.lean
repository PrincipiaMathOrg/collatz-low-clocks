import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
Threshold-4 exact step-count identity, abstract core
(jackrichardson, notes n-ec82060109 and n-06e8961ac4).

A state is `(β, ε)` with `β = -c / 3^k > 0` and `ε = 3^(-k)` in the
source.  The three moves are

* lower: `β ↦ (3β+1)/2`, `ε ↦ 3ε`   (grade drops by one),
* halve: `β ↦ β/2`, `ε` fixed,
* raise: `β ↦ (3β+1-ε)/2`, `ε` fixed.

For a move list with `G` lowers, `H` halves, `R` raises and total
`S = G + H + R`, put

* `D = Σ` over halves of `log₂((β+2)/(β+1))`  (each term in `(0,1)`),
* `Rho = Σ` over raises of `-log₂(1 - ε/(3(β+1))) ≥ 0`.

Then exactly

  `S = (log₂ 3)(G+R) + D - Rho - log₂((β_f+1)/(β_0+1))`,

so `S ≤ 2G + 62` iff
`(log₂ 3) R + D - Rho ≤ (2 - log₂ 3) G + 62 + log₂((β_f+1)/(β_0+1))`
(the source's `0.41504` is the rounded value of `2 - log₂ 3`).

This is verification/formalization of jackrichardson's identity, not a
new mechanism.  It does not prove the frequency bound on `R` and `D`
for the specific orbit `β_G = c₀ - 3^(-G)`, does not identify the move
list with the threshold-4 strategy orbit or its grade-zero cleanup, and
discharges neither row-314 callback.
-/

namespace Threshold4Identity

/-- The three threshold-4 moves. -/
inductive Move
  | lower
  | halve
  | raise
deriving DecidableEq

open Move

/-- Final `β` after running a move list from `(β, ε)`. -/
noncomputable def finalBeta : List Move → ℝ → ℝ → ℝ
  | [], b, _ => b
  | lower :: ms, b, e => finalBeta ms ((3 * b + 1) / 2) (3 * e)
  | halve :: ms, b, e => finalBeta ms (b / 2) e
  | raise :: ms, b, e => finalBeta ms ((3 * b + 1 - e) / 2) e

/-- Halve deficit `D = Σ log₂((β+2)/(β+1))` over the halves. -/
noncomputable def deficit : List Move → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | lower :: ms, b, e => deficit ms ((3 * b + 1) / 2) (3 * e)
  | halve :: ms, b, e =>
      Real.logb 2 ((b + 2) / (b + 1)) + deficit ms (b / 2) e
  | raise :: ms, b, e => deficit ms ((3 * b + 1 - e) / 2) e

/-- Raise correction `Rho = Σ -log₂(1 - ε/(3(β+1)))` over the raises. -/
noncomputable def rho : List Move → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | lower :: ms, b, e => rho ms ((3 * b + 1) / 2) (3 * e)
  | halve :: ms, b, e => rho ms (b / 2) e
  | raise :: ms, b, e =>
      -Real.logb 2 (1 - e / (3 * (b + 1))) + rho ms ((3 * b + 1 - e) / 2) e

/-- Validity of a move list from `(β, ε)`: every raise keeps the next
`β` positive, i.e. `ε < 3β + 1`.  (In the source `ε = 3^(-k) ≤ 1` and
raises occur only at `v₂(β) ≥ 4`, which implies this.) -/
def Valid : List Move → ℝ → ℝ → Prop
  | [], _, _ => True
  | lower :: ms, b, e => Valid ms ((3 * b + 1) / 2) (3 * e)
  | halve :: ms, b, e => Valid ms (b / 2) e
  | raise :: ms, b, e => e < 3 * b + 1 ∧ Valid ms ((3 * b + 1 - e) / 2) e

/-- Number of lowers `G`. -/
def lowers (ms : List Move) : ℕ := ms.count lower

/-- Number of halves `H`. -/
def halves (ms : List Move) : ℕ := ms.count halve

/-- Number of raises `R`. -/
def raises (ms : List Move) : ℕ := ms.count raise

theorem length_eq (ms : List Move) :
    ms.length = lowers ms + halves ms + raises ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [lowers, halves, raises] at ih
    cases m <;> simp [lowers, halves, raises] at ih ⊢ <;> omega

/-- Each halve-deficit term lies in `(0, 1)` for `β > 0`. -/
theorem deficit_term_mem {b : ℝ} (hb : 0 < b) :
    0 < Real.logb 2 ((b + 2) / (b + 1)) ∧
      Real.logb 2 ((b + 2) / (b + 1)) < 1 := by
  have h1 : (1 : ℝ) < (b + 2) / (b + 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have h2 : (b + 2) / (b + 1) < 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  constructor
  · exact Real.logb_pos (by norm_num) h1
  · have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (b + 2) / (b + 1)) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at this

/-- Each raise-correction term is nonnegative for `0 < ε < 3β + 1`,
`β > 0`. -/
theorem rho_term_nonneg {b e : ℝ} (hb : 0 < b) (he : 0 < e)
    (h : e < 3 * b + 1) :
    0 ≤ -Real.logb 2 (1 - e / (3 * (b + 1))) := by
  have hpos : (0 : ℝ) < 1 - e / (3 * (b + 1)) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hle : 1 - e / (3 * (b + 1)) ≤ 1 := by
    have : 0 ≤ e / (3 * (b + 1)) := by positivity
    linarith
  have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hpos.le hle
  linarith

/-- `0 ≤ D ≤ H` along any valid move list. -/
theorem deficit_bounds :
    ∀ (ms : List Move) (b e : ℝ), 0 < b → 0 < e → Valid ms b e →
      0 ≤ deficit ms b e ∧ deficit ms b e ≤ halves ms := by
  intro ms
  induction ms with
  | nil => intro b e _ _ _; simp [deficit, halves]
  | cons m ms ih =>
    intro b e hb he hv
    cases m with
    | lower =>
      have := ih _ _ (by positivity) (by positivity) hv
      simpa [deficit, halves, List.count_cons] using this
    | halve =>
      have := ih _ _ (by positivity) he hv
      have ht := deficit_term_mem hb
      simp only [deficit, halves, List.count_cons]
      simp only [halves] at this
      simp
      constructor <;> push_cast <;> linarith [this.1, this.2, ht.1, ht.2]
    | raise =>
      obtain ⟨h, hv'⟩ := hv
      have := ih _ _ (by linarith) he hv'
      simpa [deficit, halves, List.count_cons] using this

/-- `Rho ≥ 0` along any valid move list. -/
theorem rho_nonneg :
    ∀ (ms : List Move) (b e : ℝ), 0 < b → 0 < e → Valid ms b e →
      0 ≤ rho ms b e := by
  intro ms
  induction ms with
  | nil => intro b e _ _ _; simp [rho]
  | cons m ms ih =>
    intro b e hb he hv
    cases m with
    | lower =>
      exact ih _ _ (by positivity) (by positivity) hv
    | halve =>
      exact ih _ _ (by positivity) he hv
    | raise =>
      obtain ⟨h, hv'⟩ := hv
      have h1 := rho_term_nonneg hb he h
      have h2 := ih _ _ (by linarith) he hv'
      simp only [rho]
      linarith

/-- The final `β` stays positive along a valid move list. -/
theorem finalBeta_pos :
    ∀ (ms : List Move) (b e : ℝ), 0 < b → 0 < e → Valid ms b e →
      0 < finalBeta ms b e := by
  intro ms
  induction ms with
  | nil => intro b e hb _ _; exact hb
  | cons m ms ih =>
    intro b e hb he hv
    cases m with
    | lower => exact ih _ _ (by positivity) (by positivity) hv
    | halve => exact ih _ _ (by positivity) he hv
    | raise =>
      obtain ⟨h, hv'⟩ := hv
      exact ih _ _ (by linarith) he hv'

/-- The exact identity:
`S = (log₂ 3)(G+R) + D - Rho - log₂((β_f+1)/(β_0+1))`. -/
theorem identity :
    ∀ (ms : List Move) (b e : ℝ), 0 < b → 0 < e → Valid ms b e →
      (ms.length : ℝ) =
        Real.logb 2 3 * (lowers ms + raises ms) + deficit ms b e
          - rho ms b e
          - Real.logb 2 ((finalBeta ms b e + 1) / (b + 1)) := by
  intro ms
  induction ms with
  | nil =>
    intro b e hb _ _
    simp only [List.length_nil, lowers, raises, List.count_nil, deficit, rho,
      finalBeta, Nat.cast_zero, add_zero, mul_zero, sub_zero]
    rw [div_self (by linarith : b + 1 ≠ 0), Real.logb_one, sub_zero]
  | cons m ms ih =>
    intro b e hb he hv
    have hb1 : (0 : ℝ) < b + 1 := by linarith
    cases m with
    | lower =>
      have hIH := ih _ _ (by positivity) (by positivity) hv
      have hstep : Real.logb 2 ((3 * b + 1) / 2 + 1)
          = Real.logb 2 (b + 1) + (Real.logb 2 3 - 1) := by
        have harg : (3 * b + 1) / 2 + 1 = (3 / 2) * (b + 1) := by ring
        rw [harg, Real.logb_mul (by norm_num) hb1.ne',
          Real.logb_div (by norm_num) (by norm_num),
          Real.logb_self_eq_one (by norm_num)]
        ring
      have hfin : (0 : ℝ) < finalBeta ms ((3 * b + 1) / 2) (3 * e) + 1 := by
        have := finalBeta_pos ms _ _ (by positivity) (by positivity) hv
        linarith
      simp only [List.length_cons, lowers, raises, List.count_cons,
        deficit, rho, finalBeta]
      rw [Real.logb_div hfin.ne' hb1.ne']
      rw [Real.logb_div hfin.ne'
        (by positivity : (0:ℝ) < (3 * b + 1) / 2 + 1).ne'] at hIH
      simp only [lowers, raises] at hIH
      push_cast at hIH ⊢
      simp at hIH ⊢
      linarith [hIH, hstep]
    | halve =>
      have hIH := ih _ _ (by positivity) he hv
      have hstep : Real.logb 2 (b / 2 + 1)
          = Real.logb 2 (b + 1)
            + (Real.logb 2 ((b + 2) / (b + 1)) - 1) := by
        have harg : b / 2 + 1 = (b + 2) / 2 := by ring
        rw [harg, Real.logb_div (by positivity) (by norm_num),
          Real.logb_self_eq_one (by norm_num),
          Real.logb_div (by positivity) hb1.ne']
        ring
      have hfin : (0 : ℝ) < finalBeta ms (b / 2) e + 1 := by
        have := finalBeta_pos ms _ _ (by positivity) he hv
        linarith
      simp only [List.length_cons, lowers, raises, List.count_cons,
        deficit, rho, finalBeta]
      rw [Real.logb_div hfin.ne' hb1.ne']
      rw [Real.logb_div hfin.ne' (by positivity : (0:ℝ) < b / 2 + 1).ne'] at hIH
      simp only [lowers, raises] at hIH
      push_cast at hIH ⊢
      simp at hIH ⊢
      linarith [hIH, hstep]
    | raise =>
      obtain ⟨h, hv'⟩ := hv
      have hIH := ih _ _ (by linarith) he hv'
      have hargpos : (0 : ℝ) < 1 - e / (3 * (b + 1)) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      have hstep : Real.logb 2 ((3 * b + 1 - e) / 2 + 1)
          = Real.logb 2 (b + 1)
            + ((Real.logb 2 3 - 1)
              - (-Real.logb 2 (1 - e / (3 * (b + 1))))) := by
        have harg : (3 * b + 1 - e) / 2 + 1
            = (3 / 2) * (b + 1) * (1 - e / (3 * (b + 1))) := by
          field_simp; ring
        rw [harg,
          Real.logb_mul (by positivity) hargpos.ne',
          Real.logb_mul (by norm_num) hb1.ne',
          Real.logb_div (by norm_num) (by norm_num),
          Real.logb_self_eq_one (by norm_num)]
        ring
      have hfin : (0 : ℝ) < finalBeta ms ((3 * b + 1 - e) / 2) e + 1 := by
        have := finalBeta_pos ms _ _ (by linarith) he hv'
        linarith
      simp only [List.length_cons, lowers, raises, List.count_cons,
        deficit, rho, finalBeta]
      rw [Real.logb_div hfin.ne' hb1.ne']
      rw [Real.logb_div hfin.ne'
        (by linarith : (0:ℝ) < (3 * b + 1 - e) / 2 + 1).ne'] at hIH
      simp only [lowers, raises] at hIH
      push_cast at hIH ⊢
      simp at hIH ⊢
      linarith [hIH, hstep]
/-- `S ≤ 2G + 62` iff the exact frequency bound
`(log₂ 3) R + D - Rho ≤ (2 - log₂ 3) G + 62 + log₂((β_f+1)/(β_0+1))`.
The source's `0.41504` is the rounded value of `2 - log₂ 3`. -/
theorem le_iff {ms : List Move} {b e : ℝ} (hb : 0 < b) (he : 0 < e)
    (hv : Valid ms b e) :
    (ms.length : ℝ) ≤ 2 * lowers ms + 62 ↔
      Real.logb 2 3 * raises ms + deficit ms b e - rho ms b e
        ≤ (2 - Real.logb 2 3) * lowers ms + 62
          + Real.logb 2 ((finalBeta ms b e + 1) / (b + 1)) := by
  rw [identity ms b e hb he hv]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith

end Threshold4Identity

#print axioms Threshold4Identity.identity
#print axioms Threshold4Identity.le_iff
#print axioms Threshold4Identity.deficit_bounds
#print axioms Threshold4Identity.rho_nonneg
