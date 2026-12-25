import Collatz.Community.Ledger.AdjSqrtDilation
import Collatz.Community.Ledger.WidthSixDonorClock

/-!
# Label-free counting lemmas for the adjacent-change square-root core

For a label `g : ℕ → Bool` let `Ncount g V` be the number of `true` labels below `V`
(the landed `WidthSixDonorClock.oddCount`, whose monotonicity and Lipschitz bound are reused).

* `doubling`: with `FinDefect g D₀` (so `g (2v) = g v` once `D₀ ≤ 2v`),
  `|N(2W) - 2 N(W)| ≤ 2 (D₀ + 1) + adjCount g 0 (2W)`.
* `four_thirds`: `|3 N(4W) - 4 N(3W)| ≤ 3 #{x < 4W : g x ≠ g (3x/4)} + 2 adjCount g 0 (3W)`,
  from `x ↦ 3x/4` mapping `{4k, 4k+1} ↦ 3k`, `4k+2 ↦ 3k+1`, `4k+3 ↦ 3k+2`.
* `cell_lower`: if `N` is linear with slope `α` up to `η X` on `[0, X]`, the dilation
  `x ↦ 3^H x / 4^H` with image in `[0, Y]` disagrees with `g` on at least
  `min α (1-α) X - 2 η X (Y+1)` points of `[0, X)`: on each fibre `[a y, a (y+1))` the
  dilated label is the constant `g y`.

Label-free steps for the core of `collatz_of_adjChanges_sqrt_saving` (part lean-15b24a1b4fab).
This alone proves neither `noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtCells

open Finset CollatzConjecture.AffineCriterion CollatzConjecture.AdjSqrtCore CollatzConjecture.AdjSqrtDilation

/-- Number of `true` labels below `V`. -/
abbrev Ncount (g : ℕ → Bool) (V : ℕ) : ℕ := WidthSixDonorClock.oddCount g V

/-! ### Indicators and one-step counting -/

/-- `1` for `true`, `0` for `false`. -/
def bnat (b : Bool) : ℕ := if b = true then 1 else 0

/-- `1` if the two labels differ, else `0`. -/
def dnat (a b : Bool) : ℕ := if a ≠ b then 1 else 0

/-- Points `x < V` where `g x ≠ g (f x)`. -/
def badCount (g : ℕ → Bool) (f : ℕ → ℕ) (V : ℕ) : ℕ :=
  ((range V).filter (fun x => g x ≠ g (f x))).card

/-- The map `x ↦ 3x/4`, written `3^1 x / 4^1` as in `four_thirds`. -/
def dil43 (x : ℕ) : ℕ := 3 ^ 1 * x / 4 ^ 1

theorem dil43_eq (x : ℕ) : dil43 x = 3 * x / 4 := by
  unfold dil43
  simp only [pow_one]

theorem bnat_le_one (a : Bool) : bnat a ≤ 1 := by cases a <;> decide

theorem bnat_le_add (a b : Bool) : bnat a ≤ bnat b + dnat a b := by
  cases a <;> cases b <;> decide

theorem bnat_le_add' (a b : Bool) : bnat b ≤ bnat a + dnat a b := by
  cases a <;> cases b <;> decide

theorem bnat_le3 (a b c : Bool) : bnat a ≤ bnat c + dnat a b + dnat b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem bnat_le3' (a b c : Bool) : bnat c ≤ bnat a + dnat a b + dnat b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem dnat_add_bnat_of_true (b : Bool) {c : Bool} (hc : c = true) : dnat b c + bnat b = 1 := by
  subst hc; cases b <;> decide

theorem dnat_eq_bnat_of_false (b : Bool) {c : Bool} (hc : c = false) : dnat b c = bnat b := by
  subst hc; cases b <;> decide

theorem card_filter_range_add_one (p : ℕ → Prop) [DecidablePred p] (V : ℕ) :
    ((range (V + 1)).filter p).card = ((range V).filter p).card + (if p V then 1 else 0) := by
  rw [card_filter, card_filter, sum_range_succ]

theorem Ncount_succ (g : ℕ → Bool) (V : ℕ) : Ncount g (V + 1) = Ncount g V + bnat (g V) := by
  unfold Ncount WidthSixDonorClock.oddCount bnat
  exact card_filter_range_add_one _ V

theorem badCount_succ (g : ℕ → Bool) (f : ℕ → ℕ) (V : ℕ) :
    badCount g f (V + 1) = badCount g f V + dnat (g V) (g (f V)) := by
  unfold badCount dnat
  exact card_filter_range_add_one _ V

theorem badCount_succ_of (g : ℕ → Bool) (f : ℕ → ℕ) (V c : ℕ) (h : f V = c) :
    badCount g f (V + 1) = badCount g f V + dnat (g V) (g c) := by
  rw [← h]
  exact badCount_succ g f V

theorem adjCount_zero_succ (g : ℕ → Bool) (V : ℕ) :
    adjCount g 0 (V + 1) = adjCount g 0 V + dnat (g V) (g (V + 1)) := by
  unfold adjCount dnat
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range]
  exact card_filter_range_add_one _ V

theorem nat_abs_sub_le {x y e : ℕ} (h1 : x ≤ y + e) (h2 : y ≤ x + e) :
    |(x : ℝ) - y| ≤ e := by
  have h1' : (x : ℝ) ≤ y + e := by exact_mod_cast h1
  have h2' : (y : ℝ) ≤ x + e := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-! ### Monotonicity and Lipschitz bound -/

theorem Ncount_mono (g : ℕ → Bool) : Monotone (Ncount g) :=
  fun _ _ h => WidthSixDonorClock.oddCount_mono g h

theorem Ncount_lip (g : ℕ → Bool) (a b : ℕ) (h : a ≤ b) : Ncount g b ≤ Ncount g a + (b - a) :=
  WidthSixDonorClock.oddCount_le_add g h

/-! ### Doubling -/

theorem doubling_aux {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) (W : ℕ) :
    Ncount g (2 * W) ≤ 2 * Ncount g W + 2 * min W D₀ + adjCount g 0 (2 * W) ∧
    2 * Ncount g W ≤ Ncount g (2 * W) + 2 * min W D₀ + adjCount g 0 (2 * W) := by
  induction W with
  | zero => simp [Ncount, WidthSixDonorClock.oddCount, adjCount]
  | succ W ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [show 2 * (W + 1) = 2 * W + 2 by ring]
    have n1 : Ncount g (2 * W + 1) = Ncount g (2 * W) + bnat (g (2 * W)) := Ncount_succ g (2 * W)
    have n2 : Ncount g (2 * W + 2) = Ncount g (2 * W + 1) + bnat (g (2 * W + 1)) :=
      Ncount_succ g (2 * W + 1)
    have n3 : Ncount g (W + 1) = Ncount g W + bnat (g W) := Ncount_succ g W
    have a1 : adjCount g 0 (2 * W + 1) = adjCount g 0 (2 * W) + dnat (g (2 * W)) (g (2 * W + 1)) :=
      adjCount_zero_succ g (2 * W)
    have a2 : adjCount g 0 (2 * W + 2)
        = adjCount g 0 (2 * W + 1) + dnat (g (2 * W + 1)) (g (2 * W + 2)) :=
      adjCount_zero_succ g (2 * W + 1)
    have b0 := bnat_le_one (g W)
    have b1 := bnat_le_one (g (2 * W))
    have b2 := bnat_le_one (g (2 * W + 1))
    by_cases hD : D₀ ≤ 2 * W
    · have hc : bnat (g W) = bnat (g (2 * W)) := congrArg bnat (finDefect_even hg hD)
      have c1 := bnat_le_add (g (2 * W)) (g (2 * W + 1))
      have c2 := bnat_le_add' (g (2 * W)) (g (2 * W + 1))
      constructor <;> omega
    · constructor <;> omega

/-- Doubling law from `g (2v) = g v` and adjacent changes. -/
theorem doubling {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) (W : ℕ) :
    |(Ncount g (2 * W) : ℝ) - 2 * Ncount g W| ≤ 2 * ((D₀ : ℝ) + 1) + adjCount g 0 (2 * W) := by
  obtain ⟨h1, h2⟩ := doubling_aux hg W
  have hm : min W D₀ ≤ D₀ := min_le_right _ _
  have h := nat_abs_sub_le (x := Ncount g (2 * W)) (y := 2 * Ncount g W)
    (e := 2 * (D₀ + 1) + adjCount g 0 (2 * W)) (by omega) (by omega)
  push_cast at h
  exact h

/-! ### The `4/3` law -/

theorem four_thirds_aux (g : ℕ → Bool) (W : ℕ) : ∃ s : ℕ,
    Ncount g (4 * W) ≤ Ncount g (3 * W) + s + badCount g dil43 (4 * W) ∧
    Ncount g (3 * W) + s ≤ Ncount g (4 * W) + badCount g dil43 (4 * W) ∧
    3 * s ≤ Ncount g (3 * W) + 2 * adjCount g 0 (3 * W) ∧
    Ncount g (3 * W) ≤ 3 * s + 2 * adjCount g 0 (3 * W) := by
  induction W with
  | zero => exact ⟨0, by simp [Ncount, WidthSixDonorClock.oddCount, badCount, adjCount]⟩
  | succ W ih =>
    obtain ⟨s, h1, h2, h3, h4⟩ := ih
    refine ⟨s + bnat (g (3 * W)), ?_⟩
    rw [show 4 * (W + 1) = 4 * W + 4 by ring, show 3 * (W + 1) = 3 * W + 3 by ring]
    have n41 : Ncount g (4 * W + 1) = Ncount g (4 * W) + bnat (g (4 * W)) := Ncount_succ g _
    have n42 : Ncount g (4 * W + 2) = Ncount g (4 * W + 1) + bnat (g (4 * W + 1)) :=
      Ncount_succ g (4 * W + 1)
    have n43 : Ncount g (4 * W + 3) = Ncount g (4 * W + 2) + bnat (g (4 * W + 2)) :=
      Ncount_succ g (4 * W + 2)
    have n44 : Ncount g (4 * W + 4) = Ncount g (4 * W + 3) + bnat (g (4 * W + 3)) :=
      Ncount_succ g (4 * W + 3)
    have n31 : Ncount g (3 * W + 1) = Ncount g (3 * W) + bnat (g (3 * W)) := Ncount_succ g _
    have n32 : Ncount g (3 * W + 2) = Ncount g (3 * W + 1) + bnat (g (3 * W + 1)) :=
      Ncount_succ g (3 * W + 1)
    have n33 : Ncount g (3 * W + 3) = Ncount g (3 * W + 2) + bnat (g (3 * W + 2)) :=
      Ncount_succ g (3 * W + 2)
    have a1 : adjCount g 0 (3 * W + 1) = adjCount g 0 (3 * W) + dnat (g (3 * W)) (g (3 * W + 1)) :=
      adjCount_zero_succ g (3 * W)
    have a2 : adjCount g 0 (3 * W + 2)
        = adjCount g 0 (3 * W + 1) + dnat (g (3 * W + 1)) (g (3 * W + 2)) :=
      adjCount_zero_succ g (3 * W + 1)
    have a3 : adjCount g 0 (3 * W + 3)
        = adjCount g 0 (3 * W + 2) + dnat (g (3 * W + 2)) (g (3 * W + 3)) :=
      adjCount_zero_succ g (3 * W + 2)
    have d1 : badCount g dil43 (4 * W + 1)
        = badCount g dil43 (4 * W) + dnat (g (4 * W)) (g (3 * W)) :=
      badCount_succ_of g dil43 (4 * W) (3 * W) (by rw [dil43_eq]; omega)
    have d2 : badCount g dil43 (4 * W + 2)
        = badCount g dil43 (4 * W + 1) + dnat (g (4 * W + 1)) (g (3 * W)) :=
      badCount_succ_of g dil43 (4 * W + 1) (3 * W) (by rw [dil43_eq]; omega)
    have d3 : badCount g dil43 (4 * W + 3)
        = badCount g dil43 (4 * W + 2) + dnat (g (4 * W + 2)) (g (3 * W + 1)) :=
      badCount_succ_of g dil43 (4 * W + 2) (3 * W + 1) (by rw [dil43_eq]; omega)
    have d4 : badCount g dil43 (4 * W + 4)
        = badCount g dil43 (4 * W + 3) + dnat (g (4 * W + 3)) (g (3 * W + 2)) :=
      badCount_succ_of g dil43 (4 * W + 3) (3 * W + 2) (by rw [dil43_eq]; omega)
    have q0 := bnat_le_add (g (4 * W)) (g (3 * W))
    have q0' := bnat_le_add' (g (4 * W)) (g (3 * W))
    have q1 := bnat_le_add (g (4 * W + 1)) (g (3 * W))
    have q1' := bnat_le_add' (g (4 * W + 1)) (g (3 * W))
    have q2 := bnat_le_add (g (4 * W + 2)) (g (3 * W + 1))
    have q2' := bnat_le_add' (g (4 * W + 2)) (g (3 * W + 1))
    have q3 := bnat_le_add (g (4 * W + 3)) (g (3 * W + 2))
    have q3' := bnat_le_add' (g (4 * W + 3)) (g (3 * W + 2))
    have r1 := bnat_le_add (g (3 * W)) (g (3 * W + 1))
    have r1' := bnat_le_add' (g (3 * W)) (g (3 * W + 1))
    have r2 := bnat_le3 (g (3 * W)) (g (3 * W + 1)) (g (3 * W + 2))
    have r2' := bnat_le3' (g (3 * W)) (g (3 * W + 1)) (g (3 * W + 2))
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem badCount_dil43 (g : ℕ → Bool) (V : ℕ) :
    badCount g dil43 V = ((range V).filter (fun x => g x ≠ g (3 ^ 1 * x / 4 ^ 1))).card :=
  rfl

/-- The `4/3` law, label-free: `x ↦ 3x/4` maps `{4k, 4k+1} ↦ 3k`, `4k+2 ↦ 3k+1`, `4k+3 ↦ 3k+2`. -/
theorem four_thirds (g : ℕ → Bool) (W : ℕ) :
    |3 * (Ncount g (4 * W) : ℝ) - 4 * Ncount g (3 * W)|
      ≤ 3 * (((range (4 * W)).filter (fun x => g x ≠ g (3 ^ 1 * x / 4 ^ 1))).card : ℝ)
        + 2 * adjCount g 0 (3 * W) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := four_thirds_aux g W
  rw [← badCount_dil43]
  have h := nat_abs_sub_le (x := 3 * Ncount g (4 * W)) (y := 4 * Ncount g (3 * W))
    (e := 3 * badCount g dil43 (4 * W) + 2 * adjCount g 0 (3 * W)) (by omega) (by omega)
  push_cast at h
  exact h

/-! ### Cell lower bound -/

theorem lt_bdry_iff {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (X y x : ℕ) :
    x < min X ((Q * y + P - 1) / P) ↔ x < X ∧ P * x / Q < y := by
  have h1 : x < (Q * y + P - 1) / P ↔ P * x < Q * y := by
    have key := Nat.le_div_iff_mul_le hP (x := x + 1) (y := Q * y + P - 1)
    rw [add_mul, one_mul, mul_comm x P] at key
    constructor
    · intro h
      have h' := key.1 h
      generalize P * x = u at h' ⊢
      generalize Q * y = v at h' ⊢
      omega
    · intro h
      apply key.2
      generalize P * x = u at h ⊢
      generalize Q * y = v at h ⊢
      omega
  have h2 : P * x / Q < y ↔ P * x < Q * y := by
    rw [Nat.div_lt_iff_lt_mul hQ, mul_comm y Q]
  rw [Nat.lt_min, h1, h2]

/-- On an interval where `f` is the constant `c`, the disagreements `g x ≠ g (f x)` count the
`false` labels (if `g c`) or the `true` labels (if `¬ g c`). -/
theorem fibre_count (g : ℕ → Bool) (f : ℕ → ℕ) (c A B : ℕ) (hAB : A ≤ B)
    (hf : ∀ x, A ≤ x → x < B → f x = c) :
    (g c = true → badCount g f B + Ncount g B + A = badCount g f A + Ncount g A + B) ∧
    (g c = false → badCount g f B + Ncount g A = badCount g f A + Ncount g B) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  clear hAB
  induction d with
  | zero => exact ⟨fun _ => by simp, fun _ => by simp⟩
  | succ d ih =>
    have ih := ih (fun x h1 h2 => hf x h1 (by omega))
    have hfB : f (A + d) = c := hf (A + d) (by omega) (by omega)
    have hb : badCount g f (A + (d + 1)) = badCount g f (A + d) + dnat (g (A + d)) (g c) :=
      badCount_succ_of g f (A + d) c hfB
    have hn : Ncount g (A + (d + 1)) = Ncount g (A + d) + bnat (g (A + d)) := Ncount_succ g (A + d)
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have e1 := dnat_add_bnat_of_true (g (A + d)) hc
      have e2 := ih.1 hc
      omega
    · have e1 := dnat_eq_bnat_of_false (g (A + d)) hc
      have e2 := ih.2 hc
      omega

/-- Cell lower bound for a general monotone-fibre map `f` with fibre boundaries `a`. -/
theorem cell_lower_gen (g : ℕ → Bool) (f a : ℕ → ℕ) (X Y : ℕ)
    (ha : ∀ y x, x < a y ↔ x < X ∧ f x < y) (hfY : ∀ x < X, f x ≤ Y) {α η : ℝ}
    (hlin : ∀ V ≤ X, |(Ncount g V : ℝ) - α * V| ≤ η * X) :
    min α (1 - α) * X - 2 * η * X * (Y + 1) ≤ (badCount g f X : ℝ) := by
  have haX : ∀ y, a y ≤ X := by
    intro y
    by_contra h
    have := ((ha y X).1 (by omega)).1
    omega
  have ha0 : a 0 = 0 := by
    by_contra h
    have := ((ha 0 0).1 (by omega)).2
    omega
  have hmono : ∀ k, a k ≤ a (k + 1) := by
    intro k
    by_contra h
    have h1 := (ha k (a (k + 1))).1 (by omega)
    have h2 := (ha (k + 1) (a (k + 1))).2 ⟨h1.1, by omega⟩
    omega
  have hfib : ∀ k x, a k ≤ x → x < a (k + 1) → f x = k := by
    intro k x h1 h2
    have h3 := (ha (k + 1) x).1 h2
    have h4 : k ≤ f x := by
      by_contra h5
      have := (ha k x).2 ⟨h3.1, by omega⟩
      omega
    omega
  have haY : a (Y + 1) = X := by
    apply le_antisymm (haX _)
    by_contra h
    have h1 : a (Y + 1) < X := by omega
    have h2 := (ha (Y + 1) (a (Y + 1))).2 ⟨h1, by have := hfY _ h1; omega⟩
    omega
  have main : ∀ k : ℕ,
      min α (1 - α) * (a k : ℝ) - 2 * η * X * k ≤ (badCount g f (a k) : ℝ) := by
    intro k
    induction k with
    | zero => simp [ha0, badCount]
    | succ k ih =>
      have hAB := hmono k
      have hfc := fibre_count g f k (a k) (a (k + 1)) hAB (fun x h1 h2 => hfib k x h1 h2)
      obtain ⟨hA1, hA2⟩ := abs_le.mp (hlin (a k) (haX k))
      obtain ⟨hB1, hB2⟩ := abs_le.mp (hlin (a (k + 1)) (haX (k + 1)))
      have hAB' : ((a k : ℕ) : ℝ) ≤ (a (k + 1) : ℝ) := by exact_mod_cast hAB
      have hm1 : min α (1 - α) * ((a (k + 1) : ℝ) - a k) ≤ α * ((a (k + 1) : ℝ) - a k) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      have hm2 :
          min α (1 - α) * ((a (k + 1) : ℝ) - a k) ≤ (1 - α) * ((a (k + 1) : ℝ) - a k) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      push_cast
      rcases Bool.eq_false_or_eq_true (g k) with hg | hg
      · have e : (badCount g f (a (k + 1)) : ℝ) + Ncount g (a (k + 1)) + a k
            = badCount g f (a k) + Ncount g (a k) + a (k + 1) := by exact_mod_cast hfc.1 hg
        linarith
      · have e : (badCount g f (a (k + 1)) : ℝ) + Ncount g (a k)
            = badCount g f (a k) + Ncount g (a (k + 1)) := by exact_mod_cast hfc.2 hg
        linarith
  have hfin := main (Y + 1)
  rw [haY] at hfin
  push_cast at hfin
  exact hfin

/-- Cell lower bound: if the `true`-count is linear with slope `α` up to `η X` on `[0, X]`,
the dilation `x ↦ 3^H x / 4^H` with image in `[0, Y]` disagrees with `g` often. -/
theorem cell_lower (g : ℕ → Bool) (H X Y : ℕ) (hY : 3 ^ H * X / 4 ^ H ≤ Y) {α η : ℝ}
    (hlin : ∀ V ≤ X, |(Ncount g V : ℝ) - α * V| ≤ η * X) :
    min α (1 - α) * X - 2 * η * X * (Y + 1)
      ≤ (((range X).filter (fun x => g x ≠ g (3 ^ H * x / 4 ^ H))).card : ℝ) := by
  have hP : 0 < 3 ^ H := by positivity
  have hQ : 0 < 4 ^ H := by positivity
  exact cell_lower_gen g (fun x => 3 ^ H * x / 4 ^ H)
    (fun y => min X ((4 ^ H * y + 3 ^ H - 1) / 3 ^ H)) X Y
    (fun y x => lt_bdry_iff hP hQ X y x)
    (fun x hx => (Nat.div_le_div_right (Nat.mul_le_mul_left (3 ^ H) hx.le)).trans hY) hlin

#print axioms doubling
#print axioms four_thirds
#print axioms cell_lower

end CollatzConjecture.AdjSqrtCells
