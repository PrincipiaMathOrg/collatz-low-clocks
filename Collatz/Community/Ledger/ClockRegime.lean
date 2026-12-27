import Collatz.Community.Ledger.RecordInequality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clock-window formalization, stage 6: success-path centre conclusion

Stages 1-4 reproduced self-contained below (Lemma A
charging `ClockCharging` n-c88d0388ed, Lemma B marked count
`ClockMarked` n-d7add2b675, Lemma C descent+centre `ClockDescent`
n-2e0996c891; skeleton n-e96d5bd3ca, Hart elementary clock
matthewhart n-cc1e618077 crash-tested n-d217626ae4) into the
per-stage failure bound, plus the stage-sequence estimates the
success path consumes.  New content is namespace `ClockAssembly`:

* `markedSet` / `markedSet_card_le`: Lemma B restated for the
  stage-1 predicate `markedPred`;
* `record_charging_form`: a strict-record entrance satisfies Lemma
  A's record hypothesis with `pOf = J s (arm n)`, from landed
  `record_inequality` (jshufro);
* `marked_failure_card_le`: rows whose carried entrance value is
  marked at scale `(L, j)` number at most
  `320 * k^2 * j * 2^k * exp (-(L^2)/3200)` (A then B; the `2^j`
  charging rate cancels the marked count's `2^(j+1)` up to the
  factor 2).  Entrance data is carried, not constructed: first
  entrances below `2^j` with `sOf ≤ 6k`, `sOf < yOf`,
  `2^(j-1) ≤ yOf < 2^j` and strict-record minimality are explicit
  hypotheses.  `yOf < 2^j` is load-bearing (Lemma B counts only
  `range (2^j)`; script witness), as are the arm octave (stage 1)
  and `sOf < yOf`;
* `stageAt` / `stageAt_sub_le` / `sum_sqrt_stageAt_le`: iterates of
  `nextStage U` contract the excess over `U` by `9/10` per stage
  (needs `4 ≤ U`, fixed point `4` below it), and
  `∑ t < T, √(stageAt U j t) ≤ T * √U + 20 * √j`;
* `abs_error_le_of_sq`: squared unmarked form gives
  `|2 * J s y - s| ≤ (L/40) * √j`, the per-stage error the centre
  conversion sums;
* `total_marked_failure_le`: summing the per-stage bound over
  `T` stages with thresholds `≤ K`.

Stage 5 (namespace `ClockEntrance` at the end) constructs the
first-entrance data by invariant induction: an `Entrance` at stage
`t` is a first time below `2^(stageAt U j t)` landing in the octave
`[2^(stageAt U j t - 1), 2^(stageAt U j t))`, hence a strict record;
unmarked entrances descend to the next stage via `descent_step`,
and the dichotomy `exists_marked_or_entrance` says some stage
`< T` entrance is marked (the failure data stage 4 counts) or all
stages `< T` are unmarked with squared per-stage errors and a
stage-`T` entrance exists.

Stage 6 (namespace `ClockCentre` at the end) proves the
success-path centre conclusion: `total_error_le` sums the
per-segment squared errors via `J_add` into
`D = (L/40) * (T * √U + 20 * √j)`; `exists_stageAt_eq_U` gives a
final stage with threshold exactly `U` (needs `4 ≤ U`);
`centre_success` feeds the entrance octave/record and `D` into
`centre_close_of_record` at `k = j - 1`, with the record-excess
hypothesis `hp : J s x ≤ 3 * 2^(U-2)` explicit (false in general,
witness `x = 27`, `U = 4`); `marked_or_centre` is the dichotomy
with the success branch converted, `hp` discharged from
`T * j ≤ 3 * 2^(U-2)`.  Not proved here: the eventual crossover
arithmetic (`L ≈ 9000` in the skeleton; script-checked shape
only), `sOf ≤ 6k` / `sOf < yOf` for the stage-4 consumer in the
application's parameter regime (crude segment bounds and, at
simulated parameters, centre+bound both exceed `6k`; see
`sum_stageAt_le`, `time_le_centre_add`), and the clock bound
`hclock` itself in assembly form.
Merger/clock/restart/`hP` remain hypotheses in the minimal chain;
`hP` is the single open input.  Neither callback discharged;
Collatz not proved.
-/

/-! ## Equation lemmas for imported `RecordInequality` definitions

Stated and proved by `rfl` under local names.  Do NOT replace these uses
with `unfold J` / `simp [J]` (likewise `m`, `E`): unfolding an imported
definition realizes its generated equation lemma `RecordInequality.J.eq_1`
in this file, and the land checker rejects it as already a theorem of
`BlockSurvivalBound.lean` (failed check c94906d40b344ad3a960e4f7b8588738).
-/
namespace ClockRegimeEq

theorem J_eq_sum (t x : ℕ) :
    CollatzConjecture.RecordInequality.J t x
      = ∑ i ∈ Finset.range t, (CollatzConjecture.shortcutStep^[i] x) % 2 := rfl

theorem m_eq (t x : ℕ) :
    CollatzConjecture.RecordInequality.m t x
      = (3 : ℚ) ^ CollatzConjecture.RecordInequality.J t x / 2 ^ t := rfl

theorem E_eq (t x : ℕ) :
    CollatzConjecture.RecordInequality.E t x
      = ((CollatzConjecture.shortcutStep^[t] x : ℕ) : ℚ)
        - CollatzConjecture.RecordInequality.m t x * x := rfl

end ClockRegimeEq

namespace ClockCharging

open Finset CollatzConjecture CollatzConjecture.RecordInequality

/-- Squared marked threshold: `y` is marked at scale `(L, j)` if some
segPrefix `i ≤ j` has `|J i y - i/2| > (L/80)√j`, stated without square
roots as `L^2 * j < 1600 * (2 * J i y - i)^2` over `ℤ`. -/
def markedPred (L j y : ℕ) : Prop :=
  ∃ i ≤ j, (L : ℤ) ^ 2 * j < 1600 * ((2 * J i y : ℤ) - i) ^ 2

instance (L j y : ℕ) : Decidable (markedPred L j y) := by
  unfold markedPred
  infer_instance

/-- Rational certificate `1.58 < log₂3`: `2^158 < 3^100`. -/
theorem theta_cert_lo : 2 ^ 158 < 3 ^ 100 := by decide

set_option exponentiation.threshold 512 in
/-- Rational certificate `log₂3 < 1.585`: `3^200 < 2^317`. -/
theorem theta_cert_hi : 3 ^ 200 < 2 ^ 317 := by decide

/-- Odd-count uniqueness in a fiber: two starts in the octave
`[A, 2A)` satisfying the record inequality at the same `(s, y)` with
`p₁, p₂ < y` have `p₁ = p₂`.  Without the octave lower bound this is
false (see module docstring). -/
lemma p_unique {A s y p₁ p₂ x₁ x₂ : ℕ}
    (hx₁ : A ≤ x₁ ∧ x₁ < 2 * A) (hx₂ : A ≤ x₂ ∧ x₂ < 2 * A)
    (hp₁ : p₁ < y)
    (h₁ : (y : ℚ) - p₁ / 3 ≤ 3 ^ p₁ * x₁ / 2 ^ s ∧
      3 ^ p₁ * (x₁ : ℚ) / 2 ^ s ≤ (y : ℚ))
    (h₂ : (y : ℚ) - p₂ / 3 ≤ 3 ^ p₂ * x₂ / 2 ^ s ∧
      3 ^ p₂ * (x₂ : ℚ) / 2 ^ s ≤ (y : ℚ)) :
    p₁ = p₂ := by
  wlog hle : p₁ ≤ p₂ generalizing p₁ p₂ x₁ x₂ with H
  · exact (H hx₂ hx₁ (by omega) h₂ h₁ (by omega)).symm
  by_contra hne
  have hlt : p₁ + 1 ≤ p₂ := by omega
  have hpow : (3 : ℚ) ^ (p₁ + 1) ≤ 3 ^ p₂ :=
    pow_le_pow_right₀ (by norm_num) hlt
  have hA : (0 : ℚ) < A := by
    exact_mod_cast (by omega : 0 < A)
  have hx₁' : (x₁ : ℚ) < 2 * A := by exact_mod_cast hx₁.2
  have hx₂' : (A : ℚ) ≤ x₂ := by exact_mod_cast hx₂.1
  have hpos : (0 : ℚ) < 3 ^ p₁ / 2 ^ s := by positivity
  -- 3^(p₁+1) * x₂ / 2^s > (3/2) * (y - p₁/3) > y, contradicting h₂.
  have key : (y : ℚ) < 3 ^ p₂ * x₂ / 2 ^ s := by
    have step1 : (3 : ℚ) ^ (p₁ + 1) * x₂ / 2 ^ s
        ≤ 3 ^ p₂ * x₂ / 2 ^ s := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have step2 : (3 / 2 : ℚ) * (y - p₁ / 3)
        < 3 ^ (p₁ + 1) * x₂ / 2 ^ s := by
      have e : (3 : ℚ) ^ (p₁ + 1) * x₂ / 2 ^ s
          = 3 * (3 ^ p₁ / 2 ^ s) * x₂ := by
        rw [pow_succ]; ring
      rw [e]
      have h3 : (3 ^ p₁ / 2 ^ s : ℚ) * x₁ ≥ y - p₁ / 3 := by
        have h := h₁.1
        have e : (3 : ℚ) ^ p₁ * x₁ / 2 ^ s
            = (3 ^ p₁ / 2 ^ s) * x₁ := by ring
        rw [e] at h
        exact h
      have hfA : (3 ^ p₁ / 2 ^ s : ℚ) * A
          ≤ (3 ^ p₁ / 2 ^ s) * x₂ :=
        mul_le_mul_of_nonneg_left hx₂' hpos.le
      have hf1 : (3 ^ p₁ / 2 ^ s : ℚ) * x₁
          < (3 ^ p₁ / 2 ^ s) * (2 * A) :=
        mul_lt_mul_of_pos_left hx₁' hpos
      ring_nf at h3 hfA hf1 ⊢
      linarith [h3, hfA, hf1]
    have hp₁' : (p₁ : ℚ) < y := by exact_mod_cast hp₁
    linarith
  linarith [h₂.2]

/-- Fiber card bound: starts in `[A, 2A)` satisfying the record
inequality at fixed `(s, y, p)` with `p ≤ s < y` number at most
`s * A / y + 1` (over `ℚ`). -/
lemma fiber_card_le {A s y p : ℕ} {X : Finset ℕ}
    (hX : ∀ x ∈ X, A ≤ x ∧ x < 2 * A)
    (hrec : ∀ x ∈ X, (y : ℚ) - p / 3 ≤ 3 ^ p * x / 2 ^ s ∧
      3 ^ p * (x : ℚ) / 2 ^ s ≤ (y : ℚ))
    (hp : p ≤ s) (hsy : s < y) :
    (X.card : ℚ) ≤ s * A / y + 1 := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  -- Pairwise arm values differ by < p * A / y ≤ s * A / y.
  have hdiff : ∀ x ∈ X, ∀ x' ∈ X, |(x : ℚ) - x'| ≤ s * A / y := by
    intro x hx x' hx'
    have hy : (0 : ℚ) < y := by exact_mod_cast (by omega : 0 < y)
    have hp' : (p : ℚ) < y := by exact_mod_cast (by omega : p < y)
    have hA : (0 : ℚ) < A := by
      have h1 := (hX x hx).1
      have h2 := (hX x hx).2
      exact_mod_cast (by omega : 0 < A)
    have hxlt : (x : ℚ) < 2 * A := by exact_mod_cast (hX x hx).2
    -- |3^p x / 2^s - 3^p x' / 2^s| ≤ p / 3
    have hband : |(3 : ℚ) ^ p * x / 2 ^ s - 3 ^ p * x' / 2 ^ s|
        ≤ p / 3 := by
      rw [abs_le]
      constructor
      · have h := sub_le_sub (hrec x' hx').2 (hrec x hx).1
        have e : (y : ℚ) - (y - p / 3) = p / 3 := by ring
        rw [e] at h
        linarith [h]
      · have h := sub_le_sub (hrec x hx).2 (hrec x' hx').1
        have e : (y : ℚ) - (y - p / 3) = p / 3 := by ring
        rw [e] at h
        exact h
    have hfactor : (3 : ℚ) ^ p * x / 2 ^ s - 3 ^ p * x' / 2 ^ s
        = (3 ^ p / 2 ^ s) * (x - x') := by ring
    -- 2^s / 3^p ≤ 3A / y, from y - p/3 ≤ 3^p x / 2^s and x < 2A, p < y.
    have hscale : (2 : ℚ) ^ s / 3 ^ p ≤ 3 * A / y := by
      rw [div_le_div_iff₀ (by positivity) hy]
      have h1 : (y : ℚ) - p / 3 ≤ 3 ^ p * x / 2 ^ s := (hrec x hx).1
      have h2 : ((y : ℚ) - p / 3) * 2 ^ s ≤ 3 ^ p * x := by
        rw [le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ s)] at h1
        linarith [h1]
      have h3 : (2 * y / 3 : ℚ) * 2 ^ s ≤ 3 ^ p * (2 * A) :=
        le_trans (mul_le_mul_of_nonneg_right
            (by linarith : (2 * y / 3 : ℚ) ≤ y - p / 3)
            (by positivity))
          (le_trans h2 (mul_le_mul_of_nonneg_left hxlt.le
            (by positivity)))
      nlinarith [h3]
    have h3 : |(x : ℚ) - x'|
        = (2 ^ s / 3 ^ p) * |(3 : ℚ) ^ p * x / 2 ^ s
            - 3 ^ p * x' / 2 ^ s| := by
      rw [hfactor, abs_mul]
      have : |(3 : ℚ) ^ p / 2 ^ s| = 3 ^ p / 2 ^ s := by
        rw [abs_of_pos (by positivity)]
      rw [this]
      field_simp
    rw [h3]
    calc (2 : ℚ) ^ s / 3 ^ p * |(3 : ℚ) ^ p * x / 2 ^ s
            - 3 ^ p * x' / 2 ^ s|
        ≤ (3 * A / y) * (p / 3) :=
          mul_le_mul hscale hband (abs_nonneg _)
            (by positivity)
      _ = p * A / y := by ring
      _ ≤ s * A / y := by
          apply div_le_div_of_nonneg_right _ hy.le
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hp) hA.le
  -- Card ≤ max - min + 1 ≤ s * A / y + 1.
  obtain ⟨m, hmX, hm⟩ := X.exists_min_image id hne
  obtain ⟨M, hMX, hM⟩ := X.exists_max_image id hne
  have hsub : X ⊆ Finset.Icc m M := by
    intro x hx
    simp only [Finset.mem_Icc]
    exact ⟨hm x hx, hM x hx⟩
  have hMm : m ≤ M := hm M hMX
  have hcard : X.card ≤ M - m + 1 := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  have hdiff' := hdiff M hMX m hmX
  rw [abs_le] at hdiff'
  have hcast : ((M - m + 1 : ℕ) : ℚ) ≤ s * A / y + 1 := by
    have e : ((M - m + 1 : ℕ) : ℚ) = (M : ℚ) - m + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hMm]
    rw [e]
    linarith [hdiff'.2]
  exact le_trans (by exact_mod_cast hcard) hcast

/-- Lemma A (charging), corrected form: rows `S` with carried
entrance data `(sOf, yOf, pOf)`, arm in the octave `[2^k, 2^(k+1))`,
satisfying the record inequality at `(sOf n, yOf n)`, are charged
against `marked` at rate `160 k^2 2^k / 2^j` per marked value. -/
theorem marked_entrance_card_le {k j : ℕ} {S marked : Finset ℕ}
    {arm sOf yOf pOf : ℕ → ℕ}
    (hk : 1 ≤ k) (hj : j ≤ k + 3)
    (harm_inj : Set.InjOn arm S)
    (harm_oct : ∀ n ∈ S, 2 ^ k ≤ arm n ∧ arm n < 2 * 2 ^ k)
    (hs : ∀ n ∈ S, sOf n ≤ 6 * k)
    (hy_mem : ∀ n ∈ S, yOf n ∈ marked)
    (hy_ge : ∀ n ∈ S, 2 ^ (j - 1) ≤ yOf n)
    (hsy : ∀ n ∈ S, sOf n < yOf n)
    (hp : ∀ n ∈ S, pOf n ≤ sOf n)
    (hrec : ∀ n ∈ S,
      (yOf n : ℚ) - pOf n / 3 ≤ 3 ^ pOf n * arm n / 2 ^ sOf n ∧
        3 ^ pOf n * (arm n : ℚ) / 2 ^ sOf n ≤ (yOf n : ℚ)) :
    S.card * 2 ^ j ≤ 160 * k ^ 2 * 2 ^ k * marked.card := by
  classical
  -- Fiber over (s, y) ∈ range (6k+1) ×ˢ marked.
  have hmem : ∀ n ∈ S, (sOf n, yOf n)
      ∈ Finset.range (6 * k + 1) ×ˢ marked := by
    intro n hn
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by have := hs n hn; omega, hy_mem n hn⟩
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  -- Bound each fiber: card * 2^(j-1) ≤ s * 2^k + 2^(j-1).
  have hfiber : ∀ q ∈ Finset.range (6 * k + 1) ×ˢ marked,
      (S.filter (fun n => (sOf n, yOf n) = q)).card * 2 ^ (j - 1)
        ≤ q.1 * 2 ^ k + 2 ^ (j - 1) := by
    intro q hq
    obtain ⟨s, y⟩ := q
    simp only [Finset.mem_product, Finset.mem_range] at hq
    set F := S.filter (fun n => (sOf n, yOf n) = (s, y)) with hF
    rcases F.eq_empty_or_nonempty with hFempty | hne
    · rw [hFempty]
      simp only [Finset.card_empty, zero_mul]
      exact Nat.zero_le _
    obtain ⟨n₀, hn₀⟩ := hne
    have hn₀S : n₀ ∈ S := (Finset.mem_filter.mp hn₀).1
    have hn₀eq : sOf n₀ = s ∧ yOf n₀ = y := by
      have := (Finset.mem_filter.mp hn₀).2
      exact Prod.mk.injEq .. |>.mp this
    -- All rows in the fiber share p = pOf n₀, by p_unique.
    have hp_eq : ∀ n ∈ F, pOf n = pOf n₀ := by
      intro n hn
      have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
      have hneq : sOf n = s ∧ yOf n = y :=
        Prod.mk.injEq .. |>.mp (Finset.mem_filter.mp hn).2
      have h1 := hrec n hnS
      have h2 := hrec n₀ hn₀S
      rw [hneq.1, hneq.2] at h1
      rw [hn₀eq.1, hn₀eq.2] at h2
      exact p_unique (harm_oct n hnS) (harm_oct n₀ hn₀S)
        (by have := hp n hnS; have := hsy n hnS; omega) h1 h2
    -- Image under arm, card preserved by injectivity.
    have hcard_img : (F.image arm).card = F.card :=
      Finset.card_image_of_injOn
        (harm_inj.mono (fun n hn => (Finset.mem_filter.mp hn).1))
    have hbound : ((F.image arm).card : ℚ)
        ≤ s * 2 ^ k / y + 1 := by
      have hb := fiber_card_le (A := 2 ^ k) (s := s) (y := y)
        (p := pOf n₀) (X := F.image arm) ?_ ?_ ?_ ?_
      · push_cast at hb
        exact hb
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        exact harm_oct n (Finset.mem_filter.mp hn).1
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
        have hneq : sOf n = s ∧ yOf n = y :=
          Prod.mk.injEq .. |>.mp (Finset.mem_filter.mp hn).2
        have h := hrec n hnS
        rw [hneq.1, hneq.2, hp_eq n hn] at h
        exact h
      · have := hp n₀ hn₀S; omega
      · have := hsy n₀ hn₀S; omega
    rw [hcard_img] at hbound
    -- Multiply through by 2^(j-1) ≤ y.
    have hy_pos : (0 : ℚ) < y := by
      have := hsy n₀ hn₀S
      exact_mod_cast (by omega : 0 < y)
    have hge : (2 : ℚ) ^ (j - 1) ≤ y := by
      have h := hy_ge n₀ hn₀S
      rw [hn₀eq.2] at h
      exact_mod_cast h
    have hmul : (F.card : ℚ) * 2 ^ (j - 1)
        ≤ s * 2 ^ k + 2 ^ (j - 1) := by
      have h1 : (F.card : ℚ) * 2 ^ (j - 1)
          ≤ (s * 2 ^ k / y + 1) * 2 ^ (j - 1) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      have h2 : (s * 2 ^ k / y : ℚ) * 2 ^ (j - 1) ≤ s * 2 ^ k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hy_pos]
        have : (s : ℚ) * 2 ^ k * 2 ^ (j - 1)
            ≤ s * 2 ^ k * y :=
          mul_le_mul_of_nonneg_left hge (by positivity)
        linarith [this]
      nlinarith [h1, h2, hge]
    exact_mod_cast hmul
  -- Sum the fiber bounds and finish with arithmetic.
  have hsum : (∑ q ∈ Finset.range (6 * k + 1) ×ˢ marked,
        (S.filter (fun n => (sOf n, yOf n) = q)).card) * 2 ^ (j - 1)
      ≤ marked.card * ((18 * k ^ 2 + 3 * k) * 2 ^ k
          + (6 * k + 1) * 2 ^ (j - 1)) := by
    rw [Finset.sum_mul]
    calc ∑ q ∈ Finset.range (6 * k + 1) ×ˢ marked,
          (S.filter (fun n => (sOf n, yOf n) = q)).card * 2 ^ (j - 1)
        ≤ ∑ q ∈ Finset.range (6 * k + 1) ×ˢ marked,
            (q.1 * 2 ^ k + 2 ^ (j - 1)) :=
          Finset.sum_le_sum hfiber
      _ = marked.card * ((18 * k ^ 2 + 3 * k) * 2 ^ k
            + (6 * k + 1) * 2 ^ (j - 1)) := by
          have hgauss : ∑ s ∈ Finset.range (6 * k + 1), s
              = 18 * k ^ 2 + 3 * k := by
            rw [Finset.sum_range_id,
              show 6 * k + 1 - 1 = 6 * k from rfl]
            have heq : (6 * k + 1) * (6 * k)
                = 2 * (18 * k ^ 2 + 3 * k) := by ring
            omega
          rw [Finset.sum_product]
          have hinner : ∀ x : ℕ, ∑ _y ∈ marked,
                ((x, _y).1 * 2 ^ k + 2 ^ (j - 1))
              = marked.card * (x * 2 ^ k + 2 ^ (j - 1)) := by
            intro x
            simp [Finset.sum_const]
          simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.sum_mul, hgauss]
          simp [Finset.sum_const, Finset.card_range]
  -- Multiply by 2: 2^j ≤ 2 * 2^(j-1) (also at j = 0), and
  -- 2^j ≤ 8 * 2^k from j ≤ k + 3.
  have h2j : 2 ^ j ≤ 2 * 2 ^ (j - 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · rw [← pow_succ', Nat.sub_add_cancel hjpos]
  have h2jk : 2 ^ j ≤ 8 * 2 ^ k := by
    calc 2 ^ j ≤ 2 ^ (k + 3) :=
          Nat.pow_le_pow_right (by norm_num) hj
      _ = 8 * 2 ^ k := by rw [pow_add]; ring
  have h2jm1 : 2 ^ (j - 1) ≤ 8 * 2 ^ k :=
    le_trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.sub_le j 1)) h2jk
  have hB8 : (6 * k + 1) * 2 ^ (j - 1)
      ≤ (6 * k + 1) * (8 * 2 ^ k) :=
    Nat.mul_le_mul_left _ h2jm1
  have hstep : (∑ q ∈ Finset.range (6 * k + 1) ×ˢ marked,
        (S.filter (fun n => (sOf n, yOf n) = q)).card) * 2 ^ j
      ≤ 2 * (marked.card * ((18 * k ^ 2 + 3 * k) * 2 ^ k
          + (6 * k + 1) * 2 ^ (j - 1))) := by
    calc _ ≤ (∑ q ∈ Finset.range (6 * k + 1) ×ˢ marked,
            (S.filter (fun n => (sOf n, yOf n) = q)).card)
          * (2 * 2 ^ (j - 1)) :=
          Nat.mul_le_mul_left _ h2j
      _ = 2 * ((∑ q ∈ Finset.range (6 * k + 1) ×ˢ marked,
            (S.filter (fun n => (sOf n, yOf n) = q)).card)
          * 2 ^ (j - 1)) := by ring
      _ ≤ 2 * (marked.card * ((18 * k ^ 2 + 3 * k) * 2 ^ k
            + (6 * k + 1) * 2 ^ (j - 1))) :=
          Nat.mul_le_mul_left _ hsum
  refine le_trans hstep ?_
  have hcoeff : 36 * k ^ 2 + 102 * k + 16 ≤ 160 * k ^ 2 := by
    have h1 : 102 * k ≤ 102 * k ^ 2 := by
      apply Nat.mul_le_mul_left
      nlinarith [hk]
    have h2 : 16 ≤ 16 * k ^ 2 := by
      have : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
      nlinarith [this]
    omega
  have hbracket : 2 * ((18 * k ^ 2 + 3 * k) * 2 ^ k
        + (6 * k + 1) * 2 ^ (j - 1))
      ≤ 160 * k ^ 2 * 2 ^ k := by
    calc 2 * ((18 * k ^ 2 + 3 * k) * 2 ^ k
            + (6 * k + 1) * 2 ^ (j - 1))
        ≤ 2 * ((18 * k ^ 2 + 3 * k) * 2 ^ k
            + (6 * k + 1) * (8 * 2 ^ k)) := by
          apply Nat.mul_le_mul_left
          exact Nat.add_le_add_left hB8 _
      _ = (36 * k ^ 2 + 102 * k + 16) * 2 ^ k := by ring
      _ ≤ (160 * k ^ 2) * 2 ^ k :=
          Nat.mul_le_mul_right _ hcoeff
      _ = 160 * k ^ 2 * 2 ^ k := by ring
  calc 2 * (marked.card * ((18 * k ^ 2 + 3 * k) * 2 ^ k
          + (6 * k + 1) * 2 ^ (j - 1)))
      = marked.card * (2 * ((18 * k ^ 2 + 3 * k) * 2 ^ k
          + (6 * k + 1) * 2 ^ (j - 1))) := by ring
    _ ≤ marked.card * (160 * k ^ 2 * 2 ^ k) :=
        Nat.mul_le_mul_left _ hbracket
    _ = 160 * k ^ 2 * 2 ^ k * marked.card := by ring

end ClockCharging

namespace ClockMarked

open Finset CollatzConjecture CollatzConjecture.RecordInequality

/-- `J i y` depends only on `y` modulo `2^i`: shifting by a multiple
of `2^i` does not change the first `i` parity bits. -/
lemma J_add_two_pow_mul (i y t : ℕ) : J i (y + 2 ^ i * t) = J i y := by
  simp only [ClockRegimeEq.J_eq_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hsplit : 2 ^ i * t = 2 ^ s * (2 ^ (i - s) * t) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hs.le]
  rw [hsplit, shortcutIterate_add_two_pow_mul]
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ (i - s) = 2 * u := by
    obtain ⟨u, hu⟩ : 2 ∣ 2 ^ (i - s) :=
      dvd_pow_self 2 (by omega : i - s ≠ 0)
    exact ⟨u, hu⟩
  rw [hu]
  have : 3 ^ shortcutOddCount s y * (2 * u * t)
      = 2 * (3 ^ shortcutOddCount s y * (u * t)) := by ring
  rw [this, Nat.add_mul_mod_self_left]

/-- One more segPrefix step appends the next parity bit. -/
lemma J_succ_append (i y : ℕ) :
    J (i + 1) y = J i y + (shortcutStep^[i] y) % 2 := by
  simp only [ClockRegimeEq.J_eq_sum]
  rw [Finset.sum_range_succ]

/-- Exact exponential sum over a complete block of residues. -/
lemma exp_sum_range_pow (i : ℕ) (lam : ℝ) :
    ∑ y ∈ Finset.range (2 ^ i),
        Real.exp (lam * (2 * (J i y : ℝ) - i))
      = (Real.exp lam + Real.exp (-lam)) ^ i := by
  induction i with
  | zero =>
      simp [ClockRegimeEq.J_eq_sum]
  | succ i ih =>
      have hsplit : (2 : ℕ) ^ (i + 1) = 2 ^ i + 2 ^ i := by
        rw [pow_succ]; ring
      rw [hsplit, Finset.sum_range_add]
      have hpair : ∀ y : ℕ,
          Real.exp (lam * (2 * (J (i + 1) y : ℝ) - ((i + 1 : ℕ) : ℝ)))
            + Real.exp (lam * (2 * (J (i + 1) (2 ^ i + y) : ℝ) - ((i + 1 : ℕ) : ℝ)))
          = Real.exp (lam * (2 * (J i y : ℝ) - i))
            * (Real.exp lam + Real.exp (-lam)) := by
        intro y
        have hJ1 : J (i + 1) y = J i y + (shortcutStep^[i] y) % 2 :=
          J_succ_append i y
        have hJ2 : J (i + 1) (2 ^ i + y)
            = J i y + (1 - (shortcutStep^[i] y) % 2) := by
          rw [J_succ_append]
          have hJy : J i (2 ^ i + y) = J i y := by
            rw [Nat.add_comm (2 ^ i) y]
            have := J_add_two_pow_mul i y 1
            rwa [mul_one] at this
          rw [hJy]
          congr 1
          have hshift : shortcutStep^[i] (2 ^ i + y)
              = shortcutStep^[i] y + 3 ^ shortcutOddCount i y := by
            rw [Nat.add_comm (2 ^ i) y]
            have := shortcutIterate_add_two_pow_mul i y 1
            rwa [mul_one, mul_one] at this
          rw [hshift]
          have hodd : 3 ^ shortcutOddCount i y % 2 = 1 := by
            rw [Nat.pow_mod]
            simp
          have hb : (shortcutStep^[i] y) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          omega
        have hb : (shortcutStep^[i] y) % 2 = 0
            ∨ (shortcutStep^[i] y) % 2 = 1 := by
          have := Nat.mod_lt (shortcutStep^[i] y) (by norm_num : 0 < 2)
          omega
        have e : ∀ c : ℝ,
            Real.exp (lam * (2 * ((J i y : ℝ) + c) - ((i : ℝ) + 1)))
              = Real.exp (lam * (2 * (J i y : ℝ) - i))
                * Real.exp (lam * (2 * c - 1)) := by
          intro c
          rw [← Real.exp_add]
          congr 1
          ring
        rcases hb with hb | hb
        · rw [hJ1, hJ2, hb]; push_cast; rw [e 0, e 1]; ring_nf
        · rw [hJ1, hJ2, hb]; push_cast; rw [e 1, e 0]; ring_nf
      have hsum_pair :
          (∑ y ∈ Finset.range (2 ^ i),
              Real.exp (lam * (2 * (J (i + 1) y : ℝ) - ((i + 1 : ℕ) : ℝ))))
            + (∑ y ∈ Finset.range (2 ^ i),
              Real.exp (lam * (2 * (J (i + 1) (2 ^ i + y) : ℝ)
                - ((i + 1 : ℕ) : ℝ))))
          = ∑ y ∈ Finset.range (2 ^ i),
              Real.exp (lam * (2 * (J i y : ℝ) - i))
                * (Real.exp lam + Real.exp (-lam)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => hpair y
      rw [hsum_pair, ← Finset.sum_mul, ih, pow_succ]

/-- Exponential sum over `range (2^(i+d))`: the block sum repeated
`2^d` times by shift invariance. -/
lemma exp_sum_range_add (i d : ℕ) (lam : ℝ) :
    ∑ y ∈ Finset.range (2 ^ (i + d)),
        Real.exp (lam * (2 * (J i y : ℝ) - i))
      = 2 ^ d * (Real.exp lam + Real.exp (-lam)) ^ i := by
  induction d with
  | zero => simp [exp_sum_range_pow]
  | succ d ih =>
      have hsplit : (2 : ℕ) ^ (i + (d + 1))
          = 2 ^ (i + d) + 2 ^ (i + d) := by
        rw [show i + (d + 1) = (i + d) + 1 by ring, pow_succ]; ring
      rw [hsplit, Finset.sum_range_add, ih]
      have hshift : ∀ y : ℕ, J i (2 ^ (i + d) + y) = J i y := by
        intro y
        rw [Nat.add_comm]
        have h : (2 : ℕ) ^ (i + d) = 2 ^ i * 2 ^ d := by rw [pow_add]
        rw [h]
        exact J_add_two_pow_mul i y (2 ^ d)
      simp_rw [hshift]
      rw [ih]
      ring

/-- Per-segPrefix Chernoff tail: for `1 ≤ i ≤ j`, the values below `2^j`
marked at segPrefix `i` number at most `2^(j+1) * exp (-(L^2)/3200)`. -/
lemma segPrefix_card_le {L j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (((Finset.range (2 ^ j)).filter
      (fun y => (L : ℤ) ^ 2 * j < 1600 * ((2 * J i y : ℤ) - i) ^ 2)).card
        : ℝ)
      ≤ 2 ^ (j + 1) * Real.exp (-(L : ℝ) ^ 2 / 3200) := by
  classical
  set A := (Finset.range (2 ^ j)).filter
    (fun y => (L : ℤ) ^ 2 * j < 1600 * ((2 * J i y : ℤ) - i) ^ 2) with hA
  set t : ℝ := L * Real.sqrt j / 40 with ht
  set lam : ℝ := t / i with hlam
  have ht_nonneg : 0 ≤ t := by positivity
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have ht_sq : t ^ 2 = (L : ℝ) ^ 2 * j / 1600 := by
    rw [ht]
    have : (Real.sqrt (j : ℝ)) ^ 2 = j :=
      Real.sq_sqrt (by positivity)
    field_simp
    nlinarith [this]
  -- Each marked value contributes exp (lam * t) to the two-sided sum.
  have hcontrib : ∀ y ∈ A, Real.exp (lam * t)
      ≤ Real.exp (lam * (2 * (J i y : ℝ) - i))
        + Real.exp (-lam * (2 * (J i y : ℝ) - i)) := by
    intro y hy
    rw [hA, Finset.mem_filter] at hy
    have hsq : t ^ 2 < (2 * (J i y : ℝ) - i) ^ 2 := by
      have h := hy.2
      have h' : ((L : ℤ) ^ 2 * j : ℝ)
          < (1600 * ((2 * J i y : ℤ) - i) ^ 2 : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      rw [ht_sq]
      linarith
    have habs : t < |(2 * (J i y : ℝ) - i)| := by
      rw [← sq_lt_sq₀ ht_nonneg (abs_nonneg _), sq_abs]
      exact hsq
    have hlam_nonneg : 0 ≤ lam := by positivity
    have h1 : Real.exp (lam * t)
        ≤ Real.exp (lam * |(2 * (J i y : ℝ) - i)|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs.le hlam_nonneg)
    refine le_trans h1 ?_
    by_cases hsign : 0 ≤ (2 * (J i y : ℝ) - i)
    · rw [abs_of_nonneg hsign]
      have := Real.exp_pos (-lam * (2 * (J i y : ℝ) - i))
      linarith
    · rw [abs_of_neg (lt_of_not_ge hsign)]
      have e : lam * (-(2 * (J i y : ℝ) - i))
          = -lam * (2 * (J i y : ℝ) - i) := by ring
      rw [e]
      have := Real.exp_pos (lam * (2 * (J i y : ℝ) - i))
      linarith
  -- Sum over A, then enlarge to the full range and evaluate exactly.
  have hsum_le : (A.card : ℝ) * Real.exp (lam * t)
      ≤ 2 ^ (j + 1) * Real.exp (i * lam ^ 2 / 2) := by
    have h1 : (A.card : ℝ) * Real.exp (lam * t)
        ≤ ∑ y ∈ A, (Real.exp (lam * (2 * (J i y : ℝ) - i))
            + Real.exp (-lam * (2 * (J i y : ℝ) - i))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hcontrib
    have hsub : A ⊆ Finset.range (2 ^ j) := Finset.filter_subset _ _
    have h2 : ∑ y ∈ A, (Real.exp (lam * (2 * (J i y : ℝ) - i))
            + Real.exp (-lam * (2 * (J i y : ℝ) - i)))
        ≤ ∑ y ∈ Finset.range (2 ^ j),
            (Real.exp (lam * (2 * (J i y : ℝ) - i))
            + Real.exp (-lam * (2 * (J i y : ℝ) - i))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun y _ _ => by positivity)
    have h3 : ∑ y ∈ Finset.range (2 ^ j),
            (Real.exp (lam * (2 * (J i y : ℝ) - i))
            + Real.exp (-lam * (2 * (J i y : ℝ) - i)))
        = 2 ^ (j - i) * ((Real.exp lam + Real.exp (-lam)) ^ i
            + (Real.exp (-lam) + Real.exp (- -lam)) ^ i) := by
      rw [Finset.sum_add_distrib]
      have e1 := exp_sum_range_add i (j - i) lam
      have e2 := exp_sum_range_add i (j - i) (-lam)
      rw [Nat.add_sub_cancel' hij] at e1 e2
      rw [e1, e2]
      ring
    have hcosh : Real.exp lam + Real.exp (-lam)
        ≤ 2 * Real.exp (lam ^ 2 / 2) := by
      have h := Real.cosh_le_exp_half_sq lam
      rw [Real.cosh_eq] at h
      linarith
    have hcosh_nonneg : 0 ≤ Real.exp lam + Real.exp (-lam) := by positivity
    have hpow : (Real.exp lam + Real.exp (-lam)) ^ i
        ≤ (2 * Real.exp (lam ^ 2 / 2)) ^ i :=
      pow_le_pow_left₀ hcosh_nonneg hcosh i
    refine le_trans h1 (le_trans h2 ?_)
    rw [h3]
    have h2' : (Real.exp (-lam) + Real.exp (- -lam)) ^ i
        = (Real.exp lam + Real.exp (-lam)) ^ i := by
      rw [neg_neg, add_comm]
    rw [h2']
    have h4 : (2 : ℝ) ^ (j - i) * ((2 * Real.exp (lam ^ 2 / 2)) ^ i
        + (2 * Real.exp (lam ^ 2 / 2)) ^ i)
        = 2 ^ (j + 1) * Real.exp (i * lam ^ 2 / 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have e1 : (2 : ℝ) ^ (j - i) * (2 ^ i * Real.exp (i * (lam ^ 2 / 2))
          + 2 ^ i * Real.exp (i * (lam ^ 2 / 2)))
          = 2 * (2 ^ (j - i) * 2 ^ i) * Real.exp (i * (lam ^ 2 / 2)) := by
        ring
      rw [e1, ← pow_add, Nat.sub_add_cancel hij, pow_succ]; ring_nf
    calc (2 : ℝ) ^ (j - i) * ((Real.exp lam + Real.exp (-lam)) ^ i
          + (Real.exp lam + Real.exp (-lam)) ^ i)
        ≤ (2 : ℝ) ^ (j - i) * ((2 * Real.exp (lam ^ 2 / 2)) ^ i
          + (2 * Real.exp (lam ^ 2 / 2)) ^ i) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hpow]
      _ = 2 ^ (j + 1) * Real.exp (i * lam ^ 2 / 2) := h4
  -- Divide by exp (lam * t) = exp (t^2 / i) and compare exponents.
  have hlam_t : lam * t = t ^ 2 / i := by
    rw [hlam]; field_simp
  have hdiv : (A.card : ℝ)
      ≤ 2 ^ (j + 1) * Real.exp (i * lam ^ 2 / 2 - t ^ 2 / i) := by
    have hpos : (0 : ℝ) < Real.exp (lam * t) := Real.exp_pos _
    apply le_of_mul_le_mul_right _ hpos
    refine le_trans hsum_le ?_
    have e : (2 : ℝ) ^ (j + 1) * Real.exp (i * lam ^ 2 / 2 - t ^ 2 / i)
          * Real.exp (lam * t)
        = 2 ^ (j + 1) * Real.exp (i * lam ^ 2 / 2) := by
      rw [mul_assoc, ← Real.exp_add, hlam_t,
        show i * lam ^ 2 / 2 - t ^ 2 / i + t ^ 2 / i
          = i * lam ^ 2 / 2 by ring]
    rw [e]
  refine le_trans hdiv ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hlam_sq : i * lam ^ 2 / 2 - t ^ 2 / i = -(t ^ 2) / (2 * i) := by
    rw [hlam]
    field_simp
    ring
  rw [hlam_sq, ht_sq]
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hfrac : (L : ℝ) ^ 2 / 3200
      ≤ ((L : ℝ) ^ 2 * j / 1600) / (2 * i) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hi_le_j : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith [hL, hi_le_j, hi_pos]
  rw [neg_div]
  linarith [hfrac]

/-- Lemma B (marked count): values below `2^j` marked at some segPrefix
`i ≤ j` number at most `j * 2^(j+1) * exp (-(L^2)/3200)`. -/
theorem marked_card_le (j L : ℕ) :
    (((Finset.range (2 ^ j)).filter
      (fun y => ∃ i ≤ j,
        (L : ℤ) ^ 2 * j < 1600 * ((2 * J i y : ℤ) - i) ^ 2)).card : ℝ)
      ≤ j * 2 ^ (j + 1) * Real.exp (-(L : ℝ) ^ 2 / 3200) := by
  classical
  set M := (Finset.range (2 ^ j)).filter
    (fun y => ∃ i ≤ j,
      (L : ℤ) ^ 2 * j < 1600 * ((2 * J i y : ℤ) - i) ^ 2) with hM
  set A : ℕ → Finset ℕ := fun i => (Finset.range (2 ^ j)).filter
    (fun y => (L : ℤ) ^ 2 * j < 1600 * ((2 * J i y : ℤ) - i) ^ 2) with hA
  have hsub : M ⊆ (Finset.Icc 1 j).biUnion A := by
    intro y hy
    rw [hM, Finset.mem_filter] at hy
    obtain ⟨hy_range, i, hij, hmark⟩ := hy
    have hi : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exfalso
        simp [ClockRegimeEq.J_eq_sum] at hmark
        have : (0 : ℤ) ≤ (L : ℤ) ^ 2 * j := by positivity
        omega
      · exact hpos
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_Icc.mpr ⟨hi, hij⟩,
      Finset.mem_filter.mpr ⟨hy_range, hmark⟩⟩
  have hcard : (M.card : ℝ)
      ≤ ∑ i ∈ Finset.Icc 1 j, ((A i).card : ℝ) := by
    have h1 : M.card ≤ ∑ i ∈ Finset.Icc 1 j, (A i).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast h1
  refine le_trans hcard ?_
  have hbound : ∀ i ∈ Finset.Icc 1 j,
      ((A i).card : ℝ) ≤ 2 ^ (j + 1) * Real.exp (-(L : ℝ) ^ 2 / 3200) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact segPrefix_card_le hi.1 hi.2
  calc ∑ i ∈ Finset.Icc 1 j, ((A i).card : ℝ)
      ≤ ∑ _i ∈ Finset.Icc 1 j,
          (2 : ℝ) ^ (j + 1) * Real.exp (-(L : ℝ) ^ 2 / 3200) :=
        Finset.sum_le_sum hbound
    _ = j * 2 ^ (j + 1) * Real.exp (-(L : ℝ) ^ 2 / 3200) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [nsmul_eq_mul]
        ring

end ClockMarked

namespace ClockDescent

open CollatzConjecture CollatzConjecture.RecordInequality

/-- Rational certificate `1.58 < log₂3`: `2^158 < 3^100`. -/
theorem theta_cert_lo : 2 ^ 158 < 3 ^ 100 := by decide

set_option exponentiation.threshold 512 in
/-- Rational certificate `log₂3 < 1.585`: `3^200 < 2^317`. -/
theorem theta_cert_hi : 3 ^ 200 < 2 ^ 317 := by decide

/-- `158/100 < log₂3 < 317/200` from the rational certificates. -/
theorem logb_two_three_bounds :
    158 / 100 < Real.logb 2 3 ∧ Real.logb 2 3 < 317 / 200 := by
  constructor
  · have h : Real.logb 2 ((2 : ℝ) ^ 158) < Real.logb 2 ((3 : ℝ) ^ 100) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          ← Nat.cast_pow, ← Nat.cast_pow]
        exact_mod_cast theta_cert_lo)
    rw [Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
    have h' : (158 : ℝ) < 100 * Real.logb 2 3 := by exact_mod_cast h
    linarith
  · have h : Real.logb 2 ((3 : ℝ) ^ 200) < Real.logb 2 ((2 : ℝ) ^ 317) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ← Nat.cast_pow, ← Nat.cast_pow]
        exact_mod_cast theta_cert_hi)
    rw [Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
    have h' : 200 * Real.logb 2 3 < (317 : ℝ) := by exact_mod_cast h
    linarith

/-- The odd-input count never exceeds the number of steps. -/
lemma J_le : ∀ t x : ℕ, J t x ≤ t := by
  intro t
  induction t with
  | zero => intro x; simp [ClockRegimeEq.J_eq_sum]
  | succ t ih =>
    intro x
    rw [J_succ]
    have h1 : x % 2 ≤ 1 := by have := Nat.mod_lt x (show 0 < 2 by norm_num); omega
    have h2 := ih (shortcutStep x)
    omega

/-- Excess bound: `E t x ≤ (J t x / 2) * (3/2)^(J t x)`.  Each odd
step contributes half a suffix multiplier `3^a / 2^b ≤ (3/2)^a`
with `a ≤ J t x`.  This replaces the skeleton's false `c ≤ 3^p`
affine claim. -/
theorem excess_le : ∀ t x : ℕ,
    E t x ≤ (J t x : ℚ) / 2 * (3 / 2) ^ J t x := by
  intro t
  induction t with
  | zero => intro x; simp [ClockRegimeEq.E_eq, ClockRegimeEq.J_eq_sum, ClockRegimeEq.m_eq]
  | succ t ih =>
    intro x
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [E_succ_even h, J_succ, h, zero_add]
      exact ih (shortcutStep x)
    · rw [E_succ_odd h, J_succ, h]
      set a := J t (shortcutStep x) with ha
      have hih := ih (shortcutStep x)
      have hm : m t (shortcutStep x) ≤ (3 / 2 : ℚ) ^ a := by
        simp only [ClockRegimeEq.m_eq]
        rw [← ha]
        have hle : a ≤ t := J_le t (shortcutStep x)
        have hpow : (2 : ℚ) ^ a ≤ 2 ^ t :=
          pow_le_pow_right₀ (by norm_num) hle
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity)
          (by positivity) hpow
      have ha0 : (0 : ℚ) ≤ a := by positivity
      have hq : (0 : ℚ) ≤ (3 / 2) ^ a := by positivity
      rw [← ha] at hih
      have hpow1 : (3 / 2 : ℚ) ^ (1 + a) = 3 / 2 * (3 / 2) ^ a := by
        rw [pow_add]; ring
      rw [hpow1]
      push_cast
      nlinarith [hih, hm, ha0, hq, mul_nonneg ha0 hq]

lemma nat_le_two_pow_succ : ∀ p : ℕ, p ≤ 2 ^ (p + 1) := by
  intro p
  induction p with
  | zero => norm_num
  | succ p ih =>
    have h : 2 ^ (p + 1 + 1) = 2 * 2 ^ (p + 1) := by
      rw [pow_succ]; ring
    have hpos : 0 < 2 ^ (p + 1) := pow_pos (by norm_num) _
    omega

/-- `E t x ≤ 3^(J t x)`, since `(p/2) * (3/2)^p ≤ 3^p` iff
`p ≤ 2^(p+1)`. -/
theorem excess_le_pow_three (t x : ℕ) : E t x ≤ 3 ^ J t x := by
  refine le_trans (excess_le t x) ?_
  set p := J t x with hp
  have hple : (p : ℚ) ≤ 2 ^ (p + 1) := by
    exact_mod_cast nat_le_two_pow_succ p
  have h3 : (0 : ℚ) < 3 ^ p := by positivity
  have heq : (p : ℚ) / 2 * (3 / 2) ^ p
      = ((p : ℚ) / 2 ^ (p + 1)) * 3 ^ p := by
    rw [div_pow, pow_succ]
    field_simp
  rw [heq]
  have hfrac : (p : ℚ) / 2 ^ (p + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr hple
  nlinarith [hfrac, h3]

/-- Descent core bound: below `2^j`, after `j` steps the value is
`< 2 * 3^(J j y)` (main term `< 3^p`, excess `≤ 3^p`). -/
theorem iterate_lt_two_mul_pow_three {j y : ℕ} (hy : y < 2 ^ j) :
    shortcutStep^[j] y < 2 * 3 ^ J j y := by
  have hE := excess_le_pow_three j y
  have hdef := E_def' j y
  have hmain : m j y * y < 3 ^ J j y := by
    simp only [ClockRegimeEq.m_eq]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℚ) < 2 ^ j)]
    have hy' : (y : ℚ) < 2 ^ j := by exact_mod_cast hy
    nlinarith [hy', show (0 : ℚ) < 3 ^ J j y by positivity]
  have hlt : ((shortcutStep^[j] y : ℕ) : ℚ) < 2 * 3 ^ J j y := by
    rw [hdef]
    linarith [hE, hmain]
  exact_mod_cast hlt

/-- Unmarked at segPrefix `j` (squared threshold) plus `16 * L^2 ≤ j`
forces `320 * J j y ≤ 161 * j`, i.e. `J j y ≤ j/2 + j/320`. -/
theorem oddCount_le_of_unmarked {L j y : ℕ} (h16 : 16 * L ^ 2 ≤ j)
    (hun : 1600 * ((2 * J j y : ℤ) - j) ^ 2 ≤ (L : ℤ) ^ 2 * j) :
    320 * J j y ≤ 161 * j := by
  by_contra hcon
  push_neg at hcon
  have h16z : (16 : ℤ) * L ^ 2 ≤ j := by exact_mod_cast h16
  have hd : 2 * (j : ℤ) < 320 * ((2 * J j y : ℤ) - j) := by
    have hcon' : (161 : ℤ) * j < 320 * J j y := by exact_mod_cast hcon
    linarith
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hprod : (0 : ℤ) < (320 * ((2 * J j y : ℤ) - j) - 2 * j)
      * (320 * ((2 * J j y : ℤ) - j) + 2 * j) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [hun, h16z, hprod, hj0,
    mul_nonneg hj0 (show (0 : ℤ) ≤ (L : ℤ) ^ 2 by positivity)]

/-- Descent core inequality: `320p ≤ 161j`, `393 ≤ j`, `4j ≤ 5j'`
give `2 * 3^p < 2^j'`, by raising to the `64000`-th power and
using `3^200 < 2^317`.  The `393` threshold is sufficient via
this route, not sharp (integer core holds from `j = 341`). -/
theorem two_mul_pow_three_lt {j p j' : ℕ} (hj : 393 ≤ j)
    (hp : 320 * p ≤ 161 * j) (hj' : 4 * j ≤ 5 * j') :
    2 * 3 ^ p < 2 ^ j' := by
  have hpow : (2 * 3 ^ p) ^ 64000 < (2 ^ j') ^ 64000 := by
    have e1 : (2 * 3 ^ p) ^ 64000
        = 2 ^ 64000 * (3 ^ 200) ^ (320 * p) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hle : (3 ^ 200) ^ (320 * p) ≤ (2 ^ 317) ^ (320 * p) :=
      Nat.pow_le_pow_left theta_cert_hi.le _
    have hexp : 64000 + 101440 * p < 64000 * j' := by omega
    calc (2 * 3 ^ p) ^ 64000
        = 2 ^ 64000 * (3 ^ 200) ^ (320 * p) := e1
      _ ≤ 2 ^ 64000 * (2 ^ 317) ^ (320 * p) :=
          Nat.mul_le_mul_left _ hle
      _ = 2 ^ (64000 + 101440 * p) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
      _ < 2 ^ (64000 * j') :=
          Nat.pow_lt_pow_right (by norm_num) hexp
      _ = (2 ^ j') ^ 64000 := by rw [← pow_mul]; congr 1; ring
  by_contra hcon
  push_neg at hcon
  exact absurd (Nat.pow_le_pow_left hcon 64000) (not_le_of_gt hpow)

/-- Next stage threshold: `j' = max U ⌈4j/5⌉` in Nat form. -/
def nextStage (U j : ℕ) : ℕ := max U ((4 * j + 4) / 5)

lemma le_nextStage (U j : ℕ) : U ≤ nextStage U j := le_max_left _ _

lemma nextStage_le {U j : ℕ} (hUj : U ≤ j) (hj : 4 ≤ j) :
    nextStage U j ≤ j := by
  unfold nextStage
  exact max_le hUj (by omega)

lemma four_mul_le_five_mul_nextStage (U j : ℕ) :
    4 * j ≤ 5 * nextStage U j := by
  unfold nextStage
  have h : (4 * j + 4) / 5 ≤ max U ((4 * j + 4) / 5) := le_max_right _ _
  omega

/-- **Descent step.**  Unmarked `y < 2^j` at every segPrefix `i ≤ j`
(squared threshold), with `393 ≤ j` and `16 * L^2 ≤ j`, first
enters below `2^(nextStage U j)` at some `s ≤ j`, and the squared
segPrefix error at `s` is still within the unmarked bound. -/
theorem descent_step {L U j y : ℕ} (hj : 393 ≤ j)
    (h16 : 16 * L ^ 2 ≤ j) (hy : y < 2 ^ j)
    (hun : ∀ i ≤ j,
      1600 * ((2 * J i y : ℤ) - i) ^ 2 ≤ (L : ℤ) ^ 2 * j) :
    ∃ s ≤ j, shortcutStep^[s] y < 2 ^ nextStage U j
      ∧ (∀ t < s, 2 ^ nextStage U j ≤ shortcutStep^[t] y)
      ∧ 1600 * ((2 * J s y : ℤ) - s) ^ 2 ≤ (L : ℤ) ^ 2 * j := by
  have hp : 320 * J j y ≤ 161 * j :=
    oddCount_le_of_unmarked h16 (hun j le_rfl)
  have hcore : shortcutStep^[j] y < 2 ^ nextStage U j :=
    lt_trans (iterate_lt_two_mul_pow_three hy)
      (two_mul_pow_three_lt hj hp
        (four_mul_le_five_mul_nextStage U j))
  have hex : ∃ s, shortcutStep^[s] y < 2 ^ nextStage U j := ⟨j, hcore⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hcore, Nat.find_spec hex,
    fun t ht => ?_, hun _ (Nat.find_min' hex hcore)⟩
  have hnot := Nat.find_min hex ht
  omega

/-- Landing lower bound, when the start is at or above the
threshold: the first entrance value lies in `[2^(j'-1), 2^j')`.
False without `2^j' ≤ y` (take `y = 1`, `s = 0`). -/
theorem landing_lower {j' s y : ℕ} (hj' : 1 ≤ j')
    (hylo : 2 ^ j' ≤ y)
    (hmin : ∀ t < s, 2 ^ j' ≤ shortcutStep^[t] y)
    (hland : shortcutStep^[s] y < 2 ^ j') :
    2 ^ (j' - 1) ≤ shortcutStep^[s] y := by
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hland
      omega
    · exact h
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hprev : 2 ^ j' ≤ shortcutStep^[s'] y := hmin s' (by omega)
  rw [Function.iterate_succ_apply'] at hland ⊢
  have hle := le_two_mul_shortcutStep (shortcutStep^[s'] y)
  have hpow : 2 ^ j' = 2 * 2 ^ (j' - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj']
  omega

/-- **Centre conversion** (isolated real lemma).  Factor-2 affine
slack plus a two-sided odd-count error `|2p - s| ≤ D` place `s`
within `(317 * D + 2000)/83` of the centre `(k - U)/(1 - log₂3/2)`.
With `D = (L/4) * √(k+3)` the coefficient on `L * √(k+3)` is
`317/332 < 0.96`.  The factor-2 slack is load-bearing. -/
theorem centre_close {s p k U : ℕ} {x v D : ℝ} (hU : 1 ≤ U)
    (hxlo : (2 : ℝ) ^ k ≤ x) (hxhi : x < (2 : ℝ) ^ (k + 3))
    (hvlo : (2 : ℝ) ^ (U - 1) ≤ v) (hvhi : v < (2 : ℝ) ^ U)
    (hfaclo : (3 : ℝ) ^ p * x / (2 * 2 ^ s) ≤ v)
    (hfachi : v ≤ 2 * ((3 : ℝ) ^ p * x / 2 ^ s))
    (hD : |(2 * p : ℝ) - s| ≤ D) :
    |(s : ℝ) - ((k : ℝ) - U) / (1 - Real.logb 2 3 / 2)|
      ≤ (317 * D + 2000) / 83 := by
  obtain ⟨hθlo, hθhi⟩ := logb_two_three_bounds
  set θ := Real.logb 2 3 with hθ
  set γ : ℝ := 1 - θ / 2 with hγ
  have hγge : 83 / 400 ≤ γ := by rw [hγ]; linarith
  have hγpos : 0 < γ := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxlo
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hvlo
  set main : ℝ := (3 : ℝ) ^ p * x / 2 ^ s with hmain
  have hmainpos : 0 < main := by rw [hmain]; positivity
  -- Logarithm bounds for x and v.
  have hlogx_lo : (k : ℝ) ≤ Real.logb 2 x := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hxlo
    rwa [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hlogx_hi : Real.logb 2 x < k + 3 := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hxpos hxhi
    rw [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
    have h' : Real.logb 2 x < (k : ℝ) + 3 := by exact_mod_cast h
    linarith
  have hlogv_lo : (U : ℝ) - 1 ≤ Real.logb 2 v := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (U - 1)) hvlo
    rw [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hcast : ((U - 1 : ℕ) : ℝ) = (U : ℝ) - 1 := by
      push_cast [Nat.cast_sub hU]
      ring
    rwa [hcast] at h
  have hlogv_hi : Real.logb 2 v < U := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hvpos hvhi
    rwa [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
  -- Logarithm of the main term and the factor-2 slack.
  have hlogmain : Real.logb 2 main
      = p * θ + Real.logb 2 x - s := by
    rw [hmain, Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by positivity) (ne_of_gt hxpos),
      Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  have hfaclo' : main / 2 ≤ v := by
    have e : (3 : ℝ) ^ p * x / (2 * 2 ^ s) = main / 2 := by
      rw [hmain]; ring
    rwa [e] at hfaclo
  have herr_lo : -1 ≤ Real.logb 2 v - Real.logb 2 main := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < main / 2) hfaclo'
    rw [Real.logb_div (ne_of_gt hmainpos) (by norm_num),
      Real.logb_self_eq_one (by norm_num)] at h
    linarith
  have herr_hi : Real.logb 2 v - Real.logb 2 main ≤ 1 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      hvpos hfachi
    rw [Real.logb_mul (by norm_num) (ne_of_gt hmainpos)] at h
    have h2 : Real.logb 2 (2 : ℝ) = 1 :=
      Real.logb_self_eq_one (by norm_num)
    rw [h2] at h
    linarith
  -- Assemble: γ * s - (k - U) = (θ/2)(2p - s) + (log x - k)
  --   + (U - log v) + (log v - log main).
  have hDnn : 0 ≤ D := le_trans (abs_nonneg _) hD
  have hkey : |γ * s - ((k : ℝ) - U)| ≤ 317 / 400 * D + 5 := by
    have heq : γ * s - ((k : ℝ) - U)
        = θ / 2 * ((2 * p : ℝ) - s) + (Real.logb 2 x - k)
          + (U - Real.logb 2 v)
          + (Real.logb 2 v - Real.logb 2 main) := by
      rw [hγ, hlogmain]
      push_cast
      ring
    rw [heq]
    have h1 : |θ / 2 * ((2 * p : ℝ) - s)| ≤ 317 / 400 * D := by
      rw [abs_mul]
      have hθnn : 0 ≤ θ := by linarith
      have habs : |θ / 2| = θ / 2 := abs_of_nonneg (by linarith)
      rw [habs]
      exact mul_le_mul (by linarith : θ / 2 ≤ 317 / 400) hD
        (abs_nonneg _) (by norm_num)
    have h2 : |Real.logb 2 x - k| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    have h3 : |(U : ℝ) - Real.logb 2 v| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h4 : |Real.logb 2 v - Real.logb 2 main| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have habs1 := abs_le.mp h1
    have habs2 := abs_le.mp h2
    have habs3 := abs_le.mp h3
    have habs4 := abs_le.mp h4
    rw [abs_le]
    constructor <;> linarith [habs1.1, habs1.2, habs2.1, habs2.2,
      habs3.1, habs3.2, habs4.1, habs4.2]
  -- Divide by γ ≥ 83/400.
  have heq2 : (s : ℝ) - ((k : ℝ) - U) / (1 - Real.logb 2 3 / 2)
      = (γ * s - ((k : ℝ) - U)) / γ := by
    have hden : (1 : ℝ) - Real.logb 2 3 / 2 = γ := by rw [hγ, hθ]
    rw [hden]
    field_simp
  rw [heq2, abs_div, abs_of_pos hγpos]
  rw [div_le_iff₀ hγpos]
  have hprod : (317 / 400 * D + 5)
      ≤ (317 * D + 2000) / 83 * γ := by
    have hnn : (0 : ℝ) ≤ (317 * D + 2000) / 83 := by
      apply div_nonneg _ (by norm_num)
      linarith
    have h := mul_le_mul_of_nonneg_left hγge hnn
    have e : (317 * D + 2000) / 83 * (83 / 400)
        = 317 / 400 * D + 5 := by ring
    rwa [e] at h
  linarith [hkey, hprod]

/-- Centre conversion from an actual record landing `v = T^s x`:
the landed record inequality gives excess `≤ p/3`, and
`p ≤ 3 * 2^(U-2)` turns that into the factor-2 slack. -/
theorem centre_close_of_record {s k U x : ℕ} {D : ℝ} (hU : 2 ≤ U)
    (hxlo : 2 ^ k ≤ x) (hxhi : x < 2 ^ (k + 3))
    (hvlo : 2 ^ (U - 1) ≤ shortcutStep^[s] x)
    (hvhi : shortcutStep^[s] x < 2 ^ U)
    (hrec : ∀ i < s, shortcutStep^[s] x < shortcutStep^[i] x)
    (hp : (J s x : ℝ) ≤ 3 * (2 : ℝ) ^ (U - 2))
    (hD : |(2 * J s x : ℝ) - s| ≤ D) :
    |(s : ℝ) - ((k : ℝ) - U) / (1 - Real.logb 2 3 / 2)|
      ≤ (317 * D + 2000) / 83 := by
  obtain ⟨hE0, hE1⟩ := record_inequality s x hrec
  set p := J s x with hpdef
  set v : ℝ := ((shortcutStep^[s] x : ℕ) : ℝ) with hvdef
  set main : ℝ := (3 : ℝ) ^ p * x / 2 ^ s with hmaindef
  have hmainpos : 0 < main := by
    rw [hmaindef]
    have hxpos : 0 < x := lt_of_lt_of_le (pow_pos (by norm_num) k) hxlo
    positivity
  have hexcess : 0 ≤ v - main ∧ v - main ≤ p / 3 := by
    have hcast : ((v - main : ℝ)) =
        (((shortcutStep^[s] x : ℕ) : ℚ)
          - (3 : ℚ) ^ p / 2 ^ s * x : ℚ) := by
      rw [hvdef, hmaindef]
      push_cast
      ring
    constructor
    · rw [hcast]
      exact_mod_cast hE0
    · have hp' : ((p : ℝ) / 3) = ((p : ℚ) / 3 : ℚ) := by
        push_cast
        ring
      rw [hcast, hp']
      exact_mod_cast hE1
  have hvlo' : (2 : ℝ) ^ (U - 1) ≤ v := by
    rw [hvdef]; exact_mod_cast hvlo
  have hpow : (2 : ℝ) ^ (U - 1) = 2 * (2 : ℝ) ^ (U - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hfaclo : (3 : ℝ) ^ p * x / (2 * 2 ^ s) ≤ v := by
    have e : (3 : ℝ) ^ p * x / (2 * 2 ^ s) = main / 2 := by
      rw [hmaindef]; ring
    rw [e]
    linarith [hexcess.1, hmainpos]
  have hfachi : v ≤ 2 * ((3 : ℝ) ^ p * x / 2 ^ s) := by
    have e : (3 : ℝ) ^ p * x / 2 ^ s = main := rfl
    rw [e]
    have hple : (p : ℝ) / 3 ≤ (2 : ℝ) ^ (U - 2) := by linarith [hp]
    linarith [hexcess.1, hexcess.2, hvlo', hpow, hple]
  exact centre_close (by omega : 1 ≤ U)
    (by exact_mod_cast hxlo) (by exact_mod_cast hxhi)
    hvlo' (by rw [hvdef]; exact_mod_cast hvhi)
    hfaclo hfachi hD

end ClockDescent

namespace ClockAssembly

open Finset CollatzConjecture CollatzConjecture.RecordInequality

/-- Marked values below `2^j` at scale `L` (stage-1 predicate). -/
def markedSet (L j : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ j)).filter (ClockCharging.markedPred L j)

/-- Lemma B for `markedSet`. -/
theorem markedSet_card_le (j L : ℕ) :
    ((markedSet L j).card : ℝ)
      ≤ j * 2 ^ (j + 1) * Real.exp (-(L : ℝ) ^ 2 / 3200) := by
  have h := ClockMarked.marked_card_le j L
  unfold markedSet ClockCharging.markedPred
  exact h

/-- A strict-record entrance satisfies Lemma A's record hypothesis
with odd count `J s x`, from the landed record inequality. -/
theorem record_charging_form {s x : ℕ}
    (hrec : ∀ i < s, shortcutStep^[s] x < shortcutStep^[i] x) :
    (shortcutStep^[s] x : ℚ) - J s x / 3
        ≤ 3 ^ J s x * x / 2 ^ s ∧
      3 ^ J s x * (x : ℚ) / 2 ^ s ≤ (shortcutStep^[s] x : ℚ) := by
  obtain ⟨h0, h1⟩ := record_inequality s x hrec
  have e : (3 : ℚ) ^ J s x * x / 2 ^ s
      = (3 : ℚ) ^ J s x / 2 ^ s * x := by ring
  rw [e]
  constructor <;> linarith

/-- **Per-stage failure bound (A+B).**  Rows `S` with carried
entrance data: entrance time `sOf n ≤ 6k`, entrance value
`yOf n = T^[sOf n] (arm n)` marked at scale `(L, j)`,
`2^(j-1) ≤ yOf n < 2^j`, `sOf n < yOf n`, strict record, arm
injective in the octave `[2^k, 2^(k+1))`.  Then
`|S| ≤ 320 k^2 j 2^k exp (-(L^2)/3200)`. -/
theorem marked_failure_card_le {k j L : ℕ} {S : Finset ℕ}
    {arm sOf yOf : ℕ → ℕ}
    (hk : 1 ≤ k) (hj : j ≤ k + 3)
    (harm_inj : Set.InjOn arm S)
    (harm_oct : ∀ n ∈ S, 2 ^ k ≤ arm n ∧ arm n < 2 * 2 ^ k)
    (hs : ∀ n ∈ S, sOf n ≤ 6 * k)
    (hy_eq : ∀ n ∈ S, yOf n = shortcutStep^[sOf n] (arm n))
    (hy_marked : ∀ n ∈ S, ClockCharging.markedPred L j (yOf n))
    (hy_lt : ∀ n ∈ S, yOf n < 2 ^ j)
    (hy_ge : ∀ n ∈ S, 2 ^ (j - 1) ≤ yOf n)
    (hsy : ∀ n ∈ S, sOf n < yOf n)
    (hrec : ∀ n ∈ S, ∀ i < sOf n,
      shortcutStep^[sOf n] (arm n) < shortcutStep^[i] (arm n)) :
    (S.card : ℝ)
      ≤ 320 * k ^ 2 * j * 2 ^ k * Real.exp (-(L : ℝ) ^ 2 / 3200) := by
  classical
  have hA := ClockCharging.marked_entrance_card_le hk hj harm_inj
    harm_oct hs (marked := markedSet L j)
    (pOf := fun n => J (sOf n) (arm n))
    (fun n hn => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hy_lt n hn), hy_marked n hn⟩)
    hy_ge hsy
    (fun n _ => ClockDescent.J_le _ _)
    (fun n hn => by
      rw [hy_eq n hn]
      exact record_charging_form (hrec n hn))
  have hB := markedSet_card_le j L
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hexp : (0 : ℝ) ≤ Real.exp (-(L : ℝ) ^ 2 / 3200) :=
    Real.exp_nonneg _
  have hA' : (S.card : ℝ) * 2 ^ j
      ≤ 160 * k ^ 2 * 2 ^ k * (markedSet L j).card := by
    exact_mod_cast hA
  have hcomb : (S.card : ℝ) * 2 ^ j
      ≤ 160 * k ^ 2 * 2 ^ k
        * (j * 2 ^ (j + 1) * Real.exp (-(L : ℝ) ^ 2 / 3200)) := by
    refine le_trans hA' ?_
    apply mul_le_mul_of_nonneg_left hB
    positivity
  have hpow : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by
    rw [pow_succ]; ring
  rw [hpow] at hcomb
  apply le_of_mul_le_mul_right _ h2j
  linarith [hcomb]

/-- Stage thresholds: iterates of `nextStage U` from `j`. -/
def stageAt (U j t : ℕ) : ℕ := (ClockDescent.nextStage U)^[t] j

lemma stageAt_zero (U j : ℕ) : stageAt U j 0 = j := rfl

lemma stageAt_succ (U j t : ℕ) :
    stageAt U j (t + 1)
      = ClockDescent.nextStage U (stageAt U j t) := by
  unfold stageAt
  rw [Function.iterate_succ_apply']

lemma le_stageAt_succ (U j t : ℕ) : U ≤ stageAt U j (t + 1) := by
  rw [stageAt_succ]
  exact ClockDescent.le_nextStage U _

/-- Excess contraction: `stageAt - U ≤ (9/10)^t (j - U)` over `ℝ`,
provided `4 ≤ U` (load-bearing: for `U < 4` the stage sequence
has the fixed point `4`, so excess over `U` does not contract to
`0`; script witness).  In the application `U ≈ k^(1/4)` is huge. -/
theorem stageAt_sub_le {U j : ℕ} (hUj : U ≤ j) (hU4 : 4 ≤ U)
    (t : ℕ) :
    (stageAt U j t : ℝ) - U ≤ (9 / 10 : ℝ) ^ t * ((j : ℝ) - U) := by
  induction t with
  | zero => simp [stageAt_zero]
  | succ t ih =>
    have hstage : U ≤ stageAt U j t := by
      cases t with
      | zero => rwa [stageAt_zero]
      | succ t => exact le_stageAt_succ U j t
    have hnext : (stageAt U j (t + 1) : ℝ) - U
        ≤ 9 / 10 * ((stageAt U j t : ℝ) - U) := by
      rw [stageAt_succ]
      unfold ClockDescent.nextStage
      have hcast : ((max U ((4 * stageAt U j t + 4) / 5) : ℕ) : ℝ)
          ≤ max (U : ℝ) ((4 * stageAt U j t + 4) / 5) := by
        rw [Nat.cast_max]
        apply max_le_max le_rfl
        have h := Nat.cast_div_le (α := ℝ)
          (m := 4 * stageAt U j t + 4) (n := 5)
        push_cast at h
        linarith
      have hU' : (U : ℝ) ≤ stageAt U j t := by exact_mod_cast hstage
      have hU4' : (4 : ℝ) ≤ U := by exact_mod_cast hU4
      have hmax : max (U : ℝ) ((4 * stageAt U j t + 4) / 5)
          ≤ U + 9 / 10 * ((stageAt U j t : ℝ) - U) := by
        apply max_le
        · have : (0 : ℝ) ≤ (stageAt U j t : ℝ) - U := by linarith
          linarith
        · linarith
      linarith
    calc (stageAt U j (t + 1) : ℝ) - U
        ≤ 9 / 10 * ((stageAt U j t : ℝ) - U) := hnext
      _ ≤ 9 / 10 * ((9 / 10 : ℝ) ^ t * ((j : ℝ) - U)) := by
          apply mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (9 / 10 : ℝ) ^ (t + 1) * ((j : ℝ) - U) := by
          rw [pow_succ]; ring

/-- Stage threshold bound: `stageAt U j t ≤ U + (9/10)^t * j`. -/
theorem stageAt_le {U j : ℕ} (hUj : U ≤ j) (hU4 : 4 ≤ U) (t : ℕ) :
    (stageAt U j t : ℝ) ≤ U + (9 / 10 : ℝ) ^ t * j := by
  have h := stageAt_sub_le hUj hU4 t
  have hjU : (j : ℝ) - U ≤ j := by
    have : (0 : ℝ) ≤ U := by positivity
    linarith
  have hpow : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hjU hpow]

/-- Sum of square roots of stage thresholds:
`∑ t < T, √(stageAt U j t) ≤ T * √U + 20 * √j`. -/
theorem sum_sqrt_stageAt_le {U j : ℕ} (hUj : U ≤ j) (hU4 : 4 ≤ U)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, Real.sqrt (stageAt U j t)
      ≤ T * Real.sqrt U + 20 * Real.sqrt j := by
  have hterm : ∀ t : ℕ, Real.sqrt (stageAt U j t)
      ≤ Real.sqrt U + (19 / 20 : ℝ) ^ t * Real.sqrt j := by
    intro t
    have h1 : Real.sqrt (stageAt U j t)
        ≤ Real.sqrt (U + (9 / 10 : ℝ) ^ t * j) :=
      Real.sqrt_le_sqrt (stageAt_le hUj hU4 t)
    have h2 : Real.sqrt (U + (9 / 10 : ℝ) ^ t * j)
        ≤ Real.sqrt U + Real.sqrt ((9 / 10 : ℝ) ^ t * j) := by
      have hsq : (Real.sqrt ((U : ℝ) + (9 / 10 : ℝ) ^ t * j)) ^ 2
          ≤ (Real.sqrt U + Real.sqrt ((9 / 10 : ℝ) ^ t * j)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have ha : (Real.sqrt (U : ℝ)) ^ 2 = U :=
          Real.sq_sqrt (by positivity)
        have hb : (Real.sqrt ((9 / 10 : ℝ) ^ t * j)) ^ 2
            = (9 / 10 : ℝ) ^ t * j := Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg (U : ℝ),
          Real.sqrt_nonneg ((9 / 10 : ℝ) ^ t * j),
          mul_nonneg (Real.sqrt_nonneg (U : ℝ))
            (Real.sqrt_nonneg ((9 / 10 : ℝ) ^ t * j))]
      have hnn : (0 : ℝ)
          ≤ Real.sqrt U + Real.sqrt ((9 / 10 : ℝ) ^ t * j) := by
        positivity
      have := abs_le_of_sq_le_sq hsq hnn
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
    have h4 : Real.sqrt ((9 / 10 : ℝ) ^ t * j)
        ≤ (19 / 20 : ℝ) ^ t * Real.sqrt j := by
      have hsq : (Real.sqrt ((9 / 10 : ℝ) ^ t * j)) ^ 2
          ≤ ((19 / 20 : ℝ) ^ t * Real.sqrt j) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg (pow_nonneg (by norm_num) t) (Nat.cast_nonneg j)), mul_pow,
          Real.sq_sqrt (by exact_mod_cast Nat.zero_le j : (0:ℝ) ≤ j)]
        have hbase : (9 / 10 : ℝ) ≤ (19 / 20) ^ 2 := by norm_num
        have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9 / 10)
          hbase t
        have hj0 : (0 : ℝ) ≤ j := by positivity
        calc (9 / 10 : ℝ) ^ t * j
            ≤ ((19 / 20 : ℝ) ^ 2) ^ t * j :=
              mul_le_mul_of_nonneg_right hpow hj0
          _ = ((19 / 20 : ℝ) ^ t) ^ 2 * j := by
              rw [← pow_mul, ← pow_mul, mul_comm 2 t]
      have hnn : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ t * Real.sqrt j := by
        positivity
      have := abs_le_of_sq_le_sq hsq hnn
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
    linarith
  calc ∑ t ∈ Finset.range T, Real.sqrt (stageAt U j t)
      ≤ ∑ t ∈ Finset.range T,
          (Real.sqrt U + (19 / 20 : ℝ) ^ t * Real.sqrt j) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = T * Real.sqrt U
          + (∑ t ∈ Finset.range T, (19 / 20 : ℝ) ^ t) * Real.sqrt j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_mul]
        simp [Finset.card_range]
    _ ≤ T * Real.sqrt U + 20 * Real.sqrt j := by
        have hgeom : ∑ t ∈ Finset.range T, (19 / 20 : ℝ) ^ t ≤ 20 := by
          rw [geom_sum_eq (by norm_num : (19 / 20 : ℝ) ≠ 1)]
          have hpow : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ T := by positivity
          have heq : ((19 / 20 : ℝ) ^ T - 1) / (19 / 20 - 1)
              = 20 * (1 - (19 / 20 : ℝ) ^ T) := by ring
          rw [heq]
          linarith
        have hsqrtj : (0 : ℝ) ≤ Real.sqrt j := Real.sqrt_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hgeom hsqrtj
        linarith

/-- Per-stage error in absolute form from the squared unmarked
threshold: `1600 (2J - s)^2 ≤ L^2 j` gives `|2J - s| ≤ (L/40) √j`. -/
theorem abs_error_le_of_sq {L j s y : ℕ}
    (h : 1600 * ((2 * J s y : ℤ) - s) ^ 2 ≤ (L : ℤ) ^ 2 * j) :
    |(2 * J s y : ℝ) - s| ≤ (L / 40) * Real.sqrt j := by
  have h' : (1600 : ℝ) * ((2 * J s y : ℝ) - s) ^ 2
      ≤ (L : ℝ) ^ 2 * j := by
    have hcast : ((1600 * ((2 * J s y : ℤ) - s) ^ 2 : ℤ) : ℝ)
        ≤ (((L : ℤ) ^ 2 * j : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    linarith
  have hsq : ((2 * J s y : ℝ) - s) ^ 2
      ≤ ((L / 40) * Real.sqrt j) ^ 2 := by
    have hsqrt : (Real.sqrt (j : ℝ)) ^ 2 = j :=
      Real.sq_sqrt (by positivity)
    nlinarith [h', hsqrt, sq_nonneg (L : ℝ)]
  have hnn : (0 : ℝ) ≤ (L / 40) * Real.sqrt j := by positivity
  exact abs_le_of_sq_le_sq hsq hnn

/-- Total marked failure over `T` stages with thresholds `≤ K`:
sum of per-stage bounds. -/
theorem total_marked_failure_le {T : ℕ} {S : ℕ → Finset ℕ}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t < T, ((S t).card : ℝ) ≤ C) :
    ∑ t ∈ Finset.range T, ((S t).card : ℝ) ≤ T * C := by
  calc ∑ t ∈ Finset.range T, ((S t).card : ℝ)
      ≤ ∑ _t ∈ Finset.range T, C :=
        Finset.sum_le_sum fun t ht =>
          h t (Finset.mem_range.mp ht)
    _ = T * C := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

end ClockAssembly

namespace ClockEntrance

open Finset CollatzConjecture CollatzConjecture.RecordInequality

/-- Odd count splits over consecutive orbit segments. -/
theorem J_add (a b x : ℕ) :
    J (a + b) x = J a x + J b (shortcutStep^[a] x) := by
  simp only [ClockRegimeEq.J_eq_sum]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show a + i = i + a from by ring, Function.iterate_add_apply]

/-- **Entrance invariant.**  `s` is the first time the orbit of `x`
goes below `2^(stageAt U j t)`, and the landing value lies in the
octave `[2^(stageAt U j t - 1), 2^(stageAt U j t))`.  The
first-below clause is what makes the landing a strict record
(`entrance_record`) and what the next descent step consumes. -/
def Entrance (U j x t s : ℕ) : Prop :=
  2 ^ (ClockAssembly.stageAt U j t - 1) ≤ shortcutStep^[s] x
    ∧ shortcutStep^[s] x < 2 ^ ClockAssembly.stageAt U j t
    ∧ ∀ i < s, 2 ^ ClockAssembly.stageAt U j t ≤ shortcutStep^[i] x

/-- An entrance landing is a strict record of the orbit. -/
theorem entrance_record {U j x t s : ℕ} (h : Entrance U j x t s) :
    ∀ i < s, shortcutStep^[s] x < shortcutStep^[i] x :=
  fun i hi => lt_of_lt_of_le h.2.1 (h.2.2 i hi)

/-- Base entrance: `s = 0` at stage `0` for `x` in the octave
`[2^(j-1), 2^j)`.  The octave hypothesis is load-bearing: without
the lower bound the landing need not lie in the octave. -/
theorem entrance_zero {U j x : ℕ}
    (hxlo : 2 ^ (j - 1) ≤ x) (hxhi : x < 2 ^ j) :
    Entrance U j x 0 0 :=
  ⟨hxlo, hxhi, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- Stage thresholds never exceed the initial `j` when `U ≤ j`.
Without `U ≤ j` the next threshold can exceed `j` and the octave
lower bound of the invariant fails (script witness). -/
theorem stageAt_le_initial {U j : ℕ} (hUj : U ≤ j) (t : ℕ) :
    ClockAssembly.stageAt U j t ≤ j := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [ClockAssembly.stageAt_succ]
    unfold ClockDescent.nextStage
    omega

/-- `U ≤ stageAt U j t` for every `t`, given `U ≤ j` (stage `0`
needs the hypothesis; later stages by `le_stageAt_succ`). -/
theorem le_stageAt {U j : ℕ} (hUj : U ≤ j) (t : ℕ) :
    U ≤ ClockAssembly.stageAt U j t := by
  cases t with
  | zero => exact hUj
  | succ t => exact ClockAssembly.le_stageAt_succ U j t

/-- **Descent step for the invariant.**  An unmarked entrance at
stage `t` (threshold `jt = stageAt U j t ≥ 393`,
`16 * L^2 ≤ jt`, `U ≤ jt`) extends to an entrance at stage
`t + 1` at time `s + Δ` with `Δ ≤ jt`, and the squared odd-count
error over the new segment is within the unmarked bound at scale
`jt`.  The `Δ = 0` case (possible when `nextStage U jt = jt`,
e.g. `U = jt`) is handled separately: `landing_lower` does not
apply there since `2^jt ≤ y` fails, but the old octave bound does
the job. -/
theorem entrance_succ_of_unmarked {L U j x t s : ℕ}
    (h : Entrance U j x t s)
    (hU : U ≤ ClockAssembly.stageAt U j t)
    (hj : 393 ≤ ClockAssembly.stageAt U j t)
    (h16 : 16 * L ^ 2 ≤ ClockAssembly.stageAt U j t)
    (hun : ¬ ClockCharging.markedPred L
      (ClockAssembly.stageAt U j t) (shortcutStep^[s] x)) :
    ∃ Δ ≤ ClockAssembly.stageAt U j t,
      Entrance U j x (t + 1) (s + Δ)
        ∧ 1600 * ((2 * J Δ (shortcutStep^[s] x) : ℤ) - Δ) ^ 2
            ≤ (L : ℤ) ^ 2 * ClockAssembly.stageAt U j t := by
  set jt := ClockAssembly.stageAt U j t with hjt
  set y := shortcutStep^[s] x with hy
  have hun' : ∀ i ≤ jt,
      1600 * ((2 * J i y : ℤ) - i) ^ 2 ≤ (L : ℤ) ^ 2 * jt := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    exact hun ⟨i, hi, hcon⟩
  obtain ⟨Δ, hΔle, hland, hmin, herr⟩ :=
    ClockDescent.descent_step hj h16 h.2.1 hun'
  have hnext_le : ClockDescent.nextStage U jt ≤ jt :=
    ClockDescent.nextStage_le hU (by omega)
  have hstage_succ : ClockAssembly.stageAt U j (t + 1)
      = ClockDescent.nextStage U jt :=
    ClockAssembly.stageAt_succ U j t
  refine ⟨Δ, hΔle, ⟨?_, ?_, ?_⟩, herr⟩
  · -- octave lower bound at the new stage
    rw [hstage_succ]
    have hval : shortcutStep^[s + Δ] x = shortcutStep^[Δ] y := by
      rw [hy, show s + Δ = Δ + s from by ring, Function.iterate_add_apply]
    rw [hval]
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔpos
    · simp only [Function.iterate_zero, id_eq]
      exact le_trans
        (Nat.pow_le_pow_right (by norm_num)
          (Nat.sub_le_sub_right hnext_le 1)) h.1
    · exact ClockDescent.landing_lower
        (by unfold ClockDescent.nextStage; omega)
        (hmin 0 hΔpos) hmin hland
  · -- landing below the new threshold
    rw [hstage_succ]
    have hval : shortcutStep^[s + Δ] x = shortcutStep^[Δ] y := by
      rw [hy, show s + Δ = Δ + s from by ring, Function.iterate_add_apply]
    rw [hval]
    exact hland
  · -- first-below at the new stage
    intro i hi
    rw [hstage_succ]
    rcases lt_or_ge i s with his | his
    · exact le_trans
        (Nat.pow_le_pow_right (by norm_num) hnext_le) (h.2.2 i his)
    · obtain ⟨u, rfl⟩ : ∃ u, i = s + u := ⟨i - s, by omega⟩
      have hu : u < Δ := by omega
      have hval : shortcutStep^[s + u] x = shortcutStep^[u] y := by
        rw [hy, show s + u = u + s from by ring, Function.iterate_add_apply]
      rw [hval]
      exact hmin u hu

/-- Prefix sums of segment lengths: entrance time at stage `t`. -/
def segPrefix (Δ : ℕ → ℕ) (t : ℕ) : ℕ := ∑ u ∈ Finset.range t, Δ u

lemma segPrefix_zero (Δ : ℕ → ℕ) : segPrefix Δ 0 = 0 := rfl

lemma segPrefix_succ (Δ : ℕ → ℕ) (t : ℕ) :
    segPrefix Δ (t + 1) = segPrefix Δ t + Δ t := by
  unfold segPrefix
  rw [Finset.sum_range_succ]

/-- **Entrance dichotomy (invariant induction).**  Starting from
`x` in the octave `[2^(j-1), 2^j)` with `U ≤ j`, and stage
thresholds `≥ 393` with `16 * L^2 ≤ threshold` at every stage
`< T`: either some stage `t < T` has a marked entrance (exactly
the carried data `ClockAssembly.marked_failure_card_le` counts,
with all earlier stages unmarked), or every stage `< T` entrance
is unmarked with squared segment error within bound and a stage
`T` entrance exists.  Segment lengths satisfy `Δ t ≤ stageAt U j t`,
so entrance times are at most the sum of stage thresholds.

No converse is claimed: a marked entrance at some stage does not
preclude entrances at later stages, it only stops this induction.
The threshold hypotheses are load-bearing: `descent_step` needs
`393 ≤ jt` and `16 * L^2 ≤ jt` at each stage where it is applied. -/
theorem exists_marked_or_entrance {L U j x : ℕ}
    (hUj : U ≤ j)
    (hxlo : 2 ^ (j - 1) ≤ x) (hxhi : x < 2 ^ j)
    (T : ℕ)
    (hstage : ∀ t < T, 393 ≤ ClockAssembly.stageAt U j t
      ∧ 16 * L ^ 2 ≤ ClockAssembly.stageAt U j t) :
    (∃ t < T, ∃ Δ : ℕ → ℕ,
        (∀ u < t, Entrance U j x u (segPrefix Δ u)
          ∧ ¬ ClockCharging.markedPred L
              (ClockAssembly.stageAt U j u)
              (shortcutStep^[segPrefix Δ u] x)
          ∧ Δ u ≤ ClockAssembly.stageAt U j u
          ∧ 1600 * ((2 * J (Δ u) (shortcutStep^[segPrefix Δ u] x) : ℤ)
                - Δ u) ^ 2
              ≤ (L : ℤ) ^ 2 * ClockAssembly.stageAt U j u)
        ∧ Entrance U j x t (segPrefix Δ t)
        ∧ ClockCharging.markedPred L (ClockAssembly.stageAt U j t)
            (shortcutStep^[segPrefix Δ t] x))
    ∨ (∃ Δ : ℕ → ℕ,
        (∀ u < T, Entrance U j x u (segPrefix Δ u)
          ∧ ¬ ClockCharging.markedPred L
              (ClockAssembly.stageAt U j u)
              (shortcutStep^[segPrefix Δ u] x)
          ∧ Δ u ≤ ClockAssembly.stageAt U j u
          ∧ 1600 * ((2 * J (Δ u) (shortcutStep^[segPrefix Δ u] x) : ℤ)
                - Δ u) ^ 2
              ≤ (L : ℤ) ^ 2 * ClockAssembly.stageAt U j u)
        ∧ Entrance U j x T (segPrefix Δ T)) := by
  induction T with
  | zero =>
    exact Or.inr ⟨fun _ => 0, fun u hu => absurd hu (Nat.not_lt_zero u),
      by simpa [segPrefix_zero] using entrance_zero hxlo hxhi⟩
  | succ T ih =>
    rcases ih (fun t ht => hstage t (Nat.lt_succ_of_lt ht)) with
      ⟨t, htT, Δ, hpre, hent, hmarked⟩ | ⟨Δ, hpre, hent⟩
    · exact Or.inl ⟨t, Nat.lt_succ_of_lt htT, Δ, hpre, hent, hmarked⟩
    · by_cases hmarked : ClockCharging.markedPred L
          (ClockAssembly.stageAt U j T)
          (shortcutStep^[segPrefix Δ T] x)
      · exact Or.inl ⟨T, Nat.lt_succ_self T, Δ, hpre, hent, hmarked⟩
      · obtain ⟨h393, h16⟩ := hstage T (Nat.lt_succ_self T)
        obtain ⟨d, hdle, hent', herr⟩ :=
          entrance_succ_of_unmarked hent (le_stageAt hUj T) h393 h16
            hmarked
        refine Or.inr ⟨Function.update Δ T d, ?_, ?_⟩
        · intro u hu
          have hpre_u : segPrefix (Function.update Δ T d) u
              = segPrefix Δ u := by
            unfold segPrefix
            apply Finset.sum_congr rfl
            intro v hv
            rw [Function.update_of_ne]
            have hvT : v < T := lt_of_lt_of_le
              (Finset.mem_range.mp hv) (Nat.le_of_lt_succ hu)
            omega
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hu) with huT | rfl
          · have hΔu : Function.update Δ T d u = Δ u :=
              Function.update_of_ne (by omega) d Δ
            obtain ⟨he, hun, hle, herru⟩ := hpre u huT
            rw [hpre_u, hΔu]
            exact ⟨he, hun, hle, herru⟩
          · rw [hpre_u, Function.update_self]
            exact ⟨hent, hmarked, hdle, herr⟩
        · have hpre_succ : segPrefix (Function.update Δ T d) (T + 1)
              = segPrefix Δ T + d := by
            rw [segPrefix_succ, Function.update_self]
            congr 1
            unfold segPrefix
            apply Finset.sum_congr rfl
            intro v hv
            rw [Function.update_of_ne]
            have hvT : v < T := Finset.mem_range.mp hv
            omega
          rw [hpre_succ]
          exact hent'

/-- Entrance time bound from segment bounds: `segPrefix Δ t` is at
most the sum of the first `t` stage thresholds, hence at most
`t * j`.  This does **not** by itself give `s ≤ 6k` for the
stage-4 consumer; that needs `T * j ≤ 6k` from the application. -/
theorem segPrefix_le {U j : ℕ} (hUj : U ≤ j) {Δ : ℕ → ℕ}
    (hΔ : ∀ u, Δ u ≤ ClockAssembly.stageAt U j u) (t : ℕ) :
    segPrefix Δ t ≤ t * j := by
  unfold segPrefix
  calc ∑ u ∈ Finset.range t, Δ u
      ≤ ∑ _u ∈ Finset.range t, j :=
        Finset.sum_le_sum fun u _ =>
          le_trans (hΔ u) (stageAt_le_initial hUj u)
    _ = t * j := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- `s < y` for an entrance needs a size hypothesis: if the
entrance time is below `2^(stageAt U j t - 1)` then it is below
the landing value.  Without such a hypothesis `s < y` is false
in general (script witness at small thresholds), so the stage-4
consumer's `hsy` must be supplied by the application's parameter
choices, not by the invariant alone. -/
theorem entrance_time_lt_value {U j x t s : ℕ}
    (h : Entrance U j x t s)
    (hs : s < 2 ^ (ClockAssembly.stageAt U j t - 1)) :
    s < shortcutStep^[s] x :=
  lt_of_lt_of_le hs h.1

end ClockEntrance

namespace ClockCentre

open Finset CollatzConjecture CollatzConjecture.RecordInequality

/-- **Total segment error.**  If every segment `u < T` of the
entrance decomposition satisfies the squared unmarked bound at
scale `stageAt U j u`, the total odd-count error over
`segPrefix Δ T` steps is at most `(L/40)` times the sum of square
roots of the stage thresholds.  This is the `D` the centre
conversion consumes, before `sum_sqrt_stageAt_le` bounds the sum.
Triangle inequality only: no cancellation between segments is
claimed (script: segment signs are mixed in simulation, and
aligned abstract errors attain equality, so the bound is sharp
as a triangle bound). -/
theorem total_error_le {L U j x T : ℕ} {Δ : ℕ → ℕ}
    (herr : ∀ u < T,
      1600 * ((2 * J (Δ u) (shortcutStep^[ClockEntrance.segPrefix Δ u] x) : ℤ)
          - Δ u) ^ 2
        ≤ (L : ℤ) ^ 2 * ClockAssembly.stageAt U j u) :
    |(2 * J (ClockEntrance.segPrefix Δ T) x : ℝ)
        - ClockEntrance.segPrefix Δ T|
      ≤ (L / 40) * ∑ t ∈ Finset.range T,
          Real.sqrt (ClockAssembly.stageAt U j t) := by
  induction T with
  | zero =>
    simp [ClockEntrance.segPrefix_zero, ClockRegimeEq.J_eq_sum]
  | succ T ih =>
    have ih' := ih (fun u hu => herr u (Nat.lt_succ_of_lt hu))
    have hseg := ClockAssembly.abs_error_le_of_sq (herr T (Nat.lt_succ_self T))
    rw [ClockEntrance.segPrefix_succ, ClockEntrance.J_add,
      Finset.sum_range_succ, mul_add]
    have hsplit :
        (2 * (J (ClockEntrance.segPrefix Δ T) x
            + J (Δ T) (shortcutStep^[ClockEntrance.segPrefix Δ T] x)) : ℝ)
          - (ClockEntrance.segPrefix Δ T + Δ T)
        = ((2 * J (ClockEntrance.segPrefix Δ T) x : ℝ)
            - ClockEntrance.segPrefix Δ T)
          + ((2 * J (Δ T) (shortcutStep^[ClockEntrance.segPrefix Δ T] x) : ℝ)
            - Δ T) := by
      push_cast
      ring
    push_cast
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add ih' hseg)

/-- One descent stage strictly lowers the threshold while it is
above `U`, provided `4 ≤ U`.  Below `4` this fails: `nextStage 3`
has fixed point `4` (script-checked), so `stageAt 3 j t` never
reaches `3`. -/
lemma nextStage_lt {U j : ℕ} (hU4 : 4 ≤ U) (hlt : U < j) :
    ClockDescent.nextStage U j < j := by
  unfold ClockDescent.nextStage
  omega

/-- The stage thresholds reach `U` itself, in at most `j - U`
stages.  The bound is crude (script: `T = 12` at `U = 400`,
`j = 5000`, and `T = 48` at `U = 4`, `j = 100000`; the true
rate is logarithmic by `stageAt_sub_le`), but existence of a
final stage with threshold exactly `U` is what the centre
conclusion needs: without it the landing octave is
`[2^(stageAt-1), 2^stageAt)`, not `[2^(U-1), 2^U)`, and the
centre formula at `U` is off by `(stageAt - U)/γ` steps
(script: 17348 steps at `T = 1`, `U = 400`, `j = 5000`). -/
theorem exists_stageAt_eq_U {U j : ℕ} (hU4 : 4 ≤ U) (hUj : U ≤ j) :
    ∃ T ≤ j - U, ClockAssembly.stageAt U j T = U := by
  induction' j using Nat.strong_induction_on with j ih
  by_cases h : j = U
  · exact ⟨0, by omega, by rw [ClockAssembly.stageAt_zero, h]⟩
  · have hlt : U < j := lt_of_le_of_ne hUj (Ne.symm h)
    obtain ⟨T, hTle, hTeq⟩ := ih (ClockDescent.nextStage U j)
      (nextStage_lt hU4 hlt) (ClockDescent.le_nextStage U j)
    refine ⟨T + 1, ?_, ?_⟩
    · have h1 : ClockDescent.nextStage U j ≤ j - 1 :=
        Nat.le_pred_of_lt (nextStage_lt hU4 hlt)
      have h2 : U ≤ ClockDescent.nextStage U j :=
        ClockDescent.le_nextStage U j
      omega
    · unfold ClockAssembly.stageAt at hTeq ⊢
      rw [Function.iterate_add_apply]
      simpa using hTeq

/-- Entrance time is at most the sum of stage thresholds (real
form of the segment bounds `Δ u ≤ stageAt U j u`). -/
theorem segPrefix_le_sum_stageAt {U j T : ℕ} {Δ : ℕ → ℕ}
    (hΔ : ∀ u < T, Δ u ≤ ClockAssembly.stageAt U j u) :
    (ClockEntrance.segPrefix Δ T : ℝ)
      ≤ ∑ t ∈ Finset.range T, (ClockAssembly.stageAt U j t : ℝ) := by
  unfold ClockEntrance.segPrefix
  push_cast
  apply Finset.sum_le_sum
  intro u hu
  exact_mod_cast hΔ u (Finset.mem_range.mp hu)

/-- Geometric sum bound behind the stage-threshold sum. -/
lemma sum_pow_nine_tenths_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (9 / 10 : ℝ) ^ t ≤ 10 - 10 * (9 / 10 : ℝ) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hpow : (9 / 10 : ℝ) ^ T ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hsucc : (9 / 10 : ℝ) ^ (T + 1) = 9 / 10 * (9 / 10 : ℝ) ^ T :=
      pow_succ' _ _
    rw [hsucc]
    linarith

/-- Sum of stage thresholds: `∑ t < T, stageAt U j t ≤ T * U + 10 * j`
in reals, from `stageAt_le`.  Together with
`segPrefix_le_sum_stageAt` this bounds the entrance time; it does
not by itself give `s ≤ 6k` for the stage-4 consumer (script:
at `U = 400`, `j = 5000`, `T = 12`, both `T * j` and `T * U + 10 * j`
exceed `6 * (j - 1)` while the actual entrance time is below it;
`s ≤ 6k` needs the application's parameter regime or the centre
bound itself, see `time_le_centre_add`). -/
theorem sum_stageAt_le {U j : ℕ} (hUj : U ≤ j) (hU4 : 4 ≤ U) (T : ℕ) :
    ∑ t ∈ Finset.range T, (ClockAssembly.stageAt U j t : ℝ)
      ≤ T * U + 10 * j := by
  calc ∑ t ∈ Finset.range T, (ClockAssembly.stageAt U j t : ℝ)
      ≤ ∑ t ∈ Finset.range T, ((U : ℝ) + (9 / 10 : ℝ) ^ t * j) :=
        Finset.sum_le_sum fun t _ => ClockAssembly.stageAt_le hUj hU4 t
    _ = T * U + (∑ t ∈ Finset.range T, (9 / 10 : ℝ) ^ t) * j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          Finset.sum_mul]
        simp [nsmul_eq_mul]
    _ ≤ T * U + 10 * j := by
        have hgeom := sum_pow_nine_tenths_le T
        have hj : (0 : ℝ) ≤ j := by positivity
        have hpow : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ T := by positivity
        nlinarith [mul_le_mul_of_nonneg_right
          (le_trans hgeom (by linarith : 10 - 10 * (9 / 10 : ℝ) ^ T ≤ 10)) hj]

/-- Entrance time bound with segment bounds only below `T`
(the form the dichotomy's success branch supplies). -/
theorem segPrefix_le_of_forall_lt {U j T : ℕ} {Δ : ℕ → ℕ}
    (hUj : U ≤ j)
    (hΔ : ∀ u < T, Δ u ≤ ClockAssembly.stageAt U j u) :
    ClockEntrance.segPrefix Δ T ≤ T * j := by
  unfold ClockEntrance.segPrefix
  calc ∑ u ∈ Finset.range T, Δ u
      ≤ ∑ _u ∈ Finset.range T, j := by
        apply Finset.sum_le_sum
        intro u hu
        exact le_trans (hΔ u (Finset.mem_range.mp hu))
          (ClockEntrance.stageAt_le_initial hUj u)
    _ = T * j := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Success-path centre conclusion.**  A stage-`T` entrance with
final threshold exactly `U`, per-segment squared errors, and the
record-excess hypothesis `hp` puts the entrance time within
`(317 * D + 2000) / 83` of the centre `((j - 1) - U) / γ`, where
`D = (L / 40) * (T * √U + 20 * √j)` and `γ = 1 - log₂3 / 2`.
This is `centre_close_of_record` at `k = j - 1` fed by
`total_error_le` and `sum_sqrt_stageAt_le`; the landing octave and
strict-record clauses come from the entrance invariant.

`hp` is load-bearing and not automatic: at `x = 27`, `U = 4` the
first entrance below `16` is at `s = 65` with `J s x = 40 >
3 * 2^(U-2) = 12` (script), so the record-excess estimate
`E ≤ p / 3` does not fit inside the landing octave there.
`hfinal` is load-bearing as in `exists_stageAt_eq_U`.  No converse
is claimed: centre closeness does not imply the per-segment
bounds. -/
theorem centre_success {L U j x T : ℕ} {Δ : ℕ → ℕ}
    (hU4 : 4 ≤ U) (hUj : U ≤ j)
    (hxlo : 2 ^ (j - 1) ≤ x) (hxhi : x < 2 ^ j)
    (hent : ClockEntrance.Entrance U j x T (ClockEntrance.segPrefix Δ T))
    (hfinal : ClockAssembly.stageAt U j T = U)
    (herr : ∀ u < T,
      1600 * ((2 * J (Δ u) (shortcutStep^[ClockEntrance.segPrefix Δ u] x) : ℤ)
          - Δ u) ^ 2
        ≤ (L : ℤ) ^ 2 * ClockAssembly.stageAt U j u)
    (hp : (J (ClockEntrance.segPrefix Δ T) x : ℝ)
      ≤ 3 * (2 : ℝ) ^ (U - 2)) :
    |(ClockEntrance.segPrefix Δ T : ℝ)
        - ((j : ℝ) - 1 - U) / (1 - Real.logb 2 3 / 2)|
      ≤ (317 * ((L / 40) * (T * Real.sqrt U + 20 * Real.sqrt j)) + 2000)
          / 83 := by
  have hD : |(2 * J (ClockEntrance.segPrefix Δ T) x : ℝ)
        - ClockEntrance.segPrefix Δ T|
      ≤ (L / 40) * (T * Real.sqrt U + 20 * Real.sqrt j) :=
    le_trans (total_error_le herr)
      (mul_le_mul_of_nonneg_left
        (ClockAssembly.sum_sqrt_stageAt_le hUj hU4 T) (by positivity))
  have hrec := ClockEntrance.entrance_record hent
  obtain ⟨hentlo, henthi, -⟩ := hent
  rw [hfinal] at hentlo henthi
  have hcentre := ClockDescent.centre_close_of_record
    (s := ClockEntrance.segPrefix Δ T) (k := j - 1) (U := U) (x := x)
    (D := (L / 40) * (T * Real.sqrt U + 20 * Real.sqrt j))
    (by omega) hxlo
    (lt_of_lt_of_le hxhi
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    hentlo henthi
    hrec hp hD
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    simp
  rwa [hj1] at hcentre

/-- **Marked-or-centre dichotomy.**  The stage-5 dichotomy with the
success branch converted to the centre conclusion: either some
stage `< T` entrance is marked (the failure data
`marked_failure_card_le` counts), or the stage-`T` entrance time
is within the centre bound.  `hp` is discharged from
`T * j ≤ 3 * 2^(U-2)` via `J s x ≤ s ≤ T * j`; that numeric
hypothesis is the application's to supply (it fails at small `U`,
see `centre_success`). -/
theorem marked_or_centre {L U j x T : ℕ}
    (hU4 : 4 ≤ U) (hUj : U ≤ j)
    (hxlo : 2 ^ (j - 1) ≤ x) (hxhi : x < 2 ^ j)
    (hstage : ∀ t < T, 393 ≤ ClockAssembly.stageAt U j t
      ∧ 16 * L ^ 2 ≤ ClockAssembly.stageAt U j t)
    (hfinal : ClockAssembly.stageAt U j T = U)
    (hpT : (T * j : ℝ) ≤ 3 * (2 : ℝ) ^ (U - 2)) :
    (∃ t < T, ∃ Δ : ℕ → ℕ,
        (∀ u < t, ClockEntrance.Entrance U j x u
              (ClockEntrance.segPrefix Δ u)
          ∧ ¬ ClockCharging.markedPred L
              (ClockAssembly.stageAt U j u)
              (shortcutStep^[ClockEntrance.segPrefix Δ u] x)
          ∧ Δ u ≤ ClockAssembly.stageAt U j u
          ∧ 1600 * ((2 * J (Δ u)
                (shortcutStep^[ClockEntrance.segPrefix Δ u] x) : ℤ)
              - Δ u) ^ 2
            ≤ (L : ℤ) ^ 2 * ClockAssembly.stageAt U j u)
        ∧ ClockEntrance.Entrance U j x t (ClockEntrance.segPrefix Δ t)
        ∧ ClockCharging.markedPred L (ClockAssembly.stageAt U j t)
            (shortcutStep^[ClockEntrance.segPrefix Δ t] x))
    ∨ (∃ Δ : ℕ → ℕ,
        ClockEntrance.Entrance U j x T (ClockEntrance.segPrefix Δ T)
        ∧ |(ClockEntrance.segPrefix Δ T : ℝ)
            - ((j : ℝ) - 1 - U) / (1 - Real.logb 2 3 / 2)|
          ≤ (317 * ((L / 40) * (T * Real.sqrt U + 20 * Real.sqrt j))
              + 2000) / 83) := by
  rcases ClockEntrance.exists_marked_or_entrance hUj hxlo hxhi T hstage with
    hmarked | ⟨Δ, hpre, hent⟩
  · exact Or.inl hmarked
  · refine Or.inr ⟨Δ, hent, centre_success hU4 hUj hxlo hxhi hent hfinal
      (fun u hu => (hpre u hu).2.2.2) ?_⟩
    have hs : ClockEntrance.segPrefix Δ T ≤ T * j :=
      segPrefix_le_of_forall_lt hUj (fun u hu => (hpre u hu).2.2.1)
    have hJ : J (ClockEntrance.segPrefix Δ T) x
        ≤ ClockEntrance.segPrefix Δ T :=
      ClockDescent.J_le _ _
    calc (J (ClockEntrance.segPrefix Δ T) x : ℝ)
        ≤ T * j := by exact_mod_cast le_trans hJ hs
      _ ≤ 3 * (2 : ℝ) ^ (U - 2) := hpT

/-- The centre bound bounds the entrance time itself:
`s ≤ centre + bound`.  This is the route to `s ≤ 6k` for the
stage-4 consumer in the application's parameter regime
(centre `≈ 4.82 * (j - U)`); the crude segment bounds do not
give it (see `sum_stageAt_le`). -/
theorem time_le_centre_add {s j U : ℕ} {B : ℝ}
    (h : |(s : ℝ) - ((j : ℝ) - 1 - U) / (1 - Real.logb 2 3 / 2)| ≤ B) :
    (s : ℝ) ≤ ((j : ℝ) - 1 - U) / (1 - Real.logb 2 3 / 2) + B := by
  have := (abs_le.mp h).2
  linarith

end ClockCentre
















/-! ## Stage 7: `hclock` in assembly form

Assembly definitions replicated from MinimalChainAssembly part 7
(n-2c91a27ede): `octave`, `U k = Nat.sqrt (Nat.sqrt k)`,
`H k = 2 ^ U k`, `rad`, `FirstBelow`, `ClockOK`, `clockFail`.
The assembly hypothesis is
`hclock : ∀ k ≥ k0, ((clockFail c k).card : ℝ) ≤ Cclock * 2^k / k`.
This stage proves the pointwise bound from stages 1-6 under
explicit parameter-regime inequalities (stage thresholds, centre
error within `rad`, marked bound, `s ≤ 6k`, `s < y`, `hpT`).
Discharging the regime inequalities for some `L T` eventually in
`k` (crossover arithmetic) is NOT proved here; see verify.py for
the numeric crossover shape and which inequalities are load-bearing.
Neither callback discharged; Collatz not proved. -/

namespace ClockHclock

open Finset CollatzConjecture CollatzConjecture.RecordInequality

attribute [local instance] Classical.propDecidable

/-- Assembly octave `[2^k, 2^(k+1))`. -/
def octave (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- Assembly `U k = ⌊√⌊√k⌋⌋`. -/
def Uk (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Assembly landing height `H k = 2^(U k)`. -/
def Hk (k : ℕ) : ℕ := 2 ^ (Uk k)

/-- Assembly clock-window radius. -/
def radk (k : ℕ) : ℕ := (Nat.sqrt k + 1) * (Nat.log2 k + 1)

/-- First date below `H k`, minimality as data. -/
def FirstBelow (k x t : ℕ) : Prop :=
  shortcutStep^[t] x < Hk k ∧ ∀ s < t, Hk k ≤ shortcutStep^[s] x

/-- Both arms land below `H k` within `radk k` of centre `c k`. -/
def ClockOK (c : ℕ → ℕ) (k n : ℕ) : Prop :=
  ∃ tA tB : ℕ,
    |(tA : ℤ) - c k| ≤ radk k ∧ |(tB : ℤ) - c k| ≤ radk k ∧
    FirstBelow k n tA ∧ FirstBelow k (3 * n + 2) tB

/-- Octave starts failing the clock windows: the `hclock` term. -/
noncomputable def clockFail (c : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (octave k).filter (fun n => ¬ ClockOK c k n)

/-- Marked-stage data for one arm, weakened from
`ClockCentre.marked_or_centre`'s marked branch to what the
stage-4 counting lemma consumes. -/
def MarkedData (L U j x t : ℕ) : Prop :=
  ∃ Δ : ℕ → ℕ,
    (∀ u < t, Δ u ≤ ClockAssembly.stageAt U j u)
      ∧ ClockEntrance.Entrance U j x t (ClockEntrance.segPrefix Δ t)
      ∧ ClockCharging.markedPred L (ClockAssembly.stageAt U j t)
          (shortcutStep^[ClockEntrance.segPrefix Δ t] x)

/-- Centre denominator `γ = 1 - log₂3/2 > 0`. -/
lemma gamma_pos : (0 : ℝ) < 1 - Real.logb 2 3 / 2 := by
  have h := ClockDescent.logb_two_three_bounds.2
  linarith

/-- A stage-`T` entrance at final threshold `Uk k` is exactly a
first landing below `H k`. -/
theorem firstBelow_of_entrance {k j x T s : ℕ}
    (hfinal : ClockAssembly.stageAt (Uk k) j T = Uk k)
    (hent : ClockEntrance.Entrance (Uk k) j x T s) :
    FirstBelow k x s := by
  obtain ⟨-, hlt, hmin⟩ := hent
  rw [hfinal] at hlt hmin
  exact ⟨hlt, hmin⟩

/-- Success on both arms plus the centre regime inequality gives
`ClockOK`.  Arm A centre is `(k - Uk k)/γ`; arm B centre differs
by `1/γ` or `2/γ`; both error bounds are dominated by the
`√(k+3)` form in `hcentre`. -/
theorem clockOK_of_centres {c : ℕ → ℕ} {k L T jB n : ℕ}
    {ΔA ΔB : ℕ → ℕ}
    (hcentre : (317 * ((L / 40) * (T * Real.sqrt (Uk k)
          + 20 * Real.sqrt (k + 3))) + 2000) / 83
        + 2 / (1 - Real.logb 2 3 / 2)
        + |((k : ℝ) - Uk k) / (1 - Real.logb 2 3 / 2) - c k|
        ≤ radk k)
    (hjB : jB = k + 2 ∨ jB = k + 3)
    (hfinalA : ClockAssembly.stageAt (Uk k) (k + 1) T = Uk k)
    (hfinalB : ClockAssembly.stageAt (Uk k) jB T = Uk k)
    (hentA : ClockEntrance.Entrance (Uk k) (k + 1) n T
      (ClockEntrance.segPrefix ΔA T))
    (hentB : ClockEntrance.Entrance (Uk k) jB (3 * n + 2) T
      (ClockEntrance.segPrefix ΔB T))
    (hcenA : |(ClockEntrance.segPrefix ΔA T : ℝ)
        - (((k + 1 : ℕ) : ℝ) - 1 - Uk k) / (1 - Real.logb 2 3 / 2)|
      ≤ (317 * ((L / 40) * (T * Real.sqrt (Uk k)
          + 20 * Real.sqrt ((k + 1 : ℕ) : ℝ))) + 2000) / 83)
    (hcenB : |(ClockEntrance.segPrefix ΔB T : ℝ)
        - ((jB : ℝ) - 1 - Uk k) / (1 - Real.logb 2 3 / 2)|
      ≤ (317 * ((L / 40) * (T * Real.sqrt (Uk k)
          + 20 * Real.sqrt jB)) + 2000) / 83) :
    ClockOK c k n := by
  set γ : ℝ := 1 - Real.logb 2 3 / 2 with hγ
  have hγpos : 0 < γ := gamma_pos
  set B : ℝ := (317 * ((L / 40) * (T * Real.sqrt (Uk k)
    + 20 * Real.sqrt (k + 3))) + 2000) / 83 with hB
  have hBnn : 0 ≤ B := by
    rw [hB]; positivity
  have hsqrt : ∀ j : ℕ, j ≤ k + 3 → Real.sqrt j ≤ Real.sqrt (k + 3) := by
    intro j hj
    apply Real.sqrt_le_sqrt
    exact_mod_cast hj
  have hbound : ∀ j : ℕ, j ≤ k + 3 →
      (317 * ((L / 40) * (T * Real.sqrt (Uk k)
          + 20 * Real.sqrt j)) + 2000) / 83 ≤ B := by
    intro j hj
    rw [hB]
    have hL : (0 : ℝ) ≤ L / 40 := by positivity
    have := hsqrt j hj
    have h1 : (L / 40 : ℝ) * (T * Real.sqrt (Uk k) + 20 * Real.sqrt j)
        ≤ (L / 40) * (T * Real.sqrt (Uk k)
            + 20 * Real.sqrt (k + 3)) := by
      apply mul_le_mul_of_nonneg_left _ hL
      linarith
    linarith
  have hjB3 : jB ≤ k + 3 := by rcases hjB with h | h <;> omega
  have hcenA' : |(ClockEntrance.segPrefix ΔA T : ℝ)
      - ((k : ℝ) - Uk k) / γ| ≤ B := by
    refine le_trans ?_ (hbound (k + 1) (by omega))
    convert hcenA using 2
    push_cast
    ring
  have hoffset : |((jB : ℝ) - 1 - Uk k) / γ
      - ((k : ℝ) - Uk k) / γ| ≤ 2 / γ := by
    have h1 : ((jB : ℝ) - 1 - Uk k) / γ - ((k : ℝ) - Uk k) / γ
        = ((jB : ℝ) - 1 - k) / γ := by ring
    rw [h1, abs_div, abs_of_pos hγpos]
    apply div_le_div_of_nonneg_right _ hγpos.le
    rcases hjB with h | h <;> rw [h] <;> push_cast <;> rw [abs_le] <;>
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcenB' : |(ClockEntrance.segPrefix ΔB T : ℝ)
      - ((k : ℝ) - Uk k) / γ| ≤ B + 2 / γ := by
    calc |(ClockEntrance.segPrefix ΔB T : ℝ)
          - ((k : ℝ) - Uk k) / γ|
        ≤ |(ClockEntrance.segPrefix ΔB T : ℝ)
            - ((jB : ℝ) - 1 - Uk k) / γ|
          + |((jB : ℝ) - 1 - Uk k) / γ
            - ((k : ℝ) - Uk k) / γ| := by
          have := abs_add_le
            ((ClockEntrance.segPrefix ΔB T : ℝ)
              - ((jB : ℝ) - 1 - Uk k) / γ)
            (((jB : ℝ) - 1 - Uk k) / γ - ((k : ℝ) - Uk k) / γ)
          convert this using 1
          ring_nf
      _ ≤ B + 2 / γ :=
          add_le_add (le_trans hcenB (hbound _ hjB3)) hoffset
  have h2γ : (0 : ℝ) ≤ 2 / γ := by positivity
  have key : ∀ s : ℕ,
      |(s : ℝ) - ((k : ℝ) - Uk k) / γ| ≤ B + 2 / γ →
      |(s : ℤ) - c k| ≤ radk k := by
    intro s hs
    have hreal : |(s : ℝ) - c k| ≤ radk k := by
      calc |(s : ℝ) - c k|
          ≤ |(s : ℝ) - ((k : ℝ) - Uk k) / γ|
            + |((k : ℝ) - Uk k) / γ - c k| := by
            have := abs_add_le ((s : ℝ) - ((k : ℝ) - Uk k) / γ)
              (((k : ℝ) - Uk k) / γ - c k)
            convert this using 1
            ring_nf
        _ ≤ (B + 2 / γ)
            + |((k : ℝ) - Uk k) / γ - c k| := add_le_add hs le_rfl
        _ ≤ radk k := by linarith [hcentre]
    have hcast : ((|(s : ℤ) - c k| : ℤ) : ℝ) ≤ radk k := by
      push_cast
      convert hreal using 2
    exact_mod_cast hcast
  show ∃ tA tB : ℕ, |(tA : ℤ) - c k| ≤ radk k
    ∧ |(tB : ℤ) - c k| ≤ radk k
    ∧ FirstBelow k n tA ∧ FirstBelow k (3 * n + 2) tB
  exact ⟨ClockEntrance.segPrefix ΔA T, ClockEntrance.segPrefix ΔB T,
    key _ (le_trans hcenA' (by linarith)), key _ hcenB',
    firstBelow_of_entrance hfinalA hentA,
    firstBelow_of_entrance hfinalB hentB⟩


/-- Sharper stage excess: contraction `4/5` up to an additive `4`
(from `nextStage U j = max U ((4j+4)/5)`).  Stage 4's `9/10`
contraction gives `∑ stageAt ≤ T*U + 10j`, whose regime form
`T*U + 10(k+3) ≤ 6k` is unsatisfiable for every `k`; this form
gives `∑ stageAt ≤ T*U + 5j + 4T`, satisfiable eventually. -/
theorem stageAt_le_sharp {U j : ℕ} (hUj : U ≤ j) (t : ℕ) :
    (ClockAssembly.stageAt U j t : ℝ)
      ≤ U + (4 / 5 : ℝ) ^ t * ((j : ℝ) - U) + 4 := by
  have hjU : (0 : ℝ) ≤ (j : ℝ) - U := by
    have : (U : ℝ) ≤ j := by exact_mod_cast hUj
    linarith
  induction t with
  | zero =>
      rw [ClockAssembly.stageAt_zero]
      simp only [pow_zero, one_mul]
      linarith
  | succ t ih =>
      rw [ClockAssembly.stageAt_succ]
      unfold ClockDescent.nextStage
      rw [Nat.cast_max]
      apply max_le
      · have hpow : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (t + 1) * ((j : ℝ) - U) :=
          mul_nonneg (by positivity) hjU
        linarith
      · have hdiv : (((4 * ClockAssembly.stageAt U j t + 4) / 5 : ℕ) : ℝ)
            ≤ (4 * ClockAssembly.stageAt U j t + 4) / 5 := by
          exact_mod_cast Nat.cast_div_le
        have hpow : (4 / 5 : ℝ) ^ (t + 1) * ((j : ℝ) - U)
            = (4 / 5) * ((4 / 5 : ℝ) ^ t * ((j : ℝ) - U)) := by
          rw [pow_succ']; ring
        have hU0 : (0 : ℝ) ≤ U := by positivity
        linarith [ih, hdiv, hpow, hU0]

lemma sum_pow_four_fifths_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (4 / 5 : ℝ) ^ t
      ≤ 5 - 5 * (4 / 5 : ℝ) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      have hsucc : (4 / 5 : ℝ) ^ (T + 1) = 4 / 5 * (4 / 5 : ℝ) ^ T :=
        pow_succ' _ _
      rw [hsucc]
      linarith

/-- Sharp stage-threshold sum: `∑ t < T, stageAt U j t
≤ T*U + 5*j + 4*T`. -/
theorem sum_stageAt_le_sharp {U j : ℕ} (hUj : U ≤ j) (T : ℕ) :
    ∑ t ∈ Finset.range T, (ClockAssembly.stageAt U j t : ℝ)
      ≤ T * U + 5 * j + 4 * T := by
  have hjU : (0 : ℝ) ≤ (j : ℝ) - U := by
    have : (U : ℝ) ≤ j := by exact_mod_cast hUj
    linarith
  calc ∑ t ∈ Finset.range T, (ClockAssembly.stageAt U j t : ℝ)
      ≤ ∑ t ∈ Finset.range T,
          ((U : ℝ) + (4 / 5 : ℝ) ^ t * ((j : ℝ) - U) + 4) :=
        Finset.sum_le_sum fun t _ => stageAt_le_sharp hUj t
    _ = T * U + (∑ t ∈ Finset.range T, (4 / 5 : ℝ) ^ t)
          * ((j : ℝ) - U) + 4 * T := by
        simp only [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
        ring
    _ ≤ T * U + 5 * j + 4 * T := by
        have hgeom := sum_pow_four_fifths_le T
        have hpow : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ T := by positivity
        have h1 : (∑ t ∈ Finset.range T, (4 / 5 : ℝ) ^ t)
            * ((j : ℝ) - U) ≤ 5 * ((j : ℝ) - U) :=
          mul_le_mul_of_nonneg_right (by linarith) hjU
        have hU0 : (0 : ℝ) ≤ U := by positivity
        linarith

/-- Counting one arm's marked-stage failures over a subset `S` of
the octave.  `karm` is the arm's octave exponent on `S`
(`arm n ∈ [2^karm, 2^(karm+1))`), `j0` its initial stage
threshold.  Regime inputs: entrance time `s ≤ 6k` via
`T * Uk k + 5 * (k+3) + 4T ≤ 6k`, and `s < y` via
`6k < 2^(Uk k - 1) ≤ y`. -/
theorem marked_arm_card_le {k L T karm j0 t : ℕ} {arm : ℕ → ℕ}
    {S : Finset ℕ}
    (hk : 1 ≤ k) (hU4 : 4 ≤ Uk k) (hUj : Uk k ≤ j0)
    (hj0 : j0 ≤ k + 3) (hkarm : karm ≤ k + 2) (hkarmlo : k ≤ karm)
    (ht : t < T)
    (harm_inj : Set.InjOn arm S)
    (harm_oct : ∀ n ∈ S, 2 ^ karm ≤ arm n ∧ arm n < 2 * 2 ^ karm)
    (hsum : (T : ℝ) * Uk k + 5 * (k + 3) + 4 * T ≤ 6 * k)
    (hsy : 6 * k < 2 ^ (Uk k - 1)) :
    (((S.filter
        (fun n => MarkedData L (Uk k) j0 (arm n) t)).card : ℝ)
      ≤ 320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
          * Real.exp (-(L : ℝ) ^ 2 / 3200)) := by
  classical
  set S' := S.filter (fun n => MarkedData L (Uk k) j0 (arm n) t)
    with hS'
  have hchoice : ∀ n ∈ S', ∃ Δ : ℕ → ℕ,
      (∀ u < t, Δ u ≤ ClockAssembly.stageAt (Uk k) j0 u)
        ∧ ClockEntrance.Entrance (Uk k) j0 (arm n) t
            (ClockEntrance.segPrefix Δ t)
        ∧ ClockCharging.markedPred L
            (ClockAssembly.stageAt (Uk k) j0 t)
            (shortcutStep^[ClockEntrance.segPrefix Δ t] (arm n)) :=
    fun n hn => (Finset.mem_filter.mp hn).2
  choose! ΔOf hΔOf using hchoice
  set sOf : ℕ → ℕ := fun n => ClockEntrance.segPrefix (ΔOf n) t with hsOf
  set yOf : ℕ → ℕ := fun n => shortcutStep^[sOf n] (arm n) with hyOf
  have hmem : ∀ n ∈ S', n ∈ S :=
    fun n hn => (Finset.mem_filter.mp hn).1
  have hs_le : ∀ n ∈ S', sOf n ≤ 6 * k := by
    intro n hn
    obtain ⟨hΔ, -, -⟩ := hΔOf n hn
    have h1 : (sOf n : ℝ)
        ≤ ∑ u ∈ Finset.range t,
            (ClockAssembly.stageAt (Uk k) j0 u : ℝ) :=
      ClockCentre.segPrefix_le_sum_stageAt hΔ
    have h2 := sum_stageAt_le_sharp hUj t
    have htT : (t : ℝ) ≤ T := by exact_mod_cast le_of_lt ht
    have hUk0 : (0 : ℝ) ≤ Uk k := by positivity
    have hj0' : (j0 : ℝ) ≤ k + 3 := by exact_mod_cast hj0
    have h3 : (sOf n : ℝ) ≤ 6 * k := by
      calc (sOf n : ℝ)
          ≤ (t : ℝ) * Uk k + 5 * j0 + 4 * t := le_trans h1 h2
        _ ≤ (T : ℝ) * Uk k + 5 * (k + 3) + 4 * T := by
            have := mul_le_mul_of_nonneg_right htT hUk0
            linarith
        _ ≤ 6 * k := hsum
    exact_mod_cast h3
  have hstage_le : ClockAssembly.stageAt (Uk k) j0 t ≤ k + 3 :=
    le_trans (ClockEntrance.stageAt_le_initial hUj t) hj0
  have hbound := ClockAssembly.marked_failure_card_le
    (k := karm) (j := ClockAssembly.stageAt (Uk k) j0 t) (L := L)
    (S := S') (arm := arm) (sOf := sOf) (yOf := yOf)
    (by omega) (by omega)
    (harm_inj.mono (fun n hn => hmem n hn))
    (fun n hn => harm_oct n (hmem n hn))
    (fun n hn => le_trans (hs_le n hn) (by omega))
    (fun n _ => rfl)
    (fun n hn => (hΔOf n hn).2.2)
    (fun n hn => (hΔOf n hn).2.1.2.1)
    (fun n hn => (hΔOf n hn).2.1.1)
    (fun n hn => by
      have hyge : 2 ^ (Uk k - 1) ≤ yOf n := by
        refine le_trans ?_ (hΔOf n hn).2.1.1
        apply Nat.pow_le_pow_right (by norm_num)
        have := ClockEntrance.le_stageAt hUj t
        omega
      exact lt_of_le_of_lt (hs_le n hn) (lt_of_lt_of_le hsy hyge))
    (fun n hn => ClockEntrance.entrance_record (hΔOf n hn).2.1)
  refine le_trans hbound ?_
  have hexp : (0 : ℝ) ≤ Real.exp (-(L : ℝ) ^ 2 / 3200) :=
    Real.exp_nonneg _
  apply mul_le_mul_of_nonneg_right _ hexp
  have hk1 : (karm : ℝ) ≤ k + 2 := by exact_mod_cast hkarm
  have hk0 : (0 : ℝ) ≤ karm := by positivity
  have hj1 : (ClockAssembly.stageAt (Uk k) j0 t : ℝ) ≤ k + 3 := by
    exact_mod_cast hstage_le
  have hj0r : (0 : ℝ) ≤ ClockAssembly.stageAt (Uk k) j0 t := by
    positivity
  have hpow : (2 : ℝ) ^ karm ≤ 2 ^ (k + 2) :=
    pow_le_pow_right₀ (by norm_num) hkarm
  have hsq : (karm : ℝ) ^ 2 ≤ (k + 2) ^ 2 :=
    pow_le_pow_left₀ hk0 hk1 2
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
      hj1 hj0r (by positivity))
    hpow (by positivity) (by positivity)

/-- Pointwise `hclock` bound from stages 1-6 under explicit
parameter-regime inequalities.  `L` is the marked-threshold
parameter, `T` a common stage count for both arms (initial
thresholds `k+1`, `k+2`, `k+3`).  The regime hypotheses are the
crossover arithmetic, NOT discharged here. -/
theorem clockFail_card_le_of_regime {c : ℕ → ℕ} {k L T : ℕ}
    {Cclock : ℝ}
    (hk : 1 ≤ k) (hU4 : 4 ≤ Uk k) (hUk : Uk k ≤ k + 1)
    (hfinal : ∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
      ClockAssembly.stageAt (Uk k) j T = Uk k)
    (hstage : ∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
      ∀ t < T, 393 ≤ ClockAssembly.stageAt (Uk k) j t
        ∧ 16 * L ^ 2 ≤ ClockAssembly.stageAt (Uk k) j t)
    (hpT : (T : ℝ) * (k + 3) ≤ 3 * (2 : ℝ) ^ (Uk k - 2))
    (hsum : (T : ℝ) * Uk k + 5 * (k + 3) + 4 * T ≤ 6 * k)
    (hsy : 6 * k < 2 ^ (Uk k - 1))
    (hcentre : (317 * ((L / 40) * (T * Real.sqrt (Uk k)
          + 20 * Real.sqrt (k + 3))) + 2000) / 83
        + 2 / (1 - Real.logb 2 3 / 2)
        + |((k : ℝ) - Uk k) / (1 - Real.logb 2 3 / 2) - c k|
        ≤ radk k)
    (hmarked : 3 * T * (320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
          * Real.exp (-(L : ℝ) ^ 2 / 3200))
        ≤ Cclock * (2 : ℝ) ^ k / k) :
    ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k := by
  classical
  set SA : ℕ → Finset ℕ := fun t => (octave k).filter
    (fun n => MarkedData L (Uk k) (k + 1) n t) with hSA
  set SB2 : ℕ → Finset ℕ := fun t =>
    ((octave k).filter (fun n => 3 * n + 2 < 2 ^ (k + 2))).filter
      (fun n => MarkedData L (Uk k) (k + 2) (3 * n + 2) t) with hSB2
  set SB3 : ℕ → Finset ℕ := fun t =>
    ((octave k).filter (fun n => 2 ^ (k + 2) ≤ 3 * n + 2)).filter
      (fun n => MarkedData L (Uk k) (k + 3) (3 * n + 2) t) with hSB3
  have hpT' : ∀ j : ℕ, j ≤ k + 3 →
      (T : ℝ) * j ≤ 3 * (2 : ℝ) ^ (Uk k - 2) := by
    intro j hj
    refine le_trans ?_ hpT
    have hT0 : (0 : ℝ) ≤ T := by positivity
    have hj' : (j : ℝ) ≤ k + 3 := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_left hj' hT0
  have hsub : clockFail c k ⊆
      (Finset.range T).biUnion SA ∪ (Finset.range T).biUnion SB2
        ∪ (Finset.range T).biUnion SB3 := by
    intro n hn
    rw [clockFail, Finset.mem_filter] at hn
    obtain ⟨hnoct, hnclock⟩ := hn
    have hnoct' := hnoct
    rw [octave, Finset.mem_Ico] at hnoct'
    obtain ⟨hnlo, hnhi⟩ := hnoct'
    have hA := ClockCentre.marked_or_centre (L := L) (U := Uk k)
      (j := k + 1) (x := n) (T := T) hU4 (by omega)
      (by simpa using hnlo) hnhi
      (hstage _ (Or.inl rfl)) (hfinal _ (Or.inl rfl))
      (hpT' _ (by omega))
    by_cases hBsize : 3 * n + 2 < 2 ^ (k + 2)
    · have hBlo : 2 ^ (k + 1) ≤ 3 * n + 2 := by
        have h1 : 2 ^ (k + 1) ≤ 3 * 2 ^ k := by rw [pow_succ]; omega
        omega
      have hB := ClockCentre.marked_or_centre (L := L) (U := Uk k)
        (j := k + 2) (x := 3 * n + 2) (T := T) hU4 (by omega)
        hBlo hBsize
        (hstage _ (Or.inr (Or.inl rfl)))
        (hfinal _ (Or.inr (Or.inl rfl)))
        (hpT' _ (by omega))
      rcases hA with ⟨t, ht, Δ, hpre, hent, hmarkedA⟩ | ⟨ΔA, hentA, hcenA⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨t, Finset.mem_range.mpr ht, by
          rw [hSA, Finset.mem_filter]
          exact ⟨hnoct, Δ, fun u hu => (hpre u hu).2.2.1,
            hent, hmarkedA⟩⟩
      · rcases hB with ⟨t, ht, Δ, hpre, hent, hmarkedB⟩ | ⟨ΔB, hentB, hcenB⟩
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨t, Finset.mem_range.mpr ht, by
            rw [hSB2, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨hnoct, hBsize⟩, Δ, fun u hu => (hpre u hu).2.2.1,
              hent, hmarkedB⟩⟩
        · exfalso
          apply hnclock
          exact clockOK_of_centres hcentre (Or.inl rfl)
            (hfinal _ (Or.inl rfl)) (hfinal _ (Or.inr (Or.inl rfl)))
            hentA hentB hcenA hcenB
    · have hBge : 2 ^ (k + 2) ≤ 3 * n + 2 := le_of_not_gt hBsize
      have hBhi : 3 * n + 2 < 2 ^ (k + 3) := by
        have h1 : 3 * n + 2 < 3 * 2 ^ (k + 1) + 2 := by omega
        have h2 : 3 * 2 ^ (k + 1) + 2 ≤ 2 ^ (k + 3) := by
          have hk2 : 2 ≤ 2 ^ k := by
            calc (2 : ℕ) = 2 ^ 1 := rfl
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          rw [pow_add, pow_add]
          nlinarith [hk2]
        omega
      have hB := ClockCentre.marked_or_centre (L := L) (U := Uk k)
        (j := k + 3) (x := 3 * n + 2) (T := T) hU4 (by omega)
        hBge hBhi
        (hstage _ (Or.inr (Or.inr rfl)))
        (hfinal _ (Or.inr (Or.inr rfl)))
        (hpT' _ (by omega))
      rcases hA with ⟨t, ht, Δ, hpre, hent, hmarkedA⟩ | ⟨ΔA, hentA, hcenA⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨t, Finset.mem_range.mpr ht, by
          rw [hSA, Finset.mem_filter]
          exact ⟨hnoct, Δ, fun u hu => (hpre u hu).2.2.1,
            hent, hmarkedA⟩⟩
      · rcases hB with ⟨t, ht, Δ, hpre, hent, hmarkedB⟩ | ⟨ΔB, hentB, hcenB⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨t, Finset.mem_range.mpr ht, by
            rw [hSB3, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨hnoct, hBge⟩, Δ, fun u hu => (hpre u hu).2.2.1,
              hent, hmarkedB⟩⟩
        · exfalso
          apply hnclock
          exact clockOK_of_centres hcentre (Or.inr rfl)
            (hfinal _ (Or.inl rfl)) (hfinal _ (Or.inr (Or.inr rfl)))
            hentA hentB hcenA hcenB
  -- Counting the three families.
  set M : ℝ := 320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
    * Real.exp (-(L : ℝ) ^ 2 / 3200) with hM
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hcardA : ∀ t < T, ((SA t).card : ℝ) ≤ M := by
    intro t ht
    exact marked_arm_card_le (arm := fun n => n) (karm := k)
      (j0 := k + 1) hk hU4 (by omega) (by omega) (by omega) (by omega) ht
      (fun a _ b _ h => h)
      (fun n hn => by
        rw [octave, Finset.mem_Ico] at hn
        exact ⟨hn.1, by rw [pow_succ] at hn; omega⟩)
      hsum hsy
  have hcardB2 : ∀ t < T, ((SB2 t).card : ℝ) ≤ M := by
    intro t ht
    exact marked_arm_card_le (arm := fun n => 3 * n + 2)
      (karm := k + 1) (j0 := k + 2) hk hU4 (by omega) (by omega)
      (by omega) (by omega) ht
      (fun a _ b _ h => by dsimp only at h; omega)
      (fun n hn => by
        rw [Finset.mem_filter] at hn
        obtain ⟨hnoct, hnsize⟩ := hn
        rw [octave, Finset.mem_Ico] at hnoct
        constructor
        · have h1 : 2 ^ (k + 1) ≤ 3 * 2 ^ k := by rw [pow_succ]; omega
          omega
        · have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
            rw [pow_succ]; ring
          omega)
      hsum hsy
  have hcardB3 : ∀ t < T, ((SB3 t).card : ℝ) ≤ M := by
    intro t ht
    exact marked_arm_card_le (arm := fun n => 3 * n + 2)
      (karm := k + 2) (j0 := k + 3) hk hU4 (by omega) (by omega)
      (by omega) (by omega) ht
      (fun a _ b _ h => by dsimp only at h; omega)
      (fun n hn => by
        rw [Finset.mem_filter] at hn
        obtain ⟨hnoct, hnsize⟩ := hn
        rw [octave, Finset.mem_Ico] at hnoct
        constructor
        · exact hnsize
        · have h1 : 3 * n + 2 < 3 * 2 ^ (k + 1) + 2 := by omega
          have h2 : 3 * 2 ^ (k + 1) + 2 ≤ 2 * 2 ^ (k + 2) := by
            have hk2 : 2 ≤ 2 ^ k := by
              calc (2 : ℕ) = 2 ^ 1 := rfl
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
            rw [pow_add, pow_add]
            nlinarith [hk2]
          omega)
      hsum hsy
  have hUnion : ∀ F : ℕ → Finset ℕ,
      (∀ t < T, ((F t).card : ℝ) ≤ M) →
      (((Finset.range T).biUnion F).card : ℝ) ≤ T * M := by
    intro F hF
    calc (((Finset.range T).biUnion F).card : ℝ)
        ≤ ∑ t ∈ Finset.range T, ((F t).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.range T, M :=
          Finset.sum_le_sum fun t ht =>
            hF t (Finset.mem_range.mp ht)
      _ = T * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ((clockFail c k).card : ℝ)
      ≤ (((Finset.range T).biUnion SA ∪ (Finset.range T).biUnion SB2
          ∪ (Finset.range T).biUnion SB3).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ T * M + T * M + T * M := by
        have h1 := Finset.card_union_le
          ((Finset.range T).biUnion SA ∪ (Finset.range T).biUnion SB2)
          ((Finset.range T).biUnion SB3)
        have h2 := Finset.card_union_le
          ((Finset.range T).biUnion SA) ((Finset.range T).biUnion SB2)
        have hA := hUnion SA hcardA
        have hB2 := hUnion SB2 hcardB2
        have hB3 := hUnion SB3 hcardB3
        have h1' : (((Finset.range T).biUnion SA
            ∪ (Finset.range T).biUnion SB2
            ∪ (Finset.range T).biUnion SB3).card : ℝ)
            ≤ (((Finset.range T).biUnion SA
              ∪ (Finset.range T).biUnion SB2).card : ℝ)
              + (((Finset.range T).biUnion SB3).card : ℝ) := by
          exact_mod_cast h1
        have h2' : (((Finset.range T).biUnion SA
            ∪ (Finset.range T).biUnion SB2).card : ℝ)
            ≤ (((Finset.range T).biUnion SA).card : ℝ)
              + (((Finset.range T).biUnion SB2).card : ℝ) := by
          exact_mod_cast h2
        linarith
    _ = 3 * T * M := by ring
    _ ≤ Cclock * (2 : ℝ) ^ k / k := hmarked

/-- Eventual `hclock` in exactly the assembly hypothesis form,
from eventual regime data.  The regime existence is the remaining
crossover input, not proved here. -/
theorem hclock_of_eventual_regime {c : ℕ → ℕ} {Cclock : ℝ} {k0 : ℕ}
    (hregime : ∀ k ≥ k0, ∃ L T : ℕ,
      1 ≤ k ∧ 4 ≤ Uk k ∧ Uk k ≤ k + 1
      ∧ (∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
          ClockAssembly.stageAt (Uk k) j T = Uk k)
      ∧ (∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
          ∀ t < T, 393 ≤ ClockAssembly.stageAt (Uk k) j t
            ∧ 16 * L ^ 2 ≤ ClockAssembly.stageAt (Uk k) j t)
      ∧ (T : ℝ) * (k + 3) ≤ 3 * (2 : ℝ) ^ (Uk k - 2)
      ∧ (T : ℝ) * Uk k + 5 * (k + 3) + 4 * T ≤ 6 * k
      ∧ 6 * k < 2 ^ (Uk k - 1)
      ∧ (317 * ((L / 40) * (T * Real.sqrt (Uk k)
            + 20 * Real.sqrt (k + 3))) + 2000) / 83
          + 2 / (1 - Real.logb 2 3 / 2)
          + |((k : ℝ) - Uk k) / (1 - Real.logb 2 3 / 2) - c k|
          ≤ radk k
      ∧ 3 * T * (320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
            * Real.exp (-(L : ℝ) ^ 2 / 3200))
          ≤ Cclock * (2 : ℝ) ^ k / k) :
    ∀ k ≥ k0, ((clockFail c k).card : ℝ)
      ≤ Cclock * (2 : ℝ) ^ k / k := by
  intro k hk0
  obtain ⟨L, T, hk, hU4, hUk, hfinal, hstage, hpT, hsum, hsy,
    hcentre, hmarked⟩ := hregime k hk0
  exact clockFail_card_le_of_regime hk hU4 hUk hfinal hstage hpT
    hsum hsy hcentre hmarked

end ClockHclock

/-! ## Stage 8: eventual regime existence

Parameters `L = Nat.log2 k / 4`, `T = 4 * Nat.log2 k + 1`,
threshold `k ≥ 2^500000`, centre approximation
`|centre - c k| ≤ 1` explicit (load-bearing: for `c = 0` the
`hcentre` regime inequality fails by a factor `~2^(m/2)/m`;
see verify.py).  This discharges stage 7's regime existence
modulo exactly that centre input, giving `hclock` with
`Cclock = 1`.  Threshold/parameters are sufficient, not sharp:
centre coefficient `317/83 * 20/40 * (1/4) ≈ 0.477 < 1`
(`L = α log2 k` needs `α < 0.524` for this route), stage
excess needs `T ≳ 3.11 log2 k` for `O(1)` excess.
Neither callback discharged; Collatz not proved. -/

namespace ClockRegime

open ClockHclock

/-- Four-step induction: base cases `M, M+1, M+2, M+3` plus a
step `m → m+4` give all `m ≥ M`. -/
lemma four_step_induction {P : ℕ → Prop} {M : ℕ}
    (h0 : P M) (h1 : P (M + 1)) (h2 : P (M + 2)) (h3 : P (M + 3))
    (step : ∀ m ≥ M, P m → P (m + 4)) : ∀ m ≥ M, P m := by
  have key : ∀ t : ℕ, P (M + t) ∧ P (M + t + 1)
      ∧ P (M + t + 2) ∧ P (M + t + 3) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ t ih =>
        refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2, ?_⟩
        have h := step (M + t) (by omega) ih.1
        have he : M + t + 4 = M + (t + 1) + 3 := by ring
        rwa [he] at h
  intro m hm
  obtain ⟨t, rfl⟩ : ∃ t, m = M + t := ⟨m - M, by omega⟩
  exact (key t).1

/-- `m^2 ≤ 2^(m/4)` for `m ≥ 1000` (four-step induction;
`(m+4)^2 ≤ 2 m^2` for `m ≥ 10`). -/
lemma sq_le_two_pow_div_four {m : ℕ} (hm : 1000 ≤ m) :
    m ^ 2 ≤ 2 ^ (m / 4) := by
  refine four_step_induction (P := fun m => m ^ 2 ≤ 2 ^ (m / 4))
    (M := 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ m hm
  intro m hm ih
  have hdiv : (m + 4) / 4 = m / 4 + 1 := by omega
  rw [hdiv, pow_succ]
  have hsq : (m + 4) ^ 2 ≤ 2 * m ^ 2 := by nlinarith [hm]
  calc (m + 4) ^ 2 ≤ 2 * m ^ 2 := hsq
    _ ≤ 2 * 2 ^ (m / 4) := by
        exact Nat.mul_le_mul_left 2 ih
    _ = 2 ^ (m / 4) * 2 := by ring

/-- `2^(log2 k / 4) ≤ Uk k`: fourth power `≤ 2^log2 k ≤ k`. -/
lemma two_pow_log2_div_four_le_Uk {k : ℕ} (hk : 0 < k) :
    2 ^ (Nat.log2 k / 4) ≤ Uk k := by
  set a := 2 ^ (Nat.log2 k / 4) with ha
  have ha4 : a ^ 4 ≤ k := by
    calc a ^ 4 = 2 ^ (4 * (Nat.log2 k / 4)) := by
          rw [ha, ← pow_mul]; ring_nf
      _ ≤ 2 ^ Nat.log2 k :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)
      _ ≤ k := by rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
  have ha2 : a ^ 2 ≤ Nat.sqrt k := by
    rw [Nat.le_sqrt']
    calc (a ^ 2) ^ 2 = a ^ 4 := by ring
      _ ≤ k := ha4
  unfold Uk
  rw [Nat.le_sqrt']
  exact ha2

/-- `(Uk k)^4 ≤ k`. -/
lemma Uk_pow_four_le (k : ℕ) : (Uk k) ^ 4 ≤ k := by
  have h1 : (Uk k) ^ 2 ≤ Nat.sqrt k := Nat.sqrt_le' _
  have h2 : (Nat.sqrt k) ^ 2 ≤ k := Nat.sqrt_le' _
  calc (Uk k) ^ 4 = ((Uk k) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt k) ^ 2 :=
        Nat.pow_le_pow_left h1 2
    _ ≤ k := h2

/-- Eventual regime existence modulo centre approximation.
`L = log2 k / 4`, `T = 4 log2 k + 1`, `Cclock = 1`. -/
theorem regime_exists {c : ℕ → ℕ}
    (hcentrec : ∀ (k : ℕ), k ≥ 2 ^ 500000 →
      |((k : ℝ) - ((Uk k : ℕ) : ℝ)) / (1 - Real.logb 2 3 / 2)
          - ((c k : ℕ) : ℝ)| ≤ 1) :
    ∀ (k : ℕ), k ≥ 2 ^ 500000 → ∃ L T : ℕ,
      1 ≤ k ∧ 4 ≤ Uk k ∧ Uk k ≤ k + 1
      ∧ (∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
          ClockAssembly.stageAt (Uk k) j T = Uk k)
      ∧ (∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
          ∀ t < T, 393 ≤ ClockAssembly.stageAt (Uk k) j t
            ∧ 16 * L ^ 2 ≤ ClockAssembly.stageAt (Uk k) j t)
      ∧ (T : ℝ) * (k + 3) ≤ 3 * (2 : ℝ) ^ (Uk k - 2)
      ∧ (T : ℝ) * Uk k + 5 * (k + 3) + 4 * T ≤ 6 * k
      ∧ 6 * k < 2 ^ (Uk k - 1)
      ∧ (317 * ((L / 40) * (T * Real.sqrt (Uk k)
            + 20 * Real.sqrt (k + 3))) + 2000) / 83
          + 2 / (1 - Real.logb 2 3 / 2)
          + |((k : ℝ) - Uk k) / (1 - Real.logb 2 3 / 2) - c k|
          ≤ radk k
      ∧ 3 * T * (320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
            * Real.exp (-(L : ℝ) ^ 2 / 3200))
          ≤ 1 * (2 : ℝ) ^ k / k := by
  intro k hk
  set m := Nat.log2 k with hm
  set U := Uk k with hU
  have hkpos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) hk
  have hm500 : 500000 ≤ m := by
    rw [hm, Nat.le_log2 (by omega : k ≠ 0)]
    exact hk
  have hc1 := hcentrec k hk
  rw [← hU] at hc1
  clear hk hcentrec
  have h2m : 2 ^ m ≤ k := by
    rw [hm, Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hklt : k < 2 ^ (m + 1) := by
    rw [hm, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hm2U : m ^ 2 ≤ U :=
    le_trans (sq_le_two_pow_div_four (by omega))
      (two_pow_log2_div_four_le_Uk hkpos)
  have hmU : m ≤ U := le_trans (by nlinarith [hm500] : m ≤ m ^ 2) hm2U
  have hU500 : 500000 ≤ U := le_trans hm500 hmU
  have hU4pow : U ^ 4 ≤ k := Uk_pow_four_le k
  have h4L : 4 * (m / 4) ≤ m := Nat.mul_div_le m 4
  have hm5L : m ≤ 5 * (m / 4) := by
    have h1 := Nat.div_add_mod m 4
    have h2 := Nat.mod_lt m (by norm_num : 0 < 4)
    omega
  have hUk0 : U ≤ k + 1 :=
    le_trans (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self k))
      (by omega)
  have hm2ge : 500000 * m ≤ m ^ 2 := by
    calc 500000 * m = m * 500000 := by ring
      _ ≤ m * m := Nat.mul_le_mul_left m hm500
      _ = m ^ 2 := by ring
  have hUbig : 2 * m + 7 ≤ U := by omega
  refine ⟨m / 4, 4 * m + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- Uk k ≤ k + 1
    have h1 : U ≤ Nat.sqrt k := Nat.sqrt_le_self _
    have h2 : Nat.sqrt k ≤ k := Nat.sqrt_le_self _
    omega
  · -- hfinal
    intro j hj
    have hjle : j ≤ k + 3 := by rcases hj with h | h | h <;> omega
    have hUj : U ≤ j := by rcases hj with h | h | h <;> omega
    have hstage_le : ClockAssembly.stageAt U j (4 * m) ≤ U + 5 := by
      have hsharp := ClockHclock.stageAt_le_sharp hUj (4 * m)
      have hexcess : (4 / 5 : ℝ) ^ (4 * m) * ((j : ℝ) - U) ≤ 1 := by
        have hjU : (j : ℝ) - U ≤ 2 ^ (m + 2) := by
          have h1 : (k : ℝ) + 3 ≤ 2 ^ (m + 2) := by
            have hk' : (k : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hklt
            have h2 : (2 : ℝ) ^ (m + 1) + 3 ≤ 2 ^ (m + 2) := by
              have h3 : (3 : ℝ) ≤ 2 ^ (m + 1) := by
                calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ (m + 1) :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
              calc (2 : ℝ) ^ (m + 1) + 3
                  ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by linarith
                _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
            linarith
          have hj' : (j : ℝ) ≤ k + 3 := by exact_mod_cast hjle
          have hU0 : (0 : ℝ) ≤ U := by positivity
          linarith
        have hpow : (4 / 5 : ℝ) ^ (4 * m) = (256 / 625) ^ m := by
          rw [pow_mul]
          norm_num
        calc (4 / 5 : ℝ) ^ (4 * m) * ((j : ℝ) - U)
            ≤ (256 / 625) ^ m * 2 ^ (m + 2) := by
              rw [hpow]
              apply mul_le_mul_of_nonneg_left hjU (by positivity)
          _ = 4 * (512 / 625) ^ m := by
              rw [pow_add]
              have : (256 / 625 : ℝ) ^ m * 2 ^ m = (512 / 625) ^ m := by
                rw [← mul_pow]; norm_num
              nlinarith [this]
          _ ≤ 4 * (512 / 625) ^ 7 := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact pow_le_pow_of_le_one (by norm_num)
                (by norm_num) (by omega)
          _ ≤ 1 := by norm_num
      have hreal : (ClockAssembly.stageAt U j (4 * m) : ℝ)
          ≤ U + 5 := by linarith [hsharp, hexcess]
      exact_mod_cast hreal
    have hsucc : ClockAssembly.stageAt U j (4 * m + 1)
        = ClockDescent.nextStage U
            (ClockAssembly.stageAt U j (4 * m)) :=
      ClockAssembly.stageAt_succ U j (4 * m)
    rw [hsucc]
    unfold ClockDescent.nextStage
    apply max_eq_left
    apply Nat.div_le_of_le_mul
    omega
  · -- hstage
    intro j hj t _
    have hUj : U ≤ j := by rcases hj with h | h | h <;> omega
    have hge : U ≤ ClockAssembly.stageAt U j t :=
      ClockEntrance.le_stageAt hUj t
    constructor
    · omega
    · calc 16 * (m / 4) ^ 2 = (4 * (m / 4)) ^ 2 := by ring
        _ ≤ m ^ 2 := Nat.pow_le_pow_left h4L 2
        _ ≤ U := hm2U
        _ ≤ ClockAssembly.stageAt U j t := hge
  · -- hpT, via Nat version
    have hnat : (4 * m + 1) * (k + 3) ≤ 3 * 2 ^ (U - 2) := by
      have hT : 4 * m + 1 ≤ 5 * m := by omega
      have hk3 : k + 3 ≤ 2 ^ (m + 2) := by
        have h1 : 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 2) := by
          have h3 : 3 ≤ 2 ^ (m + 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right
              (by norm_num) (by omega : 2 ≤ m + 1))
          calc 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
            _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
        omega
      have hprod : (4 * m + 1) * (k + 3) ≤ 20 * m * 2 ^ m := by
        calc (4 * m + 1) * (k + 3) ≤ (5 * m) * 2 ^ (m + 2) :=
              Nat.mul_le_mul hT hk3
          _ = 20 * m * 2 ^ m := by rw [pow_add]; ring
      refine le_trans hprod ?_
      have hexp : U - 2 = m + (U - 2 - m) := by omega
      rw [hexp, pow_add]
      have hd : m + 5 ≤ U - 2 - m := by omega
      have h20 : 20 * m ≤ 3 * 2 ^ (U - 2 - m) := by
        calc 20 * m ≤ 32 * m := by omega
          _ ≤ 32 * 2 ^ m :=
              Nat.mul_le_mul_left 32 (Nat.le_of_lt m.lt_two_pow_self)
          _ = 2 ^ (m + 5) := by rw [pow_add]; ring
          _ ≤ 2 ^ (U - 2 - m) :=
              Nat.pow_le_pow_right (by norm_num) hd
          _ ≤ 3 * 2 ^ (U - 2 - m) := by
              have := Nat.two_pow_pos (U - 2 - m)
              omega
      calc 20 * m * 2 ^ m = 2 ^ m * (20 * m) := by ring
        _ ≤ 2 ^ m * (3 * 2 ^ (U - 2 - m)) :=
            Nat.mul_le_mul_left _ h20
        _ = 3 * (2 ^ m * 2 ^ (U - 2 - m)) := by ring
    have hcast : ((4 * m + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)
        ≤ 3 * (2 : ℝ) ^ (U - 2) := by exact_mod_cast hnat
    push_cast at hcast
    convert hcast using 2 <;> push_cast <;> ring
  · -- hsum, via Nat version
    have hnat : (4 * m + 1) * U + 5 * (k + 3) + 4 * (4 * m + 1)
        ≤ 6 * k := by
      have hTU : (4 * m + 1) * U ≤ 5 * U ^ 2 := by
        have hT : 4 * m + 1 ≤ 5 * U := by omega
        calc (4 * m + 1) * U ≤ (5 * U) * U := Nat.mul_le_mul_right U hT
          _ = 5 * U ^ 2 := by ring
      have hT4 : 4 * (4 * m + 1) + 15 ≤ U ^ 2 := by
        nlinarith [hmU, hU500]
      have h6 : 6 * U ^ 2 ≤ k := by
        calc 6 * U ^ 2 ≤ U ^ 4 := by
              have : 6 ≤ U ^ 2 := by nlinarith [hU500]
              calc 6 * U ^ 2 ≤ U ^ 2 * U ^ 2 :=
                    Nat.mul_le_mul_right _ this
                _ = U ^ 4 := by ring
          _ ≤ k := hU4pow
      omega
    have hcast : ((4 * m + 1 : ℕ) : ℝ) * U
        + 5 * ((k + 3 : ℕ) : ℝ) + 4 * ((4 * m + 1 : ℕ) : ℝ)
        ≤ 6 * k := by exact_mod_cast hnat
    push_cast at hcast
    convert hcast using 2 <;> push_cast <;> ring
  · -- hsy
    have h1 : 6 * k < 2 ^ (m + 4) := by
      calc 6 * k < 6 * 2 ^ (m + 1) := by omega
        _ = 12 * 2 ^ m := by rw [pow_succ']; ring
        _ < 16 * 2 ^ m := by
            have := Nat.two_pow_pos m
            nlinarith [this]
        _ = 2 ^ (m + 4) := by rw [pow_add]; ring
    refine lt_of_lt_of_le h1 ?_
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  · -- hcentre
    have hγ : (83 : ℝ) / 400 < 1 - Real.logb 2 3 / 2 := by
      have h := ClockDescent.logb_two_three_bounds.2
      linarith
    have h2γ : 2 / (1 - Real.logb 2 3 / 2) ≤ 10 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - Real.logb 2 3 / 2)]
      linarith
    -- sqrt bounds
    have hs1 : (1 : ℝ) ≤ Real.sqrt k :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hkpos)
    have hsm : (m : ℝ) ≤ Real.sqrt k := by
      apply Real.le_sqrt_of_sq_le
      have hUk : U ≤ k :=
        le_trans (Nat.le_self_pow (by norm_num) U) hU4pow
      have : m ^ 2 ≤ k := le_trans hm2U hUk
      exact_mod_cast this
    have hmsqrtU : (m : ℝ) * Real.sqrt U ≤ Real.sqrt k := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ U)]
      have h1 : m ^ 2 * U ≤ U ^ 2 := by
        calc m ^ 2 * U ≤ U * U := Nat.mul_le_mul_right U hm2U
          _ = U ^ 2 := by ring
      have h2 : U ^ 2 ≤ k := by
        calc U ^ 2 ≤ U ^ 4 := by
              apply Nat.pow_le_pow_right (by omega) (by norm_num)
          _ ≤ k := hU4pow
      exact_mod_cast le_trans h1 h2
    have hsqrtk3 : Real.sqrt (k + 3) ≤ Real.sqrt k + 1 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [add_pow_two, Real.sq_sqrt (by positivity : (0:ℝ) ≤ k)]
        push_cast
        linarith [hs1]
    have hLr : ((m / 4 : ℕ) : ℝ) ≤ m / 4 := by
      have : (4 : ℝ) * (m / 4 : ℕ) ≤ m := by exact_mod_cast h4L
      linarith
    have hTr : ((4 * m + 1 : ℕ) : ℝ) ≤ 5 * m := by
      push_cast
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hB : (317 * (((m / 4 : ℕ) / 40)
          * ((4 * m + 1 : ℕ) * Real.sqrt U
            + 20 * Real.sqrt (k + 3))) + 2000) / 83
        ≤ (3 / 5) * m * Real.sqrt k + m := by
      have hinner : ((m / 4 : ℕ) / 40 : ℝ)
            * ((4 * m + 1 : ℕ) * Real.sqrt U
              + 20 * Real.sqrt (k + 3))
          ≤ (5 * m / 32) * Real.sqrt k + m / 8 := by
        have hL40 : ((m / 4 : ℕ) / 40 : ℝ) ≤ m / 160 := by
          have := hLr
          push_cast
          linarith
        have hbracket : ((4 * m + 1 : ℕ) : ℝ) * Real.sqrt U
              + 20 * Real.sqrt (k + 3)
            ≤ 5 * (m * Real.sqrt U) + 20 * Real.sqrt k + 20 := by
          have h1 : ((4 * m + 1 : ℕ) : ℝ) * Real.sqrt U
              ≤ (5 * m) * Real.sqrt U :=
            mul_le_mul_of_nonneg_right hTr (Real.sqrt_nonneg _)
          nlinarith [h1, hsqrtk3]
        calc ((m / 4 : ℕ) / 40 : ℝ)
              * ((4 * m + 1 : ℕ) * Real.sqrt U
                + 20 * Real.sqrt (k + 3))
            ≤ (m / 160) * (5 * (m * Real.sqrt U)
                + 20 * Real.sqrt k + 20) := by
              apply mul_le_mul hL40 hbracket (by positivity)
                (by positivity)
          _ ≤ (5 * m / 32) * Real.sqrt k + m / 8 := by
              have hm0 : (0 : ℝ) ≤ m := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hmsqrtU
                (show (0:ℝ) ≤ m / 32 by positivity)]
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hs0 : (0 : ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg _
      have hB2 : (317 * (((m / 4 : ℕ) / 40)
            * ((4 * m + 1 : ℕ) * Real.sqrt U
              + 20 * Real.sqrt (k + 3))) + 2000) / 83
          ≤ 317 / 83 * ((5 * m / 32) * Real.sqrt k + m / 8)
            + 2000 / 83 := by linarith [hinner]
      have hm500r : (500000 : ℝ) ≤ m := by exact_mod_cast hm500
      nlinarith [hB2, hm500r, mul_nonneg hm0 hs0,
        mul_le_mul_of_nonneg_left hs1 hm0]
    have hrad : (m : ℝ) * Real.sqrt k + Real.sqrt k ≤ radk k := by
      have hsqrtlt : Real.sqrt k < Nat.sqrt k + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        have h : k < (Nat.sqrt k + 1) ^ 2 := by
          simpa [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt k
        have hcast : (k : ℝ) < ((Nat.sqrt k + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast h
        push_cast at hcast
        convert hcast using 2
      have hrad_eq : (radk k : ℝ)
          = (Nat.sqrt k + 1) * (m + 1) := by
        unfold radk
        push_cast
        ring
      rw [hrad_eq]
      have hm1 : (0 : ℝ) ≤ m + 1 := by positivity
      calc (m : ℝ) * Real.sqrt k + Real.sqrt k
          = Real.sqrt k * (m + 1) := by ring
        _ ≤ (Nat.sqrt k + 1) * (m + 1) :=
            mul_le_mul_of_nonneg_right hsqrtlt.le hm1
    have hms : (m : ℝ) * Real.sqrt k ≥ m ^ 2 := by
      calc (m : ℝ) ^ 2 = m * m := by ring
        _ ≤ m * Real.sqrt k :=
            mul_le_mul_of_nonneg_left hsm (by positivity)
    have hm500r : (500000 : ℝ) ≤ m := by exact_mod_cast hm500
    nlinarith [hB, h2γ, hc1, hrad, hms, hs1, hm500r]
  · -- hmarked
    have hexp : Real.exp (-((m / 4 : ℕ) : ℝ) ^ 2 / 3200)
        ≤ 1 / 2 ^ (6 * m) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ (6 * m))]
      have h2exp : (2 : ℝ) ^ (6 * m)
          = Real.exp ((6 * m : ℕ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2exp]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        linarith
      have hL2 : ((m : ℝ) / 5) ^ 2 ≤ ((m / 4 : ℕ) : ℝ) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have : (m : ℝ) ≤ 5 * (m / 4 : ℕ) := by exact_mod_cast hm5L
        linarith
      have hexp_le : Real.exp (-((m / 4 : ℕ) : ℝ) ^ 2 / 3200)
          * Real.exp ((6 * m : ℕ) * Real.log 2)
          ≤ Real.exp (-((m / 4 : ℕ) : ℝ) ^ 2 / 3200
              + (6 * m) * Real.log 2) := by
        rw [← Real.exp_add]
        apply le_of_eq
        push_cast
        ring
      refine le_trans hexp_le ?_
      rw [show (1 : ℝ) = Real.exp 0 by simp]
      apply Real.exp_le_exp.mpr
      push_cast
      have hm500r : (500000 : ℝ) ≤ m := by exact_mod_cast hm500
      have hlog2m : 6 * (m : ℝ) * Real.log 2 ≤ 6 * m := by
        simpa using
          mul_le_mul_of_nonneg_left (a := 6 * (m : ℝ)) hlog2 (by positivity)
      nlinarith [hL2, hlog2m, hm500r,
        mul_nonneg (show (0:ℝ) ≤ m by positivity)
          (show (0:ℝ) ≤ m - 480000 by linarith)]
    have hpref : 3 * (4 * m + 1) * 320 * (k + 2) ^ 2 * (k + 3) * 4
        ≤ 2 ^ (4 * m + 8) := by
      have h1 : 3 * (4 * m + 1) * 320 ≤ 2 ^ m := by
        calc 3 * (4 * m + 1) * 320 ≤ m ^ 2 := by omega
          _ ≤ 2 ^ (m / 4) := sq_le_two_pow_div_four (by omega)
          _ ≤ 2 ^ m :=
              Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
      have hk2 : k + 2 ≤ 2 ^ (m + 2) := by
        have h : 2 ^ (m + 1) + 2 ≤ 2 ^ (m + 2) := by
          have h2 : 2 ≤ 2 ^ (m + 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right
              (by norm_num) (by omega : 1 ≤ m + 1))
          calc 2 ^ (m + 1) + 2 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
            _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
        omega
      have hk3 : k + 3 ≤ 2 ^ (m + 2) := by
        have h : 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 2) := by
          have h3 : 3 ≤ 2 ^ (m + 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right
              (by norm_num) (by omega : 2 ≤ m + 1))
          calc 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
            _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
        omega
      calc 3 * (4 * m + 1) * 320 * (k + 2) ^ 2 * (k + 3) * 4
          ≤ 2 ^ m * (2 ^ (m + 2)) ^ 2 * 2 ^ (m + 2) * 4 := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul
              (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hk2 2)) hk3
        _ = 2 ^ (4 * m + 8) := by
            rw [← pow_mul, ← pow_add, ← pow_add,
              show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
            congr 1
            ring
    have h256k : 256 * k ≤ 2 ^ (2 * m) := le_of_lt (by
      calc 256 * k < 256 * 2 ^ (m + 1) := by omega
        _ = 2 ^ (m + 9) := by rw [pow_add]; ring
        _ ≤ 2 ^ (2 * m) :=
            Nat.pow_le_pow_right (by norm_num) (by omega))
    have hkposr : (0 : ℝ) < k := by exact_mod_cast hkpos
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    calc 3 * ((4 * m + 1 : ℕ) : ℝ)
          * (320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
            * Real.exp (-((m / 4 : ℕ) : ℝ) ^ 2 / 3200))
        = (3 * (4 * m + 1) * 320 * (k + 2) ^ 2 * (k + 3) * 4 : ℕ)
            * (2 : ℝ) ^ k
            * Real.exp (-((m / 4 : ℕ) : ℝ) ^ 2 / 3200) := by
          push_cast
          rw [pow_add]
          ring
      _ ≤ 2 ^ (4 * m + 8) * (2 : ℝ) ^ k * (1 / 2 ^ (6 * m)) := by
          apply mul_le_mul _ hexp (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ h2k.le
          exact_mod_cast hpref
      _ = (2 : ℝ) ^ k * (256 / 2 ^ (2 * m)) := by
          have h6 : (2 : ℝ) ^ (6 * m) = 2 ^ (4 * m) * 2 ^ (2 * m) := by
            rw [← pow_add]; congr 1; ring
          rw [h6, pow_add]
          field_simp
          ring
      _ ≤ (2 : ℝ) ^ k * (1 / k) := by
          apply mul_le_mul_of_nonneg_left _ h2k.le
          rw [div_le_div_iff₀ (by positivity) hkposr]
          have h : (256 : ℝ) * k ≤ 2 ^ (2 * m) := by
            exact_mod_cast h256k
          nlinarith [h]
      _ = 1 * (2 : ℝ) ^ k / k := by ring

/-- `hclock` with `Cclock = 1`, eventually, modulo centre
approximation.  Stage 7's regime existence is discharged. -/
theorem hclock_of_centre {c : ℕ → ℕ}
    (hcentrec : ∀ (k : ℕ), k ≥ 2 ^ 500000 →
      |((k : ℝ) - ((Uk k : ℕ) : ℝ)) / (1 - Real.logb 2 3 / 2)
          - ((c k : ℕ) : ℝ)| ≤ 1) :
    ∀ (k : ℕ), k ≥ 2 ^ 500000 →
      ((clockFail c k).card : ℝ) ≤ 1 * (2 : ℝ) ^ k / k :=
  hclock_of_eventual_regime (regime_exists hcentrec)


end ClockRegime
