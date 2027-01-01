import Collatz.Community.Ledger.UnequalClockTraceCore

/- Unequal-clock grid exclusion, fourth
   slice (lean-aca38d59d447, section 3 of
   n-4ee0ace044): the F = -2^-l exit
   analysis. Starting from the forced grid
   value -1, odd letters fix the trace; the
   first even letter exits to -1 / 2 and
   further even letters give exactly
   -(1 / 2)^(k+1). One odd letter after the
   exit gives -1 / 4, and a second odd letter
   (or an odd letter after two even letters)
   makes the trace strictly positive forever,
   so it can never equal -2^-l < 0. This
   pins the post-exit word shape in the
   F = -2^-l case. NOT proved: upper-arm
   vertex list, classification
   a + b in {E - 1, E}, grid instantiation;
   explicit remaining inputs. -/

namespace UnequalClockExitCore

open UnequalClockTraceCore

/-- Traces compose over concatenated
    words. -/
theorem trace_append (w₁ w₂ : List Bool) :
    ∀ q : Rat,
      trace q (w₁ ++ w₂) =
        trace (trace q w₁) w₂ := by
  induction w₁ with
  | nil => intro q; rfl
  | cons b w₁ ih =>
      intro q
      cases b with
      | true => exact ih _
      | false => exact ih _

/-- Odd letters fix the forced start `-1`:
    the trace stays `-1` through any number
    of odd letters. -/
theorem trace_neg_one_odd (n : Nat) :
    trace (-1) (List.replicate n true) = -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h : trace (-1)
          (List.replicate (n + 1) true) =
          trace ((3 * (-1 : Rat) + 1) / 2)
            (List.replicate n true) := rfl
      rw [h]
      norm_num
      exact ih

/-- Even letters halve a negative power of
    one half exactly. -/
theorem trace_neg_pow_even (m k : Nat) :
    trace (-(1 / 2 : Rat) ^ m)
        (List.replicate k false) =
      -(1 / 2 : Rat) ^ (m + k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
      have h : trace (-(1 / 2 : Rat) ^ m)
            (List.replicate (k + 1) false) =
          trace (-(1 / 2 : Rat) ^ m / 2)
            (List.replicate k false) := rfl
      rw [h]
      have h2 : -(1 / 2 : Rat) ^ m / 2 =
          -(1 / 2 : Rat) ^ (m + 1) := by
        rw [pow_succ]
        ring
      rw [h2, ih (m + 1),
        show m + 1 + k = m + (k + 1) by omega]

/-- Exact exit values: from `-1`, after any
    number of odd letters, one even letter
    and then `k` further even letters, the
    trace is exactly `-(1 / 2)^(k + 1)`. -/
theorem trace_exit_even (n k : Nat) :
    trace (-1) (List.replicate n true ++
        false :: List.replicate k false) =
      -(1 / 2 : Rat) ^ (k + 1) := by
  rw [trace_append, trace_neg_one_odd]
  have h : trace (-1 : Rat)
        (false :: List.replicate k false) =
      trace (-(1 / 2 : Rat) ^ 1)
        (List.replicate k false) := by
    norm_num [trace]
  rw [h, trace_neg_pow_even, Nat.add_comm 1 k]

/-- A strictly positive trace stays strictly
    positive under every further letter. -/
theorem trace_pos (w : List Bool) :
    ∀ q : Rat, 0 < q → 0 < trace q w := by
  induction w with
  | nil => intro q hq; exact hq
  | cons b w ih =>
      intro q hq
      cases b with
      | true => exact ih _ (by linarith)
      | false => exact ih _ (by linarith)

/-- One odd letter after the exit: from
    `-1`, odd letters, one even letter and
    one odd letter give exactly `-1 / 4`,
    and any further even letters then give
    `-(1 / 2)^(k + 2)`. -/
theorem trace_exit_odd_even (n k : Nat) :
    trace (-1) (List.replicate n true ++
        false :: true ::
          List.replicate k false) =
      -(1 / 2 : Rat) ^ (k + 2) := by
  rw [trace_append, trace_neg_one_odd]
  have h : trace (-1 : Rat)
        (false :: true ::
          List.replicate k false) =
      trace (-(1 / 2 : Rat) ^ 2)
        (List.replicate k false) := by
    norm_num [trace]
  rw [h, trace_neg_pow_even, Nat.add_comm 2 k]

/-- Two odd letters after the exit make the
    trace strictly positive forever: it can
    never equal `-2^-l` or any nonpositive
    value, whatever the remaining word. -/
theorem trace_exit_two_odd_pos (n : Nat)
    (w : List Bool) :
    0 < trace (-1) (List.replicate n true ++
        false :: true :: true :: w) := by
  rw [trace_append, trace_neg_one_odd]
  have h : trace (-1 : Rat)
        (false :: true :: true :: w) =
      trace (1 / 8 : Rat) w := by
    norm_num [trace]
  rw [h]
  exact trace_pos w _ (by norm_num)

/-- An odd letter after two even letters
    likewise makes the trace strictly
    positive forever. Together with the
    exact exit values, a trace ending at
    `-2^-l < 0` after exiting `-1` admits at
    most one odd letter, and only immediately
    after the first even letter. -/
theorem trace_exit_even_odd_pos (n : Nat)
    (w : List Bool) :
    0 < trace (-1) (List.replicate n true ++
        false :: false :: true :: w) := by
  rw [trace_append, trace_neg_one_odd]
  have h : trace (-1 : Rat)
        (false :: false :: true :: w) =
      trace (1 / 8 : Rat) w := by
    norm_num [trace]
  rw [h]
  exact trace_pos w _ (by norm_num)

/-- Package form: the post-exit shapes that
    can end at a negative power of one half
    are exactly the all-even tail (value
    `-(1/2)^(k+1)`) and the single immediate
    odd letter followed by an all-even tail
    (value `-(1/2)^(k+2)`); every other
    post-exit shape shown here is positive.
    The upper-arm list and the classification
    `a + b in {E - 1, E}` remain explicit
    unproved inputs. -/
theorem package (n k : Nat) (w : List Bool) :
    trace (-1) (List.replicate n true ++
        false :: List.replicate k false) =
      -(1 / 2 : Rat) ^ (k + 1) ∧
    trace (-1) (List.replicate n true ++
        false :: true ::
          List.replicate k false) =
      -(1 / 2 : Rat) ^ (k + 2) ∧
    0 < trace (-1) (List.replicate n true ++
        false :: true :: true :: w) ∧
    0 < trace (-1) (List.replicate n true ++
        false :: false :: true :: w) :=
  ⟨trace_exit_even n k, trace_exit_odd_even n k,
    trace_exit_two_odd_pos n w,
    trace_exit_even_odd_pos n w⟩

end UnequalClockExitCore
