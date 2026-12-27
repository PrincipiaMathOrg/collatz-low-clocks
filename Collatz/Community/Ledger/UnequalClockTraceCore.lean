import Collatz.Community.Ledger.UnequalClockWordCore

/- Unequal-clock grid exclusion, third
   slice (lean-aca38d59d447, section 3 of
   n-4ee0ace044): the formal trace. Applying
   a parity word formally to a rational
   q0 = c / d with -1 <= q0, the trace F
   never falls below -1; after any even
   letter it is at least -1 / 2; and F = -1
   forces q0 = -1 with every letter odd.
   This is the F >= -1 step excluding the
   first two upper-arm vertices and forcing
   c / d = -1 in the F = -1 and F = -2^-l
   cases. NOT proved: upper-arm vertex list,
   F = -2^-l sub-analysis, classification
   a + b in {E - 1, E}; explicit remaining
   inputs. -/

namespace UnequalClockTraceCore

/-- Formal trace of a parity word (`true` =
    odd letter) applied to a rational. -/
def trace : Rat → List Bool → Rat
  | q, [] => q
  | q, true :: w => trace ((3 * q + 1) / 2) w
  | q, false :: w => trace (q / 2) w

/-- The trace never falls below `-1`. -/
theorem trace_ge_neg_one (w : List Bool) :
    ∀ q : Rat, -1 <= q → -1 <= trace q w := by
  induction w with
  | nil => intro q hq; exact hq
  | cons b w ih =>
      intro q hq
      cases b with
      | true =>
          apply ih
          linarith
      | false =>
          apply ih
          linarith

/-- Starting at least `-1 / 2`, the trace
    stays at least `-1 / 2` (in fact the
    first step already gives `-1 / 4`). -/
theorem trace_ge_neg_half (w : List Bool) :
    ∀ q : Rat, -1 / 2 <= q →
      -1 / 2 <= trace q w := by
  induction w with
  | nil => intro q hq; exact hq
  | cons b w ih =>
      intro q hq
      cases b with
      | true =>
          apply ih
          linarith
      | false =>
          apply ih
          linarith

/-- After an even letter the trace is at
    least `-1 / 2`, so it cannot end at
    `-1`: `trace q w = -1` with `-1 <= q`
    forces `q = -1` and every letter odd. -/
theorem trace_eq_neg_one (w : List Bool) :
    ∀ q : Rat, -1 <= q → trace q w = -1 →
      q = -1 ∧ ∀ b ∈ w, b = true := by
  induction w with
  | nil =>
      intro q _ h
      exact ⟨h, by simp⟩
  | cons b w ih =>
      intro q hq h
      cases b with
      | true =>
          have h1 : -1 <= (3 * q + 1) / 2 := by
            linarith
          obtain ⟨h2, h3⟩ := ih _ h1 h
          refine ⟨by linarith, ?_⟩
          intro b hb
          simp at hb
          rcases hb with rfl | hb
          · rfl
          · exact h3 b hb
      | false =>
          have h1 : -1 / 2 <= trace (q / 2) w :=
            trace_ge_neg_half w (q / 2) (by linarith)
          have h' : trace (q / 2) w = -1 := h
          rw [h'] at h1
          linarith

/-- Package form: for a grid start with
    `-d <= c`, `0 < d`, the formal trace of
    any parity word at `c / d` is at least
    `-1`, and equality forces `c = -d` with
    all letters odd. -/
theorem grid_trace (c d : Rat) (w : List Bool)
    (hd : 0 < d) (hc : -d <= c)
    (h : trace (c / d) w = -1) :
    c = -d ∧ ∀ b ∈ w, b = true := by
  have hq : -1 <= c / d := by
    rw [le_div_iff₀ hd]
    linarith
  obtain ⟨h1, h2⟩ := trace_eq_neg_one w _ hq h
  refine ⟨?_, h2⟩
  have : c / d = -1 := h1
  field_simp at this
  linarith

end UnequalClockTraceCore
