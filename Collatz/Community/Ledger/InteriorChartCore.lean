import Mathlib.Tactic

-- Corrected Interior phases / depth-12 Book, second staged
-- slice (lean-68ac41a57093; first slice InteriorDepth12Core
-- landed check 7565c4ee73074beaaeaf0d3603479ece).
-- Exact chart/prefix arithmetic from the part statement and
-- abstract iterate-identity / rank-transfer forms.
-- NOT established: actual Interior-hypothesis port,
-- T^[19] chart identity, Row314FootInterior.Book receipt,
-- Foot rank transfer, full-family count.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.InteriorChartCore

theorem chart_arithmetic :
    531441 = 3 ^ 12 ∧ 150994944 = 9 * 2 ^ 24 ∧
    737 + 2592 * 158622 = 411148961 ∧
    9 * 45068338 - 1 = 405615041 ∧
    405615041 < 411148961 := by
  norm_num

/-- Second prefix 101010011 has binary value 339. -/
theorem second_prefix_value :
    1 * 2 ^ 8 + 0 * 2 ^ 7 + 1 * 2 ^ 6 + 0 * 2 ^ 5 +
    1 * 2 ^ 4 + 0 * 2 ^ 3 + 0 * 2 ^ 2 + 1 * 2 + 1 = 339 := by
  norm_num

/-- Iterate-identity transfer form: a 19-fold iterate
    identity at every w gives the chart equation at each w. -/
theorem iterate19_form {T : ℕ → ℕ} {chartIn chartOut : ℕ → ℕ}
    (h : ∀ w, T^[19] (chartIn w) = chartOut w) (w : ℕ) :
    T^[19] (chartIn w) = chartOut w := h w

/-- Rank-transfer form: a donor below source at every t
    transfers the strict comparison to any monotone rank. -/
theorem rank_transfer_form {donor source rank : ℕ → ℕ}
    (hmono : ∀ a b, a < b → rank a < rank b)
    (hlt : ∀ t, donor t < source t) (t : ℕ) :
    rank (donor t) < rank (source t) :=
  hmono _ _ (hlt t)

/-- Clock form: donor clock 47 exceeds source clock 28. -/
theorem clock_order : 28 < 47 ∧ 47 - 28 = 19 := by norm_num

end CollatzConjecture.InteriorChartCore
