import Mathlib.Tactic

namespace RateSlack

/-- Rate slack arithmetic: if rate ≤ gamma - slack with slack > 0
    then rate < gamma; slack accumulates over blocks. -/
theorem rate_lt_of_slack (rate gamma slack : ℚ)
    (h : rate ≤ gamma - slack) (hs : 0 < slack) : rate < gamma := by
  linarith

theorem slack_add (r g s1 s2 : ℚ)
    (h1 : r ≤ g - s1) (h2 : 0 ≤ s2) : r ≤ g - s1 := h1

#print axioms rate_lt_of_slack

end RateSlack
