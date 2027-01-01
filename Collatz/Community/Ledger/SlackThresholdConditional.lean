import Mathlib.Tactic

namespace CollatzConjecture.SlackThresholdConditional

theorem no_slack_of_threshold {D lower upper : ℚ}
    (hlower : lower ≤ D) (hupper : D ≤ upper) (hthresh : upper < lower) :
    False := by linarith

end CollatzConjecture.SlackThresholdConditional
