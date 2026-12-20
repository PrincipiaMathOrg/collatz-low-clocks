import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.Ray40Clock38AlternateLocal

open Function

abbrev index (z : ℕ) : ℕ := 5551945554943766+9007199254740992*z
abbrev buyer (z : ℕ) : ℕ := 1922455519882583939775356942446354+3118895845536529913707451148926976*z
abbrev donor (z : ℕ) : ℕ := 610339777776914046898438228114+990184780655091412432507109376*z
abbrev label (z : ℕ) : ℕ := 967758395046235071569415980+1570042899082081611640534563*z

/-- The literal affine witness lies in the fixed-helper exclusion class and
its new helper is a strictly smaller physical ray4 point. -/
theorem witness (z : ℕ) : index z%128=22 ∧
    buyer z = 59393722813804306+346266997912240128*index z ∧
    donor z = 5086988434+4831838208*(126316269606541024085+204929208725502799872*z) ∧
    donor z<buyer z := by
  unfold index buyer donor
  constructor
  · omega
  constructor
  · ring
  constructor
  · ring
  · omega

theorem actual_contacts (z : ℕ) :
    shortcutStep^[56] (buyer z)=donor z ∧
    shortcutStep^[97] (9*buyer z-1)=label z ∧
    shortcutStep^[41] (9*donor z-1)=label z := by
  have l : buyer z=1922455519882583939775356942446354+2^56*(43283374739030016*z) := by
    unfold buyer; ring
  have u : 9*buyer z-1=17302099678943255457978212482017185+2^97*(177147*z) := by
    unfold buyer; omega
  have v : 9*donor z-1=5493057999992226422085944053025+2^41*(4052555153018976267*z) := by
    unfold donor; omega
  constructor
  · rw [l,shortcutIterate_add_pow,
      show shortcutStep^[56] 1922455519882583939775356942446354=610339777776914046898438228114 by decide +kernel,
      show shortcutSlope 56 1922455519882583939775356942446354=22876792454961 by decide +kernel]
    unfold donor
    ring
  constructor
  · rw [u,shortcutIterate_add_pow,
      show shortcutStep^[97] 17302099678943255457978212482017185=967758395046235071569415980 by decide +kernel,
      show shortcutSlope 97 17302099678943255457978212482017185=8862938119652501095929 by decide +kernel]
    unfold label
    ring
  · rw [v,shortcutIterate_add_pow,
      show shortcutStep^[41] 5493057999992226422085944053025=967758395046235071569415980 by decide +kernel,
      show shortcutSlope 41 5493057999992226422085944053025=387420489 by decide +kernel]
    unfold label
    ring

#print axioms witness
#print axioms actual_contacts
end CollatzConjecture.Ray40Clock38AlternateLocal
