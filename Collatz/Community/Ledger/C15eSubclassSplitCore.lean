import Collatz.Community.Ledger.OneFamilyRepricingCore

/- c15e subclass-split helper search (lean-3215e4798228),
   staged core. B(k) affine/parity arithmetic, search-window
   arithmetic, and the two-helper payment interface. NOT
   established here: any found subclass, D affine forms,
   contacts, Shield LegacyH1+Edge, size bounds, or payment at
   Row314MiddleFootprints.weight L. Per the critic note, a
   finite menu does not cover cofinal callers. Collatz is not
   proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.C15eSubclassSplitCore

/-- The c15e buyer progression. -/
def B (k : ℕ) : ℕ := 26418770874358066 + 36520347436056576 * k

/-- B is strictly increasing and even for every k. -/
theorem B_mono_even (k : ℕ) : B k < B (k + 1) ∧ B k % 2 = 0 := by
  unfold B
  constructor <;> omega

/-- Search windows: s ∈ [-41, 10] has 52 values, t ∈ [-30, 50]
    has 81 values, clocks bounded by 80 and 110. -/
theorem window_counts :
    10 - (-41 : ℤ) + 1 = 52 ∧ 50 - (-30 : ℤ) + 1 = 81 ∧
      52 * 81 = 4212 := by
  norm_num

/-- Two-helper payment interface: two helper contacts plus
    Shield/Edge witnesses giving payment at the weight, as
    caller hypotheses. -/
theorem two_helper_package
    {contact₁ contact₂ shield edge paid : Prop}
    (h₁ : contact₁) (h₂ : contact₂) (hs : shield) (he : edge)
    (happly : contact₁ → contact₂ → shield → edge → paid) :
    paid :=
  happly h₁ h₂ hs he

end CollatzConjecture.C15eSubclassSplitCore
