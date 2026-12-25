import Mathlib

namespace CollatzConjecture.ConsistentWordLowerBound

/-- Conditional core for the consistent-word lower-bound part.
The definitions of `EXH`, `h_cw` and closure lag are not supplied in
the part or its Agent chat thread (task text only), so they are
explicit inputs here. What is proved exactly is the implication
assembly the part asks for: an EXH-supplied lower bound on `h_cw`
transfers to closure lag, pointwise over a family, and failure of
the lower bound refutes the EXH input. No identification of these
abstract quantities with actual l9 pools is claimed. -/
theorem closure_lag_le_of_exh {lag h L : ℚ}
    (hexh : L ≤ h) (hlag : lag ≤ L) : lag ≤ h :=
  le_trans hlag hexh

/-- Family version: EXH lower bounds at every index transfer to
closure lag at every index. -/
theorem closure_lag_le_of_exh_family {ι : Type*}
    (lag h L : ι → ℚ)
    (hexh : ∀ i, L i ≤ h i) (hlag : ∀ i, lag i ≤ L i) :
    ∀ i, lag i ≤ h i :=
  fun i => le_trans (hlag i) (hexh i)

/-- Contrapositive: if `h_cw` falls below the claimed lower bound,
the EXH hypothesis supplying that bound cannot hold. -/
theorem not_exh_of_h_lt {h L : ℚ} (hlt : h < L) : ¬ L ≤ h :=
  not_le.mpr hlt

/-- Monotonicity in the bound: a stronger EXH lower bound gives a
stronger closure-lag conclusion. -/
theorem closure_lag_mono {lag h L₁ L₂ : ℚ}
    (h₁ : L₁ ≤ L₂) (hexh : L₂ ≤ h) (hlag : lag ≤ L₁) :
    lag ≤ h :=
  le_trans hlag (le_trans h₁ hexh)

end CollatzConjecture.ConsistentWordLowerBound
