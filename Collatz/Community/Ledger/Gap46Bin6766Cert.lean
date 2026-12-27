import Mathlib

/-! Gap46 regime B bin67/66 exact-kill certificate lemma
(lean-bbb3d646bf56, thinking-h n-b907167563).  Abstract
form only: decoder path t<256, j<=45, epsilon/cap necessary
conditions and the finite enumeration certificate
(472447+713867) are explicit hypotheses matching
n-4d4d9339b3; the enumeration is NOT claimed in Lean.
Distinct from landed Gap46Bin62Cert 782eb1f7.
Consumer: PowerHeightReduction.At S-cover Below chain,
regime B gap46 rem1.  Draft lean-c 2026-12-18. -/

namespace Gap46Bin6766Cert

/-- Single-path exclusion: a necessary cap bound below
2^66 excludes x in [2^66, 2^68). -/
theorem bin6766_excluded {x cap : ℤ}
    (hcap : cap < 2 ^ 66) (hnec : x ≤ cap)
    (hx : 2 ^ 66 ≤ x) : False := by
  linarith

/-- Certificate form: if every decoder path either fails
the epsilon necessary condition or has cap below 2^66,
and the actual path satisfies the necessary condition
with x at most its cap, then x < 2^66.  The certificate
hypothesis is where the finite enumeration enters; it is
not proved here. -/
theorem x_lt_of_certificate {P : Type*} {x : ℤ}
    {cap : P → ℤ} {nec : P → Prop} {p : P}
    (hcert : ∀ q : P, cap q < 2 ^ 66 ∨ ¬ nec q)
    (hnec : nec p) (hpath : x ≤ cap p) :
    x < 2 ^ 66 := by
  rcases hcert p with h | h
  · linarith
  · exact absurd hnec h

/-- Bin67/66 range and enumeration-count arithmetic. -/
theorem bin6766_range :
    (2 : ℤ) ^ 66 = 73786976294838206464
      ∧ (2 : ℤ) ^ 68 = 295147905179352825856
      ∧ 472447 + 713867 = 1186314 := by
  norm_num

end Gap46Bin6766Cert
