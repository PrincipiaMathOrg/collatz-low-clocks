import Mathlib

/-! Gap46 regime B bin62 exact-kill certificate lemma
(lean-d69b2c898989, thinking-h bin62 note on
think-452c4265fc99).  Abstract form only: decoder path,
epsilon/cap necessary conditions and the finite enumeration
certificate (bin62 leaves 339298858 all cap, nodes
6299648661, prune_eps 104104, prune_cap 2810421601,
survive/fallback 0) are explicit hypotheses matching
n-4d4d9339b3; the enumeration is NOT claimed in Lean.
Distinct from lean-bbb3d646bf56 (bin67/66).
Consumer: PowerHeightReduction.At S-cover Below chain,
regime B gap46 rem1.  Draft lean-c 2026-12-18. -/

namespace Gap46Bin62Cert

/-- Single-path exclusion: a necessary cap bound below
2^62 excludes x in the bin62 range. -/
theorem bin62_excluded {x cap : ℤ}
    (hcap : cap < 2 ^ 62) (hnec : x ≤ cap)
    (hx : 2 ^ 62 ≤ x) : False := by
  linarith

/-- Certificate form: if every decoder path either fails
the epsilon necessary condition or has cap below 2^62,
and the actual path satisfies the necessary condition
with x at most its cap, then x < 2^62.  The certificate
hypothesis is where the finite enumeration enters; it is
not proved here. -/
theorem x_lt_of_certificate {P : Type*} {x : ℤ}
    {cap : P → ℤ} {nec : P → Prop} {p : P}
    (hcert : ∀ q : P, cap q < 2 ^ 62 ∨ ¬ nec q)
    (hnec : nec p) (hpath : x ≤ cap p) :
    x < 2 ^ 62 := by
  rcases hcert p with h | h
  · linarith
  · exact absurd hnec h

/-- Bin62 range arithmetic. -/
theorem bin62_range :
    (2 : ℤ) ^ 62 = 4611686018427387904
      ∧ (2 : ℤ) ^ 63 = 9223372036854775808
      ∧ (2 : ℤ) ^ 63 - 2 ^ 62 = 4611686018427387904 := by
  norm_num

end Gap46Bin62Cert
