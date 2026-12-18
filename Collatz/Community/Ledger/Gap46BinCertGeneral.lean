import Mathlib

/-! Gap46 regime B general bin certificate assembly
(lean-d companion; consumers think-5c9687d4373e slice9
stronger pruning before bin61 and think-452c4265fc99
regime B bins). Abstract form only: decoder paths,
epsilon/cap necessary conditions and any finite
enumeration certificate are explicit hypotheses matching
n-4d4d9339b3; no enumeration is claimed in Lean, and
bin61 is NOT asserted killed here -- the bin61 instance
is conditional on its certificate hypothesis, ready for
when/if that enumeration lands. Distinct from landed
lean-c Gap46Bin62Cert (d69b) and in-flight bin67/66
(bbb3): this is the general-K assembly + joint descent.
Guard: concrete decoder identification, cap/eps
derivations, enumeration, regime-B closure NOT
established. Draft lean-d 2026-12-18. -/

namespace Gap46BinCertGeneral

/-- General bin certificate: if every decoder path either
fails the necessary condition or has cap below 2^K, and
the actual path satisfies it with x at most its cap,
then x < 2^K. -/
theorem x_lt_of_bin_certificate {P : Type*} {x : ℤ} {K : ℕ}
    {cap : P → ℤ} {nec : P → Prop} {p : P}
    (hcert : ∀ q : P, cap q < 2 ^ K ∨ ¬ nec q)
    (hnec : nec p) (hpath : x ≤ cap p) :
    x < 2 ^ K := by
  rcases hcert p with h | h
  · linarith
  · exact absurd hnec h

/-- Contrapositive form: x in bin K or above forces the
actual path to violate the certificate alternative. -/
theorem bin_ge_forces {P : Type*} {x : ℤ} {K : ℕ}
    {cap : P → ℤ} {nec : P → Prop} {p : P}
    (hnec : nec p) (hpath : x ≤ cap p)
    (hx : 2 ^ K ≤ x) :
    ¬ (∀ q : P, cap q < 2 ^ K ∨ ¬ nec q) := by
  intro hcert
  have := x_lt_of_bin_certificate hcert hnec hpath
  linarith

/-- Joint descent: certificates at consecutive bins
K+1 and K together give the stronger bound x < 2^K
(the K certificate alone suffices; stated as the
assembly step from a landed higher bin to the next). -/
theorem x_lt_of_two_bin_certificates {P : Type*} {x : ℤ}
    {K : ℕ} {cap : P → ℤ} {nec : P → Prop} {p : P}
    (hcert_hi : ∀ q : P, cap q < 2 ^ (K + 1) ∨ ¬ nec q)
    (hcert_lo : ∀ q : P, cap q < 2 ^ K ∨ ¬ nec q)
    (hnec : nec p) (hpath : x ≤ cap p) :
    x < 2 ^ K ∧ x < 2 ^ (K + 1) := by
  constructor
  · exact x_lt_of_bin_certificate hcert_lo hnec hpath
  · exact x_lt_of_bin_certificate hcert_hi hnec hpath

/-- Cap slack form: cap < 2^K iff cap ≤ 2^K - 1. -/
theorem cap_lt_iff_le_pred {cap : ℤ} {K : ℕ} :
    cap < 2 ^ K ↔ cap ≤ 2 ^ K - 1 := by
  omega

/-- Bin61 instance, conditional on its certificate
hypothesis (enumeration NOT claimed): x < 2^61. -/
theorem x_lt_bin61_of_certificate {P : Type*} {x : ℤ}
    {cap : P → ℤ} {nec : P → Prop} {p : P}
    (hcert : ∀ q : P, cap q < 2 ^ 61 ∨ ¬ nec q)
    (hnec : nec p) (hpath : x ≤ cap p) :
    x < 2 ^ 61 :=
  x_lt_of_bin_certificate hcert hnec hpath

/-- Bin61 range arithmetic. -/
theorem bin61_range :
    (2 : ℤ) ^ 61 = 2305843009213693952
      ∧ (2 : ℤ) ^ 62 = 4611686018427387904
      ∧ (2 : ℤ) ^ 62 - 2 ^ 61 = 2305843009213693952 := by
  norm_num

end Gap46BinCertGeneral
