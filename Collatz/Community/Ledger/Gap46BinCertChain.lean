import Collatz.Community.Ledger.Gap46BinCertGeneral

/-! Gap46 regime B bin-certificate chain assembly
(lean-d companion to Gap46BinCertGeneral 0b4cff63;
consumers think-5c9687d4373e bin61 prep and
think-452c4265fc99 regime B bins 62-73 assembly).
Abstract form only: certificates are explicit
hypotheses; no enumeration claimed, no bin asserted
killed beyond its certificate hypothesis, concrete
decoder/cap/eps derivations and regime-B closure NOT
established. Draft lean-d 2026-12-18. -/

namespace Gap46BinCertGeneral

/-- Certificate weakening: a bin-K certificate is also
a bin-(K+1) certificate. -/
theorem certificate_succ {P : Type*} {K : ℕ}
    {cap : P → ℤ} {nec : P → Prop}
    (hcert : ∀ q : P, cap q < 2 ^ K ∨ ¬ nec q) :
    ∀ q : P, cap q < 2 ^ (K + 1) ∨ ¬ nec q := by
  intro q
  rcases hcert q with h | h
  · left
    have hpow : (2 : ℤ) ^ K ≤ 2 ^ (K + 1) := by
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · right; exact h

/-- Interval assembly: certificates at every bin in
[a, b] (a ≤ b) give the lowest bound x < 2^a. -/
theorem x_lt_of_interval_certificates {P : Type*}
    {x : ℤ} {a b : ℕ} {cap : P → ℤ} {nec : P → Prop}
    {p : P} (hab : a ≤ b)
    (hcert : ∀ K : ℕ, a ≤ K → K ≤ b →
      ∀ q : P, cap q < 2 ^ K ∨ ¬ nec q)
    (hnec : nec p) (hpath : x ≤ cap p) :
    x < 2 ^ a :=
  x_lt_of_bin_certificate (hcert a le_rfl hab) hnec hpath

/-- Failing-bin existence: if x ≥ 2^a with nec path,
some bin in [a, b] has no certificate (in fact a). -/
theorem exists_failing_bin {P : Type*} {x : ℤ}
    {a b : ℕ} {cap : P → ℤ} {nec : P → Prop} {p : P}
    (hab : a ≤ b) (hnec : nec p) (hpath : x ≤ cap p)
    (hx : 2 ^ a ≤ x) :
    ∃ K : ℕ, a ≤ K ∧ K ≤ b ∧
      ¬ (∀ q : P, cap q < 2 ^ K ∨ ¬ nec q) :=
  ⟨a, le_rfl, hab, bin_ge_forces hnec hpath hx⟩

/-- Bound weakening: x < 2^K implies x < 2^(K+n). -/
theorem x_lt_add_of_lt {x : ℤ} {K n : ℕ}
    (hx : x < 2 ^ K) : x < 2 ^ (K + n) := by
  have hpow : (2 : ℤ) ^ K ≤ 2 ^ (K + n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end Gap46BinCertGeneral
