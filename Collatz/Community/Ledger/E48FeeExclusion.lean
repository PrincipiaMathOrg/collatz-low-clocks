import Mathlib.Tactic

namespace CollatzConjecture.E48FeeExclusion

/-- Scalar fee-65 exclusion core: the zero-phase case `b = 0`
is incompatible with the phase condition `3 ∤ b`, for every
scale `s ≤ 48` and residue `r = 0`.  Hence no fee-65 scalar
certificate of this shape exists. -/
theorem fee65_scalar_exclusion {s r b : ℕ}
    (hs : s ≤ 48) (hr : r = 0) (hb : b = 0) : 3 ∣ b := by
  rw [hb]
  exact dvd_zero 3

theorem fee65_phase_incompatible {s r b : ℕ}
    (hs : s ≤ 48) (hr : r = 0) (hb : b = 0) (hphase : ¬ 3 ∣ b) :
    False :=
  hphase (fee65_scalar_exclusion hs hr hb)

/-- Fee-94 exclusion interface: if every fee-94 candidate
forces a phase divisible by `3` (explicit certificate
hypothesis) while the phase condition requires `3 ∤ b`,
there are no fee-94 candidates. -/
theorem fee94_exclusion {Cand : Type} {phase : Cand → ℕ}
    (hcert : ∀ c : Cand, 3 ∣ phase c)
    (hphase : ∀ c : Cand, ¬ 3 ∣ phase c) : IsEmpty Cand :=
  ⟨fun c => hphase c (hcert c)⟩

/-- Density arithmetic for the e48 certificate union:
`117310247 / 3^27` is in lowest terms as a count over
`3^27 = 7625597484987`, and the union count `3739` exceeds
the direct-lift count `3132` by `607`.  Certificate contents
themselves are explicit hypotheses elsewhere; this records
the exact scalar arithmetic. -/
theorem e48_density_arithmetic :
    (3 : ℕ) ^ 27 = 7625597484987 ∧ 3739 - 3132 = 607 ∧
    Nat.Coprime 117310247 (3 ^ 27) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [Nat.Coprime, Nat.gcd_rec]

end CollatzConjecture.E48FeeExclusion
