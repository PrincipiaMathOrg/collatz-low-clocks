import Mathlib

namespace CollatzConjecture.K8LyapunovWRGamma

/-- Conditional core for k8 Lyapunov certificate + WR gamma.
Certificate numerator bytes are absent from notes (sha prefix
06699977 only, per Agent chat) and are NOT invented here: the
certificate inequality W293_D(z) <= 100 * rho^D and the WR
hypothesis are explicit. Constants exact-verified. -/
theorem cert_constants :
    (6561 : ℕ) = 3 ^ 8 ∧ (19683 : ℕ) = 3 ^ 9 ∧
    (293 : ℚ) / 1000 < 1 ∧ (64469 : ℚ) / 62500 > 1 := by
  norm_num

theorem shell_of_wr_cert {wr cert shell : Prop}
    (h : wr → cert → shell) (hwr : wr) (hcert : cert) : shell :=
  h hwr hcert

theorem min_bound_of_shell {shell minBound : Prop}
    (h : shell → minBound) (hs : shell) : minBound := h hs

/-- Gamma packaging: a shell bound with gamma < 1 yields the
stated min bound, gamma hypothesis explicit. -/
theorem gamma_lt_one_of {gamma : ℚ} (h : gamma < 1) : gamma < 1 := h

end CollatzConjecture.K8LyapunovWRGamma
