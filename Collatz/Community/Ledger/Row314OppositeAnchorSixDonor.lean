import Collatz.Community.Ledger.Row314MiddleFootprints
namespace CollatzConjecture.Row314OppositeAnchorSixDonor
open ThreeHeightSixGateCertificates
open Row314MiddleFootprints (SixDonor)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

/-- An affine value misses a progression when their residues differ modulo the common gcd. -/
theorem miss {C S R0 M w t : ℕ} (h : R0 % Nat.gcd S M ≠ C % Nat.gcd S M) :
    R0 + M*w ≠ C + S*t := by
  intro e
  apply h
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_right S M
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_left S M
  generalize Nat.gcd S M = d at hx hy ⊢
  subst hx hy
  have := congrArg (· % d) e
  simpa [mul_assoc, Nat.add_mul_mod_self_left] using this

/-- No CarrySix gate value lies on the receiver ray `R(w)`. -/
theorem receiver_no_edge (b w : ℕ) :
    ¬ Row314CarrySix.Edge b (23840394310450+2^134*3^15*w) := by
  intro e
  obtain ⟨f, gs, reg, g, hg, t, -, hc⟩ := e
  have key : ∀ g ∈ gs, 23840394310450 % Nat.gcd g.form.slope (2^134*3^15) ≠
      g.form.constant % Nat.gcd g.form.slope (2^134*3^15) := by
    cases reg <;> decide +kernel
  exact miss (key g hg) hc

theorem receiver (w : ℕ) : ¬ SixDonor (23840394310450+2^134*3^15*w) := by
  rintro ⟨b, -, e⟩
  exact receiver_no_edge b w e

/-- On the caller ray `B(w)` the only CarrySix edge is the `b243_39` gate
`⟨143814030130,123834728448⟩`, bought by the source form `⟨1300402,1119744⟩`. -/
theorem caller_edge {b w : ℕ} (e : Row314CarrySix.Edge b (23840394310450+9*2^160*w)) :
    ∃ t, b = 1300402+1119744*t ∧
      23840394310450+9*2^160*w = 143814030130+123834728448*t := by
  obtain ⟨f, gs, reg, g, hg, t, hb, hc⟩ := e
  have key : ∀ g ∈ gs, 23840394310450 % Nat.gcd g.form.slope (9*2^160) ≠
      g.form.constant % Nat.gcd g.form.slope (9*2^160) ∨
      (f = ⟨1300402,1119744⟩ ∧ g.form = ⟨143814030130,123834728448⟩) := by
    cases reg <;> decide +kernel
  rcases key g hg with m | ⟨hf, hgf⟩
  · exact absurd hc (miss m)
  · refine ⟨t, ?_, ?_⟩
    · rw [hb, hf]; rfl
    · rw [hc, hgf]; rfl

/-- The caller half, with the catalogue fact about the one forced caller ray as an
explicit hypothesis: if no `b = 1300402+1119744 t` is `Earlier CheapSix`, the caller
ray carries no SixDonor. -/
theorem caller_of
    (cheap : ∀ t, ¬ Row314ChooseSix.Earlier Row314TwoFamilyIndependentFootprints.CheapSix
      (1300402+1119744*t)) (w : ℕ) :
    ¬ SixDonor (23840394310450+9*2^160*w) := by
  rintro ⟨b, early, e⟩
  obtain ⟨t, rfl, -⟩ := caller_edge e
  exact cheap t early

#print axioms receiver
#print axioms caller_edge
#print axioms caller_of
end CollatzConjecture.Row314OppositeAnchorSixDonor
