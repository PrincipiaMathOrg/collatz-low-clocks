import Collatz.Community.Ledger.SignedReturnPairingCore

/- Seven signed return certificates to positive
   two-pair suffixes and original Paid clocks
   (lean-fd9633cc5392), third staged slice.
   CRT choice existence in [P, 2P) (the half not
   in SignedReturnPairingCore), mu-window integer
   bounds, and fee/Paid composition interfaces.
   NOT established here: the lift from signed
   rational jets, the calledZ source proofs,
   original fees in situ, or the log bound.
   Collatz is not proved; remainder open. -/

namespace CollatzConjecture.SignedReturnCrtCore

/-- CRT choice existence: every residue class mod P
    has a representative in [P, 2P). Together with
    `SignedReturnPairingCore.crt_interval_unique`
    this gives existence and uniqueness of the CRT
    choice. Which residue the certificates use is
    NOT proved here. -/
theorem crt_interval_exists {P : ℤ} (hP : 0 < P) (r : ℤ) :
    ∃ x : ℤ, P ≤ x ∧ x < 2 * P ∧ x ≡ r [ZMOD P] := by
  refine ⟨P + r % P, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ r % P := Int.emod_nonneg r (ne_of_gt hP)
    linarith
  · have h1 : r % P < P := Int.emod_lt_of_pos r hP
    linarith
  · have hmod : r % P ≡ r [ZMOD P] := Int.mod_modEq r P
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    rw [Int.modEq_iff_dvd]
    exact ⟨k - 1, by linarith [hk]⟩

/-- CRT choice existence and uniqueness packaged:
    exactly one representative of each residue
    class in [P, 2P). -/
theorem crt_interval_exists_unique {P : ℤ} (hP : 0 < P) (r : ℤ) :
    ∃ x : ℤ, P ≤ x ∧ x < 2 * P ∧ x ≡ r [ZMOD P] ∧
      ∀ y : ℤ, P ≤ y → y < 2 * P → y ≡ r [ZMOD P] → y = x := by
  obtain ⟨x, hx1, hx2, hx3⟩ := crt_interval_exists hP r
  refine ⟨x, hx1, hx2, hx3, ?_⟩
  intro y hy1 hy2 hy3
  exact SignedReturnPairingCore.crt_interval_unique hP
    ⟨hy1, hy2⟩ ⟨hx1, hx2⟩ (hy3.trans hx3.symm)

/-- Mu-window integer bounds: h < mu ≤ h + 1777
    gives 1 ≤ mu - h ≤ 1777 and the two-sided
    power comparison at base 6. Identification of
    mu with log_6 B for selected buyers is NOT
    proved here. -/
theorem mu_window_bounds {h mu : ℕ}
    (h1 : h < mu) (h2 : mu ≤ h + 1777) :
    1 ≤ mu - h ∧ mu - h ≤ 1777 ∧
      6 ^ h < 6 ^ mu ∧ 6 ^ mu ≤ 6 ^ (h + 1777) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact Nat.pow_lt_pow_right (by norm_num) h1
  · exact Nat.pow_le_pow_right (by norm_num) h2

/-- Two-pair positivity with CRT choice: both
    suffix coordinates lifted positive and a CRT
    representative chosen in [P, 2P), packaged.
    The chart offset and residue identification
    are NOT proved here. -/
theorem two_pair_crt_package {P : ℤ} (hP : 0 < P) (r : ℤ)
    {a b off : ℚ} (ha : -off < a) (hb : -off < b) :
    (0 < a + off ∧ 0 < b + off) ∧
      ∃ x : ℤ, P ≤ x ∧ x < 2 * P ∧ x ≡ r [ZMOD P] :=
  ⟨SignedReturnPairingCore.positivity_lift ha hb,
    crt_interval_exists hP r⟩

/-- Fee/Paid composition interface: CRT choice
    plus calledZ source proof plus original-fee
    identification giving a Paid clock, as caller
    hypotheses. None of the identifications is
    proved here. -/
theorem paid_clock_package {crt calledZ fee paid : Prop}
    (hc : crt) (hz : crt → calledZ)
    (hf : calledZ → fee) (hp : fee → paid) : paid :=
  hp (hf (hz hc))

end CollatzConjecture.SignedReturnCrtCore
