import Collatz.Community.Ledger.SignedReturnWindowCore

/- Seven signed return certificates to positive
   two-pair suffixes and original Paid clocks
   (lean-fd9633cc5392), second staged slice.
   Two-pair suffix / CRT-interval uniqueness and
   positivity-lift arithmetic. NOT established
   here: the lift from signed rational jets, the
   calledZ source proofs, original fees, the CRT
   choice itself, or the log bound. Collatz is
   not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SignedReturnPairingCore

/-- CRT interval uniqueness: two integers in [P, 2P)
    congruent mod P are equal; the interval has
    length P. This is the uniqueness half of the
    CRT choice in [P, 2P); existence is NOT proved. -/
theorem crt_interval_unique {P x y : ℤ} (hP : 0 < P)
    (hx : P ≤ x ∧ x < 2 * P) (hy : P ≤ y ∧ y < 2 * P)
    (hcong : x ≡ y [ZMOD P]) : x = y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong
  have hbound : -P < x - y ∧ x - y < P := by
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hk0 : k = 0 := by
    by_contra hkne
    have : P ≤ |x - y| := by
      have hk' : x - y = -(P * k) := by linarith [hk]
      rw [hk', abs_neg]
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      rw [abs_mul, abs_of_pos hP]
      nlinarith [h1, hP]
    have habs : |x - y| < P := abs_lt.mpr hbound
    linarith [habs, this]
  rw [hk0] at hk
  linarith [hk]

/-- Positivity lift arithmetic: a signed jet value
    above -offset becomes positive after adding the
    offset; two-pair suffixes keep both coordinates
    positive under a common offset. Which offset the
    binary charts use is NOT proved here. -/
theorem positivity_lift {a b off : ℚ}
    (ha : -off < a) (hb : -off < b) :
    0 < a + off ∧ 0 < b + off := by
  constructor <;> linarith

/-- Certificate bookkeeping: seven certificates,
    four ports a0..a3, two compatible suffixes;
    2 * 2 = 4 port-suffix pairings, and the mu
    window width 1777 exceeds the certificate
    count. Identification with actual certificates
    is NOT proved here. -/
theorem certificate_bookkeeping :
    2 * 2 = 4 ∧ (7 : ℕ) < 1777 ∧ 4 < 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Log-scale interface (integer form): if
    6^h < B <= 6^(h+1777) then the exponent window
    has width 1777; the identification mu = log_6 B
    + O(1) for selected buyers is NOT proved here. -/
theorem log_window {h : ℕ} :
    6 ^ (h + 1777) = 6 ^ h * 6 ^ 1777 ∧
      6 ^ h < 6 ^ (h + 1777) := by
  refine ⟨by rw [pow_add], ?_⟩
  apply Nat.pow_lt_pow_right (by norm_num)
  omega

/-- Composition interface: pairing arithmetic plus
    lift/calledZ/fee identification giving Paid
    clocks, as caller hypotheses. The identification
    is NOT proved here. -/
theorem pairing_package {arith lift paid : Prop}
    (ha : arith) (hl : arith → lift)
    (hp : lift → paid) : paid :=
  hp (hl ha)

end CollatzConjecture.SignedReturnPairingCore
