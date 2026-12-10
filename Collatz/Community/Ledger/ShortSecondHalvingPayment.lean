import Mathlib

/-!
# Upper payment after a prescribed short second halving (n-b34d344e48)

Write `C = -c'` (the offset is negative), so the first departure satisfies
`2^(δ+J) t + c' = 3^U m`; the wallet is `27 (B + 5) = 2^(e+3) m`; exact realization is
`3^J t + 2^H - 1 = 2^(H+K) u`; the third exit is `Y = 3^K u - 1`.
Under the two branches of the note's powers bound
`2^R ≥ 256 (3/2)^K max(1, F (3/2)^J / 2^H)`, `F = 27·3^U / 2^(e+3+δ)`,
with denominators cleared, `256 (Y + 1) ≤ 2^R (B + 6)`. If `Y = 2^R ℓ` (exact third halving),
the landing `ℓ` has `256 ℓ < B + 6`, hence `38 ℓ < B` for `B ≥ 2`.
At the replay e = 352, U = 224, δ = 1, J = 107, H = 2, K = 41, R = 97 both bounds hold
(the first with 0.64 bits to spare).
-/

namespace ShortSecondHalvingPayment

theorem upper_bound (δ J U e H K R t m u B c' : ℕ)
    (hdep : 2 ^ (δ + J) * t + c' = 3 ^ U * m)
    (hreal : 3 ^ J * t + (2 ^ H - 1) = 2 ^ (H + K) * u)
    (hB : 27 * (B + 5) = 2 ^ (e + 3) * m)
    (hF : 256 * 27 * 3 ^ (K + J + U) ≤ 2 ^ R * 2 ^ (H + K + δ + J + e + 3))
    (h1 : 256 * 3 ^ K ≤ 2 ^ R * 2 ^ K) :
    256 * (3 ^ K * u) ≤ 2 ^ R * (B + 6) := by
  set P := 2 ^ (H + K + δ + J + e + 3) with hP
  have hPpos : 0 < P := by positivity
  have e1 : P * (3 ^ K * u) = 2 ^ (δ + J + e + 3) * 3 ^ K * (3 ^ J * t + (2 ^ H - 1)) := by
    rw [hreal, hP]; ring
  have e2 : 2 ^ (δ + J + e + 3) * (3 ^ J * t) ≤ 3 ^ (J + U) * (27 * (B + 5)) := by
    have : 2 ^ (δ + J) * t ≤ 3 ^ U * m := by omega
    calc 2 ^ (δ + J + e + 3) * (3 ^ J * t) = 3 ^ J * 2 ^ (e + 3) * (2 ^ (δ + J) * t) := by ring
      _ ≤ 3 ^ J * 2 ^ (e + 3) * (3 ^ U * m) := Nat.mul_le_mul_left _ this
      _ = 3 ^ (J + U) * (2 ^ (e + 3) * m) := by ring
      _ = 3 ^ (J + U) * (27 * (B + 5)) := by rw [hB]
  have e3 : 2 ^ (δ + J + e + 3) * (2 ^ H - 1) ≤ 2 ^ (H + δ + J + e + 3) := by
    calc 2 ^ (δ + J + e + 3) * (2 ^ H - 1) ≤ 2 ^ (δ + J + e + 3) * 2 ^ H :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 ^ (H + δ + J + e + 3) := by rw [← pow_add]; ring_nf
  have e4 : P * (3 ^ K * u) ≤
      27 * 3 ^ (K + J + U) * (B + 5) + 3 ^ K * 2 ^ (H + δ + J + e + 3) := by
    rw [e1]
    calc 2 ^ (δ + J + e + 3) * 3 ^ K * (3 ^ J * t + (2 ^ H - 1))
        = 3 ^ K * (2 ^ (δ + J + e + 3) * (3 ^ J * t)) +
            3 ^ K * (2 ^ (δ + J + e + 3) * (2 ^ H - 1)) := by ring
      _ ≤ 3 ^ K * (3 ^ (J + U) * (27 * (B + 5))) + 3 ^ K * 2 ^ (H + δ + J + e + 3) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ e2) (Nat.mul_le_mul_left _ e3)
      _ = 27 * 3 ^ (K + J + U) * (B + 5) + 3 ^ K * 2 ^ (H + δ + J + e + 3) := by ring
  have e5 : 256 * (27 * 3 ^ (K + J + U) * (B + 5)) ≤ 2 ^ R * P * (B + 5) := by
    calc 256 * (27 * 3 ^ (K + J + U) * (B + 5)) = (256 * 27 * 3 ^ (K + J + U)) * (B + 5) := by ring
      _ ≤ (2 ^ R * P) * (B + 5) := Nat.mul_le_mul_right _ hF
  have e6 : 256 * (3 ^ K * 2 ^ (H + δ + J + e + 3)) ≤ 2 ^ R * P := by
    calc 256 * (3 ^ K * 2 ^ (H + δ + J + e + 3)) = (256 * 3 ^ K) * 2 ^ (H + δ + J + e + 3) := by ring
      _ ≤ (2 ^ R * 2 ^ K) * 2 ^ (H + δ + J + e + 3) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ R * P := by rw [hP, mul_assoc, ← pow_add]; ring_nf
  have key : P * (256 * (3 ^ K * u)) ≤ P * (2 ^ R * (B + 6)) := by
    calc P * (256 * (3 ^ K * u)) = 256 * (P * (3 ^ K * u)) := by ring
      _ ≤ 256 * (27 * 3 ^ (K + J + U) * (B + 5) + 3 ^ K * 2 ^ (H + δ + J + e + 3)) :=
          Nat.mul_le_mul_left _ e4
      _ = 256 * (27 * 3 ^ (K + J + U) * (B + 5)) + 256 * (3 ^ K * 2 ^ (H + δ + J + e + 3)) := by
          ring
      _ ≤ 2 ^ R * P * (B + 5) + 2 ^ R * P := Nat.add_le_add e5 e6
      _ = P * (2 ^ R * (B + 6)) := by ring
  exact Nat.le_of_mul_le_mul_left key hPpos

/-- The landing `ℓ` with `3^K u - 1 = 2^R ℓ` has 38-price strictly below `B` (for `B ≥ 2`). -/
theorem upper_payment (δ J U e H K R t m u B c' ℓ : ℕ)
    (hdep : 2 ^ (δ + J) * t + c' = 3 ^ U * m)
    (hreal : 3 ^ J * t + (2 ^ H - 1) = 2 ^ (H + K) * u)
    (hB : 27 * (B + 5) = 2 ^ (e + 3) * m)
    (hF : 256 * 27 * 3 ^ (K + J + U) ≤ 2 ^ R * 2 ^ (H + K + δ + J + e + 3))
    (h1 : 256 * 3 ^ K ≤ 2 ^ R * 2 ^ K)
    (hY : 3 ^ K * u - 1 = 2 ^ R * ℓ) (hu : 1 ≤ u) (hB2 : 2 ≤ B) :
    256 * ℓ < B + 6 ∧ 38 * ℓ < B := by
  have hb := upper_bound δ J U e H K R t m u B c' hdep hreal hB hF h1
  have h3 : 1 ≤ 3 ^ K * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : 2 ^ R * (256 * ℓ) < 2 ^ R * (B + 6) := by
    calc 2 ^ R * (256 * ℓ) = 256 * (2 ^ R * ℓ) := by ring
      _ < 256 * (3 ^ K * u) := by rw [← hY]; omega
      _ ≤ 2 ^ R * (B + 6) := hb
  have h256 : 256 * ℓ < B + 6 := Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨h256, by omega⟩

end ShortSecondHalvingPayment

#print axioms ShortSecondHalvingPayment.upper_bound
#print axioms ShortSecondHalvingPayment.upper_payment
