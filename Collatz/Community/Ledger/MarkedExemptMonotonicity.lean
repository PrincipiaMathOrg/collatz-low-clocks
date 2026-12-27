import Mathlib

namespace CollatzConjecture.MarkedExemptMonotonicity

/-- Abstract core for lean-f968de49059c.
Row `(d, res)`, `d ∣ L`, `res ≡ A [MOD L]`, slope `s`, intercept `c`.
Exempt means `c + s * res ≠ 2098 [MOD Nat.gcd (s * d) 2304]`.
(1) `g := Nat.gcd (s * d) 2304` divides `s * L`, and exempt is
equivalent to `c + s * A ≠ 2098 [MOD g]` (depends only on `A`).
(2) `d₁ ∣ d₂` implies `Nat.gcd (s * d₁) 2304 ∣ Nat.gcd (s * d₂) 2304`,
and exempt-feasibility at `d₁` implies exempt-feasibility at `d₂`
for the same `A, L` (both dividing `L`, same `res`).
Identification with PowerDirectPullback exempt/Avoids and census
data are explicit unproved links, not established here. -/

def exempt (c s d res : ℕ) : Prop :=
  ¬ (c + s * res ≡ 2098 [MOD Nat.gcd (s * d) 2304])

theorem gcd_dvd_sL {s d L : ℕ} (hdvd : d ∣ L) :
    Nat.gcd (s * d) 2304 ∣ s * L :=
  dvd_trans (Nat.gcd_dvd_left _ _) (Nat.mul_dvd_mul_left s hdvd)

theorem exempt_iff {c s A L d res : ℕ}
    (hdvd : d ∣ L) (hres : res ≡ A [MOD L]) :
    exempt c s d res
      ↔ ¬ (c + s * A ≡ 2098 [MOD Nat.gcd (s * d) 2304]) := by
  have hmul : s * res ≡ s * A [MOD s * L] :=
    Nat.ModEq.mul_left' s hres
  have hcong : c + s * res ≡ c + s * A [MOD Nat.gcd (s * d) 2304] :=
    Nat.ModEq.add_left c
      (Nat.ModEq.of_dvd (gcd_dvd_sL hdvd) hmul)
  unfold exempt
  constructor
  · intro h hex
    exact h (hcong.trans hex)
  · intro h hex
    exact h (hcong.symm.trans hex)

theorem gcd_mono {s d₁ d₂ : ℕ} (h : d₁ ∣ d₂) :
    Nat.gcd (s * d₁) 2304 ∣ Nat.gcd (s * d₂) 2304 := by
  apply Nat.dvd_gcd
  · exact dvd_trans (Nat.gcd_dvd_left _ _)
      (Nat.mul_dvd_mul_left s h)
  · exact Nat.gcd_dvd_right _ _

theorem exempt_mono {c s A L d₁ d₂ res : ℕ}
    (h12 : d₁ ∣ d₂) (h1L : d₁ ∣ L) (h2L : d₂ ∣ L)
    (hres : res ≡ A [MOD L]) (hex : exempt c s d₁ res) :
    exempt c s d₂ res := by
  rw [exempt_iff h1L hres] at hex
  rw [exempt_iff h2L hres]
  intro h2
  exact hex (Nat.ModEq.of_dvd (gcd_mono h12) h2)

end CollatzConjecture.MarkedExemptMonotonicity
