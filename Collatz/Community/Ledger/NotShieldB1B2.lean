import Mathlib

namespace CollatzConjecture.NotShieldB1B2

/-- The two S-cylinder families. Concrete Shield/Cert/Disc/prev/fee
identifications are explicit hypotheses for consumers. -/
def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u
def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

/-- Modulus certificates: the residues are constant in `u`. -/
theorem B1_mod (u : ℕ) : B1 u % 2654208 = 1724050 := by
  unfold B1
  have h : 42467328 * u % 2654208 = 0 := by
    rw [show 42467328 * u = 2654208 * (16 * u) by ring]
    simp
  omega

theorem B2_mod (u : ℕ) : B2 u % 21233664 = 18375058 := by
  unfold B2
  have h : 191102976 * u % 21233664 = 0 := by
    rw [show 191102976 * u = 21233664 * (9 * u) by ring]
    simp
  omega

theorem B1_mod81 (u : ℕ) : B1 u % 81 = 46 := by
  unfold B1
  have h : 42467328 * u % 81 = 0 := by
    rw [show 42467328 * u = 81 * (524288 * u) by ring]
    simp
  omega

theorem B2_mod81 (u : ℕ) : B2 u % 81 = 46 := by
  unfold B2
  have h : 191102976 * u % 81 = 0 := by
    rw [show 191102976 * u = 81 * (2359296 * u) by ring]
    simp
  omega

theorem B1_lt_B2 (u : ℕ) : B1 u < B2 u := by unfold B1 B2; omega

theorem gap (u : ℕ) : B2 u - B1 u = 80352000 + 148635648 * u := by
  unfold B1 B2; omega

/-- Not-Shield conclusion from the modulus certificates, with the
companion-gate residue exclusion as an explicit hypothesis. -/
theorem not_shield {Shield : ℕ → Prop}
    (h1 : ∀ n, Shield n → n % 2654208 ≠ 1724050)
    (h2 : ∀ n, Shield n → n % 21233664 ≠ 18375058) (u : ℕ) :
    ¬ Shield (B1 u) ∧ ¬ Shield (B2 u) :=
  ⟨fun hs => h1 _ hs (B1_mod u), fun hs => h2 _ hs (B2_mod u)⟩

/-- Fee shape: any fee of the stated form is a power of two with
exponent congruent to 0 mod 32 offset by 96. -/
theorem fee_shape (g : ℕ) : (2 : ℕ) ^ (96 + 32 * g) = 2 ^ 96 * (2 ^ 32) ^ g := by
  rw [pow_add, pow_mul]

/-- Exact prev-equivalence logic core. On the 24 classes where `g1 > g2`
the comparison is `Cert B1 ∨ Disc B1`; on the other 57 classes it is
`Cert B1 ∨ Disc B1 ∨ (¬ Cert B2 ∧ ¬ Disc B2)`. The class split and the
identification of `prev` are explicit hypotheses. -/
theorem prev_equiv {prev1 prev2 : ℕ} {cert1 disc1 cert2 disc2 : Prop}
    {g1 g2 : ℕ}
    (h24 : g1 > g2 → (prev1 < prev2 ↔ cert1 ∨ disc1))
    (h57 : ¬ g1 > g2 →
      (prev1 < prev2 ↔ cert1 ∨ disc1 ∨ (¬ cert2 ∧ ¬ disc2))) :
    (g1 > g2 → (prev1 < prev2 ↔ cert1 ∨ disc1)) ∧
    (¬ g1 > g2 → (prev1 < prev2 ↔ cert1 ∨ disc1 ∨ (¬ cert2 ∧ ¬ disc2))) :=
  ⟨h24, h57⟩

theorem class_split : 24 + 57 = 81 := rfl

end CollatzConjecture.NotShieldB1B2
