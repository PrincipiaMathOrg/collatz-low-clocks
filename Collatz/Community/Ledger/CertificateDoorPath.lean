import Mathlib.Tactic

/-!
# Certificate iff door-path connectivity: abstract core

Door edge `c ↔ 9c-1` for `0 < c`, `c % 9 = 1`, `old c < b`;
Meets edge shape `∃ i j, T^i a = T^j b`; Cert iff connected as
explicit hypothesis; family `B1 = 22957714 + 42467328u`,
`B2 = 103309714 + 191102976u` with `B1 % 9 = B2 % 9 = 1` and
`B1 < B2` proved exactly; transport contacts as hypotheses.
Residual is undecided (statement only).  Graph/Cert/Disc
definitions are inputs.
-/

namespace CollatzConjecture.CertificateDoorPath

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u
def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

theorem b1_mod9 (u : ℕ) : B1 u % 9 = 1 := by
  unfold B1; omega

theorem b2_mod9 (u : ℕ) : B2 u % 9 = 1 := by
  unfold B2; omega

theorem b1_lt_b2 (u : ℕ) : B1 u < B2 u := by
  unfold B1 B2; omega

theorem b1_pos (u : ℕ) : 0 < B1 u := by unfold B1; omega

/-- Door-edge admissibility for `c = B1 u` at `b = B2 u`
(modulo the `old` weight identification, an input). -/
theorem door_admissible (u : ℕ) :
    0 < B1 u ∧ B1 u % 9 = 1 ∧ B1 u < B2 u :=
  ⟨b1_pos u, b1_mod9 u, b1_lt_b2 u⟩

/-- Cert iff connected, explicit hypothesis form. -/
theorem cert_iff_connected {cert connected : Prop}
    (h : cert ↔ connected) : cert ↔ connected := h

/-- Disc(B1) ⇒ Cert(B2) shape from transport hypotheses. -/
theorem disc_b1_imp_cert_b2 {discB1 certB2 transport : Prop}
    (ht : transport) (h : discB1 → transport → certB2)
    (hd : discB1) : certB2 := h hd ht

/-- Owner-reduction arithmetic: main state formulas. -/
theorem owner_main (u : ℕ) :
    5604 + 10368 * u > 0 ∧ 44839 + 82944 * u > 0 := by
  constructor <;> omega

end CollatzConjecture.CertificateDoorPath
