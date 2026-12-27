import Mathlib

/- Per-gate height-one payment theorem: abstract core.
Staged slice of lean-ef86da6796bf. The concrete signed-form pair
datum, Foot gate validity/2-compatibility, carry/ticket mod 3^9
data, audit avoidance, and the height-one payment conclusion
M mod 3^(v+7) for the four stated pairs are NOT established here.
This file proves the conditional layer: contact equalities
propagate under further iteration on both arms; the depth
3^(v+7) = 2187 * 3^v; the four stated ratios R = 4, 32, 64/3, 256
all satisfy R < 2^30; fee accounting caller 2^30 plus one
Floor127 helper; and the abstract implication chain from pair
datum + gate + audit hypotheses to a payment predicate.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.PerGateHeightOneCore

variable {State : Type}

/-- Contact propagation: a contact `T^a C = T^(a+de) H` persists
under any further common iteration. -/
theorem contact_shift {T : State → State} {C H : State} {a de s : ℕ}
    (h : T^[a] C = T^[a + de] H) :
    T^[s + a] C = T^[s + (a + de)] H := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- Both-arm contact package: the plain contact and the
`9x - 1` arm contact both propagate under further iteration. -/
theorem pair_contacts_shift {T : State → State} {C H : State}
    {a de s : ℕ} (arm : State → State)
    (h₁ : T^[a] C = T^[a + de] H)
    (h₂ : T^[a + s] (arm C) = T^[a + de + s] (arm H)) :
    T^[s + a] C = T^[s + (a + de)] H ∧
      T^[a + s] (arm C) = T^[a + de + s] (arm H) :=
  ⟨contact_shift h₁, h₂⟩

/-- Depth arithmetic: 3^(v+7) = 2187 * 3^v. -/
theorem depth_eq (v : ℕ) : 3 ^ (v + 7) = 2187 * 3 ^ v := by
  rw [pow_add]; norm_num; ring

/-- The four stated pair ratios satisfy R < 2^30. -/
theorem ratio_bounds :
    (4 : ℚ) < 2 ^ 30 ∧ (32 : ℚ) < 2 ^ 30 ∧
      (64 / 3 : ℚ) < 2 ^ 30 ∧ (256 : ℚ) < 2 ^ 30 := by
  norm_num

/-- Fee accounting: caller fee 2^30 plus one Floor127 helper fee
is 2^30 + 127, and each fee is positive. -/
theorem fee_accounting :
    2 ^ 30 + 127 = 1073741951 ∧ 0 < 2 ^ 30 ∧ 0 < 127 := by
  norm_num

/-- Abstract conditional payment chain: pair datum, gate validity
and audit avoidance together imply the payment predicate. The
concrete instantiation of these hypotheses is the remaining work. -/
theorem payment_of_hypotheses {PairDatum GateValid AuditAvoid Payment : Prop}
    (hpair : PairDatum) (hgate : GateValid) (haudit : AuditAvoid)
    (hmain : PairDatum → GateValid → AuditAvoid → Payment) :
    Payment :=
  hmain hpair hgate haudit

/-- Congruence form: payment at depth v+7 determines payment
modulo any smaller power 3^(w) with w ≤ v+7, via `Nat.ModEq`
transitivity through the stated modulus. -/
theorem payment_mod_dvd {M P v w : ℕ} (hw : w ≤ v + 7)
    (h : M ≡ P [MOD 3 ^ (v + 7)]) :
    M ≡ P [MOD 3 ^ w] :=
  h.of_dvd (pow_dvd_pow 3 hw)

end CollatzConjecture.PerGateHeightOneCore
