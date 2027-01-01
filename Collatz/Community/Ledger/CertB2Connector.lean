import Mathlib.Tactic

/- Abstract implication interface for part `lean-1dee36b8197f`.
`Cert B2` plus an explicit arm connector and a budget comparison
implies `Supports (prev B1) (prev B2)`. All route predicates are
parameters; no Remaining instance, certificate, connector, or
budget fact for Collatz is asserted here. -/
namespace CertB2Connector

variable {State : Type*}
variable {Cert Supports : State → State → Prop}
variable {prev : State → State} {B1 B2 : State} {budget1 budget2 : ℚ}

/-- Arm connector hypothesis, stated exactly: a certificate for
the pair `(B1, B2)` together with the budget comparison
`budget1 ≤ budget2` yields support of predecessors. This is an
explicit hypothesis, not a proved route fact. -/
def ArmConnector (Cert Supports : State → State → Prop)
    (prev : State → State) : Prop :=
  ∀ x y : State, ∀ b₁ b₂ : ℚ,
    Cert x y → b₁ ≤ b₂ → Supports (prev x) (prev y)

/-- Main implication with all hypotheses explicit. -/
theorem supports_prev_of_cert
    (hconn : ArmConnector Cert Supports prev)
    (hcert : Cert B1 B2) (hbudget : budget1 ≤ budget2) :
    Supports (prev B1) (prev B2) :=
  hconn B1 B2 budget1 budget2 hcert hbudget

/-- Contrapositive guard: failure of predecessor support refutes
the conjunction of certificate and budget comparison, assuming
the connector. Search output cannot bypass this. -/
theorem not_cert_and_budget_of_not_supports
    (hconn : ArmConnector Cert Supports prev)
    (hnot : ¬ Supports (prev B1) (prev B2)) :
    ¬ (Cert B1 B2 ∧ budget1 ≤ budget2) :=
  fun h => hnot (supports_prev_of_cert hconn h.1 h.2)

/-- Budget monotonicity: enlarging the second budget preserves
the implication. -/
theorem supports_prev_of_cert_budget_mono
    (hconn : ArmConnector Cert Supports prev)
    (hcert : Cert B1 B2) {budget2' : ℚ}
    (hbudget : budget1 ≤ budget2) (hmono : budget2 ≤ budget2') :
    Supports (prev B1) (prev B2) :=
  supports_prev_of_cert hconn hcert (le_trans hbudget hmono)

/-- Transitive support chaining through a middle predecessor,
under an explicit transitivity hypothesis on `Supports`. -/
theorem supports_trans
    (htrans : ∀ x y z : State, Supports x y → Supports y z →
      Supports x z)
    {B3 : State}
    (hconn : ArmConnector Cert Supports prev)
    (hcert₁ : Cert B1 B2) (hcert₂ : Cert B2 B3)
    {b₁ b₂ b₃ : ℚ} (hb₁ : b₁ ≤ b₂) (hb₂ : b₂ ≤ b₃) :
    Supports (prev B1) (prev B3) :=
  htrans _ _ _
    (supports_prev_of_cert hconn hcert₁ hb₁)
    (supports_prev_of_cert hconn hcert₂ hb₂)

#print axioms supports_prev_of_cert
#print axioms not_cert_and_budget_of_not_supports
#print axioms supports_trans

end CertB2Connector
