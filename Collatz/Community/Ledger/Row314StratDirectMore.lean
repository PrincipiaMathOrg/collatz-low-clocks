import Collatz.Community.Ledger.Row314StratDirectMorePage00

namespace CollatzConjecture.Row314StratDirectMore
open Row314StratDirect
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314StratifiedPrice (weight price)
open private Legal replay LowForm low_at from Collatz.Community.Ledger.Row314FootCore
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option exponentiation.threshold 2048
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

inductive Cells (A X : ℕ → Prop) (G : ℕ → ℕ) : ℕ → Prop where
 | cell1492992_486921 (z : ℕ) (grow : 15650007410225054339465471672 ≤ price A X G (2098+2304*(486921+1492992*z))) : Cells A X G (486921+1492992*z)
 | cell1990656_1217687 (z : ℕ) (grow : 977343669247 ≤ price A X G (2098+2304*(1217687+1990656*z))) : Cells A X G (1217687+1990656*z)
 | cell1990656_1871996 (z : ℕ) (grow : 977343669228 ≤ price A X G (2098+2304*(1871996+1990656*z))) : Cells A X G (1871996+1990656*z)
 | cell1990656_1577084 (z : ℕ) (grow : 977343669236 ≤ price A X G (2098+2304*(1577084+1990656*z))) : Cells A X G (1577084+1990656*z)
 | cell1990656_1512599 (z : ℕ) (grow : 977343669237 ≤ price A X G (2098+2304*(1512599+1990656*z))) : Cells A X G (1512599+1990656*z)

theorem covered {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) {v : ℕ} (hit : Cells A X G v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (weight A X G L) P (2098+2304*v)) : Q P (2098+2304*v) := by
  cases hit with
  | cell1492992_486921 z grow =>
    have eqn : 2098+2304*(486921+1492992*z)=1121868082+3439853568*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray1492992_486921 inv cheap z grow live below
  | cell1990656_1217687 z grow =>
    have eqn : 2098+2304*(1217687+1990656*z)=2805552946+4586471424*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray1990656_1217687 inv cheap z grow live below
  | cell1990656_1871996 z grow =>
    have eqn : 2098+2304*(1871996+1990656*z)=4313080882+4586471424*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray1990656_1871996 inv cheap z grow live below
  | cell1990656_1577084 z grow =>
    have eqn : 2098+2304*(1577084+1990656*z)=3633603634+4586471424*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray1990656_1577084 inv cheap z grow live below
  | cell1990656_1512599 z grow =>
    have eqn : 2098+2304*(1512599+1990656*z)=3485030194+4586471424*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray1990656_1512599 inv cheap z grow live below

#print axioms covered
end CollatzConjecture.Row314StratDirectMore
