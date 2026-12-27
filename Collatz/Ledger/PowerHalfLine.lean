import Collatz.Ledger.Row314ResidualBuyerRank
import Collatz.Ledger.PowerHalfTable

/-!
# One arithmetic progression in the original three-profile reduction

A label is any shortcut-invariant predicate. The proof uses all true
addresses from the ternary transfer, so the same statement also yields
a finite-interval version with the price bound at the actual caller.
-/
namespace CollatzConjecture.PowerHalfLine
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open Row314CommonRank (parent)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 55000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 8192

def Test (P : ℕ → Prop) (n : ℕ) := P (418+729*n) ↔ P (3748+6561*n)
def Line (P : ℕ → Prop) := ∀ n, Test P n

variable {P : ℕ → Prop} {b d h : ℕ}

theorem normalize (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    Q P (658+1152*n) ↔ Test P n := by
  have ep:=endpoints_labels inv (f:=⟨658,1152⟩) (j:=7) (k:=n) (by decide) (by decide)
  rw [show endpoint ⟨658,1152⟩ 7=⟨418,729⟩ by decide +kernel,
    show endpoint (upper ⟨658,1152⟩) 7=⟨3748,6561⟩ by decide +kernel] at ep
  exact iff_congr ep.1 ep.2

theorem physical (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : b%576=82)
    (known : ∀ n, 658+1152*n<2^54*b → Test P n) :
    Q P b := by
  have step (d : ℕ) (row : d%1152=658) (bound : d<2^54*b) : Q P d := by
    obtain ⟨n,rfl⟩ : ∃ n,d=658+1152*n := ⟨d/1152,by omega⟩
    exact (normalize inv n).mpr (known n bound)
  by_cases on : b%1152=658
  · exact step _ on (by omega)
  obtain ⟨n,rfl⟩ : ∃ n,b=82+1152*n := ⟨b/1152,by omega⟩
  apply PowerHalfTable.whole n inv
  intro d call
  have p:=PowerHalfTable.at_call call
  exact step d p.1 p.2.1

theorem interval (inv : ∀ n, P n ↔ P (shortcutStep n)) (N : ℕ)
    (known : ∀ n, 658+1152*n<2^54*N → Test P n)
    (t : b%576=82) (small : b≤N) : Q P b :=
  physical inv t (fun n lt => known n (lt.trans_le (Nat.mul_le_mul_left _ small)))

theorem whole (inv : ∀ n, P n ↔ P (shortcutStep n)) (line : Line P)
    (t : b%576=82) : Q P b := physical inv t (fun n _ => line n)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Line ReachesOne := by
  constructor
  · intro ok n
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro test
  apply Row314ResidualBuyerRank.open_steps_iff.mpr
  intro h src _ _
  exact whole invariant test (Row314CostedPointed.only_height_one src.callback).1

theorem collatz (test : Line ReachesOne) : ∀ n, 0<n → ReachesOne n :=
  let p:=open_steps_iff.mpr test
  collatz_of_open_steps p.1 p.2

#print axioms normalize
#print axioms physical
#print axioms interval
#print axioms whole
#print axioms open_steps_iff
#print axioms collatz
end CollatzConjecture.PowerHalfLine
