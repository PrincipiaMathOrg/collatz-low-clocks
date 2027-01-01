import Collatz.Community.Ledger.HeightOneOrdinaryBuyerMeeting
import Collatz.Community.Ledger.Row314RegisteredCarryCharts

/-! F2. The two rails use the original buyer at their original clocks.
The literal clock pairs are little-endian entries 0..31 and 215269
of CLOCKS.u16.xz in the public BUYER-MEETINGS packet. -/
namespace CollatzConjecture.HeightOneBuyerPilotF2
open HeightOneOrdinaryBuyerMeeting
open Row314RegisteredCarryCharts (buyer)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

private def path (x : ℕ) : ℕ → ℕ
  | 0 => x
  | h+1 => path (if x%2=0 then x/2 else (3*x+1)/2) h

private theorem sound (x h : ℕ) : path x h = shortcutStep^[h] x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [path,ih,Function.iterate_succ_apply]
    simp only [shortcutStep,Nat.even_iff]

private def clocks : List (ℕ × ℕ) :=
  [(253,291),(263,233),(321,237),(209,209),(360,333),(403,403),(294,351),(497,432),
   (315,326),(250,312),(347,320),(298,198),(249,249),(379,360),(330,162),(265,235),
   (224,224),(327,327),(335,351),(416,340),(240,305),(340,386),(318,318),(448,291),
   (429,337),(288,288),(464,315),(418,220),(369,369),(339,461),(366,366),(263,263)]

private def times (s : ℕ) := clocks.getD s (0,0)

set_option trace.profiler true in
private theorem table : ∀ s : Fin 32, path (buyer s.val) (times s.val).1 = 1 ∧
    path (9*buyer s.val-1) (times s.val).2 = 1 := by
  decide +kernel

private theorem finish (s i j : ℕ) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (cert : path (buyer s) i=1 ∧ path (9*buyer s-1) j=1) :
    ThreeLowPairRank.Q P (buyer s) := by
  apply original_labels hp
  refine ⟨i,j,?_⟩
  rw [← sound,← sound,cert.1,cert.2]

theorem first32 (s : ℕ) (hs : s < 32) (P : ℕ → Prop)
    (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ThreeLowPairRank.Q P (buyer s) :=
  finish s (times s).1 (times s).2 hp (table ⟨s,hs⟩)

theorem last215269 (P : ℕ → Prop) (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ThreeLowPairRank.Q P (buyer 215269) :=
  finish 215269 255 255 hp (by decide +kernel)

#print axioms first32
#print axioms last215269
end CollatzConjecture.HeightOneBuyerPilotF2
