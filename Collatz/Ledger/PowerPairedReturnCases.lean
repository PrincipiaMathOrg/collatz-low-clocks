import Collatz.Ledger.PowerPairedReturnWord

/-!
# Two least-gap returns and a 35-step visitor

The first two instances cover one progression in each of j = 1,2
modulo 3. The last applies at every choice of the S30 prices.
-/
namespace CollatzConjecture.PowerPairedExchange
open PowerPairTransfer (Inv)
open PowerPairedLists (Cross)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Bridge)
open CatalanMiddle (Gap Prior)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

theorem tritOne (n : ℕ) : Move 18 245501 19683 18434 8
    (531441*n+366184) (7077888*n+4876959)
    (27*(268435456*n+184963185)+20) (27*(387420489*n+266948818)+20) := by
  refine ⟨?_, by omega, by norm_num; omega, by norm_num; omega,
    by norm_num; omega, by decide +kernel⟩
  constructor <;> decide +kernel

theorem tritTwo (n : ℕ) : Move 13 7433 81 74 13
    (129140163*n+51725777) (221184*n+88593)
    (27*(268435456*n+107519089)+20) (27*(387420489*n+155177333)+20) := by
  refine ⟨?_, by omega, by norm_num; omega, by norm_num; omega,
    by norm_num; omega, by decide +kernel⟩
  constructor <;> decide +kernel

theorem seven (n : ℕ) : Move 16 46649 81 58 18
    (2324522934*n+746755120) (131072*n+42107)
    (2^20*(131072*n+42107)-1) (81*(2324522934*n+746755120)+58) := by
  refine ⟨?_, by omega, by norm_num; omega, by norm_num; omega,
    by norm_num, by decide +kernel⟩
  constructor <;> decide +kernel

theorem exclude_other {P : ℕ → Prop} (g : Inv P) (n : ℕ) :
    (Prior P (387420489*n+266948818) → ¬ Gap P (387420489*n+266948818)) ∧
    (Prior P (387420489*n+155177333) → ¬ Gap P (387420489*n+155177333)) :=
  ⟨(tritOne n).exclude g, (tritTwo n).exclude g⟩

theorem cross_other {d b a y x z m w u l e f : ℕ} {t : Slot → ℕ} (n : ℕ)
    (p : w = 32*(387420489*n+266948818)+23 ∨ w = 32*(387420489*n+155177333)+23) :
    Cross d b a y x z m t w u l e f := by
  rcases p with r | r
  · exact (tritOne n).first r
  · exact (tritTwo n).first r

theorem seven_visitor (n : ℕ) :
    shortcutStep^[35] (22076194815+68719476736*n) =
    shortcutStep (120974329555+376572715308*n) := by
  have a := (seven n).visitor
  rw [show 22076194815+68719476736*n=2^(18+1)*(131072*n+42107)-1 by norm_num; omega]
  rw [show 35=16+(18+1) by decide, a]
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

theorem seven_bridge (d b x z : ℕ) (t : Slot → ℕ) (n : ℕ) :
    Bridge d b x z (120974329555+376572715308*n) t :=
  (seven n).bridge (by omega)

#print axioms tritOne
#print axioms tritTwo
#print axioms seven
#print axioms exclude_other
#print axioms cross_other
#print axioms seven_visitor
#print axioms seven_bridge
end CollatzConjecture.PowerPairedExchange
