import Collatz.Community.Ledger.Row314B08EarlierPort
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08EarlierOriginal10625

open Axis36OddGate (Agree N)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open Row314B08EarlierPort (Return)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def source (n : ℕ) := 10625 + 1329227995784915872903807060280344576*n
def donor (n : ℕ) := 15 + 1947111321950560360698936123457536*n

theorem lower_words :
    replay 105 12349694842850 1544910480358446138912764343766390718167252992 = some (101,12501661269260561010807599884173312) ∧
    replay 94 18100677980 2263052461462567586297994644189048903565312 = some (101,12501661269260561010807599884173312) := by decide +kernel

theorem upper_words :
    replay 120 111147253585652 13904194323226015250214879093897516463505276928 = some (1622,202755595904452569706561330872953769) ∧
    replay 109 162906101822 20367472153163108276681951797701440132087808 = some (1622,202755595904452569706561330872953769) := by decide +kernel

theorem paths (n : ℕ) : Return (source n) (donor n) := by
  left
  constructor
  · rw [show N (source n) = 12349694842850+1544910480358446138912764343766390718167252992*n by unfold N source; omega,
        show N (donor n) = 18100677980+2263052461462567586297994644189048903565312*n by unfold N donor; omega]
    exact ⟨105, 94, (replay_sound _ _ _ _ _ lower_words.1 n).trans
      (replay_sound _ _ _ _ _ lower_words.2 n).symm⟩
  · rw [show 9*N (source n)+2 = 111147253585652+13904194323226015250214879093897516463505276928*n by unfold N source; omega,
        show 9*N (donor n)+2 = 162906101822+20367472153163108276681951797701440132087808*n by unfold N donor; omega]
    exact ⟨120, 109, (replay_sound _ _ _ _ _ upper_words.1 n).trans
      (replay_sound _ _ _ _ _ upper_words.2 n).symm⟩

theorem smaller (n : ℕ) : donor n < source n := by unfold donor source; omega

theorem price (excluded : BuyerExclusion) (n : ℕ) :
    old (buyer (donor n)) < old (buyer (source n)) :=
  Row314B08EarlierPort.earlier_price excluded (smaller n)

theorem original (excluded : BuyerExclusion) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer (source n))) :
    Agree P (buyer (source n)) :=
  Row314B08EarlierPort.original excluded (smaller n) (paths n) inv below

#print axioms lower_words
#print axioms upper_words
#print axioms paths
#print axioms smaller
#print axioms price
#print axioms original
end CollatzConjecture.Row314B08EarlierOriginal10625
