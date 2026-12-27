import Collatz.Community.Ledger.Row314Common13EvenFirstWallets

namespace CollatzConjecture.Row314Common13EvenFirstWallets

def ids00 : List (Fin 256) := [0]
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
theorem checks00 : ids00.all (fun i => bought (entry i))=true := by decide +kernel

theorem original00 (i : Fin 256) (h : i ∈ ids00) (n : ℕ)
    (on : n%Row314Common13Phases.modulus=row.first →
      ∃ k, n/Row314Common13Phases.modulus=(entry i).first+(entry i).stride*k)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Common13Phases.rawBuyer row n)) :
    ThreeLowPairRank.Q P (Row314Common13Phases.rawBuyer row n) :=
  raw _ ((List.all_eq_true.mp checks00) i h) n on inv earlier
#print axioms original00
end CollatzConjecture.Row314Common13EvenFirstWallets
