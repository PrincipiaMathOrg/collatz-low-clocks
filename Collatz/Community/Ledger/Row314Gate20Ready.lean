import Collatz.Community.Ledger.Row314Gate20Price00
import Collatz.Community.Ledger.Row314Gate20Price01
import Collatz.Community.Ledger.Row314Gate20Price02
import Collatz.Community.Ledger.Row314Gate20Price03
import Collatz.Community.Ledger.Row314Gate20Price04
import Collatz.Community.Ledger.Row314Gate20Price05
import Collatz.Community.Ledger.Row314Gate20Price06
namespace CollatzConjecture.Row314Gate20Ready
open Row314Gate20Helpers (X Y)
open Row314TablePermits (Span join)
set_option maxRecDepth 95000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 8192

theorem complete : Span 385543859986 440301256704 X Y 0 14457 := (join (join range00 (join range01 range02)) (join (join range03 range04) (join range05 range06)))

theorem ready (i : Nat) (hi : i < 14457) (t : Nat) :
    FactoryWitness.Fit 385543859986 440301256704 30 t (X i+Y i*t) := by
  obtain ⟨⟨five,nr,fl⟩,lt⟩ := complete i (Nat.zero_le _) hi t
  exact ⟨fl,five,nr,lt⟩
end CollatzConjecture.Row314Gate20Ready
