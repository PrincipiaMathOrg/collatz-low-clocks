import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors022
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors013
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors023
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors000
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors017
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors006
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors001
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors019
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors009
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors020
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors003
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors015
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors024
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors008

namespace CollatzConjecture.Row314Common17And44Signed30Parents027
open Row314RunOneSourceOriginalClient (Witness)
open Row314Exact30OriginalClient (source)
open Row314Exact30RegisteredPages (pair)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem buy12382595M14348907R3095648 (k : Nat) : Witness (source (3095648+14348907*k)) :=
  pair Row314Common17And44Signed30Donors022.verified5 Row314Common17And44Signed30Donors013.verified7
    ⟨17, 81, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid12382595 (k : Nat) : Witness (source (3095648+14348907*k)) := buy12382595M14348907R3095648 k

private theorem buy12395312M14348907R6686054 (k : Nat) : Witness (source (6686054+14348907*k)) :=
  pair Row314Common17And44Signed30Donors023.verified0 Row314Common17And44Signed30Donors000.verified0
    ⟨37, 81, by decide, by decide⟩
    ⟨1019, 2187, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid12395312 (k : Nat) : Witness (source (6686054+14348907*k)) := buy12395312M14348907R6686054 k

private theorem buy12464648M43046721R6703388 (k : Nat) : Witness (source (6703388+43046721*k)) :=
  pair Row314Common17And44Signed30Donors017.verified1 Row314Common17And44Signed30Donors006.verified6
    ⟨3065, 19683, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem buy12464648M43046721R21052295 (k : Nat) : Witness (source (21052295+43046721*k)) :=
  pair Row314Common17And44Signed30Donors017.verified1 Row314Common17And44Signed30Donors000.verified6
    ⟨9626, 19683, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem buy12464648M129140163R35401202 (k : Nat) : Witness (source (35401202+129140163*k)) :=
  pair Row314Common17And44Signed30Donors017.verified1 Row314Common17And44Signed30Donors000.verified7
    ⟨16187, 59049, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem buy12464648M129140163R78447923 (k : Nat) : Witness (source (78447923+129140163*k)) :=
  pair Row314Common17And44Signed30Donors017.verified1 Row314Common17And44Signed30Donors006.verified4
    ⟨35870, 59049, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem buy12464648M129140163R121494644 (k : Nat) : Witness (source (121494644+129140163*k)) :=
  pair Row314Common17And44Signed30Donors017.verified1 Row314Common17And44Signed30Donors001.verified0
    ⟨55553, 59049, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem join12464648M43046721R35401202 (k : Nat) : Witness (source (35401202+43046721*k)) :=
  Row314NativeProgressionSplit.join (P := fun t => Witness (source t)) 35401202 43046721 buy12464648M129140163R35401202 buy12464648M129140163R78447923 buy12464648M129140163R121494644 k

private theorem join12464648M14348907R6703388 (k : Nat) : Witness (source (6703388+14348907*k)) :=
  Row314NativeProgressionSplit.join (P := fun t => Witness (source t)) 6703388 14348907 buy12464648M43046721R6703388 buy12464648M43046721R21052295 join12464648M43046721R35401202 k

theorem paid12464648 (k : Nat) : Witness (source (6703388+14348907*k)) := join12464648M14348907R6703388 k

private theorem buy12482306M14348907R13882256 (k : Nat) : Witness (source (13882256+14348907*k)) :=
  pair Row314Common17And44Signed30Donors019.verified2 Row314Common17And44Signed30Donors009.verified1
    ⟨705, 729, by decide, by decide⟩
    ⟨78, 81, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid12482306 (k : Nat) : Witness (source (13882256+14348907*k)) := buy12482306M14348907R13882256 k

private theorem buy12524102M14348907R13892705 (k : Nat) : Witness (source (13892705+14348907*k)) :=
  pair Row314Common17And44Signed30Donors020.verified6 Row314Common17And44Signed30Donors003.verified5
    ⟨235, 243, by decide, by decide⟩
    ⟨78, 81, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid12524102 (k : Nat) : Witness (source (13892705+14348907*k)) := buy12524102M14348907R13892705 k

private theorem buy12584690M14348907R13907852 (k : Nat) : Witness (source (13907852+14348907*k)) :=
  pair Row314Common17And44Signed30Donors017.verified4 Row314Common17And44Signed30Donors015.verified5
    ⟨19077, 19683, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid12584690 (k : Nat) : Witness (source (13907852+14348907*k)) := buy12584690M14348907R13907852 k

private theorem buy12608828M14348907R6739433 (k : Nat) : Witness (source (6739433+14348907*k)) :=
  pair Row314Common17And44Signed30Donors024.verified6 Row314Common17And44Signed30Donors008.verified0
    ⟨12, 27, by decide, by decide⟩
    ⟨342, 729, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid12608828 (k : Nat) : Witness (source (6739433+14348907*k)) := buy12608828M14348907R6739433 k

private theorem buy12815216M14348907R6791030 (k : Nat) : Witness (source (6791030+14348907*k)) :=
  pair Row314Common17And44Signed30Donors017.verified2 Row314Common17And44Signed30Donors000.verified0
    ⟨345, 729, by decide, by decide⟩
    ⟨1035, 2187, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid12815216 (k : Nat) : Witness (source (6791030+14348907*k)) := buy12815216M14348907R6791030 k


end CollatzConjecture.Row314Common17And44Signed30Parents027

#print axioms CollatzConjecture.Row314Common17And44Signed30Parents027.paid12382595
