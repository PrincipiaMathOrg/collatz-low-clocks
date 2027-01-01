import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors026
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors008
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors019
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors017
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors000
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors024
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors009
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors023
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors021
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors005
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors006
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors020
import Collatz.Community.Ledger.Row314Common17And44Signed30Donors011

namespace CollatzConjecture.Row314Common17And44Signed30Parents029
open Row314RunOneSourceOriginalClient (Witness)
open Row314Exact30OriginalClient (source)
open Row314Exact30RegisteredPages (pair)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem buy13165622M14348907R14053085 (k : Nat) : Witness (source (14053085+14348907*k)) :=
  pair Row314Common17And44Signed30Donors026.verified1 Row314Common17And44Signed30Donors008.verified2
    ⟨8, 9, by decide, by decide⟩
    ⟨713, 729, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid13165622 (k : Nat) : Witness (source (14053085+14348907*k)) := buy13165622M14348907R14053085 k

private theorem buy13239980M14348907R6897221 (k : Nat) : Witness (source (6897221+14348907*k)) :=
  pair Row314Common17And44Signed30Donors019.verified7 Row314Common17And44Signed30Donors008.verified1
    ⟨350, 729, by decide, by decide⟩
    ⟨1051, 2187, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid13239980 (k : Nat) : Witness (source (6897221+14348907*k)) := buy13239980M14348907R6897221 k

private theorem buy13282586M14348907R14082326 (k : Nat) : Witness (source (14082326+14348907*k)) :=
  pair Row314Common17And44Signed30Donors017.verified1 Row314Common17And44Signed30Donors000.verified1
    ⟨6439, 6561, by decide, by decide⟩
    ⟨715, 729, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid13282586 (k : Nat) : Witness (source (14082326+14348907*k)) := buy13282586M14348907R14082326 k

private theorem buy13311422M14348907R14089535 (k : Nat) : Witness (source (14089535+14348907*k)) :=
  pair Row314Common17And44Signed30Donors024.verified0 Row314Common17And44Signed30Donors009.verified5
    ⟨26, 27, by decide, by decide⟩
    ⟨26, 27, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid13311422 (k : Nat) : Witness (source (14089535+14348907*k)) := buy13311422M14348907R14089535 k

private theorem buy13336451M14348907R3334112 (k : Nat) : Witness (source (3334112+14348907*k)) :=
  pair Row314Common17And44Signed30Donors023.verified2 Row314Common17And44Signed30Donors008.verified3
    ⟨2, 9, by decide, by decide⟩
    ⟨508, 2187, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid13336451 (k : Nat) : Witness (source (3334112+14348907*k)) := buy13336451M14348907R3334112 k

private theorem buy13339097M43046721R10509227 (k : Nat) : Witness (source (10509227+43046721*k)) :=
  pair Row314Common17And44Signed30Donors021.verified0 Row314Common17And44Signed30Donors005.verified7
    ⟨533, 2187, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem buy13339097M43046721R24858134 (k : Nat) : Witness (source (24858134+43046721*k)) :=
  pair Row314Common17And44Signed30Donors021.verified0 Row314Common17And44Signed30Donors006.verified1
    ⟨1262, 2187, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem buy13339097M43046721R39207041 (k : Nat) : Witness (source (39207041+43046721*k)) :=
  pair Row314Common17And44Signed30Donors021.verified0 Row314Common17And44Signed30Donors006.verified3
    ⟨1991, 2187, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) k

private theorem join13339097M14348907R10509227 (k : Nat) : Witness (source (10509227+14348907*k)) :=
  Row314NativeProgressionSplit.join (P := fun t => Witness (source t)) 10509227 14348907 buy13339097M43046721R10509227 buy13339097M43046721R24858134 buy13339097M43046721R39207041 k

theorem paid13339097 (k : Nat) : Witness (source (10509227+14348907*k)) := join13339097M14348907R10509227 k

private theorem buy13395959M14348907R3348989 (k : Nat) : Witness (source (3348989+14348907*k)) :=
  pair Row314Common17And44Signed30Donors023.verified4 Row314Common17And44Signed30Donors009.verified3
    ⟨6, 27, by decide, by decide⟩
    ⟨6, 27, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid13395959 (k : Nat) : Witness (source (3348989+14348907*k)) := buy13395959M14348907R3348989 k

private theorem buy13405949M14348907R10525940 (k : Nat) : Witness (source (10525940+14348907*k)) :=
  pair Row314Common17And44Signed30Donors020.verified5 Row314Common17And44Signed30Donors011.verified6
    ⟨178, 243, by decide, by decide⟩
    ⟨2, 3, by decide, by decide⟩
    (by decide) (by decide) k

theorem paid13405949 (k : Nat) : Witness (source (10525940+14348907*k)) := buy13405949M14348907R10525940 k


end CollatzConjecture.Row314Common17And44Signed30Parents029

#print axioms CollatzConjecture.Row314Common17And44Signed30Parents029.paid13165622
