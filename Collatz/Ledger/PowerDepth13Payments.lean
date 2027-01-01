import Collatz.Ledger.PowerDepth13Cases.PA000
import Collatz.Ledger.PowerDepth13Cases.PA001
import Collatz.Ledger.PowerDepth13Cases.PA002
import Collatz.Ledger.PowerDepth13Cases.PA003
import Collatz.Ledger.PowerDepth13Cases.PA004
import Collatz.Ledger.PowerDepth13Cases.PA005
import Collatz.Ledger.PowerDepth13Cases.PA006
import Collatz.Ledger.PowerDepth13Cases.PA007
import Collatz.Ledger.PowerDepth13Cases.PA008
import Collatz.Ledger.PowerDepth13Cases.PA009
import Collatz.Ledger.PowerDepth13Cases.PA010
import Collatz.Ledger.PowerDepth13Cases.PA011
import Collatz.Ledger.PowerDepth13Cases.PA012
import Collatz.Ledger.PowerDepth13Cases.PA013
import Collatz.Ledger.PowerDepth13Cases.PA014
import Collatz.Ledger.PowerDepth13Cases.PA015
import Collatz.Ledger.PowerDepth13Cases.PA016
import Collatz.Ledger.PowerDepth13Cases.PA017
import Collatz.Ledger.PowerDepth13Cases.PA018
import Collatz.Ledger.PowerDepth13Cases.PA019
import Collatz.Ledger.PowerDepth13Cases.PA020
import Collatz.Ledger.PowerDepth13Cases.PA021
import Collatz.Ledger.PowerDepth13Cases.PA022
import Collatz.Ledger.PowerDepth13Cases.PB000
import Collatz.Ledger.PowerDepth13Cases.PB001
import Collatz.Ledger.PowerDepth13Cases.PB002
import Collatz.Ledger.PowerDepth13Cases.PB003
import Collatz.Ledger.PowerDepth13Cases.PB004
import Collatz.Ledger.PowerDepth13Cases.PB005
import Collatz.Ledger.PowerDepth13Cases.PB006
import Collatz.Ledger.PowerDepth13Cases.PB007

namespace CollatzConjecture.PowerDepth13Payments
open PowerDepth13Single (rayA rayB Sound join)
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

def areaA (t : ℕ) := ((((PowerDepth13Cases.PA000.area t ∨ PowerDepth13Cases.PA001.area t) ∨ (PowerDepth13Cases.PA002.area t ∨ (PowerDepth13Cases.PA003.area t ∨ PowerDepth13Cases.PA004.area t))) ∨ ((PowerDepth13Cases.PA005.area t ∨ (PowerDepth13Cases.PA006.area t ∨ PowerDepth13Cases.PA007.area t)) ∨ (PowerDepth13Cases.PA008.area t ∨ (PowerDepth13Cases.PA009.area t ∨ PowerDepth13Cases.PA010.area t)))) ∨ (((PowerDepth13Cases.PA011.area t ∨ (PowerDepth13Cases.PA012.area t ∨ PowerDepth13Cases.PA013.area t)) ∨ (PowerDepth13Cases.PA014.area t ∨ (PowerDepth13Cases.PA015.area t ∨ PowerDepth13Cases.PA016.area t))) ∨ ((PowerDepth13Cases.PA017.area t ∨ (PowerDepth13Cases.PA018.area t ∨ PowerDepth13Cases.PA019.area t)) ∨ (PowerDepth13Cases.PA020.area t ∨ (PowerDepth13Cases.PA021.area t ∨ PowerDepth13Cases.PA022.area t)))))

theorem paidA : Sound rayA areaA :=
  (join (join (join (join PowerDepth13Cases.PA000.paid PowerDepth13Cases.PA001.paid) (join PowerDepth13Cases.PA002.paid (join PowerDepth13Cases.PA003.paid PowerDepth13Cases.PA004.paid))) (join (join PowerDepth13Cases.PA005.paid (join PowerDepth13Cases.PA006.paid PowerDepth13Cases.PA007.paid)) (join PowerDepth13Cases.PA008.paid (join PowerDepth13Cases.PA009.paid PowerDepth13Cases.PA010.paid)))) (join (join (join PowerDepth13Cases.PA011.paid (join PowerDepth13Cases.PA012.paid PowerDepth13Cases.PA013.paid)) (join PowerDepth13Cases.PA014.paid (join PowerDepth13Cases.PA015.paid PowerDepth13Cases.PA016.paid))) (join (join PowerDepth13Cases.PA017.paid (join PowerDepth13Cases.PA018.paid PowerDepth13Cases.PA019.paid)) (join PowerDepth13Cases.PA020.paid (join PowerDepth13Cases.PA021.paid PowerDepth13Cases.PA022.paid)))))

#print axioms paidA

def areaB (t : ℕ) := (((PowerDepth13Cases.PB000.area t ∨ PowerDepth13Cases.PB001.area t) ∨ (PowerDepth13Cases.PB002.area t ∨ PowerDepth13Cases.PB003.area t)) ∨ ((PowerDepth13Cases.PB004.area t ∨ PowerDepth13Cases.PB005.area t) ∨ (PowerDepth13Cases.PB006.area t ∨ PowerDepth13Cases.PB007.area t)))

theorem paidB : Sound rayB areaB :=
  (join (join (join PowerDepth13Cases.PB000.paid PowerDepth13Cases.PB001.paid) (join PowerDepth13Cases.PB002.paid PowerDepth13Cases.PB003.paid)) (join (join PowerDepth13Cases.PB004.paid PowerDepth13Cases.PB005.paid) (join PowerDepth13Cases.PB006.paid PowerDepth13Cases.PB007.paid)))

#print axioms paidB

end CollatzConjecture.PowerDepth13Payments
