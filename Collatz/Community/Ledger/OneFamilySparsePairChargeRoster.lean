import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock000
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock001
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock002
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock003
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock004
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock005
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock006
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock007
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock008
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock009
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock010
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock011
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock012
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock013
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock014
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock015
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock016
import Collatz.Community.Ledger.OneFamilySparsePairChargeBlock017

namespace CollatzConjecture.OneFamilySparsePairChargeRoster
open OneFamilySparsePairChargeTable (Cell Reading Group groupOK stride charge period)
open HeightOneSparseJacobiOriginal (Accepts)
open TriplingOneFamilySparseRequests (Q)

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

def book : List Group :=
  OneFamilySparsePairChargeBlock000.groups ++
  OneFamilySparsePairChargeBlock001.groups ++
  OneFamilySparsePairChargeBlock002.groups ++
  OneFamilySparsePairChargeBlock003.groups ++
  OneFamilySparsePairChargeBlock004.groups ++
  OneFamilySparsePairChargeBlock005.groups ++
  OneFamilySparsePairChargeBlock006.groups ++
  OneFamilySparsePairChargeBlock007.groups ++
  OneFamilySparsePairChargeBlock008.groups ++
  OneFamilySparsePairChargeBlock009.groups ++
  OneFamilySparsePairChargeBlock010.groups ++
  OneFamilySparsePairChargeBlock011.groups ++
  OneFamilySparsePairChargeBlock012.groups ++
  OneFamilySparsePairChargeBlock013.groups ++
  OneFamilySparsePairChargeBlock014.groups ++
  OneFamilySparsePairChargeBlock015.groups ++
  OneFamilySparsePairChargeBlock016.groups ++
  OneFamilySparsePairChargeBlock017.groups
  
theorem passes : book.all groupOK = true := by
  simp only [book, List.all_append, OneFamilySparsePairChargeBlock000.passed, OneFamilySparsePairChargeBlock001.passed, OneFamilySparsePairChargeBlock002.passed, OneFamilySparsePairChargeBlock003.passed, OneFamilySparsePairChargeBlock004.passed, OneFamilySparsePairChargeBlock005.passed, OneFamilySparsePairChargeBlock006.passed, OneFamilySparsePairChargeBlock007.passed, OneFamilySparsePairChargeBlock008.passed, OneFamilySparsePairChargeBlock009.passed, OneFamilySparsePairChargeBlock010.passed, OneFamilySparsePairChargeBlock011.passed, OneFamilySparsePairChargeBlock012.passed, OneFamilySparsePairChargeBlock013.passed, OneFamilySparsePairChargeBlock014.passed, OneFamilySparsePairChargeBlock015.passed, OneFamilySparsePairChargeBlock016.passed, OneFamilySparsePairChargeBlock017.passed, Bool.true_and]

theorem paid {c : Cell} {ws : List Reading} {w : Reading} (group : (c,ws)∈book) (reading : w∈ws)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (B t : ℕ)
    (buyer : B=w.base+stride w*t) (readout : Accepts B (charge w) (period w)) : Q P B :=
  OneFamilySparsePairChargeTable.paid_group passes group reading inv B t buyer readout

#print axioms paid
end CollatzConjecture.OneFamilySparsePairChargeRoster
