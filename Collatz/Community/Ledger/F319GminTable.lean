import Mathlib
import Collatz.Community.Ledger.F319GminCert

/-!
[lean-h] Stage3b draft (DO NOT SUBMIT until F319GminCert
lands; split decide batches if a check nears 900s):
per-d gmin lower bounds by decide over generated
nondecreasing sequences (no native_decide), plus
explicit feasible witness sequences.  Exact mirror:
audit/lean-h-ba63-gmin-witnesses.txt ALL PASS.
Step-on-S/Gamma NOT established.
-/

set_option maxRecDepth 10000

namespace CollatzConjecture.F319GminTable

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert

theorem gmin_lower_d0 {W : List Bool}
    (hW : evens W < 4) :
    ¬ FeasibleWordC (zcellC 0) (targetC 0) W :=
  gmin_lower_bound_of_check (d := 0) (g := 4)
    (by decide) hW

theorem gmin_witness_d0 :
    FeasibleSeqC (zcellC 0) (targetC 0)
      [0, 2, 2, 3] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d2 {W : List Bool}
    (hW : evens W < 7) :
    ¬ FeasibleWordC (zcellC 2) (targetC 2) W :=
  gmin_lower_bound_of_check (d := 2) (g := 7)
    (by decide) hW

theorem gmin_witness_d2 :
    FeasibleSeqC (zcellC 2) (targetC 2)
      [0, 0, 0, 1, 2, 2, 3] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d4 {W : List Bool}
    (hW : evens W < 5) :
    ¬ FeasibleWordC (zcellC 4) (targetC 4) W :=
  gmin_lower_bound_of_check (d := 4) (g := 5)
    (by decide) hW

theorem gmin_witness_d4 :
    FeasibleSeqC (zcellC 4) (targetC 4)
      [0, 1, 2, 2, 3] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d6 {W : List Bool}
    (hW : evens W < 2) :
    ¬ FeasibleWordC (zcellC 6) (targetC 6) W :=
  gmin_lower_bound_of_check (d := 6) (g := 2)
    (by decide) hW

theorem gmin_witness_d6 :
    FeasibleSeqC (zcellC 6) (targetC 6)
      [0, 2] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d8 {W : List Bool}
    (hW : evens W < 9) :
    ¬ FeasibleWordC (zcellC 8) (targetC 8) W :=
  gmin_lower_bound_of_check (d := 8) (g := 9)
    (by decide) hW

theorem gmin_witness_d8 :
    FeasibleSeqC (zcellC 8) (targetC 8)
      [0, 0, 0, 0, 0, 2, 2, 2, 3] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d10 {W : List Bool}
    (hW : evens W < 4) :
    ¬ FeasibleWordC (zcellC 10) (targetC 10) W :=
  gmin_lower_bound_of_check (d := 10) (g := 4)
    (by decide) hW

theorem gmin_witness_d10 :
    FeasibleSeqC (zcellC 10) (targetC 10)
      [0, 0, 0, 2] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d12 {W : List Bool}
    (hW : evens W < 4) :
    ¬ FeasibleWordC (zcellC 12) (targetC 12) W :=
  gmin_lower_bound_of_check (d := 12) (g := 4)
    (by decide) hW

theorem gmin_witness_d12 :
    FeasibleSeqC (zcellC 12) (targetC 12)
      [0, 1, 1, 2] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d14 {W : List Bool}
    (hW : evens W < 7) :
    ¬ FeasibleWordC (zcellC 14) (targetC 14) W :=
  gmin_lower_bound_of_check (d := 14) (g := 7)
    (by decide) hW

theorem gmin_witness_d14 :
    FeasibleSeqC (zcellC 14) (targetC 14)
      [0, 0, 0, 1, 2, 3, 4] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d16 {W : List Bool}
    (hW : evens W < 5) :
    ¬ FeasibleWordC (zcellC 16) (targetC 16) W :=
  gmin_lower_bound_of_check (d := 16) (g := 5)
    (by decide) hW

theorem gmin_witness_d16 :
    FeasibleSeqC (zcellC 16) (targetC 16)
      [0, 1, 1, 1, 3] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d18 {W : List Bool}
    (hW : evens W < 3) :
    ¬ FeasibleWordC (zcellC 18) (targetC 18) W :=
  gmin_lower_bound_of_check (d := 18) (g := 3)
    (by decide) hW

theorem gmin_witness_d18 :
    FeasibleSeqC (zcellC 18) (targetC 18)
      [0, 3, 4] :=
  feasibleSeqC_of_checkSeq (by decide)

theorem gmin_lower_d20 {W : List Bool}
    (hW : evens W < 4) :
    ¬ FeasibleWordC (zcellC 20) (targetC 20) W :=
  gmin_lower_bound_of_check (d := 20) (g := 4)
    (by decide) hW

theorem gmin_witness_d20 :
    FeasibleSeqC (zcellC 20) (targetC 20)
      [0, 0, 0, 1] :=
  feasibleSeqC_of_checkSeq (by decide)

end CollatzConjecture.F319GminTable
