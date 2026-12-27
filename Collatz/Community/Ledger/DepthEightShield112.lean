import Collatz.Community.Ledger.DepthEightPowerMerged
import Collatz.Community.Ledger.Row314CircuitFrontier
namespace CollatzConjecture.DepthEightShield112
open Function
open DepthEightPowerContacts (b)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

/-- Any equal-clock merger pays at every rank and kills the Buyer Guard,
hence these parents are never requested by CircuitFrontier.HeightOne. -/
theorem paid_of_merged {q i : ℕ}
    (m : shortcutStep^[112+i] (b q)=shortcutStep^[112+i] (9*b q-1)) (W : ℕ → ℕ) :
    Row314CommonRank.Paid W (DepthEightPowerCallback.h q) := by
  left
  have e : 82+288*DepthEightPowerCallback.h q=b q :=
    (DepthEightPowerCallback.demand q).1
  refine ⟨112+i,?_⟩
  show shortcutStep^[112+i] (82+288*DepthEightPowerCallback.h q)=
    shortcutStep^[112+i] (9*(82+288*DepthEightPowerCallback.h q)-1)
  rw [e]; exact m

theorem not_guard_of_merged {q i L : ℕ}
    (m : shortcutStep^[112+i] (b q)=shortcutStep^[112+i] (9*b q-1)) :
    ¬Row314BuyerTransfers.Guard L (DepthEightPowerCallback.h q) :=
  fun g => g.2.2.2.1 (paid_of_merged m _)

/-- The 132 landed i=0 classes are never HeightOne requests. -/
theorem not_guard_start {q0 : ℕ} (hit : q0 ∈ DepthEightPowerMerged.start)
    (n L : ℕ) :
    ¬Row314BuyerTransfers.Guard L (DepthEightPowerCallback.h (q0+4096*n)) :=
  fun g => g.2.2.2.1 (DepthEightPowerMerged.paid hit n _)

/-- q = 68, 82 mod 256 merge already at clock 108, hence at 112. -/
theorem merged108_68 (n : ℕ) :
    shortcutStep^[108] (b (68+256*n))=shortcutStep^[108] (9*b (68+256*n)-1) := by
  have t : pair 108 108 (b 68) (9*b 68-1)
      (102679698618486581521232959635456*256)
      (9*(102679698618486581521232959635456*256)) := by decide +kernel
  have e1 : b (68+256*n)=b 68+102679698618486581521232959635456*256*n := by
    unfold b; ring
  have e2 : 9*b (68+256*n)-1=(9*b 68-1)+9*(102679698618486581521232959635456*256)*n := by
    unfold b; omega
  rw [e2,e1]; exact lift t n

theorem merged108_82 (n : ℕ) :
    shortcutStep^[108] (b (82+256*n))=shortcutStep^[108] (9*b (82+256*n)-1) := by
  have t : pair 108 108 (b 82) (9*b 82-1)
      (102679698618486581521232959635456*256)
      (9*(102679698618486581521232959635456*256)) := by decide +kernel
  have e1 : b (82+256*n)=b 82+102679698618486581521232959635456*256*n := by
    unfold b; ring
  have e2 : 9*b (82+256*n)-1=(9*b 82-1)+9*(102679698618486581521232959635456*256)*n := by
    unfold b; omega
  rw [e2,e1]; exact lift t n

/-- The 132 i=1 classes q mod 8192 (v2 (N q) = 55) merging at clock 113. -/
def start1 : List ℕ := [51,203,267,307,331,383,503,511,563,587,595,715,759,767,843,895,1075,1087,1227,1279,1331,1355,1407,1535,1611,1739,1783,1791,1899,1919,2083,2251,2315,2323,2355,2431,2455,2551,2559,2611,2623,2635,2739,2763,2807,2827,2891,2923,2935,2943,3063,3135,3275,3327,3379,3455,3583,3659,3679,3763,3787,3831,3959,3967,4147,4299,4363,4403,4427,4479,4599,4607,4659,4663,4683,4811,4851,4855,4939,4991,5131,5183,5323,5375,5395,5427,5503,5631,5707,5835,5879,5887,5899,5975,5995,6015,6135,6347,6411,6419,6451,6471,6527,6551,6647,6655,6707,6719,6731,6751,6859,6903,6923,6987,7031,7039,7159,7231,7371,7423,7475,7487,7551,7575,7679,7743,7755,7775,7859,7883,7927,8063]

theorem table1 : ∀ q0 ∈ start1, pair 113 113 (b q0) (9*b q0-1)
    (102679698618486581521232959635456*8192)
    (9*(102679698618486581521232959635456*8192)) := by decide +kernel

theorem merged1 {q0 : ℕ} (hit : q0 ∈ start1) (n : ℕ) :
    shortcutStep^[113] (b (q0+8192*n))=shortcutStep^[113] (9*b (q0+8192*n)-1) := by
  have e1 : b (q0+8192*n)=b q0+102679698618486581521232959635456*8192*n := by
    unfold b; ring
  have e2 : 9*b (q0+8192*n)-1=(9*b q0-1)+9*(102679698618486581521232959635456*8192)*n := by
    unfold b; omega
  rw [e2,e1]; exact lift (table1 q0 hit) n

theorem paid1 {q0 : ℕ} (hit : q0 ∈ start1) (n : ℕ) (W : ℕ → ℕ) :
    Row314CommonRank.Paid W (DepthEightPowerCallback.h (q0+8192*n)) :=
  paid_of_merged (i:=1) (merged1 hit n) W

theorem not_guard1 {q0 : ℕ} (hit : q0 ∈ start1) (n L : ℕ) :
    ¬Row314BuyerTransfers.Guard L (DepthEightPowerCallback.h (q0+8192*n)) :=
  fun g => g.2.2.2.1 (paid1 hit n _)

#print axioms paid_of_merged
#print axioms not_guard_start
#print axioms merged108_68
#print axioms paid1
#print axioms not_guard1
end CollatzConjecture.DepthEightShield112
