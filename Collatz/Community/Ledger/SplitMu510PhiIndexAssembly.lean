import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiIndexShard0
import Collatz.Community.Ledger.SplitMu510PhiIndexShard1
import Collatz.Community.Ledger.SplitMu510PhiIndexShard2
import Collatz.Community.Ledger.SplitMu510PhiIndexShard3
import Collatz.Community.Ledger.SplitMu510PhiIndexShard4
import Collatz.Community.Ledger.SplitMu510PhiIndexShard5
import Collatz.Community.Ledger.SplitMu510PhiIndexShard6
import Collatz.Community.Ledger.SplitMu510PhiIndexShard7
import Collatz.Community.Ledger.SplitMu510PhiIndexShard8
import Collatz.Community.Ledger.SplitMu510PhiIndexShard9
import Collatz.Community.Ledger.SplitMu510PhiIndexShard10
import Collatz.Community.Ledger.SplitMu510PhiIndexShard11
import Collatz.Community.Ledger.SplitMu510PhiIndexShard12
import Collatz.Community.Ledger.SplitMu510PhiIndexShard13
import Collatz.Community.Ledger.SplitMu510PhiIndexShard14
import Collatz.Community.Ledger.SplitMu510PhiIndexShard15

/-! [lean-i] SplitMu510PhiIndexAssembly (lean-7c980f596866 assembly,
route-critical step (1) of lean-647421c29819). Sums the 16 RLE index
shards: total bins 66827, plateau bins (index 943, grid 740,
Phi 3.70) 36786. Coverage/per-return/Gamma/persistence NOT
established by this assembly. -/

namespace CollatzConjecture.SplitMu510PhiIndexAssembly

theorem phiIndex_total : (CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14.map Prod.snd).sum + (CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15.map Prod.snd).sum = 66827 := by
  rw [CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0_total, CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1_total, CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2_total, CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3_total, CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4_total, CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5_total, CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6_total, CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7_total, CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8_total, CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9_total, CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10_total, CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11_total, CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12_total, CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13_total, CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14_total, CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15_total]

theorem phiIndex_plateau : ((CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14.filter (fun p => p.1 = 943)).map Prod.snd).sum + ((CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15.filter (fun p => p.1 = 943)).map Prod.snd).sum = 36786 := by
  rw [CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0_plateau, CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1_plateau, CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2_plateau, CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3_plateau, CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4_plateau, CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5_plateau, CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6_plateau, CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7_plateau, CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8_plateau, CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9_plateau, CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10_plateau, CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11_plateau, CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12_plateau, CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13_plateau, CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14_plateau, CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15_plateau]

end CollatzConjecture.SplitMu510PhiIndexAssembly
