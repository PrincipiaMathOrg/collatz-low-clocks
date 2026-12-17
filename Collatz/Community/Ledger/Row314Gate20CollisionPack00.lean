import Collatz.Community.Ledger.Row314Gate20CollisionPack00Group0
import Collatz.Community.Ledger.Row314Gate20CollisionPack00Group1
import Collatz.Community.Ledger.Row314Gate20CollisionPack00Group2
import Collatz.Community.Ledger.Row314Gate20CollisionPack00Group3

namespace CollatzConjecture.Row314Gate20CollisionPack00

open Row314Gate20Coverage (On branch)
open Row314Gate20Shards

theorem parent_coverage : On 10 23 :=
  (branch (branch (branch (branch shard0 shard1) (branch shard2 shard3)) (branch (branch shard4 shard5) shard6)) (branch (branch (branch (branch shard7 (branch shard8 shard9)) shard10) (branch shard11 (branch shard12 shard13))) (branch (branch shard14 shard15) (branch (branch (branch shard16 shard17) shard18) shard19))))

end CollatzConjecture.Row314Gate20CollisionPack00
