import Collatz.Community.Ledger.Row314B02OddCover
import Collatz.Community.Ledger.Row314B02HeightSeam
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Exact30ComplementWallet022
import Collatz.Community.Ledger.Row314Exact30ComplementWallet038
import Collatz.Community.Ledger.Row314Exact30ComplementWallet051
import Collatz.Community.Ledger.Row314Exact30ComplementWallet171
import Collatz.Community.Ledger.Row314Exact30ComplementWallet217
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314B02OddOriginal
open Row314B02HeightSeam (seam retained)
open Row314B02OddCover
open Row314B02OddPaths
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false

theorem registry : Book := by
  intro s
  cases s with
  | w0 => exact Row314Shared54Coupons.wallet24
  | w9 => exact Row314Shared54Coupons.wallet7
  | w14 => exact Row314Shared54Coupons.wallet12
  | w18 => exact Row314Shared54Coupons.wallet31
  | w20 => exact Row314Shared54Coupons.wallet0
  | w22 => exact Row314Shared54Coupons.wallet28
  | w27 => exact Row314Shared54Coupons.wallet22
  | w32 => exact Row314Shared54Coupons.wallet3
  | w34 => exact Row314Shared54Coupons.wallet10
  | w48 => exact Row314Shared54Coupons.wallet35
  | w54 => exact Row314Shared54Coupons.wallet33
  | w57 => exact Row314Shared54Coupons.wallet73
  | w71 => exact Row314Shared54Coupons.wallet18
  | w82 => exact Row314Shared54Coupons.wallet49
  | w83 => exact Row314Shared54Coupons.wallet36
  | w86 => exact Row314Shared54Coupons.wallet13
  | w87 => exact Row314Shared54Coupons.wallet44
  | w91 => exact Row314Shared54Coupons.wallet93
  | w92 => exact Row314Shared54Coupons.wallet9
  | w94 => exact Row314Shared54Coupons.wallet47
  | w120 => exact Row314Shared54Coupons.wallet158
  | w123 => exact Row314Shared54Coupons.wallet30
  | w174 => exact Row314Shared54Coupons.wallet401
  | w219 => exact Row314Shared54Coupons.wallet74
  | w228 => exact Row314Shared54Coupons.wallet92
  | w244 => exact Row314Shared54Coupons.wallet225
  | w398 => exact Row314Shared54Coupons.wallet242
  | w458 => exact Row314Shared54Coupons.wallet542
  | w463 => exact Row314Shared54Coupons.wallet222
  | w487 => exact Row314Shared54Coupons.wallet274
  | w499 => exact Row314Shared54Coupons.wallet331
  | w582 => exact Row314Shared54Coupons.wallet536
  | w991 => exact Row314Shared54Coupons.wallet227
  | w1236 => exact Row314Common13OriginalPriceFloor0.wallet44
  | w1344 => exact Row314Shared54Coupons.wallet152
  | w1516 => exact Row314Common34Coupons.wallet325
  | w2869 => exact Row314Common34Coupons.wallet435
  | w3995 => exact Row314Common34Coupons.wallet1363
  | w4677 => exact Row314Exact30ComplementWallets.ray1243
  | w4777 => exact Row314Exact30ComplementWallets.ray4104
  | w5792 => exact Row314Exact30ComplementWallets.ray920
  | w7257 => exact Row314Common34Coupons.wallet843
  | w7596 => exact Row314Exact30ComplementWallets.ray542
  | w11083 => exact Row314Exact30ComplementWallets.ray5214

theorem original (u : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (ret : ¬Discounted (seam (1+2*u))) (below : Below old P (seam (1+2*u))) :
    Q P (seam (1+2*u)) := by
  have hb : value buyer u=seam (1+2*u) := by unfold value buyer seam; omega
  have room : Room P buyer u := by
    constructor
    · rw [hb,retained _ ret]
      exact Nat.mul_assoc _ _ _
    · rw [hb]
      exact below
  have h := all_funded inv registry u room
  rw [upper_value buyer (by decide +kernel),hb] at h
  exact h

#print axioms registry
#print axioms original
end CollatzConjecture.Row314B02OddOriginal
