import Collatz.Community.Ledger.WalletCappedBlocks
namespace CollatzConjecture.WalletPhysicalBlock838
open Row314CommonRank (parent Paid)
open WalletDenseTritUpper (C)
open WalletGateSheet (Good)
local notation "T" => shortcutStep
def D:ℕ:=2^15*3^217
def n0:ℕ:=0x1d737d5ca1cc90a6a99e3468788805f0672bf51cd5613cb7cf468b2d6a04dffb747f0bac0ad2da9c3bcca0c79505f0468118d69b4fb0864f889aeea6d954ceedb5d22471cd7cd86f508dc58723d4df44c254ce81ca1eb2f45821709011cb33d04fa56068c6c2f
def v:ℕ:=2^818
def first:ℕ:=5049+D*n0
def stride:ℕ:=D*v
def Check (i:ℕ) := Good (parent (first+i)) (288*stride) 329 838 0 n0 v
instance (i:ℕ) : Decidable (Check i):=by unfold Check;infer_instance
theorem from_check {i:ℕ} (ok:Check i) (t:ℕ) (fee:ℕ→ℕ)
    (ceil:∀ n,fee (C n)≤2^329*C n) (floor:∀ x,parent x≤fee (parent x)):
    WalletCappedBlocks.Ticket fee 0 (first+stride*t+i) (n0+v*t) 838 838 :=by
  obtain ⟨cut,lo,hi⟩:=WalletGateSheet.sound ok t
  have shape:parent (first+i)+288*stride*t=parent (first+stride*t+i):=by unfold parent;ring
  rw [shape] at cut lo hi
  exact ⟨by simpa using ((ceil _).trans_lt cut).trans_le (floor _),lo,hi⟩
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem row0 : Check 0 :=by decide +kernel
#print axioms row0
end CollatzConjecture.WalletPhysicalBlock838
