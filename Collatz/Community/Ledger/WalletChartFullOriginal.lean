import Collatz.Community.Ledger.WalletChartAllMembers
import Collatz.Community.Ledger.WalletChartOriginalEvery
namespace CollatzConjecture.WalletChartFullOriginal
open WalletChartNaturalPrice (Match W)
open WalletChartAllMembers (Funded)
open WalletCriticalSampleCheck (Row axis)
open WalletCriticalBookPrices (idx)
open WalletCriticalBookTransfer (Licensed)
open WalletLadderWords (C)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
open WalletChartFaultTables (Mem)
def Guard (x:ℕ):Prop:=∃z b R j h k n g, x=axis z R ∧ Licensed z R ∧ Match z b R j h k n ∧
  Funded z b j h k g ∧ ∀d, Mem z g d→2^g*C n.toNat≠W*axis z R+d
theorem full {z b R j h k n g} (pair:Match z b R j h k n) (fit:Funded z b j h k g)
    (lic:Licensed z R) (away:∀d, Mem z g d→2^g*C n.toNat≠W*axis z R+d):
    2^g*old (C n.toNat)<old (axis z R) ∧ PaidCrossed old (idx z R):=by
  obtain ⟨u,eq,raw,l,h⟩:=WalletChartAllMembers.buy pair fit away
  subst n
  exact WalletChartOriginalEvery.original raw lic l h
theorem row29 {b R j h k n g} (p:Match .r29 b R j h k n) (fit:Funded .r29 b j h k g):
    2^g*old (C n.toNat)<old (axis .r29 R) ∧ PaidCrossed old (idx .r29 R):=
  full p fit (fun bad=>nomatch bad) (fun d h=>(WalletChartFaultTables.no29 _ d h).elim)
theorem row40 {b R j h k n g} (p:Match .r40 b R j h k n) (fit:Funded .r40 b j h k g) (big:6≤g):
    2^g*old (C n.toNat)<old (axis .r40 R) ∧ PaidCrossed old (idx .r40 R):=
  full p fit (fun bad=>nomatch bad) (fun _ h=>((Nat.not_lt.mpr big) ((WalletChartFaultTables.digits h).2 rfl)).elim)
theorem pay {P:ℕ→Prop} (inv:∀v,P v↔P (shortcutStep v)) {x} (hit:Guard x):
    Row314CommonRank.Below old P x→ThreeLowPairRank.Q P x:=by
  obtain ⟨z,b,R,j,h,k,n,g,rfl,lic,pair,fit,away⟩:=hit
  rw [WalletCriticalBookPrices.index_eq]
  exact Row314PaidCrossed.pay inv (full pair fit lic away).2
#print axioms full
#print axioms row29
#print axioms row40
#print axioms pay
end CollatzConjecture.WalletChartFullOriginal
