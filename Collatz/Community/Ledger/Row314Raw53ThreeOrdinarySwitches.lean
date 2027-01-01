import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314Raw53OrdinaryBuyerCharts

namespace CollatzConjecture.Row314Raw53ThreeOrdinarySwitches
open Function
open Row314DirectAffineCoupons (Form val cut upper val_cut)
open Row314RegisteredCarryCharts (source buyer)
open Row314Raw53Original6696 (Guard guards same_buyer signedBuyer)
open Row314Raw53NativePhases (raw)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

def sourceTest (r m h C D : ℕ) : Bool :=
  let a := cut source r m
  let b := upper a
  decide (Row314AffineWordReplay.run h a.1 a.2 = some (C,D) ∧
    Row314AffineWordReplay.run h b.1 b.2 = some (C,D))

/-- A meeting of the actual possible raw issuer pays via the original Merged disjunct. -/
theorem original_of_source {r m h C D : ℕ} (ok : sourceTest r m h C D = true) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+m*k))) :
    ThreeLowPairRank.Q P (buyer (r+m*k)) := by
  let a := cut source r m
  have good := of_decide_eq_true ok
  have l := Row314AffineWordReplay.sound h a.1 a.2 C D good.1 k
  have u := Row314AffineWordReplay.sound h (upper a).1 (upper a).2 C D good.2 k
  have pos : 0<a.1 := by dsimp [a,cut,source,val];omega
  have right : val (upper a) k = 9*val a k-1 := by
    dsimp [val,upper]
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  have hit : OriginalPaidRayResidual.Merged (val source (r+m*k)) := by
    rw [← val_cut]
    unfold OriginalPaidRayResidual.Merged
    refine ⟨h,?_⟩
    change (shortcutStep^[h]) (val a k) = (shortcutStep^[h]) (9*val a k-1)
    rw [←right]
    exact l.trans u.symm
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(r+m*k)) _ inv prior
  intro f t ha ht
  have eq : t=r+m*k := by omega
  subst t
  exact Or.inl (Or.inl (ha.symm ▸ hit))

private abbrev gate13 : Guard := guards[0]'(by decide +kernel)

theorem original13 (i : ℕ) (cofactor : i%2097152=119164)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer gate13 i)) :
    ThreeLowPairRank.Q P (signedBuyer gate13 i) := by
  have present : gate13∈guards := List.getElem_mem (by decide +kernel)
  rw [same_buyer _ present] at prior ⊢
  change Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1+2*i)) at prior
  change ThreeLowPairRank.Q P (buyer (1+2*i))
  by_cases bit : i%4194304=119164
  · have position : 1+2*i=238329+8388608*(i/4194304) := by omega
    rw [position] at prior ⊢
    exact original_of_source (h:=47) (C:=649954007885) (D:=22876792454961) (by decide +kernel) _ inv prior
  · have position : 1+2*i=4432633+8388608*(i/4194304) := by omega
    rw [position]
    exact Row314Raw53OrdinaryBuyerCharts.original (h:=43) (by decide +kernel) _ inv

#print axioms original13

private abbrev gate14 : Guard := guards[1]'(by decide +kernel)

theorem original14 (i : ℕ) (cofactor : i%1048576=245575)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer gate14 i)) :
    ThreeLowPairRank.Q P (signedBuyer gate14 i) := by
  have present : gate14∈guards := List.getElem_mem (by decide +kernel)
  rw [same_buyer _ present] at prior ⊢
  change Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (2+4*i)) at prior
  change ThreeLowPairRank.Q P (buyer (2+4*i))
  by_cases bit : i%2097152=1294151
  · have position : 2+4*i=5176606+8388608*(i/2097152) := by omega
    rw [position] at prior ⊢
    exact original_of_source (h:=47) (C:=381165978898469) (D:=617673396283947) (by decide +kernel) _ inv prior
  · have position : 2+4*i=982302+8388608*(i/2097152) := by omega
    rw [position]
    exact Row314Raw53OrdinaryBuyerCharts.original (h:=43) (by decide +kernel) _ inv

#print axioms original14

private abbrev gate15 : Guard := guards[2]'(by decide +kernel)

theorem original15 (i : ℕ) (cofactor : i%2097152=1594621)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer gate15 i)) :
    ThreeLowPairRank.Q P (signedBuyer gate15 i) := by
  have present : gate15∈guards := List.getElem_mem (by decide +kernel)
  rw [same_buyer _ present] at prior ⊢
  change Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (4+8*i)) at prior
  change ThreeLowPairRank.Q P (buyer (4+8*i))
  by_cases bit : i%4194304=1594621
  · have position : 4+8*i=12756972+33554432*(i/4194304) := by omega
    rw [position] at prior ⊢
    exact original_of_source (h:=49) (C:=234831642872420) (D:=617673396283947) (by decide +kernel) _ inv prior
  · have position : 4+8*i=29534188+33554432*(i/4194304) := by omega
    rw [position]
    exact Row314Raw53OrdinaryBuyerCharts.original (h:=45) (by decide +kernel) _ inv

#print axioms original15
#print axioms original_of_source
end CollatzConjecture.Row314Raw53ThreeOrdinarySwitches
