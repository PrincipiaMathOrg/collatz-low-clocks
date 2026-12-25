import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314Exact62Wallet00
import Collatz.Community.Ledger.Row314Exact62Wallet11
import Collatz.Community.Ledger.Row314Shared54Carry000

namespace CollatzConjecture.Row314FourPricedReturns
open Row314DirectAffineCoupons (Form val cut valid grant)
open Row314Raw53Original6696 (Guard guards signedBuyer)
open Row314RegisteredCarryCharts (source buyer)
set_option exponentiation.threshold 4096

def pair (g : Guard) : Form := cut source g.nativeRow.2.1 g.nativeRow.2.2

/-- Each simultaneous physical comparison spends the price of this guard's own source. -/
theorem purchase {g : Guard} (member : g ∈ guards) (r m : ℕ) (d : Form)
    (hs hd fee : ℕ) (rev : Bool)
    (price : ∀ k, Row314DirectAffineCoupons.stock (val d k) ≤ fee*val d k)
    (checked : valid (cut (pair g) r m) d hs hd fee rev=true)
    (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g (r+m*k))) :
    ThreeLowPairRank.Q P (signedBuyer g (r+m*k)) := by
  rw [Row314Raw53Original6696.same_buyer g member] at prior ⊢
  have paid := grant price checked k
  rw [Row314DirectAffineCoupons.val_cut,pair,Row314DirectAffineCoupons.val_cut] at paid
  let s := Row314Raw53NativePhases.raw g.nativeRow (r+m*k)
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*s) _ inv prior
  intro h t addr phase
  have eqn : t=s := by omega
  subst t
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr (Row314RunOneSourceOriginalClient.selected_stock _) paid


private abbrev g29 := guards[16]'(by decide +kernel)
private def donor29 := cut (11078111026,14495514624) 340506532704 847288609443
theorem check29 : valid (cut (pair g29) 13484783 33554432) donor29 54 17 1 false=true := by decide +kernel

theorem original29 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer g29 (13484783+33554432*k))) : ThreeLowPairRank.Q P (signedBuyer g29 (13484783+33554432*k)) := by
  apply purchase (List.getElem_mem _) _ _ donor29 54 17 1 false _ check29 k inv prior
  intro t
  rw [donor29,Row314DirectAffineCoupons.val_cut]
  simpa only [val,Nat.one_mul, show (2:ℕ)^30=1073741824 by decide +kernel] using (Row314Exact62Coupons.wallet20 (340506532704+847288609443*t)).le
#print axioms check29
#print axioms original29

private abbrev g39 := guards[26]'(by decide +kernel)
private def donor39 := cut (24487570,21233664) 3990408613146945 5559060566555523
theorem check39 : valid (cut (pair g39) 48172130 67108864) donor39 67 8 1073741824 false=true := by decide +kernel

theorem original39 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer g39 (48172130+67108864*k))) : ThreeLowPairRank.Q P (signedBuyer g39 (48172130+67108864*k)) := by
  apply purchase (List.getElem_mem _) _ _ donor39 67 8 1073741824 false _ check39 k inv prior
  intro t
  rw [donor39,Row314DirectAffineCoupons.val_cut]
  simpa only [val,Nat.one_mul, show (2:ℕ)^30=1073741824 by decide +kernel] using (Row314Shared54Coupons.carry3 (3990408613146945+5559060566555523*t)).le
#print axioms check39
#print axioms original39

private abbrev g40 := guards[27]'(by decide +kernel)
private def donor40 := cut (437068594,1019215872) 1954679902799827 5559060566555523
theorem check40 : valid (cut (pair g40) 6040794955 17179869184) donor40 68 4 1 false=true := by decide +kernel

theorem original40 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer g40 (6040794955+17179869184*k))) : ThreeLowPairRank.Q P (signedBuyer g40 (6040794955+17179869184*k)) := by
  apply purchase (List.getElem_mem _) _ _ donor40 68 4 1 false _ check40 k inv prior
  intro t
  rw [donor40,Row314DirectAffineCoupons.val_cut]
  simpa only [val,Nat.one_mul, show (2:ℕ)^30=1073741824 by decide +kernel] using (Row314Exact62Coupons.wallet275 (1954679902799827+5559060566555523*t)).le
#print axioms check40
#print axioms original40

private abbrev g41 := guards[28]'(by decide +kernel)
private def donor41 := cut (24487570,21233664) 8836170457042431 16677181699666569
theorem check41 : valid (cut (pair g41) 35556688 67108864) donor41 69 8 1073741824 false=true := by decide +kernel

theorem original41 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer g41 (35556688+67108864*k))) : ThreeLowPairRank.Q P (signedBuyer g41 (35556688+67108864*k)) := by
  apply purchase (List.getElem_mem _) _ _ donor41 69 8 1073741824 false _ check41 k inv prior
  intro t
  rw [donor41,Row314DirectAffineCoupons.val_cut]
  simpa only [val,Nat.one_mul, show (2:ℕ)^30=1073741824 by decide +kernel] using (Row314Shared54Coupons.carry3 (8836170457042431+16677181699666569*t)).le
#print axioms check41
#print axioms original41
end CollatzConjecture.Row314FourPricedReturns
