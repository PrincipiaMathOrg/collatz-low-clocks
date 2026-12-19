import Collatz.Community.Ledger.WalletEightDonorWalk
import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.OriginalMarkedOwner
namespace CollatzConjecture.WalletEightDonorPayment
open WalletEightDonorWalk (Row Valid)
open ThreeHeightSixGateCertificates (value)
open OriginalMarkedOwner (tariff)
private theorem actual {a s : ℕ} (gate : RayPackedStock.Ready a s) (k : ℕ) :
    (a+s*k)%9=1 ∧ tariff (a+s*k)=a+s*k := by
  obtain ⟨fl,row,nr,_⟩ := gate k
  exact ⟨by omega,WalletLastPivotRank.stock_floor row nr fl⟩
def Licensed (a s : ℕ) : Prop := ∀ k, (a+s*k)%9=1 ∧ tariff (a+s*k)=a+s*k
private theorem refine_gate {a s : ℕ} (gate : RayPackedStock.Ready a s) (u n : ℕ) :
    Licensed (a+s*u) (s*n) := by
  intro k
  rw [show a+s*u+s*n*k=a+s*(u+n*k) by ring]
  exact actual gate _
theorem buys {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {r : Row} (ok : Valid r)
    (left : Licensed r.left.constant r.left.slope)
    (right : Licensed r.right.constant r.right.slope) (k : ℕ)
    (budget : value r.own k ≤ tariff (value r.own k))
    (below : TriplingAgreementBelowWith tariff P (value r.own k)) :
    ThreeLowPairRank.Q P (value r.own k) := by
  obtain ⟨lp,rp,lc,rc⟩ := WalletEightDonorWalk.prices ok k
  obtain ⟨lr,lx⟩ := left k
  obtain ⟨rr,rx⟩ := right k
  apply WalletEightDonorWalk.wallet inv ok k
  · exact below _ lp lr (lx.trans_lt (lc.trans_le budget))
  · exact below _ rp rr (rx.trans_lt (rc.trans_le budget))

theorem left_row18605458030989 : Licensed 1543437862225936233778 15128635983451046019072 := by
  have gate : RayPackedStock.Ready 10430198444569906 115422332637413376 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 18192980 201326592 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 13372 131072

theorem right_row18605458030989 : Licensed 1626008612056953398578 15937986879685052596224 := by
  have gate : RayPackedStock.Ready 10988192600040754 121597189939003392 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 18192980 201326592 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 13372 131072
theorem paid_row18605458030989 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=6343360874098968770866+62177039921456256909312*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row18605458030989 left_row18605458030989 right_row18605458030989 k cost below
#print axioms paid_row18605458030989

theorem left_row87235835395872 : Licensed 11629195184526633579826 15128635983451046019072 := by
  have gate : RayPackedStock.Ready 48904309323707698 115422332637413376 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 85301844 201326592 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 100753 131072

theorem right_row87235835395872 : Licensed 12251333198513655129394 15937986879685052596224 := by
  have gate : RayPackedStock.Ready 51520589246375218 121597189939003392 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 85301844 201326592 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 100753 131072
theorem paid_row87235835395872 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=47794720821736473377074+62177039921456256909312*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row87235835395872 left_row87235835395872 right_row87235835395872 k cost below
#print axioms paid_row87235835395872

theorem left_row155866212760755 : Licensed 6586316523376284906802 15128635983451046019072 := by
  have gate : RayPackedStock.Ready 87378420202845490 115422332637413376 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 152410708 201326592 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 57062 131072

theorem right_row155866212760755 : Licensed 6938670905285304263986 15937986879685052596224 := by
  have gate : RayPackedStock.Ready 92052985892709682 121597189939003392 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 152410708 201326592 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 57062 131072
theorem paid_row155866212760755 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=27069040847917721073970+62177039921456256909312*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row155866212760755 left_row155866212760755 right_row155866212760755 k cost below
#print axioms paid_row155866212760755

theorem left_row26990214881169 : Licensed 898477698616672236850 945539748965690376192 := by
  have gate : RayPackedStock.Ready 30261367046518066 230844665274826752 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 52783700 402653184 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 3892 4096

theorem right_row26990214881169 : Licensed 946544406773119722802 996124179980315787264 := by
  have gate : RayPackedStock.Ready 31880287917319474 243194379878006784 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 52783700 402653184 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 3892 4096
theorem paid_row26990214881169 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=1846322556657995699506+1943032497545508028416*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row26990214881169 left_row26990214881169 right_row26990214881169 k cost below
#print axioms paid_row26990214881169

theorem left_row95620592246052 : Licensed 268117865972878652722 945539748965690376192 := by
  have gate : RayPackedStock.Ready 107209588804793650 230844665274826752 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 187001428 402653184 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 1161 4096

theorem right_row95620592246052 : Licensed 282461620119575864626 996124179980315787264 := by
  have gate : RayPackedStock.Ready 112945081209988402 243194379878006784 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 187001428 402653184 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 1161 4096
theorem paid_row95620592246052 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=550967558294323680562+1943032497545508028416*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row95620592246052 left_row95620592246052 right_row95620592246052 k cost below
#print axioms paid_row95620592246052

theorem left_row164250969610935 : Licensed 583297782294775444786 945539748965690376192 := by
  have gate : RayPackedStock.Ready 184157810563069234 230844665274826752 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 321219156 402653184 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 2526 4096

theorem right_row164250969610935 : Licensed 614503013446347793714 996124179980315787264 := by
  have gate : RayPackedStock.Ready 194009874502657330 243194379878006784 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 321219156 402653184 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 2526 4096
theorem paid_row164250969610935 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=1198645057476159690034+1943032497545508028416*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row164250969610935 left_row164250969610935 right_row164250969610935 k cost below
#print axioms paid_row164250969610935

theorem left_row33683651469323 : Licensed 3833431688908975486258 5042878661150348673024 := by
  have gate : RayPackedStock.Ready 25177355202442546 153896443516551168 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 43915860 268435456 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 24909 32768

theorem right_row33683651469323 : Licensed 4038512396546081170738 5312662293228350865408 := by
  have gate : RayPackedStock.Ready 26524291900515634 162129586585337856 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 43915860 268435456 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 24909 32768
theorem paid_row33683651469323 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=11816238857465275234354+15544259980364064227328*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row33683651469323 left_row33683651469323 right_row33683651469323 k cost below
#print axioms paid_row33683651469323

theorem left_row202320091148631 : Licensed 28071937130509836596530 80686058578405578768384 := by
  have gate : RayPackedStock.Ready 302454429804246322 307792887033102336 := RayPackedStock.called .of729_13 .of2187_492 8 15 (by decide +kernel) (by decide +kernel) 527559252 536870912 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 91203 262144

theorem right_row202320091148631 : Licensed 29573728005804601517362 85002596691653613846528 := by
  have gate : RayPackedStock.Ready 318635119464555826 324259173170675712 := RayPackedStock.called .of729_13 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 527559252 536870912 _ _ (by decide +kernel) (by decide +kernel)
  exact refine_gate gate 91203 262144
theorem paid_row202320091148631 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) {j : ℕ} (gd : Row314CommonRank.Guard j) (loc : Row314CommonRank.parent j=43264722218156746857010+124354079842912513818624*k) (below : TriplingAgreementBelowWith tariff P (Row314CommonRank.parent j)) : ThreeLowPairRank.Q P (Row314CommonRank.parent j) := by
  have cost := OriginalMarkedOwner.physical gd
  rw [loc] at cost below ⊢
  exact buys inv WalletEightDonorWalk.valid_row202320091148631 left_row202320091148631 right_row202320091148631 k cost below
#print axioms paid_row202320091148631
end CollatzConjecture.WalletEightDonorPayment
