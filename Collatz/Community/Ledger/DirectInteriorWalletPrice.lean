import Collatz.Community.Ledger.DirectInteriorWalletTable
import Collatz.Community.Ledger.FifthBatchPhysical
import Collatz.Community.Ledger.Row314BatchCrossedShield
import Collatz.Community.Ledger.Row314BatchShieldGeometry
namespace CollatzConjecture.DirectInteriorWalletPrice
open DirectInteriorWalletTable (b e entry)
open FifthBatchPhysical (stock cost)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314CommonRank (parent)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

abbrev Mark (extra : ℕ → Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra

theorem floor_stock {c : ℕ} (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c)
    (floor : Row314StratifiedPrice.Floor LowDonors c) : stock c=c := by
  have keep : Keep c := (Row314TwoFamilyIndependentFootprints.protected_five_iff c).mpr (.inl floor)
  have unit : fee c=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade five nr keep floor
  have eq : c=2098+2304*(c/2304) := by omega
  have live : ThreeRow224Price.Live c := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ c=c
  rw [ThreeRow314Price.at_open314 live (by omega),unit,Nat.one_mul]

theorem prices (i : Fin 26) (u : ℕ) : stock (b i u)=2^30*b i u ∧ stock (e i u)=e i u := by
  obtain ⟨bp,ep,nr,_⟩ := DirectInteriorWalletTable.treasury i u
  constructor
  · exact shield_stock bp (Row314CarrySixShield.direct (DirectInteriorWalletTable.original_source i u))
  · exact floor_stock ep nr (.inl (.inr (.inl (DirectInteriorWalletTable.interior i u))))

theorem unmarked_chart {extra : ℕ → Prop} {c m r : ℕ}
    (reg : (m,r)∈Row314BatchShieldGeometry.charts) (addr : c%m=r) : ¬Mark extra c := by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact Row314BatchShieldGeometry.terminals Row314BatchShieldGeometry.safe used reg addr

theorem wallet {extra : ℕ → Prop} (i : Fin 26) (u : ℕ) (clear : ¬Mark extra (b i u)) :
    cost extra (e i u)<cost extra (b i u) := by
  classical
  have kp : 0<Row314CostedPointed.K := Nat.succ_pos _
  have sz := (DirectInteriorWalletTable.treasury i u).2.2.2
  have base := prices i u
  have caller : cost extra (b i u)=Row314CostedPointed.K*(2^30*b i u) :=
    (Row314CostlyTerminalLift.at_retained clear).trans (congrArg (Row314CostedPointed.K*·) base.1)
  rw [caller]
  by_cases m : Mark extra (e i u)
  · rw [show cost extra (e i u)=e i u from Row314CostlyTerminalLift.at_discount m]
    exact sz.trans_le (Nat.le_mul_of_pos_left _ kp)
  have eq : cost extra (e i u)=Row314CostedPointed.K*e i u :=
    (Row314CostlyTerminalLift.at_retained m).trans (congrArg (Row314CostedPointed.K*·) base.2)
  rw [eq]
  exact Nat.mul_lt_mul_of_pos_left sz kp

theorem paid {extra : ℕ → Prop} (i : Fin 26) (u : ℕ) (clear : ¬Mark extra (b i u)) :
    Row314PaidCrossed.PaidCrossed (cost extra) ((b i u-82)/288) := by
  have one := (DirectInteriorWalletTable.treasury i u).1
  have src : parent ((b i u-82)/288)=b i u := by unfold parent; omega
  obtain ⟨pos,unit,arms⟩ := DirectRayWalletContact.witnesses (DirectInteriorWalletTable.valid i) u
  have cheaper := wallet i u clear
  cases sw : (entry i).crossed <;> simp only [sw,Bool.false_eq_true,ite_false,ite_true] at arms
  · left
    right;right;left
    rw [src]
    exact ⟨e i u,pos,unit,cheaper,arms⟩
  · right
    unfold Row314PaidCrossed.Crossed
    rw [src]
    exact ⟨e i u,pos,unit,cheaper,arms.2,arms.1⟩

def listed : Fin 26 → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => true
  | 4 => true
  | 5 => true
  | 6 => true
  | 7 => true
  | 8 => true
  | 9 => true
  | 10 => true
  | 11 => true
  | 12 => true
  | 13 => true
  | 14 => true
  | 15 => true
  | 16 => true
  | 17 => true
  | 18 => true
  | 19 => true
  | 20 => false
  | 21 => false
  | 22 => true
  | 23 => true
  | 24 => false
  | _ => true

theorem clear {extra : ℕ → Prop} (i : Fin 26) (u : ℕ) (list : listed i=true) : ¬Mark extra (b i u) := by
  fin_cases i
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (666255362194+25048249270272*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (23549841115282+25048249270272*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (14272711755922+75144747810816*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (2841323265198226+493024690386763776*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (3892682599254591634+4437222213480873984*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (2517219528869021842+4437222213480873984*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (9535428190565697682+39934999921327865856*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (12000551642499516562+39934999921327865856*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (114056662552559618194+119804999763983597568*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (357348203352535206034+359414999291950792704*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (20599211165842+25048249270272*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (22763874683026+25048249270272*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (36370331076754+75144747810816*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (169008458294233234+493024690386763776*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (114652211189516434+4437222213480873984*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (3176411354284820626+4437222213480873984*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (5757397802500622482+39934999921327865856*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (8222521254434441362+39934999921327865856*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (70343632243166677138+119804999763983597568*u)%262144=133266
    omega
  · apply unmarked_chart (m:=262144) (r:=133266) (by decide +kernel)
    change (193830173279158667410+359414999291950792704*u)%262144=133266
    omega
  · contradiction
  · contradiction
  · apply unmarked_chart (m:=21233664) (r:=15705298) (by decide +kernel)
    change (189298343920510162+6655833320221310976*u)%21233664=15705298
    omega
  · apply unmarked_chart (m:=21233664) (r:=15705298) (by decide +kernel)
    change (560093745716896978+6655833320221310976*u)%21233664=15705298
    omega
  · contradiction
  · apply unmarked_chart (m:=18345885696) (r:=280260370) (by decide +kernel)
    change (94824115821855665938+90771815900706276114432*u)%18345885696=280260370
    omega

theorem settled (extra : ℕ → Prop) (i : Fin 26) (u : ℕ) (in_book : listed i=true) :
    Row314PaidCrossed.PaidCrossed (cost extra) ((b i u-82)/288) := paid i u (clear i u in_book)

#print axioms floor_stock
#print axioms prices
#print axioms wallet
#print axioms paid
#print axioms settled
end CollatzConjecture.DirectInteriorWalletPrice
