import Collatz.Community.Ledger.PilotHeightFourWallet
import Collatz.Community.Ledger.SeparatePilotEarlyClocks
namespace CollatzConjecture.SeparatePilotActualRows
open Function SeparatePilotLifts SeparatePilotEarlyClocks EvenCoverActualParent SeparateWalletCriterion
open TriplingNineStackedThree

def FirstAt (B x k : ℕ) : Prop := affordable B (shortcutStep^[k] x)=true ∧
  ∀ j < k, affordable B (shortcutStep^[j] x)=false

structure Paid (B L J e f : ℕ) : Prop where
  row : ∃ i, B=244+288*i ∧ i%4=3 ∧ (56+72*i)%32=16 ∧ ¬2^19 ∣ 56+72*i
  price : W B=81000*B
  lower : affordable B (shortcutStep^[L] B)=true
  upper : affordable B (shortcutStep^[J] (9*B-1))=true
  firstLower : FirstAt B B e
  firstUpper : FirstAt B (9*B-1) f
  classifier : arm B B=true ∧ arm B (9*B-1)=true ∧ passes B=true

theorem Paid.comparison {B L J e f : ℕ} (paid : Paid B L J e f) {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  obtain ⟨i,row,_⟩:=paid.row
  apply pay_pass inv (Or.inl (by omega)) below paid.classifier.2.2

private theorem buy {m J L z e f : ℕ} (row : Location (parent m J z))
    (lj : L ≤ 768) (uj : J ≤ 768) (receipt : Receipt m J L z)
    (early : First (parent m J z) (parent m J z) e ∧ First (parent m J z) (9*parent m J z-1) f) :
    Paid (parent m J z) L J e f := by
  let B:=parent m J z
  obtain ⟨i,form,phase,height⟩:=row
  have formB : B=244+288*i := form
  have price : W B=81000*B := by simpa only [formB] using PilotHeightFourWallet.price phase height
  have costEq : cost=CommonRankParentTail.budget := by decide +kernel
  have convertPaid {x : ℕ} (data : 0<x ∧ CommonRankParentTail.budget*x ≤ 81000*B) :
      affordable B x=true := by apply decide_eq_true;rw [price,costEq];exact data
  have convertFirst {x k : ℕ} (data : First B x k) : FirstAt B x k := by
    refine ⟨convertPaid data.1,?_⟩
    intro j lim
    apply decide_eq_false
    rintro ⟨_,bad⟩
    change cost*shortcutStep^[j] x≤W B at bad
    rw [price,costEq] at bad
    exact (Nat.not_lt_of_ge bad) (data.2 j lim)
  have miss : ¬2^19 ∣ 56+72*i := by
    intro d
    obtain ⟨k,hk⟩:=(by decide : (32:ℕ) ∣ 2^19).trans d
    omega
  exact ⟨⟨i,form,phase,height,miss⟩,price,convertPaid receipt.1,convertPaid receipt.2,
    convertFirst early.1,convertFirst early.2,
    PilotHeightFourWallet.passes_of_receipts form phase height lj uj receipt.1 receipt.2⟩


theorem all105 {z : ℕ} (positive : 0<z) (res : z%9=4) :
    Paid (parent 105 740 z) 107 740 103 730 :=
  buy (location105 res) (by decide) (by decide) (receipt105 positive) (first105 positive)

theorem powers105 {a : ℕ} (large : 740≤a) (phase : a%6=4) :
    Paid (2^a-centre 105) 107 740 103 730 := by
  have factor : 2^a=2^740*2^(a-740) := by rw [←pow_add,Nat.add_sub_of_le large]
  have row:=(power105_iff large).mpr phase
  rw [factor] at row ⊢
  exact all105 (Nat.two_pow_pos _) ((row105_iff (Nat.two_pow_pos _)).mp row)

theorem all111 {z : ℕ} (positive : 0<z) (res : z%9=7) :
    Paid (parent 111 670 z) 113 670 103 643 :=
  buy (location111 res) (by decide) (by decide) (receipt111 positive) (first111 positive)

theorem powers111 {a : ℕ} (large : 670≤a) (phase : a%6=2) :
    Paid (2^a-centre 111) 113 670 103 643 := by
  have factor : 2^a=2^670*2^(a-670) := by rw [←pow_add,Nat.add_sub_of_le large]
  have row:=(power111_iff large).mpr phase
  rw [factor] at row ⊢
  exact all111 (Nat.two_pow_pos _) ((row111_iff (Nat.two_pow_pos _)).mp row)

theorem all115 {z : ℕ} (positive : 0<z) (res : z%9=5) :
    Paid (parent 115 674 z) 117 674 103 629 :=
  buy (location115 res) (by decide) (by decide) (receipt115 positive) (first115 positive)

theorem powers115 {a : ℕ} (large : 674≤a) (phase : a%6=1) :
    Paid (2^a-centre 115) 117 674 103 629 := by
  have factor : 2^a=2^674*2^(a-674) := by rw [←pow_add,Nat.add_sub_of_le large]
  have row:=(power115_iff large).mpr phase
  rw [factor] at row ⊢
  exact all115 (Nat.two_pow_pos _) ((row115_iff (Nat.two_pow_pos _)).mp row)
-- WIDENED
open private locate cycle from Collatz.Community.Ledger.SeparatePilotLifts
open private certified forms from Collatz.Community.Ledger.SeparatePilotEarlyClocks
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2000

/-- Using the first affordable clocks widens the certified dyadic progression. -/
theorem wide105 {z : ℕ} (positive : 0<z) (res : z%9=1) :
    Paid (parent 105 730 z) 103 730 103 730 := by
  let b:=2^730-centre 105
  have place : Location (parent 105 730 z) :=
    locate res (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨f,g⟩:=forms (m:=105) (J:=730) (by decide +kernel) positive
  have one:=certified (J:=730) (b:=b) (q:=1) (x:=b) (k:=103)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have nine:=certified (J:=730) (b:=b) (q:=9) (x:=9*b-1) (k:=730)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have low : First (parent 105 730 z) (parent 105 730 z) 103 := by
    rw [f];simpa only [Nat.one_mul] using one
  have top : First (parent 105 730 z) (9*parent 105 730 z-1) 730 := by rw [g,f];exact nine
  exact buy place (by decide) (by decide) ⟨low.1,top.1⟩ ⟨low,top⟩

theorem widePowers105 {a : ℕ} (large : 730≤a) (phase : a%6=4) :
    Paid (2^a-centre 105) 103 730 103 730 := by
  have f : 2^a=2^730*2^(a-730) := by rw [←pow_add,Nat.add_sub_of_le large]
  have rem : (a-730)%6=0 := by omega
  have res : 2^(a-730)%9=1 := by rw [cycle,rem];decide
  rw [f]
  exact wide105 (Nat.two_pow_pos _) res

/-- Using the first affordable clocks widens the certified dyadic progression. -/
theorem wide111 {z : ℕ} (positive : 0<z) (res : z%9=2) :
    Paid (parent 111 643 z) 103 643 103 643 := by
  let b:=2^643-centre 111
  have place : Location (parent 111 643 z) :=
    locate res (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨f,g⟩:=forms (m:=111) (J:=643) (by decide +kernel) positive
  have one:=certified (J:=643) (b:=b) (q:=1) (x:=b) (k:=103)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have nine:=certified (J:=643) (b:=b) (q:=9) (x:=9*b-1) (k:=643)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have low : First (parent 111 643 z) (parent 111 643 z) 103 := by
    rw [f];simpa only [Nat.one_mul] using one
  have top : First (parent 111 643 z) (9*parent 111 643 z-1) 643 := by rw [g,f];exact nine
  exact buy place (by decide) (by decide) ⟨low.1,top.1⟩ ⟨low,top⟩

theorem widePowers111 {a : ℕ} (large : 643≤a) (phase : a%6=2) :
    Paid (2^a-centre 111) 103 643 103 643 := by
  have f : 2^a=2^643*2^(a-643) := by rw [←pow_add,Nat.add_sub_of_le large]
  have rem : (a-643)%6=1 := by omega
  have res : 2^(a-643)%9=2 := by rw [cycle,rem];decide
  rw [f]
  exact wide111 (Nat.two_pow_pos _) res

/-- Using the first affordable clocks widens the certified dyadic progression. -/
theorem wide115 {z : ℕ} (positive : 0<z) (res : z%9=4) :
    Paid (parent 115 629 z) 103 629 103 629 := by
  let b:=2^629-centre 115
  have place : Location (parent 115 629 z) :=
    locate res (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨f,g⟩:=forms (m:=115) (J:=629) (by decide +kernel) positive
  have one:=certified (J:=629) (b:=b) (q:=1) (x:=b) (k:=103)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have nine:=certified (J:=629) (b:=b) (q:=9) (x:=9*b-1) (k:=629)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have low : First (parent 115 629 z) (parent 115 629 z) 103 := by
    rw [f];simpa only [Nat.one_mul] using one
  have top : First (parent 115 629 z) (9*parent 115 629 z-1) 629 := by rw [g,f];exact nine
  exact buy place (by decide) (by decide) ⟨low.1,top.1⟩ ⟨low,top⟩

theorem widePowers115 {a : ℕ} (large : 629≤a) (phase : a%6=1) :
    Paid (2^a-centre 115) 103 629 103 629 := by
  have f : 2^a=2^629*2^(a-629) := by rw [←pow_add,Nat.add_sub_of_le large]
  have rem : (a-629)%6=2 := by omega
  have res : 2^(a-629)%9=4 := by rw [cycle,rem];decide
  rw [f]
  exact wide115 (Nat.two_pow_pos _) res
end CollatzConjecture.SeparatePilotActualRows
