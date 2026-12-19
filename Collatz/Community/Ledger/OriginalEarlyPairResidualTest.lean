import Collatz.Community.Ledger.OriginalEarlyPairMeetingWord
import Collatz.Community.Ledger.OriginalTransientUpperJointBank

/-! # The historical fourth test on a single early 328-step return

A full-horizon inverse is necessary on both literal tips once the two forward
checks and the upper bank have failed. The bank can be excluded directly on
an edge from a terminal near ten, without any lower bound on its first meeting.
-/
namespace CollatzConjecture.OriginalEarlyPairResidualTest

open Function Filter
open OriginalSinglePairReduction (upper)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalTransientUpperCycleTerminal (certified)
open OriginalTransientUpperBankCore (A Q reference bankNumerator numerator_bound)
open OriginalTransientUpperJointBank (Clear)
open OriginalTransientUpperCycleChart (Edge intercept)
open TriplingExactWordDecision (bank)
open TriplingFullHorizonResidual (Residual4)
open TriplingShortAncestorResidual (search)
open ResistantTwoBlockNative (forwardCheck)
open private odd_required even_cap bank_add from Collatz.Community.Ledger.OriginalTransientUpperBankCore
open private atPair from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 380000
set_option exponentiation.threshold 1800

/-- An unrestricted literal arrival at the paper price, within the input's
own binary horizon. Both its source and its clock may depend on the input. -/
def Arrival (B x : ℕ) := ∃ y j : ℕ, 0<y ∧ 196609*y≤B ∧ j≤B.log2+1 ∧ T^[j] y=x

/-- The exact remaining historical condition after the upper bank and the
upper forward search miss. A failure on the initial lower inverse only
suffices when its forward search also misses. -/
theorem residual_iff {B : ℕ} (profile : B%144=10)
    (up : forwardCheck B (upper B)=false) (clear : bank B (6*B-1)=false) :
    Residual4 B ↔ ¬Arrival B (upper B) ∨ (forwardCheck B B=false ∧ ¬Arrival B B) := by
  have row : 10+144*(B/144)=B := by omega
  have long (x : ℕ) : search B (B.log2+1) x=true ↔ Arrival B x := TriplingShortAncestorResidual.search_iff ..
  have monotone (x : ℕ) (h : search B (B.log2+1) x=false) : search B (TriplingSymmetricResidual.clock B) x=false := by
    rw [Bool.eq_false_iff];intro short
    obtain ⟨y,i,pos,price,time,hit⟩:=(TriplingShortAncestorResidual.search_iff ..).mp short
    have := (long x).mpr ⟨y,i,pos,price,time.trans (Nat.min_le_left ..),hit⟩
    simp_all
  have iu : TriplingShortAncestorResidual.shortAncestor B (upper B)=search B (B.log2+1) (upper B) :=
    (TriplingShortAncestorResidual.reverse_search_eq ..).symm
  change Residual4 B
    ↔ ¬Arrival B (upper B) ∨ (forwardCheck B B=false ∧ ¬Arrival B B)
  change TriplingFullHorizonResidual.test4 (B/144)=false ↔ _
  delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  dsimp only
  rw [row,←show upper B=9*B-1 from rfl,up,clear,iu,←long (upper B),←long B]
  cases u : search B (B.log2+1) (upper B) with
  | false => simp [u,monotone _ u]
  | true =>
    cases l : search B (B.log2+1) B with
    | false => simp [l,monotone _ l]
    | true => simp

/-- When both forward tests miss, there is a choice of which inverse tree
to exclude, even on an edge of depth one. -/
theorem residual_iff_either {B : ℕ} (profile : B%144=10)
    (lo : forwardCheck B B=false) (up : forwardCheck B (upper B)=false)
    (clear : bank B (6*B-1)=false) :
    Residual4 B ↔ ¬Arrival B B ∨ ¬Arrival B (upper B) := by
  rw [residual_iff profile up clear,lo]
  tauto

private theorem edge_address {B C e : ℕ} (positive : 0<B) (edge : Edge B C)
    (near : C ≡ 10 [MOD 3^e]) : A*(6*B-1) ≡ bankNumerator 1 [MOD 3^e] := by
  have step : A*B=Q*C+intercept := edge.symm
  have addr : A*B ≡ reference 1 [MOD 3^e] := by
    rw [step];simpa only [reference,pow_zero,mul_one] using (near.mul_left Q).add_right intercept
  apply Nat.ModEq.add_right_cancel' A
  have plus : 6*B-1+1=6*B := by omega
  have left : A*(6*B-1)+A=6*(A*B) := calc
    _ = A*((6*B-1)+1) := by ring
    _ = _ := by rw [plus];ring
  rw [left,←pow_one A,bank_add,pow_one]
  exact addr.mul_left 6

private theorem lift_word {B C e d : ℕ} (positive : 0<B) (edge : Edge B C)
    (near : C ≡ 10 [MOD 3^e]) (div : 3^e ∣ 2^d*(6*B-1)+1) :
    3^e ∣ bankNumerator 1*2^d+A := by
  have same:=((edge_address positive edge near).mul_right (2^d)).add_right A
  have left : 3^e ∣ (A*(6*B-1))*2^d+A := by
    rw [show (A*(6*B-1))*2^d+A=A*(2^d*(6*B-1)+1) by ring]
    exact div.mul_left _
  exact Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr left))

private theorem small_word (d : Fin 202) : ¬3^7 ∣ bankNumerator 1*2^d.val+A := by decide +revert +kernel

private theorem below_precision {B C b h d : ℕ} (positive : 0<B) (edge : Edge B C)
    (near : C ≡ 10 [MOD 3^b]) (room : h≤b) (div : 3^h ∣ 2^d*(6*B-1)+1)
    (rate : 1000*2^(h+d)<3^h) : False := by
  have raw : 2^(h+d)<3^h := by omega
  have share:=even_cap raw
  have required:=odd_required rate
  have word:=lift_word positive edge (near.of_dvd (pow_dvd_pow 3 room)) div
  have hi : bankNumerator 1*2^d+A≤2^(336+d) := calc
    _ ≤ bankNumerator 1*2^d+A*2^d := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ = (bankNumerator 1+A)*2^d := by ring
    _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_right _ (by simpa using numerator_bound 1)
  have exponent:=(Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (raw.trans_le ((Nat.le_of_dvd (by positivity) word).trans hi))
  exact small_word ⟨d,by omega⟩ ((pow_dvd_pow 3 required).trans word)

/-- The upper historical bank misses at the first 328-step parent on a
cleared scale. Only the affine edge, the terminal address and the size
of the parent are needed. -/
theorem bank_miss {m B C : ℕ} (positive : 0<B) (edge : Edge B C)
    (near : C ≡ 10 [MOD 3^(10*m-1)]) (size : (B+1).log2≤2000*m) (clear : Clear 1 m) :
    bank B (6*B-1)=false := by
  rw [Bool.eq_false_iff]
  intro yes
  simp only [bank,List.any_eq_true,List.mem_range] at yes
  obtain ⟨d,clock,h,_,witness⟩:=yes
  let u:=(2^d*(6*B-1)+1)/3^h
  let y:=2^h*u-1
  have facts : 0<u ∧ 0<y ∧ y+1=2^h*u ∧ 3^h*u=2^d*(6*B-1)+1 ∧ 196609*y≤B := by
    simpa only [atPair,decide_eq_true_eq,y,u] using witness
  obtain ⟨up,yp,one,two,fee⟩:=facts
  have rate : 1000*2^(h+d)<3^h := by
    apply Nat.lt_of_mul_lt_mul_right (a:=u)
    calc
      _ = 2^d*(1000*(y+1)) := by rw [one,pow_add];ring
      _ ≤ 2^d*(6*B-1) := Nat.mul_le_mul_left _ (by omega)
      _ < _ := by omega
  have div : 3^h ∣ 2^d*(6*B-1)+1 := ⟨u,two.symm⟩
  by_cases room : h≤10*m-1
  · exact below_precision positive edge near room div rate
  · exact clear 1 le_rfl d (by omega) (by simpa using lift_word positive edge near ((pow_dvd_pow 3 (by omega : 10*m-1≤h)).trans div))

#print axioms residual_iff_either
#print axioms bank_miss
end CollatzConjecture.OriginalEarlyPairResidualTest
