import Collatz.Community.Ledger.PureRawInversePhase
import Collatz.Community.Ledger.PureRawOddRunTail

namespace CollatzConjecture.PureRawParametricRelay
open TriplingNineStackedThree PureRawInverseComposition PureRawInversePhase
open private callerShape from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private rowPriceOne rowPriceSix from Collatz.Community.Ledger.PureRawInversePhase

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def clock (b : Block) (k : ℕ) : ℕ := b.clock+PureRawOddRunTail.clock k
def exponent (b : Block) (k : ℕ) : ℕ := b.weightPower+(9+k)
def deficit (b : Block) (k : ℕ) : ℕ :=
  PureRawOddRunTail.modulus k*(12*b.modulus+b.intercept)+
    b.weight*PureRawOddRunTail.intercept k

private theorem factorization (b : Block) (k : ℕ) :
    (3:ℕ)^exponent b k=b.weight*PureRawOddRunTail.gain k := by
  unfold exponent PureRawOddRunTail.gain
  rw [pow_add]

theorem receipts (b : Block) (valid : Valid b) (k K t C : ℕ)
    (coefficient : (3:ℕ)^exponent b k*C+deficit b k=2^(812+66*t+clock b k))
    (budget : K*(2:ℕ)^clock b k≤3^exponent b k) :
    let B := 2^(812+66*t)-12
    K*C<B ∧ Paired (clock b k) C B := by
  let B : ℕ := 2^(812+66*t)-12
  let A := PureRawOddRunTail.modulus k
  let G := PureRawOddRunTail.gain k
  let J := PureRawOddRunTail.intercept k
  have positiveA : 0<A := Nat.two_pow_pos _
  have Aclock : (2:ℕ)^clock b k=b.modulus*A := by unfold clock A PureRawOddRunTail.modulus; rw [pow_add]
  have large : (12:ℕ)≤2^(812+66*t) :=
    (show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have base : B+12=2^(812+66*t) := Nat.sub_add_cancel large
  have interceptPos : 0<J := by unfold J PureRawOddRunTail.intercept; positivity
  have margin : 12*(2:ℕ)^clock b k<deficit b k := by
    rw [Aclock]
    change 12*(b.modulus*A)<A*(12*b.modulus+b.intercept)+b.weight*J
    have pos : 0<b.weight*J := Nat.mul_pos (by positivity) interceptPos
    calc
      _ = A*(12*b.modulus) := by ring
      _ ≤ A*(12*b.modulus+b.intercept) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ < _ := by omega
  have compare : (2:ℕ)^clock b k*(K*C)+12*2^clock b k<2^clock b k*B+12*2^clock b k := calc
    _ = (K*2^clock b k)*C+12*2^clock b k := by ring
    _ ≤ (3:ℕ)^exponent b k*C+12*2^clock b k := Nat.add_le_add_right (Nat.mul_le_mul_right C budget) _
    _ < (3:ℕ)^exponent b k*C+deficit b k := Nat.add_lt_add_left margin _
    _ = _ := by rw [coefficient,pow_add,←base]; ring
  have size : K*C<B := by
    have product : (2:ℕ)^clock b k*(K*C)<2^clock b k*B := by omega
    by_contra! notSmall
    exact (not_le_of_gt product) (Nat.mul_le_mul_left _ notSmall)
  have balance : b.weight*(G*C+J)+A*(12*b.modulus+b.intercept)=A*(b.modulus*(B+12)) := calc
    _ = (3:ℕ)^exponent b k*C+deficit b k := by
      rw [factorization,deficit]
      unfold A G J
      ring
    _ = _ := by rw [coefficient,pow_add,Aclock,←base]; ring
  have sum : A∣b.weight*(G*C+J)+A*(12*b.modulus+b.intercept) := by
    rw [balance]
    exact dvd_mul_right _ _
  have div : A∣b.weight*(G*C+J) := by
    simpa only [Nat.add_sub_cancel] using
      Nat.dvd_sub sum (dvd_mul_right A (12*b.modulus+b.intercept))
  have cop : Nat.Coprime A b.weight :=
    ((by decide : Nat.Coprime 2 3).pow_left (PureRawOddRunTail.clock k)).pow_right b.weightPower
  obtain ⟨z,hz⟩ := cop.dvd_of_dvd_mul_left div
  have connector : b.weight*z+(12*b.modulus+b.intercept)=b.modulus*(B+12) := by
    apply Nat.eq_of_mul_eq_mul_left positiveA
    calc
      _ = b.weight*(G*C+J)+A*(12*b.modulus+b.intercept) := by rw [hz]; ring
      _ = _ := balance
  rw [Nat.mul_add] at connector
  have firstEq : b.modulus*B=b.weight*z+b.intercept := by
    have commute : b.modulus*12=12*b.modulus := Nat.mul_comm _ _
    rw [commute] at connector
    omega
  have firstContact := blockContact valid firstEq
  have tailContact : Paired (PureRawOddRunTail.clock k) C z :=
    Or.inr (PureRawOddRunTail.contacts k C z hz.symm)
  exact ⟨size,paired_comp tailContact firstContact⟩

theorem payingProgression (b : Block) (valid : Valid b) (k K coarse seed floor : ℕ)
    (positive : 1≤K)
    (depth : coarse+2≤exponent b k)
    (phase : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+clock b k+66*seed)) (deficit b k))
    (bound : ∀ t≥floor, deficit b k+244*3^exponent b k≤2^(812+clock b k+66*t))
    (budget : K*(2:ℕ)^clock b k≤3^exponent b k) :
    ∃ first < 3^exponent b k, ∀ v : ℕ, ∃ C : ℕ,
      let t := first+3^exponent b k*(floor+v)
      let B := 2^(812+66*t)-12
      t%3^coarse=seed%3^coarse ∧ C%576=244 ∧ K*C<B ∧
        Paired (clock b k) C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  have tail64 : 64∣PureRawOddRunTail.modulus k := by
    change (2:ℕ)^6 ∣ 2^(20+k)
    exact Nat.pow_dvd_pow 2 (show 6≤20+k by omega)
  have dyadic : 64∣deficit b k+244*3^exponent b k := by
    rw [factorization,deficit]
    rw [show PureRawOddRunTail.modulus k*(12*b.modulus+b.intercept)+
        b.weight*PureRawOddRunTail.intercept k+244*(b.weight*PureRawOddRunTail.gain k)=
      PureRawOddRunTail.modulus k*(12*b.modulus+b.intercept)+
        b.weight*(PureRawOddRunTail.intercept k+244*PureRawOddRunTail.gain k) by ring]
    exact dvd_add (tail64.mul_right _) ((PureRawOddRunTail.interceptDyadic k).mul_left _)
  obtain ⟨first,small,all⟩ := rowAlongCoarse (812+clock b k) (exponent b k)
    (deficit b k) coarse seed floor (by omega) depth dyadic phase bound
  refine ⟨first,small,fun v => ?_⟩
  obtain ⟨C,grade,row,h⟩ := all v
  let t := first+3^exponent b k*(floor+v)
  let B : ℕ := 2^(812+66*t)-12
  change (3:ℕ)^exponent b k*C+deficit b k=2^(812+clock b k+66*t) at h
  rw [show 812+clock b k+66*t=812+66*t+clock b k by omega] at h
  obtain ⟨size,contacts⟩ := receipts b valid k K t C h budget
  change K*C<B at size
  have smallC : C<B :=
    (show C≤K*C from by simpa using Nat.mul_le_mul_right C positive).trans_lt size
  have pos : 0<C := by omega
  have unit : C%9=1 := by
    have rem := Nat.mod_mod_of_dvd C (by decide : 9∣576)
    rw [row] at rem
    simpa using rem.symm
  have parentRow : B%576=244 := by
    have parent := MixedBundleHeight.row t 0
    rw [callerShape t 0] at parent
    simpa [B] using parent
  refine ⟨C,grade,row,size,contacts,?_⟩
  intro P inv
  constructor
  · intro below
    apply transport inv contacts
    apply below C pos unit
    rw [rowPriceOne C row,rowPriceOne B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smallC (by decide)
  · intro below
    apply transport inv contacts
    apply below C pos unit
    rw [rowPriceSix C row,rowPriceSix B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smallC (by decide)

#print axioms receipts
#print axioms payingProgression
end CollatzConjecture.PureRawParametricRelay
