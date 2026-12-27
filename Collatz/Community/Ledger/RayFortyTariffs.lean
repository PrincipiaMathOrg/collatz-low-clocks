import Collatz.Community.Ledger.RayFortyReturns
import Collatz.Community.Ledger.Row314FlexiblePrice
namespace CollatzConjecture.RayFortyTariffs
open RayFortyReturns
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (factor idx high)
open ThreeRow224Price (Live)
set_option maxRecDepth 40000
set_option maxHeartbeats 340000
set_option exponentiation.threshold 8192

def sixes (k : ℕ) := List.replicate k true

theorem split {x d : ℕ} {w t : List Bool} (h : Trace (w++t) x d) :
    ∃ y, Trace w x y ∧ Trace t y d := by
  induction w generalizing x with
  | nil => exact ⟨x,rfl,h⟩
  | cons b w ih =>
    obtain ⟨u,rfl,a⟩:=h
    obtain ⟨y,g,k⟩:=ih a
    exact ⟨y,⟨u,rfl,g⟩,k⟩

theorem append (w t : List Bool) :
    credit (w++t)=credit w*credit t ∧ clock (w++t)=clock w+clock t := by
  induction w with
  | nil => simp [credit,clock]
  | cons b w ih => simp [credit,clock,ih.1,ih.2,mul_assoc,add_assoc]

theorem powers (k : ℕ) : credit (sixes k)=7^k ∧ clock (sixes k)=6*k := by
  unfold sixes
  induction k with
  | zero => simp [credit,clock]
  | succ k ih =>
    rw [List.replicate_succ,credit,clock,ih.1,ih.2,pow_succ',mul_add]
    simp [gain,width,add_comm]

theorem lower (w : List Bool) : 3^w.length≤credit w := by
  induction w with
  | nil => simp [credit]
  | cons b w ih =>
    rw [List.length_cons,pow_succ',credit]
    exact Nat.mul_le_mul (by cases b <;> decide) ih

theorem last_three {x d : ℕ} {w : List Bool} (tr : Trace (w++sixes 3) x d)
    (un : x%9=1) (md : d%64=18) : d%419904=2386 ∧ grade (idx d)=1 := by
  obtain ⟨y,a,t⟩:=split tr
  have u:=(travel a un).2.2.2
  obtain ⟨p,e,q,f,r,g,z⟩:=t
  change 1+9*r=d at z
  norm_num [input,residue,width] at e f g
  have aff : 262144*d=729*y+47530 := by
    symm;linear_combination 729*e+5184*f+36864*g+262144*z
  have congr : 262144*d ≡ 262144*2386 [MOD 6561] := by
    rw [aff]
    have md9 : y ≡ 1 [MOD 9] := u
    have aux : 729*y ≡ 729*1 [MOD 6561] := md9.mul_left' 729
    exact (aux.add_right 47530).trans (by decide)
  have tern : d ≡ 2386 [MOD 6561] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 6561 262144) congr
  have bin : d ≡ 2386 [MOD 64] := md
  have eq : d%419904=2386 := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 64 6561)).mp ⟨bin,tern⟩
  refine ⟨eq,?_⟩
  unfold idx;rw [eq];decide +kernel

theorem live_one {d : ℕ} (md : d%576=82) (big : 93≤d) : Live d := by
  apply ThreeRow224Price.live_of_cheap ?_ (.inr (by omega))
  exact .inr (.inr ⟨by omega,by omega,by omega,by omega⟩)

theorem live_three {d : ℕ} (md : d%2304=1522) : Live d := by
  apply ThreeRow224Price.live_of_cheap ?_ (.inr (by omega))
  exact .inr (.inr ⟨by omega,by omega,by omega,by omega⟩)

theorem raised {d : ℕ} (md : d%2304=1522) {fee : ℕ → ℕ}
    (tariff : Row314TariffBottom.Protected high fee) (L : ℕ) :
    Row314TariffBottom.weight high fee L d=2^733*d := by
  have onRow : Row314OwnThreeFourFive.Raised d:=Or.inl md
  rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 (live_three md) (by omega),tariff.fixed d onRow]
  have top : Row314OwnFourFive.price d=1 := by
    unfold Row314OwnFourFive.price
    split_ifs <;> omega
  rw [Row314CompSixRank.price,ite_eq_left onRow,Row314OwnThreeFourFive.price,ite_eq_left onRow,top]
  rfl

theorem first {d : ℕ} (md : d%576=82) (big : 93≤d) (gr : grade (idx d)=1)
    {fee : ℕ → ℕ} (S A X : ℕ → Prop)
    (regular : fee d=Row314FlexiblePrice.price S A X grade d) (L : ℕ) :
    Row314TariffBottom.weight high fee L d ≤ 2^128*d := by
  rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 (live_one md big) (by omega),regular]
  have e:=Row314FlexiblePrice.own_cap (S:=S) (A:=A) (X:=X) grade md
  rw [gr] at e
  exact Nat.mul_le_mul_right _ e

theorem rates :
    2^128≤2^30*(5387*7^31) ∧ 2^733≤2^30*(5387*7^246) ∧
    2^733≤2^30*(5387*3^436) ∧ 2^4096≤2^30*(5387*7^1444) := by decide +kernel

theorem grade_fit {v d : ℕ} {w : List Bool} (tr : Trace (w++sixes 3) (E v) d)
    (md : d%64=18) (gain : 7^28≤credit w)
    {W : ℕ → ℕ} {K : ℕ} (kp : 0<K) (buy : W (B v)=K*(2^30*B v))
    (price : d%576=82 → 93≤d → grade (idx d)=1 → W d≤K*(2^128*d)) :
    Row314CommonRank.Paid W (ix v) := by
  obtain ⟨phase,g⟩:=last_three tr (physical v).1 md
  apply paid tr kp buy (price (by omega) (by omega) g)
  rw [(append ..).1,(powers ..).1]
  exact rates.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (7^3) gain)))

theorem companion_fit {v d : ℕ} {w : List Bool} (tr : Trace w (E v) d)
    (md : d%256=242) (gain : 7^246≤credit w)
    {W : ℕ → ℕ} {K : ℕ} (kp : 0<K) (buy : W (B v)=K*(2^30*B v))
    (price : d%2304=1522 → W d≤K*(2^733*d)) :
    Row314CommonRank.Paid W (ix v) := by
  have un : d ≡ 1522 [MOD 9] := (travel tr (physical v).1).2.2.2
  have bd : d ≡ 1522 [MOD 256] := md
  have phase : d%2304=1522 := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 256 9)).mp ⟨bd,un⟩
  apply paid tr kp buy (price phase)
  exact rates.2.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gain))

#print axioms last_three
#print axioms first
#print axioms raised
#print axioms rates
#print axioms grade_fit
#print axioms companion_fit
end CollatzConjecture.RayFortyTariffs
