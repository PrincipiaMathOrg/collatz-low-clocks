import Collatz.Community.Ledger.WalletFivePolePurchases
namespace CollatzConjecture.WalletPriceRecovery
set_option exponentiation.threshold 2048

def oddpart (n : ℕ) := n/2^(n.factorization 2)
def restore (K W : ℕ) : ℕ :=
  if W%576=82 then W else
    let m:=oddpart (W/K)
    2*(m/(if m%144=77 then 2917 else 1))

inductive Quote (K x : ℕ) : ℕ→Prop where
  | marked (own : x%576=82) : Quote K x x
  | plain (j : ℕ) (cap : j≤807) (unit : j=0→x%576≠82) : Quote K x (K*(2^j*x))
  | special : Quote K x (K*(2^763*(2917*x)))

private theorem valuation {j m : ℕ} (hm : Odd m) : (2^j*m).factorization 2=j := by
  rw [Nat.factorization_mul (by positivity) hm.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]
  simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_two]

theorem row {x : ℕ} (r : x%288=82) : x=2*(x/2) ∧ Odd (x/2) ∧ x/2%144=41 := by
  refine ⟨by omega,⟨x/4,by omega⟩,by omega⟩

theorem raw {x m : ℕ} (r : x%288=82) (o : Odd m) (i : ℕ) :
    oddpart (2^i*(m*x))=m*(x/2) := by
  have s:=row r
  have eq : 2^i*(m*x)=2^(i+1)*(m*(x/2)) := by
    calc _=2^i*(m*(2*(x/2))) := by conv_lhs => rw [s.1]
         _=_ := by rw [pow_succ];ring
  unfold oddpart
  rw [eq,valuation (o.mul s.2.1),Nat.mul_div_cancel_left _ (by positivity)]

theorem recover {K W x : ℕ} (key : K%576=1) (r : x%288=82) (h : Quote K x W) : restore K W=x := by
  have kp : 0<K := by omega
  have s:=row r
  cases h with
  | marked own => simp [restore,own]
  | plain j cap unit =>
    have exclusion : (K*(2^j*x))%576≠82 := by
      cases j with
      | zero => simpa [Nat.mul_mod K x 576,key] using unit rfl
      | succ j =>
        intro bad
        have z : K*(2^(j+1)*x)=4*(K*(2^j*(x/2))) := by
          calc _=K*(2^(j+1)*(2*(x/2))) := by conv_lhs => rw [s.1]
               _=_ := by rw [pow_succ];ring
        omega
    unfold restore
    rw [if_neg exclusion,Nat.mul_div_cancel_left _ kp]
    have eq:=raw (m:=1) r (by decide) j
    simp only [one_mul] at eq
    rw [eq]
    dsimp only
    rw [if_neg (by omega)]
    simpa using s.1.symm
  | special =>
    have exclusion : (K*(2^763*(2917*x)))%576≠82 := by
      intro bad
      have z : K*(2^763*(2917*x))=4*(K*(2^761*(2917*x))) := by ring
      omega
    unfold restore
    rw [if_neg exclusion,Nat.mul_div_cancel_left _ kp,raw r (by decide)]
    have residue : 2917*(x/2)%144=77 := by omega
    dsimp only
    rw [if_pos residue,Nat.mul_div_cancel_left _ (by decide)]
    exact s.1.symm

theorem grade_bound {K x W : ℕ} (key : K%576=1) (r : x%288=82) (h : Quote K x W) :
    W.factorization 2≤808 ∧ 0<W := by
  have kp : 0<K := by omega
  have ko : Odd K := ⟨K/2,by omega⟩
  have s:=row r
  have xp : 0<x := by omega
  have grade (i m : ℕ) (mo : Odd m) :
      (K*(2^i*(m*x))).factorization 2=i+1 := by
    have eq : K*(2^i*(m*x))=2^(i+1)*(K*(m*(x/2))) := by
      calc _=K*(2^i*(m*(2*(x/2)))) := by conv_lhs => rw [s.1]
           _=_ := by rw [pow_succ];ring
    rw [eq,valuation (ko.mul (mo.mul s.2.1))]
  cases h with
  | marked own =>
    have eq : x.factorization 2=1 := by
      calc _=((2:ℕ)^1*(x/2)).factorization 2 := by rw [pow_one,←s.1]
           _=_ := valuation s.2.1
    exact ⟨by omega,xp⟩
  | plain j jc _ =>
    have eq:=grade j 1 (by decide);simp only [one_mul] at eq
    exact ⟨by omega,by positivity⟩
  | special =>
    have eq:=grade 763 2917 (by decide)
    exact ⟨by omega,by positivity⟩

theorem not_divisible {K x W : ℕ} (key : K%576=1) (r : x%288=82) (h : Quote K x W) :
    ¬2^809∣W := by
  obtain ⟨bound,pos⟩:=grade_bound key r h
  intro div
  obtain ⟨z,rfl⟩:=div
  have zp : z≠0 := by intro h;simp [h] at pos
  rw [Nat.factorization_mul (by positivity) zp,Finsupp.add_apply] at bound
  have fixed (j : ℕ) : ((2:ℕ)^j).factorization 2=j := by
    simpa only [Nat.mul_one] using (valuation (j:=j) (m:=1) (by decide))
  rw [fixed] at bound
  omega

#print axioms recover
#print axioms grade_bound
#print axioms not_divisible
end CollatzConjecture.WalletPriceRecovery
namespace CollatzConjecture.WalletTariffFeeShape
open WalletPriceRecovery (Quote)
open Row314FootRank (factor idx)
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
inductive Fee (x : ℕ) : ℕ→Prop where
  | plain (j : ℕ) (cap : j≤807) (unit : j=0→x%576≠82) : Fee x (2^j)
  | special : Fee x (2^763*2917)

private theorem pos_exp (x j : ℕ) (p : 0<j) (h : j≤807) : Fee x (2^j) :=
  .plain j h (by omega)
theorem factor_fee (x k : ℕ) : Fee x (factor k) := by
  apply pos_exp
  · omega
  · have := Nat.min_le_left 15 k;omega

theorem flexible (S A X : ℕ→Prop) (G : ℕ→ℕ) (x : ℕ) :
    Fee x (Row314FlexiblePrice.price S A X G x) := by
  classical
  by_cases one : x%576=82
  · by_cases hit : S x
    · rw [Row314FlexiblePrice.at_low G one hit];exact pos_exp _ 30 (by decide) (by decide)
    · rw [Row314FlexiblePrice.at_grade G one hit];exact factor_fee _ _
  · rw [Row314FlexiblePrice.at_not_one G one]
    unfold Row314StratifiedPrice.price
    split
    · split
      · exact pos_exp _ 632 (by decide) (by decide)
      · split
        · exact Fee.plain 0 (by decide) (fun _=>one)
        · split
          · exact pos_exp _ 65 (by decide) (by decide)
          · exact pos_exp _ 94 (by decide) (by decide)
    · unfold Row314FootRank.price
      split
      · rename_i raised
        unfold Row314CompSixRank.price Row314OwnThreeFourFive.price
        rw [if_pos raised,if_pos raised]
        unfold Row314OwnFourFive.price
        split
        · exact pos_exp _ 807 (by decide) (by decide)
        · split
          · exact Fee.special
          · split
            · exact pos_exp _ 763 (by decide) (by decide)
            · exact pos_exp _ 733 (by decide) (by decide)
      · split
        · exact pos_exp _ 94 (by decide) (by decide)
        · exact Fee.plain 0 (by decide) (fun _=>one)

theorem lift {x f W K : ℕ} (h : Fee x f) (paid : W=K*(f*x)) : Quote K x W := by
  subst W
  cases h with
  | plain j c u => exact .plain j c u
  | special =>
    rw [Nat.mul_assoc (2^763) 2917 x];exact .special

#print axioms flexible
#print axioms lift
end CollatzConjecture.WalletTariffFeeShape

namespace CollatzConjecture.WalletOriginalPriceInverse
open Row314PrepaidFrontier (old)
open WalletPriceRecovery (Quote restore)
open WalletTariffFeeShape (Fee)
open OriginalMarkedOwner (Mark)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314SmallerTransfers (Meets)
open ThreeRow224Price (Live)
open Row314CostedPointed (K)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

set_option maxRecDepth 30000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem key : K%576=1 := by decide +kernel

theorem fee_profile (b : ℕ) : Fee b (fee b) := by
  classical
  unfold Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyPrice.price
  split
  · exact Fee.plain 600 (by decide) (by omega)
  · exact WalletTariffFeeShape.flexible .. 

theorem profile {b : ℕ} (live : Live b) (row : b%288=82) : Quote K b (old b) := by
  classical
  by_cases m : Mark Extra b
  · rw [show old b=b from Row314CostlyTerminalLift.at_discount m];exact .marked m.1.1
  · apply WalletTariffFeeShape.lift (fee_profile b)
    rw [show old b=K*OriginalMarkedOwner.tariff b from Row314CostlyTerminalLift.at_retained m]
    change K*ThreeRow314Price.weight _ _ _ b=_
    rw [ThreeRow314Price.at_open314 live row]

theorem read {b : ℕ} (live : Live b) (row : b%288=82) : restore K (old b)=b :=
  WalletPriceRecovery.recover key row (profile live row)

theorem nonrow {d : ℕ} (off : ¬(Live d ∧ d%288=82)) : 2^809∣old d := by
  classical
  have no : ¬Mark Extra d := by
    intro hit
    obtain ⟨h,rfl,gd⟩:=Row314CostlyTerminalLift.admissible d hit
    exact off ⟨live_of_guard gd,by unfold parent;omega⟩
  rw [show old d=K*OriginalMarkedOwner.tariff d from Row314CostlyTerminalLift.at_retained no]
  let C := Row314TariffBottom.ceiling Row314FootRank.high
  let L := ThreeRow224Closed.scale
  change _ ∣ K*ThreeRow314Price.weight L fee C d
  rw [ThreeRow314Price.at_protected off]
  have scaleDiv : L∣Row224FourHeights.weight L d := by
    unfold Row224FourHeights.weight
    by_cases live : Live d
    · rw [ThreeRow224Price.at_live live]
      have row : d%288≠82:=fun r=>off ⟨live,r⟩
      have p : 1≤Row224FourHeights.grade d := by
        unfold Row224FourHeights.grade;split_ifs <;> omega
      apply dvd_mul_of_dvd_left
      simpa using Nat.pow_dvd_pow L p
    · unfold ThreeRow224Price.W
      rw [if_neg live]
      apply dvd_mul_of_dvd_left
      simpa using Nat.pow_dvd_pow L (by decide : 1≤4)
  obtain ⟨q,e⟩:=scaleDiv
  rw [e]
  exact dvd_trans (by decide +kernel : 2^809 ∣ K*C*L) ⟨q,by ring⟩

theorem singleton {B : ℕ} (live : Live B) (row : B%288=82) (d : ℕ) : old d=old B ↔ d=B := by
  constructor
  · intro equal
    by_cases good : Live d ∧ d%288=82
    · exact (read good.1 good.2).symm.trans ((congrArg (restore K) equal).trans (read live row))
    · have div:=nonrow good
      rw [equal] at div
      exact (WalletPriceRecovery.not_divisible key row (profile live row) div).elim
  · rintro rfl;rfl

def Paired (x y : ℕ) : Prop :=
  (Meets x y ∧ Meets (9*x-1) (9*y-1)) ∨ (Meets x (9*y-1) ∧ Meets (9*x-1) y)

theorem minimum {h : ℕ} (src : Source h) {d : ℕ} (pos : 0<d) (row : d%9=1)
    (other : d≠parent h) (paired : Paired (parent h) d) : old (parent h)<old d := by
  have distinct : old d≠old (parent h) := fun e=>other ((singleton (live_of_guard src.guard) (by unfold parent;omega) d).mp e)
  rcases lt_or_gt_of_ne distinct with cheap|done
  · exfalso
    apply src.crossed
    rcases paired with p|p
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d,pos,row,cheap,p.1,p.2⟩)))
    · exact Or.inr ⟨d,pos,row,cheap,p.1,p.2⟩
  · exact done

theorem pair_symm {a b : ℕ} (p : Paired a b) : Paired b a := by
  have flip {x y : ℕ} (e : Meets x y) : Meets y x := by
    obtain ⟨i,j,eq⟩:=e;exact ⟨j,i,eq.symm⟩
  rcases p with p|p
  · exact .inl ⟨flip p.1,flip p.2⟩
  · exact .inr ⟨flip p.2,flip p.1⟩

theorem unique_source {h k : ℕ} (s : Source h) (t : Source k)
    (same : Paired (parent h) (parent k)) : h=k := by
  by_contra neq
  have ne : parent h≠parent k := by unfold parent;omega
  have l:=minimum s (by unfold parent;omega) (by unfold parent;omega) ne.symm same
  have r:=minimum t (by unfold parent;omega) (by unfold parent;omega) ne (pair_symm same)
  omega
#print axioms read
#print axioms singleton
#print axioms minimum
#print axioms unique_source
end CollatzConjecture.WalletOriginalPriceInverse
