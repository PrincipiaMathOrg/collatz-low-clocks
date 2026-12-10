import Collatz.Community.Ledger.Profile214ReceiptSource

/-! The ternary obstruction to short upper meetings on the receipt family. -/
namespace CollatzConjecture.Profile214ReceiptClock

open Function
open Profile214ReceiptBlocks (words clocks oddSteps)
open Profile214ReceiptSource (request old_helper_mass)
open TriplingPhysicalBitHorizonWords (offset)
open TriplingOneFamilySparseRequests (parent)
open Profile214GapThreeF6 (helper mass)

private abbrev upperParent (j : ℕ) := 9*Profile214GapThreeF6.parent j-1
private abbrev upperHelper (a : ℕ) := 9*parent request a-1
private abbrev den (u v : ℕ) := 3^(oddSteps u v+7)
private abbrev residue (u v : ℕ) :=
  2^(clocks u v)*331858+3^9*offset (words u v).lo+den u v

def bound (u v : ℕ) : ℕ :=
  2^(oddSteps u v)*3^(oddSteps u v)*(residue u v+den u v*(3^(oddSteps u v)+104))

private theorem parent_upper_add (j : ℕ) : upperParent j+103=24576*mass j := by
  dsimp [upperParent,Profile214GapThreeF6.parent,mass]
  omega

private theorem helper_upper_add {u v j a : ℕ}
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo) :
    den u v*upperHelper a+residue u v=2^(clocks u v+25)*mass j := by
  have C : 0 < 9*parent request a := by dsimp [parent,request]; omega
  have integer : upperHelper a+1=9*parent request a := by dsimp [upperHelper]; omega
  have scaled := congrArg (19683*·) eqn
  have raw := congrArg (2^(clocks u v)*·) (old_helper_mass j)
  have prod : den u v*9=(19683:ℕ)*3^(oddSteps u v) := by
    change (3:ℕ)^(oddSteps u v+7)*9=19683*3^(oddSteps u v)
    rw [show oddSteps u v+7=7+oddSteps u v by omega,pow_add]
    ring
  have upper := congrArg (den u v*·) integer
  rw [Nat.mul_add,Nat.mul_one,←mul_assoc,prod] at upper
  have two : (2:ℕ)^(clocks u v+25)=2^(clocks u v)*33554432 := by rw [pow_add]; rfl
  rw [two]
  dsimp only [residue]
  nlinarith only [scaled,raw,upper]

private theorem residue_unit (u v : ℕ) : ¬ (3:ℕ) ∣ residue u v := by
  have q0 : (3:ℕ) ∣ 3^9*offset (words u v).lo := (by decide : (3:ℕ) ∣ 3^9).trans (dvd_mul_right _ _)
  have d0 : (3:ℕ) ∣ den u v := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ oddSteps u v+7))
  have two : ¬ (3:ℕ) ∣ 2^(clocks u v) := by
    intro h
    exact (by decide : ¬ (3:ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  intro bad
  have divides : (3:ℕ) ∣ 2^(clocks u v)*331858 := by
    have proof := Nat.dvd_sub bad (dvd_add q0 d0)
    simpa only [residue,add_assoc,Nat.add_sub_cancel] using proof
  exact ((by decide : Nat.Prime 3).dvd_mul.mp divides).elim two (by decide)

private theorem short_offset (i n : ℕ) : FullHorizonOccupancy.offset i n ≤ 3^i := by
  have eq := FullHorizonOccupancy.affine_identity i n
  have b := (shortcutIterate_add_one_bounds i n).2
  rw [Nat.mul_add,Nat.mul_one,eq] at b
  have nonneg : 0 ≤ (2:ℕ)^i := Nat.zero_le _
  omega

/-- Above an explicit height bound, no two upper clocks at most the word's odd count can meet. -/
theorem upper_clocks_disjoint {u v j a : ℕ}
    (big : bound u v < mass j)
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo) :
    ∀ i ≤ oddSteps u v, ∀ k ≤ oddSteps u v,
      shortcutStep^[i] (upperParent j) ≠ shortcutStep^[k] (upperHelper a) := by
  intro i hi k hk meet
  let O := oddSteps u v
  let A := 2^i
  let B := 2^k
  let nB := upperParent j%2^i
  let nC := upperHelper a%2^k
  have dyadicB : upperParent j ≡ nB [MOD 2^i] := by simp [nB,Nat.ModEq]
  have dyadicC : upperHelper a ≡ nC [MOD 2^k] := by simp [nC,Nat.ModEq]
  let o := shortcutOddCount k nC
  let P := 3^(shortcutOddCount i nB)
  let R := 3^o
  let x := FullHorizonOccupancy.offset i nB
  let y := FullHorizonOccupancy.offset k nC
  let D := den u v
  let Z := residue u v
  let t := mass j
  let H := 2^(clocks u v+25)
  have bp : A ≤ 2^O := Nat.pow_le_pow_right (by decide) hi
  have bq : B ≤ 2^O := Nat.pow_le_pow_right (by decide) hk
  have op : shortcutOddCount i nB ≤ O := (shortcutOddCount_le _ _).trans hi
  have oq : o ≤ O := (shortcutOddCount_le _ _).trans hk
  have pp : P ≤ 3^O := Nat.pow_le_pow_right (by decide) op
  have rp : R ≤ 3^O := Nat.pow_le_pow_right (by decide) oq
  have xp : x ≤ 3^O := (short_offset _ _).trans (Nat.pow_le_pow_right (by decide) hi)
  have yp : y ≤ 3^O := (short_offset _ _).trans (Nat.pow_le_pow_right (by decide) hk)
  have eb : A*shortcutStep^[i] (upperParent j)=P*upperParent j+x := by
    simpa only [A,P,x,shortcutSlope_eq_three_pow] using FullHorizonOccupancy.affine_identity_of_modEq dyadicB
  have ec : B*shortcutStep^[k] (upperHelper a)=R*upperHelper a+y := by
    simpa only [B,R,o,y,shortcutSlope_eq_three_pow] using FullHorizonOccupancy.affine_identity_of_modEq dyadicC
  have rawB := congrArg (B*D*P*·) (parent_upper_add j)
  have rawC := congrArg (A*R*·) (helper_upper_add eqn)
  have eb' := congrArg (B*D*·) eb
  have ec' := congrArg (A*D*·) ec
  rw [meet] at eb'
  change A*R*(D*upperHelper a+Z)=A*R*(H*t) at rawC
  change B*D*P*(upperParent j+103)=B*D*P*(24576*t) at rawB
  have key : t*(D*B*P*24576)+(D*B*x+A*R*Z)=t*(A*R*H)+(A*D*y+D*B*P*103) := by
    nlinarith only [eb',ec',rawB,rawC]
  have left : D*B*x+A*R*Z ≤ bound u v := by
    calc
      _ ≤ D*2^O*3^O+2^O*3^O*Z := by gcongr
      _ ≤ _ := by
        change D*2^O*3^O+2^O*3^O*Z ≤ 2^O*3^O*(Z+D*(3^O+104))
        have extra : 1 ≤ 3^O+104 := by omega
        have dom := Nat.mul_le_mul_left (2^O*3^O*D) extra
        nlinarith only [dom]
  have right : A*D*y+D*B*P*103 ≤ bound u v := by
    calc
      _ ≤ 2^O*D*3^O+D*2^O*3^O*103 := by gcongr
      _ ≤ _ := by
        change 2^O*D*3^O+D*2^O*3^O*103 ≤ 2^O*3^O*(Z+D*(3^O+104))
        have extra : 104 ≤ 3^O+104 := by omega
        have dom := Nat.mul_le_mul_left (2^O*3^O*D) extra
        have nonneg : 0 ≤ 2^O*3^O*Z := Nat.zero_le _
        nlinarith only [dom,nonneg]
  have same := congrArg (· % t) key
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (left.trans_lt big),
    Nat.mod_eq_of_lt (right.trans_lt big)] at same
  have D_left : D ∣ D*B*x := (dvd_mul_right D B).trans (dvd_mul_right _ _)
  have D_right : D ∣ A*D*y+D*B*P*103 := by
    apply dvd_add
    · rw [mul_comm A D,mul_assoc]
      exact dvd_mul_right _ _
    · rw [mul_assoc,mul_assoc]
      exact dvd_mul_right _ _
  have D_sum : D ∣ D*B*x+A*R*Z := same.symm ▸ D_right
  have dvd : D ∣ A*R*Z := by
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub D_sum D_left
  have up : 3^(o+1) ∣ D := Nat.pow_dvd_pow 3 (by change o+1 ≤ O+7; omega)
  have hit := up.trans dvd
  change 3^(o+1) ∣ A*3^o*Z at hit
  rw [pow_succ,show A*3^o*Z=3^o*(A*Z) by ring] at hit
  have f : (3:ℕ) ∣ A*Z := Nat.dvd_of_mul_dvd_mul_left (by positivity) hit
  rcases (by decide : Nat.Prime 3).dvd_mul.mp f with even | divisible
  · exact (by decide : ¬ (3:ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow even)
  · exact residue_unit u v divisible

#print axioms upper_clocks_disjoint

end CollatzConjecture.Profile214ReceiptClock
