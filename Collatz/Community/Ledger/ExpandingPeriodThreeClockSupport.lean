import Collatz.Community.Ledger.TriplingSignedEvenBudget

/-! Common signed replays for the physical and canonical expanding pairs. -/
namespace CollatzConjecture.ExpandingPeriodThreeClockSupport

open Function
open ThreeXMinusOneFiniteCheck (C)
open TriplingSignedEvenBudget (evens magnitude_replay)

inductive Arm
  | physicalLower | physicalUpper | towerLower | towerThree | towerNine
  deriving DecidableEq

def Arm.scale : Arm → ℕ
  | .physicalLower | .towerLower => 1
  | .towerThree => 3
  | .physicalUpper | .towerNine => 9

def Arm.center : Arm → ℕ
  | .physicalLower => 150
  | .physicalUpper => 1351
  | .towerLower => 112
  | .towerThree => 334
  | .towerNine => 1000

def Arm.lap : Arm → ℕ
  | .physicalLower | .towerThree | .towerNine => 7
  | .physicalUpper => 10
  | .towerLower => 5

def Arm.centers : Arm → Finset ℕ
  | .physicalLower => {150,75,112,56,28,14,7,10,5}
  | .physicalUpper => {1351,2026,1013,1519,2278,1139,1708,854,427,640,320,160,80,40,20,10,5,7}
  | .towerLower => {112,56,28,14,7,10,5}
  | .towerThree => {334,167,250,125,187,280,140,70,35,52,26,13,19,28,14,7,10,5}
  | .towerNine => {1000,500,250,125,187,280,140,70,35,52,26,13,19,28,14,7,10,5}

inductive Pair
  | physical | towerThree | towerNine

def Pair.lo : Pair → Arm
  | .physical => .physicalLower
  | .towerThree | .towerNine => .towerLower

def Pair.hi : Pair → Arm
  | .physical => .physicalUpper
  | .towerThree => .towerThree
  | .towerNine => .towerNine

def Pair.exit : Pair → ℕ
  | .physical => 7
  | .towerThree | .towerNine => 4

abbrev H (m : ℕ) : ℕ := 15+3*m
abbrev Q (m u : ℕ) : ℕ := 3^(7+2*m)*u

def Arm.start (a : Arm) (m u : ℕ) : ℕ := (2:ℕ)^(H m)*u*a.scale-a.center

theorem Arm.scale_pos (a : Arm) : 0 < a.scale := by cases a <;> decide
theorem Arm.scale_le (a : Arm) : a.scale ≤ 9 := by cases a <;> decide
theorem Arm.lap_le (a : Arm) : a.lap ≤ 10 := by cases a <;> decide
theorem Pair.exit_le (p : Pair) : p.exit ≤ 7 := by cases p <;> decide

private theorem Arm.scale_odd (a : Arm) : Odd a.scale := by
  apply Nat.odd_iff.mpr
  cases a <;> decide

private theorem Arm.center_le (a : Arm) : a.center ≤ 1351 := by cases a <;> decide

theorem center_lt_mass (a : Arm) (m : ℕ) {u : ℕ} (hu : 0 < u) :
    a.center < (2:ℕ)^(H m)*u*a.scale := by
  have base : (32768:ℕ) ≤ 2^(H m) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by dsimp [H]; omega : 15 ≤ H m)
  exact (a.center_le.trans_lt (by decide : (1351:ℕ)<32768)).trans_le
    (base.trans ((Nat.le_mul_of_pos_right _ hu).trans (Nat.le_mul_of_pos_right _ a.scale_pos)))

theorem pow_start (m : ℕ) : (2:ℕ)^(H m)=32768*8^m := by
  rw [H,pow_add,pow_mul]
  rfl

theorem Q_shape (m u : ℕ) : Q m u=2187*9^m*u := by
  rw [Q,pow_add,pow_mul]
  rfl

/-- The displacement at any clock through the final complete lap. -/
theorem signed_replay (a : Arm) (m : ℕ) {u i : ℕ} (hu : 0 < u) (hi : i ≤ H m) :
    shortcutStep^[i] (a.start m u)+C^[i] a.center =
      (a.scale*3^(i-evens i a.center))*2^(H m-i)*u := by
  let v := 2^(H m-i)*u*a.scale
  have mass : 2^i*v=2^(H m)*u*a.scale := by
    dsimp [v]
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  obtain ⟨pos,eq,_⟩ := magnitude_replay (show a.center < 2^i*v by rw [mass]; exact center_lt_mass a m hu)
  rw [mass,←Arm.start] at eq
  rw [eq,Nat.sub_add_cancel pos.le]
  dsimp [v]
  ring

private theorem iterates_mem (a : Arm) (i : ℕ) : C^[i] a.center ∈ a.centers := by
  have init : a.center ∈ a.centers := by cases a <;> decide +kernel
  have closed : ∀ x ∈ a.centers, C x ∈ a.centers := by cases a <;> decide +kernel
  induction i with
  | zero => exact init
  | succ i ih => rw [iterate_succ_apply']; exact closed _ ih

private theorem identify_centers (p : Pair) {x y : ℕ} (hx : x ∈ p.lo.centers)
    (hy : y ∈ p.hi.centers) (eq : x%128=y%128) : x=y := by
  have check : ∀ x ∈ p.lo.centers, ∀ y ∈ p.hi.centers, x%128=y%128 → x=y := by
    cases p <;> decide +kernel
  exact check _ hx _ hy eq

private theorem same_two_exponent {p q a b : ℕ} (oa : Odd a) (ob : Odd b)
    (eq : a*(2:ℕ)^p=b*2^q) : p=q := by
  have not_less {p q a b : ℕ} (odd : Odd a)
      (eq : a*(2:ℕ)^p=b*2^q) (strict : p < q) : False := by
    have order : p+1 ≤ q := by omega
    obtain ⟨r,qr⟩ := Nat.exists_eq_add_of_le order
    have form : q=p+(r+1) := by omega
    rw [form,pow_add,mul_left_comm b] at eq
    have rel : a=b*2^(r+1) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^p)
      rwa [mul_comm (2^p) a]
    have divisible : 2 ∣ a := by
      rw [rel,pow_succ,←mul_assoc]
      exact dvd_mul_left _ _
    have oddMod := Nat.odd_iff.mp odd
    have evenMod := Nat.dvd_iff_mod_eq_zero.mp divisible
    omega
  rcases lt_trichotomy p q with less | same | more
  · exact False.elim (not_less oa eq less)
  · exact same
  · exact False.elim (not_less ob eq.symm more)

theorem early_equal_clocks (p : Pair) (m : ℕ) {u i j : ℕ} (hu : 0 < u)
    (hi : i ≤ H m-7) (hj : j ≤ H m-7)
    (meet : shortcutStep^[i] (p.lo.start m u)=shortcutStep^[j] (p.hi.start m u)) :
    i=j := by
  have li := signed_replay p.lo m hu (by omega : i ≤ H m)
  have lj := signed_replay p.hi m hu (by omega : j ≤ H m)
  let v := shortcutStep^[j] (p.hi.start m u)
  have length : 7 ≤ H m := by dsimp [H]; omega
  have divPow {d : ℕ} (hd : d ≤ H m-7) : (128:ℕ) ∣ 2^(H m-d) :=
    Nat.pow_dvd_pow 2 (by omega : 7 ≤ H m-d)
  have r1 : v+C^[i] p.lo.center ≡ 0 [MOD 128] := by
    change shortcutStep^[j] (p.hi.start m u)+C^[i] p.lo.center ≡ 0 [MOD 128]
    rw [←meet,li]
    exact Nat.modEq_zero_iff_dvd.mpr
      (((divPow hi).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
  have r2 : v+C^[j] p.hi.center ≡ 0 [MOD 128] := by
    change shortcutStep^[j] (p.hi.start m u)+C^[j] p.hi.center ≡ 0 [MOD 128]
    rw [lj]
    exact Nat.modEq_zero_iff_dvd.mpr
      (((divPow hj).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
  have centersEq : C^[i] p.lo.center=C^[j] p.hi.center :=
    identify_centers p (iterates_mem _ _) (iterates_mem _ _) (Nat.ModEq.add_left_cancel' v (r1.trans r2.symm))
  rw [meet,centersEq,lj] at li
  have masses := Nat.eq_of_mul_eq_mul_right hu li.symm
  have odd3 : Odd (3:ℕ) := by decide
  have clocks := same_two_exponent (p.lo.scale_odd.mul odd3.pow) (p.hi.scale_odd.mul odd3.pow) masses
  omega

private theorem evens_add (i j x : ℕ) :
    evens (i+j) x=evens i x+evens j (C^[i] x) := by
  induction i generalizing x with
  | zero => simp [evens]
  | succ i ih =>
    rw [Nat.succ_add,evens,evens,iterate_succ_apply,ih,add_assoc]

private theorem Arm.enter (a : Arm) :
    C^[15] a.center=a.lap ∧ a.scale*3^(15-evens 15 a.center)=2187 ∧ evens 15 a.center ≤ 15 := by
  cases a <;> decide +kernel

private theorem Arm.lap_repeat (a : Arm) (l : ℕ) :
    C^[3*l] a.lap=a.lap ∧ evens (3*l) a.lap=l := by
  have one : C^[3] a.lap=a.lap ∧ evens 3 a.lap=1 := by cases a <;> decide +kernel
  induction l with
  | zero => simp [evens]
  | succ l ih =>
    rw [Nat.mul_succ,evens_add,iterate_add_apply,one.1,ih.1,ih.2,one.2]
    exact ⟨rfl,rfl⟩

/-- Exact orbit at the checkpoints after the entrance and a whole number of laps. -/
theorem lap_checkpoint (a : Arm) (m l : ℕ) {u : ℕ} (hu : 0 < u) (hl : l ≤ m) :
    shortcutStep^[15+3*l] (a.start m u)+a.lap=2187*9^l*8^(m-l)*u := by
  have step := signed_replay a m hu (show 15+3*l ≤ H m by dsimp [H]; omega)
  have center : C^[15+3*l] a.center=a.lap := by
    rw [add_comm 15 _,iterate_add_apply,a.enter.1,(a.lap_repeat l).1]
  have count : evens (15+3*l) a.center=evens 15 a.center+l := by
    rw [evens_add,a.enter.1,(a.lap_repeat l).2]
  have odds : 15+3*l-(evens 15 a.center+l)=(15-evens 15 a.center)+2*l := by
    have bound := a.enter.2.2
    omega
  have rest : H m-(15+3*l)=3*(m-l) := by dsimp [H]; omega
  rw [center,count,odds,rest,pow_add,pow_mul (3:ℕ) 2 l,pow_mul (2:ℕ) 3 (m-l),←mul_assoc,a.enter.2.1] at step
  exact step

#print axioms signed_replay
#print axioms early_equal_clocks
#print axioms lap_checkpoint

end CollatzConjecture.ExpandingPeriodThreeClockSupport
