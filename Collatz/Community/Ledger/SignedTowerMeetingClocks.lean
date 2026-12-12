import Collatz.Community.Ledger.ExpandingPeriodThreeClockSupport

/-! Independent ordinary clocks for positive lifts of two signed trajectories.
An explicit pair gives a growing meeting time for a canonical sparse tower query. -/
namespace CollatzConjecture.SignedTowerMeetingClocks

open Function
open ThreeXMinusOneFiniteCheck (C)
open TriplingSignedEvenBudget (evens magnitude_replay)
open TowerJumpIsCollatz (ss_even ss_odd)
open private same_two_exponent evens_add from Collatz.Community.Ledger.ExpandingPeriodThreeClockSupport

private theorem replay {a p D u i : ℕ} (pos : a < 2^D*u*p) (hi : i ≤ D) :
    shortcutStep^[i] (2^D*u*p-a)+C^[i] a = (p*3^(i-evens i a))*2^(D-i)*u := by
  let v := 2^(D-i)*u*p
  have mass : 2^i*v=2^D*u*p := by
    dsimp [v]
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  obtain ⟨bound, eq, _⟩ := magnitude_replay (show a < 2^i*v by rwa [mass])
  rw [mass] at eq
  rw [eq,Nat.sub_add_cancel bound.le]
  dsimp [v]
  ring

private theorem coefficients_eq {u p q x y : ℕ}
    (left : x < y+u) (right : y < x+u) (eq : p*u+y=q*u+x) : p=q := by
  rcases lt_trichotomy p q with before | same | after
  · have large := Nat.mul_le_mul_right u (Nat.succ_le_of_lt before)
    rw [Nat.succ_mul] at large
    omega
  · exact same
  · have large := Nat.mul_le_mul_right u (Nat.succ_le_of_lt after)
    rw [Nat.succ_mul] at large
    omega

/-- A displacement larger than the difference of the signed centers rules out
any cancellation between different ordinary affine coefficients. -/
theorem signed_lift_iff {a b p r D u i j : ℕ} (hp : Odd p) (hr : Odd r)
    (left : a < 2^D*u*p) (right : b < 2^D*u*r) (hi : i ≤ D) (hj : j ≤ D)
    (left_gap : C^[i] a < C^[j] b+u) (right_gap : C^[j] b < C^[i] a+u) :
    shortcutStep^[i] (2^D*u*p-a)=shortcutStep^[j] (2^D*u*r-b) ↔
      i=j ∧ C^[i] a=C^[j] b ∧ p*3^(i-evens i a)=r*3^(j-evens j b) := by
  have l := replay left hi
  have h := replay right hj
  constructor
  · intro meet
    have masses : ((p*3^(i-evens i a))*2^(D-i))*u+C^[j] b =
        ((r*3^(j-evens j b))*2^(D-j))*u+C^[i] a := by omega
    have same := coefficients_eq left_gap right_gap masses
    have odd3 : Odd (3:ℕ) := by decide
    have powers := same_two_exponent (hp.mul odd3.pow) (hr.mul odd3.pow) same
    have clocks : i=j := by omega
    have centers : C^[i] a=C^[j] b := by rw [same] at masses; omega
    have coefficients : p*3^(i-evens i a)=r*3^(j-evens j b) := by
      rw [powers] at same
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2:ℕ)^(D-j)) same
    exact ⟨clocks,centers,coefficients⟩
  · rintro ⟨rfl, centers, coefficients⟩
    rw [centers, coefficients] at l
    omega

abbrev depth (m : ℕ) : ℕ := 15+3*m
abbrev displacement (m u : ℕ) : ℕ := 3^(7+2*m)*u

private def magnitudes : Finset ℕ :=
  {108,54,27,40,20,10,5,7,322,161,241,361,541,811,1216,608,304,152,76,38,19,28,14}

private theorem magnitude_bound {a : ℕ} (start : a=108 ∨ a=322) (i : ℕ) : C^[i] a ≤ 1216 := by
  have init : a ∈ magnitudes := by rcases start with rfl | rfl <;> decide +kernel
  have closed : ∀ b ∈ magnitudes, C b ∈ magnitudes := by decide +kernel
  have bound : ∀ b ∈ magnitudes, b ≤ 1216 := by decide +kernel
  have member (j : ℕ) : C^[j] a ∈ magnitudes := by
    induction j with
    | zero => exact init
    | succ j ih => rw [iterate_succ_apply']; exact closed _ ih
  exact bound _ (member i)

private theorem signed_laps {a : ℕ} (phase : a=5 ∨ a=7) (m : ℕ) :
    C^[3*m] a=a ∧ evens (3*m) a=m := by
  have one : C^[3] a=a ∧ evens 3 a=1 := by rcases phase with rfl | rfl <;> decide +kernel
  induction m with
  | zero => simp [evens]
  | succ m ih =>
    rw [Nat.mul_succ,evens_add,iterate_add_apply,one.1,ih.1,ih.2,one.2]
    exact ⟨rfl,rfl⟩

private theorem checkpoint {a z e : ℕ} (arrives : C^[15] a=z) (clocks : evens 15 a=e)
    (phase : z=5 ∨ z=7) (m : ℕ) : C^[depth m] a=z ∧ evens (depth m) a=e+m := by
  have lap := signed_laps phase m
  constructor
  · rw [depth,add_comm 15 _,iterate_add_apply,arrives,lap.1]
  · rw [depth,evens_add,arrives,clocks,lap.2]

private theorem left_checkpoint (m : ℕ) : C^[depth m] 108=5 ∧ evens (depth m) 108=8+m :=
  checkpoint (by decide +kernel) (by decide +kernel) (Or.inl rfl) m

private theorem right_checkpoint (m : ℕ) : C^[depth m] 322=7 ∧ evens (depth m) 322=9+m :=
  checkpoint (by decide +kernel) (by decide +kernel) (Or.inr rfl) m

private theorem tail (z : ℕ) :
    shortcutStep^[4] (16*z+10)=3*z+2 ∧ shortcutStep^[4] (16*z+8)=3*z+2 ∧
      shortcutStep^[3] (16*z+10) ≠ shortcutStep^[3] (16*z+8) := by
  have l1 : shortcutStep (16*z+10)=8*z+5 := by rw [ss_even _ (by omega)]; omega
  have l2 : shortcutStep (8*z+5)=12*z+8 := by rw [ss_odd _ (by omega)]; omega
  have l3 : shortcutStep (12*z+8)=6*z+4 := by rw [ss_even _ (by omega)]; omega
  have l4 : shortcutStep (6*z+4)=3*z+2 := by rw [ss_even _ (by omega)]; omega
  have r1 : shortcutStep (16*z+8)=8*z+4 := by rw [ss_even _ (by omega)]; omega
  have r2 : shortcutStep (8*z+4)=4*z+2 := by rw [ss_even _ (by omega)]; omega
  have r3 : shortcutStep (4*z+2)=2*z+1 := by rw [ss_even _ (by omega)]; omega
  have r4 : shortcutStep (2*z+1)=3*z+2 := by rw [ss_odd _ (by omega)]; omega
  constructor
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16*z+10))))=3*z+2
    rw [l1,l2,l3,l4]
  constructor
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16*z+8))))=3*z+2
    rw [r1,r2,r3,r4]
  · change shortcutStep (shortcutStep (shortcutStep (16*z+10))) ≠
      shortcutStep (shortcutStep (shortcutStep (16*z+8)))
    rw [l1,l2,l3,r1,r2,r3]
    omega

/-- The canonical tower arms first meet synchronously after `depth m+4`.
No pair of independent clocks through `depth m` can meet. -/
theorem canonical_meeting {m u c : ℕ} (large : 1217 ≤ u)
    (address : c+107=2^(depth m)*u) (phase : displacement m u%16=15) :
    (shortcutStep^[depth m+4] (c-1)=3*(displacement m u/16)+2 ∧
      shortcutStep^[depth m+4] (3*c-1)=3*(displacement m u/16)+2) ∧
    (∀ t < depth m+4, shortcutStep^[t] (c-1) ≠ shortcutStep^[t] (3*c-1)) ∧
    (∀ i j, i ≤ depth m → j ≤ depth m → shortcutStep^[i] (c-1) ≠ shortcutStep^[j] (3*c-1)) := by
  have mass : u ≤ 2^(depth m)*u := Nat.le_mul_of_pos_left _ (by positivity)
  have left_pos : 108 < 2^(depth m)*u*1 := by omega
  have right_pos : 322 < 2^(depth m)*u*3 := by omega
  have left : c-1=2^(depth m)*u*1-108 := by omega
  have right : 3*c-1=2^(depth m)*u*3-322 := by omega
  have lx := replay left_pos (le_rfl : depth m ≤ depth m)
  have ry := replay right_pos (le_rfl : depth m ≤ depth m)
  have lCount : depth m-(8+m)=7+2*m := by dsimp [depth]; omega
  have rCount : depth m-(9+m)=6+2*m := by dsimp [depth]; omega
  rw [←left,(left_checkpoint m).1,(left_checkpoint m).2,lCount,Nat.sub_self,pow_zero,mul_one,one_mul] at lx
  rw [←right,(right_checkpoint m).1,(right_checkpoint m).2,rCount,Nat.sub_self,pow_zero,mul_one,
    ←pow_succ',show 6+2*m+1=7+2*m by omega] at ry
  let z := displacement m u/16
  have q : displacement m u=16*z+15 := by dsimp [z]; omega
  change shortcutStep^[depth m] (c-1)+5=displacement m u at lx
  change shortcutStep^[depth m] (3*c-1)+7=displacement m u at ry
  have lEnd : shortcutStep^[depth m] (c-1)=16*z+10 := by omega
  have rEnd : shortcutStep^[depth m] (3*c-1)=16*z+8 := by omega
  have left_at (k : ℕ) : shortcutStep^[depth m+k] (c-1)=shortcutStep^[k] (16*z+10) := by
    rw [add_comm (depth m),iterate_add_apply,lEnd]
  have right_at (k : ℕ) : shortcutStep^[depth m+k] (3*c-1)=shortcutStep^[k] (16*z+8) := by
    rw [add_comm (depth m),iterate_add_apply,rEnd]
  obtain ⟨finalL, finalR, penultimate⟩ := tail z
  refine ⟨⟨(left_at 4).trans finalL,(right_at 4).trans finalR⟩, ?_, ?_⟩
  · intro t before same
    have atThree := congrArg (shortcutStep^[depth m+3-t]) same
    rw [←iterate_add_apply,←iterate_add_apply,show depth m+3-t+t=depth m+3 by omega,
      left_at,right_at] at atThree
    exact penultimate atThree
  · intro i j hi hj meet
    have boundL := magnitude_bound (Or.inl rfl : (108:ℕ)=108 ∨ 108=322) i
    have boundR := magnitude_bound (Or.inr rfl : (322:ℕ)=108 ∨ 322=322) j
    rw [left,right] at meet
    obtain ⟨equal, centers, _⟩ := (signed_lift_iff (by decide : Odd (1:ℕ))
      (by decide : Odd (3:ℕ)) left_pos right_pos hi hj (by omega) (by omega)).mp meet
    subst j
    have atEnd := congrArg (C^[depth m-i]) centers
    rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel hi,
      (left_checkpoint m).1,(right_checkpoint m).1] at atEnd
    omega

#print axioms signed_lift_iff
#print axioms canonical_meeting
end CollatzConjecture.SignedTowerMeetingClocks
