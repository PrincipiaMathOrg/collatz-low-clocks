import Collatz.Ledger.OddMergerObstruction

/-! # A meeting in the original binary observation window fixes a whole residue class

A synchronous ordinary meeting of B and 9B−1 by time log₂(B)+1 forces
exactly two more odd steps on the lower arm. It persists at the same clock
throughout the dyadic class. All earlier synchronous meeting decisions
are preserved on upward translations by that dyadic period.
-/
namespace CollatzConjecture.OriginalMeetingCylinder

open Function
local notation "T" => shortcutStep

def Sync (B n : ℕ) : Prop := T^[n] B=T^[n] (9*B-1)

private theorem upper_block (n x : ℕ) :
    2^n*T^[n] x < shortcutSlope n x*(x+2^n) := by
  let m:=2^n
  have mp : 0 < m := by dsimp only [m];positivity
  have remainder:=Nat.mod_lt x mp
  have whole:=Nat.mod_add_div x m
  have l : x < m*(x/m+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have u := (shortcutIterate_lt_slope_mul_iff n x (x/m+1)).mpr l
  have cap : m*(x/m+1) ≤ x+m := by rw [Nat.mul_add,Nat.mul_one];omega
  calc 2^n*T^[n] x < m*(shortcutSlope n x*(x/m+1)) := Nat.mul_lt_mul_of_pos_left u mp
       _ = shortcutSlope n x*(m*(x/m+1)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ cap

/-- The width of the original physical window suffices for the affine
coefficient of the two arms to agree at any synchronous meeting. -/
theorem odd_counts {B n : ℕ} (positive : 0 < B) (clock : 2^n ≤ 2*B) (hit : Sync B n) :
    shortcutOddCount n B=shortcutOddCount n (9*B-1)+2 := by
  let U:=9*B-1
  let a:=shortcutSlope n B
  let b:=shortcutSlope n U
  let m:=2^n
  let z:=T^[n] B
  have result : T^[n] U=z := hit.symm
  have ap : 0 < a := shortcutSlope_pos n B
  have bp : 0 < b := shortcutSlope_pos n U
  have mp : 0 < m := by dsimp only [m];positivity
  have bl : a*B ≤ m*z := shortcutSlope_mul_le_shortcutIterate n B
  have bh : m*z < a*(B+m) := upper_block n B
  have ul : b*U ≤ m*z := by simpa only [result] using shortcutSlope_mul_le_shortcutIterate n U
  have uh : m*z < b*(U+m) := by simpa only [result] using upper_block n U
  have high : a < 27*b := by
    have room : U+m ≤ 27*B := by dsimp only [U,m];omega
    exact Nat.lt_of_mul_lt_mul_right (calc a*B < b*(U+m) := bl.trans_lt uh
      _ ≤ b*(27*B) := Nat.mul_le_mul_left _ room
      _ = (27*b)*B := by ring)
  have low : 3*b < a := by
    by_cases edge : m=2*B
    · have lowBlock : z < a*1 := (shortcutIterate_lt_slope_mul_iff n B 1).mpr (by change B < m*1;omega)
      have highBlock : b*4 ≤ z := by
        by_contra! below
        have y : T^[n] U < b*4 := result ▸ below
        have h := (shortcutIterate_lt_slope_mul_iff n U 4).mp y
        change U < m*4 at h
        dsimp only [U] at h;omega
      omega
    · have room : 3*(B+m) ≤ U := by dsimp only [U,m] at *;omega
      by_contra! wrong
      have bound : a*(B+m) ≤ b*U := calc
        _ ≤ (3*b)*(B+m) := Nat.mul_le_mul_right _ wrong
        _ = b*(3*(B+m)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ room
      exact (ul.trans_lt bh).not_ge bound
  have first : 3^(shortcutOddCount n U+1) < 3^shortcutOddCount n B := by
    dsimp only [a,b] at low
    simpa only [pow_succ,shortcutSlope_eq_three_pow,Nat.mul_comm] using low
  have last : 3^shortcutOddCount n B < 3^(shortcutOddCount n U+3) := by
    dsimp only [a,b] at high
    rw [pow_add];simpa only [shortcutSlope_eq_three_pow,show (3:ℕ)^3=27 by decide,Nat.mul_comm] using high
  have f:=(Nat.pow_lt_pow_iff_right (by decide : 1 < (3:ℕ))).mp first
  have l:=(Nat.pow_lt_pow_iff_right (by decide : 1 < (3:ℕ))).mp last
  change shortcutOddCount n B=shortcutOddCount n U+2
  omega

private theorem upper_shift {B : ℕ} (bp : 0 < B) (m t : ℕ) :
    9*(B+m*t)-1=9*B-1+m*(9*t) := by
  rw [Nat.mul_add,show 9*(m*t)=m*(9*t) by ring];omega

private theorem coefficient {B n : ℕ} (bp : 0 < B) (clock : 2^n ≤ 2*B) (hit : Sync B n) :
    shortcutSlope n B=9*shortcutSlope n (9*B-1) := by
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,odd_counts bp clock hit,pow_add];ring

/-- A synchronous meeting at a single physical input is equivalent to one
at any upward shift by the clock's period. This includes the converse. -/
theorem translate {B n : ℕ} (bp : 0 < B) (clock : 2^n ≤ 2*B) (t : ℕ) :
    Sync (B+2^n*t) n ↔ Sync B n := by
  have form:=upper_shift bp (2^n) t
  have shifted : Sync (B+2^n*t) n ↔
      T^[n] B+shortcutSlope n B*t=T^[n] (9*B-1)+shortcutSlope n (9*B-1)*(9*t) := by
    unfold Sync;rw [form,shortcutIterate_add_pow,shortcutIterate_add_pow]
  constructor
  · intro hit
    have slopes:=coefficient (B:=B+2^n*t) (by omega) (by omega) hit
    rw [form,shortcutSlope_add_pow,shortcutSlope_add_pow] at slopes
    have e:=shifted.mp hit
    rw [slopes,show 9*shortcutSlope n (9*B-1)*t=shortcutSlope n (9*B-1)*(9*t) by ring] at e
    exact Nat.add_right_cancel e
  · intro hit
    apply shifted.mpr
    rw [coefficient bp clock hit,show 9*shortcutSlope n (9*B-1)*t=shortcutSlope n (9*B-1)*(9*t) by ring]
    exact congrArg (·+shortcutSlope n (9*B-1)*(9*t)) hit

/-- Every earlier synchronous meeting decision, including the first one,
is constant on the dyadic class above the original input. -/
theorem window {B n : ℕ} (bp : 0 < B) (clock : n ≤ B.log2+1) (t : ℕ) (i : ℕ) (early : i ≤ n) :
    Sync (B+2^n*t) i ↔ Sync B i := by
  have full : 2^n ≤ 2*B := calc
    _ ≤ 2^(B.log2+1) := Nat.pow_le_pow_right (by decide) clock
    _ = 2*2^B.log2 := by rw [pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_log2 bp.ne').mp le_rfl)
  have limit:=(Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) early).trans full
  have split : 2^n=2^i*2^(n-i) := by rw [←pow_add,show i+(n-i)=n by omega]
  rw [split,Nat.mul_assoc]
  exact translate bp limit _

#print axioms odd_counts
#print axioms translate
#print axioms window
end CollatzConjecture.OriginalMeetingCylinder
