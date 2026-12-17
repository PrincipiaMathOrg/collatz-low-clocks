import Collatz.Community.Ledger.Row314FloorTowerTransfer
import Collatz.Community.Ledger.ThreeRowDenseMergers

namespace CollatzConjecture.Row314DenseFloorLower

open Function
open ThreeRow224Price (Live)
open private even_steps floor_ball_of_mods solve_mod_coprime from
  Collatz.Community.Ledger.Row314FloorTowerTransfer

private theorem iterate_bound (d b : ℕ) : shortcutStep^[d] b ≤ 2^d*b := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply', pow_succ']
    have step (x : ℕ) : shortcutStep x ≤ 2*x := by
      unfold shortcutStep
      split
      · omega
      · omega
    exact (step _).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 ih)

private theorem reset (w : ℕ) :
    let n := 550+1024*w
    let y := 19269807793+2^38*n
    let c := 1005904+3^15*n
    shortcutStep^[38] y = c ∧ 0 < c ∧ c ≤ y ∧
      c % 1024 = 818 ∧ c % 14348907 = 1005904 := by
  dsimp only
  refine ⟨Row314FloorTowerTransfer.word_W0 _, by omega, ?_, ?_, ?_⟩
  · norm_num
    omega
  · rw [show 1005904+3^15*(550+1024*w) = (1005904+3^15*550)+1024*(3^15*w) by ring,
      Nat.add_mul_mod_self_left]
    decide
  · change (1005904+14348907*(550+1024*w))%14348907 = 1005904
    rw [Nat.add_mul_mod_self_left]

/-- Every positive arithmetic progression of odd cofactor slope contains a
dyadic refinement with a single lower clock and a strictly smaller Floor Ball 1 donor. -/
theorem dense_lower (d A b : ℕ) (odd : Odd A) (pos : 0 < b) :
    ∃ r e m : ℕ, ∀ v : ℕ,
      let B := b+2^d*A*(r+2^e*v)
      let c := shortcutStep^[m] B
      0 < c ∧ 2*c < B ∧ c%9=1 ∧ c%2304=2098 ∧ c%1024=818 ∧
      (∃ s : ℕ, c=82+288*(127+288*s) ∧ s%3^11=95159) ∧ Live c := by
  let L := d+2
  let R : ℕ := 2^(L+48)
  let X := shortcutStep^[d] b
  let H := 3^(shortcutOddCount d b)*A
  let Y : ℕ := 2^L*(19269807793+2^38*550)
  let Z := Y+R-X%R
  have HR : 0 < H*R := by
    have hp : 0 < A := by obtain ⟨w,h⟩ := odd; omega
    dsimp [H,R]; positivity
  have Rpos : 0 < R := by dsimp [R]; positivity
  have Hodd : Odd H := (show Odd ((3:ℕ) ^ shortcutOddCount d b) from
    (by decide : Odd (3:ℕ)).pow).mul odd
  have cop : Nat.Coprime H R := Hodd.coprime_two_right.pow_right _
  obtain ⟨r,_,hr⟩ := solve_mod_coprime Rpos cop (target:=Z)
  have startCongruence : (X+H*r)%R = Y%R := by
    have eq : X+Z = R*(X/R+1)+Y := by
      have hd := Nat.div_add_mod X R
      have hm := Nat.mod_lt X Rpos
      dsimp [Z]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc
      (X+H*r)%R = (X+Z)%R := by rw [Nat.add_mod X (H*r),hr,← Nat.add_mod]
      _ = Y%R := by rw [eq,Nat.add_comm,Nat.add_mul_mod_self_left]
  let x := X+H*(r+R*Y)
  have xlarge : Y ≤ x := by
    calc
      Y ≤ (H*R)*Y := by simpa using Nat.mul_le_mul_right Y HR
      _ ≤ x := by dsimp [x]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have xmod : Y % R = x % R := by
    rw [show x = (X+H*r)+R*(H*Y) by dsimp [x]; ring,
      Nat.add_mul_mod_self_left,startCongruence]
  obtain ⟨w0,hw0⟩ := (Nat.modEq_iff_dvd' xlarge).mp xmod
  have xeq : x = Y+R*w0 := by omega
  refine ⟨r+R*Y,L+48,(38+L)+d,fun v => ?_⟩
  let B := b+2^d*A*((r+R*Y)+R*v)
  let w := w0+H*v
  let y := 19269807793+2^38*(550+1024*w)
  let C := 1005904+3^15*(550+1024*w)
  have first : shortcutStep^[d] B = 2^L*y := by
    have eq : B = b+2^d*(A*((r+R*Y)+R*v)) := by dsimp [B]; ring
    rw [eq,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
    have mid : shortcutStep^[d] b+3^(shortcutOddCount d b)*(A*(r+R*Y+R*v)) = x+R*(H*v) := by
      dsimp [x,X,H]; ring
    rw [mid,xeq,Nat.add_assoc,← Nat.mul_add]
    dsimp [Y,y,w,R]
    rw [pow_add (2:ℕ) L 48]
    norm_num
    ring
  have hc : shortcutStep^[(38+L)+d] B = C := by
    rw [iterate_add_apply,first,iterate_add_apply,even_steps]
    exact (reset w).1
  obtain ⟨_,cp,cle,mod2,mod3⟩ := reset w
  have small : 2*C < B := by
    have bd := iterate_bound d B
    rw [first,show 2^L*y = 2^d*(4*y) by dsimp [L]; rw [pow_add]; norm_num; ring] at bd
    have le : 4*y ≤ B := Nat.le_of_mul_le_mul_left bd (by positivity)
    have bp : 0 < B := by dsimp [B]; omega
    change C ≤ y at cle
    omega
  obtain ⟨unit,row,ball,live⟩ := floor_ball_of_mods C mod2 mod3
  change 0 < shortcutStep^[(38+L)+d] B ∧ 2*shortcutStep^[(38+L)+d] B < B ∧ _
  rw [hc]
  exact ⟨cp,small,unit,row,mod2,ball,live⟩

#print axioms dense_lower

end CollatzConjecture.Row314DenseFloorLower
