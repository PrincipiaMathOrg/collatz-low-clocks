import Collatz.Community.Ledger.MixedParityClock
namespace CollatzConjecture.FundedPopulationPadding
open Function MixedParityEnergy
set_option maxHeartbeats 1700000
theorem padded {a₀ p₀ q n h j pad v d b c : ℕ} (clock : j≤120*n) (jh : j ≤ h) (endTime : h ≤ j+pad) (vp : 0 < v) (pp : 0 < p₀)
    (origin : b+d=2^(a₀+48*n)*v) (cheap : (2:ℕ)^(a₀+pad)≤3^(p₀-1))
    (gap : q+2*n+pad+3≤p₀+48*n) (money : 2^h≤3^q*v)
    (lo : shortcutStep^[a₀+48*n] b+1=3^(p₀+48*n)*v)
    (hi : shortcutStep^[a₀+48*n] (9*b-1)+c=3^q*v)
    (sl : |score j (shortcutStep^[a₀+48*n] b)|≤2*n)
    (su : |score j (shortcutStep^[a₀+48*n] (9*b-1))|≤2*n) :
    b ≤ shortcutStep^[a₀+48*n+h] b ∧ shortcutStep^[a₀+48*n+h] (9*b-1)+1 < shortcutStep^[a₀+48*n+h] b := by
  let l:=shortcutStep^[a₀+48*n] b
  let u:=shortcutStep^[a₀+48*n] (9*b-1)
  let ol:=shortcutOddCount h l
  let ou:=shortcutOddCount h u
  let p:=p₀+48*n
  change l+1=3^p*v at lo
  change u+c=3^q*v at hi
  have distL:=MixedParityEnergy.distance j (h-j) l
  have distU:=MixedParityEnergy.distance j (h-j) u
  rw [Nat.add_sub_of_le jh] at distL distU
  rw [abs_le] at sl su distL distU
  let jl:=shortcutOddCount j l
  let ju:=shortcutOddCount j u
  change -(2*(n:ℤ))≤2*(jl:ℤ)-j ∧ 2*(jl:ℤ)-j≤2*n at sl
  change -(2*(n:ℤ))≤2*(ju:ℤ)-j ∧ 2*(ju:ℤ)-j≤2*n at su
  change -((h-j:ℕ):ℤ)≤(2*(ol:ℤ)-h)-(2*(jl:ℤ)-j) ∧
    (2*(ol:ℤ)-h)-(2*(jl:ℤ)-j)≤((h-j:ℕ):ℤ) at distL
  change -((h-j:ℕ):ℤ)≤(2*(ou:ℤ)-h)-(2*(ju:ℤ)-j) ∧
    (2*(ou:ℤ)-h)-(2*(ju:ℤ)-j)≤((h-j:ℕ):ℤ) at distU
  have relative : ou ≤ ol+2*n+pad := by omega
  have s:=MixedParityClock.scale clock (by omega : j≤2*ol+2*n)
  have pow : (2:ℕ)^(a₀+48*n+h)≤3^(p-1+ol) := by
    have le:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (by omega : a₀+48*n+h≤a₀+pad+(48*n+j))
    rw [pow_add (2:ℕ) (a₀+pad) (48*n+j)] at le
    rw [show p-1+ol=p₀-1+(48*n+ol) by dsimp [p];omega,pow_add (3:ℕ) (p₀-1) (48*n+ol)]
    exact le.trans (Nat.mul_le_mul cheap s)
  have pos : 0<(3:ℕ)^(p-1)*v := by positivity
  have base : 3^(p-1)*v≤l := by
    rw [show p=p-1+1 by dsimp [p];omega,pow_succ] at lo
    rw [show 3^(p-1)*3*v=3*(3^(p-1)*v) by ring] at lo
    omega
  have lower : 3^(p-1+ol)*v≤2^h*shortcutStep^[h] l := calc
    _ = 3^ol*(3^(p-1)*v) := by rw [pow_add];ring
    _ ≤ 3^ol*l := Nat.mul_le_mul_left _ base
    _ ≤ _ := by simpa only [shortcutSlope_eq_three_pow] using shortcutSlope_mul_le_shortcutIterate h l
  have low : 2^h*b≤2^h*shortcutStep^[h] l := by
    apply le_trans _ lower
    have f:=Nat.mul_le_mul_left (2^h) (by omega : b≤2^(a₀+48*n)*v)
    rw [←Nat.mul_assoc,←pow_add,Nat.add_comm h (a₀+48*n)] at f
    exact f.trans (Nat.mul_le_mul_right _ pow)
  have top : u+2^h≤3^(q+1)*v := by rw [pow_succ,show 3^q*3*v=3*(3^q*v) by ring];omega
  have room:=Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) (by dsimp [p];omega : ou+(q+1)<p-1+ol)
  have high : 2^h*(shortcutStep^[h] u+1)<2^h*shortcutStep^[h] l := by
    apply lt_of_lt_of_le _ lower
    apply lt_of_le_of_lt (MixedParityClock.upper u h)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left (3^ou) top)
    rw [←Nat.mul_assoc,←pow_add]
    exact Nat.mul_lt_mul_of_pos_right room vp
  rw [Nat.add_comm (a₀+48*n) h,iterate_add_apply _ h (a₀+48*n) b,iterate_add_apply _ h (a₀+48*n) (9*b-1)]
  exact ⟨Nat.le_of_mul_le_mul_left low (Nat.two_pow_pos _),Nat.lt_of_mul_lt_mul_left high⟩


#print axioms padded
end CollatzConjecture.FundedPopulationPadding
