import Collatz.Community.Ledger.MixedParityEnergy
import Collatz.Community.Ledger.ExactGateReflection
import Collatz.Ledger.ShortcutBlockTransport
namespace CollatzConjecture.MixedParityClock
open Function MixedParityEnergy
set_option maxHeartbeats 1500000

theorem scale {h n o : ℕ} (clock : h≤120*n) (odds : h≤2*o+2*n) :
    (2:ℕ)^(48*n+h)≤3^(48*n+o) := by
  have step:=Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^168≤3^107) n
  rw [←pow_mul,←pow_mul] at step
  by_cases high : 59*n≤o
  · exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 48*n+h≤168*n)).trans
      (step.trans (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega)))
  let d:=59*n-o
  have f : (2:ℕ)^(48*n+h)*3^d ≤ 2^(168*n) := calc
    _ ≤ 2^(48*n+h)*4^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(48*n+h+2*d) := by rw [pow_add (2:ℕ) (48*n+h) (2*d),pow_mul (2:ℕ) 2 d];rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp [d];omega)
  have g : (3:ℕ)^(107*n)=3^(48*n+o)*3^d := by rw [←pow_add];congr 1;dsimp [d];omega
  exact Nat.le_of_mul_le_mul_right ((f.trans step).trans_eq g) (by positivity : 0<(3:ℕ)^d)

theorem upper (y h : ℕ) : 2^h*(shortcutStep^[h] y+1)≤3^(shortcutOddCount h y)*(y+2^h) := by
  let m:=2^h
  have p : 0 < m := Nat.two_pow_pos _
  have bound:= (shortcutIterate_lt_slope_mul_iff h y (y/m+1)).mpr (Nat.lt_mul_div_succ y p)
  rw [shortcutSlope_eq_three_pow] at bound
  have endB:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt bound)
  rw [show m*(3^shortcutOddCount h y*(y/m+1))=3^shortcutOddCount h y*(m*(y/m)+m) by ring] at endB
  exact endB.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le y m) m))

theorem suffix {a₀ p₀ q n h v d b c : ℕ} (clock : h≤120*n) (vp : 0 < v) (pp : 0 < p₀)
    (origin : b+d=2^(a₀+48*n)*v) (cheap : (2:ℕ)^a₀≤3^(p₀-1))
    (gap : q+2*n+3≤p₀+48*n) (half : 2^(120*n)≤2*v)
    (lo : shortcutStep^[a₀+48*n] b+1=3^(p₀+48*n)*v)
    (hi : shortcutStep^[a₀+48*n] (9*b-1)+c=3^q*v)
    (sl : |score h (shortcutStep^[a₀+48*n] b)|≤2*n)
    (su : |score h (shortcutStep^[a₀+48*n] (9*b-1))|≤2*n) :
    b ≤ shortcutStep^[a₀+48*n+h] b ∧ shortcutStep^[a₀+48*n+h] (9*b-1)+1 < shortcutStep^[a₀+48*n+h] b := by
  let l:=shortcutStep^[a₀+48*n] b
  let u:=shortcutStep^[a₀+48*n] (9*b-1)
  let ol:=shortcutOddCount h l
  let ou:=shortcutOddCount h u
  let p:=p₀+48*n
  change l+1=3^p*v at lo
  change u+c=3^q*v at hi
  rw [abs_le] at sl su
  change -(2*(n:ℤ))≤2*(ol:ℤ)-h ∧ 2*(ol:ℤ)-h≤2*n at sl
  change -(2*(n:ℤ))≤2*(ou:ℤ)-h ∧ 2*(ou:ℤ)-h≤2*n at su
  have s:=scale clock (by omega : h≤2*ol+2*n)
  have pow : (2:ℕ)^(a₀+48*n+h)≤3^(p-1+ol) := by
    rw [show a₀+48*n+h=a₀+(48*n+h) by omega,pow_add (2:ℕ) a₀ (48*n+h),
      show p-1+ol=p₀-1+(48*n+ol) by dsimp [p];omega,pow_add (3:ℕ) (p₀-1) (48*n+ol)]
    exact Nat.mul_le_mul cheap s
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
  have hpow:=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) clock).trans half
  have unit:=Nat.le_mul_of_pos_left v (by positivity : 0<(3:ℕ)^q)
  have top : u+2^h≤3^(q+1)*v := by rw [pow_succ,show 3^q*3*v=3*(3^q*v) by ring];omega
  have room:=Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) (by dsimp [p];omega : ou+(q+1)<p-1+ol)
  have high : 2^h*(shortcutStep^[h] u+1)<2^h*shortcutStep^[h] l := by
    apply lt_of_lt_of_le _ lower
    apply lt_of_le_of_lt (upper u h)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left (3^ou) top)
    rw [←Nat.mul_assoc,←pow_add]
    exact Nat.mul_lt_mul_of_pos_right room vp
  rw [Nat.add_comm (a₀+48*n) h,iterate_add_apply _ h (a₀+48*n) b,iterate_add_apply _ h (a₀+48*n) (9*b-1)]
  exact ⟨Nat.le_of_mul_le_mul_left low (Nat.two_pow_pos _),Nat.lt_of_mul_lt_mul_left high⟩

#print axioms scale
#print axioms upper
#print axioms suffix
end CollatzConjecture.MixedParityClock
