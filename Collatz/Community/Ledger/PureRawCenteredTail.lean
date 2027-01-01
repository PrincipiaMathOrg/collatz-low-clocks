import Collatz.Community.Ledger.PureRawOddRunTail

namespace CollatzConjecture.PureRawCenteredTail
open Function
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

/-- A centered prefix and a crossed suffix lift through any shared odd run. -/
theorem crossed (p l W I ρ F J k x z : ℕ)
    (ratioPos : 0 < ρ) (offsetPos : 0 < I) (oddF : Nat.Coprime 2 F)
    (prefixIdentity : (2:ℕ)^p ∣ W*x+I →
      shortcutStep^[p] x+1=ρ*(shortcutStep^[p] (9*x-1)+1) ∧
      (2:ℕ)^p*(shortcutStep^[p] (9*x-1)+1)=W*x+I)
    (suffix : ∀ u v : ℕ, F*u+J=(2:ℕ)^l*v →
      shortcutStep^[l] (ρ*u-1)=9*v-1 ∧ shortcutStep^[l] (u-1)=v)
    (equation : (2:ℕ)^(p+k+l)*z=(F*3^k)*(W*x+I)+J*2^(p+k)) :
    shortcutStep^[p+k+l] x=9*z-1 ∧ shortcutStep^[p+k+l] (9*x-1)=z := by
  let A : ℕ := 2^(p+k)
  let N : ℕ := W*x+I
  have centered : A*((2:ℕ)^l*z)=(F*3^k)*N+J*A := by
    unfold A N
    rw [←mul_assoc,←pow_add,equation]
  have multiples : A ∣ (F*3^k)*N+J*A := by
    rw [←centered]
    exact dvd_mul_right _ _
  have left := Nat.dvd_sub multiples (dvd_mul_left A J)
  rw [Nat.add_sub_cancel] at left
  have cop : Nat.Coprime A (F*3^k) := by
    exact (oddF.pow_left _).mul_right
      (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  obtain ⟨s,hs⟩ := cop.dvd_of_dvd_mul_left left
  have sPos : 0<s := by
    by_contra hs0
    have zero : s=0 := by omega
    rw [zero,mul_zero] at hs
    unfold N at hs
    omega
  have divPrefix : (2:ℕ)^p ∣ A := ⟨2^k,by unfold A; rw [pow_add]⟩
  have ⟨ratio,prefixHigh⟩ := prefixIdentity (divPrefix.trans ⟨s,hs⟩)
  have highCenter : shortcutStep^[p] (9*x-1)+1=2^k*s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p)
    rw [prefixHigh]
    change N=2^p*(2^k*s)
    rw [hs]
    unfold A
    rw [pow_add,mul_assoc]
  have lowCenter : shortcutStep^[p] x+1=2^k*(ρ*s) := by rw [ratio,highCenter]; ring
  have lo : shortcutStep^[p] x=2^k*(ρ*s)-1 := by omega
  have hi : shortcutStep^[p] (9*x-1)=2^k*s-1 := by omega
  let u : ℕ := 3^k*s
  have finalEquation : F*u+J=(2:ℕ)^l*z := by
    symm
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (p+k))
    rw [show (2:ℕ)^(p+k)=A from rfl,centered,hs]
    unfold u
    ring
  obtain ⟨sl,sh⟩ := suffix u z finalEquation
  have loOdd := PureCrossedOddPump.oddRun k (ρ*s) (Nat.mul_pos ratioPos sPos)
  have hiOdd := PureCrossedOddPump.oddRun k s sPos
  have lowMiddle : 3^k*(ρ*s)-1=ρ*u-1 := by unfold u; rw [mul_left_comm]
  have total : p+k+l=l+(k+p) := by omega
  constructor
  · rw [total,iterate_add_apply,iterate_add_apply,lo,loOdd,lowMiddle,sl]
  · rw [total,iterate_add_apply,iterate_add_apply,hi,hiOdd,sh]

namespace UnitEight

def clock (k : ℕ) : ℕ := 18+k
def modulus (k : ℕ) : ℕ := 2^clock k
def gain (k : ℕ) : ℕ := 3^(9+k)
def intercept (k : ℕ) : ℕ := 300708*3^k+32768*2^k

private theorem prefixIdentity (x : ℕ) (div : 32768 ∣ 2187*x+33412) :
    shortcutStep^[15] x+1=9*(shortcutStep^[15] (9*x-1)+1) ∧
      32768*(shortcutStep^[15] (9*x-1)+1)=2187*x+33412 := by
  have initial : Nat.ModEq 32768 (2187*x+33412) (2187*11252+33412) := by
    change (2187*x+33412)%32768=(2187*11252+33412)%32768
    rw [Nat.mod_eq_zero_of_dvd div]
  have phase := cancels (by decide : Nat.Coprime 32768 2187)
    (Nat.ModEq.add_right_cancel' 33412 initial)
  change x%32768=11252%32768 at phase
  let q := x/32768
  have split : 11252+32768*q=x := by
    have h := Nat.mod_add_div x 32768
    rw [show x%32768=11252 by simpa using phase] at h
    exact h
  have a := shortcutIterate_add_pow 15 11252 q
  have b := shortcutIterate_add_pow 15 101267 (9*q)
  have shape : 101267+2^15*(9*q)=9*x-1 := by rw [←split]; norm_num <;> omega
  change shortcutStep^[15] (11252+32768*q)=_ at a
  rw [split,show shortcutStep^[15] 11252=6767 by decide +kernel,
    show shortcutSlope 15 11252=19683 by decide +kernel] at a
  rw [shape,show shortcutStep^[15] 101267=751 by decide +kernel,
    show shortcutSlope 15 101267=243 by decide +kernel] at b
  rw [a,b,←split]
  constructor <;> ring

private theorem suffix (u z : ℕ) (h : 9*u+1=8*z) :
    shortcutStep^[3] (9*u-1)=9*z-1 ∧ shortcutStep^[3] (u-1)=z := by
  have rem : u%8=7 := by omega
  let q := u/8
  have split : 7+8*q=u := by
    have h := Nat.mod_add_div u 8
    rw [rem] at h
    exact h
  have zShape : z=8+9*q := by rw [←split] at h; omega
  have loShape : 9*u-1=62+8*(9*q) := by rw [←split]; omega
  have hiShape : u-1=6+8*q := by rw [←split]; omega
  rw [loShape,hiShape,zShape]
  have a := shortcutIterate_add_pow 3 62 (9*q)
  have b := shortcutIterate_add_pow 3 6 q
  change shortcutStep^[3] (62+8*(9*q))=_ at a
  change shortcutStep^[3] (6+8*q)=_ at b
  rw [show shortcutStep^[3] 62=71 by decide +kernel,show shortcutSlope 3 62=9 by decide +kernel] at a
  rw [show shortcutStep^[3] 6=8 by decide +kernel,show shortcutSlope 3 6=9 by decide +kernel] at b
  exact ⟨a.trans (by omega),b⟩

theorem contacts (k x z : ℕ) (eq : modulus k*z=gain k*x+intercept k) :
    shortcutStep^[clock k] x=9*z-1 ∧ shortcutStep^[clock k] (9*x-1)=z := by
  have hclock : clock k=15+k+3 := by unfold clock; omega
  rw [hclock]
  apply crossed 15 3 2187 33412 9 9 1 k x z (by decide) (by decide) (by decide)
    (prefixIdentity x) suffix
  rw [←hclock,←modulus,eq]
  unfold intercept gain
  rw [pow_add (3:ℕ) 9 k,pow_add (2:ℕ) 15 k]
  norm_num <;> ring

theorem interceptPhase (k : ℕ) : Nat.ModEq 9 (intercept k) (8*modulus k) := by
  let A : ℕ := 2^(15+k)
  have j : intercept k=A+9*(33412*3^k) := by
    unfold intercept A
    rw [pow_add (2:ℕ) 15 k]
    norm_num <;> ring
  have m : 8*modulus k=A+9*(7*A) := by
    unfold modulus clock A
    rw [show 18+k=(15+k)+3 by omega,pow_add]
    norm_num <;> ring
  change intercept k%9=(8*modulus k)%9
  rw [j,m,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

theorem interceptDyadic (k : ℕ) : 64 ∣ intercept k+244*gain k := by
  refine ⟨79740*3^k+512*2^k,?_⟩
  unfold intercept gain
  rw [pow_add (3:ℕ) 9 k]
  norm_num <;> ring

#print axioms crossed
#print axioms contacts
#print axioms interceptPhase
#print axioms interceptDyadic

end UnitEight
end CollatzConjecture.PureRawCenteredTail
