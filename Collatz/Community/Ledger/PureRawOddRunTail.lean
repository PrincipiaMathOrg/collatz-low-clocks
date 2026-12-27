import Collatz.Community.Ledger.PureCrossedOddPump
import Collatz.Community.Ledger.PurePeriodicPumpPurchases
import Collatz.Ledger.ShortcutBlockTransport

namespace CollatzConjecture.PureRawOddRunTail
open Function
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

def clock (k : ℕ) : ℕ := 20+k
def modulus (k : ℕ) : ℕ := 2^clock k
def gain (k : ℕ) : ℕ := 3^(9+k)
def intercept (k : ℕ) : ℕ := 298404*3^k+163840*2^k

private theorem prefixIdentity (x : ℕ) (phase : x%32768=20212) :
    shortcutStep^[15] x+1=27*(shortcutStep^[15] (9*x-1)+1) ∧
      32768*(shortcutStep^[15] (9*x-1)+1)=2187*x+33156 := by
  let q := x/32768
  have split : 20212+32768*q=x := by
    have h := Nat.mod_add_div x 32768
    rw [phase] at h
    exact h
  have a := shortcutIterate_add_pow 15 20212 q
  have b := shortcutIterate_add_pow 15 181907 (9*q)
  have shape : 181907+2^15*(9*q)=9*x-1 := by
    rw [←split]
    norm_num <;> omega
  change shortcutStep^[15] (20212+32768*q)=_ at a
  rw [split,show shortcutStep^[15] 20212=36449 by decide +kernel,
    show shortcutSlope 15 20212=59049 by decide +kernel] at a
  rw [shape,show shortcutStep^[15] 181907=1349 by decide +kernel,
    show shortcutSlope 15 181907=243 by decide +kernel] at b
  rw [a,b,←split]
  constructor <;> ring

private theorem suffix (q : ℕ) :
    shortcutStep^[5] (80+32*(27*q))=9*(1+9*q)-1 ∧
      shortcutStep^[5] (2+32*q)=1+9*q := by
  have lo := shortcutIterate_add_pow 5 80 (27*q)
  have hi := shortcutIterate_add_pow 5 2 q
  change shortcutStep^[5] (80+32*(27*q))=_ at lo
  change shortcutStep^[5] (2+32*q)=_ at hi
  rw [show shortcutStep^[5] 80=8 by decide +kernel,show shortcutSlope 5 80=3 by decide +kernel] at lo
  rw [show shortcutStep^[5] 2=1 by decide +kernel,show shortcutSlope 5 2=9 by decide +kernel] at hi
  exact ⟨lo.trans (by omega),hi⟩

/-- An exact inverse coefficient equation is sufficient for the parametric
crossed contacts. The proof derives all of the physical parity conditions. -/
theorem contacts (k x z : ℕ) (eq : modulus k*z=gain k*x+intercept k) :
    shortcutStep^[clock k] x=9*z-1 ∧ shortcutStep^[clock k] (9*x-1)=z := by
  let A : ℕ := 2^(15+k)
  let N : ℕ := 2187*x+33156
  have centered : A*(32*z)=(9*3^k)*N+5*A := by
    calc
      _ = modulus k*z := by
        unfold A modulus clock
        rw [show 20+k=15+k+5 by omega,pow_add]
        norm_num <;> ring
      _ = _ := by
        rw [eq]
        unfold gain intercept A N
        rw [pow_add (3:ℕ) 9 k,pow_add (2:ℕ) 15 k]
        norm_num <;> ring
  have multiples : A ∣ (9*3^k)*N+5*A := by
    rw [←centered]
    exact dvd_mul_right _ _
  have right : A ∣ 5*A := dvd_mul_left _ _
  have left := Nat.dvd_sub multiples right
  rw [Nat.add_sub_cancel] at left
  have cop : Nat.Coprime A (9*3^k) := by
    change Nat.Coprime (2^(15+k)) (3^2*3^k)
    rw [←pow_add]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨s,hs⟩ := cop.dvd_of_dvd_mul_left left
  have sPos : 0<s := by
    by_contra hs0
    have zero : s=0 := by omega
    rw [zero,mul_zero] at hs
    unfold N at hs
    omega
  have div15 : (32768:ℕ) ∣ A := ⟨2^k,by unfold A; rw [pow_add] <;> rfl⟩
  have initial : Nat.ModEq 32768 N (2187*20212+33156) := by
    change N%32768=(2187*20212+33156)%32768
    rw [Nat.mod_eq_zero_of_dvd (div15.trans ⟨s,hs⟩)]
  have phase := cancels (by decide : Nat.Coprime 32768 2187)
    (Nat.ModEq.add_right_cancel' 33156 initial)
  change x%32768=20212%32768 at phase
  have ⟨ratio,prefixHigh⟩ := prefixIdentity x (by simpa using phase)
  have highCenter : shortcutStep^[15] (9*x-1)+1=2^k*s := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(32768:ℕ))
    rw [prefixHigh]
    change N=32768*(2^k*s)
    rw [hs]
    unfold A
    rw [pow_add,mul_assoc] <;> rfl
  have lowCenter : shortcutStep^[15] x+1=2^k*(27*s) := by
    rw [ratio,highCenter]
    ring
  have lo : shortcutStep^[15] x=2^k*(27*s)-1 := by omega
  have hi : shortcutStep^[15] (9*x-1)=2^k*s-1 := by omega
  let u : ℕ := 3^k*s
  have exactU : 32*z=9*u+5 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (15+k))
    rw [show (2:ℕ)^(15+k)=A from rfl,centered,hs]
    unfold u
    ring
  have rem : u%32=3 := by omega
  let q := u/32
  have split : 3+32*q=u := by
    have h := Nat.mod_add_div u 32
    rw [rem] at h
    exact h
  have zShape : z=1+9*q := by omega
  have loOdd := PureCrossedOddPump.oddRun k (27*s) (by omega)
  have hiOdd := PureCrossedOddPump.oddRun k s sPos
  have lowMiddle : 3^k*(27*s)-1=80+32*(27*q) := by
    rw [show 3^k*(27*s)=27*u by unfold u; ring,←split]
    omega
  have highMiddle : 3^k*s-1=2+32*q := by change u-1=_; rw [←split]; omega
  have total : clock k=5+(k+15) := by unfold clock; omega
  obtain ⟨a,b⟩ := suffix q
  constructor
  · rw [total,iterate_add_apply,iterate_add_apply,lo,loOdd,lowMiddle,a,zShape]
  · rw [total,iterate_add_apply,iterate_add_apply,hi,hiOdd,highMiddle,b,zShape]

theorem interceptPhase (k : ℕ) : Nat.ModEq 9 (intercept k) (modulus k) := by
  let A : ℕ := 2^(15+k)
  have j : intercept k=5*A+9*(33156*3^k) := by
    unfold intercept A
    rw [pow_add (2:ℕ) 15 k]
    norm_num <;> ring
  have m : modulus k=5*A+9*(3*A) := by
    unfold modulus clock A
    rw [show 20+k=(15+k)+5 by omega,pow_add]
    norm_num <;> ring
  change intercept k%9=modulus k%9
  rw [j,m,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

theorem interceptDyadic (k : ℕ) : 64 ∣ intercept k+244*gain k := by
  refine ⟨79704*3^k+2560*2^k,?_⟩
  unfold intercept gain
  rw [pow_add (3:ℕ) 9 k]
  norm_num <;> ring

#print axioms interceptDyadic
#print axioms interceptPhase

#print axioms contacts
end CollatzConjecture.PureRawOddRunTail
