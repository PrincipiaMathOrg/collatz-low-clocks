import Collatz.Community.Ledger.PureRawCenteredTail

namespace CollatzConjecture.PureRawOddCenteredBlocks
open Function
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

private theorem prefixFromRow (x r d s : ℕ)
    (rPos : 0 < r) (rSmall : r < 1024)
    (offset : 1024*s=729*r+d)
    (low : shortcutStep^[10] r+1=9*s)
    (high : shortcutStep^[10] (9*r-1)+1=s)
    (lowSlope : shortcutSlope 10 r=6561)
    (highSlope : shortcutSlope 10 (9*r-1)=81)
    (div : 1024 ∣ 729*x+d) :
    x%1024=r ∧
    shortcutStep^[10] x+1=9*(shortcutStep^[10] (9*x-1)+1) ∧
    1024*(shortcutStep^[10] (9*x-1)+1)=729*x+d := by
  have initial : Nat.ModEq 1024 (729*x+d) (729*r+d) := by
    change (729*x+d)%1024=(729*r+d)%1024
    rw [Nat.mod_eq_zero_of_dvd div,←offset,Nat.mod_eq_zero_of_dvd (dvd_mul_right 1024 s)]
  have reduced := cancels (by decide : Nat.Coprime 1024 729)
    (Nat.ModEq.add_right_cancel' d initial)
  change x%1024=r%1024 at reduced
  have rem : x%1024=r := reduced.trans (Nat.mod_eq_of_lt rSmall)
  let q := x/1024
  have split : r+1024*q=x := by
    have h := Nat.mod_add_div x 1024
    rw [rem] at h
    exact h
  have a := shortcutIterate_add_pow 10 r q
  have b := shortcutIterate_add_pow 10 (9*r-1) (9*q)
  change shortcutStep^[10] (r+1024*q)=_ at a
  change shortcutStep^[10] ((9*r-1)+1024*(9*q))=_ at b
  have shape : (9*r-1)+1024*(9*q)=9*x-1 := by rw [←split]; omega
  rw [split,lowSlope] at a
  rw [shape,highSlope] at b
  refine ⟨rem,?_⟩
  rw [a,b,←split]
  omega

private theorem prefixIdentities (d x : ℕ) (branch : d=1245 ∨ d=1181)
    (div : 1024∣729*x+d) :
    x%1024=(if d=1245 then 91 else 667) ∧
    shortcutStep^[10] x+1=9*(shortcutStep^[10] (9*x-1)+1) ∧
    1024*(shortcutStep^[10] (9*x-1)+1)=729*x+d := by
  rcases branch with rfl|rfl
  · change x%1024=91 ∧ _
    exact prefixFromRow x 91 1245 66 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) div
  · change x%1024=667 ∧ _
    exact prefixFromRow x 667 1181 476 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) div

private theorem suffix (u z : ℕ) (h : 9*u+5=32*z) :
    shortcutStep^[5] (9*u-1)=9*z-1 ∧ shortcutStep^[5] (u-1)=z := by
  have rem : u%32=3 := by omega
  let q := u/32
  have split : 3+32*q=u := by
    have h := Nat.mod_add_div u 32
    rw [rem] at h
    exact h
  have zShape : z=1+9*q := by rw [←split] at h; omega
  have loShape : 9*u-1=26+32*(9*q) := by rw [←split]; omega
  have hiShape : u-1=2+32*q := by rw [←split]; omega
  rw [loShape,hiShape,zShape]
  have a := shortcutIterate_add_pow 5 26 (9*q)
  have b := shortcutIterate_add_pow 5 2 q
  change shortcutStep^[5] (26+32*(9*q))=_ at a
  change shortcutStep^[5] (2+32*q)=_ at b
  rw [show shortcutStep^[5] 26=8 by decide +kernel,show shortcutSlope 5 26=9 by decide +kernel] at a
  rw [show shortcutStep^[5] 2=1 by decide +kernel,show shortcutSlope 5 2=9 by decide +kernel] at b
  exact ⟨a.trans (by omega),b⟩

def intercept (d k : ℕ) : ℕ := 9*d*3^k+5*2^(10+k)

/-- Either odd row-303 prefix lifts through any shared odd run and the
five-step crossed suffix. -/
theorem contacts (d k x z : ℕ) (branch : d=1245 ∨ d=1181)
    (equation : (2:ℕ)^(15+k)*z=3^(8+k)*x+intercept d k) :
    shortcutStep^[15+k] x=9*z-1 ∧ shortcutStep^[15+k] (9*x-1)=z := by
  have dPos : 0<d := by omega
  have clock : 15+k=10+k+5 := by omega
  rw [clock]
  apply PureRawCenteredTail.crossed 10 5 729 d 9 9 5 k x z
    (by decide) dPos (by decide)
    (fun div => (prefixIdentities d x branch div).2) suffix
  rw [←clock,equation]
  unfold intercept
  rw [pow_add (3:ℕ) 8 k]
  norm_num <;> ring

theorem interceptPhase (d k : ℕ) : Nat.ModEq 9 (intercept d k) (2^(15+k)) := by
  have shape : (2:ℕ)^(15+k)=5*2^(10+k)+9*(3*2^(10+k)) := by
    rw [show 15+k=10+k+5 by omega,pow_add]
    norm_num <;> ring
  change intercept d k%9=(2:ℕ)^(15+k)%9
  rw [shape, Nat.add_mul_mod_self_left]
  unfold intercept
  have left : 9*d*3^k+5*2^(10+k)=5*2^(10+k)+9*(d*3^k) := by ring
  rw [left, Nat.add_mul_mod_self_left]

#print axioms contacts
#print axioms interceptPhase
end CollatzConjecture.PureRawOddCenteredBlocks
