import Collatz.Community.Ledger.PureRawCenteredTail

namespace CollatzConjecture.PureRawIntermediateModes
open Function
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private prefixIdentity from Collatz.Community.Ledger.PureRawCenteredTail

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

structure Suffix where
  clock : ℕ
  power : ℕ
  residue : ℕ
  offset : ℕ
  unit : ℕ

abbrev Suffix.modulus (s : Suffix) : ℕ := 2^s.clock
abbrev Suffix.weight (s : Suffix) : ℕ := 3^s.power
def Suffix.base (s : Suffix) : ℕ := (s.weight*s.residue+s.offset)/s.modulus

structure Valid (s : Suffix) : Prop where
  residuePos : 0<s.residue
  residueBound : s.residue<s.modulus
  basePos : 0<s.base
  exact : s.modulus*s.base=s.weight*s.residue+s.offset
  lower : shortcutStep^[s.clock] (9*s.residue-1)=9*s.base-1
  upper : shortcutStep^[s.clock] (s.residue-1)=s.base
  lowerWeight : shortcutSlope s.clock (9*s.residue-1)=s.weight
  upperWeight : shortcutSlope s.clock (s.residue-1)=s.weight
  atLeastTwo : 2 ≤ s.power
  phase : Nat.ModEq 9 s.offset (s.unit*s.modulus)

def suffix (i : Fin 5) : Suffix := ![
  ⟨5,2,3,5,1⟩, ⟨6,3,47,11,2⟩, ⟨8,4,15,65,5⟩,
  ⟨10,5,863,211,7⟩, ⟨3,2,7,1,8⟩
] i

private theorem suffixValid (i : Fin 5) : Valid (suffix i) := by
  fin_cases i <;> constructor <;> decide +kernel

private theorem suffixContact (s : Suffix) (h : Valid s) (u z : ℕ)
    (eq : s.weight*u+s.offset=s.modulus*z) :
    shortcutStep^[s.clock] (9*u-1)=9*z-1 ∧ shortcutStep^[s.clock] (u-1)=z := by
  have sameAffine : Nat.ModEq s.modulus (s.weight*u+s.offset) (s.weight*s.residue+s.offset) := by
    change (s.weight*u+s.offset)%s.modulus=(s.weight*s.residue+s.offset)%s.modulus
    rw [eq,←h.exact]
    simp
  have cop : Nat.Coprime s.modulus s.weight :=
    ((by decide : Nat.Coprime 2 3).pow_left s.clock).pow_right s.power
  have same := cancels cop (Nat.ModEq.add_right_cancel' s.offset sameAffine)
  change u%s.modulus=s.residue%s.modulus at same
  rw [Nat.mod_eq_of_lt h.residueBound] at same
  let q := u/s.modulus
  have expand : s.residue+s.modulus*q=u := by
    have h := Nat.mod_add_div u s.modulus
    rw [same] at h
    exact h
  have image : z=s.base+s.weight*q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s.clock)
    rw [←eq,←expand]
    calc
      _ = (s.weight*s.residue+s.offset)+s.modulus*(s.weight*q) := by ring
      _ = _ := by rw [←h.exact,Nat.mul_add]
  have loExpand : 9*u-1=(9*s.residue-1)+s.modulus*(9*q) := by
    rw [←expand,show 9*(s.residue+s.modulus*q)=9*s.residue+s.modulus*(9*q) by ring]
    have := h.residuePos
    omega
  have hiExpand : u-1=(s.residue-1)+s.modulus*q := by
    rw [←expand]
    have := h.residuePos
    omega
  have lo := shortcutIterate_add_pow s.clock (9*s.residue-1) (9*q)
  have hi := shortcutIterate_add_pow s.clock (s.residue-1) q
  rw [←loExpand,h.lower,h.lowerWeight] at lo
  rw [←hiExpand,h.upper,h.upperWeight] at hi
  have loImage : 9*z-1=(9*s.base-1)+s.weight*(9*q) := by
    rw [image,show 9*(s.base+s.weight*q)=9*s.base+s.weight*(9*q) by ring]
    have := h.basePos
    omega
  exact ⟨lo.trans loImage.symm,hi.trans image.symm⟩

def clock (i : Fin 5) (k : ℕ) : ℕ := 15+k+(suffix i).clock
def modulus (i : Fin 5) (k : ℕ) : ℕ := 2^clock i k
def weightPower (i : Fin 5) (k : ℕ) : ℕ := (suffix i).power+7+k
abbrev gain (i : Fin 5) (k : ℕ) : ℕ := 3^weightPower i k
def intercept (i : Fin 5) (k : ℕ) : ℕ :=
  (suffix i).weight*33412*3^k+(suffix i).offset*2^(15+k)

theorem contacts (i : Fin 5) (k x z : ℕ) (eq : modulus i k*z=gain i k*x+intercept i k) :
    shortcutStep^[clock i k] x=9*z-1 ∧ shortcutStep^[clock i k] (9*x-1)=z := by
  apply PureRawCenteredTail.crossed 15 (suffix i).clock 2187 33412 9 _ _ k x z
    (by decide) (by decide) ((by decide : Nat.Coprime 2 3).pow_right (suffix i).power)
    (prefixIdentity x) (suffixContact (suffix i) (suffixValid i))
  change modulus i k*z=_
  rw [eq]
  unfold gain weightPower intercept
  rw [pow_add (3:ℕ) ((suffix i).power+7) k,pow_add (3:ℕ) (suffix i).power 7]
  norm_num <;> ring

theorem interceptPhase (i : Fin 5) (k : ℕ) :
    Nat.ModEq 9 (intercept i k) ((suffix i).unit*modulus i k) := by
  let s := suffix i
  let A : ℕ := 2^(15+k)
  have prop := suffixValid i
  have divides : 9 ∣ s.weight := by
    change (3:ℕ)^2∣3^s.power
    exact Nat.pow_dvd_pow 3 prop.atLeastTwo
  obtain ⟨w,hw⟩ := divides
  have m : modulus i k=s.modulus*A := by
    unfold modulus clock s A
    rw [pow_add,mul_comm]
  unfold intercept
  change Nat.ModEq 9 (s.weight*33412*3^k+s.offset*A) (s.unit*modulus i k)
  rw [m,←mul_assoc,hw,show (9*w)*33412*3^k+s.offset*A=s.offset*A+9*(w*33412*3^k) by ring]
  change (s.offset*A+9*(w*33412*3^k))%9=(s.unit*s.modulus*A)%9
  rw [Nat.add_mul_mod_self_left]
  exact prop.phase.mul_right A

theorem interceptDyadic (i : Fin 5) (k : ℕ) : 64 ∣ intercept i k+244*gain i k := by
  refine ⟨8860*(suffix i).weight*3^k+512*(suffix i).offset*2^k,?_⟩
  unfold intercept gain weightPower
  rw [pow_add (3:ℕ) ((suffix i).power+7) k,pow_add (3:ℕ) (suffix i).power 7,
    pow_add (2:ℕ) 15 k]
  norm_num <;> ring

#print axioms contacts
#print axioms interceptPhase
#print axioms interceptDyadic

end CollatzConjecture.PureRawIntermediateModes
