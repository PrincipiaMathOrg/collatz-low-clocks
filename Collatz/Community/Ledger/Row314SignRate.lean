import Collatz.Community.Ledger.Row314SignLadder
import Collatz.Community.Ledger.Row314LowerAnchor
import Collatz.Community.Ledger.Row314PhysicalTariff

namespace CollatzConjecture.Row314SignRate
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool)
open Row314Physical224 (Supply)
open Row314SignClocks (five neg pos)
open Row314SignLadder (stretch)
open Row314CostedPointed (K)
open Row314TowerZero (minus_line)
set_option maxRecDepth 78000
set_option maxHeartbeats 38000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H R w i : ℕ}

/-- Request a comparison at a power of two times the original input.
Ordinary steps identify both arms at the matching power of three. -/
theorem cheaper (inv : Inv P) (s : Supply P H) (p : 0 < w) (room : 2^36*(2^i*w) ≤ H) :
    P (177147*w-1) ↔ P ((177147*3)*(3^i*w)-1) := by
  have step (j : ℕ) (fit : 2^36*(2^j*w) ≤ H) :
      P (177147*(3^j*w)-1) ↔ P ((177147*3)*(3^j*w)-1) := by
    have a := minus_line inv j (177147*w) (by positivity)
    have b := minus_line inv j ((177147*3)*w) (by positivity)
    rw [Nat.mul_left_comm (2^j),Nat.mul_left_comm (3^j)] at a b
    exact a.symm.trans ((neg inv s (by positivity : 0 < 2^j*w) fit).trans b)
  induction i with
  | zero =>
    have h := step 0 room
    rw [pow_zero,one_mul] at h ⊢
    exact h
  | succ i ih =>
    have small : 2^36*(2^i*w) ≤ H :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))).trans room
    have h := step (i+1) room
    rw [show 177147*(3^(i+1)*w)=(177147*3)*(3^i*w) by
      rw [pow_succ',Nat.mul_assoc 3,Nat.mul_assoc 177147]] at h
    exact (ih small).trans h

theorem rates :
    2^140*3^5 ≤ (2:ℕ)^148 ∧ 2^36*2^74 ≤ (2:ℕ)^148 ∧ 2^43*3^53 ≤ (2:ℕ)^148 ∧
    243*3*3^5 = (177147:ℕ) ∧ 177147*3*3^74 = (3:ℕ)^86 ∧
    177147*3*3^53 = (3:ℕ)^65 := by decide +kernel

theorem to_high (inv : Inv P) (s : Supply P H) (p : 0 < w) (fit : 2^148*w ≤ H) :
    (P (243*w-1) ↔ P (3^86*w-1)) ∧ (P (1+243*w) ↔ P (1+3^65*w)) := by
  obtain ⟨left,middle,right,base,nf,pf⟩ := rates
  have lo : 2^140*(3^5*w) ≤ H := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ left).trans fit
  have mn : 2^36*(2^74*w) ≤ H := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ middle).trans fit
  have pl : 2^43*(3^53*w) ≤ H := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ right).trans fit
  have a := stretch (A:=fun z => P (z-1)) (m:=243) (d:=140) (i:=5)
    (fun _ v r => (five inv s v r).1) p lo
  have b := stretch (A:=fun z => P (1+z)) (m:=243) (d:=140) (i:=5)
    (fun _ v r => (five inv s v r).2) p lo
  have c := cheaper inv s p mn
  have d := stretch (A:=fun z => P (1+z)) (m:=177147) (d:=43) (i:=53)
    (fun _ v r => pos inv s v r) p pl
  rw [←Nat.mul_assoc (243*3),base] at a b
  rw [←Nat.mul_assoc (177147*3),nf] at c
  rw [←Nat.mul_assoc (177147*3),pf] at d
  exact ⟨a.trans c,b.trans d⟩

abbrev fee := K*2^699


def Signs (P : ℕ → Prop) (w v : ℕ) : Prop :=
  (P (243*w-1) ↔ P v) ∧ (P (243*w+1) ↔ P v)

theorem descend (inv : Inv P) (pool : Pool P R) (stock : Supply P H)
    (wp : 0 < w) (room : 2^148*w ≤ H) (cash : K*(2^666*w) ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧ Signs P w v := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases unit : w%3≠0
    · obtain ⟨a,b⟩ := to_high inv stock wp room
      obtain ⟨c,d⟩ := Row314LowerAnchor.high inv pool wp unit cash
      refine ⟨w,wp,unit,le_rfl,a.trans c,?_⟩
      rw [Nat.add_comm (243*w)]
      exact b.trans d
    obtain ⟨v,rfl⟩ : ∃ v, w=3*v := ⟨w/3,by omega⟩
    have vp : 0 < v := by omega
    have lt : v < 3*v := by omega
    have small := (Nat.mul_le_mul_left (2^148) lt.le).trans room
    obtain ⟨z,p,u,l,a,b⟩ := ih v lt vp small
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt.le)).trans cash)
    have pay : 2^140*v ≤ H :=
      (Nat.mul_le_mul_right _ (by decide +kernel : (2:ℕ)^140 ≤ 2^148)).trans small
    obtain ⟨m,h⟩ := Row314SignClocks.five inv stock vp pay
    refine ⟨z,p,u,l.trans lt.le,?_⟩
    unfold Signs
    rw [←Nat.mul_assoc 243 3 v,show 243*3=(729:ℕ) by decide,
      Nat.add_comm (729*v)]
    rw [Nat.add_comm (243*v)] at b
    exact ⟨m.symm.trans a,h.symm.trans b⟩

/-- Buy the two low signs using the original prefix of comparisons. -/
theorem reduce (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (room : fee*w ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧ Signs P w v := by
  have cash : K*(2^666*w) ≤ R := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : K*2^666 ≤ fee)).trans room
  have cap : K*2^551*(2^148*w) ≤ R := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : K*2^551*2^148 ≤ fee)).trans room
  exact descend inv pool (Row314PhysicalTariff.supply inv pool cap) wp le_rfl cash

#print axioms cheaper
#print axioms rates
#print axioms to_high
#print axioms descend
#print axioms reduce
end CollatzConjecture.Row314SignRate
