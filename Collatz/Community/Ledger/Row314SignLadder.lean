import Collatz.Community.Ledger.Row314SignClocks

namespace CollatzConjecture.Row314SignLadder
open Row314CriticalTransfer (Inv)
open Row314Physical224 (Supply)
open Row314SignClocks (five neg pos)
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H w : ℕ}

/-- Apply a single identity on successively larger multiples, with the
largest intermediate request paid once at the initial cutoff. -/
theorem stretch {A : ℕ → Prop} {m d i : ℕ}
    (step : ∀ u, 0 < u → 2^d*u ≤ H → (A (m*u) ↔ A ((m*3)*u)))
    (p : 0 < w) (room : 2^d*(3^i*w) ≤ H) :
    A (m*w) ↔ A ((m*3)*(3^i*w)) := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul] at room ⊢
    exact step w p room
  | succ i ih =>
    have small : 2^d*(3^i*w) ≤ H :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))).trans room
    have s := step (3^(i+1)*w) (by positivity) room
    rw [show m*(3^(i+1)*w)=(m*3)*(3^i*w) by rw [pow_succ',Nat.mul_assoc 3,Nat.mul_assoc m]] at s
    exact (ih small).trans s

theorem rates :
    2^140*3^5 ≤ (2:ℕ)^154 ∧ 2^36*3^74 ≤ (2:ℕ)^154 ∧ 2^43*3^53 ≤ (2:ℕ)^154 ∧
    243*3*3^5 = (177147:ℕ) ∧ 177147*3*3^74 = (3:ℕ)^86 ∧
    177147*3*3^53 = (3:ℕ)^65 := by decide +kernel

theorem to_high (inv : Inv P) (s : Supply P H) (p : 0 < w) (fit : 2^154*w ≤ H) :
    (P (243*w-1) ↔ P (3^86*w-1)) ∧ (P (1+243*w) ↔ P (1+3^65*w)) := by
  obtain ⟨left,middle,right,base,nf,pf⟩ := rates
  have lo : 2^140*(3^5*w) ≤ H := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ left).trans fit
  have mn : 2^36*(3^74*w) ≤ H := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ middle).trans fit
  have pl : 2^43*(3^53*w) ≤ H := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ right).trans fit
  have a := stretch (A:=fun z => P (z-1)) (m:=243) (d:=140) (i:=5)
    (fun _ v r => (five inv s v r).1) p lo
  have b := stretch (A:=fun z => P (1+z)) (m:=243) (d:=140) (i:=5)
    (fun _ v r => (five inv s v r).2) p lo
  have c := stretch (A:=fun z => P (z-1)) (m:=177147) (d:=36) (i:=74)
    (fun _ v r => neg inv s v r) p mn
  have d := stretch (A:=fun z => P (1+z)) (m:=177147) (d:=43) (i:=53)
    (fun _ v r => pos inv s v r) p pl
  rw [←Nat.mul_assoc (243*3),base] at a b
  rw [←Nat.mul_assoc (177147*3),nf] at c
  rw [←Nat.mul_assoc (177147*3),pf] at d
  exact ⟨a.trans c,b.trans d⟩

#print axioms stretch
#print axioms rates
#print axioms to_high
end CollatzConjecture.Row314SignLadder
