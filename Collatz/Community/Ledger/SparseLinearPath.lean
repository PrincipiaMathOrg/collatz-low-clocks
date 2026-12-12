import Collatz.Community.Ledger.SparseBalancedGate
namespace CollatzConjecture.SparseLinearPath
open Function SparseReverseBlocks SparseBalancedGate
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

structure SafePath (x y n i : ℕ) : Prop where
  hit : shortcutStep^[n] y=x
  safe : ∀ j≤n, x≤ shortcutStep^[j] y
  low : 2^n*(x-1)≤3^i*(y-1)
  high : 3^i*y≤2^n*x

theorem SafePath.join {x y z n m i l} (a : SafePath x y n i) (b : SafePath y z m l) :
    SafePath x z (n+m) (i+l) := by
  constructor
  · rw [iterate_add_apply,b.hit,a.hit]
  · intro j h
    by_cases e : j≤ m
    · exact (show x≤y from a.safe 0 (Nat.zero_le n)).trans (b.safe j e)
    rw [show j=j-m+m by omega,iterate_add_apply,b.hit]
    exact a.safe _ (by omega)
  · rw [pow_add,pow_add,mul_comm (2^n) (2^m), mul_assoc, mul_assoc]
    calc
      _ ≤ 2^m*(3^i*(y-1)) := Nat.mul_le_mul_left _ a.low
      _ = 3^i*(2^m*(y-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ b.low
  · rw [pow_add,pow_add,mul_assoc,mul_assoc]
    calc
      _ ≤ 3^i*(2^m*y) := Nat.mul_le_mul_left _ b.high
      _ = 2^m*(3^i*y) := by ring
      _ ≤ 2^m*(2^n*x) := Nat.mul_le_mul_left _ a.high
      _ = _ := by ring

theorem double (x n : ℕ) : SafePath x (2^n*x) n 0 := by
  constructor
  · exact Row314HeavyEscape.halve _ _
  · intro j le
    rw [show n=j+(n-j) by omega,pow_add,mul_assoc,Row314HeavyEscape.halve]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · rw [pow_zero,one_mul,Nat.mul_sub,mul_one]
    have : 0 < (2:ℕ)^n := by positivity
    omega
  · simp

private theorem digit {x : ℕ} (u : ¬3∣x) :
    ∃ d y, 2≤d ∧ d≤5 ∧ 3*y+1=2^d*x ∧ ¬3∣y := by
  by_cases a : x%9=1 ∨ x%9=4
  · exact ⟨2,(4*x-1)/3,by decide,by decide,by omega,by omega⟩
  by_cases b : x%9=2 ∨ x%9=5
  · exact ⟨3,(8*x-1)/3,by decide,by decide,by omega,by omega⟩
  by_cases c : x%9=7
  · exact ⟨4,(16*x-1)/3,by decide,by decide,by omega,by omega⟩
  exact ⟨5,(32*x-1)/3,by decide,by decide,by omega,by omega⟩

theorem segment {x y d : ℕ} (_pos : 0<x) (lo : 2≤d) (a : 3*y+1=2^d*x) :
    SafePath x y d 1 := by
  have big : 4≤(2:ℕ)^d := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lo
  have lt:=Nat.mul_le_mul_right x big
  have even : 2∣2^d*x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have st : shortcutStep y=2^(d-1)*x := by
    rw [←a] at even
    have e:=a
    rw [show d=d-1+1 by omega,pow_succ,mul_right_comm] at e
    unfold shortcutStep;split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
  have run (j : ℕ) : shortcutStep^[j+1] y=shortcutStep^[j] (2^(d-1)*x) := by
    rw [iterate_succ_apply,st]
  constructor
  · exact (show shortcutStep^[d] y=shortcutStep^[d-1+1] y by rw [Nat.sub_add_cancel (by omega : 1≤d)]).trans
      ((run _).trans (double x (d-1)).hit)
  · rintro (_|j) le
    · change x≤y;omega
    rw [run]; exact (double x _).safe _ (by omega)
  · rw [pow_one,Nat.mul_sub,mul_one];omega
  · rw [pow_one];omega

theorem five {x : ℕ} (u : ¬3∣x) :
    ∃ z, ¬3∣z ∧ ∀ t, SafePath (x+3*t) (z+32*t) 5 1 := by
  obtain ⟨d,y,lo,hi,a,v⟩:=digit u
  let s:=5-d
  have w : ¬3∣2^s*y :=
    fun e => v ((((by decide : Nat.Coprime 3 2).pow_right s)).dvd_of_dvd_mul_left e)
  refine ⟨_,w,fun t => ?_⟩
  have b : 3*(y+2^d*t)+1=2^d*(x+3*t) := by rw [mul_add];linear_combination a
  have h:=(segment (by omega) lo b).join (double _ s)
  rw [mul_add,←mul_assoc,←pow_add,show s+d=5 by unfold s;omega,show d+s=5 by unfold s;omega] at h
  exact h

theorem build {x : ℕ} (u : ¬3∣x) (i : ℕ) :
    ∃ y, ∀ t, SafePath (x+3^i*t) (y+2^(5*i)*t) (5*i) i := by
  induction i generalizing x with
  | zero =>
    refine ⟨x,fun t => ?_⟩
    simpa using double (x+t) 0
  | succ i ih =>
    obtain ⟨z,c,b⟩:=five u
    obtain ⟨y,a⟩:=ih c
    refine ⟨y,fun t => ?_⟩
    have h:=(b (3^i*t)).join (by rw [mul_left_comm 32];exact a (32*t) : SafePath _ (y+2^(5*i)*(32*t)) (5*i) i)
    rw [show 32=(2:ℕ)^5 by rfl,←mul_assoc (2^(5*i)),←pow_add,←mul_assoc (3:ℕ),←pow_succ',
      show 5*i+5=5*(i+1) by omega,show 5+5*i=5*(i+1) by omega,add_comm 1 i] at h
    exact h

def length (i : ℕ) := 5*i+46

theorem padded (a e : ℕ) :
    ∃ y, ∀ t, SafePath (X (a+3^e*t)) (y+2^(length (e+4)+4)*t) (length (e+4)) (e+4) := by
  obtain ⟨z,b⟩:=build (x:=X a) (by unfold X buyer;omega) (e+4)
  refine ⟨2^46*z,fun t => ?_⟩
  have h:=(b (16*t)).join (double _ 46)
  have c : X (a+3^e*t)=X a+3^(e+4)*(16*t) := by
    rw [pow_add,show (3:ℕ)^e*3^4*(16*t)=1296*(3^e*t) by ring];unfold X buyer;omega
  have d : 2^46*(z+2^(5*(e+4))*(16*t))=2^46*z+2^(length (e+4)+4)*t := by
    unfold length;rw [pow_add _ _ 4,pow_add _ _ 46];ring
  rw [d,←c] at h;exact h
#print axioms padded
end CollatzConjecture.SparseLinearPath
