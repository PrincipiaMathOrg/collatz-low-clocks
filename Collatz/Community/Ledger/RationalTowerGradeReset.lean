import Collatz.Ledger.TriplingRationalFiveCycle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A synchronous return to grade zero on the adjacent tower line

The rational shortcut cycle of denominator 55 contains the pair 8/55 and
134/55. Both phases return after 12 steps with four odd states. A positive
joint dyadic lift follows both phases for an input-dependent number of laps.
Its exact landing is another adjacent tower pair. Retaining two dyadic
digits makes the landing a canonical grade-zero query, and the returned
query is strictly cheaper under the stated bound on the input grade.
-/

namespace CollatzConjecture.RationalTowerGradeReset
open Function

set_option maxHeartbeats 1200000

private theorem count_add (M z : ℤ) (k l : ℕ) :
    shortcutRationalOddCount M (k+l) z = shortcutRationalOddCount M k z +
      shortcutRationalOddCount M l ((shortcutRationalNumeratorStep M)^[k] z) := by
  induction k generalizing z with
  | zero => simp [shortcutRationalOddCount]
  | succ k ih =>
    rw [Nat.succ_add,shortcutRationalOddCount,shortcutRationalOddCount,iterate_succ_apply,ih]
    omega

private theorem laps {v : ℤ} (phase : v=8 ∨ v=134) (r : ℕ) :
    (shortcutRationalNumeratorStep 55)^[12*r] v=v ∧
      shortcutRationalOddCount 55 (12*r) v=4*r := by
  have lap : (shortcutRationalNumeratorStep 55)^[12] v=v ∧
      shortcutRationalOddCount 55 12 v=4 := by
    rcases phase with rfl | rfl <;> decide
  induction r with
  | zero => simp [shortcutRationalOddCount]
  | succ r ih =>
    rw [show 12*(r+1)=12*r+12 by ring]
    constructor
    · rw [iterate_add_apply,lap.1,ih.1]
    · rw [count_add,ih.1,ih.2,lap.2]
      omega

/-- Both branches return synchronously to the same adjacent affine relation. -/
theorem pair_iterates {x a r : ℕ} (lift : 55*x=8+4096^r*a) :
    55*shortcutStep^[12*r] x=8+81^r*a ∧
    55*shortcutStep^[12*r] (3*x+2)=134+3*81^r*a ∧
    shortcutStep^[12*r] (3*x+2)=3*shortcutStep^[12*r] x+2 := by
  have stride : (2:ℕ)^(12*r)=4096^r := by
    rw [Nat.pow_mul]
  have oddPower : (3:ℕ)^(4*r)=81^r := by
    rw [Nat.pow_mul]
  have hleft : (55:ℤ)*(x:ℤ)=8+2^(12*r+0)*(a:ℤ) := by
    have e : 55*x=8+2^(12*r+0)*a := by simpa [stride] using lift
    exact_mod_cast e
  have hright : (55:ℤ)*((3*x+2:ℕ):ℤ)=134+2^(12*r+0)*((3*a:ℕ):ℤ) := by
    have e : 55*(3*x+2)=134+2^(12*r+0)*(3*a) := by
      simp only [Nat.add_zero,stride]
      rw [show 4096^r*(3*a)=3*(4096^r*a) by ring]
      omega
    exact_mod_cast e
  have lo := laps (v:=8) (Or.inl rfl) r
  have hi := laps (v:=134) (Or.inr rfl) r
  have outL := shortcutRational_lift_numerator (by decide) hleft lo.1 lo.2
  have outR := shortcutRational_lift_numerator (by decide) hright hi.1 hi.2
  have eL : 55*shortcutStep^[12*r] x=8+3^(4*r)*a := by
    exact_mod_cast (show (55:ℤ)*(shortcutStep^[12*r] x:ℤ)=8+3^(4*r)*(a:ℤ) by simpa using outL)
  have eR : 55*shortcutStep^[12*r] (3*x+2)=134+3^(4*r)*(3*a) := by
    exact_mod_cast (show (55:ℤ)*(shortcutStep^[12*r] (3*x+2):ℤ)=134+3^(4*r)*((3*a:ℕ):ℤ) by simpa using outR)
  rw [oddPower] at eL eR
  have eR' : 55*shortcutStep^[12*r] (3*x+2)=134+3*81^r*a := by
    rw [eR]
    ring
  refine ⟨eL,eR',Nat.eq_of_mul_eq_mul_left (by decide : 0<55) ?_⟩
  calc
    55*shortcutStep^[12*r] (3*x+2) = 134+3*81^r*a := eR'
    _ = 3*(8+81^r*a)+110 := by ring
    _ = 55*(3*shortcutStep^[12*r] x+2) := by rw [←eL];ring

private theorem powers_compare {s k : ℕ} (depth : s≤9*k) :
    (81:ℕ)^k*3^s≤4096^k*2^s := by
  let e := 9*k-s
  have split : s+e=9*k := by dsimp [e];omega
  have h := Nat.pow_le_pow_left (by decide : (81:ℕ)*3^9≤4096*2^9) k
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←split] at h
  have ep : 0<(2:ℕ)^e := by positivity
  apply Nat.le_of_mul_le_mul_right _ ep
  calc
    (81^k*3^s)*2^e ≤ (81^k*3^s)*3^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 81^k*3^(s+e) := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 4096^k*2^(s+e) := h
    _ = (4096^k*2^s)*2^e := by rw [Nat.pow_add,Nat.mul_assoc]

private theorem transfer_scale {k r s A C D B : ℕ} (depth : s≤9*k)
    (source : 55*(9*3^s*B)=63+4096^(k+r)*A)
    (target : 55*D≤C*81^(k+r)*A) :
    4096^r*D ≤ C*9*81^r*(2^s*B) := by
  have h₁ := Nat.mul_le_mul_left (4096^(k+r)) target
  have h₂ : 4096^(k+r)*A≤55*(9*3^s*B) := by omega
  have h₃ := Nat.mul_le_mul_left (C*81^(k+r)) h₂
  have m : 55*(4096^(k+r)*D) ≤ 55*(C*9*81^(k+r)*(3^s*B)) := by
    calc
      55*(4096^(k+r)*D) = 4096^(k+r)*(55*D) := by ring
      _ ≤ 4096^(k+r)*(C*81^(k+r)*A) := h₁
      _ = (C*81^(k+r))*(4096^(k+r)*A) := by ring
      _ ≤ (C*81^(k+r))*(55*(9*3^s*B)) := h₃
      _ = 55*(C*9*81^(k+r)*(3^s*B)) := by ring
  have n := Nat.le_of_mul_le_mul_left m (by decide : 0<55)
  have base : 4096^k*(4096^r*D) ≤ 4096^k*(C*9*81^r*(2^s*B)) := by
    calc
      4096^k*(4096^r*D) = 4096^(k+r)*D := by rw [Nat.pow_add,Nat.mul_assoc]
      _ ≤ C*9*81^(k+r)*(3^s*B) := n
      _ = (C*9*81^r*B)*(81^k*3^s) := by rw [Nat.pow_add];ring
      _ ≤ (C*9*81^r*B)*(4096^k*2^s) := Nat.mul_le_mul_left _ (powers_compare depth)
      _ = 4096^k*(C*9*81^r*(2^s*B)) := by ring
  exact Nat.le_of_mul_le_mul_left base (by positivity)

/-- A return retaining two dyadic digits lands on a canonical grade-zero
query. Its new binary price is strictly lower, even before any cash test. -/
theorem grade_zero_return {s w a k : ℕ} (wp : 0<w) (ap : 0<a)
    (depth : s≤9*k) (digits : 4 ∣ a)
    (lift : 55*(3^(s+2)*w-1)=8+4096^(k+1)*a) :
    ∃ w', 0<w' ∧ w'%4=1 ∧ w'%3≠0 ∧ w'<2^s*w ∧
      shortcutStep^[12*(k+1)] (3^(s+2)*w-1)=9*w'-1 ∧
      shortcutStep^[12*(k+1)] (3^(s+3)*w-1)=27*w'-1 := by
  let x := 3^(s+2)*w-1
  let lx := shortcutStep^[12*(k+1)] x
  change 55*x=8+4096^(k+1)*a at lift
  have src : x+1=9*3^s*w := by
    have pos : 0<3^(s+2)*w := by positivity
    dsimp [x]
    rw [Nat.sub_add_cancel pos, Nat.pow_add]
    ring
  obtain ⟨lo,_,pair⟩ := pair_iterates lift
  change 55*lx=8+81^(k+1)*a at lo
  change shortcutStep^[12*(k+1)] (3*x+2)=3*lx+2 at pair
  have z : 55*(lx+1)=63+81*(81^k*a) := by
    rw [Nat.pow_succ] at lo
    have e : 81^k*81*a=81*(81^k*a) := by ring
    rw [e] at lo
    omega
  let w' := (lx+1)/9
  have normalized : lx+1=9*w' := by dsimp [w'];omega
  have decomp : 55*w'=7+9*(81^k*a) := by omega
  have residue : w'%3≠0 := by omega
  have hd : 4 ∣ 81^k*a := dvd_mul_of_dvd_right digits _
  have odd : w'%4=1 := by obtain ⟨n,hn⟩ := hd; rw [hn] at decomp; omega
  have src' : 55*(9*3^s*w)=63+4096^(k+1)*a := by rw [←src];omega
  have positiveA : 0<81^k*a := by positivity
  have target : 55*(lx+1)≤2*81^(k+1)*a := by
    have e : 2*81^(k+1)*a=162*(81^k*a) := by rw [Nat.pow_succ];ring
    rw [e]
    omega
  have bound := transfer_scale (r:=1) depth src' target
  rw [normalized] at bound
  change 4096*(9*w') ≤ 2*9*81*(2^s*w) at bound
  have strict : w'<2^s*w := by
    have wp' : 0<2^s*w := by positivity
    omega
  have right : 3^(s+3)*w-1=3*x+2 := by
    have h : 3^(s+3)*w=3*(x+1) := by rw [src,Nat.pow_add];ring
    omega
  have wl : 0<w' := by clear * - normalized; omega
  have eLeft : lx=9*w'-1 := Nat.eq_sub_of_add_eq normalized
  have eRight : 3*lx+2=27*w'-1 := by clear * - normalized; omega
  refine ⟨w',wl,odd,residue,strict,eLeft,?_⟩
  rw [right,pair,eRight]

/-- Four additional laps suffice for the literal 196609 wallet of an
original sparse query whose binary price is in the parent window. -/
theorem wallet_endpoint_prices {s w a k B : ℕ} (wp : 0<w) (ap : 0<a)
    (depth : s≤9*k) (window : 2*(2^s*w)≤B)
    (lift : 55*(3^(s+2)*w-1)=8+4096^(k+4)*a) :
    0<shortcutStep^[12*(k+4)] (3^(s+2)*w-1) ∧
    196609*shortcutStep^[12*(k+4)] (3^(s+2)*w-1)≤B ∧
    0<shortcutStep^[12*(k+4)] (3^(s+3)*w-1) ∧
    196609*shortcutStep^[12*(k+4)] (3^(s+3)*w-1)≤B := by
  let x := 3^(s+2)*w-1
  let lx := shortcutStep^[12*(k+4)] x
  let rx := shortcutStep^[12*(k+4)] (3*x+2)
  change 55*x=8+4096^(k+4)*a at lift
  have src : x+1=9*3^s*w := by
    have pos : 0<3^(s+2)*w := by positivity
    dsimp [x]
    rw [Nat.sub_add_cancel pos,Nat.pow_add]
    ring
  obtain ⟨lo,hi,pair⟩ := pair_iterates lift
  change 55*lx=8+81^(k+4)*a at lo
  change 55*rx=134+3*81^(k+4)*a at hi
  change rx=3*lx+2 at pair
  have src' : 55*(9*3^s*w)=63+4096^(k+4)*a := by rw [←src];omega
  have base : 81≤81^(k+4)*a :=
    (show (81:ℕ) ≤ 81^(k+4) from
      Nat.pow_le_pow_right (by decide : 0<81) (show 1≤k+4 by omega)).trans
      (Nat.le_mul_of_pos_right _ ap)
  have target : 55*rx≤5*81^(k+4)*a := by
    calc
      55*rx = 134+3*(81^(k+4)*a) := hi.trans (by ring)
      _ ≤ 5*(81^(k+4)*a) := by omega
      _ = 5*81^(k+4)*a := by ring
  have bound := transfer_scale (r:=4) depth src' target
  have scaled : 4096^4*(196609*rx)≤4096^4*B := by
    calc
      4096^4*(196609*rx) = 196609*(4096^4*rx) := by ring
      _ ≤ 196609*(5*9*81^4*(2^s*w)) := Nat.mul_le_mul_left _ bound
      _ = (196609*5*9*81^4)*(2^s*w) := by ring
      _ ≤ (4096^4*2)*(2^s*w) :=
        Nat.mul_le_mul_right _ (by decide : 196609*5*9*81^4≤4096^4*2)
      _ = 4096^4*(2*(2^s*w)) := by ring
      _ ≤ 4096^4*B := Nat.mul_le_mul_left _ window
  have upper := Nat.le_of_mul_le_mul_left scaled (by positivity)
  have right : 3^(s+3)*w-1=3*x+2 := by
    have h : 3^(s+3)*w=3*(x+1) := by rw [src,Nat.pow_add];ring
    omega
  rw [right]
  change 0<lx ∧ 196609*lx≤B ∧ 0<rx ∧ 196609*rx≤B
  omega

/-- A strictly cheaper returned query suffices for the original comparison. -/
theorem relay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w a k : ℕ} (wp : 0<w) (ap : 0<a) (depth : s≤9*k) (digits : 4 ∣ a)
    (lift : 55*(3^(s+2)*w-1)=8+4096^(k+1)*a)
    (cheaper : ∀ w', 0<w' → w'%4=1 → w'%3≠0 → w'<2^s*w →
      (P (9*w'-1) ↔ P (27*w'-1))) :
    P (3^(s+2)*w-1) ↔ P (3^(s+3)*w-1) := by
  have label (n j : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  obtain ⟨w',pos,odd,unit,lt,lo,hi⟩ := grade_zero_return wp ap depth digits lift
  have l := label (3^(s+2)*w-1) (12*(k+1))
  have r := label (3^(s+3)*w-1) (12*(k+1))
  rw [lo] at l
  rw [hi] at r
  exact l.trans ((cheaper w' pos odd unit lt).trans r.symm)

#print axioms pair_iterates
#print axioms grade_zero_return
#print axioms wallet_endpoint_prices
#print axioms relay
end CollatzConjecture.RationalTowerGradeReset
