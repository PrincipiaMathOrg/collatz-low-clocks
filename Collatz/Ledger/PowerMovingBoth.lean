import Collatz.Ledger.PowerMovingLeft

/-!
# Starting either motion at any positive left index

One advance puts the variable exponent in the domain of both formulas.
-/

namespace CollatzConjecture.PowerMovingLeft
open PowerMovingIndex (Fits atIndex Uses)
open PowerUniformRotation (Base)
set_option maxHeartbeats 5600000
set_option maxRecDepth 55000

def line (s c p u n : ℕ) := atIndex s p (3^s*u-c) u (1+n)

def chooseLine (k p u : ℕ) (d : Bool) :=
  if d then line (42+k) 5 p u else line (40+k) 1 p u

variable {u s c p k d z X n : ℕ}

theorem value (f : Fits s p) (h : c<3^s*u) (n : ℕ) :
    3^s*line s c p u n=c+2^(4*p*(1+n))*(3^s*u-c) := by
  have g:=PowerMovingIndex.shift f u (3^s*u-c) (1+n)
  unfold line
  omega

theorem raise (f : Fits s p) (h : c<3^s*u) (a : d≤4) :
    ∃ e b z, e<2 ∧ Odd z ∧ 3^s*line s c p u 0=c+2^(d+e+2*b)*z ∧
      line s c p u=atIndex s p (2^(d+e+2*b)*z) (line s c p u 0) := by
  obtain ⟨m,y,o,t⟩:=Nat.exists_eq_two_pow_mul_odd (Nat.sub_pos_of_lt h).ne'
  have l:=f.1
  have w : ∃ e b, e<2 ∧ d+e+2*b=4*p+m :=
    ⟨(4*p+m-d)%2,(4*p+m-d)/2,by omega,by omega⟩
  obtain ⟨e,b,j,r⟩:=w
  have u0 : 3^s*line s c p u 0=c+2^(d+e+2*b)*y := by
    rw [value f h,add_zero,mul_one,t,← mul_assoc,←pow_add,r]
  refine ⟨e,b,y,j,o,u0,?_⟩
  funext n
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^s)
  rw [value f h,PowerMovingIndex.signed f u0,PowerMovingIndex.height,r,t,
    ← mul_assoc,←pow_add,show 4*p*(1+n)+m=4*p+m+4*p*n by ring]

theorem lower (s c p u n : ℕ) (l : 0<u) : 0<line s c p u n :=
  PowerMovingIndex.first _ _ _ _ _ l

theorem starts (s c p u n : ℕ) (f : Fits s p) (h : c<3^s*u) :
    u<line s c p u n := by
  have b:=PowerMovingIndex.strict f (Nat.sub_pos_of_lt h) u
    (by omega : 0<1+n)
  exact lt_of_le_of_lt (Nat.le_add_right _ _) b

theorem both (f : Fits (42+k) p) (q : 0<u) (w : Bool) :
    ∃ e a, e<2 ∧ Odd a ∧ Uses (Ask k) (chooseLine k p u w) (Base (2^e)) p a := by
  cases w with
  | false =>
    have f0 : Fits (40+k) p := ⟨f.1,f.2.of_dvd (pow_dvd_pow 3 (by omega : 40+k≤42+k))⟩
    have l : 1<3^(40+k)*u := by
      rw [pow_add,mul_assoc];have : 0<3^k*u := by positivity
      omega
    obtain ⟨e,b,z,j,o,h,g⟩:=raise f0 l (by decide : 2≤4)
    refine ⟨e,3^(b+2)*z,j,PowerMovingIndex.odd _ o,?_⟩
    change Uses _ (line (40+k) 1 p u) _ _ _
    rw [g]
    exact usesFirst (lower _ _ _ _ _ q) (by have := Nat.odd_iff.mp o;omega) f0 h
  | true =>
    have l : 5<3^(42+k)*u := by
      rw [pow_add,mul_assoc];have : 0<3^k*u := by positivity
      omega
    obtain ⟨e,b,z,j,o,h,g⟩:=raise f l (by decide : 4≤4)
    refine ⟨e,3^b*z,j,PowerMovingIndex.odd _ o,?_⟩
    change Uses _ (line (42+k) 5 p u) _ _ _
    rw [g]
    exact usesSecond (lower _ _ _ _ _ q) (by have := Nat.odd_iff.mp o;omega) f h

#print axioms value
#print axioms raise
#print axioms starts
#print axioms both
end CollatzConjecture.PowerMovingLeft
