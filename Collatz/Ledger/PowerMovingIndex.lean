import Collatz.Ledger.PowerSignedClock
import Collatz.Ledger.PowerUniformAffine

/-!
# Varying the number of factors of two at a fixed ternary address
-/

namespace CollatzConjecture.PowerMovingIndex
set_option maxHeartbeats 4900000
set_option maxRecDepth 54000

def Fits (s p : ℕ) := 0<p ∧ 2^(4*p) ≡ 1 [MOD 3^s]

def atIndex (s p X u n : ℕ) := u+X*((2^(4*p*n)-1)/3^s)
def height (p a n : ℕ) := a+4*p*n
def scale (p a n : ℕ) := a*(3^(2*p))^n

variable {s p X a u v n z t : ℕ}

theorem common (h : s≤t+1) : Fits s (3^t) := by
  refine ⟨by positivity,?_⟩
  have g:=((PowerSignedClock.period t).of_dvd (pow_dvd_pow 3 h)).pow 2
  rw [one_pow,←pow_mul,show (4:ℕ)=2^2 by decide,←pow_mul,
    show 2*(3^t*2)=4*3^t by ring] at g
  exact g

theorem number (f : Fits s p) (n : ℕ) :
    1+3^s*((2^(4*p*n)-1)/3^s)=2^(4*p*n) := by
  have b:=f.2.pow n
  rw [one_pow,←pow_mul] at b
  have h : 0<2^(4*p*n) := by positivity
  have e:=(Nat.modEq_iff_dvd' h).mp b.symm
  rw [Nat.mul_div_cancel' e]
  omega

theorem shift (f : Fits s p) (u X n : ℕ) :
    3^s*atIndex s p X u n+X=3^s*u+2^(4*p*n)*X := by
  calc
    _ = 3^s*u+(1+3^s*((2^(4*p*n)-1)/3^s))*X := by unfold atIndex;ring
    _ = _ := by rw [number f]

theorem signed {b : ℕ} (f : Fits s p) (e : 3^s*u=b+2^a*z) (n : ℕ) :
    3^s*atIndex s p (2^a*z) u n=b+2^(height p a n)*z := by
  apply Nat.add_right_cancel (m:=2^a*z)
  rw [shift f,e,height,pow_add]
  ring

theorem positive (f : Fits s p) (e : 1+3^s*u=2^a*z) (n : ℕ) :
    1+3^s*atIndex s p (2^a*z) u n=2^(height p a n)*z := by
  have t:=shift f u (2^a*z) n
  have l : 2^(height p a n)*z=2^(4*p*n)*(2^a*z) := by unfold height;rw [pow_add];ring
  rw [l]
  omega

theorem strict (f : Fits s p) (w : 0<X) (u : ℕ) : StrictMono (atIndex s p X u) := by
  intro i j h
  have p0:=f.1
  have b : 4*p*i<4*p*j:=Nat.mul_lt_mul_of_pos_left h (by positivity)
  have g:=Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) b) w
  have e:=shift f u X i
  have a:=shift f u X j
  have t : 3^s*atIndex s p X u i<3^s*atIndex s p X u j := by omega
  exact (Nat.mul_lt_mul_left (by positivity : 0<3^s)).mp t

theorem first (s p X u n : ℕ) (a : 0<u) : 0<atIndex s p X u n :=
  a.trans_le (Nat.le_add_right _ _)

theorem odd (a : ℕ) (o : Odd z) : Odd (3^a*z) := ((by decide : Odd (3:ℕ)).pow).mul o

theorem next (p a n i : ℕ) :
    scale p a (n+i)=3^(2*p*i)*scale p a n := by
  rw [scale,scale,pow_add,pow_mul 3 (2*p) i]
  ring

#print axioms common
#print axioms shift
#print axioms signed
#print axioms positive
#print axioms strict
#print axioms next
end CollatzConjecture.PowerMovingIndex
