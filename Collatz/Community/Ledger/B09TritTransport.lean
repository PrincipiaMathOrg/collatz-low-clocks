import Collatz.Community.Ledger.B09DescentClock

/-! Simultaneously transport the two endpoints of a comparison
on a whole progression of earlier addresses.  The parameter t is
unrestricted. The image at either end is affine in t. -/
namespace CollatzConjecture.B09TritTransport
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def w (j : ℕ) := 48341+59049*j
def x (j : ℕ) := 199+243*j
def u (j : ℕ) := 67+81*j

theorem center (j : ℕ) : w j+16=243*x j ∧ x j+2=3*u j ∧
    1213*x j<b9 j ∧ 2048*u j<b9 j := by
  unfold w x u b9
  omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem atW (j : ℕ) : Q P (b9 j) ↔ (P (w j-1) ↔ P (w j)) := by
  rw [nine inv]
  unfold Near w
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]

theorem image (c k l t : ℕ) :
    P (c+2^k*3^l*t) ↔ P (shortcutStep^[k] c + 3^(shortcutOddCount k c+l)*t) :=
  shortcutLabel_add_mul_of_eq (k:=k) (u:=3^l) inv rfl rfl rfl (pow_add _ _ _) t

theorem switch {H : ℕ} (paid : Paid P H) (t c k l a i b m : ℕ)
    (base : 0<c ∧ Bottom c ∧ 4≤k ∧ (c%144=91 ∨ 5≤k) ∧ 2≤l)
    (fee : c+2^k*3^l*t<H)
    (left : shortcutStep^[k] c=a ∧ shortcutOddCount k c+l=i)
    (right : shortcutStep^[k] (9*c-1)=b ∧ shortcutOddCount k (9*c-1)+(l+2)=m) :
    P (a+3^i*t) ↔ P (b+3^m*t) := by
  obtain ⟨p,s,d,e,r⟩ := base
  have tr : 9∣3^l := pow_dvd_pow (3:ℕ) r
  have ok : Bottom (c+2^k*3^l*t) := by
    rcases e with e|e
    · have h : 16∣2^k := pow_dvd_pow (2:ℕ) d
      exact Or.inl (test_mod _ _ _ _ _ e
        (Nat.dvd_iff_mod_eq_zero.mp (show 144∣2^k*3^l from Nat.mul_dvd_mul h tr)))
    · have h : 32∣2^k := pow_dvd_pow (2:ℕ) e
      have g : 2^k*3^l%288=0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.mul_dvd_mul h tr)
      have gg : (c+2^k*3^l*t)%288=c%288 := test_mod _ _ _ _ _ rfl g
      unfold Bottom at s ⊢
      omega
  have q := paid _ (by omega) ok fee
  have h : 9*(c+2^k*3^l*t)-1=9*c-1+2^k*3^(l+2)*t := by
    rw [mul_add,show 9*(2^k*3^l*t)=2^k*3^(l+2)*t by rw [pow_add];ring]
    omega
  rw [h,image inv,image inv,left.1,left.2,right.1,right.2] at q
  exact q

#print axioms center
#print axioms atW
#print axioms image
#print axioms switch
end CollatzConjecture.B09TritTransport
