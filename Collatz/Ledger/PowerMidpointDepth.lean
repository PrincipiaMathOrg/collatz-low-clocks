import Collatz.Ledger.SignedShortcutClock

/-!
# A uniform depth bound for dyadic intervals with bounded odd counts

Start with x. At every binary prefix also look at the upper endpoint.
If x uses at most K odd steps in h steps, and every upper endpoint
uses at most K in the remaining steps, then h is bounded cubically.
There is no convergence assumption.
-/
namespace CollatzConjecture.PowerMidpointDepth
open Function
set_option maxHeartbeats 64000000
set_option maxRecDepth 45000
variable {x y a d e k h r l n : ℕ}

def run (k : ℕ) := 2*k*(k+2)
def depth (k : ℕ) := (k+1)*(run k+1)

def Covers (x h k : ℕ) :=
  shortcutOddCount h x ≤ k ∧
    ∀ r t, r+t=h → shortcutOddCount t (x/2^r+1) ≤ k

theorem even_twice (p : Even x) : 2*shortcutStep x=x := by
  rw [shortcutStep,ite_eq_left p]
  rw [Nat.even_iff] at p
  omega

theorem odd_twice (p : ¬Even x) : 2*shortcutStep x=3*x+1 := by
  rw [shortcutStep,ite_eq_right p]
  rw [Nat.even_iff] at p
  omega

theorem odd_mono (t : r ≤ h) : shortcutOddCount r x ≤ shortcutOddCount h x := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le t
  rw [shortcutOddCount_add]
  omega

theorem deficit (cold : shortcutOddCount e x=0) (pos : a*x<d*y) :
    2^e ≤ (3+d)^shortcutOddCount e y*(d*y-a*x) := by
  induction e generalizing x a y with
  | zero =>
    simp only [shortcutOddCount,pow_zero,one_mul]
    omega
  | succ e ih =>
    have u : Even x := by
      by_contra z
      rw [shortcutOddCount,ite_eq_right z] at cold
      omega
    rw [shortcutOddCount,ite_eq_left u,Nat.add_zero] at cold
    have ex : 2*(a*shortcutStep x)=a*x := by rw [mul_left_comm,even_twice u]
    rw [shortcutOddCount,pow_succ (2:ℕ)]
    by_cases v : Even y
    · rw [ite_eq_left v,Nat.add_zero]
      have ey : 2*(d*shortcutStep y)=d*y := by rw [mul_left_comm,even_twice v]
      have z : a*shortcutStep x < d*shortcutStep y := by omega
      have de : (d*shortcutStep y-a*shortcutStep x)*2=d*y-a*x := by omega
      exact (Nat.mul_le_mul_right 2 (ih cold z)).trans_eq (by rw [mul_assoc,de])
    rw [ite_eq_right v,pow_succ (3+d)]
    have ey : 2*(d*shortcutStep y) = 3*(d*y)+d := by
      rw [mul_left_comm,odd_twice v]
      ring
    have ex' : (3*a)*shortcutStep x = 3*(a*shortcutStep x) := by ring
    have z : (3*a)*shortcutStep x < d*shortcutStep y := by omega
    have de : (d*shortcutStep y - (3*a)*shortcutStep x)*2 ≤ (3+d)*(d*y-a*x) := by
      have b : d ≤ d*(d*y-a*x) := Nat.le_mul_of_pos_right d (by omega)
      rw [add_mul]
      omega
    apply (Nat.mul_le_mul_right 2 (ih cold z)).trans
    rw [mul_assoc,mul_assoc _ (3+d) (d*y-a*x)]
    exact Nat.mul_le_mul_left _ de

theorem upper (r x : ℕ) :
    let y:=x/2^r+1
    let D:=shortcutSlope r x
    shortcutStep^[r] x<D*y ∧ D*y-shortcutStep^[r] x ≤ D := by
  have t:=shortcutIterate_div_slope r x
  have p:=shortcutSlope_pos r x
  dsimp only
  rw [←t,Nat.mul_add,Nat.mul_one]
  have a:=Nat.mul_div_le (shortcutStep^[r] x) (shortcutSlope r x)
  have b:=Nat.mod_add_div (shortcutStep^[r] x) (shortcutSlope r x)
  have c:=Nat.mod_lt (shortcutStep^[r] x) p
  omega

theorem estimate (b : d ≤ 3^k) (p : l ≤ k) :
    (3+d)^l*d ≤ 2^run k := by
  have hd : d ≤ 2^(2*k) :=
    b.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
  have s : 3+d ≤ 2^(2*k+2) := by
    rw [pow_add]
    have : 0<2^(2*k) := by positivity
    omega
  have m : (3+d)^l ≤ (2^(2*k+2))^k :=
    (Nat.pow_le_pow_right (by omega) p).trans (Nat.pow_le_pow_left s k)
  exact (Nat.mul_le_mul m hd).trans_eq (by
    rw [←pow_mul,←pow_add]
    congr 1
    unfold run
    ring)

theorem gap (c : Covers x h k) (w : r+e ≤ h)
    (zero : shortcutOddCount e (shortcutStep^[r] x)=0) : e ≤ run k := by
  have t:=upper r x
  have a:=deficit zero (a:=1) (d:=shortcutSlope r x) (y:=x/2^r+1)
    (by rw [one_mul];exact t.1)
  rw [one_mul] at a
  have d : shortcutSlope r x ≤ 3^k := by
    rw [shortcutSlope_eq_three_pow]
    exact Nat.pow_le_pow_right (by decide) ((odd_mono (by omega)).trans c.1)
  have b : shortcutOddCount e (x/2^r+1) ≤ k :=
    (odd_mono (h:=h-r) (by omega)).trans (c.2 r (h-r) (by omega))
  have u:=a.trans ((Nat.mul_le_mul_left _ t.2).trans (estimate d b))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp u

theorem groups (c : Covers x h k) (w : n*(run k+1) ≤ h) :
    n ≤ shortcutOddCount (n*(run k+1)) x := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.succ_mul] at w ⊢
    rw [shortcutOddCount_add]
    have p:=ih (by omega)
    have q : 0<shortcutOddCount (run k+1) (shortcutStep^[n*(run k+1)] x) := by
      by_contra! z
      have:=gap c w (by omega)
      omega
    omega

theorem bound (c : Covers x h k) : h < depth k := by
  by_contra! w
  unfold depth at w
  have u:=(groups c w).trans ((odd_mono w).trans c.1)
  omega

#print axioms even_twice
#print axioms odd_twice
#print axioms odd_mono
#print axioms deficit
#print axioms upper
#print axioms estimate
#print axioms gap
#print axioms groups
#print axioms bound
end CollatzConjecture.PowerMidpointDepth
