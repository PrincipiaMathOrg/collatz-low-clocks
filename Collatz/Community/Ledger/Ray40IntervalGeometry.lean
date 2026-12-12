import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

namespace CollatzConjecture.Ray40IntervalGeometry
open Function

set_option exponentiation.threshold 30000
set_option maxHeartbeats 8000000

abbrev buyer (v : ℕ) : ℕ := 48158230212370+169075682574336*v
abbrev terminal (v : ℕ) : ℕ := 8938342108+31381059609*v

private theorem first (z : ℕ) : shortcutStep^[2] (1+4*z)=1+3*z := by
  rw [show 2=1+1 by decide,iterate_add_apply,iterate_one]
  have a : shortcutStep (1+4*z)=2+6*z := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_right (show (1+4*z)%2≠0 by omega)]
    omega
  rw [a]
  simp only [shortcutStep,Nat.even_iff,ite_eq_left (show (2+6*z)%2=0 by omega)]
  omega

private theorem second (z : ℕ) : shortcutStep^[2] (2+4*z)=2+3*z := by
  rw [show 2=1+1 by decide,iterate_add_apply,iterate_one]
  have a : shortcutStep (2+4*z)=1+2*z := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_left (show (2+4*z)%2=0 by omega)]
    omega
  rw [a]
  simp only [shortcutStep,Nat.even_iff,ite_eq_right (show (1+2*z)%2≠0 by omega)]
  omega

private theorem block (a : ℕ) (two : ∀ z, shortcutStep^[2] (a+4*z)=a+3*z)
    (k z : ℕ) : shortcutStep^[2*k] (a+4^k*z)=a+3^k*z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, iterate_add_apply]
    rw [show a+4^(k+1)*z=a+4*(4^k*z) by ring, two]
    rw [show a+3*(4^k*z)=a+4^k*(3*z) by ring, ih]
    ring

private theorem upper_block (k z : ℕ) :
    shortcutStep^[2*(k+1)] (9*(1+4^(k+1)*z)-1)=2+3^(k+2)*z := by
  have addr : 9*(1+4^(k+1)*z)-1=8+4*(9*4^k*z) := by
    rw [show 9*(1+4^(k+1)*z)=9+4*(9*4^k*z) by ring]
    omega
  have a (u : ℕ) : shortcutStep (8+4*u)=4+2*u := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_left (show (8+4*u)%2=0 by omega)]
    omega
  have b (u : ℕ) : shortcutStep (4+2*u)=2+u := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_left (show (4+2*u)%2=0 by omega)]
    omega
  have two (u : ℕ) : shortcutStep^[2] (8+4*u)=2+u := by
    rw [show 2=1+1 by decide,iterate_add_apply,iterate_one,a,b]
  rw [addr,show 2*(k+1)=2*k+2 by omega,iterate_add_apply,two]
  rw [show 2+9*4^k*z=2+4^k*(9*z) by ring, block 2 second]
  ring

/-- The two universal coefficient laws at every positive depth. -/
theorem terminal_arms {k : ℕ} (pos : 0<k) (w : ℕ) :
    shortcutStep^[2*k] (1+4^k*w)=1+3^k*w ∧
    shortcutStep^[2*k] (9*(1+4^k*w)-1)=2+3^(k+1)*w := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  exact ⟨block 1 first _ w,upper_block j w⟩

/-- Exact fixed-clock contacts from the ray-40 chart t=1+8v. -/
theorem contacts (v : ℕ) : shortcutStep^[33] (buyer v)=terminal v ∧
    shortcutStep^[33] (9*buyer v-1)=9*terminal v-1 := by
  have a : buyer v=48158230212370+2^33*(19683*v) := by unfold buyer; ring
  have b : 9*buyer v-1=433424071911329+2^33*(177147*v) := by
    have eq : 9*buyer v=433424071911330+2^33*(177147*v) := by unfold buyer;ring
    omega
  constructor
  · rw [a,shortcutIterate_add_pow]
    rw [show shortcutStep^[33] 48158230212370=8938342108 by decide +kernel,
      show shortcutSlope 33 48158230212370=1594323 by decide +kernel]
    unfold terminal
    ring
  · rw [b,shortcutIterate_add_pow]
    rw [show shortcutStep^[33] 433424071911329=80445078971 by decide +kernel,
      show shortcutSlope 33 433424071911329=1594323 by decide +kernel]
    have eq : 9*terminal v=80445078972+282429536481*v := by unfold terminal;ring
    omega

theorem large_buyer (v : ℕ) : 5387*terminal v<buyer v := by
  unfold terminal buyer
  omega

theorem chart (k v : ℕ) (res : terminal v%4^k=1) :
    ∃ w, 0<w ∧ terminal v=1+4^k*w := by
  refine ⟨terminal v/4^k,?_,?_⟩
  · have eq := Nat.mod_add_div (terminal v) (4^k)
    rw [res] at eq
    apply Nat.pos_of_ne_zero
    intro zz
    rw [zz,mul_zero,add_zero] at eq
    unfold terminal at eq
    omega
  · exact (res ▸ Nat.mod_add_div (terminal v) (4^k)).symm

theorem deep_endpoints {k v w : ℕ} (positive : 0<k) (addr : terminal v=1+4^k*w) :
    shortcutStep^[33+2*k] (buyer v)=1+3^k*w ∧
    shortcutStep^[33+2*k] (9*buyer v-1)=2+3^(k+1)*w := by
  obtain ⟨lo,hi⟩ := contacts v
  obtain ⟨cl,ch⟩ := terminal_arms positive w
  rw [show 33+2*k=2*k+33 by omega,iterate_add_apply,iterate_add_apply,lo,hi,addr]
  exact ⟨cl,ch⟩

#print axioms terminal_arms
#print axioms contacts
#print axioms deep_endpoints
end CollatzConjecture.Ray40IntervalGeometry
