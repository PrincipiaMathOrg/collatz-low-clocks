import Collatz.Community.Ledger.B09TwoReturns
import Collatz.Community.Ledger.B09DescentClock

/-! A total run-length inequality for an arbitrary chain of two-halving returns.
The contraction is independent of the interval lemma. Only the final
application to Q uses the earlier three-row interval. -/
namespace CollatzConjecture.B09Balanced
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def F (v : ℕ) : ℚ := 4*v+1

/-- n returns with a total of r positive-cycle turns and h odd steps. -/
def Chain (v w n r h : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ → Prop, (∀ u, C u u 0 0 0) →
    (∀ i j m t a z k s d, m%2=1 → 3^(i+4)*m+1=2^(j+3)*t → 3^(j+2)*t=4*a+1 →
      C a z k s d → C (4^(i+5)*m+1) z (k+1) (s+(i+5)) (d+(j+3))) →
    C v w n r h

theorem Chain.nil (u : ℕ) : Chain u u 0 0 0 := fun _ base _ => base u

theorem Chain.cons {i j m t a z k s d : ℕ} (odd : m%2=1)
    (rise : 3^(i+4)*m+1=2^(j+3)*t) (miss : 3^(j+2)*t=4*a+1)
    (tail : Chain a z k s d) :
    Chain (4^(i+5)*m+1) z (k+1) (s+(i+5)) (d+(j+3)) :=
  fun C base step => step i j m t a z k s d odd rise miss (tail C base step)

private theorem fee {i j m t a : ℕ} (odd : m%2=1)
    (rise : 3^(i+4)*m+1=2^(j+3)*t) (miss : 3^(j+2)*t=4*a+1) :
    F a ≤ (82/2916:ℚ)*(3/4)^(i+5)*(3/2)^(j+3)*F (4^(i+5)*m+1) := by
  have pm : (1:ℚ) ≤ 3^i*m := by
    have hm : 0 < m := by omega
    have ht : 0 < 3^i*m := by positivity
    exact_mod_cast (show 1 ≤ 3^i*m from ht)
  have h : (3:ℚ)^(i+4)*m+1=2^(j+3)*t := by exact_mod_cast rise
  have e : (3:ℚ)^(j+2)*t=4*a+1 := by exact_mod_cast miss
  unfold F
  push_cast
  rw [←e,show (3:ℚ)^(j+2)*t=(3/2)^(j+3)*((3^(i+4)*m+1)/3) by
      rw [h,div_pow,pow_succ (3:ℚ) (j+2)];field_simp,
      show (82/2916:ℚ)*(3/4)^(i+5)*(3/2)^(j+3)*(4*(4^(i+5)*m+1)+1)=
        (3/2)^(j+3)*((82/2916)*(3/4)^(i+5)*(4*(4^(i+5)*m+1)+1)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (82/2916:ℚ)*4*(3^(i+5)*m) := by
      rw [pow_add,pow_add]
      linarith only [pm]
    _ = (82/2916:ℚ)*(3/4)^(i+5)*(4*(4^(i+5)*m)) := by rw [div_pow]; field_simp
    _ ≤ _ := by gcongr; linarith

theorem chain_bound {v w n r h : ℕ} (path : Chain v w n r h) :
    5*n ≤ r ∧ F w ≤ (82/2916:ℚ)^n*(3/4)^r*(3/2)^h*F v := by
  refine path (fun v w n r h => 5*n ≤ r ∧ F w ≤ (82/2916:ℚ)^n*(3/4)^r*(3/2)^h*F v)
    (fun u => by simp) ?_
  intro i j m t a z k s d odd rise miss ih
  obtain ⟨h1,h2⟩ := ih
  refine ⟨by omega, h2.trans ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (fee odd rise miss) (by positivity))
  rw [pow_succ,pow_add (3/4:ℚ) s,pow_add (3/2:ℚ) d]
  exact le_of_eq (by ring)

private theorem rate {n r h : ℕ} (lo : 5*n ≤ r) (ok : 3*h ≤ 2*r+24*n) :
    (82/2916:ℚ)^n*(3/4)^r*(3/2)^h ≤ (2/3)^n := by
  let u : ℚ := 87/76
  have h1 : (3/2:ℚ) ≤ u^3 := by unfold u;norm_num
  have h2 : (3/4:ℚ)*u^2 ≤ 1 := by unfold u;norm_num
  have h3 : (82/2916:ℚ)*u^24*((3/4)*u^2)^5 ≤ 2/3 := by unfold u;norm_num
  have hu : 1 ≤ u := by unfold u;norm_num
  have hp : 0 < u := by linarith
  calc
    _ ≤ (82/2916:ℚ)^n*(3/4)^r*(u^3)^h := by gcongr
    _ ≤ (82/2916:ℚ)^n*(3/4)^r*u^(2*r+24*n) := by rw [←pow_mul];gcongr
    _ = ((82/2916:ℚ)*u^24)^n*((3/4)*u^2)^r := by
      rw [pow_add,mul_pow,mul_pow,←pow_mul,←pow_mul];ring
    _ ≤ ((82/2916:ℚ)*u^24)^n*((3/4)*u^2)^(5*n) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h2 lo) (by positivity)
    _ ≤ (2/3:ℚ)^n := by rw [pow_mul,←mul_pow];gcongr

theorem contract {v w n r h : ℕ} (path : Chain v w n r h)
    (ok : 3*h ≤ 2*r+24*n) : F w ≤ (2/3:ℚ)^n*F v := by
  obtain ⟨lo,cost⟩ := chain_bound path
  exact cost.trans (mul_le_mul_of_nonneg_right (rate lo ok) (by unfold F;positivity))

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem preserve {v w n r h : ℕ} (path : Chain v w n r h) : N P v ↔ N P w := by
  refine path (fun v w _ _ _ => N P v ↔ N P w) (fun _ => Iff.rfl) ?_
  intro i j m t a z k s d odd rise miss ih
  exact (repeat_step inv odd rise miss).trans ih

/-- The last term is inside the proved interval once the chain is long
    enough relative to b. The sum over the whole chain controls cost. -/
theorem close {v w n r h j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 3^b*q=4*v+1) (path : Chain v w n r h)
    (ok : 3*h ≤ 2*r+24*n) (long : b+17 ≤ n) :
    Q P (b9 j) := by
  have wpos : 0 < w := by
    have t : 0 < n ∨ 0 < v → 0 < w := by
      refine path (fun v w n _ _ => 0 < n ∨ 0 < v → 0 < w) (fun _ => by omega) ?_
      intro i j m t a z k s d odd rise miss ih _
      apply ih
      right
      rw [pow_add,show 3^j*3^2*t=9*(3^j*t) by ring] at miss
      omega
    exact t (Or.inl (by omega))
  have e : F v=(3:ℚ)^b*q := by unfold F;exact_mod_cast run.symm
  have f : (2:ℚ)^b*q=48341+59049*j := by exact_mod_cast scale.symm
  have hb : F w ≤ (2/3:ℚ)^17*(48341+59049*j) := by
    calc
      _ ≤ (2/3:ℚ)^n*F v := contract path ok
      _ ≤ (2/3:ℚ)^(b+17)*F v :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) long)
          (by unfold F; positivity)
      _ = _ := by rw [e,←f,pow_add,div_pow];field_simp
  unfold F at hb
  have small : 2048*(9*w+2)<b9 j := by
    unfold b9
    have hp : (0:ℚ) ≤ j := by positivity
    have e' : (2048:ℚ)*(9*w+2)<241426+294912*j := by
      norm_num at hb
      linarith only [hb,hp]
    exact_mod_cast e'
  rw [two inv paid scale run,preserve inv path]
  exact (interval inv paid wpos (by omega)).trans (interval inv paid (by omega) small).symm

#print axioms contract
#print axioms close
end CollatzConjecture.B09Balanced
