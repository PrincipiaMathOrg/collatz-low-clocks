import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314AffordableParityWord

set_option maxHeartbeats 600000

private theorem step_cash {m d x : ℕ} (pm : 0 < m) (md : m ≤ 3*d) (large : d ≤ x) :
    (m-1)*(2*shortcutStep x) ≤ m*(if Even x then 1 else 3)*x := by
  by_cases e : Even x
  · simp only [shortcutStep,ite_eq_left e,mul_one]
    exact Nat.mul_le_mul (by omega) (by omega)
  · simp only [shortcutStep,ite_eq_right e]
    have raw : 2*((3*x+1)/2) ≤ 3*x+1 := by omega
    have last : m-1 ≤ 3*x := by omega
    have back : m-1+1=m := by omega
    calc
      _ ≤ (m-1)*(3*x+1) := Nat.mul_le_mul_left _ raw
      _ = (m-1)*(3*x)+(m-1) := by ring
      _ ≤ (m-1)*(3*x)+3*x := Nat.add_le_add_left last _
      _ = (m-1+1)*(3*x) := by ring
      _ = _ := by rw [back]; ring

private theorem product (k m d x : ℕ) (km : k ≤ m) (md : m ≤ 3*d)
    (above : ∀ j < k, d ≤ shortcutStep^[j] x) :
    2^k*(m-k)*(shortcutStep^[k] x) ≤ m*shortcutSlope k x*x := by
  induction k generalizing m x with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    have small := above 0 (by omega)
    simp only [Function.iterate_zero_apply] at small
    have first := step_cash (m:=m) (by omega) md small
    have tail := ih (m-1) (shortcutStep x) (by omega) (by omega) (by
      intro j hj
      simpa only [Function.iterate_succ_apply] using above (j+1) (by omega))
    have same : m-(k+1)=m-1-k := by omega
    calc
      _ = 2*(2^k*((m-1)-k)*(shortcutStep^[k] (shortcutStep x))) := by
        rw [Function.iterate_succ_apply,pow_succ,same]; ring
      _ ≤ 2*((m-1)*shortcutSlope k (shortcutStep x)*shortcutStep x) := Nat.mul_le_mul_left 2 tail
      _ = shortcutSlope k (shortcutStep x)*((m-1)*(2*shortcutStep x)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ first
      _ = _ := by rw [shortcutSlope]; ring

/-- A low odd-count word forces a positive affordable state during its window. -/
theorem affordable {x d C B : ℕ} (positive : 0 < x) (length : 0 < d) (budget : C*d ≤ B)
    (word : 3*C*shortcutSlope d x*x ≤ 2^(d+1)*B) :
    ∃ j ≤ d, 0 < shortcutStep^[j] x ∧ C*shortcutStep^[j] x ≤ B := by
  have pos (j : ℕ) : 0 < shortcutStep^[j] x := by
    induction j with
    | zero => exact positive
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rw [shortcutStep]
      split
      · rename_i he
        rw [Nat.even_iff] at he
        omega
      · omega
  by_contra no
  have large (j : ℕ) (hj : j ≤ d) : B < C*shortcutStep^[j] x := by
    by_contra! fit
    exact no ⟨j,hj,pos j,fit⟩
  have prod := product d (3*d) d x (by omega) le_rfl (by
    intro j hj
    by_contra! low
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left C low.le).trans budget)) (large j hj.le))
  have shape : 3*d-d=2*d := by omega
  rw [shape] at prod
  have norm : d*(2^(d+1)*shortcutStep^[d] x) ≤ d*(3*shortcutSlope d x*x) := by
    calc
      _ = 2^d*(2*d)*(shortcutStep^[d] x) := by rw [pow_succ]; ring
      _ ≤ _ := prod
      _ = _ := by ring
  have endpoint := Nat.le_of_mul_le_mul_left norm length
  have final : 2^(d+1)*(C*shortcutStep^[d] x) ≤ 2^(d+1)*B := by
    calc
      _ = C*(2^(d+1)*shortcutStep^[d] x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left C endpoint
      _ = 3*C*shortcutSlope d x*x := by ring
      _ ≤ _ := word
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left final (by positivity))) (large d le_rfl)

/-- The odd-count multiplier is constant on one full binary word. -/
theorem slope_period (d x t : ℕ) :
    shortcutSlope d (x+2^d*t) = shortcutSlope d x := by
  have h := shortcutIterate_add_pow d (x+2^d*t) 1
  rw [show x+2^d*t+2^d*1=x+2^d*(t+1) by ring,
    shortcutIterate_add_pow, shortcutIterate_add_pow] at h
  simp only [Nat.mul_add,Nat.mul_one] at h
  omega

/-- Intercept and slope tests at a fixed physical residue pay all its cofactors. -/
theorem full_word {d C B S x s : ℕ} (pos : 0 < x) (len : 0 < d) (floor : C*d ≤ B)
    (base : 3*C*shortcutSlope d x*x ≤ 2^(d+1)*B)
    (slope : 3*C*shortcutSlope d x*s ≤ 2^(d+1)*S) (q : ℕ) :
    ∃ j ≤ d, 0 < shortcutStep^[j] (x+2^d*(s*q)) ∧
      C*shortcutStep^[j] (x+2^d*(s*q)) ≤ B+2^d*(S*q) := by
  apply affordable (by omega) len (floor.trans (Nat.le_add_right ..))
  rw [slope_period]
  have add := Nat.add_le_add base (Nat.mul_le_mul_right (2^d*q) slope)
  convert add using 1 <;> ring

#print axioms full_word
#print axioms affordable
end CollatzConjecture.Row314AffordableParityWord
