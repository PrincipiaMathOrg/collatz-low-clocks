import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.B09PrefixSurvival
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


/-- Necessary odd-count test when the initial input is at most C times a lower bound. -/
def High (C k n : ℕ) := 2^k ≤ C * 3^shortcutOddCount k n

instance (C k n : ℕ) : Decidable (High C k n) := by unfold High;infer_instance

theorem step (n : ℕ) : 2 * shortcutStep n ≤ 3^(n%2)*n+1 := by
  rcases show n%2=0 ∨ n%2=1 by omega with h|h
  · rw [shortcutStep_of_mod_two_eq_zero h,h];omega
  · rw [shortcutStep_of_mod_two_eq_one h,h];omega

theorem cost {n D k : ℕ} (h : D ≤ n) (l : k+1 ≤ D) :
    (D-(k+1)) * (2 * shortcutStep n) ≤ (D-k) * (3^(n%2)*n) := by
  have s := Nat.mul_le_mul_left (D-(k+1)) (step n)
  have x : n ≤ 3^(n%2)*n := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show D-k=D-(k+1)+1 by omega,add_mul,one_mul]
  rw [mul_add,mul_one] at s
  omega

/-- The additive term of the shortcut map costs at most one unit of a common
lower bound per iterate. The inequality holds for all prefixes of a survivor. -/
theorem survival {D n k : ℕ} (l : k ≤ D)
    (high : ∀ i, i ≤ k → D ≤ shortcutStep^[i] n) :
    (D-k) * 2^k * shortcutStep^[k] n ≤ D * 3^shortcutOddCount k n * n := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have h := ih (by omega) (fun i x => high i (by omega))
    have a := cost (high k (by omega)) l
    rw [iterate_succ_apply',shortcutOddCount_succ_last,pow_add,pow_succ 2]
    calc
      _ = 2^k * ((D-(k+1)) * (2 * shortcutStep (shortcutStep^[k] n))) := by ring
      _ ≤ 2^k * ((D-k)*(3^(shortcutStep^[k] n%2)*shortcutStep^[k] n)) :=
        Nat.mul_le_mul_left _ a
      _ = 3^(shortcutStep^[k] n%2) * ((D-k)*2^k*shortcutStep^[k] n) := by ring
      _ ≤ 3^(shortcutStep^[k] n%2) * (D*3^shortcutOddCount k n*n) :=
        Nat.mul_le_mul_left _ h
      _ = _ := by ring

theorem necessary {n k d B A C : ℕ} (dp : 0<d) (bp : 0<B)
    (l : k ≤ d) (h : ∀ i, i ≤ k → 64*d ≤ shortcutStep^[i] n)
    (endpt : B ≤ A*shortcutStep^[k] n) (fee : 64*A*n ≤ 63*C*B) : High C k n := by
  have z := survival (D:=64*d) (by omega) h
  have z' : 63*d*2^k*shortcutStep^[k] n ≤ 64*d*3^shortcutOddCount k n*n := by
    refine le_trans ?_ z
    gcongr; omega
  unfold High
  apply Nat.le_of_mul_le_mul_left _ (show 0<63*d*B by positivity)
  calc
    _ = 63*d*2^k*B := by ring
    _ ≤ 63*d*2^k*(A*shortcutStep^[k] n) := Nat.mul_le_mul_left _ endpt
    _ = A*(63*d*2^k*shortcutStep^[k] n) := by ring
    _ ≤ A*(64*d*3^shortcutOddCount k n*n) := Nat.mul_le_mul_left _ z'
    _ = d*3^shortcutOddCount k n*(64*A*n) := by ring
    _ ≤ d*3^shortcutOddCount k n*(63*C*B) := Nat.mul_le_mul_left _ fee
    _ = _ := by ring

#print axioms step
#print axioms cost
#print axioms survival
#print axioms necessary
end CollatzConjecture.B09PrefixSurvival
