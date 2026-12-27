import Collatz.Community.Ledger.SuffixSafeConeTable

/-! To separate two horizon charts, following every stored vertex for the
entire horizon is unnecessary. Check the two label supports pointwise and
follow forward trajectories only at exits from the current support. -/
namespace CollatzConjecture.SuffixSafeWallet.ConeFrontier
open Function ConeSeparation ConeTable

def exitTest (f g : ℕ → ℕ) (R x : ℕ) :=
  decide (g x=0) &&
    (if f (shortcutStep x)=0 then clear g R 1 (shortcutStep x) else true)

private theorem clear_from {h : ℕ → ℕ} (k j x : ℕ) (ck : clear h k j x=true)
    (i : ℕ) (small : i<k) : h (shortcutStep^[i] x)≤j+i := by
  induction k generalizing j x i with
  | zero => omega
  | succ k ih =>
    have both:=Bool.and_eq_true_iff.mp ck
    cases i with
    | zero => simpa using of_decide_eq_true both.1
    | succ i =>
      rw [iterate_succ_apply]
      have hi:=ih (j+1) (shortcutStep x) both.2 i (by omega)
      omega

theorem disjoint {f g : ℕ → ℕ} {R : ℕ} (bound : ∀ x, g x≤R)
    (checked : ∀ x, 0<f x → exitTest f g R x=true) :
    ∀ x, 0<f x → ¬Covers g 0 x := by
  have limit : ∀ j x, 0<f x → g (shortcutStep^[j] x)≤j := by
    intro j
    induction j with
    | zero =>
      intro x positive
      have h : g x=0 := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked x positive)).1
      simpa using Nat.le_of_eq h
    | succ j ih =>
      intro x positive
      rw [iterate_succ_apply]
      by_cases leaves : f (shortcutStep x)=0
      · have s:=(Bool.and_eq_true_iff.mp (checked x positive)).2
        rw [if_pos leaves] at s
        by_cases small : j<R
        · have h:=clear_from R 1 (shortcutStep x) s j small
          omega
        · have h:=bound (shortcutStep^[j] (shortcutStep x))
          omega
      · have h:=ih (shortcutStep x) (Nat.pos_of_ne_zero leaves)
        omega
  rintro x positive ⟨j,hj⟩
  have h:=limit j x positive
  omega
end CollatzConjecture.SuffixSafeWallet.ConeFrontier
