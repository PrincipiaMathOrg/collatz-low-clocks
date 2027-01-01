import Collatz.Community.Ledger.Row314IndependentStops
import Collatz.Community.Ledger.SparseIntervalDelay

namespace CollatzConjecture.ProgressionParity
open Finset Function SparseIntervalDelay Row314IndependentStops
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def mass (u v n x : ℕ) := u^(n-odds n x)*v^odds n x

theorem odds_le (n x : ℕ) : odds n x ≤ n := by
  induction n generalizing x with
  | zero => simp [odds]
  | succ n ih =>
    rw [odds]
    have h := ih (shortcutStep x)
    split <;> omega

theorem mass_succ (u v n x : ℕ) :
    mass u v (n+1) x = (if Even x then u else v)*mass u v n (shortcutStep x) := by
  unfold mass
  simp only [odds]
  have h := odds_le n (shortcutStep x)
  by_cases e : Even x
  · simp only [ite_eq_left e, Nat.add_zero,
      show n+1-odds n (shortcutStep x)=n-odds n (shortcutStep x)+1 by omega,pow_succ]
    ring
  · simp only [ite_eq_right e,Nat.add_sub_add_right,pow_succ]
    ring

theorem monotone_word (u v n i j : ℕ) (uv : u≤v) (ij : i≤j) (jn : j≤n) :
    u^(n-i)*v^i ≤ u^(n-j)*v^j := by
  calc
    _ = u^(n-j)*u^(j-i)*v^i := by rw [←pow_add,show n-j+(j-i)=n-i by omega]
    _ ≤ u^(n-j)*v^(j-i)*v^i :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uv _))
    _ = _ := by rw [mul_assoc,←pow_add,show j-i+i=j by omega]

def slope (a q : ℕ) := if Even a then q else 3*q

theorem slope_odd (a q : ℕ) (hq : q%2=1) : slope a q % 2 = 1 := by
  unfold slope
  split <;> omega

theorem affine (a q t : ℕ) :
    shortcutStep (a+2*q*t) = shortcutStep a + slope a q*t := by
  have p : Even (a+2*q*t) ↔ Even a := by
    rw [Nat.even_iff,Nat.even_iff,mul_assoc]; omega
  unfold shortcutStep slope
  rw [mul_assoc] at p ⊢
  by_cases e : Even a
  · simp only [ite_eq_left (p.mpr e),ite_eq_left e]; omega
  · simp only [ite_eq_right (mt p.mp e),ite_eq_right e,mul_assoc]; omega

theorem shift_affine (d a q : ℕ) (hq : q%2=1) :
    ∃ r : ℕ, r%2=1 ∧ ∀ t : ℕ,
      shortcutStep^[d] (a+2^d*q*t)=shortcutStep^[d] a+r*t := by
  induction d generalizing a q with
  | zero => exact ⟨q,hq,by simp⟩
  | succ d ih =>
    obtain ⟨r,ro,h⟩ := ih (shortcutStep a) (slope a q) (slope_odd a q hq)
    refine ⟨r,ro,?_⟩
    intro t
    rw [iterate_succ_apply,iterate_succ_apply,
      show 2^(d+1)*q*t=2*q*(2^d*t) by ring,affine,
      show slope a q*(2^d*t)=2^d*slope a q*t by ring]
    exact h t

theorem pairs (N : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ range (2*N), f t =
      (∑ t ∈ range N, f (2*t)) + ∑ t ∈ range N, f (2*t+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [sum_range_succ,ih]
    omega

theorem half (n a q t : ℕ) :
    mass 2 3 (n+1) (a+2*q*t) =
    (if Even a then 2 else 3)*mass 2 3 n (shortcutStep a+slope a q*t) := by
  have p : Even (a+2*q*t) ↔ Even a := by
    rw [Nat.even_iff,Nat.even_iff,mul_assoc]; omega
  rw [mass_succ,affine]
  simp only [p]

theorem total (n a q : ℕ) (hq : q%2=1) :
    (∑ t ∈ range (2^n), mass 2 3 n (a+q*t)) = 5^n := by
  induction n generalizing a q with
  | zero => simp [mass,odds]
  | succ n ih =>
    have part (b : ℕ) :
        (∑ t ∈ range (2^n), mass 2 3 (n+1) (b+2*q*t)) =
        (if Even b then 2 else 3)*5^n := by
      simp_rw [half]
      rw [←Finset.mul_sum,ih _ _ (slope_odd b q hq)]
    rw [pow_succ',pairs]
    simp_rw [show ∀ t : ℕ, a+q*(2*t)=a+2*q*t by intro t; ring,
      show ∀ t : ℕ, a+q*(2*t+1)=a+q+2*q*t by intro t; ring]
    rw [part,part,pow_succ]
    by_cases e : Even a
    · have ne : ¬Even (a+q) := by rw [Nat.even_iff] at e ⊢; omega
      simp only [ite_eq_left e,ite_eq_right ne]; ring
    · have ne : Even (a+q) := by rw [Nat.even_iff] at e ⊢; omega
      simp only [ite_eq_right e,ite_eq_left ne]; ring

theorem tail_total (d n a q : ℕ) (hq : q%2=1) :
    (∑ t ∈ range (2^n), mass 2 3 n (shortcutStep^[d] (a+2^d*q*t))) = 5^n := by
  obtain ⟨r,ro,h⟩ := shift_affine d a q hq
  simp_rw [h]
  exact total _ _ _ ro

theorem heavy (m x : ℕ) (bad : 3*m < odds (5*m) x) :
    108^m ≤ mass 2 3 (5*m) x := by
  have h := monotone_word 2 3 (5*m) (3*m) _ (by decide) bad.le (odds_le _ x)
  rw [show 5*m-3*m=2*m by omega,pow_mul,pow_mul,←mul_pow] at h
  exact h

def exceptional (d m x : ℕ) : Prop :=
  3*m < odds (5*m) (shortcutStep^[d] x) ∨
  3*m < odds (5*m) (shortcutStep^[d] (9*x-1))

instance (d m x : ℕ) : Decidable (exceptional d m x) := by
  unfold exceptional; infer_instance

/-- Multiplying by 108^m clears the denominator of 2·2^(5m)·(3125/3456)^m. -/
theorem count (d m a q : ℕ) (ha : 0<a) (hq : q%2=1) :
    ((range (2^(5*m))).filter (fun t => exceptional d m (a+2^d*q*t))).card * 108^m
      ≤ 2*3125^m := by
  let f (t : ℕ) := a+2^d*q*t
  let g (x : ℕ) := mass 2 3 (5*m) (shortcutStep^[d] x)
  let R := range (2^(5*m))
  let S := R.filter (fun t => exceptional d m (f t))
  have lo : (∑ t ∈ R, g (f t))=5^(5*m) := tail_total d _ a q hq
  have hi : (∑ t ∈ R, g (9*f t-1))=5^(5*m) := by
    have eq (t : ℕ) : 9*f t-1=9*a-1+2^d*(9*q)*t := by
      unfold f
      rw [show 2^d*(9*q)*t=9*(2^d*q*t) by ring]; omega
    simp_rw [eq]
    exact tail_total d (5*m) (9*a-1) (9*q) (by omega)
  change S.card * 108^m ≤ _
  calc
    _ = ∑ _t ∈ S, 108^m := by simp
    _ ≤ ∑ t ∈ S, (g (f t)+g (9*f t-1)) := by
      apply sum_le_sum
      intro t ht
      have h : exceptional d m (f t) := (mem_filter.mp ht).2
      rcases h with l | r
      · exact (heavy _ _ l).trans (Nat.le_add_right _ _)
      · exact (heavy _ _ r).trans (Nat.le_add_left _ _)
    _ ≤ ∑ t ∈ R, (g (f t)+g (9*f t-1)) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [sum_add_distrib,lo,hi,pow_mul,show (5:ℕ)^5=3125 by decide]; ring

theorem tail_score (m x : ℕ) (good : odds (5*m) x ≤ 3*m) :
    score (5*m) x ≤ (49^3*16^2)^m := by
  have eq (n y : ℕ) : score n y = mass 16 49 n y := by
    induction n generalizing y with
    | zero => simp [mass,score,odds]
    | succ n ih => rw [score,mass_succ,ih]
  rw [eq]
  have h := monotone_word 16 49 (5*m) _ (3*m) (by decide) good (by omega)
  rw [show 5*m-3*m=2*m by omega,pow_mul,pow_mul,←mul_pow] at h
  exact h

theorem prefix_score (d n x : ℕ) :
    score (d+n) x ≤ 49^d * score n (shortcutStep^[d] x) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_add,score,iterate_succ_apply,pow_succ',mul_assoc]
    exact Nat.mul_le_mul (by split <;> decide) (ih _)

theorem sufficient {W : ℕ → ℕ} {b a M d m : ℕ}
    (pos : 0<a) (size : a ≤ 9*b) (floor : b ≤ W b)
    (cap : ∀ c, 0<c → c%9=1 → W c ≤ M*c)
    (big : 570*M < b)
    (save : 342*M*(49^d*(49^3*16^2)^m) < 32^(d+5*m))
    (good : odds (5*m) (shortcutStep^[d] a) ≤ 3*m) : Stop W b a :=
  score_stop pos size floor cap big
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ ((prefix_score d (5*m) a).trans
      (Nat.mul_le_mul_left _ (tail_score m _ good)))) save)

#print axioms count
#print axioms sufficient
end CollatzConjecture.ProgressionParity
