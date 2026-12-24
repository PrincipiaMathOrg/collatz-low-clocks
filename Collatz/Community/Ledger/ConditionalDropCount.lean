import Collatz.Community.Ledger.FareyDropClock

/-! Count all first descents in full cofactor blocks for a general
integer parity threshold. The stopping criterion is exact in the two
Farey ranges. The prefix can be fixed independently of the odd stride.
Generalizes the parity recursion in MixedFirstDropCensus. -/
namespace CollatzConjecture.ConditionalDropCount
open Function Q5InversePrefix PairedTerminalWindow ProtectedRunReturnAlgebra FareyDropClock
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 80000

def Safe (p q h k D x : ℕ) : Prop :=
  ∀ i ≤ D, q*(h+i) < p*(k+odds x i)

/-- Number remaining above the start in the parity tree. -/
def live (p q h k : ℕ) : ℕ → ℕ
  | 0 => if q*h < p*k then 1 else 0
  | D+1 => if q*h < p*k then live p q (h+1) k D + live p q (h+1) (k+1) D else 0

private theorem pairs (f : ℕ → ℕ) (N : ℕ) :
    (∑ t ∈ Finset.range (2*N), f t) =
    (∑ t ∈ Finset.range N, f (2*t)) + ∑ t ∈ Finset.range N, f (2*t+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    omega

private theorem safe_next (p q h k D x : ℕ) :
    Safe p q h k (D+1) x ↔ q*h < p*k ∧
      Safe p q (h+1) (if Even x then k else k+1) D (shortcutStep x) := by
  have hn (i : ℕ) : k+odds x (i+1) =
      (if Even x then k else k+1)+odds (shortcutStep x) i := by
    rw [Nat.add_comm i 1,odds_add,iterate_one]
    have hx : odds x 1 = if Even x then 0 else 1 := by simp [odds]
    rw [hx]
    split <;> omega
  constructor
  · intro ht
    refine ⟨?_,fun i hi => ?_⟩
    · simpa [odds] using ht 0 (by omega)
    · have hv := ht (i+1) (by omega)
      rw [hn,show h+(i+1)=h+1+i by omega] at hv
      exact hv
  · rintro ⟨hc,ht⟩ i hi
    cases i with
    | zero => simpa [odds] using hc
    | succ i =>
      rw [hn,show h+(i+1)=h+1+i by omega]
      exact ht i (by omega)

private theorem branch (x A t : ℕ) :
    Even (x+A*(2*t)) ↔ Even x := by
  rw [show x+A*(2*t)=x+2*(A*t) by ring,Nat.even_iff,Nat.even_iff]
  omega

private theorem image_step (x A t : ℕ) :
    shortcutStep (x+A*(2*t)) =
      shortcutStep x+(if Even x then A else 3*A)*t := by
  have ha := two_mul_step (x+A*(2*t))
  have hb := two_mul_step x
  simp only [branch] at ha
  by_cases h : Even x
  · rw [ite_eq_left h] at ha hb ⊢
    nlinarith
  · rw [ite_eq_right h] at ha hb ⊢
    nlinarith

theorem count_safe (p q D h k x A : ℕ) (ha : A%2=1) :
    (∑ t ∈ Finset.range (2^D), if Safe p q h k D (x+A*t) then 1 else 0 : ℕ)
      = live p q h k D := by
  induction D generalizing h k x A with
  | zero =>
    simp [Safe,odds,live]
  | succ D ih =>
    rw [pow_succ',pairs,live]
    by_cases hc : q*h < p*k
    · rw [ite_eq_left hc]
      have hb (y : ℕ) :
          (∑ t ∈ Finset.range (2^D), if Safe p q h k (D+1) (y+A*(2*t)) then 1 else 0 : ℕ) =
          live p q (h+1) (if Even y then k else k+1) D := by
        simp only [safe_next,hc,true_and,branch,image_step]
        apply ih
        split <;> omega
      simp_rw [show ∀ t, x+A*(2*t+1)=x+A+A*(2*t) from fun t => by ring]
      rw [hb x,hb (x+A)]
      by_cases he : Even x
      · have hg : ¬Even (x+A) := by rw [Nat.even_iff] at he ⊢; omega
        rw [ite_eq_left he,ite_eq_right hg]
      · have hg : Even (x+A) := by rw [Nat.even_iff] at he ⊢; omega
        rw [ite_eq_right he,ite_eq_left hg,add_comm]
    · simp [safe_next,hc]

noncomputable def survivors (r h M D : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (2^D),
    if (∀ i ≤ h+D, r+2^h*(M*t) ≤ shortcutStep^[i] (r+2^h*(M*t))) then 1 else 0

theorem census (r h M D p q : ℕ) (hh : 0 < h) (hm : M%2=1)
    (hp : ∀ i ≤ h, 0 < i → q*i < p*odds r i)
    (he : ∀ n ≥ r, (∀ i ≤ h+D, n ≤ shortcutStep^[i] n) ↔
        (∀ i ≤ h+D, 0 < i → q*i < p*odds n i)) :
    survivors r h M D = live p q h (odds r h) D := by
  have ha : (3^(odds r h)*M)%2=1 := by
    rw [Nat.mul_mod,hm,Nat.pow_mod]
    norm_num
  rw [survivors,← count_safe p q D h (odds r h) (shortcutStep^[h] r) _ ha]
  apply Finset.sum_congr rfl
  intro t _
  let n := r+2^h*(M*t)
  have ht : odds n h = odds r h := odds_periodic r h _ h le_rfl
  have hx : shortcutStep^[h] n = shortcutStep^[h] r + 3^(odds r h)*M*t := by
    dsimp [n]
    rw [shortcutIterate_add_pow,slope_count,mul_assoc]
  apply if_congr _ rfl rfl
  rw [he n (by dsimp [n]; omega)]
  constructor
  · intro hgood i hi
    have hl := hgood (h+i) (by omega) (by omega)
    rw [odds_add,ht,hx] at hl
    exact hl
  · intro hgood j hj hj'
    rcases le_or_gt j h with hle|hlt
    · rw [show odds n j = odds r j from odds_periodic r h _ j hle]
      exact hp j hle hj'
    · obtain ⟨i,rfl⟩ : ∃ i, j=h+i := ⟨j-h,by omega⟩
      rw [odds_add,ht,hx]
      exact hgood i (by omega)

theorem small (r h M D : ℕ) (hr : 100000 ≤ r) (hh : 0 < h) (hm : M%2=1)
    (ht : h+D < 1539) (hp : ∀ i ≤ h, 0 < i → 306*i < 485*odds r i) :
    survivors r h M D = live 485 306 h (odds r h) D :=
  census r h M D 485 306 hh hm hp (fun n hn => through1538 n _ (hr.trans hn) ht)

theorem large (r h M D : ℕ) (hr : 2^29 ≤ r) (hh : 0 < h) (hm : M%2=1)
    (ht : h+D < 75235) (hp : ∀ i ≤ h, 0 < i → 15601*i < 24727*odds r i) :
    survivors r h M D = live 24727 15601 h (odds r h) D :=
  census r h M D 24727 15601 hh hm hp (fun n hn => through75234 n _ (hr.trans hn) ht)

#print axioms count_safe
#print axioms census
#print axioms small
#print axioms large
end CollatzConjecture.ConditionalDropCount
