import Collatz.Community.Ledger.LiftedLateDescent

/-! Exact stopping-time counts on a mixed binary/odd progression.
The price and slope match through time 148. The counting recursion
itself has no horizon restriction. -/
namespace CollatzConjecture.MixedFirstDropCensus
open Function Q5InversePrefix PairedTerminalWindow ProtectedRunReturnAlgebra LiftedLateDescent
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem close_prices (H K : ℕ) (hH : 0 < H) (hk : 65*K ≤ 41*H) :
    6145^K < 2^H*2048^K := by
  by_cases hz : K=0
  · subst K
    simpa using (one_lt_pow₀ (by decide : (1:ℕ)<2) hH.ne')
  have he : ((6145:ℕ)^K)^41 < (2^H*2048^K)^41 := by
    rw [← pow_mul,mul_comm K 41,pow_mul,mul_pow,←pow_mul 2 H,
      mul_comm H 41,←pow_mul 2048 K,mul_comm K 41,pow_mul 2048]
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left
      (by decide : (6145:ℕ)^41 < 2^65 * 2048^41) hz)
    rw [mul_pow,←pow_mul 2 65]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk)
  by_contra! hge
  exact (not_lt_of_ge (Nat.pow_le_pow_left hge 41)) he

/-- The two positive integer margins would force H ≥ 149. -/
theorem open_prices (H K : ℕ) (hH : H < 149) (hk : 41*H < 65*K) :
    53*H ≤ 84*K := by
  by_contra! hb
  have h1 : 84*(41*H+1) ≤ 84*(65*K) := Nat.mul_le_mul_left _ hk
  have h2 : 65*(84*K+1) ≤ 65*(53*H) := Nat.mul_le_mul_left _ hb
  omega

def Safe (h k D x : ℕ) : Prop :=
  ∀ i ≤ D, 41*(h+i) < 65*(k+odds x i)

theorem safe_iff (n h D : ℕ) (hn : 2048 ≤ n) (hh : 0<h) (ht : h+D < 149)
    (he : ∀ i ≤ h, n ≤ shortcutStep^[i] n) :
    Safe h (odds n h) D (shortcutStep^[h] n) ↔
      ∀ i ≤ h+D, n ≤ shortcutStep^[i] n := by
  constructor
  · intro hs i hi
    rcases le_or_gt i h with h1|h1
    · exact he i h1
    obtain ⟨b,rfl⟩ : ∃ b, i=h+b := ⟨i-h,by omega⟩
    apply early
    apply open_prices _ _ (by omega)
    rw [odds_add]
    exact hs b (by omega)
  · intro he' i hi
    rw [←odds_add]
    by_contra! hb
    have hc := close_prices (h+i) (odds n (h+i)) (by omega) hb
    have hl : ∀ j ≤ 0, 53*j ≤ 84*odds n j := by intro j hj; omega
    obtain ⟨_,_,j,hj,_,hs⟩ := drop_interval n 0 0 (h+i) hn (by omega) hl hc
    simp only [mul_zero,add_zero] at hs
    exact (not_lt_of_ge (he' j (by omega))) hs

/-- Number remaining above the start in the parity tree. -/
def live (h k : ℕ) : ℕ → ℕ
  | 0 => if 41*h < 65*k then 1 else 0
  | D+1 => if 41*h < 65*k then live (h+1) k D + live (h+1) (k+1) D else 0

private theorem pairs (f : ℕ → ℕ) (N : ℕ) :
    (∑ t ∈ Finset.range (2*N), f t) =
    (∑ t ∈ Finset.range N, f (2*t)) + ∑ t ∈ Finset.range N, f (2*t+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    omega

private theorem safe_next (h k D x : ℕ) :
    Safe h k (D+1) x ↔ 41*h < 65*k ∧
      Safe (h+1) (if Even x then k else k+1) D (shortcutStep x) := by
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

theorem count_safe (D h k x A : ℕ) (ha : A%2=1) :
    (∑ t ∈ Finset.range (2^D), if Safe h k D (x+A*t) then 1 else 0 : ℕ)
      = live h k D := by
  induction D generalizing h k x A with
  | zero =>
    simp [Safe,odds,live]
  | succ D ih =>
    rw [pow_succ',pairs,live]
    by_cases hc : 41*h < 65*k
    · rw [ite_eq_left hc]
      have hb (y : ℕ) :
          (∑ t ∈ Finset.range (2^D), if Safe h k (D+1) (y+A*(2*t)) then 1 else 0 : ℕ) =
          live (h+1) (if Even y then k else k+1) D := by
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

theorem mixed_census (r h d D : ℕ) (hr : 2048 ≤ r) (hh : 0<h)
    (ht : h+D < 149) (hs : ∀ i ≤ h, 53*i ≤ 84*odds r i) :
    (∑ t ∈ Finset.range (2^D),
      if (∀ i ≤ h+D, r+2^h*(3^d*t) ≤ shortcutStep^[i] (r+2^h*(3^d*t))) then 1 else 0 : ℕ)
        = live h (odds r h) D := by
  have ha : 3^(odds r h+d)%2=1 := by
    rw [Nat.pow_mod]; norm_num
  rw [← count_safe D h (odds r h) (shortcutStep^[h] r) _ ha]
  apply Finset.sum_congr rfl
  intro t _
  let n := r+2^h*(3^d*t)
  have hn : 2048 ≤ n := by dsimp [n]; omega
  have he : ∀ i ≤ h, n ≤ shortcutStep^[i] n := by
    intro i hi
    apply early
    rw [show odds n i=odds r i from odds_periodic r h (3^d*t) i hi]
    exact hs i hi
  have hiff := safe_iff n h D hn hh ht he
  rw [show odds n h=odds r h from odds_periodic r h (3^d*t) h le_rfl] at hiff
  have hz : shortcutStep^[h] n=shortcutStep^[h] r + 3^(odds r h+d)*t := by
    dsimp [n]
    rw [shortcutIterate_add_pow,slope_count,pow_add,mul_assoc (3^(odds r h))]
  rw [hz] at hiff
  exact if_congr hiff.symm rfl rfl

theorem eight_more :
    live 93 59 8=38 ∧ live 93 60 8=120 ∧ live 93 61 8=196 ∧
    live 93 62 8=240 ∧ live 93 63 8=254 ∧ live 93 64 8=256 := by decide

#print axioms mixed_census
#print axioms eight_more
end CollatzConjecture.MixedFirstDropCensus
