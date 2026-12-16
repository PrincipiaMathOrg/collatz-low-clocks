import Collatz.Community.Ledger.WideAll

/-!
# Direct paid contacts beyond M inverse odd steps

A fixed crossing weight applies through 1.273 M. At M ≥ 300000
the entire polynomial loss fits between exponents .999 and .9995.
For the requested cubic bound constant one works even for the small levels.
-/
namespace CollatzConjecture.AffineCap
open CrossLog WideData Finset Real SparseCylinderFitsCount Filter

theorem plan : CrossPlan.Plan 1.273 0.001112 0.5165 0.999 := by
  have hl : 1.584962 ≤ lam ∧ lam ≤ 1.584963 := CrossNumerics.lam_bounds
  have hb : 0 ≤ beta := by unfold beta; linarith only [hl.1]
  have hu : beta ≤ 0.584963 := by unfold beta; linarith only [hl.2]
  have ha : alpha ≤ 0.631 := by
    have h := CrossNumerics.alpha_bound
    rw [CrossNumerics.alpha, one_div, CrossNumerics.lam, inv_div] at h
    exact h
  have odd : c 0.5165 ≤ 0.601383 := CrossNumerics.odd_bounds.2
  have db : c (1-0.5165) ≤ 0.661479 := CrossNumerics.double_bound
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num,
    by norm_num, by norm_num, CrossNumerics.rate.1, CrossNumerics.rate.2.1, ?_⟩
  have left : 0 ≤ lam - beta * 1.273 := by linarith only [hl.1, hu]
  have right : 0 ≤ beta * 1.273 := by positivity
  linarith only [mul_le_mul_of_nonneg_left odd left, mul_le_mul_of_nonneg_left db right, hl.2, hu, ha]

variable {N M k : ℕ} {K U : Finset ℕ}

theorem lifts (all : ∀ u ∈ U, Supported 1.273 M u) :
    (U.card:ℝ) ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^(0.999*(M:ℝ)) :=
  WideAll.general plan all

private theorem absorb {m : ℝ} (hm : 300000 ≤ m) :
    100*(3*m+1)^9*(3:ℝ)^(0.999*m) ≤ (3:ℝ)^(0.9995*m) := by
  have mpos : 0 < m := by linarith
  have log3 : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
  have c100 : log 100 ≤ 5 * log 3 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 100)
      (by norm_num : (100:ℝ) ≤ 3^(5:ℕ))
    rw [log_pow] at h
    exact_mod_cast h
  have h := log_le_sub_one_of_pos (show 0 < (3*m+1) / 3^14 by linarith)
  rw [log_div (by linarith) (by positivity), log_pow] at h
  norm_num at h
  have p : 9*((3*m+1)/3^14-1) ≤ (0.0005*m-131)*log 3 :=
    le_trans (by linarith only [hm] : 9*((3*m+1)/3^14-1) ≤ 0.0005*m-131)
      (le_mul_of_one_le_right (by linarith only [hm]) log3)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),
    log_pow, log_rpow (by norm_num),log_rpow (by norm_num)]
  push_cast
  linarith only [h,p,c100]

def Contact (cap : ℝ) (N k : ℕ) : Prop :=
  Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*(N+5)+82 ∧
    2^q*(mq+1)=3^q*(972*k+68) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ q+(N+5) < shortcutOddCount j y ∧
    (shortcutOddCount j y:ℝ) ≤ q+cap*((N+5:ℕ):ℝ)

theorem supported {cap : ℝ} (hc : cap ≤ 1.273) (h : Contact cap N k) :
    Supported 1.273 (N+5) (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,hq,rise,_,cash,hit,low,high⟩ := h
  obtain ⟨ex,pos,lt⟩ := RiseCount.data fit
  refine ⟨pos,lt,972*k+67,mq,q,j,y,ex,hq,rise,by omega,hit,by omega,?_⟩
  rw [Nat.cast_sub (by omega)]
  linarith only [high,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (N+5))]

theorem large {cap : ℝ} (hc : cap ≤ 1.273) (hm : 300000 ≤ N+5)
    (all : ∀ k ∈ K, Contact cap N k) :
    (K.card:ℝ) ≤ (3:ℝ)^(0.9995*((N+5:ℕ):ℝ)) := by
  have inj : Set.InjOn (RiseCount.number N) (↑K) :=
    fun i hi j hj => RiseCount.number_inj (all i hi).1 (all j hj).1
  rw [← card_image_of_injOn inj]
  apply le_trans _ (absorb (by exact_mod_cast hm : (300000:ℝ) ≤ ((N+5:ℕ):ℝ)))
  apply lifts
  intro u hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
  exact supported hc (all k hk)

theorem cubic {cap : ℝ} (hc : cap ≤ 1.273) (all : ∀ k ∈ K, Contact cap N k) :
    (K.card:ℝ) ≤ ((N+5:ℕ):ℝ)^3*(3:ℝ)^(0.99999*((N+5:ℕ):ℝ)) := by
  let m : ℝ := ((N+5:ℕ):ℝ)
  have hm : 5 ≤ m := by unfold m; push_cast; linarith
  by_cases level : 300000 ≤ N+5
  · refine (large hc level all).trans ?_
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (show 0.9995*m ≤ 0.99999*m by linarith only [hm])).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [hm] : 1 ≤ m)))
  have inj : Set.InjOn (RiseCount.number N) (↑K) :=
    fun i hi j hj => RiseCount.number_inj (all i hi).1 (all j hj).1
  have sub : K.image (RiseCount.number N) ⊆ range (3^(N+5)) := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (RiseCount.data (all k hk).1).2.2
  have size := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at size
  have bound : m < 300000 := by unfold m; exact_mod_cast Nat.lt_of_not_ge level
  calc
    (K.card:ℝ) ≤ (3:ℝ)^(N+5) := by exact_mod_cast size
    _ ≤ (3:ℝ)^((3:ℝ)+0.99999*m) := by
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      change m ≤ 3+0.99999*m
      linarith
    _ ≤ _ := by
      rw [rpow_add (by norm_num : (0:ℝ) < 3)]
      have three : (3:ℝ)^(3:ℝ) = (3:ℝ)^(3:ℕ) := by norm_num
      rw [three]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (show 3 ≤ m by linarith) _) (by positivity)

theorem requested : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ K : Finset ℕ,
    (∀ k ∈ K, Contact 1.11091 N k) →
      (K.card:ℝ) ≤ C*((N+5:ℕ):ℝ)^3*(3:ℝ)^(0.999999*((N+5:ℕ):ℝ)) := by
  refine ⟨1,one_pos,Eventually.of_forall ?_⟩
  intro N K all
  rw [one_mul]
  exact (cubic (by norm_num : (1.11091:ℝ) ≤ 1.273) all).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (mul_le_mul_of_nonneg_right (by norm_num : (0.99999:ℝ) ≤ 0.999999)
        (Nat.cast_nonneg (N+5)))) (by positivity))

#print axioms plan
#print axioms large
#print axioms cubic
#print axioms requested
end CollatzConjecture.AffineCap
