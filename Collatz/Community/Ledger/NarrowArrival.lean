import Collatz.Community.Ledger.ExactShellBudget
import Collatz.Community.Ledger.FirstVisitThird

/-! All-clock bounds for prices and smaller visitors, including the exact
tail of the dyadic moment for the first 192 bands. -/
namespace CollatzConjecture.NarrowArrival
open Function Finset CommonContinuation ReciprocalGainTransfer ExactArrival
open ArrivalCapacity FirstVisitThird ExactShellBudget
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

theorem price69 {n h : ℕ} (hn : 3*2^69 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (6/5:ℝ)*n := by
  apply price_of_series hn hno hi bound69 (by norm_num)
  have h0 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2/((6/5)^4) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h0
  norm_num at h0 ⊢
  linarith only [Real.log_two_gt_d9,h0]

theorem price64 {n h : ℕ} (hn : 3*2^64 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (5/4:ℝ)*n := by
  apply price_of_series hn hno hi bound64 (by norm_num)
  have h0 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2/((5/4)^3) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h0
  norm_num at h0 ⊢
  linarith only [Real.log_two_gt_d9,h0]

theorem price58 {n h : ℕ} (hn : 3*2^58 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (4/3:ℝ)*n := by
  apply price_of_series hn hno hi bound58 (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9,Real.log_three_lt_d9]

theorem price49 {n h : ℕ} (hn : 3*2^49 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (3/2:ℝ)*n := by
  apply price_of_series hn hno hi bound49 (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num
  linarith only [Real.log_three_gt_d9,Real.log_two_lt_d9]

theorem price36 {n h : ℕ} (hn : 3*2^36 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (2^1:ℝ)*n := by
  apply price_of_series hn hno hi bound36 (by norm_num)
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem price20 {n h : ℕ} (hn : 3*2^20 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (2^2:ℝ)*n := by
  apply price_of_series hn hno hi bound20 (by norm_num)
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem price12 {n h : ℕ} (hn : 3*2^12 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (2^3:ℝ)*n := by
  apply price_of_series hn hno hi bound12 (by norm_num)
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem price6 {n h : ℕ} (hn : 3*2^6 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (2^4:ℝ)*n := by
  apply price_of_series hn hno hi bound6 (by norm_num)
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem price3 {n h : ℕ} (hn : 3*2^3 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (2^5:ℝ)*n := by
  apply price_of_series hn hno hi bound3 (by norm_num)
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem price1 {n h : ℕ} (hn : 3*2^1 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (2^6:ℝ)*n := by
  apply price_of_series hn hno hi bound1 (by norm_num)
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem price0 {n h : ℕ} (hn : 3*2^0 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (2^7:ℝ)*n := by
  apply price_of_series hn hno hi bound0 (by norm_num)
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_gt_d9]

/-- In particular a saving of just one step at equal odd count suffices
from 3*2^36 on. The two clocks may be arbitrarily large. -/
theorem sufficient {n h m j a b : ℕ}
    (hp : ¬MeetsSmaller n → price h n < ((a:ℝ)/b)*n)
    (hb : 0 < b) (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : a*2^j*3^shortcutOddCount h n ≤ b*2^h*3^shortcutOddCount j m) :
    MeetsSmaller n := by
  by_contra hno
  have hnm : n ≤ m := Linked.floor (show Linked n m from ⟨hm,h,j,he⟩) hno
  have hm' := (show (n:ℝ) ≤ m by exact_mod_cast hnm).trans (start_le j m)
  have hgr : ((a:ℝ)/b)*gain h n ≤ gain j m := by
    rw [gain_formula,gain_formula,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (a:ℝ)*2^j*3^shortcutOddCount h n ≤ (b:ℝ)*2^h*3^shortcutOddCount j m :=
      by exact_mod_cast hg
    linarith only [hh]
  have hl : price h n * gain h n < price j m * gain j m := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (hp hno) (gain_pos _ _))
    rw [mul_comm ((a:ℝ)/b),mul_assoc]
    have hg0 := gain_pos h n
    have hp0 := (show 0 ≤ (n:ℝ) by positivity).trans hm'
    exact mul_le_mul hm' hgr (by positivity) hp0
  rw [price_mul,price_mul,he] at hl
  exact (lt_irrefl _ hl)

theorem one_step {n h m j : ℕ} (hn : 3*2^36 ≤ n) (hi : SimpleInside n h)
    (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : 2*2^j*3^shortcutOddCount h n ≤ 2^h*3^shortcutOddCount j m) :
    MeetsSmaller n := by
  refine sufficient (a:=2) (b:=1) ?_ (by decide) hm he (by simpa using hg)
  intro hno
  simpa using price36 hn hno hi

theorem top {n h m j : ℕ} (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : 6*2^j*3^shortcutOddCount h n ≤ 5*2^h*3^shortcutOddCount j m) :
    MeetsSmaller n :=
  sufficient (a:=6) (b:=5) (fun hno => price69 hn hno hi) (by decide) hm he hg

theorem ternary {n h a b : ℕ} (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (ha : 0<a) (hd : 3^a ∣ 2^b*shortcutStep^[h] n+1)
    (hg : 6*2^(a+b)*3^shortcutOddCount h n ≤ 5*2^h*3^a) :
    MeetsSmaller n := by
  obtain ⟨m,hm,he,hk⟩ := TernaryVisitForcing.visitor _ a b
    (positive_iter (show 0<n by omega) h) ha hd
  exact top hn hi hm he.symm (by rwa [hk])

theorem upper_catalog {n : ℕ} (hn : 3*2^69 ≤ n) (hno : ¬MeetsSmaller n) :
    Catalog n ((6*n+4)/5) := by
  apply small_catalog (by omega) hno
  intro h hi
  have h' : 6*(n:ℝ) ≤ 5*(((6*n+4)/5 : ℕ):ℝ) := by
    exact_mod_cast (show 6*n ≤ 5*((6*n+4)/5) by omega)
  linarith only [h',price69 hn hno hi]

def bound71 : ℕ := (6*(2^71-1)+4)/5
theorem at71 {n : ℕ} (hn : 1<n) (hu : n<2^71)
    (hno : ¬MeetsSmaller n) : Catalog n bound71 := by
  unfold bound71
  by_cases h : 3*2^69 ≤ n
  · exact (upper_catalog h hno).enlarge (by omega)
  by_cases h' : 3*2^62 ≤ n
  · exact (middle_catalog h' hno).enlarge (by omega)
  by_cases h2 : 3*2^46 ≤ n
  · exact (catalogue (d:=3) (B:=46) (.inr (.inl ⟨rfl,rfl⟩)) h2 hno).enlarge (by omega)
  by_cases h3 : 3*2^22 ≤ n
  · exact (catalogue (d:=7) (B:=22) (.inr (.inr (.inl ⟨rfl,rfl⟩))) h3 hno).enlarge (by omega)
  have h4 : 3≤n := by
    by_contra! hl
    exact hno (meetsSmaller_of_even hn (by rw [Nat.even_iff]; omega))
  exact (catalogue (d:=16) (B:=0) (.inr (.inr (.inr ⟨rfl,rfl⟩))) h4 hno).enlarge (by omega)

theorem permanent71_short {n : ℕ} (hn : 1<n) (hu : n<2^71) (hno : ¬MeetsSmaller n)
    (hi : Injective (fun i : ℕ => shortcutStep^[i] n)) :
    ∃ y ∈ Ico n bound71, ∀ k, Live n bound71 y k :=
  permanent (by omega) (at71 hn hu hno) hi

theorem force71_short {n K : ℕ} (hn : 1<n) (hu : n<2^71) (L : ℕ → ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i] n) ↑(range K))
    (hk : (∑ y ∈ Ico n bound71, L y) < K)
    (cut : ∀ y ∈ Ico n bound71, ¬Live n bound71 y (L y)) : MeetsSmaller n := by
  by_contra hno
  obtain ⟨y,hy,hl⟩ := long_prefix (by omega : 0<n) (at71 hn hu hno) L hi hk
  exact cut y hy hl


#print axioms one_step
#print axioms top
#print axioms ternary
#print axioms at71
#print axioms permanent71_short
#print axioms force71_short
end
end CollatzConjecture.NarrowArrival
