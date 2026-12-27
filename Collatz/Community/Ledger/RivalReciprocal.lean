import Collatz.Community.Ledger.LongClockDescent
import Collatz.Community.Ledger.ParityGainSum

/-!
A competing path of strictly higher gain must spend strictly less on
its starting value and its entire reciprocal-gain sum together.
Sparse visits high above the starting value need not suffice.
-/
namespace CollatzConjecture.RivalReciprocal
open Function Finset CommonContinuation ParityGainSum LongClockDescent
open ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

theorem nonnegative (h n : ℕ) : 0 ≤ weight h n :=
  sum_nonneg (fun i _ => (one_div_pos.mpr (gain_pos i n)).le)

/-- No condition on the rest of the component. -/
theorem cheaper {h n j m : ℕ} (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    4*(m:ℝ)+weight j m < 4*(n:ℝ)+weight h n := by
  have h := exact_sum h n
  rw [he,exact_sum] at h
  have hw := nonnegative j m
  have ht := mul_lt_mul_of_pos_right hg (by positivity : 0 < 4*(m:ℝ)+1+weight j m)
  rw [h] at ht
  have hh := lt_of_mul_lt_mul_left ht (gain_pos _ _).le
  linarith only [hh]

theorem price_mass {n h : ℕ} (hn : 0<n) :
    weight h n ≤ price h n * mass n h := by
  rw [mass,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← price_mul]
  have hp : 0 < price i n :=
    lt_of_lt_of_le (by exact_mod_cast hn : (0:ℝ)<n) (start_le _ _)
  have hg := gain_pos i n
  have hh := CommonContinuation.mono n (mem_range.mp hi).le
  field_simp
  exact hh

/-- Turn a mass bound into an additive bound. The last positive
reciprocal in the exact identity is unnecessary for this estimate. -/
theorem small {n h : ℕ} {u : ℝ} (hn : 4096 ≤ n) (ha : Above n h n)
    (hu : 0 < u)
    (hlin : ((69/100)*(h:ℝ)+3)*(4*(n:ℝ)+1+u) < 4*n*u) :
    weight h n < u := by
  have hp : 0<n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  let A := (69/100)*(h:ℝ)+3
  have hap : 0 ≤ A := by unfold A; positivity
  have hm := EightVisitPacking.total hn ha.2
  have hw := nonnegative h n
  have he := (price_mass (h:=h) hp).trans
    (mul_le_mul_of_nonneg_left hm (hn'.le.trans (start_le _ _)))
  have hr : weight h n * n ≤ price h n * A :=
    (le_div_iff₀ hn').mp (by rw [mul_div_assoc]; exact he)
  have hs : 4*price h n ≤ 4*(n:ℝ)+1+weight h n := by
    linarith only [price_sum h n,one_div_pos.mpr (gain_pos h n)]
  change A*(4*(n:ℝ)+1+u) < 4*n*u at hlin
  have hb : A < 4*n := by
    apply lt_of_mul_lt_mul_right _ hu.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : u ≤ 4*(n:ℝ)+1+u) hap) hlin
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hb.le)
  linarith only [hlin,hr,mul_le_mul_of_nonneg_right hs hap]

theorem bound101 {n h : ℕ} (hn : 2^70 ≤ n) (ha : Above n h n) (hh : h≤101) :
    weight h n < 73 := by
  have hn' : (2:ℝ)^70 ≤ n := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ 101 := by exact_mod_cast hh
  apply small (by omega) ha (by norm_num)
  nlinarith only [hn',mul_le_mul_of_nonneg_right hh'
    (by positivity : 0 ≤ 4*(n:ℝ)+1+73)]

theorem bound783 {n h : ℕ} (hn : 2^70 ≤ n) (ha : Above n h n) (hh : h≤783) :
    weight h n < 544 := by
  have hn' : (2:ℝ)^70 ≤ n := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ 783 := by exact_mod_cast hh
  apply small (by omega) ha (by norm_num)
  nlinarith only [hn',mul_le_mul_of_nonneg_right hh'
    (by positivity : 0 ≤ 4*(n:ℝ)+1+544)]

theorem room {n h j m : ℕ} {e : ℝ}
    (hn : n ≤ m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hp : 0 < e) (hg : gain h n * (1+e) ≤ gain j m) :
    4*(n:ℝ)*e < weight h n := by
  have hw := nonnegative j m
  have ht := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 4*(m:ℝ)+1+weight j m)
  have hs := exact_sum h n
  rw [he,exact_sum] at hs
  rw [hs,mul_assoc] at ht
  have hl := le_of_mul_le_mul_left ht (gain_pos _ _)
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hn
  nlinarith only [hl,hnm,hp,hw,mul_le_mul_of_nonneg_right hnm hp.le,
    mul_nonneg hp.le hw]

/-- Count actual time indices, including repeated visits if any. -/
def high (n m j R : ℕ) := (range j).filter (fun i => R*n < shortcutStep^[i] m)

theorem many {m n j R B : ℕ} (hpos : 0<n) (hn : n ≤ m) (hr : 0<R)
    (hs : weight j m < (B:ℝ)) :
    j < (high n m j R).card + B*R := by
  let f := fun i => 1/gain i m
  let S := (range j).filter (fun i => ¬ R*n < shortcutStep^[i] m)
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hf : ∀ i ∈ S, 1/(R:ℝ) ≤ f i := by
    intro i hi
    have hv : shortcutStep^[i] m ≤ R*n := not_lt.mp (mem_filter.mp hi).2
    have hh := (show (n:ℝ) ≤ m by exact_mod_cast hn).trans (start_le i m)
    apply one_div_le_one_div_of_le (gain_pos i m)
    apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by exact_mod_cast hpos)
    calc
      _ ≤ price i m * gain i m := mul_le_mul_of_nonneg_right hh (gain_pos _ _).le
      _ ≤ _ := by rw [price_mul,mul_comm (n:ℝ)]; exact_mod_cast hv
  have hB : ((S.card:ℕ):ℝ) / R < B := by
    calc
      _ = ∑ _i ∈ S, 1/(R:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ i ∈ S, f i := sum_le_sum hf
      _ ≤ weight j m := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => (one_div_pos.mpr (gain_pos _ _)).le)
      _ < _ := hs
  have hcard : S.card < B*R := by exact_mod_cast (div_lt_iff₀ hr').mp hB
  have ht : (high n m j R).card + S.card = j := by
    rw [high]
    unfold S
    rw [card_filter_add_card_filter_not,card_range]
  omega

#print axioms cheaper
#print axioms price_mass
#print axioms small
#print axioms bound101
#print axioms bound783
#print axioms room
#print axioms many
end
end CollatzConjecture.RivalReciprocal
