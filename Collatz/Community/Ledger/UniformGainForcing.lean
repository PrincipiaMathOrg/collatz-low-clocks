import Collatz.Community.Ledger.VisitShellCompression
import Collatz.Community.Ledger.ReciprocalGainTransfer

/- A horizon-free test. One summable series independent of both clocks
   controls every first visit above the given lower bound. -/
namespace CollatzConjecture.AllLengthMerger
open Function Finset VisitShellCompression ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

def cost (b : ℕ) : ℝ :=
  ((2 * (high (b+1)).card + (b+1) : ℕ) : ℝ) / (3*2^b)

def visits (n L b : ℕ) : Finset ℕ :=
  (range L).filter (fun i => shortcutStep^[i+1] n < 3*2^b)

theorem band {n : ℕ} (ho : ¬Even n) (L b : ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L)) :
    (∑ i ∈ visits n L (b+1), 1 / (shortcutStep^[i+1] n : ℝ)) ≤
      (∑ i ∈ visits n L b, 1 / (shortcutStep^[i+1] n : ℝ)) + cost b := by
  let s := visits n L (b+1)
  let P := fun i => shortcutStep^[i+1] n < 3*2^b
  let f := fun i => 1 / (shortcutStep^[i+1] n : ℝ)
  have lo : s.filter P = visits n L b := by
    ext i
    simp only [s,P,visits,mem_filter,mem_range,pow_succ]
    omega
  have he : s.filter (fun i => ¬P i) = (range L).filter
      (fun i => 3*2^(b+1) ≤ 2*shortcutStep^[i+1] n ∧ shortcutStep^[i+1] n < 3*2^(b+1)) := by
    ext i
    simp only [s,P,visits,mem_filter,mem_range,pow_succ]
    omega
  have hs := sum_filter_add_sum_filter_not s P f
  rw [lo] at hs
  change (∑ i ∈ s, f i) ≤ (∑ i ∈ visits n L b, f i) + cost b
  rw [← hs]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i ∈ s.filter (fun i => ¬P i), (1:ℝ)/(3*2^b) := by
      apply sum_le_sum
      intro i h
      have hx : 3*2^b ≤ shortcutStep^[i+1] n := Nat.le_of_not_gt (mem_filter.mp h).2
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hx
    _ = ((s.filter (fun i => ¬P i)).card:ℝ)/(3*2^b) := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ cost b := by
      rw [he]
      unfold cost
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast shortcut_shell ho L (b+1) hi

theorem series_transfer {n : ℕ} (ho : ¬Even n) (L B : ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L))
    (hf : ∀ i < L, 3*2^B ≤ shortcutStep^[i+1] n)
    {U : ℝ} (hu : ∀ R : ℕ, (∑ t ∈ range R, cost (B+t)) ≤ U) :
    mass n (L+1) ≤ 1/(n:ℝ) + U := by
  have hb (R : ℕ) :
      (∑ i ∈ visits n L (B+R), 1 / (shortcutStep^[i+1] n : ℝ)) ≤
        ∑ t ∈ range R, cost (B+t) := by
    induction R with
    | zero =>
      have he : visits n L B = ∅ := by
        ext i
        simp only [visits,mem_filter,mem_range,notMem_empty,iff_false]
        exact fun h => Nat.not_lt_of_ge (hf i h.1) h.2
      simp [he]
    | succ r h =>
      rw [sum_range_succ,← Nat.add_assoc]
      exact (band ho L (B+r) hi).trans (add_le_add_left h _)
  let M := (range L).sup (fun i => shortcutStep^[i+1] n)
  have hall : visits n L (B+M) = range L := by
    ext i
    simp only [visits,mem_filter,and_iff_left_iff_imp]
    intro h
    have hl : shortcutStep^[i+1] n ≤ M := le_sup (f:=fun i => shortcutStep^[i+1] n) h
    have hp := Nat.lt_two_pow_self (n:=M)
    have hp' := Nat.pow_le_pow_right (by norm_num : 0<2) (by omega : M ≤ B+M)
    omega
  have hh := (hb M).trans (hu M)
  rw [hall] at hh
  rw [mass_next]
  apply add_le_add_right
  simpa only [mass,iterate_succ_apply] using hh

/-- At any positive source time on a simple prefix, a sufficiently
    large gain ratio forces a smaller starting value on the other path. -/
theorem shorter_path {n m j L B : ℕ} {U D : ℝ} (hn : 0<n) (ho : ¬Even n)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L))
    (hf : ∀ i < L, 3*2^B ≤ shortcutStep^[i+1] n)
    (hu : ∀ R : ℕ, (∑ t ∈ range R, cost (B+t)) ≤ U)
    (hD : Real.exp ((U+2/(n:ℝ))/4) ≤ D)
    (hm : 0 < m) (he : shortcutStep^[L+1] n = shortcutStep^[j] m)
    (hg : D * (shortcutSlope (L+1) n:ℝ) * 2^j ≤ (shortcutSlope j m:ℝ) * 2^(L+1)) :
    m < n ∧ MeetsSmaller n := by
  apply smaller_of_advantage hn hm he D _ hg
  apply le_trans _ hD
  apply Real.exp_le_exp.mpr
  rw [show 2/(n:ℝ) = 1/n + 1/n by ring]
  linarith only [series_transfer ho L B hi hf hu]

#print axioms band
#print axioms series_transfer
#print axioms shorter_path
end
end CollatzConjecture.AllLengthMerger


/- A uniform effective upper bound on the visit series, with one
   fair final bit exposed before using the square-root moment. -/
namespace CollatzConjecture.DyadicGainBudget
open Finset Function Real VisitShellCompression AllLengthMerger
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

def r : ℝ := 483 / 500

theorem r_range : 0 < r ∧ r < 1 := by norm_num [r]

private theorem slope_odd (b x : ℕ) : shortcutSlope b x % 2 = 1 := by
  rw [shortcutSlope_eq_three_pow]
  exact Nat.odd_iff.mp (Odd.pow (show Odd (3:ℕ) from ⟨1,rfl⟩))

private theorem one_more (b x : ℕ) :
    shortcutSlope (b+1) x =
    shortcutSlope b x * (if Even (shortcutStep^[b] x) then 1 else 3) := by
  rw [shortcutSlope_add]
  simp [shortcutSlope]

private theorem point (b x : ℕ) :
    Real.sqrt 2 ^ b * ((if 2^b < shortcutSlope (b+1) x then (1:ℝ) else 0) +
    (if 2^b < shortcutSlope (b+1) (x+2^b) then (1:ℝ) else 0)) ≤
      2 * Real.sqrt 3 ^ shortcutOddCount b x := by
  have hs := shortcutIterate_add_pow b x 1
  simp only [mul_one] at hs
  have ha := shortcutSlope_add_pow b x 1
  simp only [mul_one] at ha
  have hpar : Even (shortcutStep^[b] (x+2^b)) ↔ ¬Even (shortcutStep^[b] x) := by
    rw [hs,Nat.even_iff,Nat.even_iff]
    have := slope_odd b x
    omega
  have hh : Real.sqrt 2 ^ b * ((if 2^b < shortcutSlope b x then (1:ℝ) else 0) +
      (if 2^b < shortcutSlope b x * 3 then (1:ℝ) else 0)) ≤
      2 * Real.sqrt 3 ^ shortcutOddCount b x := by
    have hb : (Real.sqrt 2^b)^2=(2:ℝ)^b := by rw [← pow_mul,mul_comm b,pow_mul,Real.sq_sqrt (by norm_num)]
    have hk : (Real.sqrt 3 ^ shortcutOddCount b x)^2=(shortcutSlope b x:ℝ) := by
      rw [← pow_mul,mul_comm (shortcutOddCount b x),pow_mul,Real.sq_sqrt (by norm_num),
        shortcutSlope_eq_three_pow]
      norm_cast
    have hp : 0 < Real.sqrt 3 ^ shortcutOddCount b x := by positivity
    by_cases h : 2^b < shortcutSlope b x
    · have hc : (2:ℝ)^b < shortcutSlope b x := by exact_mod_cast h
      rw [ite_eq_left h,ite_eq_left (show 2^b < shortcutSlope b x * 3 by omega)]
      nlinarith
    · rw [ite_eq_right h]
      by_cases ht : 2^b < shortcutSlope b x * 3
      · have hc : (2:ℝ)^b < (shortcutSlope b x:ℝ)*3 := by exact_mod_cast ht
        rw [ite_eq_left ht]
        nlinarith
      · rw [ite_eq_right ht]; simp
  rw [one_more,one_more,ha]
  by_cases he : Even (shortcutStep^[b] x)
  · rw [ite_eq_left he,ite_eq_right (mt hpar.mp (not_not.mpr he)),mul_one]
    exact hh
  · rw [ite_eq_right he,ite_eq_left (hpar.mpr he),mul_one,add_comm (if 2^b < shortcutSlope b x * 3 then (1:ℝ) else 0)]
    exact hh

theorem high_moment (b : ℕ) :
    Real.sqrt 2 ^ b * ((high (b+1)).card:ℝ) ≤ 2 * (1+Real.sqrt 3)^b := by
  have ht : ((high (b+1)).card:ℝ) =
      ∑ x ∈ range (2^b+2^b), (if 2^b < shortcutSlope (b+1) x then (1:ℝ) else 0) := by
    rw [← sum_filter]
    have he : high (b+1) =
        (range (2^b+2^b)).filter (fun x => 2^b < shortcutSlope (b+1) x) := by
      ext x
      simp only [high,mem_filter,mem_range,pow_succ]
      omega
    rw [he,sum_const,nsmul_eq_mul,mul_one]
  have hm := sum_shortcutOddCount_pow_dyadic (Real.sqrt 3) b 1
  simp only [mul_one,one_smul] at hm
  rw [ht,sum_range_add,← sum_add_distrib,← hm,mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [Nat.add_comm (2^b) x]
  exact point b x

theorem rate : 1+Real.sqrt 3 ≤ Real.sqrt 2 * (2*r) := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hb := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h2 := Real.sqrt_nonneg 2
  have h3 := Real.sqrt_nonneg 3
  have hc : Real.sqrt 3 ≤ 17321/10000 := by nlinarith
  unfold r
  nlinarith

theorem high_bound (b : ℕ) : ((high (b+1)).card:ℝ) ≤ 2 * (2*r)^b := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2 ^ b)
  apply (high_moment b).trans
  rw [show Real.sqrt 2^b * (2*(2*r)^b)=2*(Real.sqrt 2*(2*r))^b by rw [mul_pow]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rate _) (by norm_num)

private theorem end_bound (b : ℕ) (hb : 10 ≤ b) :
    (b:ℝ)+1 ≤ (2*r)^b/20 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [r]
  | succ b hb ih =>
    rw [pow_succ,Nat.cast_succ]
    unfold r at *
    have hx : (10:ℝ) ≤ b := by exact_mod_cast hb
    linarith

theorem cost_bound (b : ℕ) (hb : 10 ≤ b) : cost b ≤ (27/20)*r^b := by
  unfold cost
  push_cast
  apply (div_le_iff₀ (by positivity : (0:ℝ)<3*2^b)).2
  have h := high_bound b
  have he := end_bound b hb
  rw [mul_pow] at h he
  linarith

theorem series_bound (B R : ℕ) (hb : 10 ≤ B) :
    (∑ t ∈ range R, cost (B+t)) ≤ 40*r^B := by
  have hp := r_range.1
  induction R generalizing B with
  | zero => rw [sum_range_zero]; positivity
  | succ R ih =>
    rw [sum_range_succ']
    rw [add_zero, show (∑ t ∈ range R, cost (B+(t+1))) = ∑ t ∈ range R, cost (B+1+t) from by
      apply sum_congr rfl
      intro t _
      rw [show B+(t+1)=B+1+t by omega]]
    apply le_trans (add_le_add (ih (B+1) (by omega)) (cost_bound B hb))
    rw [pow_succ]
    have hpos := pow_pos hp B
    unfold r at *
    linarith
/-- If the terminal value has not occurred before, no earlier values
    repeat either. -/
theorem injective_before {n L : ℕ}
    (hf : ∀ i < L+1, shortcutStep^[i] n ≠ shortcutStep^[L+1] n) :
    Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L) := by
  have haux : ∀ i j : ℕ, i < j → j ≤ L+1 → shortcutStep^[i] n ≠ shortcutStep^[j] n := by
    intro i j h h' eq
    apply hf (L+1-j+i) (by omega)
    rw [iterate_add_apply,eq,←iterate_add_apply,Nat.sub_add_cancel h']
  intro i hi j hj e
  have li := mem_range.mp hi
  have lj := mem_range.mp hj
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim (haux (i+1) (j+1) (by omega) (by omega) e)
  · exact hij
  · exact False.elim (haux (j+1) (i+1) (by omega) (by omega) e.symm)

/-- A factor D sufficient for every first visit. In a proof by contradiction,
    the lower floor for the entire source prefix follows automatically. -/
theorem force {n m L j B : ℕ} (hb : 10 ≤ B) (hn : 3*2^B ≤ n)
    (hf : ∀ i < L+1, shortcutStep^[i] n ≠ shortcutStep^[L+1] n)
    (hm : 0 < m) (he : shortcutStep^[L+1] n = shortcutStep^[j] m)
    (D : ℝ) (hD : Real.exp ((40*r^B+2/(3*2^B))/4) ≤ D)
    (hg : D * (shortcutSlope (L+1) n:ℝ) * 2^j ≤ (shortcutSlope j m:ℝ) * 2^(L+1)) :
    MeetsSmaller n := by
  have hp : 0 < (2:ℕ)^B := by positivity
  have h1 : 1 < n := by omega
  by_contra hno
  have ho : ¬ Even n := fun h => hno (meetsSmaller_of_even h1 h)
  have floor : ∀ i < L, 3*2^B ≤ shortcutStep^[i+1] n := by
    intro i _
    by_contra! hh
    obtain ⟨a,ha⟩ := exists_collatzIterate_eq_shortcutIterate (i+1) n
    exact hno ⟨_,a,0,ReciprocalGainTransfer.positive_iter (by omega : 0<n) (i+1),
      lt_of_lt_of_le hh hn,ha⟩
  have hn' : (3:ℝ)*2^B ≤ n := by exact_mod_cast hn
  have hh : Real.exp ((40*r^B+2/(n:ℝ))/4) ≤ D := by
    apply le_trans _ hD
    apply Real.exp_le_exp.mpr
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
      (by positivity : (0:ℝ)<3*2^B) hn'
    linarith
  exact hno (shorter_path (by omega : 0<n) ho (injective_before hf) floor
    (fun R => series_bound B R hb) hh hm he hg).2

theorem factor_two_pow (B d : ℕ)
    (h : (40*r^B+2/(3*2^B))/4 ≤ d*(0.693:ℝ)) :
    Real.exp ((40*r^B+2/(3*2^B))/4) ≤ (2:ℝ)^d := by
  have he : Real.exp ((d:ℝ)*Real.log 2) = (2:ℝ)^d := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  apply le_trans _ he.le
  exact Real.exp_le_exp.mpr (h.trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9] : (0.693:ℝ) ≤ Real.log 2) (by positivity)))

theorem sufficient_saving (B d : ℕ) (h : (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7)) :
    Real.exp ((40*r^B+2/(3*2^B))/4) ≤ (2:ℝ)^d := by
  apply factor_two_pow
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [r]

/-- One positive criterion using only the two odd counts and the lengths.
    The alternative path may have any number of steps. -/
theorem force_by_counts {n m L j B d : ℕ}
    (hc : (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7))
    (hn : 3*2^B ≤ n)
    (hf : ∀ i < L+1, shortcutStep^[i] n ≠ shortcutStep^[L+1] n)
    (hm : 0 < m) (he : shortcutStep^[L+1] n = shortcutStep^[j] m)
    (hg : 2^(d+j)*3^shortcutOddCount (L+1) n ≤ 2^(L+1)*3^shortcutOddCount j m) :
    MeetsSmaller n := by
  have hb : 10 ≤ B := by omega
  apply force hb hn hf hm he _ (sufficient_saving B d hc)
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
  rw [pow_add] at hg
  have hh : (2:ℝ)^d*2^j*3^shortcutOddCount (L+1) n ≤ 2^(L+1)*3^shortcutOddCount j m := by
    exact_mod_cast hg
  push_cast
  linarith only [hh]

/-- If the original prefix itself has sufficiently few odd steps,
    the alternative path can be empty. No competitor must be supplied. -/
theorem force_by_deficit {n L B d : ℕ}
    (hc : (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7))
    (hn : 3*2^B ≤ n)
    (hf : ∀ i < L+1, shortcutStep^[i] n ≠ shortcutStep^[L+1] n)
    (hg : 2^d*3^shortcutOddCount (L+1) n ≤ 2^(L+1)) : MeetsSmaller n := by
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply force_by_counts (j:=0) hc hn hf (ReciprocalGainTransfer.positive_iter hp (L+1)) rfl
  simpa [shortcutOddCount] using hg

#print axioms high_moment
#print axioms series_bound
#print axioms force
#print axioms force_by_counts
#print axioms force_by_deficit
end
end CollatzConjecture.DyadicGainBudget
