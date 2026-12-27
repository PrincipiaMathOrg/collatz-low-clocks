import Collatz.Community.Ledger.UniformGainForcing

/-! A power strictly below one controls a summable reciprocal
on every simple orbit. The exponent 19/20 is close to the binary
entropy of log(2)/log(3). Only the elementary square root moment
and dyadic visit compression are used here. -/
namespace CollatzConjecture.SummableOrbitWeights
open Function Finset Real VisitShellCompression AllLengthMerger
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

def rate : ℝ := 193186/100000
def base : ℝ := 193187/100000

theorem moment : 1+√3 ≤ √2 * rate := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hb := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h2 := Real.sqrt_nonneg 2
  have h3 := Real.sqrt_nonneg 3
  have hc : √3 ≤ 1732051/1000000 := by nlinarith
  have hd : (1414213:ℝ)/1000000 ≤ √2 := by nlinarith
  unfold rate
  linarith

theorem count_bound (b : ℕ) :
    ((2*(high (b+1)).card+(b+1):ℕ):ℝ) ≤ 6*rate^b := by
  have hh : ((high (b+1)).card:ℝ) ≤ 2*rate^b := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < √2 ^ b)
    apply (DyadicGainBudget.high_moment b).trans
    rw [show √2^b * (2*rate^b)=2*(√2*rate)^b by rw [mul_pow]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) moment _) (by norm_num)
  have he : (b:ℝ)+1 ≤ 2*rate^b := by
    clear hh
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [Nat.cast_succ,pow_succ]
      have hp : 1 ≤ rate^b := one_le_pow₀ (show 1 ≤ rate by norm_num [rate])
      unfold rate at *
      linarith
  push_cast
  linarith

theorem point {x b : ℕ} {w : ℝ} (hx : 2^b ≤ x) (hw : 0 ≤ w)
    (h : w^20 * (x:ℝ)^19 ≤ 1) : w ≤ 1/base^b := by
  have hp : 0 < base := by norm_num [base]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
  rw [one_pow,mul_pow]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (base^20)^b := by rw [← pow_mul,← pow_mul,mul_comm b]
    _ ≤ ((2:ℝ)^19)^b :=
      pow_le_pow_left₀ (by positivity) (by norm_num [base]) _
    _ = ((2:ℝ)^b)^19 := by rw [← pow_mul,← pow_mul,mul_comm b]
    _ ≤ (x:ℝ)^19 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx) _

/-- The bound is independent of the length, starting value and weights. -/
theorem bounded {n : ℕ} (ho : ¬Even n) (L : ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L))
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i < L, (w i)^20 * (shortcutStep^[i+1] n:ℝ)^19 ≤ 1) :
    ∑ i ∈ range L, w i ≤ 1200003 := by
  have hp : 0 < base := by norm_num [base]
  have hr : 0 < rate := by norm_num [rate]
  have hc (b : ℕ) :
      (∑ i ∈ visits n L b, w i) + 1200000*(rate/base)^b ≤ 1200003 := by
    induction b with
    | zero =>
      have hcard : (visits n L 0).card ≤ 3 := by
        rw [← card_range 3]
        apply card_le_card_of_injOn (fun i => shortcutStep^[i+1] n)
        · intro i h
          exact mem_range.mpr (by simpa using (mem_filter.mp h).2)
        · intro i h j g
          exact hi (mem_filter.mp h).1 (mem_filter.mp g).1
      have hw1 : (∑ i ∈ visits n L 0, w i) ≤ 3 := by
        calc
          _ ≤ ∑ _i ∈ visits n L 0, (1:ℝ) := by
            apply sum_le_sum
            intro i him
            have hh := unit_after_odd ho i
            have hh' : 2^0 ≤ shortcutStep^[i+1] n := by omega
            simpa using point hh' (hw i) (hx i (mem_range.mp (mem_filter.mp him).1))
          _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hcard
      rw [pow_zero]
      linarith
    | succ b ih =>
      let U := visits n L (b+1)
      let P := fun i => shortcutStep^[i+1] n < 3*2^b
      let _ : DecidablePred P := fun i => Nat.decLt _ _
      have low : U.filter P = visits n L b := by
        ext i
        simp only [U,P,visits,mem_filter,mem_range,pow_succ]
        omega
      have high' : U.filter (fun i => ¬P i) = (range L).filter
          (fun i => 3*2^(b+1) ≤ 2*shortcutStep^[i+1] n ∧ shortcutStep^[i+1] n < 3*2^(b+1)) := by
        ext i
        simp only [U,P,visits,mem_filter,mem_range,pow_succ]
        omega
      have hmass : (∑ i ∈ U.filter (fun i => ¬P i), w i) ≤ 6*(rate/base)^b := by
        calc
          _ ≤ ∑ _i ∈ U.filter (fun i => ¬P i), 1/base^b := by
            apply sum_le_sum
            intro i him
            obtain ⟨hin,hnp⟩ := mem_filter.mp him
            have hl := mem_range.mp (mem_filter.mp hin).1
            have ht : 3*2^b ≤ shortcutStep^[i+1] n := le_of_not_gt hnp
            exact point (by omega) (hw i) (hx i hl)
          _ = ((U.filter (fun i => ¬P i)).card:ℝ)/base^b := by rw [sum_const,nsmul_eq_mul]; ring
          _ ≤ _ := by
            rw [high',div_pow,← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply le_trans _ (count_bound b)
            exact_mod_cast shortcut_shell ho L (b+1) hi
      have hs := sum_filter_add_sum_filter_not U P w
      rw [low] at hs
      change (∑ i ∈ U, w i) + _ ≤ _
      rw [← hs,pow_succ]
      have hpos : 0 ≤ (rate/base)^b := by positivity
      unfold rate base at *
      linarith only [ih,hmass,hpos]
  let M := (range L).sup (fun i => shortcutStep^[i+1] n)
  have hall : visits n L M = range L := by
    ext i
    simp only [visits,mem_filter,and_iff_left_iff_imp]
    intro h
    have hl : shortcutStep^[i+1] n ≤ M := le_sup (f:=fun i => shortcutStep^[i+1] n) h
    have ht := Nat.lt_two_pow_self (n:=M)
    omega
  have hh := hc M
  rw [hall] at hh
  exact le_trans (le_add_of_nonneg_right (by positivity)) hh

theorem converges {n : ℕ} (ho : ¬Even n)
    (hi : Injective (fun i : ℕ => shortcutStep^[i] n))
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, (w i)^20 * (shortcutStep^[i+1] n:ℝ)^19 ≤ 1) :
    Summable w := by
  apply summable_of_sum_range_le hw (c:=(1200003:ℝ))
  intro L
  refine bounded ho L ?_ w hw (fun i _ => hx i)
  intro i _ j _ he
  have hh : i+1=j+1 := hi he
  omega

#print axioms moment
#print axioms bounded
#print axioms converges
end
end CollatzConjecture.SummableOrbitWeights
