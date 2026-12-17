import Collatz.Community.Ledger.OriginalSharpShellPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace CollatzConjecture.OriginalEntropyFamily
open OriginalSharpShellPrice (candidates)
open OriginalComponentMinimumCount (reps)
open OriginalPhysicalComponents (bad)
open private step from Collatz.Community.Ledger.OriginalSharpShellPrice
open Finset
set_option maxHeartbeats 6000000
noncomputable def rate (τ : ℝ):=(1+(3:ℝ)^τ)/(2:ℝ)^τ
noncomputable def dim (τ : ℝ):=Real.log (rate τ)/Real.log 2

private theorem commute {x : ℝ} (hx : 0≤x) (n : ℕ) (τ : ℝ) : (x^n)^τ=(x^τ)^n :=by
  rw [←Real.rpow_natCast,←Real.rpow_mul hx,mul_comm,Real.rpow_mul hx,Real.rpow_natCast]

theorem shell {τ : ℝ} (nonneg : 0≤τ) (h : ℕ) : ((candidates h).card:ℝ)≤(2:ℝ)^τ*(rate τ)^h :=by
  let A:=(3:ℝ)^τ
  let C:=(2:ℝ)^τ
  have moment : (∑ x∈range (2^h),A^shortcutOddCount h x)=(1+A)^h :=by
    simpa using sum_shortcutOddCount_pow_dyadic A h 1
  have part : (∑ x∈candidates h,A^shortcutOddCount h x)≤(1+A)^h :=by
    rw [←moment];exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
  have weight (x : ℕ) (mem : x∈candidates h) : C^h≤C*A^shortcutOddCount h x :=by
    have natural :=(mem_filter.mp mem).2
    have num : (2:ℝ)^h≤2*(3:ℝ)^shortcutOddCount h x :=by exact_mod_cast natural
    have r:=Real.rpow_le_rpow (by positivity) num nonneg
    rw [commute (by norm_num),Real.mul_rpow (by norm_num) (by positivity),commute (by norm_num)] at r
    exact r
  refine le_of_mul_le_mul_right ?_ (by positivity : 0<C^h)
  calc
    _ = ∑ _v∈candidates h,C^h :=by simp
    _ ≤ ∑ v∈candidates h,C*A^shortcutOddCount h v :=sum_le_sum fun v hv=>weight v hv
    _ = C*(∑ v∈candidates h,A^shortcutOddCount h v) :=(mul_sum ..).symm
    _ ≤ C*(1+A)^h :=mul_le_mul_of_nonneg_left part (by positivity)
    _ = _ :=by
      have e : rate τ*C=1+A :=by unfold rate C A;exact div_mul_cancel₀ _ (by positivity)
      rw [mul_assoc,←mul_pow,e]

private theorem coeff {τ : ℝ} (lo : 0≤τ) (hi : τ≤1) : (2:ℝ)^τ≤2 ∧ 3/2≤rate τ :=by
  have bounded : (2:ℝ)^τ≤2 :=(Real.rpow_le_rpow_of_exponent_le (by norm_num) hi).trans_eq (Real.rpow_one _)
  have b3 : (2:ℝ)^τ≤(3:ℝ)^τ :=Real.rpow_le_rpow (by norm_num) (by norm_num) lo
  refine ⟨bounded,(le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem count {τ : ℝ} (lo : 0≤τ) (hi : τ≤1) (h : ℕ) : ((reps (2^h)).card:ℝ)≤4*(rate τ)^h :=by
  induction h with
  | zero=>
    have bound : (reps 1).card≤1 :=(card_le_card (filter_subset _ _)).trans_eq (card_range _)
    norm_num only [pow_zero,mul_one]
    exact_mod_cast bound.trans (by decide : 1≤4)
  | succ h ih=>
    have next : ((reps (2^(h+1))).card:ℝ)≤(reps (2^h)).card+(candidates h).card :=by exact_mod_cast step h
    apply (next.trans (add_le_add ih (shell lo h))).trans
    obtain ⟨a,b⟩:=coeff lo hi
    have ratio : 0≤rate τ:=by linarith
    have c : (4:ℝ)+2^τ≤4*rate τ :=by linarith
    have m:=mul_le_mul_of_nonneg_right c (pow_nonneg ratio h)
    rw [add_mul] at m;rw [pow_succ];nlinarith only [m]

theorem all_sizes {τ : ℝ} (lo : 0≤τ) (hi : τ≤1) {N : ℕ} (pos : 0<N) :
    ((bad N).card:ℝ)≤4*(2*(N:ℝ))^(dim τ) :=by
  have r:= (coeff lo hi).2
  have rp : 0<rate τ:=by linarith
  have dnon : 0≤dim τ :=div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have eq : (2:ℝ)^(dim τ)=rate τ :=by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold dim
    have e : Real.log 2*(Real.log (rate τ)/Real.log 2)=Real.log (rate τ) :=by field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
    rw [e,Real.exp_log rp]
  let h:=N.log2+1
  have low : 2^h≤2*N :=by unfold h;rw [pow_succ];simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Nat.log2_self_le pos.ne')
  have high : N<2^h :=Nat.lt_log2_self
  have inc : bad N⊆reps (2^h) :=by
    intro x hx
    obtain ⟨_,lim,fix,_⟩:=OriginalBadRepresentatives.mem.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (lim.trans_lt high),fix⟩
  have bound :=(show ((bad N).card:ℝ)≤(reps (2^h)).card by exact_mod_cast card_le_card inc).trans (count lo hi h)
  rw [←eq,←commute (by norm_num)] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast low) dnon) (by norm_num))
#print axioms all_sizes
end CollatzConjecture.OriginalEntropyFamily
