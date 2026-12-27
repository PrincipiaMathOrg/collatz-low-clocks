import Collatz.Community.Ledger.OriginalNearEntropyMoment
import Collatz.Community.Ledger.OriginalComponentMinimumCount
import Collatz.Community.Ledger.OriginalBadRepresentatives
namespace CollatzConjecture.OriginalSharpShellPrice
open OriginalComponentMinimumCount (reps)
open OriginalPhysicalComponents (bad rep)
open private heavy from Collatz.Community.Ledger.OriginalComponentMinimumCount
open private a c commute from Collatz.Community.Ledger.OriginalNearEntropyMoment
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 5000

noncomputable abbrev R : ℝ:=271006535/140286102
def candidates (h : ℕ):=(range (2^h)).filter fun x=>2^h≤2*3^shortcutOddCount h x
private theorem weight {h j : ℕ} (high : (2:ℕ)^h≤2*3^j) : c^h≤(3/2)*a^j :=by
  have u:=pow_le_pow_left₀ (by positivity) (by norm_num [c] : c^43≤(2:ℝ)^21) h
  have v:=pow_le_pow_left₀ (by positivity) (by norm_num [a] : (3:ℝ)^21≤a^43) j
  rw [commute c 43,commute 2 21] at u
  rw [commute a 43,commute 3 21] at v
  have num : (2:ℝ)^h≤2*3^j :=by exact_mod_cast high
  have p:=pow_le_pow_left₀ (by positivity) num 21
  have val : (c^h)^43≤((3/2)*a^j)^43 :=calc
    _ ≤ ((2:ℝ)^h)^21 :=u
    _ ≤ (2*3^j)^21 :=p
    _ = 2^21*((3:ℝ)^j)^21 :=mul_pow ..
    _ ≤ (3/2)^43*(a^j)^43 :=mul_le_mul (by norm_num) v (by positivity) (by positivity)
    _ = _ :=(mul_pow ..).symm
  exact le_of_pow_le_pow_left₀ (by decide : 43≠0) (by positivity) val

theorem shell_bound (h : ℕ) : ((candidates h).card:ℝ)≤(3/2)*R^h :=by
  have moment : (∑ x∈range (2^h),a^shortcutOddCount h x)=(1+a)^h :=by
    simpa using sum_shortcutOddCount_pow_dyadic a h 1
  have part : (∑ x∈candidates h,a^shortcutOddCount h x)≤(1+a)^h :=by
    rw [←moment];exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
  refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ)<c^h)
  calc
    _ = ∑ _v∈candidates h,c^h :=by simp
    _ ≤ ∑ v∈candidates h,(3/2)*a^shortcutOddCount h v :=sum_le_sum fun v hv=>weight (mem_filter.mp hv).2
    _ = (3/2)*(∑ v∈candidates h,a^shortcutOddCount h v) :=(mul_sum ..).symm
    _ ≤ (3/2)*(1+a)^h :=mul_le_mul_of_nonneg_left part (by positivity)
    _ = _ :=by rw [mul_assoc,←mul_pow,show R*c=1+a by norm_num [R,c,a]]

private theorem step (h : ℕ) : (reps (2^(h+1))).card≤(reps (2^h)).card+(candidates h).card :=by
  classical
  let M:=2^h
  let upper:=(candidates h).image fun j=>M+j
  have inc : reps (2^(h+1))⊆reps M ∪ upper :=by
    intro x hx
    obtain ⟨rangeX,fixed⟩:=mem_filter.mp hx
    have size:=mem_range.mp rangeX
    have top : x<M+M :=by change x<2^h+2^h;rw [pow_succ] at size;omega
    by_cases first : x<M
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr first,fixed⟩)
    let j:=x-M
    have sum : M+j=x :=by unfold j;omega
    have jm : j<M :=by unfold j;omega
    have mod : x%M=j :=by rw [←sum,Nat.add_mod_left,Nat.mod_eq_of_lt jm]
    have lost:=heavy (Nat.le_of_not_gt first) fixed
    have equal : shortcutOddCount h j=shortcutOddCount h x :=by rw [←mod];exact shortcutOddCount_mod_pow h x
    apply mem_union_right _
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr jm,by rw [equal];exact lost⟩,sum⟩
  have bound:=(card_le_card inc).trans (card_union_le _ _)
  exact bound.trans (Nat.add_le_add_left card_image_le _)

theorem count (h : ℕ) : ((reps (2^h)).card:ℝ)≤2*R^h :=by
  induction h with
  | zero=>
    have bound : (reps 1).card≤1 :=(card_le_card (filter_subset _ _)).trans_eq (card_range _)
    norm_num only [pow_zero,mul_one]
    exact_mod_cast bound.trans (by decide : 1≤2)
  | succ h ih=>
    have next : ((reps (2^(h+1))).card:ℝ)≤(reps (2^h)).card+(candidates h).card :=by exact_mod_cast step h
    apply (next.trans (add_le_add ih (shell_bound h))).trans
    have coeff : (2:ℝ)+3/2≤2*R :=by norm_num [R]
    have m:=mul_le_mul_of_nonneg_right coeff (show 0≤R^h by positivity)
    rw [add_mul] at m
    rw [pow_succ]
    nlinarith only [m]

theorem all_sizes {N : ℕ} (pos : 0<N) : (bad N).card^1159≤2^1159*(2*N)^1101 :=by
  let h:=N.log2+1
  have low : 2^h≤2*N :=by unfold h;rw [pow_succ];simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Nat.log2_self_le pos.ne')
  have hi : N<2^h :=Nat.lt_log2_self
  have inc : bad N⊆reps (2^h) :=by
    intro v hv
    obtain ⟨_,lim,fixed,_⟩:=OriginalBadRepresentatives.mem.mp hv
    exact mem_filter.mpr ⟨mem_range.mpr (lim.trans_lt hi),fixed⟩
  have upper : ((bad N).card:ℝ)≤2*R^h :=(show ((bad N).card:ℝ)≤(reps (2^h)).card by exact_mod_cast card_le_card inc).trans (count h)
  have rational : R^1159≤(2:ℝ)^1101 :=by norm_num [R]
  have scale:=pow_le_pow_left₀ (by positivity) rational h
  have final : ((bad N).card:ℝ)^1159≤2^1159*(2^h:ℝ)^1101 :=calc
    _ ≤ (2*R^h)^1159 :=pow_le_pow_left₀ (by positivity) upper _
    _ = 2^1159*(R^1159)^h :=by rw [mul_pow,commute R h 1159]
    _ ≤ 2^1159*((2:ℝ)^1101)^h :=mul_le_mul_of_nonneg_left scale (by positivity)
    _ = _ :=by rw [commute (2:ℝ) 1101 h]
  have nat : (bad N).card^1159≤2^1159*(2^h)^1101 :=by exact_mod_cast final
  exact nat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))
#print axioms shell_bound
#print axioms count
#print axioms all_sizes
end CollatzConjecture.OriginalSharpShellPrice
