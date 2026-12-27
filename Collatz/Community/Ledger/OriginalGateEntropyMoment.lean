import Collatz.Community.Ledger.TriplingMixedInverseWalletSlope
import Collatz.Community.Ledger.OriginalEntropyExponent
import Collatz.Community.Ledger.OriginalAffineClockWindow
namespace CollatzConjecture.OriginalGateEntropyMoment
open OriginalEntropyFamily (rate)
def rare (p n : ℕ) := (Finset.range (2^(20*n))).filter fun x=>2^(20*n)≤13*p^2*3^shortcutOddCount (20*n) x
open OriginalAffineClockWindow (bad badArm)
open private commute from Collatz.Community.Ledger.OriginalEntropyFamily

open Finset
set_option maxHeartbeats 6000000
theorem rare_bound {τ : ℝ} (nonneg : 0≤τ) (p n : ℕ) : ((rare p n).card:ℝ)≤(13*(p:ℝ)^2)^τ*(rate τ)^(20*n) :=by
  let A:=(3:ℝ)^τ
  let C:=(2:ℝ)^τ
  have moment : (∑ x∈range (2^(20*n)),A^shortcutOddCount (20*n) x)=(1+A)^(20*n) :=by
    simpa using sum_shortcutOddCount_pow_dyadic A (20*n) 1
  have part : (∑ x∈rare p n,A^shortcutOddCount (20*n) x)≤(1+A)^(20*n) :=by
    rw [←moment];exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
  have weight (x : ℕ) (mem : x∈rare p n) : C^(20*n)≤(13*(p:ℝ)^2)^τ*A^shortcutOddCount (20*n) x :=by
    have natural :=(mem_filter.mp mem).2
    have num : (2:ℝ)^(20*n)≤(13*(p:ℝ)^2)*(3:ℝ)^shortcutOddCount (20*n) x :=by exact_mod_cast natural
    have r:=Real.rpow_le_rpow (by positivity) num nonneg
    rw [commute (by norm_num),Real.mul_rpow (by positivity) (by positivity),commute (by norm_num)] at r
    exact r
  refine le_of_mul_le_mul_right ?_ (by positivity : 0<C^(20*n))
  calc
    _ = ∑ _v∈rare p n,C^(20*n) :=by simp
    _ ≤ ∑ v∈rare p n,(13*(p:ℝ)^2)^τ*A^shortcutOddCount (20*n) v :=sum_le_sum fun v hv=>weight v hv
    _ = (13*(p:ℝ)^2)^τ*(∑ v∈rare p n,A^shortcutOddCount (20*n) v) :=(mul_sum ..).symm
    _ ≤ (13*(p:ℝ)^2)^τ*(1+A)^(20*n) :=mul_le_mul_of_nonneg_left part (by positivity)
    _ = _ :=by
      have e : rate τ*C=1+A :=by unfold rate C A;exact div_mul_cancel₀ _ (by positivity)
      rw [mul_assoc,←mul_pow,e]

theorem expensive {b p H x : ℕ} (cap : x≤12*b) (size : 2^H≤b)
    (lost : b≤p^2*shortcutStep^[H] x) : 2^H≤13*p^2*3^shortcutOddCount H x :=by
  let o:=shortcutOddCount H x
  have affine:=TriplingMixedInverseWalletSlope.mixed_affine_bound H x
  change 2^H*(shortcutStep^[H] x+1)≤3^o*x+3^o*2^(H-o) at affine
  have scale : 2^(H-o)≤b :=(Nat.pow_le_pow_right (by decide) (Nat.sub_le H o)).trans size
  have xbound : x+2^(H-o)≤13*b :=by omega
  have a : 2^H*shortcutStep^[H] x≤3^o*(13*b) :=by
    rw [←Nat.mul_add] at affine
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (affine.trans (Nat.mul_le_mul_left _ xbound))
  have l:=Nat.mul_le_mul_left (2^H) lost
  have h:=Nat.mul_le_mul_left (p^2) a
  apply Nat.le_of_mul_le_mul_right _ ((Nat.two_pow_pos H).trans_le size)
  change 2^H*b≤13*p^2*3^o*b
  nlinarith only [l,h]

theorem arm_count {τ : ℝ} (nonneg : 0≤τ) {wallet : ℕ→ℕ} {p n lo C D : ℕ} (size : ∀ v,2*(2:ℕ)^(20*n)≤wallet (lo+v))
    (odd : Odd D) (cap : ∀ t,C+D*t≤12*wallet t) :
    ((badArm wallet p n lo C D).card:ℝ)≤(13*(p:ℝ)^2)^τ*(rate τ)^(20*n) :=by
  let M:=2^(20*n)
  let id (v : ℕ):=(C+D*(lo+v))%M
  have cop : M.Coprime D :=(Nat.coprime_two_right.mpr odd).symm.pow_left _
  have cnt : (badArm wallet p n lo C D).card≤(rare p n).card :=by
    apply card_le_card_of_injOn id
    · intro v hv
      obtain ⟨_,lost⟩:=mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      change 2^(20*n)≤13*p^2*3^shortcutOddCount (20*n) ((C+D*(lo+v))%2^(20*n))
      rw [shortcutOddCount_mod_pow]
      exact expensive (cap _) (by have := size v;omega) lost
    · intro v hv w hw eq
      have l:=(mem_range.mp (mem_filter.mp hv).1)
      have r:=(mem_range.mp (mem_filter.mp hw).1)
      have cong : C+D*(lo+v) ≡ C+D*(lo+w) [MOD M] :=eq
      have shifted:=(Nat.ModEq.add_left_cancel' C cong).cancel_left_of_coprime cop
      have rest:=Nat.ModEq.add_left_cancel' lo shifted
      simpa only [M,Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] using rest
  exact (show ((badArm wallet p n lo C D).card:ℝ)≤(rare p n).card by exact_mod_cast cnt).trans (rare_bound nonneg p n)

theorem count {τ : ℝ} (nonneg : 0≤τ) {wallet : ℕ→ℕ} {p n lo A B C D : ℕ}
    (size : ∀ v,2*(2:ℕ)^(20*n)≤wallet (lo+v))
    (bi : Odd B) (di : Odd D) (left : ∀ t,A+B*t≤12*wallet t) (right : ∀ t,C+D*t≤12*wallet t) :
    ((bad wallet p n lo A B C D).card:ℝ)≤2*(13*(p:ℝ)^2)^τ*(rate τ)^(20*n) :=by
  have l:=arm_count (p:=p) nonneg size bi left
  have h:=arm_count (p:=p) nonneg size di right
  have joint:=card_union_le (badArm wallet p n lo A B) (badArm wallet p n lo C D)
  have join : ((bad wallet p n lo A B C D).card:ℝ)≤(badArm wallet p n lo A B).card+(badArm wallet p n lo C D).card := by exact_mod_cast joint
  linarith

#print axioms count
end CollatzConjecture.OriginalGateEntropyMoment
