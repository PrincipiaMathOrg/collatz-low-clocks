import Collatz.Community.Ledger.OriginalGapSaving
namespace CollatzConjecture.OriginalGapRows
open Finset Function WholeParentPowerBlocks OriginalGapSaving
def clock (n : ℕ) := 680*n
def span (n : ℕ) := 2^(clock n)
def Good (n b : ℕ) : Prop := shortcutOddCount (clock n) b≤429*n ∧ shortcutOddCount (clock n) (9*b-1)≤429*n
instance (n b : ℕ) : Decidable (Good n b) := by unfold Good;infer_instance
def missed (n a d : ℕ) := (Icc 1 (span n)).filter (fun t=>¬Good n (a+d*t))
theorem missed_bound (n a d : ℕ) (dp : 0<d) :
    gain^n*(missed n a d).card ≤ 2*(a+d+2)*span n := by
  have mp : 0<span n := Nat.two_pow_pos _
  have inject : (missed n a d).card ≤ (WholeParentRarePrefix.bad n ((a+d)*span n)).card := by
    apply card_le_card_of_injOn (fun t => a+d*t) _ 
      (by intro i _ j _ e;exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel e))
    intro t ht
    obtain ⟨inside,fail⟩:=mem_filter.mp ht
    obtain ⟨tp,small⟩:=mem_Icc.mp inside
    change a+d*t ∈ WholeParentRarePrefix.bad n ((a+d)*span n)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by nlinarith only [Nat.mul_pos dp tp],?_⟩,?_⟩
    · have ma:=Nat.le_mul_of_pos_right a mp
      have md:=Nat.mul_le_mul_left d small
      rw [Nat.add_mul];omega
    · unfold Good at fail
      change 429*n < shortcutOddCount (clock n) (a+d*t) ∨ 429*n < shortcutOddCount (clock n) (9*(a+d*t)-1)
      omega
  have cap:=WholeParentRarePrefix.counts n ((a+d)*span n)
  change gain^n*_ ≤ 2*((a+d)*span n+1+span n) at cap
  have final:=(Nat.mul_le_mul_left (gain^n) inject).trans cap
  nlinarith only [final,mp]
theorem exists_good {n a d : ℕ} (dp : 0<d) (enough : 2*(a+d+2)<gain^n) :
    ∃ t∈Icc 1 (span n), Good n (a+d*t) := by
  by_contra! all
  have eqn : missed n a d=Icc 1 (span n) := by
    ext t;simp only [missed,mem_filter];exact and_iff_left_of_imp (all t)
  have cap:=missed_bound n a d dp
  rw [eqn] at cap
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at cap
  exact (Nat.not_lt_of_ge cap) (Nat.mul_lt_mul_of_pos_right enough (Nat.two_pow_pos _))
theorem lifts {n b : ℕ} (pos : 0<b) (good : Good n b) (z : ℕ) : Good n (b+span n*z) := by
  have up : 9*(b+span n*z)-1=(9*b-1)+span n*(9*z) := by
    have h : span n*(9*z)=9*(span n*z) := by ring
    rw [h,Nat.mul_add];omega
  unfold Good at good ⊢
  rw [up]
  simp only [span,shortcutOddCount_add_pow]
  exact good
def Cash (j b : ℕ) := 0<shortcutStep^[j] b ∧ 0<shortcutStep^[j] (9*b-1) ∧
  budget*shortcutStep^[j] b<b ∧ budget*shortcutStep^[j] (9*b-1)<b
theorem pays {n a d : ℕ} (large : 82400≤n) (dp : 0<d) {t : ℕ} (tp : 0<t)
    (good : Good n (a+d*t)) (z : ℕ) : Cash (clock n) (a+d*(t+span n*(z+1))) := by
  let b:=a+d*t
  have bp : 0<b := by dsimp [b];exact Nat.add_pos_right _ (Nat.mul_pos dp tp)
  have eqn : a+d*(t+span n*(z+1))=b+span n*(d*(z+1)) := by dsimp [b];ring
  rw [eqn]
  have gt : 0<d*(z+1) := Nat.mul_pos dp (by omega)
  have size : span n ≤ b+span n*(d*(z+1)) := by
    have h:=Nat.le_mul_of_pos_right (span n) gt;omega
  have pos:=Nat.add_pos_left bp (span n*(d*(z+1)))
  have h:=lifts bp good (d*(z+1))
  have one:=endpoint (B:=b+span n*(d*(z+1))) large size pos (by omega) h.1
  have two:=endpoint (B:=b+span n*(d*(z+1))) large size (show 0<9*(b+span n*(d*(z+1)))-1 by omega) (by omega) h.2
  exact ⟨one.1,two.1,one.2,two.2⟩
theorem uniform_subray (a d : ℕ) (dp : 0<d) : ∃ n t : ℕ, 0<t ∧ t ≤ span n ∧
    ∀ z, Cash (clock n) (a+d*(t+span n*(z+1))) := by
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (2*(a+d+2)) (by decide +kernel : 1<gain)
  let n:=max 82400 k
  have grow:=Nat.pow_le_pow_right (by decide +kernel : 0<gain) (le_max_right 82400 k)
  obtain ⟨t,inside,ok⟩:=exists_good (n:=n) dp (hk.trans_le grow)
  obtain ⟨pos,bound⟩:=mem_Icc.mp inside
  exact ⟨n,t,pos,bound,pays (le_max_left ..) dp pos ok⟩
#print axioms missed_bound
#print axioms pays
#print axioms uniform_subray
end CollatzConjecture.OriginalGapRows
