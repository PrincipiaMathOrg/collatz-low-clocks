import Collatz.Community.Ledger.SparseShareDyadicUnion
import Collatz.Community.Ledger.OriginalWalletGraph

/-!
# A positive relative share of unconditional physical meetings on S

The 256 classes already counted in SparseShareDyadicUnion have something
stronger than two paid outcomes. Their physical iterates are equal at the
same recorded ordinary clock. This file checks the two affine coefficients
and sends the existing disjoint source windows into the direct-meeting set.
-/

namespace CollatzConjecture.SparseDirectMeetingShare

open Function Finset FullHorizonOccupancy FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open SparseShareDyadicUnion
open private window window_lower mem_fact parMap_val srcBig disj from
  Collatz.Community.Ledger.SparseShareDyadicUnion

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def mergeChk (r : ℕ × ℕ × ℕ) : Bool :=
  let B := 15584842 + 9437184*r.1
  let L := r.2.1
  let U := r.2.2
  decide (L=U ∧ L≤40 ∧
    shortcutStep^[L] B = shortcutStep^[U] (9*B-1) ∧
    shortcutSlope L B*(9895604649984/2^L) =
      shortcutSlope U (9*B-1)*(89060441849856/2^U))

private theorem rows_merge : rows.all mergeChk=true := by decide +kernel

def Direct40 (B : ℕ) : Prop :=
  ∃ j≤40, shortcutStep^[j] B=shortcutStep^[j] (9*B-1)

open Classical in
noncomputable def directUpTo (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun B => S B ∧ Direct40 B)

theorem class_merge {tau : ℕ} (hit : tau∈taus) (s : ℕ) :
    Direct40 (15584842 + 9437184*tau + 9895604649984*s) := by
  rw [taus,List.mem_toFinset,List.mem_map] at hit
  obtain ⟨r,hr,rfl⟩ := hit
  have c := cert_of_chk (List.all_eq_true.mp rows_ok r hr)
  have m := List.all_eq_true.mp rows_merge r hr
  simp only [mergeChk,decide_eq_true_eq] at m
  obtain ⟨cl,le,first,coef⟩ := m
  have e : _ :=
    calc
      shortcutStep^[r.2.1] (15584842+9437184*r.1+9895604649984*s)
        = shortcutStep^[r.2.1] (15584842+9437184*r.1) +
            (shortcutSlope r.2.1 (15584842+9437184*r.1)*(9895604649984/2^r.2.1))*s := by
              rw [low_orbit c,Nat.mul_assoc]
      _ = shortcutStep^[r.2.2] (9*(15584842+9437184*r.1+9895604649984*s)-1) := by
              rw [up_orbit c,first,coef,Nat.mul_assoc]
  exact ⟨r.2.1,le,by rw [cl]; simpa only [cl] using e⟩

private theorem count_direct {m X : ℕ} (bound : 2^(m+59)≤ X) :
    256 * tot dyadicBarrier m ≤ 4 * (directUpTo X).card := by
  classical
  have hA : (2 : ℕ) ^ (m + 59) = 2 ^ (m + 13 + 1) * 35184372088832 := by
    rw [show m + 59 = m + 13 + 1 + 45 by omega, pow_add]
    norm_num
  have total : 256 * tot dyadicBarrier m ≤ ∑ tau ∈ taus, 4 * (window tau m).card := by
    have h := Finset.sum_le_sum (fun tau (ht : tau ∈ taus) => window_lower ht m)
    rw [Finset.sum_const, taus_card, smul_eq_mul] at h
    exact h
  have windows : ∑ tau ∈ taus, 4 * (window tau m).card = 4 * (srcBig m).card := by
    rw [← Finset.mul_sum, srcBig, Finset.card_biUnion (disj m)]
  have host : (srcBig m).image parMap ⊆ directUpTo X := by
    intro B hB
    obtain ⟨n, hn, hBn⟩ := Finset.mem_image.mp hB
    obtain ⟨tau, htau, hnw⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨jL, jU, c⟩ := cert_of_mem htau
    obtain ⟨s, hs1, hs2, hns⟩ := mem_fact htau hnw
    have live : Live n := (mem_filter.mp hnw).2.2
    have hA1 : 1 ≤ (2 : ℕ) ^ (m + 13 + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hnlt := c.nlt
    rw [hns] at live
    rw [← hBn, hns, parMap_val]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, sparse_mem live, class_merge htau s⟩
    omega
  have imageCard : ((srcBig m).image parMap).card = (srcBig m).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨tx, htx, hax⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨ty, hty, hby⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨sa, -, -, hsa⟩ := mem_fact htx hax
    obtain ⟨sb, -, -, hsb⟩ := mem_fact hty hby
    rw [hsa, parMap_val] at hab
    rw [hsb, parMap_val] at hab
    rw [hsa, hsb]
    omega
  rw [windows, ←imageCard] at total
  exact total.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card host))

theorem direct_share (X : ℕ) (large : 2^59≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 451728*2^56*(directUpTo X).card := by
  classical
  have e59 : (2 : ℕ) ^ 59 = 576460752303423488 := by norm_num
  have xp : X ≠ 0 := by rw [e59] at large; omega
  have lx : 59 ≤ X.log2 := (Nat.le_log2 xp).mpr large
  let m := X.log2 - 59
  have em : m + 59 = X.log2 := by dsimp only [m]; omega
  have bound : 2 ^ (m + 59) ≤ X := em ▸ Nat.log2_self_le xp
  have lower := count_direct bound
  have allS := SymmetricShare.sparse_le_tot X
    ((by norm_num : (51208120046 : ℕ) ≤ 2 ^ 59).trans large)
  have growth := tot_add_le dyadicBarrier m 64
  rw [show m + 64 = X.log2 + 5 by omega] at growth
  have scale : 256 * (SymmetricShare.sparseUpTo X).card ≤
      451728 * 2^64 * (directUpTo X).card := by
    calc 256 * (SymmetricShare.sparseUpTo X).card
        ≤ 256 * (18822 * (6 * tot dyadicBarrier (X.log2 + 5))) := Nat.mul_le_mul_left _ allS
      _ ≤ 256 * (18822 * (6 * (2^64 * tot dyadicBarrier m))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ growth))
      _ = 18822 * 6 * 2^64 * (256 * tot dyadicBarrier m) := by ring
      _ ≤ 18822 * 6 * 2^64 * (4 * (directUpTo X).card) := Nat.mul_le_mul_left _ lower
      _ = _ := by ring
  rw [show (451728:ℕ)*2^64=256*(451728*2^56) by decide,mul_assoc] at scale
  exact Nat.le_of_mul_le_mul_left scale (by decide)

#print axioms direct_share

end CollatzConjecture.SparseDirectMeetingShare
