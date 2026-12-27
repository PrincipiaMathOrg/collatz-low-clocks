import Collatz.Community.Ledger.BalancedAlternatingDonors

/- The least positive start that ever reaches a given height cannot
   merge with any smaller start on the way up, even with no bound on
   the other clock. The threshold 3^H-1 is reached from 2^H-1.
   No convergence input or finite-interval check. -/
namespace CollatzConjecture.FirstHighVisit
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 600000

def Hits (B n : ℕ) : Prop := 0 < n ∧ ∃ k : ℕ, B ≤ shortcutStep^[k] n + 1

def MergeBy (H n : ℕ) : Prop :=
  ∃ h m j : ℕ, h ≤ H ∧ 0 < m ∧ m < n ∧ shortcutStep^[h] n = shortcutStep^[j] m

theorem first_source_protected {n B H : ℕ}
    (hleast : ∀ m, Hits B m → n ≤ m)
    (hfuture : ∃ k, H ≤ k ∧ B ≤ shortcutStep^[k] n + 1) :
    ¬ MergeBy H n := by
  rintro ⟨h,m,j,hh,hm,hlt,heq⟩
  obtain ⟨k,hk,hB⟩ := hfuture
  apply Nat.not_le_of_lt hlt
  apply hleast m
  refine ⟨hm,k-h+j,?_⟩
  rwa [iterate_add_apply, ← heq, ← iterate_add_apply, Nat.sub_add_cancel (by omega : h ≤ k)]

theorem upward_bound (n k : ℕ) :
    2^k*(shortcutStep^[k] n+1) ≤ 3^k*(n+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : 2 * (shortcutStep (shortcutStep^[k] n)+1) ≤ 3*(shortcutStep^[k] n+1) := by
      have ht := two_mul_step (shortcutStep^[k] n)
      split_ifs at ht <;> omega
    rw [iterate_succ_apply',pow_succ,pow_succ]
    calc
      _ = 2^k*(2*(shortcutStep (shortcutStep^[k] n)+1)) := by ring
      _ ≤ 2^k*(3*(shortcutStep^[k] n+1)) := Nat.mul_le_mul_left _ hs
      _ = 3*(2^k*(shortcutStep^[k] n+1)) := by ring
      _ ≤ 3*(3^k*(n+1)) := Nat.mul_le_mul_left 3 ih
      _ = _ := by ring

theorem time_lower_bound {H n k : ℕ} (hn : n < 2^H)
    (h : 3^H ≤ shortcutStep^[k] n + 1) : H ≤ k := by
  by_contra! hlt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hl : 2^k*3^H ≤ 3^k*2^H :=
    (Nat.mul_le_mul_left (2^k) h).trans
      ((upward_bound n k).trans (Nat.mul_le_mul_left (3^k) hn))
  have he : H=k+(d+1) := by omega
  rw [he,pow_add 3 k (d+1),pow_add 2 k (d+1)] at hl
  have hp := Nat.mul_lt_mul_of_pos_left (two_three_gap d) (by positivity : 0<2^k*3^k)
  nlinarith only [hl,hp]

theorem one_stays_small (k : ℕ) : shortcutStep^[k] 1 ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := two_mul_step (shortcutStep^[k] 1)
    rw [iterate_succ_apply']
    split_ifs at ht with h
    · omega
    · rw [Nat.even_iff] at h
      omega

/-- No uniform forward cutoff, with even an unrestricted visitor time.
    The witness is a least start, not necessarily the displayed power minus one. -/
theorem no_fixed_horizon (H : ℕ) (hH : 2 ≤ H) :
    ∃ n : ℕ, 1 < n ∧ n < 2^H ∧ Hits (3^H) n ∧ ¬MergeBy H n := by
  classical
  have ht : 4 ≤ (2:ℕ)^H := Nat.pow_le_pow_right (by norm_num : 0<2) hH
  have hu : 9 ≤ (3:ℕ)^H := Nat.pow_le_pow_right (by norm_num : 0<3) hH
  have hex : Hits (3^H) (2^H-1) := by
    have he := all_odd_prefix H 1 (by norm_num)
    simp only [Nat.mul_one] at he
    exact ⟨by omega,H,by rw [he]; omega⟩
  have ex : ∃ n, Hits (3^H) n := ⟨_,hex⟩
  let n := Nat.find ex
  have hall : ∀ m, Hits (3^H) m → n ≤ m := fun _ hm => Nat.find_min' ex hm
  have hn : n < 2^H := by have := hall _ hex; omega
  have hv : Hits (3^H) n := Nat.find_spec ex
  obtain ⟨hp,k,hk⟩ := hv
  have h1 : 1 < n := by
    by_contra! hs
    rw [show n=1 by omega] at hk
    have := one_stays_small k
    omega
  exact ⟨n,h1,hn,⟨hp,k,hk⟩,first_source_protected hall ⟨k,time_lower_bound hn hk,hk⟩⟩

theorem beyond_71 : ∃ n : ℕ, 1 < n ∧ n < 2^71 ∧ ¬MergeBy 71 n := by
  obtain ⟨n,h,l,_,p⟩ := no_fixed_horizon 71 (by norm_num)
  exact ⟨n,h,l,p⟩

#print axioms first_source_protected
#print axioms no_fixed_horizon
#print axioms beyond_71
end CollatzConjecture.FirstHighVisit
