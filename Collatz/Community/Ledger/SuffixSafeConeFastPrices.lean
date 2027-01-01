import Collatz.Community.Ledger.SuffixSafeConePhysicalScreen

namespace CollatzConjecture.SuffixSafeWallet.ConeFastPrices
open TriplingOneFamilySparseRequests ConePriceScreen ConePhysicalCheck ConePhysicalBoards

def step (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2
theorem step_eq (n : ℕ) : step n=shortcutStep n := by simp [step,shortcutStep,Nat.even_iff]

def dropsAt (n : ℕ) : ℕ → ℕ → Bool
  | 0,x => decide (0<x ∧ x<n)
  | k+1,x => decide (0<x ∧ x<n) || dropsAt n k (step x)

theorem drops_eq (n k x : ℕ) : dropsAt n k x=drops n k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [dropsAt,drops,step_eq,ih]

/-- The literal zero-row source is 4B−1; use the primitive logarithm for its exact binary horizon. -/
def zeroRow (B : ℕ) := decide (154≤B ∧ B%144=10) &&
  !dropsAt (4*B-1) ((4*B-1).log2+1) (4*B-1)

theorem zero_of_live {B : ℕ} (live : liveRay Nat.size firstRay B=true) : zeroRow B=true := by
  unfold liveRay at live
  split at live
  · rename_i guard
    have low : 154≤B := guard.2.1
    have phase : B%144=10 := guard.2.2
    have both:=Bool.and_eq_true_iff.mp live
    have parentEq:=of_decide_eq_true both.1
    change 154+144*((B-154)/144)=B at parentEq
    have sourceEq : 615+576*((B-154)/144)=4*B-1 := by omega
    have no:=both.2
    change (!drops (615+576*((B-154)/144)) (Nat.size (615+576*((B-154)/144))) (615+576*((B-154)/144)))=true at no
    rw [sourceEq] at no
    have positive : 0<4*B-1 := by omega
    have sz : (4*B-1).size=(4*B-1).log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le positive.ne'))
    rw [sz] at no
    simpa [zeroRow,low,phase,drops_eq] using no
  · contradiction

def eligible (B : ℕ) := passes 65536 binary denied65536 (B/144) ||
  passes 62208 mixed denied62208 (B/144) || passes 59049 ternary denied59049 (B/144) || zeroRow B

theorem of_original {B : ℕ} (h : ConePhysicalScreen.eligible B=true) : eligible B=true := by
  rcases Bool.or_eq_true_iff.mp h with other|first
  · exact Bool.or_eq_true_iff.mpr (Or.inl other)
  · exact Bool.or_eq_true_iff.mpr (Or.inr (zero_of_live first))

end CollatzConjecture.SuffixSafeWallet.ConeFastPrices
