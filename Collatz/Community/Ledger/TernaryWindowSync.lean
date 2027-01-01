import Collatz.Community.Ledger.TernaryWindowGap
import Collatz.Community.Ledger.TernaryWindowResidual

/-! Synchronization for actual ternary donors at full binary precision.
The only external input is TernarySyncCore.LaurentGap, as in n-0a5fc048a6. -/
namespace CollatzConjecture.TernaryWindowSync
open TernarySyncCore TernaryWindowGap TernaryWindowResidual
set_option maxHeartbeats 3200000

theorem sync (gap : LaurentGap) {U V j i l : ℕ} (hj : 1 ≤ j)
    (donor : V = 3^j*(U+1)-1) (window : 2^max i l ≤ U+1)
    (meet : shortcutStep^[i] V = shortcutStep^[l] U) :
    i=l ∧ shortcutOddCount l U = shortcutOddCount i V + j := by
  have v : V+1=3^j*(U+1) := by rw [donor,donor_succ hj]
  have u : U+1=3^0*(U+1) := by simp
  obtain ⟨R,vr,br⟩ := padded v (le_max_left i l) window
  obtain ⟨S,us,bs⟩ := padded u (le_max_right i l) window
  rw [meet] at vr
  have eq := vr.symm.trans us
  have side : max i l-i=0 ∨ max i l-l=0 := by omega
  have ge := compare_scaled gap (b:=j) (f:=shortcutOddCount i V)
    (q:=0+shortcutOddCount l U) side (by omega) br eq
  have le := compare_scaled gap (b:=0) (f:=shortcutOddCount l U)
    (q:=j+shortcutOddCount i V) side.symm (by omega) bs eq.symm
  obtain ⟨e,h⟩ := exponents side (le_antisymm le ge)
  constructor <;> omega

/-- Independent clocks give no additional witnesses in this whole window. -/
theorem contact_iff (gap : LaurentGap) {U V j n : ℕ} (hj : 1 ≤ j)
    (donor : V = 3^j*(U+1)-1) (window : 2^n ≤ U+1) :
    (∃ i ≤ n, ∃ l ≤ n, shortcutStep^[i] V = shortcutStep^[l] U) ↔
      ∃ i ≤ n, shortcutStep^[i] V = shortcutStep^[i] U ∧
        shortcutOddCount i U = shortcutOddCount i V + j := by
  constructor
  · rintro ⟨i,hi,l,hl,h⟩
    have budget := (Nat.pow_le_pow_right (by decide : 0 < 2) (max_le hi hl)).trans window
    obtain ⟨e,g⟩ := sync gap hj donor budget h
    subst l
    exact ⟨i,hi,h,g⟩
  · rintro ⟨i,hi,h,_⟩
    exact ⟨i,hi,i,hi,h⟩

/-- Specialization to the upper exit 3^(h+2)w−1 and any shifted sibling. -/
theorem tower (gap : LaurentGap) {h w j i l : ℕ} (hj : 1 ≤ j) (le : j ≤ h+2)
    (window : 2^max i l ≤ 3^(h+2-j)*w)
    (meet : shortcutStep^[i] (3^(h+2)*w-1) = shortcutStep^[l] (3^(h+2-j)*w-1)) :
    i=l ∧ shortcutOddCount l (3^(h+2-j)*w-1) = shortcutOddCount i (3^(h+2)*w-1)+j := by
  have E : 3^(h+2-j)*w-1+1 = 3^(h+2-j)*w := by
    have : 0 < 2^max i l := by positivity
    omega
  refine sync gap hj ?_ ?_ meet
  · rw [E,← mul_assoc,← pow_add,show j+(h+2-j)=h+2 by omega]
  · rwa [E]

#print axioms sync
#print axioms contact_iff
#print axioms tower
end CollatzConjecture.TernaryWindowSync
