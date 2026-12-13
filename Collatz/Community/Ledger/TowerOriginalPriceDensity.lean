import Collatz.Community.Ledger.TowerParityAffordability
import Collatz.Community.Ledger.TowerDyadicOriginalRank

/-! At the original Sparse and Three ranks, a common prefix with at most 60n odd steps
on each of the three arms pays both comparisons. The count concerns individual
possible binary prices. Whether every query required by a residual parent is paid
remains open. -/
namespace CollatzConjecture.TowerOriginalPriceDensity
open Finset Function TowerParityPrefixCount TowerParityAllGrades TowerDyadicOriginalRank
open PhysicalBinaryRank AdjacentTowerPayments RankedTowerClockMeetings
open TriplingMersenneSupport (S)

theorem cash_at {n B s v : ℕ} (large : 16 ≤ n) (size : 2^(300*n) ≤ B)
    (low : s ≤ n) (odd : Odd v) (fee : 2^s*v ≤ 2*B) (ok : Good n s v) :
    Small B (shortcutStep^[100*n] (3^(s+2)*v-1)) ∧
    Small B (shortcutStep^[100*n] (3*(3^(s+2)*v)-1)) ∧
    Small B (shortcutStep^[100*n] (9*(3^(s+2)*v)-1)) := by
  have pos : 0 < v := by obtain ⟨j,hj⟩:=odd;omega
  have oneArm (d : ℕ) (dp : 0 < d) (dh : d ≤ 9)
      (good : ¬arm n (d*3^(s+2)) v) : Small B (shortcutStep^[100*n] (d*(3^(s+2)*v)-1)) := by
    simpa only [TowerDyadicOriginalRank.Small,Nat.mul_assoc] using TowerParityAffordability.endpoint large size low pos dp dh fee good
  exact ⟨by simpa using oneArm 1 (by decide) (by decide) (by simpa using ok.1),
    oneArm 3 (by decide) (by decide) ok.2.1,oneArm 9 (by decide) (by decide) ok.2.2⟩

theorem paid_of_certified {n B u : ℕ} (large : 16 ≤ n) (size : 2^(300*n) ≤ B)
    (fee : u ≤ 2*B) (good : Certified n u) : Paid B u := by
  obtain ⟨s,low,v,odd,rfl,ok⟩:=good
  exact ⟨s,v,odd,rfl,100*n,cash_at large size low odd fee ok⟩

open private sparse_wallet three_wallet from Collatz.Community.Ledger.TowerDyadicOriginalRank in
/-- Each passing cofactor pays both labels under the original Sparse Below or the original Three Below on rows 303 and 314. -/
theorem both_ranks {n B s v : ℕ} {P : ℕ → Prop} (large : 16 ≤ n) (size : 2^(300*n) ≤ B)
    (low : s ≤ n) (odd : Odd v) (fee : 2^s*v ≤ 2*B) (ok : Good n s v)
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (S B → TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
      Tower P s v ∧ SameCofactorTowerGap.Gap P (s+2) 2 v) ∧
    ((B%144=91 ∨ B%288=82) → TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      Tower P s v ∧ SameCofactorTowerGap.Gap P (s+2) 2 v) := by
  have hit : Cash B s v := ⟨100*n,cash_at large size low odd fee ok⟩
  exact ⟨fun sp below => pay hit inv (sparse_wallet inv sp below),
    fun rows below => pay hit inv (three_wallet inv (Or.inr rows) below)⟩

noncomputable def unpaid (B : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (2*B)).filter fun u => ¬Paid B u

theorem mem_unpaid {B u : ℕ} : u ∈ unpaid B ↔ u ∈ Icc 1 (2*B) ∧ ¬Paid B u := by
  classical
  simp only [unpaid, mem_filter]

/-- The number of possible positive unpaid prices, uniformly above the stated size. -/
theorem unpaid_count {n B : ℕ} (large : 16 ≤ n) (size : 2^(300*n) ≤ B) :
    (unpaid B).card ≤ 12*B/4^n+3*(n+1)*2^(100*n)+2*B/2^n := by
  classical
  apply (Finset.card_le_card ?_).trans (TowerParityAllGrades.count n B)
  intro u hu
  have h := mem_unpaid.mp hu
  simp only [exceptions,mem_filter]
  exact ⟨h.1,fun good => h.2 (paid_of_certified large size (mem_Icc.mp h.1).2 good)⟩

theorem rate {n B : ℕ} (large : 16 ≤ n) (size : 2^(300*n) ≤ B) :
    2^n*(unpaid B).card ≤ 17*B := by
  have t : 2^n*(12*B/4^n) ≤ 12*B := by
    calc 2^n*(12*B/4^n) ≤ 4^n*(12*B/4^n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
         _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have m : 2^n*(3*(n+1)*2^(100*n)) ≤ 3*B := by
    calc 2^n*(3*(n+1)*2^(100*n)) ≤ 2^n*(3*2^n*2^(100*n)) := by gcongr; exact Nat.lt_two_pow_self
         _ = 3*2^(n+n+100*n) := by rw [pow_add,pow_add]; ring
         _ ≤ 3*B := by gcongr; exact (Nat.pow_le_pow_right (by decide) (by omega : n+n+100*n ≤ 300*n)).trans size
  have tail : 2^n*(2*B/2^n) ≤ 2*B := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  calc 2^n*(unpaid B).card ≤ 2^n*(12*B/4^n+3*(n+1)*2^(100*n)+2*B/2^n) := Nat.mul_le_mul_left _ (unpaid_count large size)
       _ ≤ 17*B := by rw [Nat.mul_add,Nat.mul_add]; omega

theorem uniform_zero (K : ℕ) : ∃ B₀, ∀ B ≥ B₀, K*(unpaid B).card ≤ B := by
  let n := 17*K+16
  refine ⟨2^(300*n),fun B size => ?_⟩
  have large : 16 ≤ n := by dsimp [n]; omega
  have hk : 17*K ≤ 2^n := (show 17*K ≤ n by dsimp [n]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have h := (Nat.mul_le_mul_right (unpaid B).card hk).trans (rate large size)
  rw [Nat.mul_assoc] at h
  omega

end CollatzConjecture.TowerOriginalPriceDensity
