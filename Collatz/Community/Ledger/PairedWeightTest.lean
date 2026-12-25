import Collatz.Community.Ledger.TwoNeighborWinners

/-! Joint pruning of the original start and a close winning rival.
The tests below are necessary, at any source horizon up to 101.
Numerical enumeration of particular intervals is separate. -/
namespace CollatzConjecture.PairedWeightTest
open TwoNeighborWinners
open Function Finset CommonContinuation ExactArrival LongClockLattice
open LongClockDescent LongVisitorDetour AsymmetricRivalGap RivalReciprocal
open ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
noncomputable section


theorem floor101 {n : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n) (i : ℕ)
    (hi : i≤101) : 1 ≤ gain i n := by
  have hs := self (show 0 < n by omega)
  have ha : Above n i n := ⟨le_rfl, fun t _ => (hs.future t).floor hno⟩
  have hb : Budget n i := by unfold Budget; omega
  by_contra! hg
  have hg' : gain i n < gain 0 n := by simpa [gain,shortcutSlope] using hg
  have hw : 101 < width := by unfold width; norm_num
  have h := lower (j:=0) hb ha (by omega) (by omega) (m:=shortcutStep^[i] n) rfl
    (by rw [zero,← zero n]; exact (gain_order (by omega) (by omega)).mp hg')
  exact (not_lt_of_ge ((hs.future i).floor hno)) h


def Both (n m H : ℕ) : Prop :=
  (∀ i ≤ 101, 1 ≤ gain i n) ∧ (∀ i ≤ 101, 1 ≤ gain i m) ∧
  n%3 ≠ 2 ∧ m%3 ≠ 2 ∧
  4*(m:ℝ) + ParityGainSum.weight 101 m < 4*n + ParityGainSum.weight H n

theorem necessary {n m i j H : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n)
    (hH : H ≤ 101) (hi : i ≤ H) (hm : 0 < m)
    (he : shortcutStep^[i] n = shortcutStep^[j] m)
    (hg : gain i n < gain j m) (hw : Wins m j) : Both n m H := by
  have hc := candidate hn hno (hi.trans hH) hm he hg
  have hj : 101 ≤ j := by
    have hd := hc.2.1
    unfold lag101 at hd
    omega
  have near : m ≤ n+18 := by
    have hm' := hc.1
    unfold Neighbor at hm'
    omega
  have hl : Linked n m := ⟨hm,i,j,he⟩
  refine ⟨floor101 hn hno,?_,(residues hn hno (self (by omega)) (by omega)).1,
    (residues hn hno hl near).1,?_⟩
  · intro k hk
    have h := (hw k (hk.trans hj) _ 0 (positive_iter hm k) rfl).1
    simpa [gain,shortcutSlope] using h
  · have ha : ParityGainSum.weight i n ≤ ParityGainSum.weight H n :=
      sum_le_sum_of_subset_of_nonneg (range_mono hi)
        (fun t _ _ => (one_div_pos.mpr (gain_pos t n)).le)
    have hb : ParityGainSum.weight 101 m ≤ ParityGainSum.weight j m :=
      sum_le_sum_of_subset_of_nonneg (range_mono hj)
        (fun t _ _ => (one_div_pos.mpr (gain_pos t m)).le)
    linarith only [ha,hb,cheaper he hg]

def Last (n m : ℕ) : Prop :=
  (m=n+4 ∧ (n%9=3 ∨ n%9=6)) ∨ (m=n+8 ∧ (n%9=1 ∨ n%9=7))

theorem unique_last {n m z : ℕ} (hm : Last n m) (hz : Last n z) : m=z := by
  unfold Last at hm hz
  omega

theorem reduce {n H : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n)
    (hH : H ≤ 101) (h12 : ¬Both n (n+12) H) :
    Wins n H ∨ ∃ m j : ℕ, Last n m ∧ Both n m H ∧ Wins m j ∧ lag101 ≤ j ∧
      ∃ i ≤ H, shortcutStep^[i] n = shortcutStep^[j] m ∧ gain i n < gain j m := by
  by_cases h : Wins n H
  · exact Or.inl h
  obtain ⟨i,hi,m,j,hm,he,hg,hw⟩ := better (by omega) hno h
  have hx := necessary hn hno hH hi hm he hg hw
  obtain ⟨hnear,hl,_⟩ := candidate hn hno (hi.trans hH) hm he hg
  have hd : m ≠ n+12 := by intro heq; exact h12 (heq ▸ hx)
  refine Or.inr ⟨m,j,?_,hx,hw,by omega,i,hi,he,hg⟩
  unfold Last
  unfold Neighbor at hnear
  omega

theorem multiples_nine {n : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n)
    (h9 : n%9=0) (h12 : ¬Both n (n+12) 101) : Wins n 101 := by
  rcases reduce hn hno le_rfl h12 with h|⟨m,j,h,_⟩
  · exact h
  · unfold Last at h
    omega

/-- A descent at any clock is a permanent obstruction to winning
that prefix. In particular this applies to every late initial odd run. -/
theorem loses {y k i : ℕ} (hy : 0 < y) (hi : i ≤ k)
    (hd : shortcutStep^[i] y < y) : ¬Wins y k := by
  intro hw
  have hg := (hw i hi _ 0 (positive_iter hy i) rfl).1
  have hg' : 1 ≤ gain i y := by simpa [gain,shortcutSlope] using hg
  have h : (y:ℝ) ≤ shortcutStep^[i] y := by
    rw [← price_mul]
    exact (start_le _ _).trans (le_mul_of_one_le_right
      ((Nat.cast_nonneg y).trans (start_le _ _)) hg')
  exact (not_lt_of_ge (by exact_mod_cast h : y ≤ shortcutStep^[i] y)) hd

#print axioms necessary
#print axioms reduce
#print axioms unique_last
#print axioms multiples_nine
#print axioms loses
end
end CollatzConjecture.PairedWeightTest
