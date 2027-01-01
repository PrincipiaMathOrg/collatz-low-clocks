import Collatz.Community.Ledger.AllOddBlockTotals
import Collatz.Community.Ledger.MixedFirstDropCensus

/-! Uniform stopping bounds with an arbitrary fixed binary prefix and
an arbitrary odd stride. For the sharp range the greatest number of
starts waiting is attained by the all-odd prefix. -/
namespace CollatzConjecture.WorstInitialPrefix
open Function Q5InversePrefix PairedTerminalWindow ProtectedRunReturnAlgebra
open FareyDropClock ConditionalDropCount AllOddBlockTotals LiftedLateDescent
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem monotone (p q h k l D : ℕ) (hle : k ≤ l) :
    live p q h k D ≤ live p q h l D := by
  induction D generalizing h k l with
  | zero =>
    rw [live,live]
    split
    · rename_i hl
      rw [ite_eq_left (hl.trans_le (Nat.mul_le_mul_left p hle))]
    · exact Nat.zero_le _
  | succ D ih =>
    rw [live,live]
    split
    · rename_i hl
      rw [ite_eq_left (hl.trans_le (Nat.mul_le_mul_left p hle))]
      apply Nat.add_le_add
      · exact ih (h+1) k l hle
      · exact ih (h+1) (k+1) (l+1) (by omega)
    · exact Nat.zero_le _

private theorem height (r h : ℕ) : odds r h ≤ h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => rw [odds]; split <;> omega

/-- The price condition is needed only in one direction. -/
theorem bound (r h M D p q : ℕ) (hh : 0 < h) (hm : M%2=1)
    (he : ∀ n ≥ r, (∀ i ≤ h+D, n ≤ shortcutStep^[i] n) →
        (∀ i ≤ h+D, 0 < i → q*i < p*odds n i)) :
    survivors r h M D ≤ live p q h h D := by
  have ha : (3^(odds r h)*M)%2=1 := by
    rw [Nat.mul_mod,hm,Nat.pow_mod]
    norm_num
  apply le_trans _ (monotone p q h (odds r h) h D (height r h))
  rw [survivors,← count_safe p q D h (odds r h) (shortcutStep^[h] r) _ ha]
  apply Finset.sum_le_sum
  intro t _
  let n := r+2^h*(M*t)
  have ht : odds n h = odds r h := odds_periodic r h _ h le_rfl
  have hx : shortcutStep^[h] n = shortcutStep^[h] r + 3^(odds r h)*M*t := by
    dsimp [n]
    rw [shortcutIterate_add_pow,slope_count,mul_assoc]
  by_cases hn : ∀ i ≤ h+D, n ≤ shortcutStep^[i] n
  · have hy : Safe p q h (odds r h) D (shortcutStep^[h] r+3^(odds r h)*M*t) := by
      intro i hi
      have hl := he n (by dsimp [n]; omega) hn (h+i) (by omega) (by omega)
      rw [odds_add,ht,hx] at hl
      exact hl
    rw [ite_eq_left hn,ite_eq_left hy]
  · rw [ite_eq_right hn]
    exact Nat.zero_le _

theorem no_horizon (r h M D : ℕ) (hr : 2048 ≤ r) (hh : 0 < h) (hm : M%2=1) :
    survivors r h M D ≤ live 65 41 h h D := by
  apply bound r h M D 65 41 hh hm
  intro n hn he i hi hip
  by_contra! hf
  have hu := MixedFirstDropCensus.close_prices _ _ hip hf
  have hl : ∀ j ≤ 0, 53*j ≤ 84*odds n j := by intro j hj; omega
  obtain ⟨_,_,j,hj,_,hs⟩ := drop_interval n 0 0 i (hr.trans hn) (by omega) hl hu
  simp only [mul_zero,add_zero] at hs
  exact (not_lt_of_ge (he j (hj.trans hi))) hs

theorem extremal (r h M D u V : ℕ) (hr : 100000 ≤ r) (hh : 0 < h)
    (hm : M%2=1) (hd : h+D < 1539) (hu : 0 < u) (hv : V%2=1)
    (hz : 100000 ≤ 2^h*u-1) :
    survivors r h M D ≤ survivors (2^h*u-1) h V D := by
  have hs : ∀ i ≤ h, 0 < i → 306*i < 485*odds (2^h*u-1) i := by
    intro i hi hip
    rw [odd_count h u i hu hi]
    omega
  rw [small _ _ V _ hz hh hv hd hs,odd_count h u h hu le_rfl]
  exact bound r h M D 485 306 hh hm (fun n hn => (through1538 n _ (hr.trans hn) hd).mp)

theorem every37 (r M : ℕ) (hr : 100000 ≤ r) (hm : M%2=1) :
    survivors r 37 M 34 ≤ 17168083450 ∧ survivors r 37 M 64 ≤ 16378459572392705988 := by
  constructor
  · exact (extremal r 37 M 34 1 1 hr (by decide) hm (by decide) (by decide)
      (by decide) (by decide)).trans_eq (step71 1 1 (by decide) (by decide))
  · exact (extremal r 37 M 64 1 1 hr (by decide) hm (by decide) (by decide)
      (by decide) (by decide)).trans_eq (step101 1 1 (by decide) (by decide))

#print axioms no_horizon
#print axioms extremal
#print axioms every37
end CollatzConjecture.WorstInitialPrefix
