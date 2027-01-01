import Collatz.Community.Ledger.PhaseNineteen
import Collatz.Community.Ledger.ArbitraryClockTransfer
import Collatz.Community.Ledger.TwoNeighborWinners

/-!
For numbers starting with a long odd run, through a variable horizon
the only possible obstruction to winning every prefix at a component
minimum is a self-intersection. Competitor times are unbounded.
-/
namespace CollatzConjecture.OddRunWinner
open Function Finset CommonContinuation ParityGainSum ExactArrival
open ReciprocalGainTransfer RivalReciprocal
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

theorem count_run {n r : ℕ} (hd : 2^r ∣ n+1) : shortcutOddCount r n = r := by
  induction r generalizing n with
  | zero => simp [shortcutOddCount]
  | succ r ih =>
    obtain ⟨v,hv⟩ := hd
    rw [pow_succ, mul_right_comm] at hv
    have ho : ¬ Even n := by rw [Nat.even_iff]; omega
    have hstep : shortcutStep n + 1 = 3*(2^r*v) := by
      rw [shortcutStep,ite_eq_right ho]
      omega
    rw [shortcutOddCount,ite_eq_right ho,ih ⟨3*v,by rw [hstep]; ring⟩]

theorem initial {n r t : ℕ} (hd : 2^r ∣ n+1) (ht : 2^(r+t+1) ≤ 3^r) :
    weight (r+t) n < 7/2 := by
  rw [odd_count_sum,sum_range_add]
  have head : (∑ i ∈ range r, (2:ℝ)^i/3^shortcutOddCount i n) < 3 := by
    calc
      _ = ∑ i ∈ range r, (2/3:ℝ)^i := by
        apply sum_congr rfl
        intro i hi
        rw [count_run (dvd_trans (pow_dvd_pow 2 (mem_range.mp hi).le) hd),div_pow]
      _ < 3 := by
        rw [geom_sum_eq (by norm_num : (2/3:ℝ) ≠ 1), div_lt_iff_of_neg (by norm_num : (2/3:ℝ)-1 < 0)]
        linarith only [show 0 < (2/3:ℝ)^r by positivity]
  have tail : (∑ i ∈ range t, (2:ℝ)^(r+i)/3^shortcutOddCount (r+i) n) ≤ 1/2 := by
    calc
      _ ≤ ∑ i ∈ range t, (2:ℝ)^(r+i)/3^r := by
        apply sum_le_sum
        intro i _
        have hk := odd_mono (Nat.le_add_right r i) n
        rw [count_run hd] at hk
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hk)
      _ ≤ 1/2 := by
        rw [← sum_div]
        simp_rw [pow_add]
        rw [← mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),
          div_le_div_iff₀ (by positivity) (by norm_num)]
        have h : (2:ℝ)^(r+t+1) ≤ 3^r := by exact_mod_cast ht
        rw [pow_succ,pow_add] at h
        norm_num
        linarith only [h,show 0 < (2:ℝ)^r by positivity]
  linarith only [head,tail]

theorem cost {n r t i : ℕ} (hd : 2^r ∣ n+1) (ht : 2^(r+t+1) ≤ 3^r)
    (hi : i ≤ r+t+171) (hg : ∀ a < i, 1 ≤ gain a n) :
    weight i n < 112 := by
  have h := PhaseNineteen.prefix_bound (b:=9) (s:=r+t) hi hg
  norm_num at h
  linarith only [initial hd ht,h]

theorem residue {n r : ℕ} (hr : 7 ≤ r) (hd : 2^r ∣ n+1) : n%128=127 := by
  have hh : 128 ∣ n+1 := dvd_trans (pow_dvd_pow 2 hr) hd
  omega

/-- No upper limit on either clock. A failure of the optimal-prefix property
requires an earlier occurrence of an actual value on the original path. -/
theorem repeat_of_loss {n r t H : ℕ} (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : H ≤ r+t+171) (hno : ¬MeetsSmaller n)
    (hw : ¬ Wins n H) :
    ∃ i ≤ H, ∃ j < i, shortcutStep^[j] n = shortcutStep^[i] n := by
  classical
  have hres := residue hr hd
  have hn : 0 < n := by omega
  let P := fun i : ℕ => ∃ m j : ℕ, 0 < m ∧ shortcutStep^[i] n = shortcutStep^[j] m ∧
    gain i n < gain j m
  obtain ⟨a,ha,b,k,hb,he,hg,_⟩ := LongVisitorDetour.better hn hno hw
  have pa : P a := ⟨b,k,hb,he,hg⟩
  have ex : ∃ i, P i := ⟨a,pa⟩
  let i := Nat.find ex
  have hi : i ≤ H := (Nat.find_min' ex pa).trans ha
  have hgain : ∀ u < i, 1 ≤ gain u n := by
    intro u hu
    by_contra! hlt
    exact Nat.find_min ex hu ⟨_,0,positive_iter hn u,rfl,by simpa [gain,shortcutSlope] using hlt⟩
  have hc := cost hd ht (hi.trans hh) hgain
  obtain ⟨m,j,hm,he,hg⟩ := (show P i from Nat.find_spec ex)
  have hl : Linked n m := ⟨hm,i,j,he⟩
  have hmn := hl.floor hno
  have hup : m < n+28 := by
    exact_mod_cast (show (m:ℝ) < n+28 by linarith only [hc,cheaper he hg,nonnegative j m])
  rcases eq_or_lt_of_le hmn with h|h
  · subst m
    refine ⟨i,hi,j,?_,he.symm⟩
    exact lt_of_not_ge (fun hij => LongVisitorDetour.different hij he hg rfl)
  · obtain ⟨d,_,hlt⟩ := ArbitraryClockTransfer.interval28 hres h hup
    exact False.elim (not_lt_of_ge ((hl.future d).floor hno) hlt)

theorem wins_iff_simple {n r t H : ℕ} (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : H ≤ r+t+171) (hno : ¬MeetsSmaller n) :
    Wins n H ↔ Set.InjOn (fun i => shortcutStep^[i] n) ↑(range (H+1)) := by
  have hn : 0 < n := by have := residue hr hd; omega
  refine ⟨TwoNeighborWinners.simple hn,?_⟩
  intro hs
  by_contra hw
  obtain ⟨i,hi,j,hj,he⟩ := repeat_of_loss hr hd ht hh hno hw
  exact hj.ne (hs (show j ∈ range (H+1) from mem_range.mpr (by omega))
    (show i ∈ range (H+1) from mem_range.mpr (by omega)) he)

theorem wins {n r t H : ℕ} (hn : 2^20 ≤ n) (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : H ≤ r+t+171) (hl : H ≤ 1538)
    (hno : ¬MeetsSmaller n) : Wins n H := by
  by_contra hw
  obtain ⟨i,hi,j,hj,he⟩ := repeat_of_loss hr hd ht hh hno hw
  exact LinkedClockOrder.no_short_return hn hno (self (by omega)) hj (by omega) he

theorem wins181 {n : ℕ} (hn : 2^20 ≤ n) (hr : n%128=127)
    (hno : ¬MeetsSmaller n) : Wins n 181 :=
  wins (r:=7) (t:=3) hn (by norm_num) (by norm_num; omega) (by norm_num)
    (by norm_num) (by norm_num) hno

theorem wins225 {n : ℕ} (hd : 2^35 ∣ n+1) (hno : ¬MeetsSmaller n) :
    Wins n 225 := by
  have hp : 0 < n+1 := by omega
  have hn := Nat.le_of_dvd hp hd
  exact wins (r:=35) (t:=19) (by norm_num at hn ⊢; omega) (by norm_num) hd
    (by norm_num) (by norm_num) (by norm_num) hno

theorem wins227 {n : ℕ} (hd : 2^36 ∣ n+1) (hno : ¬MeetsSmaller n) :
    Wins n 227 := by
  have hp : 0 < n+1 := by omega
  have hn := Nat.le_of_dvd hp hd
  exact wins (r:=36) (t:=20) (by norm_num at hn ⊢; omega) (by norm_num) hd
    (by norm_num) (by norm_num) (by norm_num) hno

theorem wins228 {n : ℕ} (hd : 2^37 ∣ n+1) (hno : ¬MeetsSmaller n) :
    Wins n 228 := by
  have hp : 0 < n+1 := by omega
  have hn := Nat.le_of_dvd hp hd
  exact wins (r:=37) (t:=20) (by norm_num at hn ⊢; omega) (by norm_num) hd
    (by norm_num) (by norm_num) (by norm_num) hno

theorem wins282 {n : ℕ} (hd : 2^71 ∣ n+1) (hno : ¬MeetsSmaller n) :
    Wins n 282 := by
  have hp : 0 < n+1 := by omega
  have hn := Nat.le_of_dvd hp hd
  exact wins (r:=71) (t:=40) (by norm_num at hn ⊢; omega) (by norm_num) hd
    (by norm_num) (by norm_num) (by norm_num) hno

#print axioms count_run
#print axioms initial
#print axioms cost
#print axioms repeat_of_loss
#print axioms wins_iff_simple
#print axioms wins
#print axioms wins181
#print axioms wins225
#print axioms wins227
#print axioms wins228
#print axioms wins282
end
end CollatzConjecture.OddRunWinner
