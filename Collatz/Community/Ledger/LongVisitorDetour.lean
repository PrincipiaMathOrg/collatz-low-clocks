import Collatz.Community.Ledger.AsymmetricRivalGap
import Collatz.Community.Ledger.RivalReciprocal

/-!
An arbitrary-clock alternative for the actual minimum. Any outright
loss through step 101 to a start at least as large requires a very long
path with many exceptionally high values. Through step 843 we get a
second uniform bound covering both the 783 and 791 horizons.
-/
namespace CollatzConjecture.LongVisitorDetour
open Function Finset CommonContinuation LongClockDescent RivalReciprocal
open ExactArrival AsymmetricRivalGap
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

theorem delay101 {n m h j : ℕ} (hn : 2^70 ≤ n) (ha : Above n h n)
    (hh : h ≤ 101) (hm : n ≤ m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) : h + lag101 ≤ j := by
  by_contra! hj
  have hw := room hm he (by norm_num : (0:ℝ)<168/10000000000000000000000)
    (early hh hj hg)
  have hn' : (2:ℝ)^70 ≤ n := by exact_mod_cast hn
  linarith only [hn',hw,bound101 hn ha hh]

theorem delay843 {n m h j : ℕ} (hn : 2^70 ≤ n) (ha : Above n h n)
    (hh : h ≤ 843) (hm : n ≤ m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) : h + lag783 ≤ j := by
  by_contra! hj
  have hn' : (2:ℝ)^70 ≤ n := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ 843 := by exact_mod_cast hh
  have hw : ParityGainSum.weight h n < 585 := by
    apply small (by omega) ha (by norm_num)
    nlinarith only [hn',mul_le_mul_of_nonneg_right hh'
      (by positivity : 0 ≤ 4*(n:ℝ)+1+585)]
  have hx : gain h n * (1+124/1000000000000000000000) ≤ gain j m := by
    unfold lag783 at hj
    apply AsymmetricRivalGap.margin (A:=7354673373747273033) (B:=4640282259296926456)
      (C:=6724555128221608268) (D:=4242721909926539673)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
      _ (by norm_num) _ hg
    · push_cast
      linarith only [HercherFloor.Num.log_two_lo, HercherFloor.Num.log_three_hi]
    · push_cast
      linarith only [HercherFloor.Num.log_two_hi, HercherFloor.Num.log_three_lo]
  have hv := room hm he (by norm_num : (0:ℝ)<124/1000000000000000000000) hx
  linarith only [hn',hw,hv]

/-- A value close to the minimum in the same component must start OO. -/
theorem low_mod {n m : ℕ} (hn : 60 ≤ n) (hno : ¬MeetsSmaller n)
    (hl : Linked n m) (hm : m ≤ n+18) : m%4=3 := by
  have h1 := (hl.future 1).floor hno
  have h2 := (hl.future 2).floor hno
  rw [iterate_one,shortcutStep] at h1
  rw [iterate_succ_apply',iterate_one,shortcutStep,shortcutStep] at h2
  by_cases hi : Even m
  · rw [ite_eq_left hi] at h1
    omega
  · rw [ite_eq_right hi] at h2
    by_cases he : Even ((3*m+1)/2)
    · rw [ite_eq_left he] at h2
      omega
    rw [Nat.even_iff] at hi he
    omega

theorem different {n m h j : ℕ} (hh : h ≤ j) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) : n ≠ m := by
  rintro rfl
  have h1 := cheaper he hg
  have h2 : ParityGainSum.weight h n ≤ ParityGainSum.weight j n :=
    sum_le_sum_of_subset_of_nonneg (range_mono hh)
      (fun i _ _ => (one_div_pos.mpr (gain_pos i n)).le)
  linarith only [h1,h2]

/-- Under nonmerger all competitors of strictly better gain through
clock 101 are at one of just four positive offsets. -/
theorem detour {n m h j : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n)
    (hh : h ≤ 101) (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    h+lag101 ≤ j ∧ (∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ m = n+4*t) ∧
    22641170620168673833+h < (high n m j (10^18)).card := by
  have hl : Linked n m := ⟨hm,h,j,he⟩
  have hnm := hl.floor hno
  have hs := self (show 0<n by omega)
  have ha : Above n h n := ⟨le_rfl, fun i _ => (hs.future i).floor hno⟩
  have hd := delay101 hn ha hh hnm he hg
  have hlo := cheaper he hg
  have hu := bound101 hn ha hh
  have h0 := nonnegative j m
  have hint : 4*m < 4*n+73 := by
    exact_mod_cast (show 4*(m:ℝ)<4*(n:ℝ)+73 by linarith only [hlo,hu,h0])
  have hmod := low_mod (by omega) hno hl (by omega)
  have hmod' := low_mod (by omega) hno hs (by omega)
  have hne := different (by omega) he hg
  have h4 : n+4 ≤ m := by omega
  have h4' : (n:ℝ)+4 ≤ m := by exact_mod_cast h4
  have hb : ParityGainSum.weight j m < (57:ℕ) := by
    push_cast
    linarith only [hlo,h4',hu]
  have hc := many (show 0<n by omega) hnm (show 0 < (10:ℕ)^18 by norm_num) hb
  refine ⟨hd,⟨(m-n)/4,by omega,by omega,by omega⟩,?_⟩
  unfold lag101 at hd
  omega

/-- Replace a successful rival by the optimal arrival at that endpoint.
This stronger rival wins every prefix against competitors of any length. -/
theorem better {n H : ℕ} (hn : 0<n) (hno : ¬MeetsSmaller n) (hw : ¬ Wins n H) :
    ∃ i ≤ H, ∃ m j : ℕ, 0 < m ∧ shortcutStep^[i] n = shortcutStep^[j] m ∧
      gain i n < gain j m ∧ Wins m j := by
  unfold Wins at hw
  push Not at hw
  obtain ⟨i,hi,p,k,hp,he,hl⟩ := hw
  have hnp := (show Linked n p from ⟨hp,i,k,he⟩).floor hno
  have hg : gain i n < gain k p := by
    by_contra! hg
    exact (not_lt_of_ge hnp) (hl hg).2
  obtain ⟨m,j,hm,hj,hwin,_⟩ := exact_path (ReciprocalGainTransfer.positive_iter hn i)
  have hm' := (hwin j le_rfl p k hp (hj.trans he)).1
  exact ⟨i,hi,m,j,hm,hj.symm,hg.trans_le hm',hwin⟩

/-- Checking the four neighbours against arbitrary-clock winning prefixes
suffices. A separate upper bound on the heights of those four paths also
suffices. No such hypothesis is assumed in the detour alternative. -/
theorem four {n : ℕ} (hn : 2^70 ≤ n) (hno : ¬ MeetsSmaller n)
    (cut : ∀ t : ℕ, 1 ≤ t → t ≤ 4 → ¬ Wins (n+4*t) lag101) :
    Wins n 101 := by
  by_contra hw
  obtain ⟨i,hi,m,j,hm,he,hg,hwin⟩ := better (by omega) hno hw
  obtain ⟨hd,⟨t,ht,hu,rfl⟩,_⟩ := detour hn hno hi hm he hg
  exact cut t ht hu (hwin.shorten (by omega))

#print axioms delay101
#print axioms delay843
#print axioms low_mod
#print axioms detour
#print axioms better
#print axioms four
end
end CollatzConjecture.LongVisitorDetour
