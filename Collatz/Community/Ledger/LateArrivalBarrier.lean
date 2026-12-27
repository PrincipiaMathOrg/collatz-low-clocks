import Collatz.Community.Ledger.ShiftedGapPower
import Collatz.Community.Ledger.EndpointNeighbor

/-!
Eliminate the entire late part of a competing path by comparing
ordinary price at the target with shifted price at earlier dates.
The strict inequality uses the power-of-two rigidity in ShiftedGapPower.
-/
namespace CollatzConjecture.LateArrivalBarrier
open Function CommonContinuation ShiftedGapPower ExactArrival
open ReciprocalGainTransfer ParityGainSum
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000
noncomputable section

theorem wins_floor {j m : ℕ} (hm : 0 < m) (hw : Wins m j) (i : ℕ) (hi : i ≤ j) :
    1 ≤ gain i m := by
  have hv := (hw i hi _ 0 (positive_iter hm i) rfl).1
  simpa [gain,shortcutSlope] using hv

theorem odds {j m : ℕ} (hg : 1 ≤ gain j m) : 5*j ≤ 8*shortcutOddCount j m := by
  have hh := EndpointNeighbor.count_lb hg
  unfold EndpointNeighbor.ceilOdd at hh
  omega

theorem compare_powers {a b : ℕ} (h : 7*a ≤ 11*b) : 2^a ≤ 3^b := by
  apply (Nat.pow_le_pow_iff_left (by norm_num : 7 ≠ 0)).mp
  rw [←pow_mul,mul_comm a,←pow_mul,mul_comm b]
  exact (Nat.pow_le_pow_right (by norm_num : 0<2) h).trans (by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _)

theorem room {m h j t : ℕ} (hh : 6*h ≤ j) (ht : 6*t ≤ j)
    (hm : 0 < m) (hw : Wins m j) :
    2^(t+(shortcutOddCount j m - shortcutOddCount t m)) ≤
    3^(shortcutOddCount j m - max h t) := by
  have hj := odds (wins_floor hm hw j le_rfl)
  have hi := odds (wins_floor hm hw t (by omega))
  have h1 := odd_mono (show t ≤ j by omega) m
  exact compare_powers (by omega)

/-- This integer separation also applies when the dates are much
closer and the two actual odd counts permit it. -/
theorem discrete {n m h t K : ℕ} (hc : shortcutOddCount h n ≤ K)
    (ht : shortcutOddCount t m ≤ K) (hp : price h n < shifted t m) :
    price h n * 3^K + 1 ≤ shifted t m * 3^K := by
  have hi := mul_lt_mul_of_pos_right hp (by positivity : (0:ℝ)<3^K)
  have a : price h n * 3^K =
      2^h*(shortcutStep^[h] n:ℝ)*3^(K-shortcutOddCount h n) := by
    rw [← expand, mul_assoc,← pow_add, Nat.add_sub_of_le hc]
  have b : shifted t m * 3^K =
      2^t*((shortcutStep^[t] m:ℝ)+1)*3^(K-shortcutOddCount t m) := by
    rw [← shift_expand, mul_assoc,← pow_add, Nat.add_sub_of_le ht]
  rw [a,b] at hi ⊢
  have hnat : 2^h*shortcutStep^[h] n*3^(K-shortcutOddCount h n) <
      2^t*(shortcutStep^[t] m+1)*3^(K-shortcutOddCount t m) := by exact_mod_cast hi
  exact_mod_cast Nat.succ_le_of_lt hnat

theorem barrier {n m h j t K : ℕ} (hn : 0 < n) (hj : h+4 ≤ j) (ht : t ≤ j)
    (hk : shortcutOddCount h n ≤ K) (hl : shortcutOddCount t m ≤ K)
    (hu : K ≤ shortcutOddCount j m)
    (hr : 2^(t+(shortcutOddCount j m - shortcutOddCount t m)) ≤ 3^(shortcutOddCount j m-K))
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    shifted t m < price h n := by
  rcases lt_or_gt_of_ne (no_tie hn hj ht he hg) with hb|hb
  · have hx := cheaper hn he hg
    obtain ⟨d,hd,hd'⟩ := normal ht (hx.trans hb)
    have ha := mul_le_mul_of_nonneg_right (discrete hk hl hb)
      (by positivity : (0:ℝ) ≤ 3^(shortcutOddCount j m-K))
    rw [add_mul,mul_assoc,←pow_add,Nat.add_sub_of_le hu,mul_assoc,←pow_add,
      Nat.add_sub_of_le hu,hd',one_mul] at ha
    have hy := mul_lt_mul_of_pos_right hx (by positivity : (0:ℝ)<3^shortcutOddCount j m)
    rw [expand] at hy
    have hv : (2:ℝ)^(t+d) ≤ 3^(shortcutOddCount j m-K) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0<2)
        (Nat.add_le_add_left hd t)).trans hr
    linarith only [ha,hy,hv]
  · exact hb

/-- The visitor may be arbitrarily late. Every prefix through
one sixth of its length satisfies the strict shifted price inequality. -/
theorem sixth {n m h j t : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hh : 6*h ≤ j) (ht : 6*t ≤ j) (h4 : h+4 ≤ j)
    (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) (hw : Wins m j) :
    shifted t m < price h n := by
  have hj := odds (wins_floor hm hw j le_rfl)
  exact barrier hn h4 (by omega) ((shortcutOddCount_le h n).trans (le_max_left h t))
    ((shortcutOddCount_le t m).trans (le_max_right h t)) (by omega)
    (room hh ht hm hw) he hg

theorem shifted_le {n a b : ℕ} (h : a ≤ b) : shifted a n ≤ shifted b n := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    apply ih.trans
    have h1 : gain (b+1) n = gain b n * gain 1 (shortcutStep^[b] n) := by
      rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
    have h2 : weight (b+1) n = weight b n + 1/gain b n := Finset.sum_range_succ _ _
    have hh : gain (b+1) n ≤ gain b n * (3/2) := by
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (gain_pos _ _).le
      simpa using clock_bound 1 (shortcutStep^[b] n)
    have hr : 2*(1/gain b n) ≤ 3*(1/gain (b+1) n) := by
      have hg := gain_pos b n
      have hg' := gain_pos (b+1) n
      field_simp
      linarith only [hh]
    unfold shifted
    linarith only [price_sum b n,price_sum (b+1) n,h2,hr]

theorem paired {n m h j t : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hh : 6*h ≤ j) (ht : 6*t ≤ j) (h4 : h+4 ≤ j)
    (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) (hw : Wins m j) :
    4*(m:ℝ)+weight t m+3/gain t m < 4*(n:ℝ)+weight h n-1/gain h n := by
  have hx := sixth hn hm hh ht h4 he hg hw
  unfold shifted at hx
  rw [show 3/gain t m = 3*(1/gain t m) by ring]
  linarith only [hx,price_sum t m,price_sum h n]

/-- Direct interface to the unconditional mod-nine classification.
The visiting date remains completely unrestricted. -/
theorem at101 {n m h j t : ℕ} (hn : 2^20 ≤ n) (hh : 2 ≤ h) (hu : h ≤ 101)
    (ht : t ≤ 256) (hl : n < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hw : Wins m j) :
    4*(m:ℝ)+weight t m+3/gain t m < 4*(n:ℝ)+weight h n-1/gain h n := by
  rcases EndpointNeighbor.classify hn hh hu he hw with h0|h0|⟨_,hj,hg,_⟩
  · omega
  · omega
  · exact paired (by omega) (by omega) (by omega) (by omega) (by omega) he hg hw

#print axioms at101
#print axioms room
#print axioms discrete
#print axioms barrier
#print axioms sixth
#print axioms shifted_le
#print axioms paired
end
end CollatzConjecture.LateArrivalBarrier
