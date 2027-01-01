import Collatz.Community.Ledger.LateArrivalBarrier

/-!
Cancel the common power of two in the two price denominators. The result
gives a finite cutoff for a strict gain improvement, including nonoptimal
paths, with no prior conditions on the original visits or gains.
-/
namespace CollatzConjecture.ArbitraryPriceCutoff
open Function CommonContinuation ShiftedGapPower LateArrivalBarrier
open ParityGainSum ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

theorem exponent_gap {n m h j : ℕ} (hj : h ≤ j) (hg : gain h n < gain j m) :
    5*(j-h) < 8*(shortcutOddCount j m-shortcutOddCount h n) := by
  have ho := more_odds hj hg
  rw [gain_formula,gain_formula,div_lt_div_iff₀ (by positivity) (by positivity)] at hg
  have hf : 3^shortcutOddCount h n * 2^j < 3^shortcutOddCount j m * 2^h := by
    exact_mod_cast hg
  have hs : 2^(j-h) < 3^(shortcutOddCount j m-shortcutOddCount h n) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3^shortcutOddCount h n*2^h))
    calc
      _ = 3^shortcutOddCount h n * 2^j := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le hj]
      _ < _ := hf
      _ = _ := by rw [mul_right_comm (3^shortcutOddCount h n),←pow_add,Nat.add_sub_of_le ho.le]
  apply (Nat.pow_lt_pow_iff_right (by norm_num : 1<2)).mp
  rw [mul_comm 5,pow_mul,pow_mul]
  exact (Nat.pow_lt_pow_left hs (by norm_num : 5≠0)).trans_le (by
    rw [←pow_mul,mul_comm _ 5,pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _)

theorem lattice {n m h t K b : ℕ} (hc : shortcutOddCount h n ≤ K)
    (ht : shortcutOddCount t m ≤ K) (hb : b ≤ h) (ha : b ≤ t)
    (hp : price h n < shifted t m) :
    price h n * 3^K + 2^b ≤ shifted t m * 3^K := by
  let A := 2^(h-b)*shortcutStep^[h] n * 3^(K-shortcutOddCount h n)
  let B := 2^(t-b)*(shortcutStep^[t] m+1) * 3^(K-shortcutOddCount t m)
  have he : price h n * 3^K = 2^b*(A:ℝ) := by
    unfold A
    push_cast
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le hb,←expand,mul_assoc,
      ←pow_add,Nat.add_sub_of_le hc]
  have hf : shifted t m * 3^K = 2^b*(B:ℝ) := by
    unfold B
    push_cast
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le ha,←shift_expand,mul_assoc,
      ←pow_add,Nat.add_sub_of_le ht]
  have hi := mul_lt_mul_of_pos_right hp (by positivity : (0:ℝ)<3^K)
  rw [he,hf] at hi ⊢
  have h1 : (A:ℝ) < B := lt_of_mul_lt_mul_left hi (by positivity)
  have h2 : A < B := by exact_mod_cast h1
  have h3 : (A:ℝ)+1 ≤ B := by exact_mod_cast Nat.succ_le_of_lt h2
  simpa [mul_add] using mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2^b)

/-- A date-specific condition on the three odd counts and the two
prefix lengths. There is no condition on the visiting source. -/
theorem strict {n m h j t : ℕ} (hn : 0 < n) (hj : h+4 ≤ j) (ht : t ≤ j)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m)
    (hs : 7*(t-h+(shortcutOddCount j m-shortcutOddCount t m)) ≤
      11*(shortcutOddCount j m-max (shortcutOddCount h n) (shortcutOddCount t m))) :
    shifted t m < price h n := by
  rcases lt_or_gt_of_ne (no_tie hn hj ht he hg) with hb|hb
  · let K := max (shortcutOddCount h n) (shortcutOddCount t m)
    let b := min h t
    have hk : K ≤ shortcutOddCount j m :=
      max_le (more_odds (by omega) hg).le (odd_mono ht m)
    have hx := ShiftedGapPower.cheaper hn he hg
    obtain ⟨d,hd,hd'⟩ := normal ht (hx.trans hb)
    have hy := lattice (K:=K) (b:=b) (le_max_left _ _) (le_max_right _ _)
      (min_le_left _ _) (min_le_right _ _) hb
    have ha := mul_le_mul_of_nonneg_right hy
      (by positivity : (0:ℝ) ≤ 3^(shortcutOddCount j m-K))
    rw [add_mul,mul_assoc,←pow_add,Nat.add_sub_of_le hk,mul_assoc,←pow_add,
      Nat.add_sub_of_le hk,hd'] at ha
    have hp := mul_lt_mul_of_pos_right hx (by positivity : (0:ℝ)<3^shortcutOddCount j m)
    rw [expand] at hp
    have hv : (2:ℝ)^(t+d) ≤ 2^b*3^(shortcutOddCount j m-K) := by
      have hv' : (2:ℕ)^(t+d) ≤ 2^b*3^(shortcutOddCount j m-K) := by
        rw [show t+d=b+(t-h+d) by unfold b; omega,pow_add]
        exact Nat.mul_le_mul_left _ (compare_powers (by unfold K; omega))
      exact_mod_cast hv'
    linarith only [ha,hp,hv]
  · exact hb

/-- The actual count conditions follow from a linear region of dates.
In particular j ≥ 4h suffices for equal comparison dates h=t. -/
theorem region {n m h j t : ℕ} (hn : 0 < n) (hj : h+4 ≤ j)
    (hh : 19*h ≤ 5*j) (ht : 22*t ≤ 5*j+9*h) (hd : 14*t+5*h ≤ 5*j)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    shifted t m < price h n := by
  have h1 := shortcutOddCount_le h n
  have h2 := shortcutOddCount_le t m
  have h3 := more_odds (by omega) hg
  have h4 := exponent_gap (by omega) hg
  have h5 := odd_mono (show t ≤ j by omega) m
  exact strict hn hj (by omega) he hg (by omega)

theorem fifth {n m h j t : ℕ} (hn : 0 < n) (hj : h+4 ≤ j)
    (hh : 4*h ≤ j) (ht : 5*t ≤ j)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    shifted t m < price h n :=
  region hn hj (by omega) (by omega) (by omega) he hg

theorem same_date {n m h j : ℕ} (hn : 0 < n) (hj : h+4 ≤ j)
    (hh : 19*h ≤ 5*j)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    shifted h m < price h n :=
  region hn hj hh (by omega) (by omega) he hg

theorem cutoff {n m h j t : ℕ} (hn : 0 < n)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m)
    (hp : price h n ≤ shifted t m) : j < max (max (h+4) (4*h)) (5*t) := by
  by_contra! h
  exact not_lt_of_ge hp (fifth hn (by omega) (by omega) (by omega) he hg)

#print axioms lattice
#print axioms exponent_gap
#print axioms strict
#print axioms region
#print axioms same_date
#print axioms cutoff
end
end CollatzConjecture.ArbitraryPriceCutoff
