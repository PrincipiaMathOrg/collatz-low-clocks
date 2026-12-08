import Collatz.Community.Ledger.ThreeHeavyMinima
import Collatz.Community.Ledger.DiscreteHeavyMinima
import Collatz.Community.Ledger.FiniteHeavyPeriodBounds
import Mathlib
import Collatz.Community.Ledger.CycleFrontierMillion
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.HeavyAlternative
open Finset Fin.NatCast

/-- The excess in the geometric height budget of a string of high endpoints. -/
noncomputable def excess (A : ℝ) (h : ℕ) : ℝ := ∑ j ∈ range h, (A^(j+1)-1)

theorem excess_mono {A : ℝ} (hA : 1 ≤ A) : Monotone (excess A) := by
  intro n m h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _ => sub_nonneg.mpr (one_le_pow₀ hA))

/-- A low endpoint resets the height budget. A high endpoint increments the
rank giving its contribution to the geometric sum. The same count controls
the reciprocal cost on the very same ordered string. -/
private theorem clip_path (A B lo hi : ℝ) (hA : 1≤ A) (hB : 0≤ B)
    (x d : ℕ→ℝ) (h0 : x 0≤ B) (step : ∀ j, x (j+1)≤ A*x j)
    (small : ∀ j, d j ≤ lo) (large : ∀ j, B < x j → d j ≤ hi) (n : ℕ) :
    ∃ h : ℕ, h≤ n ∧ x n ≤ A^h*B ∧
      (∑ j ∈ range n, x (j+1)) ≤ B*((n:ℝ)+excess A h) ∧
      (∑ j ∈ range n, d (j+1)) ≤ ((n:ℝ)-h)*lo + h*hi := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using h0,by simp [excess],by simp⟩
  | succ n ih =>
    obtain ⟨h,hh,hx,hs,hd⟩ := ih
    rw [sum_range_succ,sum_range_succ]
    by_cases hb : x (n+1) ≤ B
    · refine ⟨h,by omega,hb.trans ?_,?_,?_⟩
      · simpa only [one_mul] using (mul_le_mul_of_nonneg_right (one_le_pow₀ hA (n:=h)) hB)
      · push_cast; linarith only [hs,hb]
      · push_cast; linarith only [hd,small (n+1)]
    · have hnew : x (n+1) ≤ A^(h+1)*B := by
        calc
          _ ≤ A*x n := step n
          _ ≤ A*(A^h*B) := mul_le_mul_of_nonneg_left hx (zero_le_one.trans hA)
          _ = _ := by ring
      refine ⟨h+1,by omega,hnew,?_,?_⟩
      · rw [show excess A (h+1) = excess A h+(A^(h+1)-1) by simp only [excess,sum_range_succ]]
        push_cast; linarith only [hs,hnew]
      · push_cast; linarith only [hd,large (n+1) (lt_of_not_ge hb)]

/-- A large period imposes a quantitative total-cost bound in an actual cyclic
height sequence. The high indices are forced by the sum of all episode
lengths. Their individual reciprocal improvements are counted in the same sum. -/
theorem clipped_bound {m h : ℕ} [NeZero m] {k A B lo hi : ℝ}
    (hA : 1≤ A) (hB : 0≤ B) (hilo : hi ≤ lo) (hh : h< m)
    (X d : Fin m→ℝ) (hk : k ≤ ∑ i,X i)
    (step : ∀ i, X (finRotate m i) ≤ A*X i)
    (small : ∀ i, d i ≤ lo) (large : ∀ i, B < X i → d i ≤ hi)
    (hperiod : B*((m:ℝ)+excess A h)< k) :
    (∑ i,d i) ≤ ((m:ℝ)-((h:ℝ)+1))*lo+((h:ℝ)+1)*hi := by
  have hend (q : ℕ) (hq : h< q) :
      ((m:ℝ)-q)*lo+q*hi ≤ ((m:ℝ)-(h+1))*lo+(h+1)*hi := by
    have he : (h:ℝ)+1 ≤ q := by exact_mod_cast hq
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hilo)]
  by_cases hbase : ∃ t, X t ≤ B
  · obtain ⟨t,ht⟩ := hbase
    let f (j : ℕ) := t+(j:Fin m)
    have hf (j : ℕ) : f (j+1) = finRotate m (f j) := by
      simp only [f,Nat.cast_succ,finRotate_apply,add_assoc]
    obtain ⟨q,hq,_,hgeom,hcost⟩ := clip_path A B lo hi hA hB
      (fun j => X (f j)) (fun j => d (f j))
      (by simpa [f] using ht) (fun j => by rw [hf]; apply step)
      (fun j => small _) (fun j => large _) m
    have shift (v : Fin m→ℝ) : (∑ j ∈ range m, v (f (j+1))) = ∑ i, v i := by
      rw [← Fin.sum_univ_eq_sum_range]
      let e : Equiv.Perm (Fin m) := Equiv.addLeft (t+1)
      have HE (i : Fin m) : f (i.val+1) = e i := by
        simp [f,e,add_comm]
      exact (sum_congr rfl (fun i _ => congrArg v (HE i))).trans (Equiv.sum_comp e v)
    rw [shift] at hgeom hcost
    apply hcost.trans (hend q _)
    by_contra! hn
    have he := (excess_mono hA hn)
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left he (m:ℝ)) hB
    linarith only [hk,hgeom,hperiod,hm]
  · push Not at hbase
    have hcost := sum_le_sum (s:=univ) (fun i _ => large i (hbase i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hcost
    exact hcost.trans (by simpa using hend m hh)

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyClipActual

open BinaryAlphabet HeavyCyclic TripleCost Finset

noncomputable def clock (w : List ℕ) (i : Fin (heavy w).card) : ℝ :=
  Real.log ((endpoint w i:ℝ)+1) / Real.log 2

noncomputable def charge (w : List ℕ) (i : Fin (heavy w).card) : ℝ :=
  cost (exponent w i) (endpoint w i)

theorem charge_le_reciprocal (w : List ℕ) (hd : 0 < cycleDenominator w)
    (i : Fin (heavy w).card) : charge w i ≤ 1/(endpoint w i:ℝ) := by
  have hy : 0 < (endpoint w i:ℝ) := by exact_mod_cast phaseHeight_pos w hd _
  have h := (cost_le_g (exponent w i) hy)
  rw [g_eq_log hy] at h
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/(endpoint w i:ℝ))
  exact h.trans (by linarith only [hb])

theorem defect_le_sum_reciprocal (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤ ∑ i, 1/(endpoint w i:ℝ) := by
  rw [defect_eq_sum_cost w ha hd hi]
  exact sum_le_sum (fun i _ => charge_le_reciprocal w hd i)

theorem episode_le_clock (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (i : Fin (heavy w).card) : (episodeLength w i:ℝ) ≤ clock w i := by
  have h := Nat.le_of_dvd (Nat.succ_pos _) (HeavyEpisode.start_dvd
    (episodeLength_pos w i) (exponent_heavy w _) (consecutive_episode w ha hd hi i))
  have h2 : (2:ℝ)^(episodeLength w i) ≤ (endpoint w i:ℝ)+1 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)< 2))).mpr hl

theorem length_le_sum_clock (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (hn : (heavy w).Nonempty) :
    (w.length:ℝ) ≤ ∑ i, clock w i := by
  have h := sum_le_sum (s:=univ) (fun i _ => episode_le_clock w ha hd hi i)
  simpa only [← Nat.cast_sum, sum_episodeLength w hn] using h

theorem clock_step (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (i : Fin (heavy w).card) :
    clock w (finRotate _ i) ≤ (1.585:ℝ)*clock w i := by
  let j := finRotate _ i
  have hy : 0 < (endpoint w j:ℝ) := by exact_mod_cast phaseHeight_pos w hd _
  have hx : 0 ≤ Real.log ((endpoint w i:ℝ)+1) := Real.log_nonneg (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Real.log 3 / Real.log 2 ≤ (1.585:ℝ) := by
    apply (div_le_iff₀ l2).mpr
    linarith only [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have hy1 : (endpoint w j:ℝ)+1 ≤ (2:ℝ)^(exponent w j-1)*(endpoint w j:ℝ)+1 := by
    have hp' := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=exponent w j-1)
    nlinarith only [mul_le_mul_of_nonneg_right hp' hy.le]
  have hl := (Real.log_le_log (by positivity) hy1).trans
    (HeavyEpisode.log_episode_bound (episodeLength_pos w i) (exponent_heavy w _)
      (consecutive_episode w ha hd hi i))
  have hh := (div_le_div_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_right hs hx)) l2.le)
  simpa only [clock,j,mul_div_assoc] using hh

theorem charge_le_floor (w : List ℕ) (hd : 0 < cycleDenominator w) {M : ℝ} (hM : 0< M)
    (hf : ∀ i, M ≤ (endpoint w i:ℝ)) (i : Fin (heavy w).card) : charge w i ≤ 1/M :=
  (charge_le_reciprocal w hd i).trans (one_div_le_one_div_of_le hM (hf i))

theorem charge_le_of_clock_gt (w : List ℕ) (hd : 0 < cycleDenominator w) (B : ℕ)
    (i : Fin (heavy w).card) (hc : (B:ℝ) < clock w i) :
    charge w i ≤ 1/(2:ℝ)^B := by
  have h1 := (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)< 2))).mp hc
  rw [←Real.log_pow] at h1
  have hpow := (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
  have hn : 2^B < endpoint w i+1 := by exact_mod_cast hpow
  exact (charge_le_reciprocal w hd i).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2^B ≤ endpoint w i by omega)))

/-- Clock spreading forces a specified number of heavy phases above the clipping
threshold, with the exact contribution of each of their reciprocal heights. -/
theorem heavy_clipped_cap (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    {M : ℝ} (hM : 0 < M) (hf : ∀ i, M ≤ (endpoint w i:ℝ))
    (B h : ℕ) (hBM : M ≤ (2:ℝ)^B) (hh : h < (heavy w).card)
    (hperiod : (B:ℝ)*(((heavy w).card:ℝ)+HeavyAlternative.excess 1.585 h)< w.length) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (((heavy w).card:ℝ)-(h+1))*(1/M)+(h+1)*(1/(2:ℝ)^B) := by
  have hm : 0 < (heavy w).card := by omega
  let : NeZero (heavy w).card := ⟨hm.ne'⟩
  have hcap := HeavyAlternative.clipped_bound (by norm_num : (1:ℝ) ≤ 1.585)
    (by positivity : (0:ℝ) ≤ B) (one_div_le_one_div_of_le hM hBM) hh
    (clock w) (charge w) (length_le_sum_clock w ha hd hi (Finset.card_pos.mp hm))
    (clock_step w ha hd hi) (charge_le_floor w hd hM hf)
    (charge_le_of_clock_gt w hd B) hperiod
  simpa only [charge,←defect_eq_sum_cost w ha hd hi] using hcap

end CollatzConjecture.HeavyClipActual

namespace CollatzConjecture.HeavyAlternative

open Finset HeavyCyclic

set_option maxHeartbeats 3000000

/-- Uniform application of the clipped height estimate, with at most nineteen
heavy edges and a verified common endpoint floor. -/
private theorem cap_range (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hf : ∀ i, (1000000:ℝ) ≤ endpoint w i) (hm : (heavy w).card ≤ 19)
    (B h K : ℕ) (hl : h < (heavy w).card) (hk : K ≤ w.length)
    (hp : (B:ℝ)*(19+excess 1.585 h)< K) (htt : (1000000:ℝ)≤ 2^B) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
        (19-((h:ℝ)+1))*(1/1000000)+((h:ℝ)+1)*(1/(2:ℝ)^B) := by
  have hm' : ((heavy w).card:ℝ)≤ 19 := by exact_mod_cast hm
  have hp' : (B:ℝ)*(((heavy w).card:ℝ)+excess 1.585 h)< w.length :=
    ((mul_le_mul_of_nonneg_left (add_le_add_left hm' (excess 1.585 h)) (Nat.cast_nonneg B)).trans_lt hp).trans_le (by exact_mod_cast hk)
  have hc := HeavyClipActual.heavy_clipped_cap w ha hd hi (by norm_num) hf B h htt hl hp'
  linarith only [hc,hm']

/-- The first three Farey intervals are impossible for words with sixteen
through nineteen heavy edges, inclusively. -/
theorem length_ge_190537_of_sixteen_to_nineteen (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hf : ∀ i, (1000000:ℝ) ≤ endpoint w i)
    (hmlo : 16 ≤ (heavy w).card) (hmhi : (heavy w).card ≤ 19) (hk : 3631 ≤ w.length)
    (g1 : w.length < 47468 → 1/(60000:ℝ) ≤ (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3)
    (g2 : w.length < 79335 → 1/(93000:ℝ) ≤ (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3)
    (g3 : w.length < 190537 → 1/(274000:ℝ) ≤ (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3) :
    190537 ≤ w.length := by
  by_contra! hh
  by_cases h1 : w.length < 47468
  · have hc := cap_range w ha hd hi hf hmhi 25 8 3631 (by omega) hk
      (by norm_num [excess,sum_range_succ]) (by norm_num)
    linarith only [hc,g1 h1]
  by_cases h2 : w.length < 79335
  · have hc := cap_range w ha hd hi hf hmhi 27 14 47468 (by omega) (by omega)
      (by norm_num [excess,sum_range_succ]) (by norm_num)
    linarith only [hc,g2 h2]
  · have hc := cap_range w ha hd hi hf hmhi 29 15 79335 (by omega) (by omega)
      (by norm_num [excess,sum_range_succ]) (by norm_num)
    linarith only [hc,g3 hh]

/-- If a nineteen-heavy word survives to the fourth Farey interval, it
contains a heavy endpoint below 32 million, using the exact signed gap. -/
theorem exists_small_endpoint_nineteen (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hm : (heavy w).card = 19) (hk : 190537 ≤ w.length)
    (gap : 1/(15600000:ℝ) ≤ (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3) :
    ∃ i, endpoint w i < 32000000 := by
  by_contra! hn
  have floor (i) : (32000000:ℝ) ≤ endpoint w i := by exact_mod_cast hn i
  have hK : (190537:ℝ)≤ w.length := by exact_mod_cast hk
  have hper : (44:ℝ)*(((heavy w).card:ℝ)+excess 1.585 16)< w.length := by
    rw [hm]
    apply lt_of_lt_of_le _ hK
    norm_num [excess,sum_range_succ]
  have hc := HeavyClipActual.heavy_clipped_cap w ha hd hi (by norm_num) floor 44 16
    (by norm_num) (by omega) hper
  rw [hm] at hc
  norm_num1 at hc
  linarith only [hc,gap]

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyAlternative
open Finset Fin.NatCast HeavyCyclic

/-- The logarithmic height at the third observed heavy destination controls the
whole rest of a nineteen-episode word. -/
theorem nineteen_tail_cap (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hm : (heavy w).card = 19) (t : Fin (heavy w).card)
    (hpair : episodeLength w t + episodeLength w (finRotate _ t) ≤ 32)
    (hz : endpoint w (finRotate _ (finRotate _ t)) + 1 ≤ 2^44) :
    w.length < 190537 := by
  have hpos : 0< (heavy w).card := by omega
  let : NeZero (heavy w).card := ⟨hpos.ne'⟩
  let f (j : ℕ) := t+(j:Fin (heavy w).card)
  let x (j : ℕ) := HeavyClipActual.clock w (f j)
  let r (j : ℕ) : ℝ := episodeLength w (f j)
  have f0 : f 0=t := by simp [f]
  have fs (j : ℕ) : f (j+1)=finRotate _ (f j) := by
    simp only [f,Nat.cast_succ,finRotate_apply,add_assoc]
  have f1 : f 1=finRotate _ t := by rw [show 1=0+1 by rfl,fs,f0]
  have f2 : f 2=finRotate _ (finRotate _ t) := by rw [show 2=1+1 by rfl,fs,f1]
  have sumr : (∑ j ∈ range 19,r j)=(w.length:ℝ) := by
    rw [←hm,← Fin.sum_univ_eq_sum_range]
    let e : Equiv.Perm (Fin (heavy w).card) := Equiv.addLeft t
    have he (i : Fin (heavy w).card) : f i.val = e i := by simp [f,e]
    calc
      _ = ∑ i : Fin (heavy w).card,(episodeLength w (e i):ℝ) :=
        sum_congr rfl (fun i _ => by simp only [r,he])
      _ = ∑ i : Fin (heavy w).card,(episodeLength w i:ℝ) :=
        Equiv.sum_comp e (fun i => (episodeLength w i:ℝ))
      _ = _ := by rw [← Nat.cast_sum,sum_episodeLength w (card_pos.mp hpos)]
  have h2 : x 2 ≤ (44:ℝ) := by
    have l := Real.log_le_log (by positivity : 0 < (endpoint w (finRotate _ (finRotate _ t)):ℝ)+1)
      (by exact_mod_cast hz : (endpoint w (finRotate _ (finRotate _ t)):ℝ)+1 ≤ (2:ℝ)^44)
    rw [Real.log_pow] at l
    dsimp only [x,HeavyClipActual.clock]
    rw [f2]
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)< 2))).mpr l
  have xstep (j : ℕ) : x (j+1)≤ (1.585:ℝ)*x j := by
    dsimp only [x]
    rw [fs]
    exact HeavyClipActual.clock_step w ha hd hi _
  have hx (j : ℕ) : x (2+j)≤ (1.585:ℝ)^j*44 := by
    induction j with
    | zero => simpa using h2
    | succ j ih =>
      calc
        x (2+(j+1)) ≤ (1.585:ℝ)*x (2+j) := xstep (2+j)
        _ ≤ _ := by rw [pow_succ',mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hs := sum_le_sum (s:=range 17) (fun j _ =>
    (HeavyClipActual.episode_le_clock w ha hd hi (f (2+j))).trans (hx j))
  change (∑ j ∈ range 17,r (2+j)) ≤ ∑ j ∈ range 17,(1.585:ℝ)^j*44 at hs
  have hnum : (∑ j ∈ range 17,(1.585:ℝ)^j*44)< 190000 := by norm_num [sum_range_succ]
  have hpair' : r 0+r 1≤ 32 := by dsimp only [r]; rw [f0,f1]; exact_mod_cast hpair
  rw [show 19=2+17 by decide,sum_range_add] at sumr
  have hshort : (∑ j ∈ range 2,r j)=r 0+r 1 := by simp [sum_range_succ]
  rw [hshort] at sumr
  exact_mod_cast (by linarith only [hs,hnum,hpair',sumr] : (w.length:ℝ)< 190537)

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyTwoEpisodeHeight

/-- Uniform two-to-one decrease from the rising ceiling at the heavy step,
including the exact additive rounding cost. -/
theorem episode_height {r a x y : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) :
    2*((y:ℝ)+1) ≤ (3/2:ℝ)^r*((x:ℝ)+1)+1 := by
  have hi := HeavyEpisode.shifted_identity hr ha p
  have hcoeff : (2:ℕ) ≤ 2^(a-1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0< 2) (show 1 ≤ a-1 by omega)
  have hnat : (2:ℕ)^r*(2*y+1) ≤ 3^r*(x+1) := by
    rw [←hi]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right y hcoeff) _)
  have hreal : (2:ℝ)^r*(2*y+1) ≤ 3^r*((x:ℝ)+1) := by exact_mod_cast hnat
  rw [div_pow]
  apply (sub_le_iff_le_add.mp ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hreal]

/-- Two consecutive actual episodes with total rise clock at most 32
cannot exceed the forty-two-bit end ceiling from a 25-bit entry. -/
theorem height_after_two {r s a b x y z : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y)
    (q : AffineWord (List.replicate (s-1) 1 ++ [b]) y z)
    (hx : x ≤ 2^25) (ht : r+s ≤ 32) : z+1 ≤ 2^42 := by
  have h1 := episode_height hr ha p
  have h2 := episode_height hs hb q
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (3/2:ℝ)^s)
  have hcomb : 4*((z:ℝ)+1) ≤ (3/2:ℝ)^(r+s)*((x:ℝ)+1)+(3/2:ℝ)^s+2 := by
    rw [pow_add]
    linarith only [h2,hmul]
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) ht
  have hs32 : s ≤ 32 := by omega
  have hpows := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) hs32
  have hx' : (x:ℝ)+1 ≤ 2^25+1 := by exact_mod_cast Nat.add_le_add_right hx 1
  have hhi := mul_le_mul hpow hx' (by positivity) (by positivity)
  have hc : (3/2:ℝ)^32*((2:ℝ)^25+1)+(3/2:ℝ)^32+2 ≤ 4*(2:ℝ)^42 := by norm_num
  exact_mod_cast (show (z:ℝ)+1 ≤ 2^42 by linarith only [hcomb,hhi,hpows,hc])

/-- Entries with first rise at most five already satisfy the two-episode
clock restriction, by divisibility at the next rise. -/
theorem short_first_clock {r s a b x y z : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y)
    (q : AffineWord (List.replicate (s-1) 1 ++ [b]) y z)
    (hx : x ≤ 2^25) (hr5 : r ≤ 5) : r+s ≤ 32 := by
  have h1 := episode_height hr ha p
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) hr5
  have hx' : (x:ℝ)+1 ≤ 2^25+1 := by exact_mod_cast Nat.add_le_add_right hx 1
  have hhi := mul_le_mul hpow hx' (by positivity) (by positivity)
  have hc : (3/2:ℝ)^5*((2:ℝ)^25+1)+1 ≤ 2*(2:ℝ)^27 := by norm_num
  have hy : y+1 ≤ 2^27 := by
    exact_mod_cast (show (y:ℝ)+1 ≤ 2^27 by linarith only [h1,hhi,hc])
  have hle := (Nat.le_of_dvd (by omega : 0< y+1) (HeavyEpisode.start_dvd hs hb q)).trans hy
  have hs27 : s ≤ 27 := (Nat.pow_le_pow_iff_right (by decide : 1< 2)).mp hle
  omega

end CollatzConjecture.HeavyTwoEpisodeHeight

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic HeavyTwoEpisodeHeight

theorem nineteen_impossible_of_screen (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hm : (heavy w).card = 19) (hk : 190537 ≤ w.length)
    (gap : 1/(15600000:ℝ) ≤ (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3)
    (screen : ∀ {x y z r s a b : ℕ}, x < 32000000 → 6≤ r → 1≤ s → 2≤ a → 2≤ b →
      AffineWord (List.replicate (r-1) 1 ++ [a]) x y →
      AffineWord (List.replicate (s-1) 1 ++ [b]) y z → r+s≤ 32) :
    False := by
  obtain ⟨t,ht⟩ := exists_small_endpoint_nineteen w ha hd hi hm hk gap
  let u := finRotate (heavy w).card t
  let v := finRotate (heavy w).card u
  have p := consecutive_episode w ha hd hi t
  have q := consecutive_episode w ha hd hi u
  have rpos := episodeLength_pos w t
  have spos := episodeLength_pos w u
  have apos := exponent_heavy w u
  have bpos := exponent_heavy w v
  have hx : endpoint w t ≤ 2^25 := by omega
  have sum : episodeLength w t +episodeLength w u ≤ 32 := by
    by_cases short : episodeLength w t ≤ 5
    · exact short_first_clock rpos spos apos bpos p q hx short
    · exact screen ht (by omega) spos apos bpos p q
  have high : endpoint w v+1 ≤ 2^42 := height_after_two rpos spos apos bpos p q hx sum
  have ht' := nineteen_tail_cap w ha hd hi hm t sum (high.trans (by decide))
  omega

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyRunScreen

private def modulus (r e : ℕ) := 2^(e+(33-r))
private def residue (r e : ℕ) :=
  ((modulus r e + 1 - 2^e) * (((2^99+1)/3 : ℕ)^r)) % modulus r e

/-- The inverse of 3 modulo 2^99 gives one residue for each pair. Both
its congruence and its size are checked, so no inverse algorithm is trusted. -/
private theorem table : ∀ r : Fin 25, ∀ e : Fin 65, 6 ≤ r.val → 1 ≤ e.val →
    32000000 < 2^r.val * residue r.val e.val ∧
    modulus r.val e.val ∣ 3^r.val * residue r.val e.val + (2^e.val-1) := by
  set_option maxRecDepth 40000 in
  set_option maxHeartbeats 6000000 in
  decide +kernel

/-- No pair of consecutive heavy episodes starting below 32 million with
a first run of at least six can have more than 32 odd steps in total. -/
theorem first_two_runs_le {x y z r s a b : ℕ} (hx : x < 32000000)
    (hr : 6 ≤ r) (hs : 1 ≤ s) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p₁ : AffineWord (List.replicate (r-1) 1 ++ [a]) x y)
    (p₂ : AffineWord (List.replicate (s-1) 1 ++ [b]) y z) : r+s ≤ 32 := by
  by_contra! h
  obtain ⟨q,hq⟩ := HeavyEpisode.start_dvd (by omega : 1 ≤ r) ha p₁
  have hd := HeavyEpisode.start_dvd hs hb p₂
  have hx' : 2^r ≤ x+1 := Nat.le_of_dvd (by omega) ⟨q,hq⟩
  have hr' : r < 25 := by
    by_contra! hh
    have hl : 2^25 ≤ 2^r := Nat.pow_le_pow_right (by decide) hh
    omega
  let e := a-1
  have he : 0 < e := by dsimp [e];omega
  have h₁ := HeavyEpisode.shifted_identity (by omega : 1 ≤ r) ha p₁
  rw [hq, Nat.mul_left_comm (3^r) (2^r)] at h₁
  have hmul : 2^e*y+1=3^r*q := Nat.eq_of_mul_eq_mul_left (by positivity) h₁
  have hqle : q ≤ 32000000 := by
    have h1 : q ≤ 2^r*q := Nat.le_mul_of_pos_left q (by positivity)
    omega
  have hyle : 1 ≤ y := by
    have hj : 2^1 ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
    have h2 : 2^s ≤ y+1 := Nat.le_of_dvd (by omega) hd
    omega
  have hel : e < 65 := by
    by_contra! hh
    have h1 : 2^65 ≤ 2^e := Nat.pow_le_pow_right (by decide) hh
    have h2 : 2^e ≤ 2^e*y := Nat.le_mul_of_pos_right _ hyle
    have h3 : 3^r*q ≤ 3^24*32000000 := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) hqle
    omega
  obtain ⟨hbig,hres⟩ := table ⟨r,hr'⟩ ⟨e,hel⟩ hr he
  change 32000000 < 2^r * residue r e at hbig
  have hz : 2^(33-r) ∣ y+1 := dvd_trans (pow_dvd_pow 2 (by omega)) hd
  have hactual : modulus r e ∣ 3^r*q+(2^e-1) := by
    rw [← hmul]
    have hpow : 0 < 2^e := by positivity
    rw [show 2^e*y+1+(2^e-1)=2^e*(y+1) by rw [Nat.mul_add,Nat.mul_one]; omega]
    simpa [modulus,pow_add] using Nat.mul_dvd_mul_left (2^e) hz
  have hm := Nat.ModEq.add_right_cancel' (2^e-1)
    (hres.modEq_zero_nat.trans hactual.modEq_zero_nat.symm)
  have hc : Nat.Coprime (modulus r e) (3^r) := (by decide : Nat.Coprime 2 3).pow _ _
  have hm' := Nat.ModEq.cancel_left_of_coprime hc hm
  have hred : residue r e < modulus r e := Nat.mod_lt _ (by dsimp [modulus]; positivity)
  change residue r e % modulus r e = q % modulus r e at hm'
  rw [Nat.mod_eq_of_lt hred] at hm'
  have hle : 2^r * residue r e ≤ 2^r*q := Nat.mul_le_mul_left _ (hm' ▸ Nat.mod_le _ _)
  omega

end CollatzConjecture.HeavyRunScreen

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic HeavyFiniteRungs

/-- At least twenty heavy exponents occur in every positive, integral,
nontrivial Collatz cycle word, with repetitions permitted. -/
theorem twenty_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w ≠ 1) : 20 ≤ w.countP (fun a => decide (2≤ a)) := by
  by_contra! less
  have hcnt := card_heavy w
  have hlo := HeavyCount.sixteen_le_heavy w ha hd hi hne
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hp := sub_pos.mpr hlog
  have floor (i : Fin (heavy w).card) : (1000000:ℝ) ≤ endpoint w i := by
    have hh := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne
      (finRotate w.length (edge w i))
    exact_mod_cast hh.le
  have hfirst := length_ge_190537_of_sixteen_to_nineteen w ha hd hi floor
    (by omega) (by omega) hk (fun hb => HeavyCount.gap_before_47468 _ _ (by omega) hb hp)
    (fun hb => HeavyCount.gap_before_79335 _ _ (by omega) hb hp)
    (fun hb => gap_before_190537 _ _ (by omega) hb hp)
  have hm : (heavy w).card = 19 := by
    by_contra! ne
    have hu := length_lt_190537_of_heavy_le_eighteen w ha hd hi hne (by omega)
    omega
  have hu := length_lt_313200_of_heavy_le_nineteen w ha hd hi hne (by omega)
  have hg := gap_before_10781274 w.length w.sum (by omega) (by omega) hp
  exact nineteen_impossible_of_screen w ha hd hi hm hfirst hg HeavyRunScreen.first_two_runs_le

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyAlternative

open Function HeavyActualMinima

/-- Every given nontrivial positive periodic orbit of the ordinary Collatz map
visits twenty distinct strict local minima of its shortcut trajectory. -/
theorem twenty_distinct_shortcut_minima {n p : ℕ} (hn : 0< n) (hp : 0< p)
    (hper : collatzStep^[p] n=n) (hbad : ¬(n=1 ∨ n=2 ∨ n=4)) :
    ∃ f : Fin 20 → ℕ, Injective f ∧ ∀ i, MinimumVisited n (f i) :=
  distinct_minima_on_given_periodic_orbit hn hp hper hbad twenty_le_heavy

end CollatzConjecture.HeavyAlternative
