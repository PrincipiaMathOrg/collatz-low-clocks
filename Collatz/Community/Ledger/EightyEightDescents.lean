import Mathlib
import Collatz.Community.Ledger.RunCarryCount
import Collatz.Community.Ledger.RunStartBound
import Collatz.Community.Ledger.MerleFiniteBridge
import Collatz.Community.Ledger.LogTwoThreeGap
import Collatz.Community.Ledger.CycleBoundsVerifiedTwoPow68
import Collatz.Community.Ledger.CycleDescentCount
import Collatz.Community.Ledger.IntegralCycleObstructions
import Collatz.Community.Ledger.SlopeGrowthBound
import Collatz.Community.Ledger.ParityVectorBijection
import Collatz.Community.Ledger.CycleHeightGap

/-!
# No `m`-cycle with `m ≤ 88` above a floor of `2^68`

Under `CycleHeightGap.LowConverges (2 ^ 68)` (every `0 < n ≤ 2^68` reaches `1`: the published
exhaustive verification, a hypothesis here), a shortcut cycle that avoids `1` has at least
`89` descents (`eightynine_le_descents`). This improves `SeventyFiveValleys.seventysix_le_descents`
(`76`).

Notation: `x` is the minimum of the cycle, `k` its period, `K = odds k x` its number of odd steps,
`Λ = k log 2 − K log 3 > 0`, `m` the number of descents (= the number of run starts), and `V = 88`.

* **Defect** (`RunStartBound`): `Λ < Σ 1/a` over the run starts `a`. A small run start
  (`a + 1 < 2^V`) has `a > 2^68`; a large one has `a ≥ 2^V − 1`. So
  `Λ < sm/2^68 + lg/(2^V − 1)` (`lam_lt_split`).
* **Carry count** (`RunCarryCount.cycle_carry`): if `x + 1 < 2^V`, then
  `K ≤ V (1 + Σ_{d<lg} δ^(d+1) + sm)`.
* **Bootstrap.** If `x + 1 < 2^V`, five Farey certificates (`LogTwoThreeGap.log_gap_ge`, checked
  through the `10^-60` enclosures below) give in turn `K ≥ 3.97·10^17`, `lg ≥ 77`, `K ≥ 4.64·10^18`,
  `lg ≥ 82`, `K ≥ 2.74·10^19`, `lg ≥ 86`, `K ≥ 7.77·10^19`, `lg ≥ 88`, `K ≥ 1.75·10^24`. The last
  contradicts the carry count with `lg ≤ 88`.
* If `x + 1 ≥ 2^V`: `Λ < 88/(2^88 − 1)` gives `K ≥ 1.75·10^24`. For `K < 2^334`, the bridge gap
  `10^-101` gives `x < 88·10^101`, so `CycleRunChain.cycle_chain` gives
  `K ≤ (δ^88 − 1)/(δ − 1) · 343 < 2.4·10^20`. For `K ≥ 2^334` the cycle word has at least `375`
  valleys (`ValleyAnalytic.valley_count_ge_375`).

The carry count replaces the counting step in the proof of Theorem 15 of Hercher, *There are no
Collatz m-cycles with m ≤ 91* (arXiv:2201.00406v3). There, later minima of a window are bounded
below using `n_{i+ℓ} < n_i^{δ^ℓ}`, which is an upper bound. With the published floor `2^68` the
corrected argument stops at `88`; `89` does not close for any threshold `V`.
-/

set_option maxRecDepth 100000
set_option exponentiation.threshold 400

namespace CollatzConjecture.EightyEightDescents

open Function Finset SegmentRunChain RunCarryCount

/-! ## Sixty-digit enclosures of `log 2` and `log 3` -/

def l2lo : ℚ := 693147180559945309417232121458176568075500134360255254120680 / 10 ^ 60
def l2hi : ℚ := 693147180559945309417232121458176568075500134360255254120681 / 10 ^ 60
def l3lo : ℚ := 1098612288668109691395245236922525704647490557822749451734694 / 10 ^ 60
def l3hi : ℚ := 1098612288668109691395245236922525704647490557822749451734695 / 10 ^ 60

theorem l2lo_le : l2lo ≤ Logs23.L2lo := by decide +kernel
theorem l2hi_ge : Logs23.L2hi ≤ l2hi := by decide +kernel
theorem l3lo_le : l3lo ≤ Logs23.L2lo + Logs23.L32lo := by decide +kernel
theorem l3hi_ge : Logs23.L2hi + Logs23.L32hi ≤ l3hi := by decide +kernel

theorem log2_bounds : (l2lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (l2hi : ℝ) := by
  obtain ⟨a, b⟩ := Logs23.log_two_bounds
  have h1 : (l2lo : ℝ) ≤ (Logs23.L2lo : ℝ) := by exact_mod_cast l2lo_le
  have h2 : (Logs23.L2hi : ℝ) ≤ (l2hi : ℝ) := by exact_mod_cast l2hi_ge
  exact ⟨h1.trans a, b.trans h2⟩

theorem log3_bounds : (l3lo : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (l3hi : ℝ) := by
  obtain ⟨a, b⟩ := Logs23.log_three_bounds
  have h1 : (l3lo : ℝ) ≤ ((Logs23.L2lo + Logs23.L32lo : ℚ) : ℝ) := by exact_mod_cast l3lo_le
  have h2 : ((Logs23.L2hi + Logs23.L32hi : ℚ) : ℝ) ≤ (l3hi : ℝ) := by exact_mod_cast l3hi_ge
  exact ⟨h1.trans a, b.trans h2⟩

theorem form_gt {p q : ℕ} {r : ℚ} (h : r < p * l2lo - q * l3hi) :
    (r : ℝ) < p * Real.log 2 - q * Real.log 3 := by
  obtain ⟨a, -⟩ := log2_bounds
  obtain ⟨-, b⟩ := log3_bounds
  have hr : (r : ℝ) < (p : ℝ) * l2lo - q * l3hi := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) p)
  have h2 := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) q)
  linarith

theorem form_lt {p q : ℕ} (h : (p : ℚ) * l2hi < q * l3lo) :
    (p : ℝ) * Real.log 2 < q * Real.log 3 := by
  obtain ⟨-, a⟩ := log2_bounds
  obtain ⟨b, -⟩ := log3_bounds
  have hr : (p : ℝ) * l2hi < q * l3lo := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) p)
  have h2 := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) q)
  linarith

theorem pow_lt_of_log {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (x : ℝ) * Real.log a < y * Real.log b) : a ^ x < b ^ y := by
  have h' : Real.log ((a : ℝ) ^ x) < Real.log ((b : ℝ) ^ y) := by
    rw [Real.log_pow, Real.log_pow]; exact h
  have := (Real.log_lt_log_iff (by positivity) (by positivity)).mp h'
  exact_mod_cast this

/-- **A bootstrap stage.** A Farey pair `p'/q' < log₂ 3 < p/q` (`p q' = p' q + 1`), whose upper
form exceeds `r`, forces `K ≥ q + q'` once `0 < Λ ≤ r`. -/
theorem stage {p q p' q' S K : ℕ} {r : ℚ} (hdet : p * q' = p' * q + 1)
    (hhi : r < p * l2lo - q * l3hi) (hlo : (p' : ℚ) * l2hi < q' * l3lo)
    (h3 : 3 ^ K < 2 ^ S) (hK : 0 < K)
    (hΛ : (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ r) : q + q' ≤ K := by
  by_contra hlt
  have hg := form_gt hhi
  have hpos : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 :=
    sub_pos.mpr (LogTwoThreeEnclosure.mul_log_gt h3)
  have hup : 3 ^ q < 2 ^ p := by
    refine pow_lt_of_log (by norm_num) (by norm_num) ?_
    push_cast; linarith
  have hlow : 2 ^ p' < 3 ^ q' := by
    refine pow_lt_of_log (by norm_num) (by norm_num) ?_
    push_cast; exact form_lt hlo
  have h := LogTwoThreeGap.log_gap_ge hdet hlow hup hK (by omega) h3
  linarith

/-! ## `δ = log₂ 3` and the geometric carry -/

theorem delta_le : Real.logb 2 3 ≤ 317 / 200 := by
  obtain ⟨a, -⟩ := log2_bounds
  obtain ⟨-, b⟩ := log3_bounds
  have hc : (l3hi : ℝ) ≤ 317 / 200 * l2lo := by
    have h : l3hi ≤ 317 / 200 * l2lo := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ h2]
  linarith

theorem delta_ge : 158 / 100 ≤ Real.logb 2 3 := by
  obtain ⟨-, a⟩ := log2_bounds
  obtain ⟨b, -⟩ := log3_bounds
  have hc : 158 / 100 * (l2hi : ℝ) ≤ l3lo := by
    have h : 158 / 100 * l2hi ≤ l3lo := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, le_div_iff₀ h2]
  linarith

theorem carry_le_geom {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 317 / 200) (t : ℕ) :
    carry δ 0 t ≤ 317 / 200 * (((317 / 200 : ℝ) ^ t - 1) / (317 / 200 - 1)) := by
  have hs : carry δ 0 t ≤ ∑ d ∈ range t, (317 / 200 : ℝ) ^ (0 + 1 + d) :=
    sum_le_sum fun d _ => pow_le_pow_left₀ h0 hδ _
  have he : ∑ d ∈ range t, (317 / 200 : ℝ) ^ (0 + 1 + d) =
      317 / 200 * ∑ d ∈ range t, (317 / 200 : ℝ) ^ d := by
    rw [mul_sum]; refine sum_congr rfl fun d _ => ?_; rw [zero_add, pow_add, pow_one]
  rw [he, geom_sum_eq (by norm_num)] at hs
  exact hs

theorem carry_add_le {δ : ℝ} (hδ : 1 ≤ δ) {a b : ℕ} (hab : a ≤ b) :
    carry δ 0 a + ((b - a : ℕ) : ℝ) ≤ carry δ 0 b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hs : carry δ 0 (b + 1) = carry δ 0 b + δ ^ (0 + 1 + b) := by
      unfold carry; rw [sum_range_succ]
    have h1 : (1 : ℝ) ≤ δ ^ (0 + 1 + b) := one_le_pow₀ hδ
    rw [hs, show b + 1 - a = (b - a) + 1 by omega]
    push_cast
    linarith

/-! ## Counting on a cycle -/

section Cycle

variable {x k : ℕ}

theorem step_formula (i : ℕ) :
    shortcutStep^[i + 1] x = if shortcutStep^[i] x % 2 = 0 then shortcutStep^[i] x / 2
      else (3 * shortcutStep^[i] x + 1) / 2 := by
  rw [iterate_succ_apply']
  split_ifs with h
  · exact TenHalvingMerger.step_of_even h
  · exact TenHalvingMerger.step_of_odd (by omega)

theorem oddCount_eq : RunStartBound.oddCount (fun i => shortcutStep^[i] x) k = odds k x := by
  unfold RunStartBound.oddCount odds
  rw [card_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] x) with h | h <;> simp [h]

/-- On a cycle the even-to-odd transitions are as many as the odd-to-even ones. -/
theorem runCount_eq (hc : shortcutStep^[k] x = x) :
    RunStartBound.runCount (fun i => shortcutStep^[i] x) k = CycleDescents.descents k x := by
  unfold RunStartBound.runCount
  rw [card_filter, CycleDescents.descents_eq_sum]
  dsimp only
  have key : ∀ i, (if shortcutStep^[i] x % 2 = 0 ∧ shortcutStep^[i + 1] x % 2 = 1 then 1 else 0)
      + shortcutStep^[i] x % 2 =
      (if shortcutStep^[i] x % 2 = 1 ∧ shortcutStep^[i + 1] x % 2 = 0 then 1 else 0)
      + shortcutStep^[i + 1] x % 2 := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] x) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i + 1] x) with h' | h' <;>
    · rw [h, h']; simp
  have hs : ∑ i ∈ range k, ((if shortcutStep^[i] x % 2 = 0 ∧ shortcutStep^[i + 1] x % 2 = 1
      then 1 else 0) + shortcutStep^[i] x % 2) =
      ∑ i ∈ range k, ((if shortcutStep^[i] x % 2 = 1 ∧ shortcutStep^[i + 1] x % 2 = 0
      then 1 else 0) + shortcutStep^[i + 1] x % 2) := sum_congr rfl fun i _ => key i
  rw [sum_add_distrib, sum_add_distrib] at hs
  have hshift : ∑ i ∈ range k, shortcutStep^[i + 1] x % 2 =
      ∑ i ∈ range k, shortcutStep^[i] x % 2 := by
    have h1 := sum_range_succ' (fun i => shortcutStep^[i] x % 2) k
    have h2 := sum_range_succ (fun i => shortcutStep^[i] x % 2) k
    simp only [hc, iterate_zero, id_eq] at h1 h2
    omega
  rw [hshift] at hs
  omega

theorem sm_add_lg (V : ℕ) :
    sm V k x + lg V k x = RunStartBound.runCount (fun i => shortcutStep^[i] x) k := by
  unfold sm lg RunStartBound.runCount
  rw [← sum_add_distrib, card_filter]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  simp only [iterate_succ_apply']
  generalize shortcutStep^[i] x = z
  unfold smallStart largeStart
  split_ifs <;> omega

theorem runs_eq : runs k x = CycleDescents.descents k x := by
  rw [CycleDescents.descents_eq_sum]
  unfold runs sw
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_succ_apply']

/-- One term of the run-start sum. -/
theorem term_le (V z : ℕ) (hV : 1 ≤ V) (hz : 2 ^ 68 < shortcutStep z) :
    (if z % 2 = 0 ∧ shortcutStep z % 2 = 1 then 1 / (shortcutStep z : ℝ) else 0) ≤
      (smallStart V z : ℝ) / 2 ^ 68 + (largeStart V z : ℝ) / (2 ^ V - 1) := by
  have hV2 : (2 : ℝ) ≤ 2 ^ V := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ V := pow_le_pow_right₀ (by norm_num) hV
  have hzR : (2 : ℝ) ^ 68 < shortcutStep z := by exact_mod_cast hz
  have hden : (0 : ℝ) < 2 ^ V - 1 := by linarith
  by_cases ht : z % 2 = 0 ∧ shortcutStep z % 2 = 1
  · rw [if_pos ht, smallStart_at ht.1 ht.2, largeStart_at ht.1 ht.2]
    by_cases hs : shortcutStep z + 1 < 2 ^ V
    · rw [if_pos hs, if_pos hs]
      simp only [Nat.cast_one, Nat.cast_zero, zero_div, add_zero]
      exact one_div_le_one_div_of_le (by positivity) hzR.le
    · rw [if_neg hs, if_neg hs]
      simp only [Nat.cast_one, Nat.cast_zero, zero_div, zero_add]
      have hle : (2 : ℝ) ^ V - 1 ≤ shortcutStep z := by
        have : 2 ^ V ≤ shortcutStep z + 1 := by omega
        have : (2 : ℝ) ^ V ≤ (shortcutStep z : ℝ) + 1 := by exact_mod_cast this
        linarith
      exact one_div_le_one_div_of_le hden hle
  · rw [if_neg ht]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg (Nat.cast_nonneg _) hden.le)

/-- **Defect split.** -/
theorem lam_lt_split (V : ℕ) (hV : 1 ≤ V) (hk : 0 < k) (hc : shortcutStep^[k] x = x)
    (hfl : ∀ i, 2 ^ 68 < shortcutStep^[i] x) :
    (k : ℝ) * Real.log 2 - (odds k x : ℝ) * Real.log 3 <
      (sm V k x : ℝ) / 2 ^ 68 + (lg V k x : ℝ) / (2 ^ V - 1) := by
  have hper : ∀ i, shortcutStep^[i + k] x = shortcutStep^[i] x := fun i => by
    rw [iterate_add_apply, hc]
  have hpos : ∀ i, 0 < shortcutStep^[i] x := fun i => lt_trans (by positivity) (hfl i)
  have h := RunStartBound.log_gap_lt_runStartSum (c := fun i => shortcutStep^[i] x) hk hper hpos
    (fun i => step_formula i)
  rw [oddCount_eq] at h
  refine h.trans_le ?_
  unfold RunStartBound.runStartSum sm lg
  push_cast
  rw [sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := term_le V (shortcutStep^[i] x) hV
    (by have h := hfl (i + 1); rwa [iterate_succ_apply'] at h)
  simp only [← iterate_succ_apply' shortcutStep i x] at this
  exact this

end Cycle

/-! ## The word of a cycle, with its length -/

theorem odds_first {x a : ℕ} (hx : x % 2 = 1) (ha : 0 < a)
    (hev : ∀ i, 0 < i → i < a → shortcutStep^[i] x % 2 = 0) : odds a x = 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold odds
  rw [sum_range_succ']
  have h0 : ∑ i ∈ range b, shortcutStep^[i + 1] x % 2 = 0 :=
    sum_eq_zero fun i hi => hev (i + 1) (by omega) (by have := mem_range.mp hi; omega)
  rw [h0, iterate_zero, id_eq, hx]

theorem exists_word_len : ∀ k x : ℕ, x % 2 = 1 → shortcutStep^[k] x % 2 = 1 →
    ∃ w : List ℕ, AffineWord w x (shortcutStep^[k] x) ∧ (∀ a ∈ w, 0 < a) ∧ w.sum = k ∧
      w.countP (fun a => decide (a ≠ 1)) = CycleDescents.descents k x ∧ w.length = odds k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hy
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨[], AffineWord.nil x, by simp, by simp, by simp [CycleDescents.descents],
        by simp [odds]⟩
    · have hex : ∃ a, 0 < a ∧ shortcutStep^[a] x % 2 = 1 := ⟨k, hk, hy⟩
      obtain ⟨a, ⟨ha0, haodd⟩, hmin⟩ : ∃ a, (0 < a ∧ shortcutStep^[a] x % 2 = 1) ∧
          ∀ i < a, ¬(0 < i ∧ shortcutStep^[i] x % 2 = 1) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
      have hak : a ≤ k := by
        by_contra hlt
        exact hmin k (by omega) ⟨hk, hy⟩
      have hev : ∀ i, 0 < i → i < a → shortcutStep^[i] x % 2 = 0 := by
        intro i hi hia
        have h := hmin i hia
        by_contra hne
        exact h ⟨hi, by omega⟩
      have hstep := CycleDescents.run hx a ha0 hev
      have htail : shortcutStep^[k - a] (shortcutStep^[a] x) = shortcutStep^[k] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hak]
      obtain ⟨w, hw, hpos, hsum, hcnt, hlen⟩ := ih (k - a) (by omega) (shortcutStep^[a] x) haodd
        (by rw [htail]; exact hy)
      rw [htail] at hw
      have e : CycleDescents.descents k x = CycleDescents.descents a x +
          CycleDescents.descents (k - a) (shortcutStep^[a] x) := by
        have h := CycleDescents.descents_add a (k - a) x
        rwa [Nat.add_sub_of_le hak] at h
      have eo : odds k x = odds a x + odds (k - a) (shortcutStep^[a] x) := by
        unfold odds
        rw [← sum_shift (fun z => z % 2), Nat.add_sub_of_le hak]
      refine ⟨a :: w, AffineWord.cons hstep hw, ?_, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha0
        · exact hpos b hb
      · rw [List.sum_cons, hsum]
        omega
      · rw [List.countP_cons, hcnt, e, CycleDescents.descents_first_run hx ha0 hev haodd,
          Nat.add_comm]
        simp only [decide_eq_true_eq]
      · rw [List.length_cons, hlen, eo, odds_first hx ha0 hev, Nat.add_comm]

/-! ## The main theorem -/

/-- `A`: the bootstrap with a minimum below `2^88`. -/
theorem case_small {x k : ℕ} (hx : 0 < x) (hk : 0 < k) (hc : shortcutStep^[k] x = x)
    (hmin : ∀ i, x ≤ shortcutStep^[i] x) (hfl : ∀ i, 2 ^ 68 < shortcutStep^[i] x)
    (hm : CycleDescents.descents k x ≤ 88) (hsmall : x + 1 < 2 ^ 88)
    (h3 : 3 ^ odds k x < 2 ^ k) (hK : 0 < odds k x) : False := by
  set K := odds k x with hKdef
  set s := sm 88 k x
  set l := lg 88 k x
  have hsl : s + l ≤ 88 := by
    have := sm_add_lg (x := x) (k := k) 88
    rw [runCount_eq hc] at this; omega
  have hδ1 : (1 : ℝ) ≤ Real.logb 2 3 := le_trans (by norm_num) delta_ge
  have hcar := cycle_carry hx hk hc hmin hsmall
  have hlam := lam_lt_split 88 (by norm_num) hk hc hfl
  -- carry count with `l ≤ t`
  have bound : ∀ t : ℕ, l ≤ t → t ≤ 88 → (K : ℝ) ≤
      88 * (1 + 317 / 200 * (((317 / 200 : ℝ) ^ t - 1) / (317 / 200 - 1)) + (88 - t)) := by
    intro t hlt ht
    have h1 := carry_add_le hδ1 hlt
    have h2 := carry_le_geom (by linarith) delta_le t
    have hs : (s : ℝ) ≤ 88 - l := by
      have : s ≤ 88 - l := by omega
      have h' : ((88 - l : ℕ) : ℝ) = 88 - l := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← h']; exact_mod_cast this
    have h3' : ((t - l : ℕ) : ℝ) = t - l := by rw [Nat.cast_sub hlt]
    rw [h3'] at h1
    push_cast at hcar
    have hl : (l : ℝ) ≤ t := by exact_mod_cast hlt
    linarith
  -- the defect with `t ≤ l`
  have lam : ∀ t : ℕ, t ≤ l → (k : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
      (88 - t) / 2 ^ 68 + t / (2 ^ 88 - 1) := by
    intro t htl
    have hs : (s : ℝ) + l ≤ 88 := by exact_mod_cast hsl
    have ht : (t : ℝ) ≤ l := by exact_mod_cast htl
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    norm_num at hlam ⊢
    linarith
  -- stage 0
  have s0 : 130441933147714940 + 267118416222671843 ≤ K :=
    stage (p := 206745572560704147) (p' := 423372672964960618)
      (r := (88 - 0) / 2 ^ 68 + 0 / (2 ^ 88 - 1)) (by norm_num) (by decide +kernel)
      (by decide +kernel) h3 hK (by have := lam 0 (Nat.zero_le _); push_cast; linarith)
  have l1 : 77 ≤ l := by
    by_contra h
    have := bound 76 (by omega) (by norm_num)
    have hK' : (397560349370386783 : ℝ) ≤ K := by exact_mod_cast s0
    norm_num at this
    linarith
  have s1 : 397560349370386783 + 4242721909926539673 ≤ K :=
    stage (p := 630118245525664765) (p' := 6724555128221608268)
      (r := (88 - 77) / 2 ^ 68 + 77 / (2 ^ 88 - 1)) (by norm_num) (by decide +kernel)
      (by decide +kernel) h3 hK (by have := lam 77 l1; push_cast; linarith)
  have l2 : 82 ≤ l := by
    by_contra h
    have := bound 81 (by omega) (by norm_num)
    have hK' : (4640282259296926456 : ℝ) ≤ K := by exact_mod_cast s1
    norm_num at this
    linarith
  have s2 : 4640282259296926456 + 22803850947114245497 ≤ K :=
    stage (p := 7354673373747273033) (p' := 36143248623210700400)
      (r := (88 - 82) / 2 ^ 68 + 82 / (2 ^ 88 - 1)) (by norm_num) (by decide +kernel)
      (by decide +kernel) h3 hK (by have := lam 82 l2; push_cast; linarith)
  have l3 : 86 ≤ l := by
    by_contra h
    have := bound 85 (by omega) (by norm_num)
    have hK' : (27444133206411171953 : ℝ) ≤ K := by exact_mod_cast s2
    norm_num at this
    linarith
  have s3 : 27444133206411171953 + 50247984153525417450 ≤ K :=
    stage (p := 43497921996957973433) (p' := 79641170620168673833)
      (r := (88 - 86) / 2 ^ 68 + 86 / (2 ^ 88 - 1)) (by norm_num) (by decide +kernel)
      (by decide +kernel) h3 hK (by have := lam 86 l3; push_cast; linarith)
  have l4 : 88 ≤ l := by
    by_contra h
    have := bound 87 (by omega) (by norm_num)
    have hK' : (77692117359936589403 : ℝ) ≤ K := by exact_mod_cast s3
    norm_num at this
    linarith
  have s4 : 31150961018190238869556 + 1721039188200292347893905 ≤ K :=
    stage (p := 49373105075258054570781) (p' := 2727782575569043909543559)
      (r := (88 - 88) / 2 ^ 68 + 88 / (2 ^ 88 - 1)) (by norm_num) (by decide +kernel)
      (by decide +kernel) h3 hK (by have := lam 88 l4; push_cast; linarith)
  have := bound 88 (by omega) le_rfl
  have hK' : (1752190149218482586763461 : ℝ) ≤ K := by exact_mod_cast s4
  norm_num at this
  linarith

/-- `B`: a minimum at or above `2^88 − 1`, below the large-period range. -/
theorem case_large {x k : ℕ} (hx : 0 < x) (hk : 0 < k) (hc : shortcutStep^[k] x = x)
    (hmin : ∀ i, x ≤ shortcutStep^[i] x)
    (hm : CycleDescents.descents k x ≤ 88) (hbig : 2 ^ 88 ≤ x + 1)
    (h3 : 3 ^ odds k x < 2 ^ k) (hK : 0 < odds k x) (hKs : odds k x < 2 ^ 334) : False := by
  set K := odds k x with hKdef
  have hper : ∀ i, shortcutStep^[i + k] x = shortcutStep^[i] x := fun i => by
    rw [iterate_add_apply, hc]
  have hpos : ∀ i, 0 < shortcutStep^[i] x := fun i => lt_of_lt_of_le hx (hmin i)
  have hxl := RunStartBound.min_mul_log_gap_lt_runs (c := fun i => shortcutStep^[i] x) hk hper hpos
    (fun i => step_formula i) hx hmin
  rw [oddCount_eq, runCount_eq hc] at hxl
  have hmR : (CycleDescents.descents k x : ℝ) ≤ 88 := by exact_mod_cast hm
  have hΛpos : 0 < (k : ℝ) * Real.log 2 - K * Real.log 3 :=
    sub_pos.mpr (LogTwoThreeEnclosure.mul_log_gt h3)
  have hxR : (2 : ℝ) ^ 88 - 1 ≤ x := by
    have : (2 : ℝ) ^ 88 ≤ (x : ℝ) + 1 := by exact_mod_cast hbig
    linarith
  -- `Λ ≤ 88 / (2^88 - 1)`
  have hlam : (k : ℝ) * Real.log 2 - K * Real.log 3 ≤ 88 / (2 ^ 88 - 1) := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left hxR hΛpos.le
    have h2 : (x : ℝ) * ((k : ℝ) * Real.log 2 - K * Real.log 3) < 88 := by linarith
    linarith
  have s4 : 31150961018190238869556 + 1721039188200292347893905 ≤ K :=
    stage (p := 49373105075258054570781) (p' := 2727782575569043909543559)
      (r := 88 / (2 ^ 88 - 1)) (by norm_num) (by decide +kernel)
      (by decide +kernel) h3 hK (by push_cast; linarith)
  -- the bridge: `Λ ≥ 10^-101`, so `x < 88 · 10^101`
  have hq : K < Logs23.qBr' := hKs.trans_le (by decide +kernel)
  have hgap := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm K (k : ℤ) hK hq)
  push_cast at hgap
  rw [abs_of_pos hΛpos] at hgap
  have hx101 : (x : ℝ) < 88 * 10 ^ 101 := by
    have h1 : (x : ℝ) * (1 / 10 ^ 101) ≤ x * ((k : ℝ) * Real.log 2 - K * Real.log 3) :=
      mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
    have h2 : (x : ℝ) * ((k : ℝ) * Real.log 2 - K * Real.log 3) < 88 := by linarith
    have h3' : (x : ℝ) * (1 / 10 ^ 101) < 88 := lt_of_le_of_lt h1 h2
    rw [mul_one_div] at h3'
    exact (div_lt_iff₀ (by positivity)).mp h3'
  have hx343 : x + 1 ≤ 2 ^ 343 := by
    have : x < 88 * 10 ^ 101 := by exact_mod_cast hx101
    have h' : 88 * 10 ^ 101 ≤ 2 ^ 343 := by decide +kernel
    omega
  have hlog : Real.logb 2 ((x : ℝ) + 1) ≤ 343 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      show (343 : ℝ) = ((343 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hx343
  -- the run chain
  have hch := CycleRunChain.cycle_chain hx hk hc hmin
  rw [runs_eq] at hch
  have hδ1 : (158 / 100 : ℝ) ≤ Real.logb 2 3 := delta_ge
  have hδu : Real.logb 2 3 ≤ 317 / 200 := delta_le
  have hpw : Real.logb 2 3 ^ CycleDescents.descents k x ≤ (317 / 200 : ℝ) ^ 88 :=
    (pow_le_pow_right₀ (by linarith) hm).trans (pow_le_pow_left₀ (by linarith) hδu 88)
  have hA : (Real.logb 2 3 ^ CycleDescents.descents k x - 1) / (Real.logb 2 3 - 1) ≤
      ((317 / 200 : ℝ) ^ 88 - 1) / (58 / 100) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 3 ^ CycleDescents.descents k x := one_le_pow₀ (by linarith)
    have ha : (0 : ℝ) ≤ Real.logb 2 3 ^ CycleDescents.descents k x - 1 := by linarith
    have hb : (58 / 100 : ℝ) ≤ Real.logb 2 3 - 1 := by linarith
    calc (Real.logb 2 3 ^ CycleDescents.descents k x - 1) / (Real.logb 2 3 - 1)
        ≤ (Real.logb 2 3 ^ CycleDescents.descents k x - 1) / (58 / 100) :=
          div_le_div_of_nonneg_left ha (by norm_num) hb
      _ ≤ ((317 / 200 : ℝ) ^ 88 - 1) / (58 / 100) := by gcongr
  have hA0 : 0 ≤ (Real.logb 2 3 ^ CycleDescents.descents k x - 1) / (Real.logb 2 3 - 1) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 3 ^ CycleDescents.descents k x := one_le_pow₀ (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.logb 2 ((x : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ x := Nat.cast_nonneg _; linarith)
  have hKu : (K : ℝ) ≤ ((317 / 200 : ℝ) ^ 88 - 1) / (58 / 100) * 343 :=
    hch.trans (mul_le_mul hA hlog hl0 (le_trans hA0 hA))
  have hK' : (1752190149218482586763461 : ℝ) ≤ K := by exact_mod_cast s4
  norm_num at hKu
  linarith

/-- **Main theorem.** If every `0 < n ≤ 2^68` reaches `1`, a shortcut cycle that avoids `1` has
at least `89` descents: there is no nontrivial `m`-cycle with `m ≤ 88`. -/
theorem eightynine_le_descents (hlow : CycleHeightGap.LowConverges (2 ^ 68)) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ i < k, shortcutStep^[i] n ≠ 1) : 89 ≤ CycleDescents.descents k n := by
  by_contra hbad
  have hm' : CycleDescents.descents k n ≤ 88 := by omega
  -- the minimum of the cycle
  obtain ⟨j, -, hjmin⟩ := exists_min_image (range k) (fun i => shortcutStep^[i] n)
    (nonempty_range_iff.mpr hk.ne')
  set x := shortcutStep^[j] n with hxdef
  have hpp : IsPeriodicPt shortcutStep k n := hc
  have hfl0 : ∀ i, 2 ^ 68 < shortcutStep^[i] n :=
    CycleCertificate.points_gt (EliahouTable.level68 hlow) hk hn hc h1
  have hshift : ∀ i, shortcutStep^[i] x = shortcutStep^[i + j] n := fun i => by
    rw [hxdef, ← iterate_add_apply]
  have hfl : ∀ i, 2 ^ 68 < shortcutStep^[i] x := fun i => by rw [hshift]; exact hfl0 _
  have hx : 0 < x := by have h := hfl 0; simp only [iterate_zero, id_eq] at h; omega
  have hmin : ∀ i, x ≤ shortcutStep^[i] x := by
    intro i
    rw [hshift, ← hpp.iterate_mod_apply]
    exact hjmin _ (mem_range.mpr (Nat.mod_lt _ hk))
  have hcx : shortcutStep^[k] x = x := by
    rw [hxdef, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hc]
  have hm : CycleDescents.descents k x ≤ 88 := by
    rw [hxdef, CycleDescents.descents_iterate hc j]; exact hm'
  have h3 : 3 ^ odds k x < 2 ^ k :=
    SlopeGrowthBound.three_pow_lt_of_cycle hk hcx (ParityVectorBijection.slope_eq_three_pow_sum k x)
  have hxodd := CycleRunChain.min_odd hx hmin
  have hK : 0 < odds k x := by
    unfold odds
    have : shortcutStep^[0] x % 2 ≤ ∑ i ∈ range k, shortcutStep^[i] x % 2 :=
      single_le_sum (f := fun i => shortcutStep^[i] x % 2) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hk)
    simp only [iterate_zero, id_eq, hxodd] at this
    omega
  by_cases hlarge : 2 ^ 334 ≤ odds k x
  · -- the word of the cycle has at least `375` valleys
    obtain ⟨w, hw, hpos, hsum, hcnt, hlen⟩ := exists_word_len k x hxodd (by rw [hcx]; exact hxodd)
    rw [hcx] at hw
    have hwne : w ≠ [] := by
      intro h; rw [h, List.sum_nil] at hsum; omega
    have hd := cycleDenominator_pos_of_affineWord hwne hw
    have hr := cycleRoot_of_affineWord hwne hw
    have hden : (cycleRoot w).den = 1 := by rw [hr]; simp
    have hx1 : x ≠ 1 := by have h := hfl 0; simp only [iterate_zero, id_eq] at h; omega
    have hne : cycleRoot w ≠ 1 := by rw [hr]; exact_mod_cast hx1
    have h375 := ValleyAnalytic.valley_count_ge_375 w hpos hd hden hne (by rw [hlen]; exact hlarge)
    have hv := CycleDescents.valleyCount_le_countP w
    omega
  by_cases hsmall : x + 1 < 2 ^ 88
  · exact case_small hx hk hcx hmin hfl hm hsmall h3 hK
  · exact case_large hx hk hcx hmin hm (by omega) h3 hK (by omega)

end CollatzConjecture.EightyEightDescents
