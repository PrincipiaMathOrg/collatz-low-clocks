import Mathlib
import Collatz.Community.Ledger.HV06ScriptColumns
import Collatz.Community.Ledger.HV06GoodCutParameters

/-!
# HV06: an actual common cut of the full ordinary edit script

Supporting work for the existing HV06/Last Exit part. The first either-arm
crossing selects a literal common-column prefix. Its gap caps, clock and
odd-count lags, population scales and actual endpoint heights are derived
from the accepted sourcewise good-event estimates. The original full-word
edit budget and both original dyadic lifts are preserved.

The final constructor chooses a reduced optimal full script from the
ordinary edit distance and works for every sufficiently large actual N.
It assumes no synchronized cutoff or eventually valid numerical budget.
This is an input to the fixed-root HV06 feasibility investigation, not a
proof of its capacity limit or either central Collatz obligation.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-! Component: FirstEitherCrossing -/

/-! # The first either-arm column crossing

The two natural clocks may be arbitrary, including nonmonotone. A terminal
crossing on either arm supplies the least crossing index; positive thresholds
and zero initial clocks put its predecessor inside the finite column range.
-/

namespace CollatzConjecture.HV06GoodCut

/-- The genuine first either-arm crossing, with every earlier column
strictly below both thresholds. No monotonicity is needed. -/
theorem exists_first_either_crossing (l r : ℕ → ℕ) {m Kleft Kright : ℕ}
    (hKleft : 0 < Kleft) (hKright : 0 < Kright)
    (hlzero : l 0 = 0) (hrzero : r 0 = 0)
    (hterminal : Kleft ≤ l m ∨ Kright ≤ r m) :
    ∃ i : ℕ, i < m ∧
      (∀ j ≤ i, l j < Kleft ∧ r j < Kright) ∧
      (Kleft ≤ l (i + 1) ∨ Kright ≤ r (i + 1)) := by
  classical
  have hex : ∃ j : ℕ, Kleft ≤ l j ∨ Kright ≤ r j := ⟨m, hterminal⟩
  let c : ℕ := Nat.find hex
  have hc : Kleft ≤ l c ∨ Kright ≤ r c := Nat.find_spec hex
  have hcm : c ≤ m := Nat.find_min' hex hterminal
  have hcpos : 0 < c := by
    by_contra! hzero
    have heq : c = 0 := by omega
    rw [heq, hlzero, hrzero] at hc
    omega
  let i : ℕ := c - 1
  have hnext : i + 1 = c := by dsimp [i]; omega
  refine ⟨i, by dsimp [i]; omega, ?_, ?_⟩
  · intro j hj
    have hjc : j < c := by dsimp [i] at hj; omega
    have hnot : ¬(Kleft ≤ l j ∨ Kright ≤ r j) := Nat.find_min hex hjc
    omega
  · simpa only [hnext] using hc

/-- The predecessor/next-column form used by the paired-word consumer. -/
theorem exists_either_crossing (l r : ℕ → ℕ) {m Kleft Kright : ℕ}
    (hKleft : 0 < Kleft) (hKright : 0 < Kright)
    (hlzero : l 0 = 0) (hrzero : r 0 = 0)
    (hterminal : Kleft ≤ l m ∨ Kright ≤ r m) :
    ∃ i : ℕ, i < m ∧ l i < Kleft ∧ r i < Kright ∧
      (Kleft ≤ l (i + 1) ∨ Kright ≤ r (i + 1)) := by
  obtain ⟨i, him, hbefore, hnext⟩ :=
    exists_first_either_crossing l r hKleft hKright hlzero hrzero hterminal
  exact ⟨i, him, (hbefore i le_rfl).1, (hbefore i le_rfl).2, hnext⟩

/-- A crossing column whose two increments are bounded has a predecessor
within that bound of at least one of the two thresholds. -/
theorem either_near_crossing_of_step_bounds
    (l r : ℕ → ℕ) {i G Kleft Kright : ℕ}
    (hcross : Kleft ≤ l (i + 1) ∨ Kright ≤ r (i + 1))
    (hlstep : l (i + 1) ≤ l i + G) (hrstep : r (i + 1) ≤ r i + G) :
    Kleft - G ≤ l i ∨ Kright - G ≤ r i := by
  rcases hcross with hleft | hright
  · left
    omega
  · right
    omega

/-- Step bounds are required only at columns that are still below both
thresholds. The actual first crossing is constructed before using them. -/
theorem exists_either_crossing_with_gap (l r : ℕ → ℕ) {m Kleft Kright G : ℕ}
    (hKleft : 0 < Kleft) (hKright : 0 < Kright)
    (hlzero : l 0 = 0) (hrzero : r 0 = 0)
    (hterminal : Kleft ≤ l m ∨ Kright ≤ r m)
    (hstep : ∀ i < m, l i < Kleft → r i < Kright →
      l (i + 1) ≤ l i + G ∧ r (i + 1) ≤ r i + G) :
    ∃ i : ℕ, i < m ∧ l i < Kleft ∧ r i < Kright ∧
      (Kleft ≤ l (i + 1) ∨ Kright ≤ r (i + 1)) ∧
      (Kleft - G ≤ l i ∨ Kright - G ≤ r i) := by
  obtain ⟨i, him, hleft, hright, hcross⟩ :=
    exists_either_crossing l r hKleft hKright hlzero hrzero hterminal
  obtain ⟨hlstep, hrstep⟩ := hstep i him hleft hright
  exact ⟨i, him, hleft, hright, hcross,
    either_near_crossing_of_step_bounds l r hcross hlstep hrstep⟩

end CollatzConjecture.HV06GoodCut

/-! Component: CoefficientRatio -/

/-! # Coefficient ratios paid by clock and odd-input discrepancies

The coefficient is `3^u / 2^s`, with the same orientation as the actual
shortcut slope. All bounds follow from exponent differences and `3 ≤ 4`;
no orbit, stopping-time, or logarithmic premise is used.
-/

namespace CollatzConjecture.HV06PairedCut

def coefficient (s u : ℕ) : ℚ := (3 : ℚ) ^ u / 2 ^ s

theorem coefficient_pos (s u : ℕ) : 0 < coefficient s u := by
  unfold coefficient
  positivity

/-- Only the two discrepancies relevant to this orientation are needed. -/
theorem coefficient_le_scaled {s t u v C D : ℕ}
    (hclock : t ≤ s + C) (hodds : u ≤ v + D) :
    coefficient s u ≤ (2 : ℚ) ^ (C + 2 * D) * coefficient t v := by
  unfold coefficient
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ s)
    (by positivity : (0 : ℚ) < 2 ^ t)).mpr
  have hthree : (3 : ℚ) ^ u ≤ 3 ^ v * 3 ^ D := by
    calc
      _ ≤ (3 : ℚ) ^ (v + D) := pow_le_pow_right₀ (by norm_num) hodds
      _ = _ := pow_add _ _ _
  have htwo : (2 : ℚ) ^ t ≤ 2 ^ s * 2 ^ C := by
    calc
      _ ≤ (2 : ℚ) ^ (s + C) := pow_le_pow_right₀ (by norm_num) hclock
      _ = _ := pow_add _ _ _
  have hcost : (3 : ℚ) ^ D ≤ 2 ^ (2 * D) := by
    calc
      _ ≤ (4 : ℚ) ^ D := pow_le_pow_left₀ (by norm_num) (by norm_num) D
      _ = (2 : ℚ) ^ (2 * D) := by rw [pow_mul]; norm_num
  calc
    (3 : ℚ) ^ u * 2 ^ t ≤ (3 ^ v * 3 ^ D) * (2 ^ s * 2 ^ C) :=
      mul_le_mul hthree htwo (by positivity) (by positivity)
    _ ≤ (3 ^ v * 2 ^ (2 * D)) * (2 ^ s * 2 ^ C) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)
    _ = ((2 : ℚ) ^ (C + 2 * D) * 3 ^ v) * 2 ^ s := by rw [pow_add]; ring

theorem coefficient_ratios {s t u v C D : ℕ}
    (hst : s ≤ t + C) (hts : t ≤ s + C)
    (huv : u ≤ v + D) (hvu : v ≤ u + D) :
    coefficient s u ≤ (2 : ℚ) ^ (C + 2 * D) * coefficient t v ∧
      coefficient t v ≤ (2 : ℚ) ^ (C + 2 * D) * coefficient s u :=
  ⟨coefficient_le_scaled hts huv, coefficient_le_scaled hst hvu⟩

/-- `J` edits with gap cost at most `G` give this symmetric coefficient factor. -/
theorem edit_coefficient_ratios {s t u v J G : ℕ}
    (hst : s ≤ t + J * G) (hts : t ≤ s + J * G)
    (huv : u ≤ v + J) (hvu : v ≤ u + J) :
    coefficient s u ≤ (2 : ℚ) ^ (J * (G + 2)) * coefficient t v ∧
      coefficient t v ≤ (2 : ℚ) ^ (J * (G + 2)) * coefficient s u := by
  simpa only [show J * G + 2 * J = J * (G + 2) by ring] using
    coefficient_ratios hst hts huv hvu

theorem edit_coefficient_ratios_real {s t u v J G : ℕ}
    (hst : s ≤ t + J * G) (hts : t ≤ s + J * G)
    (huv : u ≤ v + J) (hvu : v ≤ u + J) :
    (3 : ℝ) ^ u / 2 ^ s ≤ (2 : ℝ) ^ (J * (G + 2)) * ((3 : ℝ) ^ v / 2 ^ t) ∧
      (3 : ℝ) ^ v / 2 ^ t ≤ (2 : ℝ) ^ (J * (G + 2)) * ((3 : ℝ) ^ u / 2 ^ s) := by
  obtain ⟨hleft, hright⟩ := edit_coefficient_ratios hst hts huv hvu
  unfold coefficient at hleft hright
  have hleftR := (Rat.cast_le (K := ℝ)).mpr hleft
  have hrightR := (Rat.cast_le (K := ℝ)).mpr hright
  push_cast at hleftR hrightR
  exact ⟨hleftR, hrightR⟩

/-- A threshold crossing by either member transfers to both members under
the two symmetric coefficient bounds. Lower bounds are not needed here. -/
theorem threshold_transfer {x y S : ℝ} {G E : ℕ} (hS : 0 < S)
    (hxy : x ≤ (2 : ℝ) ^ E * y) (hyx : y ≤ (2 : ℝ) ^ E * x)
    (hsmall : x < S * 2 ^ G ∨ y < S * 2 ^ G) :
    x < S * 2 ^ (G + E) ∧ y < S * 2 ^ (G + E) := by
  have hpower : (2 : ℝ) ^ G ≤ 2 ^ (G + E) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hwide : S * (2 : ℝ) ^ G ≤ S * 2 ^ (G + E) :=
    mul_le_mul_of_nonneg_left hpower hS.le
  have heq : (2 : ℝ) ^ E * (S * 2 ^ G) = S * 2 ^ (G + E) := by rw [pow_add]; ring
  rcases hsmall with hx | hy
  · refine ⟨hx.trans_le hwide, ?_⟩
    calc
      y ≤ (2 : ℝ) ^ E * x := hyx
      _ < (2 : ℝ) ^ E * (S * 2 ^ G) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = _ := heq
  · refine ⟨?_, hy.trans_le hwide⟩
    calc
      x ≤ (2 : ℝ) ^ E * y := hxy
      _ < (2 : ℝ) ^ E * (S * 2 ^ G) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = _ := heq

/-- Population coefficients with a common nonnegative source scale inherit
the edit ratio. If both remain above `S`, one crossing places both in this
explicit common band. -/
theorem edit_population_threshold_band {s t u v J G : ℕ} {P S : ℝ}
    (hst : s ≤ t + J * G) (hts : t ≤ s + J * G)
    (huv : u ≤ v + J) (hvu : v ≤ u + J)
    (hP : 0 ≤ P) (hS : 0 < S)
    (hlowerLeft : S ≤ ((3 : ℝ) ^ u / 2 ^ s) * P)
    (hlowerRight : S ≤ ((3 : ℝ) ^ v / 2 ^ t) * P)
    (hsmall : ((3 : ℝ) ^ u / 2 ^ s) * P < S * 2 ^ G ∨
      ((3 : ℝ) ^ v / 2 ^ t) * P < S * 2 ^ G) :
    S ≤ ((3 : ℝ) ^ u / 2 ^ s) * P ∧
      ((3 : ℝ) ^ u / 2 ^ s) * P < S * 2 ^ (G + J * (G + 2)) ∧
      S ≤ ((3 : ℝ) ^ v / 2 ^ t) * P ∧
      ((3 : ℝ) ^ v / 2 ^ t) * P < S * 2 ^ (G + J * (G + 2)) := by
  obtain ⟨hleft, hright⟩ := edit_coefficient_ratios_real hst hts huv hvu
  have hleftP : ((3 : ℝ) ^ u / 2 ^ s) * P ≤
      (2 : ℝ) ^ (J * (G + 2)) * (((3 : ℝ) ^ v / 2 ^ t) * P) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hleft hP
  have hrightP : ((3 : ℝ) ^ v / 2 ^ t) * P ≤
      (2 : ℝ) ^ (J * (G + 2)) * (((3 : ℝ) ^ u / 2 ^ s) * P) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hright hP
  obtain ⟨hupperLeft, hupperRight⟩ := threshold_transfer hS hleftP hrightP hsmall
  exact ⟨hlowerLeft, hupperLeft, hlowerRight, hupperRight⟩

end CollatzConjecture.HV06PairedCut

/-! Component: PrefixLag -/

/-! # Prefix clock and odd-count lag of actual edit scripts

Only paid columns can introduce a difference. No reduced-script hypothesis
is needed: a paid equal substitution may contribute zero difference.
-/

namespace CollatzConjecture.HV06PairedCut

open ForwardWordScripts HV06ScriptColumns

/-- A free column has identical profiles on both sides. -/
def CoherentColumn (c : Column) : Prop :=
  c.paid = false → c.leftGap = c.rightGap

def prefixPaidCost (cols : List Column) (i : ℕ) : ℕ :=
  ((cols.take i).map Column.cost).sum

theorem coherent_column_lag_bounds (c : Column) (G : ℕ)
    (hc : CoherentColumn c) (hgap : c.leftClock ≤ G ∧ c.rightClock ≤ G) :
    c.leftClock ≤ c.rightClock + c.cost * G ∧
      c.rightClock ≤ c.leftClock + c.cost * G ∧
      c.leftOdds ≤ c.rightOdds + c.cost ∧ c.rightOdds ≤ c.leftOdds + c.cost := by
  cases hp : c.paid with
  | false =>
    have heq := hc hp
    simp [Column.leftClock, Column.rightClock, Column.leftOdds, Column.rightOdds,
      Column.leftWord, Column.rightWord, Column.cost, hp, heq]
  | true =>
    have hl : c.leftOdds ≤ 1 := by
      cases c.leftGap <;> simp [Column.leftOdds, Column.leftWord]
    have hr : c.rightOdds ≤ 1 := by
      cases c.rightGap <;> simp [Column.rightOdds, Column.rightWord]
    have hcost : c.cost = 1 := by simp [Column.cost, hp]
    rw [hcost]
    simp only [one_mul]
    omega

/-- Sum the actual per-column charges; the cost is the number of paid
columns in this list, including one-sided and trailing edits. -/
theorem coherent_list_lag_bounds (cols : List Column) (G : ℕ)
    (hcoh : ∀ c ∈ cols, CoherentColumn c)
    (hgap : ∀ c ∈ cols, c.leftClock ≤ G ∧ c.rightClock ≤ G) :
    (cols.map Column.leftClock).sum ≤ (cols.map Column.rightClock).sum +
        (cols.map Column.cost).sum * G ∧
      (cols.map Column.rightClock).sum ≤ (cols.map Column.leftClock).sum +
        (cols.map Column.cost).sum * G ∧
      (cols.map Column.leftOdds).sum ≤ (cols.map Column.rightOdds).sum +
        (cols.map Column.cost).sum ∧
      (cols.map Column.rightOdds).sum ≤ (cols.map Column.leftOdds).sum +
        (cols.map Column.cost).sum := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
    have hhead := coherent_column_lag_bounds c G (hcoh c (by simp)) (hgap c (by simp))
    have htail := ih (fun d hd => hcoh d (by simp [hd])) (fun d hd => hgap d (by simp [hd]))
    simp only [List.map_cons, List.sum_cons, add_mul]
    omega

private theorem sum_flatMap_eq_sum_map (cols : List Column) (f : Column → List ℕ) :
    (cols.flatMap f).sum = (cols.map (fun c => (f c).sum)).sum := by
  induction cols with
  | nil => rfl
  | cons c cols ih => simp [ih]

theorem coherent_prefix_lag_bounds (cols : List Column) (i G : ℕ)
    (hcoh : ∀ c ∈ cols, CoherentColumn c)
    (hgap : ∀ c ∈ cols.take i, c.leftClock ≤ G ∧ c.rightClock ≤ G) :
    leftClock cols i ≤ rightClock cols i + prefixPaidCost cols i * G ∧
      rightClock cols i ≤ leftClock cols i + prefixPaidCost cols i * G ∧
      leftOdds cols i ≤ rightOdds cols i + prefixPaidCost cols i ∧
      rightOdds cols i ≤ leftOdds cols i + prefixPaidCost cols i := by
  have hh := coherent_list_lag_bounds (cols.take i) G
    (fun c hc => hcoh c (List.mem_of_mem_take hc)) hgap
  simp only [leftClock, rightClock, leftOdds, rightOdds, leftPrefix, rightPrefix,
    prefixPaidCost, sum_flatMap_eq_sum_map, List.length_flatMap]
  convert hh using 1 <;> rfl

theorem prefixPaidCost_le_total (cols : List Column) (i : ℕ) :
    prefixPaidCost cols i ≤ (cols.map Column.cost).sum := by
  have hh : ((cols.take i).map Column.cost).sum + ((cols.drop i).map Column.cost).sum =
      (cols.map Column.cost).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  unfold prefixPaidCost
  omega

/-- Coherence follows from the actual script constructors, including paid
substitutions with equal symbols. -/
theorem columns_coherent {w v : List ℕ} (s : EditScript w v) :
    ∀ c ∈ columns s, CoherentColumn c := by
  induction s <;> simp_all [columns, CoherentColumn]

theorem prefixPaidCost_le_script_cost {w v : List ℕ} (s : EditScript w v) (i : ℕ) :
    prefixPaidCost (columns s) i ≤ s.cost := by
  simpa only [columns_cost] using prefixPaidCost_le_total (columns s) i

/-- Actual-script consumer: both clocks and both odd counts at the same
original alignment column have lag bounded by the full script's edit cost. -/
theorem script_prefix_lag_bounds {w v : List ℕ} (s : EditScript w v) (i G : ℕ)
    (hgap : ∀ c ∈ (columns s).take i, c.leftClock ≤ G ∧ c.rightClock ≤ G) :
    leftClock (columns s) i ≤ rightClock (columns s) i + s.cost * G ∧
      rightClock (columns s) i ≤ leftClock (columns s) i + s.cost * G ∧
      leftOdds (columns s) i ≤ rightOdds (columns s) i + s.cost ∧
      rightOdds (columns s) i ≤ leftOdds (columns s) i + s.cost := by
  have hprefix := coherent_prefix_lag_bounds (columns s) i G (columns_coherent s) hgap
  have hcost := prefixPaidCost_le_script_cost s i
  have hclockcost := Nat.mul_le_mul_right G hcost
  omega

end CollatzConjecture.HV06PairedCut

/-! Component: ColumnPaths -/

namespace CollatzConjecture.HV06PairedCut

open Function HV06GoodCut HV06ScriptColumns ForwardWordScripts

theorem right_clock_mono (c : List Column) : Monotone (rightClock c) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [rightClock_succ]
  omega

theorem left_prefix_positive {w v : List ℕ} (s : EditScript w v)
    (hpos : ∀ a ∈ w, 0 < a) (i : ℕ) :
    ∀ a ∈ leftPrefix (columns s) i, 0 < a := by
  rw [(prefix_is_word_take s i).1]
  exact fun a ha => hpos a (List.mem_of_mem_take ha)

theorem right_prefix_positive {w v : List ℕ} (s : EditScript w v)
    (hpos : ∀ a ∈ v, 0 < a) (i : ℕ) :
    ∀ a ∈ rightPrefix (columns s) i, 0 < a := by
  rw [(prefix_is_word_take s i).2]
  exact fun a ha => hpos a (List.mem_of_mem_take ha)

theorem left_prefix_affine {w v : List ℕ} {u z : ℕ} (s : EditScript w v)
    (hw : AffineWord w u z) (hpos : ∀ a ∈ w, 0 < a) (i : ℕ) :
    AffineWord (leftPrefix (columns s) i) u (shortcutStep^[leftClock (columns s) i] u) := by
  have hp := ForwardWordPhases.prefix_affineWord hw (leftOdds (columns s) i)
  rw [← (prefix_is_word_take s i).1, ← actual_left_state s hw hpos i] at hp
  exact hp

theorem right_prefix_affine {w v : List ℕ} {u z : ℕ} (s : EditScript w v)
    (hw : AffineWord v u z) (hpos : ∀ a ∈ v, 0 < a) (i : ℕ) :
    AffineWord (rightPrefix (columns s) i) u (shortcutStep^[rightClock (columns s) i] u) := by
  have hp := ForwardWordPhases.prefix_affineWord hw (rightOdds (columns s) i)
  rw [← (prefix_is_word_take s i).2, ← actual_right_state s hw hpos i] at hp
  exact hp

/-- Any optional positive actual next gap beginning before its source's
cut has the already derived gap bound. No cap on the remaining word is used. -/
theorem option_gap_cap {n z K Q B : ℕ} {p : List ℕ} (o : Option ℕ)
    (hB : 3 ≤ B) (hBQ : B ≤ Q)
    (hband : GlobalBand n (K + Q) ((B : ℝ) / 200))
    (hw : AffineWord (p ++ o.toList) n z)
    (hpos : ∀ a ∈ p ++ o.toList, 0 < a) (hpre : p.sum < K) :
    o.toList.sum ≤ B := by
  cases o with
  | none => simp
  | some a =>
    obtain ⟨x, hp, hgap⟩ := HV06GoodCut.affineWord_split hw
    have hppos : ∀ b ∈ p, 0 < b := fun b hb => hpos b (by simp [hb])
    have ha : 0 < a := hpos a (by simp)
    have hstate := InitialSiblingMerger.shortcut_of_affineWord hp hppos
    have hs : AffineWord [a] (shortcutStep^[p.sum] n) z := by
      rw [hstate]
      simpa using hgap
    simpa using actual_gap_le_of_globalBand hB hBQ hband hpre ha hs

theorem left_column_cap {w v : List ℕ} {n z K Q B i : ℕ}
    (s : EditScript w v) (hw : AffineWord w n z) (hpos : ∀ a ∈ w, 0 < a)
    (hB : 3 ≤ B) (hBQ : B ≤ Q)
    (hband : GlobalBand n (K + Q) ((B : ℝ) / 200))
    (hpre : leftClock (columns s) i < K) :
    (columnAt (columns s) i).leftClock ≤ B := by
  have hp := left_prefix_affine s hw hpos (i + 1)
  have hppos := left_prefix_positive s hpos (i + 1)
  rw [leftPrefix_succ] at hp hppos
  exact option_gap_cap _ hB hBQ hband hp hppos hpre

theorem right_column_cap {w v : List ℕ} {n z K Q B i : ℕ}
    (s : EditScript w v) (hw : AffineWord v n z) (hpos : ∀ a ∈ v, 0 < a)
    (hB : 3 ≤ B) (hBQ : B ≤ Q)
    (hband : GlobalBand n (K + Q) ((B : ℝ) / 200))
    (hpre : rightClock (columns s) i < K) :
    (columnAt (columns s) i).rightClock ≤ B := by
  have hp := right_prefix_affine s hw hpos (i + 1)
  have hppos := right_prefix_positive s hpos (i + 1)
  rw [rightPrefix_succ] at hp hppos
  exact option_gap_cap _ hB hBQ hband hp hppos hpre

theorem take_column_property (c : List Column) (i : ℕ) (P : Column → Prop)
    (h : ∀ j < i, P (columnAt c j)) : ∀ a ∈ c.take i, P a := by
  induction i generalizing c with
  | zero => simp
  | succ i ih =>
    cases c with
    | nil => simp
    | cons b c =>
      intro a ha
      simp only [List.take_succ_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · simpa [columnAt] using h 0 (by omega)
      · exact ih c (fun j hj => by simpa [columnAt] using h (j + 1) (by omega)) a ha

theorem left_clock_terminal {w v : List ℕ} (s : EditScript w v) :
    leftClock (columns s) (columns s).length = w.sum := by
  simp [leftClock, leftPrefix, columns_left_word]

theorem right_clock_terminal {w v : List ℕ} (s : EditScript w v) :
    rightClock (columns s) (columns s).length = v.sum := by
  simp [rightClock, rightPrefix, columns_right_word]

end CollatzConjecture.HV06PairedCut

/-! Component: SynchronizedCut -/

namespace CollatzConjecture.HV06PairedCut

open Function Finset HV06GoodCut HV06ScriptColumns ForwardWordScripts

/-- These are the actual sourcewise certificates constructed by the
accepted original-label good-event theorem. They contain no paired cut. -/
structure SourceCut (N u K Q B : ℕ) (S : ℝ) : Prop where
  positive : 0 < K
  below : (rawSlope u K : ℝ) * N < S
  before : ∀ t < K, S ≤ (rawSlope u t : ℝ) * N
  band : GlobalBand u (K + Q) ((B : ℝ) / 200)

/-- One literal common-column prefix, retaining the same edit budget,
actual affine paths, both source cuts and all quantitative consumers. -/
structure SynchronizedPrefix {w v : List ℕ} (s : EditScript w v)
    (N u u' B J T Q : ℕ) (S : ℝ) where
  leftStop : ℕ
  rightStop : ℕ
  leftCut : SourceCut N u leftStop Q B S
  rightCut : SourceCut N u' rightStop Q B S
  leftStop_le : leftStop ≤ T
  rightStop_le : rightStop ≤ T
  column : ℕ
  column_lt : column < (columns s).length
  before : ∀ j ≤ column,
    leftClock (columns s) j < leftStop ∧ rightClock (columns s) j < rightStop
  crosses : leftStop ≤ leftClock (columns s) (column + 1) ∨
    rightStop ≤ rightClock (columns s) (column + 1)
  near : leftStop - B ≤ leftClock (columns s) column ∨
    rightStop - B ≤ rightClock (columns s) column
  cutScript : EditScript (leftPrefix (columns s) column) (rightPrefix (columns s) column)
  prefix_cost : cutScript.cost ≤ J
  prefix_cost_le_full : cutScript.cost ≤ s.cost
  prefix_reduced : Reduced s → Reduced cutScript
  prefix_columns : columns cutScript = (columns s).take column
  full_cost : s.cost ≤ J
  gap_caps : ∀ j ≤ column,
    (columnAt (columns s) j).leftClock ≤ B ∧ (columnAt (columns s) j).rightClock ≤ B
  clock_lag : leftClock (columns s) column ≤ rightClock (columns s) column + J * B ∧
    rightClock (columns s) column ≤ leftClock (columns s) column + J * B
  odds_lag : leftOdds (columns s) column ≤ rightOdds (columns s) column + J ∧
    rightOdds (columns s) column ≤ leftOdds (columns s) column + J
  left_affine : AffineWord (leftPrefix (columns s) column) u
    (shortcutStep^[leftClock (columns s) column] u)
  right_affine : AffineWord (rightPrefix (columns s) column) u'
    (shortcutStep^[rightClock (columns s) column] u')
  left_positive : ∀ a ∈ leftPrefix (columns s) column, 0 < a
  right_positive : ∀ a ∈ rightPrefix (columns s) column, 0 < a
  left_population : S ≤ (rawSlope u (leftClock (columns s) column) : ℝ) * N ∧
    (rawSlope u (leftClock (columns s) column) : ℝ) * N < S * 2 ^ (B + J * (B + 2))
  right_population : S ≤ (rawSlope u' (rightClock (columns s) column) : ℝ) * N ∧
    (rawSlope u' (rightClock (columns s) column) : ℝ) * N < S * 2 ^ (B + J * (B + 2))
  left_high : 53 < shortcutStep^[leftClock (columns s) column] u
  right_high : 53 < shortcutStep^[rightClock (columns s) column] u'
  left_height : (shortcutStep^[leftClock (columns s) column] u : ℝ) <
    S * 2 ^ (B + J * (B + 2)) + (2 : ℝ) ^ B * ((T + Q : ℕ) + 1)
  right_height : (shortcutStep^[rightClock (columns s) column] u' : ℝ) <
    S * 2 ^ (B + J * (B + 2)) + (2 : ℝ) ^ B * ((T + Q : ℕ) + 1)

theorem population_near_cut {N u K p B Q : ℕ} {S : ℝ}
    (hc : SourceCut N u K Q B S) (hp : p < K) (hnear : K - B ≤ p) :
    (rawSlope u p : ℝ) * N < S * 2 ^ B := by
  have hq := prefix_population_le (u := u) hp.le
  have hqR : (rawSlope u p : ℝ) ≤ (2 : ℝ) ^ (K - p) * (rawSlope u K : ℝ) := by
    exact_mod_cast hq
  have hmul := mul_le_mul_of_nonneg_right hqR (show (0 : ℝ) ≤ N by positivity)
  have hpow : (2 : ℝ) ^ (K - p) ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnonneg : 0 ≤ (rawSlope u K : ℝ) * N :=
    mul_nonneg (by exact_mod_cast (rawSlope_pos u K).le) (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ (K - p) * ((rawSlope u K : ℝ) * N) := by nlinarith [hmul]
    _ ≤ (2 : ℝ) ^ B * ((rawSlope u K : ℝ) * N) :=
      mul_le_mul_of_nonneg_right hpow hnonneg
    _ < (2 : ℝ) ^ B * S := mul_lt_mul_of_pos_left hc.below (by positivity)
    _ = S * 2 ^ B := by ring

/-- Synchronize the two actual source cuts by the first crossing of the
given full ordinary script. All earlier/crossing gap caps are derived. -/
theorem synchronize_script {w v : List ℕ} {N u u' B J T Q K K' κ : ℕ} {S : ℝ}
    (s : EditScript w v) (hs : s.cost ≤ J)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a)
    (huN : u ≤ N) (hu'N : u' ≤ N)
    (hcore : N < κ * u) (hcore' : N < κ * u') (hκ : 0 < κ)
    (hroot : (53 : ℝ) * κ < S) (hS : 0 < S)
    (hB : 3 ≤ B) (hBQ : B ≤ Q)
    (hc : SourceCut N u K Q B S) (hc' : SourceCut N u' K' Q B S)
    (hKT : K ≤ T) (hK'T : K' ≤ T) :
    Nonempty (SynchronizedPrefix s N u u' B J T Q S) := by
  have hKW : K ≤ w.sum := cut_le_terminal hcore hκ (by norm_num)
    (InitialSiblingMerger.shortcut_of_affineWord hw hwp) hroot hc.before
  have hterminal : K ≤ leftClock (columns s) (columns s).length ∨
      K' ≤ rightClock (columns s) (columns s).length := by
    exact Or.inl (by simpa only [left_clock_terminal] using hKW)
  obtain ⟨i, him, hbefore, hcross⟩ := exists_first_either_crossing
    (leftClock (columns s)) (rightClock (columns s)) hc.positive hc'.positive
    (by simp [leftClock, leftPrefix]) (by simp [rightClock, rightPrefix]) hterminal
  have hpre := hbefore i le_rfl
  have hcaps : ∀ j ≤ i,
      (columnAt (columns s) j).leftClock ≤ B ∧ (columnAt (columns s) j).rightClock ≤ B := by
    intro j hj
    exact ⟨left_column_cap s hw hwp hB hBQ hc.band (hbefore j hj).1,
      right_column_cap s hv hvp hB hBQ hc'.band (hbefore j hj).2⟩
  have hthis := hcaps i le_rfl
  have hnear := either_near_crossing_of_step_bounds
    (leftClock (columns s)) (rightClock (columns s)) (G := B) hcross
    (by rw [leftClock_succ]; omega) (by rw [rightClock_succ]; omega)
  have hgap : ∀ c ∈ (columns s).take i, c.leftClock ≤ B ∧ c.rightClock ≤ B := by
    exact take_column_property _ i _ (fun j hj => hcaps j (by omega))
  obtain ⟨hl, hr, hjo, hjor⟩ := script_prefix_lag_bounds s i B hgap
  have hlagcost := Nat.mul_le_mul_right B hs
  have hlJ : leftClock (columns s) i ≤ rightClock (columns s) i + J * B := by omega
  have hrJ : rightClock (columns s) i ≤ leftClock (columns s) i + J * B := by omega
  have hjoJ : leftOdds (columns s) i ≤ rightOdds (columns s) i + J := by omega
  have hjorJ : rightOdds (columns s) i ≤ leftOdds (columns s) i + J := by omega
  have hsmall : (rawSlope u (leftClock (columns s) i) : ℝ) * N < S * 2 ^ B ∨
      (rawSlope u' (rightClock (columns s) i) : ℝ) * N < S * 2 ^ B := by
    rcases hnear with hlnear | hrnear
    · exact Or.inl (population_near_cut hc hpre.1 hlnear)
    · exact Or.inr (population_near_cut hc' hpre.2 hrnear)
  have hcountL := actual_left_odd_count s hw hwp i
  have hcountR := actual_right_odd_count s hv hvp i
  have hslopeL : (rawSlope u (leftClock (columns s) i) : ℝ) =
      (3 : ℝ) ^ leftOdds (columns s) i / 2 ^ leftClock (columns s) i := by
    rw [rawSlope_eq, hcountL]
    push_cast
    rfl
  have hslopeR : (rawSlope u' (rightClock (columns s) i) : ℝ) =
      (3 : ℝ) ^ rightOdds (columns s) i / 2 ^ rightClock (columns s) i := by
    rw [rawSlope_eq, hcountR]
    push_cast
    rfl
  have hpop := edit_population_threshold_band hlJ hrJ hjoJ hjorJ
    (show (0 : ℝ) ≤ N by positivity) hS
    (by rw [← hslopeL]; exact hc.before _ hpre.1)
    (by rw [← hslopeR]; exact hc'.before _ hpre.2)
    (by rw [← hslopeL, ← hslopeR]; exact hsmall)
  rw [← hslopeL, ← hslopeR] at hpop
  obtain ⟨hpL, hpLhi, hpR, hpRhi⟩ := hpop
  obtain ⟨t, ht, htred, htcols⟩ := prefix_script s i
  have hheightL := height_upper_of_global_band hc.band huN (t := leftClock (columns s) i) (by omega)
  have hheightR := height_upper_of_global_band hc'.band hu'N (t := rightClock (columns s) i) (by omega)
  have hKQR : ((K + Q : ℕ) : ℝ) ≤ (T + Q : ℕ) := by exact_mod_cast (show K + Q ≤ T + Q by omega)
  have hK'QR : ((K' + Q : ℕ) : ℝ) ≤ (T + Q : ℕ) := by exact_mod_cast (show K' + Q ≤ T + Q by omega)
  have hpowpos : (0 : ℝ) < 2 ^ B := by positivity
  refine ⟨{
    leftStop := K, rightStop := K', leftCut := hc, rightCut := hc',
    leftStop_le := hKT, rightStop_le := hK'T,
    column := i, column_lt := him, before := hbefore, crosses := hcross, near := hnear,
    cutScript := t, prefix_cost := ht.trans hs, prefix_cost_le_full := ht,
    prefix_reduced := htred, prefix_columns := htcols, full_cost := hs,
    gap_caps := hcaps, clock_lag := ⟨hlJ, hrJ⟩, odds_lag := ⟨hjoJ, hjorJ⟩,
    left_affine := left_prefix_affine s hw hwp i,
    right_affine := right_prefix_affine s hv hvp i,
    left_positive := left_prefix_positive s hwp i,
    right_positive := right_prefix_positive s hvp i,
    left_population := ⟨hpL, hpLhi⟩, right_population := ⟨hpR, hpRhi⟩,
    left_high := precut_state_gt hcore hκ hroot hpL,
    right_high := precut_state_gt hcore' hκ hroot hpR,
    left_height := by nlinarith [hheightL, hpLhi, hKQR, hpowpos],
    right_height := by nlinarith [hheightR, hpRhi, hK'QR, hpowpos]
  }⟩

end CollatzConjecture.HV06PairedCut

/-! Component: PrefixConsumers -/

/-! # Actual consumers of the synchronized paired prefix

These consequences retain the literal prefix and its two original source
cuts. Contiguous-word budgets are derived from decompositions of the actual
retained words; no additional affine envelope or capacity hypothesis is used.
-/

namespace CollatzConjecture.HV06PairedCut

open Function HV06GoodCut HV06ScriptColumns ForwardWordScripts

/-- Every literal contiguous subword of an actual word contained before
the source cut inherits one common rational affine budget. -/
theorem SourceCut.contiguous_word_budget
    {N u K Q B T : ℕ} {S : ℝ} (hc : SourceCut N u K Q B S) (hKT : K ≤ T)
    {full p m q : List ℕ} {y : ℕ}
    (hw : AffineWord full u y) (hpos : ∀ a ∈ full, 0 < a)
    (hclock : full.sum ≤ K) (hdec : full = p ++ m ++ q) :
    0 < (3 : ℚ) ^ m.length / 2 ^ m.sum ∧
      (3 : ℚ) ^ m.length / 2 ^ m.sum ≤
        (2 : ℚ) ^ B * (((T + Q : ℕ) : ℚ) + 1) ∧
      0 ≤ (wordNumerator m : ℚ) / 2 ^ m.sum ∧
      (wordNumerator m : ℚ) / 2 ^ m.sum ≤
        (2 : ℚ) ^ B * (((T + Q : ℕ) : ℚ) + 1) := by
  have hp : ∀ a ∈ p, 0 < a := by
    intro a ha
    apply hpos a
    rw [hdec]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ha)))
  have hm : ∀ a ∈ m, 0 < a := by
    intro a ha
    apply hpos a
    rw [hdec]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ha)))
  have hfull : AffineWord (p ++ (m ++ q)) u y := by
    simpa only [hdec, List.append_assoc] using hw
  obtain ⟨x, hprefix, htail⟩ := HV06GoodCut.affineWord_split hfull
  obtain ⟨z, hmiddle, _⟩ := HV06GoodCut.affineWord_split htail
  have hstate := InitialSiblingMerger.shortcut_of_affineWord hprefix hp
  rw [← hstate] at hmiddle
  have hlength : p.sum + m.sum ≤ K + Q := by
    rw [hdec, List.sum_append, List.sum_append] at hclock
    omega
  obtain ⟨hslope, hoffset⟩ := actual_word_affine_budget hc.band hmiddle hm hlength
  have hKTQ : ((K + Q : ℕ) : ℚ) + 1 ≤ ((T + Q : ℕ) : ℚ) + 1 := by
    have hh : ((K + Q : ℕ) : ℚ) ≤ ((T + Q : ℕ) : ℚ) := by
      exact_mod_cast (show K + Q ≤ T + Q by omega)
    linarith only [hh]
  have hfactor : (1 : ℚ) ≤ ((T + Q : ℕ) : ℚ) + 1 := by
    have hh := Nat.cast_nonneg (α := ℚ) (T + Q)
    linarith only [hh]
  have hcommon : (2 : ℚ) ^ B ≤ (2 : ℚ) ^ B * (((T + Q : ℕ) : ℚ) + 1) := by
    have hh := mul_le_mul_of_nonneg_left hfactor (show (0 : ℚ) ≤ 2 ^ B by positivity)
    simpa only [mul_one] using hh
  exact ⟨by positivity, hslope.trans hcommon, by positivity,
    hoffset.trans (mul_le_mul_of_nonneg_left hKTQ (by positivity))⟩

variable {w v : List ℕ} {s : EditScript w v}
  {N u u' B J T Q : ℕ} {S : ℝ}

/-- Both clocks of the same retained column prefix lie below the original
source horizon. -/
theorem SynchronizedPrefix.clock_caps
    (c : SynchronizedPrefix s N u u' B J T Q S) :
    leftClock (columns s) c.column ≤ T ∧ rightClock (columns s) c.column ≤ T := by
  have hh := c.before c.column le_rfl
  exact ⟨hh.1.le.trans c.leftStop_le, hh.2.le.trans c.rightStop_le⟩

/-- Restrict the two source bands to the actual paired cut clocks. -/
theorem SynchronizedPrefix.cut_bands
    (c : SynchronizedPrefix s N u u' B J T Q S) :
    GlobalBand u (leftClock (columns s) c.column) ((B : ℝ) / 200) ∧
      GlobalBand u' (rightClock (columns s) c.column) ((B : ℝ) / 200) := by
  have hpre := c.before c.column le_rfl
  constructor
  · intro a b hab hb
    exact c.leftCut.band a b hab (by omega)
  · intro a b hab hb
    exact c.rightCut.band a b hab (by omega)

/-- Every literal gap retained on either side has the cap derived from
the actual crossing columns. No separate cap hypothesis is supplied. -/
theorem SynchronizedPrefix.retained_gap_caps
    (c : SynchronizedPrefix s N u u' B J T Q S) :
    (∀ a ∈ leftPrefix (columns s) c.column, a ≤ B) ∧
      (∀ a ∈ rightPrefix (columns s) c.column, a ≤ B) := by
  have hcols : ∀ x ∈ (columns s).take c.column,
      x.leftClock ≤ B ∧ x.rightClock ≤ B :=
    take_column_property _ _ _ (fun j hj => c.gap_caps j hj.le)
  constructor
  · intro a ha
    change a ∈ ((columns s).take c.column).flatMap Column.leftWord at ha
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
    exact (List.le_sum_of_mem ha).trans (hcols x hx).1
  · intro a ha
    change a ∈ ((columns s).take c.column).flatMap Column.rightWord at ha
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
    exact (List.le_sum_of_mem ha).trans (hcols x hx).2

/-- The concatenation used by the ordinary-script exclusion has the same
derived gap cap on all of its entries. -/
theorem SynchronizedPrefix.concatenated_gap_cap
    (c : SynchronizedPrefix s N u u' B J T Q S) :
    ∀ a ∈ leftPrefix (columns s) c.column ++ rightPrefix (columns s) c.column, a ≤ B := by
  intro a ha
  rcases List.mem_append.mp ha with hl | hr
  · exact c.retained_gap_caps.1 a hl
  · exact c.retained_gap_caps.2 a hr

/-- No subword certificate is supplied: a literal decomposition of the
retained left prefix derives its actual common affine budget. -/
theorem SynchronizedPrefix.left_contiguous_word_budget
    (c : SynchronizedPrefix s N u u' B J T Q S) {p m q : List ℕ}
    (hdec : leftPrefix (columns s) c.column = p ++ m ++ q) :
    0 < (3 : ℚ) ^ m.length / 2 ^ m.sum ∧
      (3 : ℚ) ^ m.length / 2 ^ m.sum ≤
        (2 : ℚ) ^ B * (((T + Q : ℕ) : ℚ) + 1) ∧
      0 ≤ (wordNumerator m : ℚ) / 2 ^ m.sum ∧
      (wordNumerator m : ℚ) / 2 ^ m.sum ≤
        (2 : ℚ) ^ B * (((T + Q : ℕ) : ℚ) + 1) := by
  apply c.leftCut.contiguous_word_budget c.leftStop_le c.left_affine c.left_positive _ hdec
  change leftClock (columns s) c.column ≤ c.leftStop
  exact (c.before c.column le_rfl).1.le

/-- The right prefix has exactly the same budget, with its own original
source cut and actual affine path. -/
theorem SynchronizedPrefix.right_contiguous_word_budget
    (c : SynchronizedPrefix s N u u' B J T Q S) {p m q : List ℕ}
    (hdec : rightPrefix (columns s) c.column = p ++ m ++ q) :
    0 < (3 : ℚ) ^ m.length / 2 ^ m.sum ∧
      (3 : ℚ) ^ m.length / 2 ^ m.sum ≤
        (2 : ℚ) ^ B * (((T + Q : ℕ) : ℚ) + 1) ∧
      0 ≤ (wordNumerator m : ℚ) / 2 ^ m.sum ∧
      (wordNumerator m : ℚ) / 2 ^ m.sum ≤
        (2 : ℚ) ^ B * (((T + Q : ℕ) : ℚ) + 1) := by
  apply c.rightCut.contiguous_word_budget c.rightStop_le c.right_affine c.right_positive _ hdec
  change rightClock (columns s) c.column ≤ c.rightStop
  exact (c.before c.column le_rfl).2.le

/-- The same explicit natural terminal cap works for both retained
entrances. In fact both integer states lie strictly below this ceiling. -/
theorem SynchronizedPrefix.terminal_cap
    (c : SynchronizedPrefix s N u u' B J T Q S) :
    shortcutStep^[leftClock (columns s) c.column] u <
      ⌈S * 2 ^ (B + J * (B + 2)) + (2 : ℝ) ^ B * (((T + Q : ℕ) : ℝ) + 1)⌉₊ ∧
      shortcutStep^[rightClock (columns s) c.column] u' <
        ⌈S * 2 ^ (B + J * (B + 2)) + (2 : ℝ) ^ B * (((T + Q : ℕ) : ℝ) + 1)⌉₊ :=
  ⟨Nat.lt_ceil.mpr c.left_height, Nat.lt_ceil.mpr c.right_height⟩

end CollatzConjecture.HV06PairedCut

/-! Component: PrefixTransfer -/

/-! # Band-entrance slack at every retained alignment prefix

Every earlier column prefix inherits its actual gap caps from the same
synchronized full script. The resulting lag and coefficient bounds use the
same total edit budget `J`; no new gap-cap or paired-cut premise is supplied.
-/

namespace CollatzConjecture.HV06PairedCut

open HV06GoodCut HV06ScriptColumns ForwardWordScripts

variable {w v : List ℕ} {s : EditScript w v}
  {N u u' B J T Q : ℕ} {S : ℝ}

/-- The clock and odd-input lag bounds hold at every column at or before
the selected common paired cut. -/
theorem SynchronizedPrefix.all_prefix_lags
    (c : SynchronizedPrefix s N u u' B J T Q S) {i : ℕ} (hi : i ≤ c.column) :
    leftClock (columns s) i ≤ rightClock (columns s) i + J * B ∧
      rightClock (columns s) i ≤ leftClock (columns s) i + J * B ∧
      leftOdds (columns s) i ≤ rightOdds (columns s) i + J ∧
      rightOdds (columns s) i ≤ leftOdds (columns s) i + J := by
  have hgap : ∀ a ∈ (columns s).take i,
      a.leftClock ≤ B ∧ a.rightClock ≤ B :=
    take_column_property _ _ _ (fun j hj => c.gap_caps j (hj.le.trans hi))
  obtain ⟨hl, hr, ho, hor⟩ := script_prefix_lag_bounds s i B hgap
  have hcost := c.full_cost
  have hclockcost := Nat.mul_le_mul_right B hcost
  omega

/-- Literal coefficient ratios at every retained prefix have the same
edit-controlled factor as the final selected prefix. -/
theorem SynchronizedPrefix.all_prefix_coefficient_ratios
    (c : SynchronizedPrefix s N u u' B J T Q S) {i : ℕ} (hi : i ≤ c.column) :
    (3 : ℚ) ^ leftOdds (columns s) i / 2 ^ leftClock (columns s) i ≤
        (2 : ℚ) ^ (J * (B + 2)) *
          ((3 : ℚ) ^ rightOdds (columns s) i / 2 ^ rightClock (columns s) i) ∧
      (3 : ℚ) ^ rightOdds (columns s) i / 2 ^ rightClock (columns s) i ≤
        (2 : ℚ) ^ (J * (B + 2)) *
          ((3 : ℚ) ^ leftOdds (columns s) i / 2 ^ leftClock (columns s) i) := by
  obtain ⟨hl, hr, ho, hor⟩ := c.all_prefix_lags hi
  simpa only [coefficient] using edit_coefficient_ratios hl hr ho hor

/-- The literal column counts are the actual shortcut odd-input counts of
the full positive words. Thus the same slack compares actual population
coefficients at every retained alignment prefix. -/
theorem SynchronizedPrefix.all_prefix_actual_slope_ratios
    (c : SynchronizedPrefix s N u u' B J T Q S)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a)
    {i : ℕ} (hi : i ≤ c.column) :
    (rawSlope u (leftClock (columns s) i) : ℝ) ≤
        (2 : ℝ) ^ (J * (B + 2)) * (rawSlope u' (rightClock (columns s) i) : ℝ) ∧
      (rawSlope u' (rightClock (columns s) i) : ℝ) ≤
        (2 : ℝ) ^ (J * (B + 2)) * (rawSlope u (leftClock (columns s) i) : ℝ) := by
  obtain ⟨hl, hr, ho, hor⟩ := c.all_prefix_lags hi
  have hratios := edit_coefficient_ratios_real hl hr ho hor
  have hcountL := actual_left_odd_count s hw hwp i
  have hcountR := actual_right_odd_count s hv hvp i
  have hslopeL : (rawSlope u (leftClock (columns s) i) : ℝ) =
      (3 : ℝ) ^ leftOdds (columns s) i / 2 ^ leftClock (columns s) i := by
    rw [rawSlope_eq, hcountL]
    push_cast
    rfl
  have hslopeR : (rawSlope u' (rightClock (columns s) i) : ℝ) =
      (3 : ℝ) ^ rightOdds (columns s) i / 2 ^ rightClock (columns s) i := by
    rw [rawSlope_eq, hcountR]
    push_cast
    rfl
  rw [← hslopeL, ← hslopeR] at hratios
  exact hratios

end CollatzConjecture.HV06PairedCut

/-! Component: PopulationClock -/

/-! # Population bounds force long actual paired-prefix clocks -/

namespace CollatzConjecture.HV06PairedCut

open HV06GoodCut HV06ScriptColumns ForwardWordScripts

/-- Each shortcut step costs at most a factor two in the coefficient.
Consequently an upper population bound supplies a lower clock bound. -/
theorem population_lt_clock_power {u N t E : ℕ} {S : ℝ}
    (hupper : (rawSlope u t : ℝ) * N < S * 2 ^ E) :
    (N : ℝ) < S * 2 ^ (t + E) := by
  have hstart : rawSlope u 0 = 1 := rfl
  have hunitQ : (1 : ℚ) ≤ 2 ^ t * rawSlope u t := by
    simpa only [hstart, Nat.sub_zero] using
      (prefix_population_le (u := u) (p := 0) (K := t) (Nat.zero_le t))
  have hunit : (1 : ℝ) ≤ 2 ^ t * (rawSlope u t : ℝ) := by exact_mod_cast hunitQ
  have hscaled := mul_le_mul_of_nonneg_right hunit (show (0 : ℝ) ≤ N by positivity)
  have hupper' := mul_lt_mul_of_pos_left hupper (by positivity : (0 : ℝ) < 2 ^ t)
  calc
    (N : ℝ) ≤ 2 ^ t * ((rawSlope u t : ℝ) * N) := by nlinarith only [hscaled]
    _ < 2 ^ t * (S * 2 ^ E) := hupper'
    _ = S * 2 ^ (t + E) := by rw [pow_add]; ring

/-- Both rails of the synchronized prefix retain this lower clock
restriction; no positivity or extra population premise is supplied. -/
theorem SynchronizedPrefix.population_clock_bounds
    {w v : List ℕ} {s : EditScript w v} {N u u' B J T Q : ℕ} {S : ℝ}
    (cp : SynchronizedPrefix s N u u' B J T Q S) :
    (N : ℝ) < S * 2 ^ (leftClock (columns s) cp.column + B + J * (B + 2)) ∧
      (N : ℝ) < S * 2 ^ (rightClock (columns s) cp.column + B + J * (B + 2)) := by
  constructor
  · simpa only [Nat.add_assoc] using population_lt_clock_power cp.left_population.2
  · simpa only [Nat.add_assoc] using population_lt_clock_power cp.right_population.2

/-- At the selected dyadic population threshold, the coefficient bound
becomes an actual integer lower bound for both paired-prefix clocks. -/
theorem SynchronizedPrefix.clock_lower_of_dyadic_population
    {w v : List ℕ} {s : EditScript w v} {N u u' B J T Q L H : ℕ} {S : ℝ}
    (cp : SynchronizedPrefix s N u u' B J T Q S)
    (hN : (2 : ℕ) ^ (L - 1) ≤ N) (hS : S = (2 : ℝ) ^ (H + 2)) :
    L - 1 < leftClock (columns s) cp.column + H + 2 + B + J * (B + 2) ∧
      L - 1 < rightClock (columns s) cp.column + H + 2 + B + J * (B + 2) := by
  have hlower : (2 : ℝ) ^ (L - 1) ≤ (N : ℝ) := by exact_mod_cast hN
  have hclock (t : ℕ) (hpop : (N : ℝ) < S * 2 ^ (t + B + J * (B + 2))) :
      L - 1 < t + H + 2 + B + J * (B + 2) := by
    have hpow : (2 : ℝ) ^ (L - 1) < 2 ^ ((H + 2) + (t + B + J * (B + 2))) := by
      calc
        _ ≤ (N : ℝ) := hlower
        _ < S * 2 ^ (t + B + J * (B + 2)) := hpop
        _ = _ := by rw [hS, ← pow_add]
    have hpowNat : (2 : ℕ) ^ (L - 1) < 2 ^ ((H + 2) + (t + B + J * (B + 2))) := by
      exact_mod_cast hpow
    have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpowNat
    omega
  exact ⟨hclock _ cp.population_clock_bounds.1, hclock _ cp.population_clock_bounds.2⟩

end CollatzConjecture.HV06PairedCut

/-! Component: NumericCutBounds -/

namespace CollatzConjecture.HV06PairedCut

open Function HV06GoodCut HV06ScriptColumns ForwardWordScripts

/-- The already selected numerical budget also controls the entire
source-band offset horizon by the population cutoff. -/
theorem numeric_offset_horizon {ell L N : ℕ} (h : NumericBudget ell L N) :
    numericT ell L + (numericH ell - numericB ell - 1) + 1 ≤ numericS ell := by
  have hres := h.2.2.2.2.2.1
  have hpow : numericH ell ≤ 2 ^ numericH ell := Nat.lt_two_pow_self.le
  omega

/-- An integer power of two bounds both actual retained terminals. This
is the terminal M budget used by the finite global witness estimate. -/
theorem SynchronizedPrefix.numeric_terminal_bounds
    {w v : List ℕ} {s : EditScript w v} {N u u' ell L J : ℕ}
    (c : SynchronizedPrefix s N u u' (numericB ell) J (numericT ell L)
      (numericH ell - numericB ell - 1) (numericS ell : ℝ))
    (h : NumericBudget ell L N) :
    shortcutStep^[leftClock (columns s) c.column] u <
        2 ^ (numericH ell + 3 + numericB ell + J * (numericB ell + 2)) ∧
      shortcutStep^[rightClock (columns s) c.column] u' <
        2 ^ (numericH ell + 3 + numericB ell + J * (numericB ell + 2)) := by
  let E := numericB ell + J * (numericB ell + 2)
  have hE : numericB ell ≤ E := by dsimp [E]; omega
  have hpow : (2 : ℝ) ^ numericB ell ≤ 2 ^ E :=
    pow_le_pow_right₀ (by norm_num) hE
  have hS : (0 : ℝ) ≤ numericS ell := by positivity
  have hhor : ((numericT ell L + (numericH ell - numericB ell - 1) : ℕ) : ℝ) + 1 ≤
      numericS ell := by exact_mod_cast numeric_offset_horizon h
  have hoff : (2 : ℝ) ^ numericB ell *
      (((numericT ell L + (numericH ell - numericB ell - 1) : ℕ) : ℝ) + 1) ≤
      (numericS ell : ℝ) * 2 ^ E := by
    calc
      _ ≤ (2 : ℝ) ^ numericB ell * numericS ell :=
        mul_le_mul_of_nonneg_left hhor (by positivity)
      _ ≤ (2 : ℝ) ^ E * numericS ell := mul_le_mul_of_nonneg_right hpow hS
      _ = _ := by ring
  have hbound : (numericS ell : ℝ) * 2 ^ E + (numericS ell : ℝ) * 2 ^ E =
      (2 : ℝ) ^ (numericH ell + 3 + numericB ell + J * (numericB ell + 2)) := by
    dsimp [E]
    unfold numericS
    push_cast
    simp only [pow_add]
    ring
  constructor
  · have hc := c.left_height
    have ht : (shortcutStep^[leftClock (columns s) c.column] u : ℝ) <
        (2 : ℝ) ^ (numericH ell + 3 + numericB ell + J * (numericB ell + 2)) := by
      rw [← hbound]
      change (shortcutStep^[leftClock (columns s) c.column] u : ℝ) <
        (numericS ell : ℝ) * 2 ^ E + (numericS ell : ℝ) * 2 ^ E
      change (shortcutStep^[leftClock (columns s) c.column] u : ℝ) <
        (numericS ell : ℝ) * 2 ^ E + _ at hc
      exact hc.trans_le (add_le_add le_rfl hoff)
    exact_mod_cast ht
  · have hc := c.right_height
    have ht : (shortcutStep^[rightClock (columns s) c.column] u' : ℝ) <
        (2 : ℝ) ^ (numericH ell + 3 + numericB ell + J * (numericB ell + 2)) := by
      rw [← hbound]
      change (shortcutStep^[rightClock (columns s) c.column] u' : ℝ) <
        (numericS ell : ℝ) * 2 ^ E + (numericS ell : ℝ) * 2 ^ E
      change (shortcutStep^[rightClock (columns s) c.column] u' : ℝ) <
        (numericS ell : ℝ) * 2 ^ E + _ at hc
      exact hc.trans_le (add_le_add le_rfl hoff)
    exact_mod_cast ht

end CollatzConjecture.HV06PairedCut

/-! Component: TerminalOdd -/

namespace CollatzConjecture.HV06PairedCut

open Function HV06GoodCut HV06ScriptColumns ForwardWordScripts

/-- Literal common-column endpoints of positive words to the two odd
roots are odd. The retained suffix certifies parity even when the prefix
is empty; no unrelated first-hit dependency is needed for this consumer. -/
theorem SynchronizedPrefix.terminal_odd {w v : List ℕ} {s : EditScript w v}
    {N u u' B J T Q : ℕ} {S : ℝ}
    (cp : SynchronizedPrefix s N u u' B J T Q S)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a) :
    Odd (shortcutStep^[leftClock (columns s) cp.column] u) ∧
      Odd (shortcutStep^[rightClock (columns s) cp.column] u') := by
  have hstart {W : List ℕ} {x y : ℕ} (h : AffineWord W x y)
      (hpositive : ∀ a ∈ W, 0 < a) (hodd : Odd y) : Odd x := by
    cases h with
    | nil => exact hodd
    | @cons a W x z y hstep htail =>
      have ha : 0 < a := hpositive a (by simp)
      have htwo : 2 ∣ 2 ^ a * z :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') z
      rw [hstep, Nat.dvd_iff_mod_eq_zero] at htwo
      rw [Nat.odd_iff]
      omega
  constructor
  · rw [actual_left_state s hw hwp cp.column]
    exact hstart (ForwardWordPhases.suffix_affineWord hw (leftOdds (columns s) cp.column))
      (fun a ha => hwp a (List.mem_of_mem_drop ha)) (by decide : Odd (13 : ℕ))
  · rw [actual_right_state s hv hvp cp.column]
    exact hstart (ForwardWordPhases.suffix_affineWord hv (rightOdds (columns s) cp.column))
      (fun a ha => hvp a (List.mem_of_mem_drop ha)) (by decide : Odd (53 : ℕ))

end CollatzConjecture.HV06PairedCut

/-! Component: PhysicalPairedCuts -/

/-! # Original physical labels supply an actual synchronized script prefix

Both sourcewise cuts are constructed from the original-label good event.
The full optimal edit script is chosen before taking its literal common-column
prefix. No bound on initial dyadic multiplicity or paired prefix is assumed.
-/

namespace CollatzConjecture.HV06PairedCut

open Function Filter Finset HV06GoodCut HV06ScriptColumns ForwardWordScripts

theorem physical_good_pair_synchronized
    {N T H B L κ x y u u' e f J : ℕ} {w v : List ℕ} {S : ℝ}
    (hx : x ∈ Icc 1 N) (hy : y ∈ Icc 1 N)
    (hxgood : x ∉ badPhysical N (Nat.log2 N) T H B κ)
    (hygood : y ∉ badPhysical N (Nat.log2 N) T H B κ)
    (hxrep : x = 2 ^ e * u) (hyrep : y = 2 ^ f * u')
    (hu : 0 < u) (hu' : 0 < u') (hκ : 0 < κ)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a)
    (hdist : ZeroCreditCounterexample.editDistance w v ≤ J)
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hB : 3 ≤ B) (hH : 2 * B + 2 ≤ H)
    (hS1 : 1 ≤ S) (hSN : S ≤ N) (hS : (2 : ℝ) ^ H + T + 1 ≤ S)
    (hroot : (53 : ℝ) * κ < S) :
    e ≤ Nat.log2 N ∧ f ≤ Nat.log2 N ∧
      ∃ s : EditScript w v, Reduced s ∧
        s.cost = ZeroCreditCounterexample.editDistance w v ∧
        Nonempty (SynchronizedPrefix s N u u' B J T (H - B - 1) S) := by
  have he := AdaptiveRestartParity.dyadic_exponent_bound hu (mem_Icc.mp hx).2 hxrep
  have hf := AdaptiveRestartParity.dyadic_exponent_bound hu' (mem_Icc.mp hy).2 hyrep
  obtain ⟨huN, _, _⟩ := good_core_of_not_badPhysical hx hxgood hxrep hu he hκ
  obtain ⟨hu'N, _, _⟩ := good_core_of_not_badPhysical hy hygood hyrep hu' hf hκ
  obtain ⟨hcore, K, hK, hKT, _, hbelow, hbefore, hband⟩ :=
    physical_source_good_cut hx hxgood hxrep hu he hκ hN hT hH hS1 hSN hS
  obtain ⟨hcore', K', hK', hK'T, _, hbelow', hbefore', hband'⟩ :=
    physical_source_good_cut hy hygood hyrep hu' hf hκ hN hT hH hS1 hSN hS
  have hc : SourceCut N u K (H - B - 1) B S :=
    ⟨hK, hbelow, hbefore, hband⟩
  have hc' : SourceCut N u' K' (H - B - 1) B S :=
    ⟨hK', hbelow', hbefore', hband'⟩
  obtain ⟨s, hred, hcost⟩ := exists_reduced_optimal w v
  refine ⟨he, hf, s, hred, hcost, ?_⟩
  exact synchronize_script s (hcost.le.trans hdist) hw hv hwp hvp huN hu'N
    hcore hcore' hκ hroot (lt_of_lt_of_le zero_lt_one hS1) hB (by omega)
    hc hc' hKT hK'T

/-- At every sufficiently large actual population, every pair of good
original labels and all its positive dyadic representations admit the
synchronized prefix at the internally selected numerical parameters.
No `NumericBudget` or exponent-cap premise is exposed to a caller. -/
theorem eventually_selected_physical_paired_cuts :
    ∀ᶠ N : ℕ in atTop, ∀ x y u u' e f J : ℕ, ∀ w v : List ℕ,
      x ∈ Icc 1 N → y ∈ Icc 1 N →
      x ∉ selectedBadSources N → y ∉ selectedBadSources N →
      x = 2 ^ e * u → y = 2 ^ f * u' → 0 < u → 0 < u' →
      AffineWord w u 13 → AffineWord v u' 53 →
      (∀ a ∈ w, 0 < a) → (∀ a ∈ v, 0 < a) →
      ZeroCreditCounterexample.editDistance w v ≤ J →
      e ≤ Nat.log2 N ∧ f ≤ Nat.log2 N ∧
        ∃ s : EditScript w v, Reduced s ∧
          s.cost = ZeroCreditCounterexample.editDistance w v ∧
          Nonempty (SynchronizedPrefix s N u u' (numericB (errorIndex N)) J
            (numericT (errorIndex N) (populationLog N))
            (numericH (errorIndex N) - numericB (errorIndex N) - 1)
            (numericS (errorIndex N) : ℝ)) := by
  filter_upwards [eventually_selected_numeric_budgets, eventually_ge_atTop 1]
    with N hbudget hNpos
  intro x y u u' e f J w v hx hy hxgood hygood hxrep hyrep hu hu' hw hv hwp hvp hdist
  obtain ⟨_, _, hH, hS1, hSN, hres, hroot⟩ := hbudget
  have hB : 3 ≤ numericB (errorIndex N) := by
    have h7 := (log_parameter_window N).1
    unfold numericB
    omega
  apply physical_good_pair_synchronized hx hy hxgood hygood hxrep hyrep hu hu'
    (by unfold numericKappa; positivity) hw hv hwp hvp hdist
    (populationLog_bracket hNpos).2 le_rfl hB hH
  · exact_mod_cast hS1
  · exact_mod_cast hSN
  · exact_mod_cast hres
  · exact_mod_cast hroot

end CollatzConjecture.HV06PairedCut
