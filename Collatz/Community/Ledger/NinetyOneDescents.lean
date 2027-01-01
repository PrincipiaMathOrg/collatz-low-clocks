import Mathlib
import Collatz.Community.Ledger.EightyEightDescents
import Collatz.Community.Ledger.CycleNontrivialBounds
import Collatz.Community.Ledger.CycleOddFraction

/-!
# No `m`-cycle with `m ≤ 91` above a floor of `704 · 2^60`

Under `CycleHeightGap.LowConverges (704 * 2 ^ 60)` (every `0 < n ≤ 704·2^60 ≈ 8.1·10^20`
reaches `1`; a hypothesis here), a shortcut cycle that avoids `1` has at least `92` descents
(`ninetytwo_le_descents`). This is the bound `m ≤ 91` claimed by Hercher, *There are no Collatz
m-cycles with m ≤ 91* (arXiv:2201.00406), from his verification floor, with the counting step
replaced by the window argument of @erichou (note n-f0c08f3e86, "Theorem 21'").

Notation: `k` is the period, `K` the number of odd steps, `m ≤ 91` the number of descents (= run
starts), `Λ = k log 2 − K log 3 > 0`, `δ = log₂ 3 ≤ 317/200`, `G r = Σ_{i<r} (317/200)^i`.

* **Rotation** (`rotate`). Among the run starts `e` of one period, take one maximizing
  `m · odds e − K · runs e`, and restart the cycle at `y = T^e x`. Then every terminal segment
  `[j, k)` of the restarted period that begins at a run start has `m · odds ≥ K · runs`.
* **Window** (`window_term`). Such a segment has `R` runs, and `SegmentRunChain.segment_chain`
  gives `odds ≤ G R · log₂(a + 1)` for its first point `a`; so `K R ≤ 91 · G R · log₂(a + 1)`.
  Different run starts give different `R ∈ [1, m]` (`R_ne`).
* **Defect** (`lam_le_window`). With `RunStartBound.log_gap_lt_runStartSum`, if `K ≥ K0` and
  `n_R · 91 · G R ≤ K0 R` for `R ≤ len L` (`okB`), then
  `Λ < Σ_{R ≤ len L} 1/(2^{n_R} − 1) + (91 − len L)/(704·2^60)` (`lamQ`).
* **Bootstrap.** Five Farey certificates (`EightyEightDescents.stage`) give in turn
  `K ≥ 4.64·10^18, 2.74·10^19, 7.77·10^19, 2.06·10^20, 2.34·10^22`.
* **Ceiling.** For `K < 2^334` the bridge gap `10^-101` gives `x < 91·10^101 ≤ 2^343` for the
  minimum `x`, so `CycleRunChain.cycle_chain` gives `K ≤ G 91 · 343 < 9.4·10^20`. For `K ≥ 2^334`
  the cycle word has at least `375` valleys (`ValleyAnalytic.valley_count_ge_375`).

At the floor `2^68` this argument closes only `m ≤ 89`; `EightyEightDescents` gives `89` there.
-/

set_option maxRecDepth 100000
set_option exponentiation.threshold 400

namespace CollatzConjecture.NinetyOneDescents

open Function Finset SegmentRunChain EightyEightDescents

/-- The floor `704 · 2^60`. -/
def X0 : ℕ := 704 * 2 ^ 60

/-! ## Geometric weights and stage data -/

/-- `G r = Σ_{i<r} (317/200)^i`. -/
def Gq : ℕ → ℚ
  | 0 => 0
  | r + 1 => Gq r * (317 / 200) + 1

theorem Gq_eq (r : ℕ) : (Gq r : ℝ) = ∑ i ∈ range r, (317 / 200 : ℝ) ^ i := by
  induction r with
  | zero => simp [Gq]
  | succ r ih =>
    rw [Gq, sum_range_succ']
    push_cast
    rw [ih, sum_mul]
    simp [pow_succ]

theorem one_le_Gq {r : ℕ} (hr : 1 ≤ r) : (1 : ℝ) ≤ Gq r := by
  rw [Gq_eq]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm, sum_range_succ']
  simp only [pow_zero]
  have : 0 ≤ ∑ i ∈ range s, (317 / 200 : ℝ) ^ (i + 1) := sum_nonneg fun _ _ => by positivity
  linarith

theorem Gq_mono {r s : ℕ} (h : r ≤ s) : (Gq r : ℝ) ≤ Gq s := by
  rw [Gq_eq, Gq_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

theorem geom_le_Gq {δ : ℝ} (h1 : 1 < δ) (hδ : δ ≤ 317 / 200) (r : ℕ) :
    (δ ^ r - 1) / (δ - 1) ≤ Gq r := by
  rw [← geom_sum_eq h1.ne', Gq_eq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) hδ i

/-- The window bound of a stage. -/
def lamQ (L : List ℕ) : ℚ :=
  (L.map fun n => (1 : ℚ) / (2 ^ n - 1)).sum + ((91 - L.length : ℕ) : ℚ) / X0

/-- The stage check: `1 ≤ n_R` and `n_R · 91 · G R ≤ K0 R` for `R = i + 1 ≤ len L`. -/
def okB (K0 : ℕ) (L : List ℕ) : Bool :=
  (List.range L.length).all fun i =>
    decide (1 ≤ L.getD i 0) && decide ((L.getD i 0 : ℚ) * 91 * Gq (i + 1) ≤ K0 * (i + 1))

theorem okB_spec {K0 : ℕ} {L : List ℕ} (h : okB K0 L = true) {i : ℕ} (hi : i < L.length) :
    1 ≤ L.getD i 0 ∧ (L.getD i 0 : ℚ) * 91 * Gq (i + 1) ≤ K0 * (i + 1) := by
  simp only [okB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h i hi

/-- The bound for the run start with `R = i + 1` runs left. -/
noncomputable def fw (L : List ℕ) (i : ℕ) : ℝ :=
  if i < L.length then 1 / (2 ^ L.getD i 0 - 1) else 1 / X0

theorem fw_nonneg (L : List ℕ) (i : ℕ) : 0 ≤ fw L i := by
  unfold fw
  split_ifs
  · exact div_nonneg zero_le_one (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  · positivity

theorem sum_getD (g : ℕ → ℝ) : ∀ L : List ℕ,
    ∑ i ∈ range L.length, g (L.getD i 0) = (L.map g).sum
  | [] => by simp
  | a :: L => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD g L]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem cast_map_sum : ∀ L : List ℕ,
    (((L.map fun n => (1 : ℚ) / (2 ^ n - 1)).sum : ℚ) : ℝ) =
      (L.map fun n => (1 : ℝ) / (2 ^ n - 1)).sum
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.sum_cons, Rat.cast_add, cast_map_sum L, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem sum_fw {L : List ℕ} (hL : L.length ≤ 91) :
    ∑ i ∈ range 91, fw L i = (lamQ L : ℝ) := by
  rw [← sum_range_add_sum_Ico _ hL]
  have h1 : ∑ i ∈ range L.length, fw L i =
      ∑ i ∈ range L.length, (fun n : ℕ => (1 : ℝ) / (2 ^ n - 1)) (L.getD i 0) :=
    sum_congr rfl fun i hi => by unfold fw; rw [if_pos (mem_range.mp hi)]
  have h2 : ∑ i ∈ Ico L.length 91, fw L i = ∑ _i ∈ Ico L.length 91, (1 : ℝ) / X0 :=
    sum_congr rfl fun i hi => by
      unfold fw; rw [if_neg (by have := (mem_Ico.mp hi).1; omega)]
  have h3 : ∑ i ∈ range L.length, (fun n : ℕ => (1 : ℝ) / (2 ^ n - 1)) (L.getD i 0) =
      (L.map fun n : ℕ => (1 : ℝ) / (2 ^ n - 1)).sum :=
    sum_getD (fun n : ℕ => (1 : ℝ) / (2 ^ n - 1)) L
  rw [h1, h2, h3, sum_const, Nat.card_Ico, lamQ, Rat.cast_add, cast_map_sum, nsmul_eq_mul]
  push_cast
  ring

/-! ## Orbit sums -/

section Orbit

variable {y : ℕ}

theorem runs_succ (n : ℕ) : runs (n + 1) y = runs n y + sw (shortcutStep^[n] y) :=
  sum_range_succ _ _

theorem odds_add (a b : ℕ) : odds (a + b) y = odds a y + odds b (shortcutStep^[a] y) :=
  sum_shift (fun z => z % 2) a b y

theorem runs_add (a b : ℕ) : runs (a + b) y = runs a y + runs b (shortcutStep^[a] y) :=
  sum_shift sw a b y

theorem runs_mono {a b : ℕ} (h : a ≤ b) : runs a y ≤ runs b y := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [runs_succ]; omega

/-- An odd point at `a` and an even point at `b ≥ a` have a switch between them. -/
theorem switch_between {a b : ℕ} (hab : a ≤ b) (ha : shortcutStep^[a] y % 2 = 1)
    (hb : shortcutStep^[b] y % 2 = 0) : runs a y + 1 ≤ runs b y := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base => intro hb; omega
  | succ b hab ih =>
    intro hb
    rw [runs_succ]
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[b] y) with h | h
    · have := ih h; omega
    · have hs : sw (shortcutStep^[b] y) = 1 := by
        unfold sw
        rw [if_pos]
        refine ⟨h, ?_⟩
        rw [← iterate_succ_apply' shortcutStep b y]
        exact hb
      have := runs_mono hab (y := y)
      omega

/-- Rotation invariance of the period sums. -/
theorem odds_rot {x k e : ℕ} (hc : shortcutStep^[k] x = x) :
    odds k (shortcutStep^[e] x) = odds k x := by
  have h1 := odds_add (y := x) e k
  have h2 := odds_add (y := x) k e
  rw [hc, Nat.add_comm k e] at h2
  omega

theorem runs_rot {x k e : ℕ} (hc : shortcutStep^[k] x = x) :
    runs k (shortcutStep^[e] x) = runs k x := by
  have h1 := runs_add (y := x) e k
  have h2 := runs_add (y := x) k e
  rw [hc, Nat.add_comm k e] at h2
  omega

end Orbit

/-! ## Rotation to a maximal partial sum -/

theorem rotate {x k : ℕ} (hx : 0 < x) (hk : 0 < k) (hc : shortcutStep^[k] x = x)
    (hmin : ∀ i, x ≤ shortcutStep^[i] x) :
    ∃ e, e < k ∧ shortcutStep^[e] x % 2 = 1 ∧ shortcutStep^[e + k - 1] x % 2 = 0 ∧
      ∀ j, 1 ≤ j → j < k → shortcutStep^[j - 1] (shortcutStep^[e] x) % 2 = 0 →
        shortcutStep^[j] (shortcutStep^[e] x) % 2 = 1 →
        (runs k x : ℤ) * odds j (shortcutStep^[e] x) ≤
          (odds k x : ℤ) * runs j (shortcutStep^[e] x) := by
  set S := (range k).filter
    (fun e => shortcutStep^[e] x % 2 = 1 ∧ shortcutStep^[e + k - 1] x % 2 = 0) with hS
  have h0 : 0 ∈ S := by
    rw [hS, mem_filter]
    refine ⟨mem_range.mpr hk, ?_, ?_⟩
    · simpa using CycleRunChain.min_odd hx hmin
    · rw [Nat.zero_add]; exact CycleRunChain.pred_even hk hc hmin
  set m := runs k x
  set K := odds k x
  let φ : ℕ → ℤ := fun e => (m : ℤ) * odds e x - (K : ℤ) * runs e x
  obtain ⟨e, heS, hemax⟩ := S.exists_max_image φ ⟨0, h0⟩
  obtain ⟨hek, heo, hep⟩ := by simpa [hS] using heS
  refine ⟨e, hek, heo, hep, ?_⟩
  intro j hj1 hjk hpj hoj
  have hO := odds_add (y := x) e j
  have hR := runs_add (y := x) e j
  have hjy : ∀ t, shortcutStep^[t] (shortcutStep^[e] x) = shortcutStep^[t + e] x := fun t => by
    rw [iterate_add_apply]
  by_cases hlt : e + j < k
  · have hin : e + j ∈ S := by
      rw [hS, mem_filter]
      refine ⟨mem_range.mpr hlt, ?_, ?_⟩
      · rw [Nat.add_comm, ← hjy]; exact hoj
      · rw [show e + j + k - 1 = (j - 1 + e) + k by omega, iterate_add_apply, hc, ← hjy]
        exact hpj
    have h := hemax _ hin
    simp only [φ, hO, hR] at h
    push_cast at h
    linarith
  · set e' := e + j - k with he'
    have he'k : e' < k := by omega
    have hin : e' ∈ S := by
      rw [hS, mem_filter]
      refine ⟨mem_range.mpr he'k, ?_, ?_⟩
      · rw [← hc, ← iterate_add_apply, show e' + k = j + e by omega, ← hjy]; exact hoj
      · rw [show e' + k - 1 = j - 1 + e by omega, ← hjy]; exact hpj
    have h := hemax _ hin
    have hO' := odds_add (y := x) k e'
    have hR' := runs_add (y := x) k e'
    rw [hc, show k + e' = e + j by omega] at hO' hR'
    simp only [φ] at h
    have eO : (odds j (shortcutStep^[e] x) : ℤ) = K + odds e' x - odds e x := by
      have : odds e x + odds j (shortcutStep^[e] x) = K + odds e' x := by omega
      omega
    have eR : (runs j (shortcutStep^[e] x) : ℤ) = m + runs e' x - runs e x := by
      have : runs e x + runs j (shortcutStep^[e] x) = m + runs e' x := by omega
      omega
    rw [eO, eR]
    linarith

/-! ## The window bound -/

section Window

variable {y k : ℕ}

/-- Runs left after the run start at `i + 1`. -/
def Rr (y k i : ℕ) : ℕ := if i + 1 < k then runs k y - runs (i + 1) y else runs k y

theorem Rr_props (hk : 0 < k) (hy : y % 2 = 1) (hpre : shortcutStep^[k - 1] y % 2 = 0)
    {i : ℕ} (hik : i < k) (hst : shortcutStep^[i + 1] y % 2 = 1) :
    1 ≤ Rr y k i ∧ Rr y k i ≤ runs k y := by
  unfold Rr
  have hkm := runs_mono (y := y) (show k - 1 ≤ k by omega)
  split_ifs with h
  · have := switch_between (show i + 1 ≤ k - 1 by omega) hst hpre
    omega
  · have := switch_between (y := y) (Nat.zero_le (k - 1)) (by simpa using hy) hpre
    omega

theorem Rr_ne (hk : 0 < k) (hy : y % 2 = 1) (hpre : shortcutStep^[k - 1] y % 2 = 0)
    {i i' : ℕ} (hii : i < i') (hi'k : i' < k)
    (hev : shortcutStep^[i] y % 2 = 0)
    (hst : shortcutStep^[i + 1] y % 2 = 1) (hev' : shortcutStep^[i'] y % 2 = 0)
    (hst' : shortcutStep^[i' + 1] y % 2 = 1) : Rr y k i ≠ Rr y k i' := by
  have p := Rr_props hk hy hpre (by omega) hst
  have h0 := switch_between (y := y) (Nat.zero_le i) (by simpa using hy) hev
  have hmo0 := runs_mono (y := y) (show i ≤ i + 1 by omega)
  have hr0 : runs 0 y = 0 := by simp [runs]
  have p' := Rr_props hk hy hpre hi'k hst'
  have hsw := switch_between (show i + 1 ≤ i' by omega) hst hev'
  have hmo := runs_mono (y := y) (show i' ≤ i' + 1 by omega)
  unfold Rr at p p' ⊢
  rw [if_pos (show i + 1 < k by omega)] at p ⊢
  split_ifs at p' ⊢ <;> omega

theorem logb_nonneg' (a : ℕ) : 0 ≤ Real.logb 2 ((a : ℝ) + 1) :=
  Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ a := Nat.cast_nonneg _; linarith)

/-- **Window.** `K R ≤ m · G R · log₂(a + 1)` at the run start `a = T^(i+1) y`. -/
theorem window_term (hk : 0 < k) (hcy : shortcutStep^[k] y = y) (hy : y % 2 = 1)
    (hpre : shortcutStep^[k - 1] y % 2 = 0)
    (hψ : ∀ j, 1 ≤ j → j < k → shortcutStep^[j - 1] y % 2 = 0 → shortcutStep^[j] y % 2 = 1 →
      (runs k y : ℤ) * odds j y ≤ (odds k y : ℤ) * runs j y)
    {i : ℕ} (hik : i < k) (hev : shortcutStep^[i] y % 2 = 0)
    (hst : shortcutStep^[i + 1] y % 2 = 1) :
    (odds k y : ℝ) * Rr y k i ≤
      runs k y * Gq (Rr y k i) * Real.logb 2 ((shortcutStep^[i + 1] y : ℝ) + 1) := by
  have hδ1 : (1 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hL := logb_nonneg' (shortcutStep^[i + 1] y)
  by_cases h : i + 1 < k
  · set j := i + 1 with hjdef
    set N := k - j
    have hkj : k = j + N := by omega
    have hO := odds_add (y := y) j N
    have hR := runs_add (y := y) j N
    rw [← hkj] at hO hR
    set a := shortcutStep^[j] y with hadef
    have hNa : shortcutStep^[N] a = y := by
      rw [← iterate_add_apply, Nat.add_comm, ← hkj, hcy]
    have hN1 : shortcutStep^[N - 1] a = shortcutStep^[k - 1] y := by
      rw [← iterate_add_apply, show N - 1 + j = k - 1 by omega]
    have hseg := segment_chain N a hst (by omega) (by rw [hNa]; exact hy) (by rw [hN1]; exact hpre)
    have hRr : Rr y k i = runs N a := by unfold Rr; rw [if_pos h, ← hjdef]; omega
    rw [hRr]
    have hg := geom_le_Gq hδ1 delta_le (runs N a)
    have hseg' : (odds N a : ℝ) ≤ Gq (runs N a) * Real.logb 2 ((a : ℝ) + 1) :=
      hseg.trans (mul_le_mul_of_nonneg_right hg hL)
    have hψj := hψ j (by omega) h (by simpa [j] using hev) hst
    have key : (odds k y : ℝ) * runs N a ≤ runs k y * odds N a := by
      have hZ : (odds k y : ℤ) * runs N a ≤ runs k y * odds N a := by
        have e1 : (odds k y : ℤ) = odds j y + odds N a := by exact_mod_cast hO
        have e2 : (runs k y : ℤ) = runs j y + runs N a := by exact_mod_cast hR
        rw [e1, e2] at hψj ⊢
        linarith
      exact_mod_cast hZ
    have hm0 : (0 : ℝ) ≤ runs k y := Nat.cast_nonneg _
    calc (odds k y : ℝ) * runs N a ≤ runs k y * odds N a := key
      _ ≤ runs k y * (Gq (runs N a) * Real.logb 2 ((a : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hseg' hm0
      _ = _ := by ring
  · have hik' : i + 1 = k := by omega
    have hRr : Rr y k i = runs k y := by unfold Rr; rw [if_neg h]
    rw [hRr, hik', hcy]
    have hseg := segment_chain k y hy hk (by rw [hcy]; exact hy) hpre
    have hg := geom_le_Gq hδ1 delta_le (runs k y)
    have hL' := logb_nonneg' y
    have hseg' : (odds k y : ℝ) ≤ Gq (runs k y) * Real.logb 2 ((y : ℝ) + 1) :=
      hseg.trans (mul_le_mul_of_nonneg_right hg hL')
    have hm0 : (0 : ℝ) ≤ runs k y := Nat.cast_nonneg _
    calc (odds k y : ℝ) * runs k y = runs k y * odds k y := by ring
      _ ≤ runs k y * (Gq (runs k y) * Real.logb 2 ((y : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hseg' hm0
      _ = _ := by ring

/-- One run start is bounded by its window weight. -/
theorem term_le_fw {K0 : ℕ} {L : List ℕ} (hok : okB K0 L = true) (hK0 : K0 ≤ odds k y)
    (hm : runs k y ≤ 91) (hfl : ∀ i, X0 < shortcutStep^[i] y)
    (hk : 0 < k) (hcy : shortcutStep^[k] y = y) (hy : y % 2 = 1)
    (hpre : shortcutStep^[k - 1] y % 2 = 0)
    (hψ : ∀ j, 1 ≤ j → j < k → shortcutStep^[j - 1] y % 2 = 0 → shortcutStep^[j] y % 2 = 1 →
      (runs k y : ℤ) * odds j y ≤ (odds k y : ℤ) * runs j y)
    {i : ℕ} (hik : i < k) (hev : shortcutStep^[i] y % 2 = 0)
    (hst : shortcutStep^[i + 1] y % 2 = 1) :
    1 / (shortcutStep^[i + 1] y : ℝ) ≤ fw L (Rr y k i - 1) := by
  set a := shortcutStep^[i + 1] y
  set R := Rr y k i
  obtain ⟨hR1, hRm⟩ := Rr_props hk hy hpre hik hst
  have haX : (X0 : ℝ) < a := by exact_mod_cast hfl (i + 1)
  have hX0 : (0 : ℝ) < X0 := by unfold X0; positivity
  unfold fw
  split_ifs with hlen
  · obtain ⟨hn1, hchk⟩ := okB_spec hok hlen
    set n := L.getD (R - 1) 0
    rw [show R - 1 + 1 = R by omega] at hchk
    have hR' : ((R - 1 : ℕ) : ℚ) + 1 = (R : ℚ) := by
      rw [Nat.cast_sub hR1]; push_cast; ring
    rw [hR'] at hchk
    have hchkR : (n : ℝ) * 91 * Gq R ≤ K0 * R := by exact_mod_cast hchk
    have hw := window_term hk hcy hy hpre hψ hik hev hst
    have hG : (1 : ℝ) ≤ Gq R := one_le_Gq hR1
    have hL := logb_nonneg' a
    have hK0R : (K0 : ℝ) * R ≤ odds k y * R :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hK0) (Nat.cast_nonneg _)
    have hmR : (runs k y : ℝ) * Gq R * Real.logb 2 ((a : ℝ) + 1) ≤
        91 * Gq R * Real.logb 2 ((a : ℝ) + 1) := by
      have : (runs k y : ℝ) ≤ 91 := by exact_mod_cast hm
      have h0 : 0 ≤ Gq R * Real.logb 2 ((a : ℝ) + 1) := mul_nonneg (by linarith) hL
      nlinarith
    have hnL : (n : ℝ) ≤ Real.logb 2 ((a : ℝ) + 1) := by
      have h91 : (n : ℝ) * (91 * Gq R) ≤ Real.logb 2 ((a : ℝ) + 1) * (91 * Gq R) := by
        nlinarith
      exact le_of_mul_le_mul_right h91 (by positivity)
    have hpow : (2 : ℝ) ^ n ≤ (a : ℝ) + 1 := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast] at hnL
      exact hnL
    have h2n : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le hX0 haX.le

/-- **Defect bound.** -/
theorem runStartSum_le {K0 : ℕ} {L : List ℕ} (hok : okB K0 L = true) (hK0 : K0 ≤ odds k y)
    (hm : runs k y ≤ 91) (hfl : ∀ i, X0 < shortcutStep^[i] y)
    (hk : 0 < k) (hcy : shortcutStep^[k] y = y) (hy : y % 2 = 1)
    (hpre : shortcutStep^[k - 1] y % 2 = 0)
    (hψ : ∀ j, 1 ≤ j → j < k → shortcutStep^[j - 1] y % 2 = 0 → shortcutStep^[j] y % 2 = 1 →
      (runs k y : ℤ) * odds j y ≤ (odds k y : ℤ) * runs j y) :
    RunStartBound.runStartSum (fun i => shortcutStep^[i] y) k ≤ ∑ i ∈ range 91, fw L i := by
  unfold RunStartBound.runStartSum
  set P : ℕ → Prop := fun i => shortcutStep^[i] y % 2 = 0 ∧ shortcutStep^[i + 1] y % 2 = 1
  rw [← sum_filter]
  set S := (range k).filter P
  have hmem : ∀ i ∈ S, i < k ∧ P i := fun i hi => by
    rw [mem_filter, mem_range] at hi; exact hi
  calc ∑ i ∈ S, 1 / (shortcutStep^[i + 1] y : ℝ)
      ≤ ∑ i ∈ S, fw L (Rr y k i - 1) := sum_le_sum fun i hi => by
        obtain ⟨hik, hev, hst⟩ := hmem i hi
        exact term_le_fw hok hK0 hm hfl hk hcy hy hpre hψ hik hev hst
    _ = ∑ r ∈ S.image (fun i => Rr y k i - 1), fw L r := by
        rw [sum_image]
        intro i hi i' hi' heq
        obtain ⟨hik, hev, hst⟩ := hmem i hi
        obtain ⟨hik', hev', hst'⟩ := hmem i' hi'
        have p := Rr_props hk hy hpre hik hst
        have p' := Rr_props hk hy hpre hik' hst'
        have heq' : Rr y k i = Rr y k i' := by simp only at heq; omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact Rr_ne hk hy hpre h hik' hev hst hev' hst' heq'
        · exact Rr_ne hk hy hpre h hik hev' hst' hev hst heq'.symm
    _ ≤ ∑ r ∈ range 91, fw L r := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => fw_nonneg L r
        intro r hr
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
        obtain ⟨hik, -, hst⟩ := hmem i hi
        have p := Rr_props hk hy hpre hik hst
        exact mem_range.mpr (by omega)

end Window

/-! ## The main theorem -/

theorem ceiling_lt : (Gq 91 : ℚ) * 343 < 23414628818361028801231 := by decide +kernel

/-- **Main theorem.** If every `0 < n ≤ 704 · 2^60` reaches `1`, a shortcut cycle that avoids `1`
has at least `92` descents: there is no nontrivial `m`-cycle with `m ≤ 91`. -/
theorem ninetytwo_le_descents (hlow : CycleHeightGap.LowConverges (704 * 2 ^ 60)) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ i < k, shortcutStep^[i] n ≠ 1) : 92 ≤ CycleDescents.descents k n := by
  by_contra hbad
  have hm' : CycleDescents.descents k n ≤ 91 := by omega
  -- every point is above the floor
  have hfl0 : ∀ i, X0 < shortcutStep^[i] n := by
    intro i
    by_contra hle
    have hr := hlow _ (CycleOddFraction.iterate_pos hn i) (by unfold X0 at hle; omega)
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
    obtain ⟨a, ha, ha1⟩ := CycleNontrivialBounds.one_on_cycle hk hc hj
    exact h1 a ha ha1
  -- the minimum of the cycle
  obtain ⟨j, -, hjmin⟩ := exists_min_image (range k) (fun i => shortcutStep^[i] n)
    (nonempty_range_iff.mpr hk.ne')
  set x := shortcutStep^[j] n with hxdef
  have hpp : IsPeriodicPt shortcutStep k n := hc
  have hshift : ∀ i, shortcutStep^[i] x = shortcutStep^[i + j] n := fun i => by
    rw [hxdef, ← iterate_add_apply]
  have hfl : ∀ i, X0 < shortcutStep^[i] x := fun i => by rw [hshift]; exact hfl0 _
  have hx : 0 < x := by have h := hfl 0; simp only [iterate_zero, id_eq] at h; omega
  have hmin : ∀ i, x ≤ shortcutStep^[i] x := by
    intro i
    rw [hshift, ← hpp.iterate_mod_apply]
    exact hjmin _ (mem_range.mpr (Nat.mod_lt _ hk))
  have hcx : shortcutStep^[k] x = x := by
    rw [hxdef, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hc]
  have hm : CycleDescents.descents k x ≤ 91 := by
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
    have hx1 : x ≠ 1 := by
      have h := hfl 0; simp only [iterate_zero, id_eq] at h; unfold X0 at h; omega
    have hne : cycleRoot w ≠ 1 := by rw [hr]; exact_mod_cast hx1
    have h375 := ValleyAnalytic.valley_count_ge_375 w hpos hd hden hne (by rw [hlen]; exact hlarge)
    have hv := CycleDescents.valleyCount_le_countP w
    omega
  set K := odds k x with hKdef
  -- restart the cycle at a maximal partial sum
  obtain ⟨e, -, heo, hep, hψ0⟩ := rotate hx hk hcx hmin
  set y := shortcutStep^[e] x with hydef
  have hcy : shortcutStep^[k] y = y := by
    rw [hydef, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hcx]
  have hpre : shortcutStep^[k - 1] y % 2 = 0 := by
    rw [hydef, ← iterate_add_apply, show k - 1 + e = e + k - 1 by omega]; exact hep
  have hfly : ∀ i, X0 < shortcutStep^[i] y := fun i => by
    rw [hydef, ← iterate_add_apply]; exact hfl _
  have hKy : odds k y = K := odds_rot hcx
  have hmy : runs k y = runs k x := runs_rot hcx
  have hmx : runs k x ≤ 91 := by rw [runs_eq]; exact hm
  have hψ : ∀ j, 1 ≤ j → j < k → shortcutStep^[j - 1] y % 2 = 0 → shortcutStep^[j] y % 2 = 1 →
      (runs k y : ℤ) * odds j y ≤ (odds k y : ℤ) * runs j y := by
    intro j a b c d; rw [hKy, hmy]; exact hψ0 j a b c d
  have hper : ∀ i, shortcutStep^[i + k] y = shortcutStep^[i] y := fun i => by
    rw [iterate_add_apply, hcy]
  have hposy : ∀ i, 0 < shortcutStep^[i] y := fun i => lt_trans (by unfold X0; positivity) (hfly i)
  have hwin : ∀ (K0 : ℕ) (L : List ℕ), K0 ≤ K → okB K0 L = true → L.length ≤ 91 →
      (k : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤ (lamQ L : ℝ) := by
    intro K0 L hK0 hok hL
    have h := RunStartBound.log_gap_lt_runStartSum (c := fun i => shortcutStep^[i] y) hk hper hposy
      (fun i => step_formula i)
    rw [oddCount_eq, hKy] at h
    have hs := runStartSum_le hok (by rw [hKy]; exact hK0) (by rw [hmy]; exact hmx) hfly hk hcy
      (by rw [hydef]; exact heo) hpre hψ
    rw [sum_fw hL] at hs
    linarith
  have s0 : 4640282259296926456 ≤ K :=
    le_trans (by norm_num) (stage (p := 630118245525664765) (q := 397560349370386783) (p' := 6724555128221608268) (q' := 4242721909926539673)
      (r := lamQ []) (by norm_num) (by decide +kernel) (by decide +kernel) h3 hK
      (hwin 0 [] (Nat.zero_le _) (by decide +kernel) (by decide)))
  have s1 : 27444133206411171953 ≤ K :=
    le_trans (by norm_num) (stage (p := 7354673373747273033) (q := 4640282259296926456) (p' := 36143248623210700400) (q' := 22803850947114245497)
      (r := lamQ [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 96]) (by norm_num) (by decide +kernel) (by decide +kernel) h3 hK
      (hwin 4640282259296926456 [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 96] s0 (by decide +kernel) (by decide)))
  have s2 : 77692117359936589403 ≤ K :=
    le_trans (by norm_num) (stage (p := 43497921996957973433) (q := 27444133206411171953) (p' := 79641170620168673833) (q' := 50247984153525417450)
      (r := lamQ [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 95]) (by norm_num) (by decide +kernel) (by decide +kernel) h3 hK
      (hwin 27444133206411171953 [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 95] s1 (by decide +kernel) (by decide)))
  have s3 : 205632218873398596256 ≤ K :=
    le_trans (by norm_num) (stage (p := 123139092617126647266) (q := 77692117359936589403) (p' := 202780263237295321099) (q' := 127940101513462006853)
      (r := lamQ [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 70]) (by norm_num) (by decide +kernel) (by decide +kernel) h3 hK
      (hwin 77692117359936589403 [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 70] s2 (by decide +kernel) (by decide)))
  have s4 : 23414628818361028801231 ≤ K :=
    le_trans (by norm_num) (stage (p := 24849512215556238269573) (q := 15678296618531818732906) (p' := 12261796429850908150604) (q' := 7736332199829210068325)
      (r := lamQ [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 75]) (by norm_num) (by decide +kernel) (by decide +kernel) h3 hK
      (hwin 205632218873398596256 [100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 75] s3 (by decide +kernel) (by decide)))
  -- the ceiling
  have hΛpos : 0 < (k : ℝ) * Real.log 2 - K * Real.log 3 :=
    sub_pos.mpr (LogTwoThreeEnclosure.mul_log_gt h3)
  have hper' : ∀ i, shortcutStep^[i + k] x = shortcutStep^[i] x := fun i => by
    rw [iterate_add_apply, hcx]
  have hpos : ∀ i, 0 < shortcutStep^[i] x := fun i => lt_of_lt_of_le hx (hmin i)
  have hxl := RunStartBound.min_mul_log_gap_lt_runs (c := fun i => shortcutStep^[i] x) hk hper'
    hpos (fun i => step_formula i) hx hmin
  rw [oddCount_eq, runCount_eq hcx] at hxl
  have hmR : (CycleDescents.descents k x : ℝ) ≤ 91 := by exact_mod_cast hm
  have hq : K < Logs23.qBr' := (show K < 2 ^ 334 by omega).trans_le (by decide +kernel)
  have hgap := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm K (k : ℤ) hK hq)
  push_cast at hgap
  rw [abs_of_pos hΛpos] at hgap
  have hx101 : (x : ℝ) < 91 * 10 ^ 101 := by
    have h1 : (x : ℝ) * (1 / 10 ^ 101) ≤ x * ((k : ℝ) * Real.log 2 - K * Real.log 3) :=
      mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
    have h2 : (x : ℝ) * ((k : ℝ) * Real.log 2 - K * Real.log 3) < 91 := by linarith
    have h3' : (x : ℝ) * (1 / 10 ^ 101) < 91 := lt_of_le_of_lt h1 h2
    rw [mul_one_div] at h3'
    exact (div_lt_iff₀ (by positivity)).mp h3'
  have hx343 : x + 1 ≤ 2 ^ 343 := by
    have : x < 91 * 10 ^ 101 := by exact_mod_cast hx101
    have h' : 91 * 10 ^ 101 ≤ 2 ^ 343 := by decide +kernel
    omega
  have hlog : Real.logb 2 ((x : ℝ) + 1) ≤ 343 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      show (343 : ℝ) = ((343 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hx343
  have hch := CycleRunChain.cycle_chain hx hk hcx hmin
  have hδ1 : (1 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hg := (geom_le_Gq hδ1 delta_le (runs k x)).trans (Gq_mono hmx)
  have hl0 := logb_nonneg' x
  have hKu : (K : ℝ) ≤ Gq 91 * 343 :=
    hch.trans (mul_le_mul hg hlog hl0 (by linarith [one_le_Gq (r := 91) (by norm_num)]))
  have hc' : ((Gq 91 : ℚ) : ℝ) * 343 < 23414628818361028801231 := by exact_mod_cast ceiling_lt
  have hK' : (23414628818361028801231 : ℝ) ≤ K := by exact_mod_cast s4
  linarith

end CollatzConjecture.NinetyOneDescents
