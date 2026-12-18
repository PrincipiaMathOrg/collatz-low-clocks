import Mathlib
import Collatz.Basic
import Collatz.Reduction
import Collatz.Community.Ledger.StripPackingCycle
import Collatz.Community.Ledger.StripPackingGapFree

/-!
# Exact Sub-Dyadic Cycle Rigidity, Sturmian Shell Packing, and Divergent-Orbit Sojourn Bounds

This module develops two complementary zero-certificate packing mechanisms building on
`Collatz.Community.Ledger.StripPackingCycle` and `Collatz.Community.Ledger.StripPackingGapFree`,
yielding new results on **both** official open steps of the Collatz conjecture
(`NoNontrivialCycle` and `NoDivergentOrbit`):

1. **Unconditional Sub-Dyadic Cycle Rigidity & Exclusion (ZERO Rhin, ZERO Baker, ZERO Barina)**:
   * On any nontrivial primitive positive integral Collatz cycle word `w` of length `k ≥ 2`
     with literal `xMax < 2 * xMin`, the odd Collatz step acts on the sorted orbit
     `y₀ < y₁ < ... < y_{k-1}` as an exact order-preserving cyclic rotation
     `y_m ↦ y_{(m + q) % k}` (`subdyadic_exact_rotation`).
   * Tracking the `k` consecutive ratios `y_{m+1}/y_m` and `2*y₀/y_{k-1}` (whose product is `2`)
     along this cyclic rotation proves the exact elementary lower bound
     `2 ^ (k - 1) * xMin ^ k < xMax ^ k` (`subdyadic_ratio_pow_gt`).
   * Combining the exact Christoffel prefix-sum formula `S_t(m) = t + (m + t * q) / k` with
     3-adic injectivity (`StripPackingCycle.segWord_inj_on_band`) proves
     `2 * 3 ^ (k - 2) ≤ xMax - xMin < xMin` (`subdyadic_exp_min_bound`), with zero carry error.
   * Coupling these with `StripPackingGapFree.log_form_cf_lower` proves **100% unconditionally**
     (standard axioms only, no `RhinTwoLogBound`, no Barina, no primitivity, no `lo` cutoff):
     - `no_nontrivial_cycle_subdyadic_unconditional`: for EVERY rational ratio `p / q < 2` with
       `p ≤ 10 ^ 20 * (2 * q - p)` (including `100 * hi ≤ 199 * lo`, `10^18 * hi ≤ (2*10^18 - 1) * lo`),
       every positive integral cycle with `q * hi ≤ p * lo` is trivial (`cycleRoot w = 1`).
     - `subdyadic_cycle_unconditional_bounds`: for literal `xMax < 2 * xMin` (no `ε`), any
       nontrivial primitive cycle must satisfy `10 ^ 20 ≤ w.length`, `2 * 3 ^ (w.length - 2) < xMin`,
       and `cycleDenominator w < 2 * w.length`.

2. **5-Line Sturmian Monotonicity Packing & Optimal Multi-Shell Cycle Bounds**:
   * For any sub-dyadic band `[H, U]` with `30 ≤ H`, `10 * U ≤ 19 * H`, `U - H < 2 * 3 ^ r`,
     `7 * r < H`, the monotonicity of `u ↦ ⌊u + t log₂ 3⌋` yields `surv.card ≤ r + 1`
     (`sturmian_trajectory_card_le`), completely eliminating the `(53/50)^r` factor and `Cert A`.
   * Partitioning `[lo, ∞)` into exact rational sub-dyadic shells `[(19/10)^j lo, (19/10)^(j+1) lo)`
     proves `cycle_subdyadic_shells_le` (unconditional, arbitrary unbounded span):
     - optimal Eliahou defect bound `S log 2 - k log 3 ≤ (1/(3*lo)) * ∑ (r₀+j)*E_j/(19/10)^j + (r₀+2)/lo`
       (eliminating the `lo^(1/18)` loss of `StripPackingGapFree.cycle_log_gap_le_of_dyadic_shells`),
     - polylogarithmic cycle length bound `k ≤ ∑ ((r₀ + j) * E_j + (r₀ + j + 1))`.
   * Under `PeriodicRank.RhinTwoLogBound`, `cycle_stretched_exp_peak_of_rhin` forces
     `lo < 484 * (r₀ + 2) * (E + 1) ^ 15 * (J * (r₀ + J)) ^ 14`, implying every nontrivial
     bounded-entrance cycle reaches stretched-exponential peak height `xMax ≥ (19/10)^(c * lo^(1/29))`,
     and every polynomial-span cycle has `Ω(lo^(1/15) / log² lo)` entrances in some single shell.

3. **Unconditional Divergent-Orbit Packing & Growth Theorems (`NoDivergentOrbit` Route)**:
   * Any counterexample to official `NoDivergentOrbit` produces an injective, unbounded odd
     Syracuse orbit `syrStep^[t] n₀` (`unbounded_collatz_gives_injective_syr`).
   * `divergent_subdyadic_visits_le` & `divergent_subdyadic_sojourn_le`: total visits to any
     sub-dyadic band `[H, 1.9 H]` are `≤ r * (entrances + 1) + (r + 1)`, and maximum consecutive
     sojourn inside `[H, 1.9 H]` is `≤ 2 * r + 1 = O(log H)`.
   * `divergent_pos_entropy_sojourn_le`: via `StripPackingCycle.Cert A`, maximum consecutive
     sojourn inside the positive-entropy band `[H, 2.06 H]` is `O(H^(1/18) log H)`.
   * `divergent_bounded_entrances_visits_le` & `divergent_subdyadic_tube_stretched_exp`:
     every divergent orbit with bounded shell entrances or staying in any monotone moving
     sub-dyadic tube `f t ≤ x t ≤ (9/5) * f t` must grow at least stretched-exponentially
     (`x t ≥ (19/18)^J * f 0` with `t < (J + 1) * (2 * r₀ + J + 1)`).
-/

namespace CollatzConjecture.SturmianPacking

open Finset StripPackingCycle StripPackingGapFree

/-! ### Section 1: Pure-`ℕ` helpers and exact sub-dyadic cycle rigidity (`hi < 2 * lo`) -/

lemma nat_add_pow_ge (p d : ℕ) : ∀ k : ℕ, 1 ≤ k → p ^ k + k * p ^ (k - 1) * d ≤ (p + d) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := nat_add_pow_ge p d (k + 1) (by omega)
    have hmul : (p ^ (k + 1) + (k + 1) * p ^ k * d) * (p + d) ≤ (p + d) ^ (k + 1) * (p + d) :=
      Nat.mul_le_mul_right (p + d) ih
    rw [← pow_succ, show k + 1 + 1 = k + 2 by omega] at hmul
    have hexp :
        p ^ (k + 2) + (k + 2) * p ^ (k + 1) * d + (k + 1) * p ^ k * d ^ 2 =
          (p ^ (k + 1) + (k + 1) * p ^ k * d) * (p + d) := by
      rw [pow_succ p (k + 1), pow_succ p k]; ring
    have hnn : 0 ≤ (k + 1) * p ^ k * d ^ 2 := Nat.zero_le _
    rw [show k + 2 - 1 = k + 1 by omega]
    linarith

lemma bernoulli_nat_length_lt {p q k : ℕ} (hk : 1 ≤ k) (hlt : p < 2 * q)
    (hpow : (2 * q) ^ k < 2 * p ^ k) : k * (2 * q - p) < p := by
  set d := 2 * q - p with hd_def
  have h2q : 2 * q = p + d := by omega
  rw [h2q] at hpow
  have hbern := nat_add_pow_ge p d k hk
  have h1 : k * p ^ (k - 1) * d < p ^ k := by omega
  have hp_split : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hp_split] at h1
  have h2 : p ^ (k - 1) * (k * d) < p ^ (k - 1) * p := by
    have : k * p ^ (k - 1) * d = p ^ (k - 1) * (k * d) := by ring
    linarith
  exact Nat.lt_of_mul_lt_mul_left h2

lemma exp_beats_57_sq : ∀ k : ℕ, 9 ≤ k → 57 * k ^ 2 ≤ 4 * 3 ^ (k - 2)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, hk => by omega
  | 5, hk => by omega
  | 6, hk => by omega
  | 7, hk => by omega
  | 8, hk => by omega
  | 9, _ => by norm_num
  | k + 10, _ => by
    have ih := exp_beats_57_sq (k + 9) (by omega)
    have hpow : 3 ^ (k + 10 - 2) = 3 * 3 ^ (k + 9 - 2) := by
      rw [show k + 10 - 2 = (k + 9 - 2) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    nlinarith

lemma cycleRoot_eq_one_of_length_one {w : List ℕ} (hlen : w.length = 1)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) :
    cycleRoot w = 1 := by
  have hw : w ≠ [] := by intro h; simp [h] at hlen
  have hst := rotVal_step hw hd hden 0
  have h10 : rotVal w 1 = rotVal w 0 := by
    rw [← rotVal_mod w 1, hlen, Nat.mod_one]
  rw [h10] at hst
  set a := w.getD (0 % w.length) 0
  set y := rotVal w 0
  have hy : 0 < y := rotVal_pos hd hden 0
  have ha2 : a = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ a ≤ 2 := by
        rcases Nat.eq_zero_or_pos a with ha0 | hpos
        · rw [ha0]; norm_num
        · rw [show a = 1 by omega]; norm_num
      nlinarith
    · have : 8 ≤ 2 ^ a := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
      nlinarith
  rw [ha2] at hst
  have hy1 : y = 1 := by omega
  have hval : cycleValue w = 1 := by simpa [y, rotVal] using hy1
  rw [cycleRoot_eq_cycleValue hd hden, hval]; norm_num

/-- Exact division telescoping for Christoffel prefix sums:
`n / k + (n % k + q) / k = (n + q) / k`. -/
lemma nat_div_add_mod_div (n q k : ℕ) (hk : 0 < k) :
    n / k + (n % k + q) / k = (n + q) / k := by
  have h1 : n + q = (n % k + q) + k * (n / k) := by
    have := Nat.div_add_mod n k
    omega
  rw [h1, Nat.add_mul_div_left _ _ hk, add_comm]

/-- Helper: on a primitive cycle of length `k ≥ 2`, the minimum odd state is at least `2`. -/
lemma cycle_min_ge_two_of_prim {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    (hk2 : 2 ≤ w.length) (i : ℕ) : 2 ≤ rotVal w i := by
  have hpos := rotVal_pos hd hden i
  by_contra hlt
  have h1 : rotVal w i = 1 := by omega
  have hall := rotVal_eq_one_all hw ha hd hden h1
  have h01 : rotVal w (i % w.length) = rotVal w ((i + 1) % w.length) := by
    rw [rotVal_mod, rotVal_mod, h1, hall 1]
  have hkpos : 0 < w.length := by omega
  have heq := hprim (i % w.length) (Nat.mod_lt _ hkpos) ((i + 1) % w.length) (Nat.mod_lt _ hkpos) h01
  have : (i + 1) % w.length = (i % w.length + 1) % w.length := by
    rw [Nat.add_mod i 1, Nat.add_mod (i % w.length) 1, Nat.mod_mod i w.length]
  rw [this] at heq
  rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp (Nat.mod_lt i hkpos)) with hltm | heqm
  · rw [Nat.mod_eq_of_lt hltm] at heq; omega
  · rw [heqm, Nat.mod_self] at heq; omega

/-- Helper: if `xMax < 2 * xMin` on a positive integral cycle, then every exponent `a_i` is `1`
or `2`, determined purely by whether `3 * rotVal w i + 1 < 4 * xMin`. -/
lemma subdyadic_step_dichotomy {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {xMin xMax : ℕ} (hband : ∀ i, xMin ≤ rotVal w i ∧ rotVal w i ≤ xMax)
    (hsub : xMax < 2 * xMin) (i : ℕ) :
    (3 * rotVal w i + 1 < 4 * xMin →
      w.getD (i % w.length) 0 = 1 ∧ 2 * rotVal w (i + 1) = 3 * rotVal w i + 1) ∧
    (4 * xMin ≤ 3 * rotVal w i + 1 →
      w.getD (i % w.length) 0 = 2 ∧ 4 * rotVal w (i + 1) = 3 * rotVal w i + 1) := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hst := rotVal_step hw hd hden i
  set a := w.getD (i % w.length) 0
  have ha_pos : 1 ≤ a := by
    have hlt : i % w.length < w.length := Nat.mod_lt i hkpos
    have hmem : w[i % w.length]'hlt ∈ w := List.getElem_mem hlt
    have hget : a = w[i % w.length]'hlt := by
      simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hget]
    exact ha _ hmem
  have hbi := hband i
  have hbi1 := hband (i + 1)
  have ha_le2 : a ≤ 2 := by
    by_contra hgt
    have h8 : 8 ≤ 2 ^ a := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 8 * xMin ≤ 2 ^ a * rotVal w (i + 1) := Nat.mul_le_mul h8 hbi1.1
    omega
  constructor
  · intro hlt
    have ha1 : a = 1 := by
      by_contra hne
      have ha2 : a = 2 := by omega
      rw [ha2] at hst
      omega
    rw [ha1] at hst
    exact ⟨ha1, by simpa using hst⟩
  · intro hge
    have ha2 : a = 2 := by
      by_contra hne
      have ha1 : a = 1 := by omega
      rw [ha1] at hst
      omega
    rw [ha2] at hst
    exact ⟨ha2, by simpa using hst⟩

/-- Helper: on a cycle with `xMax < 2 * xMin`, there is at least one `2`-step (since `2^S > 3^k`). -/
lemma subdyadic_exists_two_step {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {xMin xMax : ℕ} (hband : ∀ i, xMin ≤ rotVal w i ∧ rotVal w i ≤ xMax)
    (hsub : xMax < 2 * xMin) :
    ∃ i < w.length, 4 * xMin ≤ 3 * rotVal w i + 1 := by
  by_contra hall
  push Not at hall
  have hsum_eq : w.sum = w.length := by
    have h1 : ∀ i < w.length, w.getD i 0 = 1 := by
      intro i hi
      have := ((subdyadic_step_dichotomy hw ha hd hden hband hsub i).1 (hall i hi)).1
      rwa [Nat.mod_eq_of_lt hi] at this
    have hall1 : ∀ a ∈ w, a = 1 := by
      intro a hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hget : w.getD i 0 = w[i]'hi := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [← hget]
      exact h1 i hi
    have : w = List.replicate w.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hall1⟩
    conv_lhs => rw [this]
    simp
  have h3lt2 : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum := sub_pos.mp hd
  rw [hsum_eq] at h3lt2
  have hle : (2 : ℤ) ^ w.length ≤ (3 : ℤ) ^ w.length :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) w.length
  linarith

/-- **Pillar 1 Core — Exact Sub-Dyadic Rotation, Adjacent-Ratio Lower Bound, and Christoffel
3-adic Packing (100% unconditional, zero carry error):**
For any primitive positive integral Collatz cycle word `w` of length `k ≥ 2` with
`xMax < 2 * xMin` (where `xMin` and `xMax` are the achieved minimum and maximum odd states):
1. `2 ^ (k - 1) * xMin ^ k < xMax ^ k`, and
2. `2 * 3 ^ (k - 2) ≤ xMax - xMin`. -/
theorem subdyadic_exact_rigidity {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    (hk2 : 2 ≤ w.length)
    {xMin xMax : ℕ} (hband : ∀ i, xMin ≤ rotVal w i ∧ rotVal w i ≤ xMax)
    (hachMin : ∃ i, rotVal w i = xMin) (hachMax : ∃ i, rotVal w i = xMax)
    (hsub : xMax < 2 * xMin) :
    2 ^ (w.length - 1) * xMin ^ w.length < xMax ^ w.length ∧
      2 * 3 ^ (w.length - 2) ≤ xMax - xMin := by
  classical
  set k := w.length with hk_def
  have hkpos : 0 < k := by omega
  let vals : Finset ℕ := (Finset.range k).image (rotVal w)
  have hcard : vals.card = k := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro i hi j hj heq
      exact hprim i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
  let e : Fin k ↪o ℕ := vals.orderEmbOfFin hcard
  have he_mem : ∀ m : Fin k, e m ∈ vals := fun m => Finset.orderEmbOfFin_mem vals hcard m
  have he_range : ∀ x ∈ vals, ∃ m : Fin k, e m = x := by
    intro x hx
    have hmem : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact hmem
  have he0 : e ⟨0, hkpos⟩ = xMin := by
    have hmin_mem : xMin ∈ vals := by
      obtain ⟨i, hi⟩ := hachMin
      exact Finset.mem_image.mpr ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hkpos), by
        rw [rotVal_mod, hi]⟩
    obtain ⟨m, hm⟩ := he_range xMin hmin_mem
    have hle1 : e ⟨0, hkpos⟩ ≤ e m := e.monotone (Nat.zero_le m.val)
    have hge1 : xMin ≤ e ⟨0, hkpos⟩ := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he_mem ⟨0, hkpos⟩)
      rw [← hi]; exact (hband i).1
    omega
  have heLast : e ⟨k - 1, by omega⟩ = xMax := by
    have hmax_mem : xMax ∈ vals := by
      obtain ⟨i, hi⟩ := hachMax
      exact Finset.mem_image.mpr ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hkpos), by
        rw [rotVal_mod, hi]⟩
    obtain ⟨m, hm⟩ := he_range xMax hmax_mem
    have hle1 : e m ≤ e ⟨k - 1, by omega⟩ :=
      e.monotone (Fin.le_def.mpr (by dsimp only; have := m.isLt; omega))
    have hle2 : e ⟨k - 1, by omega⟩ ≤ xMax := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he_mem ⟨k - 1, by omega⟩)
      rw [← hi]; exact (hband i).2
    omega
  -- Bijection between cycle positions `i < k` and sorted ranks `m : Fin k`
  have hpos_ex : ∀ i : ℕ, ∃ m : Fin k, e m = rotVal w i := by
    intro i
    apply he_range
    exact Finset.mem_image.mpr ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hkpos), rotVal_mod w i⟩
  let pos : ℕ → Fin k := fun i => Classical.choose (hpos_ex i)
  have hpos_spec : ∀ i, e (pos i) = rotVal w i := fun i => Classical.choose_spec (hpos_ex i)
  have hidx_ex : ∀ m : Fin k, ∃ i < k, rotVal w i = e m := by
    intro m
    obtain ⟨i, hi, hval⟩ := Finset.mem_image.mp (he_mem m)
    exact ⟨i, Finset.mem_range.mp hi, hval⟩
  let idx : Fin k → ℕ := fun m => Classical.choose (hidx_ex m)
  have hidx_lt : ∀ m, idx m < k := fun m => (Classical.choose_spec (hidx_ex m)).1
  have hidx_spec : ∀ m, rotVal w (idx m) = e m := fun m => (Classical.choose_spec (hidx_ex m)).2
  have hpos_idx : ∀ m, pos (idx m) = m := by
    intro m
    apply e.injective
    rw [hpos_spec, hidx_spec]
  have hidx_pos : ∀ i, idx (pos i) = i % k := by
    intro i
    apply hprim _ (hidx_lt (pos i)) _ (Nat.mod_lt i hkpos)
    rw [hidx_spec, hpos_spec, rotVal_mod]
  -- Induced step map `step` on sorted ranks `Fin k`
  let step : Fin k → Fin k := fun m => pos (idx m + 1)
  have hstep_pos : ∀ i, step (pos i) = pos (i + 1) := by
    intro i
    apply e.injective
    simp only [step, hpos_spec]
    have h1 : rotVal w (idx (pos i) + 1) = rotVal w (i % k + 1) := by rw [hidx_pos]
    rw [h1, ← rotVal_mod w (i % k + 1), show (i % k + 1) % k = (i + 1) % k by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod], rotVal_mod]
  have hstep_iter_pos : ∀ t i, step^[t] (pos i) = pos (i + t) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [Function.iterate_succ_apply', ih, hstep_pos, Nat.add_assoc]
  have hstep_bij : Function.Bijective step := by
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ heq
      have h1 : rotVal w (idx m₁ + 1) = rotVal w (idx m₂ + 1) := by
        have := congrArg e heq
        simpa [step, hpos_spec] using this
      have h2 : (idx m₁ + 1) % k = (idx m₂ + 1) % k :=
        hprim _ (Nat.mod_lt _ hkpos) _ (Nat.mod_lt _ hkpos) (by rw [hk_def, rotVal_mod, rotVal_mod]; exact h1)
      have h3 : idx m₁ = idx m₂ := by
        have hm1 := hidx_lt m₁
        have hm2 := hidx_lt m₂
        by_cases h1e : idx m₁ + 1 < k <;> by_cases h2e : idx m₂ + 1 < k
        · rw [Nat.mod_eq_of_lt h1e, Nat.mod_eq_of_lt h2e] at h2; omega
        · rw [Nat.mod_eq_of_lt h1e, show idx m₂ + 1 = k by omega, Nat.mod_self] at h2; omega
        · rw [show idx m₁ + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2e] at h2; omega
        · omega
      rw [← hpos_idx m₁, ← hpos_idx m₂, h3]
    · intro m
      refine ⟨pos (idx m + (k - 1)), ?_⟩
      rw [hstep_pos]
      apply e.injective
      rw [hpos_spec, show idx m + (k - 1) + 1 = idx m + k by omega,
        ← rotVal_mod w (idx m + k), Nat.add_mod_right, rotVal_mod, hidx_spec]
  -- Partition Fin k into I₁ (a = 1) and I₂ (a = 2)
  let I₁ : Finset (Fin k) := Finset.univ.filter (fun m => 3 * e m + 1 < 4 * xMin)
  set p := I₁.card with hp_def
  set q := k - p with hq_def
  have hI₁_iff : ∀ m : Fin k, m.val < p ↔ 3 * e m + 1 < 4 * xMin := by
    have hdown : ∀ m₁ m₂ : Fin k, m₁ ≤ m₂ → m₂ ∈ I₁ → m₁ ∈ I₁ := by
      intro m₁ m₂ hle hm₂
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm₂ ⊢
      have := e.monotone hle; omega
    have hcard_lt : ∀ m : Fin k, (Finset.univ.filter (fun x : Fin k => x < m)).card = m.val := by
      intro m
      have : (Finset.univ.filter (fun x : Fin k => x < m)) =
          (Finset.range m.val).attach.image (fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.2) m.isLt⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hlt; exact ⟨x.val, hlt, Fin.ext rfl⟩
        · rintro ⟨n, hn, rfl⟩; exact hn
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    intro m
    constructor
    · intro hlt
      by_contra hnot
      have hsubI : I₁ ⊆ Finset.univ.filter (fun x : Fin k => x < m) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : m ≤ x := le_of_not_gt hge
        have hmI := hdown m x hle hx
        exact hnot (Finset.mem_filter.mp hmI).2
      have hle_c := Finset.card_le_card hsubI
      rw [hcard_lt] at hle_c
      omega
    · intro hm_lt
      have hmI : m ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩
      have hsubI : Finset.univ.filter (fun x : Fin k => x ≤ m) ⊆ I₁ := by
        intro x hx
        exact hdown x m (Finset.mem_filter.mp hx).2 hmI
      have hcard_le : (Finset.univ.filter (fun x : Fin k => x ≤ m)).card = m.val + 1 := by
        have hsplit : Finset.univ.filter (fun x : Fin k => x ≤ m) =
            insert m (Finset.univ.filter (fun x : Fin k => x < m)) := by
          ext x; simp [le_iff_eq_or_lt, eq_comm]
        rw [hsplit, Finset.card_insert_of_notMem (by simp), hcard_lt]
      have hle_c := Finset.card_le_card hsubI
      rw [hcard_le] at hle_c
      omega
  have hp_pos : 0 < p := by
    have h0ge : 2 ≤ xMin := by
      obtain ⟨i, hi⟩ := hachMin
      rw [← hi]; exact cycle_min_ge_two_of_prim hw ha hd hden hprim hk2 i
    have h0in : 3 * e ⟨0, hkpos⟩ + 1 < 4 * xMin := by rw [he0]; omega
    have := (hI₁_iff ⟨0, hkpos⟩).mpr h0in
    exact this
  have hq_pos : 0 < q := by
    obtain ⟨i, _, hi⟩ := subdyadic_exists_two_step hw ha hd hden hband hsub
    have hnot : ¬ (3 * e (pos i) + 1 < 4 * xMin) := by rw [hpos_spec]; omega
    have hm_ge : p ≤ (pos i).val := by
      by_contra hlt
      exact hnot ((hI₁_iff (pos i)).mp (by omega))
    have : (pos i).val < k := (pos i).isLt
    omega
  -- Exact step equations on sorted ranks
  have hstep_eq1 : ∀ m : Fin k, m.val < p →
      w.getD (idx m % k) 0 = 1 ∧ 2 * e (step m) = 3 * e m + 1 := by
    intro m hm
    have hdich := (subdyadic_step_dichotomy hw ha hd hden hband hsub (idx m)).1
      (by rw [hidx_spec]; exact (hI₁_iff m).mp hm)
    simpa [step, hpos_spec, hidx_spec] using hdich
  have hstep_eq2 : ∀ m : Fin k, p ≤ m.val →
      w.getD (idx m % k) 0 = 2 ∧ 4 * e (step m) = 3 * e m + 1 := by
    intro m hm
    have hnot : ¬ (3 * e m + 1 < 4 * xMin) := by
      intro hlt; have := (hI₁_iff m).mpr hlt; omega
    have hdich := (subdyadic_step_dichotomy hw ha hd hden hband hsub (idx m)).2
      (by rw [hidx_spec]; omega)
    simpa [step, hpos_spec, hidx_spec] using hdich
  -- Prove `(step m).val = (m.val + q) % k` by counting predecessors in `Fin k`
  have hstep_rot : ∀ m : Fin k, (step m).val = (m.val + q) % k := by
    have horder : ∀ m₁ m₂ : Fin k, step m₁ < step m₂ ↔
        ((p ≤ m₁.val ∧ m₂.val < p) ∨ (m₁.val < p ∧ m₂.val < p ∧ m₁ < m₂) ∨
         (p ≤ m₁.val ∧ p ≤ m₂.val ∧ m₁ < m₂)) := by
      intro m₁ m₂
      have hlt_iff : step m₁ < step m₂ ↔ e (step m₁) < e (step m₂) := e.lt_iff_lt.symm
      rw [hlt_iff]
      by_cases h1 : m₁.val < p <;> by_cases h2 : m₂.val < p
      · have he1 := (hstep_eq1 m₁ h1).2
        have he2 := (hstep_eq1 m₂ h2).2
        have hem : m₁ < m₂ ↔ e m₁ < e m₂ := e.lt_iff_lt.symm
        constructor
        · intro hlt; right; left; exact ⟨h1, h2, hem.mpr (by omega)⟩
        · rintro (⟨hge, _⟩ | ⟨_, _, hlt⟩ | ⟨hge, _⟩)
          · omega
          · have := hem.mp hlt; omega
          · omega
      · have he1 := (hstep_eq1 m₁ h1).2
        have he2 := (hstep_eq2 m₂ (by omega)).2
        have h1ge : xMin ≤ e m₁ := by rw [← he0]; exact e.monotone (Nat.zero_le _)
        have h2le : e m₂ ≤ xMax := by
          rw [← heLast]; exact e.monotone (Fin.le_def.mpr (by dsimp only; have := m₂.isLt; omega))
        constructor
        · intro hlt; omega
        · rintro (⟨hge, _⟩ | ⟨_, h2', _⟩ | ⟨hge, _⟩) <;> omega
      · have he1 := (hstep_eq2 m₁ (by omega)).2
        have he2 := (hstep_eq1 m₂ h2).2
        have h1le : e m₁ ≤ xMax := by
          rw [← heLast]; exact e.monotone (Fin.le_def.mpr (by dsimp only; have := m₁.isLt; omega))
        have h2ge : xMin ≤ e m₂ := by rw [← he0]; exact e.monotone (Nat.zero_le _)
        constructor
        · intro _; left; exact ⟨by omega, h2⟩
        · intro _; omega
      · have he1 := (hstep_eq2 m₁ (by omega)).2
        have he2 := (hstep_eq2 m₂ (by omega)).2
        have hem : m₁ < m₂ ↔ e m₁ < e m₂ := e.lt_iff_lt.symm
        constructor
        · intro hlt; right; right; exact ⟨by omega, by omega, hem.mpr (by omega)⟩
        · rintro (⟨_, h2'⟩ | ⟨h1', _, _⟩ | ⟨_, _, hlt⟩)
          · omega
          · omega
          · have := hem.mp hlt; omega
    intro m
    have hcard_lt : ∀ y : Fin k, (Finset.univ.filter (fun z : Fin k => z < y)).card = y.val := by
      intro y
      have : (Finset.univ.filter (fun z : Fin k => z < y)) =
          (Finset.range y.val).attach.image (fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.2) y.isLt⟩) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hlt; exact ⟨z.val, hlt, Fin.ext rfl⟩
        · rintro ⟨n, hn, rfl⟩; exact hn
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hpre_card : (Finset.univ.filter (fun z : Fin k => step z < step m)).card = (step m).val := by
      rw [← hcard_lt (step m)]
      symm
      apply Finset.card_bij (fun y _ => (Equiv.ofBijective step hstep_bij).symm y)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have happ : step ((Equiv.ofBijective step hstep_bij).symm y) = y :=
          (Equiv.ofBijective step hstep_bij).apply_symm_apply y
        rwa [happ]
      · intro y₁ _ y₂ _ heq
        exact (Equiv.ofBijective step hstep_bij).symm.injective heq
      · intro z hz
        refine ⟨step z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, ?_⟩
        exact (Equiv.ofBijective step hstep_bij).symm_apply_apply z
    by_cases hm : m.val < p
    · have hfilt : Finset.univ.filter (fun z : Fin k => step z < step m) =
          Finset.univ.filter (fun z : Fin k => p ≤ z.val ∨ z.val < m.val) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, horder z m]
        constructor
        · rintro (⟨hge, _⟩ | ⟨_, _, hlt⟩ | ⟨_, hge, _⟩)
          · exact Or.inl hge
          · exact Or.inr hlt
          · omega
        · rintro (hge | hlt)
          · exact Or.inl ⟨hge, hm⟩
          · exact Or.inr (Or.inl ⟨by omega, hm, hlt⟩)
      have hdisj : Disjoint (Finset.univ.filter (fun z : Fin k => p ≤ z.val))
          (Finset.univ.filter (fun z : Fin k => z.val < m.val)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have h1 := (Finset.mem_filter.mp hz1).2
        have h2 := (Finset.mem_filter.mp hz2).2
        omega
      have hunion : Finset.univ.filter (fun z : Fin k => p ≤ z.val ∨ z.val < m.val) =
          Finset.univ.filter (fun z : Fin k => p ≤ z.val) ∪
            Finset.univ.filter (fun z : Fin k => z.val < m.val) := by
        ext z; simp [Finset.mem_union]
      have hc1 : (Finset.univ.filter (fun z : Fin k => p ≤ z.val)).card = q := by
        have hcomp : (Finset.univ.filter (fun z : Fin k => z.val < p)).card +
            (Finset.univ.filter (fun z : Fin k => p ≤ z.val)).card = k := by
          have : Finset.univ.filter (fun z : Fin k => z.val < p) ∪
              Finset.univ.filter (fun z : Fin k => p ≤ z.val) = Finset.univ := by
            ext z; simp; omega
          have hd' : Disjoint (Finset.univ.filter (fun z : Fin k => z.val < p))
              (Finset.univ.filter (fun z : Fin k => p ≤ z.val)) := by
            rw [Finset.disjoint_left]; intro z h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          rw [← Finset.card_union_of_disjoint hd', this, Finset.card_fin]
        have hI1_eq : Finset.univ.filter (fun z : Fin k => z.val < p) = I₁ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, I₁, hI₁_iff]
        rw [hI1_eq] at hcomp
        omega
      have hc2 : (Finset.univ.filter (fun z : Fin k => z.val < m.val)).card = m.val :=
        hcard_lt m
      rw [← hpre_card, hfilt, hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · have hfilt : Finset.univ.filter (fun z : Fin k => step z < step m) =
          Finset.univ.filter (fun z : Fin k => p ≤ z.val ∧ z.val < m.val) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, horder z m]
        constructor
        · rintro (⟨_, hlt⟩ | ⟨_, hlt, _⟩ | ⟨hge, _, hlt⟩)
          · omega
          · omega
          · exact ⟨hge, hlt⟩
        · rintro ⟨hge, hlt⟩
          exact Or.inr (Or.inr ⟨hge, by omega, hlt⟩)
      have hc : (Finset.univ.filter (fun z : Fin k => p ≤ z.val ∧ z.val < m.val)).card = m.val - p := by
        have hdisj : Disjoint (Finset.univ.filter (fun z : Fin k => z.val < p))
            (Finset.univ.filter (fun z : Fin k => p ≤ z.val ∧ z.val < m.val)) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : Finset.univ.filter (fun z : Fin k => z.val < p) ∪
            Finset.univ.filter (fun z : Fin k => p ≤ z.val ∧ z.val < m.val) =
            Finset.univ.filter (fun z : Fin k => z.val < m.val) := by
          ext z; simp; omega
        have hI1_eq : Finset.univ.filter (fun z : Fin k => z.val < p) = I₁ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, I₁, hI₁_iff]
        have hsum := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, hI1_eq,
          show (Finset.univ.filter (fun z : Fin k => z.val < m.val)).card = m.val from hcard_lt m] at hsum
        omega
      rw [← hpre_card, hfilt, hc, show m.val + q = k + (m.val - p) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  -- Part 1: Adjacent-ratio strict decrease along the cycle ⇒ 2^(k-1) * xMin^k < xMax^k
  have hpart1 : 2 ^ (k - 1) * xMin ^ k < xMax ^ k := by
    let last : Fin k := ⟨k - 1, by omega⟩
    let ratio : Fin k → ℝ := fun m =>
      if h : m.val + 1 < k then (e ⟨m.val + 1, h⟩ : ℝ) / (e m : ℝ)
      else 2 * (e ⟨0, hkpos⟩ : ℝ) / (e last : ℝ)
    have he_pos : ∀ m : Fin k, (0 : ℝ) < (e m : ℝ) := by
      intro m
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he_mem m)
      rw [← hi]; exact_mod_cast rotVal_pos hd hden i
    have hratio_pos : ∀ m : Fin k, 0 < ratio m := by
      intro m
      dsimp only [ratio]
      split_ifs with h
      · exact div_pos (he_pos _) (he_pos _)
      · exact div_pos (by linarith [he_pos ⟨0, hkpos⟩]) (he_pos _)
    -- Product of all k adjacent ratios telescopes to 2
    have hprod_two : ∏ m : Fin k, ratio m = 2 := by
      let e' : ℕ → ℝ := fun j => if h : j < k then (e ⟨j, h⟩ : ℝ) else 1
      have he'_eq : ∀ j (hj : j < k), e' j = (e ⟨j, hj⟩ : ℝ) := fun j hj => by
        dsimp only [e']; simp only [hj, ↓reduceDIte]
      have htel : ∀ n, n < k →
          ∏ j ∈ Finset.range n, e' (j + 1) / e' j = e' n / e' 0 := by
        intro n
        induction n with
        | zero =>
          intro _; simp [he'_eq 0 hkpos, div_self (he_pos ⟨0, hkpos⟩).ne']
        | succ n ih =>
          intro hn
          rw [Finset.prod_range_succ, ih (by omega)]
          have hne : e' n ≠ 0 := by rw [he'_eq n (by omega)]; exact (he_pos _).ne'
          have hne0 : e' 0 ≠ 0 := by rw [he'_eq 0 hkpos]; exact (he_pos _).ne'
          field_simp [hne, hne0]
      have hsplit : ∏ m : Fin k, ratio m =
          (∏ j ∈ Finset.range (k - 1), e' (j + 1) / e' j) *
            (2 * e' 0 / e' (k - 1)) := by
        have h1 : ∏ m : Fin k, ratio m =
            (∏ m ∈ Finset.univ.erase last, ratio m) * ratio last := by
          rw [Finset.prod_erase_mul _ _ (Finset.mem_univ last)]
        rw [h1]
        have hlast : ratio last = 2 * e' 0 / e' (k - 1) := by
          dsimp only [ratio, last]
          simp only [show ¬(k - 1 + 1 < k) by omega, ↓reduceDIte, he'_eq 0 hkpos, he'_eq (k - 1) (by omega)]
        rw [hlast]
        congr 1
        symm
        apply Finset.prod_bij (fun j hj => ⟨j, by have := Finset.mem_range.mp hj; omega⟩)
        · intro j hj
          have := Finset.mem_range.mp hj
          simp [Finset.mem_erase, last, Fin.ext_iff]; omega
        · intro j₁ _ j₂ _ heq; exact congrArg Fin.val heq
        · intro m hm
          have hne : m ≠ last := (Finset.mem_erase.mp hm).1
          have hlt : m.val < k - 1 := by
            have := m.isLt; have : m.val ≠ k - 1 := fun h => hne (Fin.ext h); omega
          exact ⟨m.val, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
        · intro j hj
          have hlt : j + 1 < k := by have := Finset.mem_range.mp hj; omega
          dsimp only [ratio]
          simp only [hlt, ↓reduceDIte, he'_eq (j + 1) hlt, he'_eq j (by omega)]
      rw [hsplit, htel (k - 1) (by omega)]
      have hne0 : e' 0 ≠ 0 := by rw [he'_eq 0 hkpos]; exact (he_pos _).ne'
      have hneL : e' (k - 1) ≠ 0 := by rw [he'_eq (k - 1) (by omega)]; exact (he_pos _).ne'
      field_simp [hne0, hneL]
    -- Strict decrease: for every `m ≠ last`, `ratio (step m) < ratio m`
    have hdec : ∀ m : Fin k, m ≠ last → ratio (step m) < ratio m := by
      intro m hne
      have hm_lt : m.val + 1 < k := by
        have := m.isLt; have : m.val ≠ k - 1 := fun h => hne (Fin.ext h); omega
      let m1 : Fin k := ⟨m.val + 1, hm_lt⟩
      have hrm : ratio m = (e m1 : ℝ) / (e m : ℝ) := by
        dsimp only [ratio, m1]; simp only [hm_lt, ↓reduceDIte]
      have hem_lt : (e m : ℝ) < (e m1 : ℝ) := by
        exact_mod_cast e.strictMono (show m < m1 by simp [m1, Fin.lt_def])
      have hfrac_lt : (3 * (e m1 : ℝ) + 1) / (3 * (e m : ℝ) + 1) < (e m1 : ℝ) / (e m : ℝ) := by
        rw [div_lt_div_iff₀ (by linarith [he_pos m]) (he_pos m)]
        nlinarith [he_pos m, hem_lt]
      by_cases hsplit : m.val + 1 = p
      · -- m = p - 1, m1 = p ⇒ step m = last, step m1 = 0
        have hsm : step m = last := by
          apply Fin.ext; rw [hstep_rot]; dsimp only [last]
          rw [show m.val + q = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hsm1 : step m1 = ⟨0, hkpos⟩ := by
          apply Fin.ext; rw [hstep_rot]; dsimp only [m1]
          rw [show m.val + 1 + q = k by omega, Nat.mod_self]
        have heq_m : 2 * (e last : ℝ) = 3 * (e m : ℝ) + 1 := by
          have := (hstep_eq1 m (by omega)).2
          rw [hsm] at this; exact_mod_cast this
        have heq_m1 : 4 * (e ⟨0, hkpos⟩ : ℝ) = 3 * (e m1 : ℝ) + 1 := by
          have := (hstep_eq2 m1 (by simp [m1]; omega)).2
          rw [hsm1] at this; exact_mod_cast this
        have hrsm : ratio (step m) = (3 * (e m1 : ℝ) + 1) / (3 * (e m : ℝ) + 1) := by
          rw [hsm]; dsimp only [ratio, last]; simp only [show ¬(k - 1 + 1 < k) by omega, ↓reduceDIte]
          have h1 : (e last : ℝ) ≠ 0 := (he_pos last).ne'
          have h2 : 3 * (e m : ℝ) + 1 ≠ 0 := by linarith [he_pos m]
          rw [div_eq_div_iff h1 h2, ← heq_m, ← heq_m1]; ring
        rw [hrsm, hrm]; exact hfrac_lt
      · -- m and m1 lie on the same side of p, so (step m).val + 1 = (step m1).val < k
        have hsm_lt : (step m).val + 1 < k := by
          rw [hstep_rot]
          by_cases hmp : m.val < p
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m.val + q = k + (m.val - p) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]; omega
        have hsm1_eq : (⟨(step m).val + 1, hsm_lt⟩ : Fin k) = step m1 := by
          apply Fin.ext; simp only [hstep_rot, m1]
          by_cases hmp : m.val < p
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m.val + q = k + (m.val - p) by omega,
              show m.val + 1 + q = k + (m.val + 1 - p) by omega,
              Nat.add_mod_left, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hrsm : ratio (step m) = (e (step m1) : ℝ) / (e (step m) : ℝ) := by
          dsimp only [ratio]; simp only [hsm_lt, ↓reduceDIte, hsm1_eq]
        have hsame : (e (step m1) : ℝ) / (e (step m) : ℝ) =
            (3 * (e m1 : ℝ) + 1) / (3 * (e m : ℝ) + 1) := by
          have h1 : (e (step m) : ℝ) ≠ 0 := (he_pos _).ne'
          have h2 : 3 * (e m : ℝ) + 1 ≠ 0 := by linarith [he_pos m]
          rw [div_eq_div_iff h1 h2]
          by_cases hmp : m.val < p
          · have hm1p : m1.val < p := by simp [m1]; omega
            have ha1 : 2 * (e (step m) : ℝ) = 3 * (e m : ℝ) + 1 := by exact_mod_cast (hstep_eq1 m hmp).2
            have ha2 : 2 * (e (step m1) : ℝ) = 3 * (e m1 : ℝ) + 1 := by exact_mod_cast (hstep_eq1 m1 hm1p).2
            rw [← ha1, ← ha2]; ring
          · have hm1p : p ≤ m1.val := by simp [m1]; omega
            have ha1 : 4 * (e (step m) : ℝ) = 3 * (e m : ℝ) + 1 := by exact_mod_cast (hstep_eq2 m (by omega)).2
            have ha2 : 4 * (e (step m1) : ℝ) = 3 * (e m1 : ℝ) + 1 := by exact_mod_cast (hstep_eq2 m1 hm1p).2
            rw [← ha1, ← ha2]; ring
        rw [hrsm, hsame, hrm]; exact hfrac_lt
    -- Every m ≠ last reaches `last` in some minimal t ≥ 1 steps, hence ratio last < ratio m
    have hmin_ratio : ∀ m : Fin k, m ≠ last → ratio last < ratio m := by
      intro m hne
      have hex : ∃ t : ℕ, step^[t] m = last := by
        let t := (idx last + k - idx m) % k
        refine ⟨t, ?_⟩
        rw [← hpos_idx m, hstep_iter_pos]
        apply e.injective
        rw [hpos_spec, ← rotVal_mod w (idx m + t)]
        have hmod : (idx m + t) % k = idx last := by
          have h1 : idx m < k := hidx_lt m
          have h2 : idx last < k := hidx_lt last
          dsimp only [t]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show idx m + (idx last + k - idx m) = idx last + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [hmod, hidx_spec]
      let t := Nat.find hex
      have ht_spec : step^[t] m = last := Nat.find_spec hex
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0] at ht_spec; exact hne ht_spec
      have hchain : ∀ s ≤ t, 0 < s → ratio (step^[s] m) < ratio m := by
        intro s
        induction s with
        | zero => intro _ h0; omega
        | succ s ih =>
          intro hst _
          have hs_ne : step^[s] m ≠ last := Nat.find_min hex (by omega)
          have hstep_lt : ratio (step^[s + 1] m) < ratio (step^[s] m) := by
            rw [Function.iterate_succ_apply']
            exact hdec _ hs_ne
          rcases Nat.eq_zero_or_pos s with rfl | hspos
          · simpa using hstep_lt
          · exact lt_trans hstep_lt (ih (by omega) hspos)
      rw [← ht_spec]
      exact hchain t le_rfl ht_pos
    -- Strict product bound: (ratio last)^k < ∏ ratio = 2
    have hpow_lt : (ratio last) ^ k < 2 := by
      rw [← hprod_two]
      have hconst : (ratio last) ^ k = ∏ _m : Fin k, ratio last := by
        simp [Finset.prod_const]
      rw [hconst]
      have h0_ne : (⟨0, hkpos⟩ : Fin k) ≠ last := by
        intro h; have := congrArg Fin.val h; dsimp only [last] at this; omega
      let zeroFin : Fin k := ⟨0, hkpos⟩
      have h0_lt : ratio last < ratio zeroFin := hmin_ratio zeroFin h0_ne
      have hprod_mono : ∀ s : Finset (Fin k),
          (∀ m ∈ s, ratio last ≤ ratio m) →
          ∏ _m ∈ s, ratio last ≤ ∏ m ∈ s, ratio m := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hle
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 := hle a (Finset.mem_insert_self a s)
          have h2 := ih (fun m hm => hle m (Finset.mem_insert_of_mem hm))
          have hpos_s : 0 ≤ ∏ _m ∈ s, ratio last := Finset.prod_nonneg (fun _ _ => (hratio_pos last).le)
          exact mul_le_mul h1 h2 hpos_s (hratio_pos a).le
      have hrest : ∏ _m ∈ Finset.univ.erase zeroFin, ratio last ≤
          ∏ m ∈ Finset.univ.erase zeroFin, ratio m := by
        apply hprod_mono
        intro m _
        by_cases hm : m = last
        · rw [hm]
        · exact le_of_lt (hmin_ratio m hm)
      have hP1_pos : 0 < ∏ _m ∈ Finset.univ.erase zeroFin, ratio last :=
        Finset.prod_pos (fun _ _ => hratio_pos last)
      rw [← Finset.mul_prod_erase Finset.univ (fun _ => ratio last) (Finset.mem_univ zeroFin),
          ← Finset.mul_prod_erase Finset.univ ratio (Finset.mem_univ zeroFin)]
      calc ratio last * ∏ _m ∈ Finset.univ.erase zeroFin, ratio last
          < ratio zeroFin * ∏ _m ∈ Finset.univ.erase zeroFin, ratio last :=
            mul_lt_mul_of_pos_right h0_lt hP1_pos
        _ ≤ ratio zeroFin * ∏ m ∈ Finset.univ.erase zeroFin, ratio m :=
            mul_le_mul_of_nonneg_left hrest (hratio_pos zeroFin).le
    have hrlast : ratio last = 2 * (xMin : ℝ) / (xMax : ℝ) := by
      dsimp only [ratio, last]
      simp only [show ¬(k - 1 + 1 < k) by omega, ↓reduceDIte, he0, heLast]
    rw [hrlast, div_pow, mul_pow] at hpow_lt
    have hxMax_pos : (0 : ℝ) < (xMax : ℝ) := by rw [← heLast]; exact he_pos last
    have h1 : (2 : ℝ) ^ k * (xMin : ℝ) ^ k < 2 * (xMax : ℝ) ^ k := by
      rw [div_lt_iff₀ (pow_pos hxMax_pos k)] at hpow_lt
      linarith
    have h2 : (2 : ℝ) * ((2 : ℝ) ^ (k - 1) * (xMin : ℝ) ^ k) < 2 * (xMax : ℝ) ^ k := by
      have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h2k] at h1
      linarith
    have h3 : (2 : ℝ) ^ (k - 1) * (xMin : ℝ) ^ k < (xMax : ℝ) ^ k := by linarith
    exact_mod_cast h3
  -- Part 2: Exact Christoffel prefix-sum formula + 3-adic injectivity ⇒ 2 * 3^(k-2) ≤ xMax - xMin
  have hpart2 : 2 * 3 ^ (k - 2) ≤ xMax - xMin := by
    obtain ⟨r, hr_gt, hr_min⟩ := exists_min_three_pow (xMax - xMin)
    -- Exact Christoffel prefix sums: ∑_{s < t} a_{idx m + s} = t + (m + t * q) / k
    have hsegSum : ∀ (m : Fin k) (t : ℕ),
        ∑ s ∈ Finset.range t, w.getD ((idx m + s) % k) 0 = t + (m.val + t * q) / k := by
      intro m t
      induction t with
      | zero =>
        simp [Nat.div_eq_of_lt m.isLt]
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        set mt : Fin k := pos (idx m + t)
        have hmt_val : mt.val = (m.val + t * q) % k := by
          have hiter : ∀ s, (step^[s] m).val = (m.val + s * q) % k := by
            intro s
            induction s with
            | zero => simp [Nat.mod_eq_of_lt m.isLt]
            | succ s ihs =>
              rw [Function.iterate_succ_apply', hstep_rot, ihs,
                Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; ring
          have hmt_eq : mt = step^[t] m := by
            dsimp only [mt]
            rw [← hpos_idx m, hstep_iter_pos, hpos_idx]
          rw [hmt_eq, hiter t]
        have ha_val : w.getD ((idx m + t) % k) 0 = 1 + (mt.val + q) / k := by
          have hidx_eq : idx mt = (idx m + t) % k := hidx_pos (idx m + t)
          have hmod_eq : idx mt % k = (idx m + t) % k := by
            rw [hidx_eq, Nat.mod_mod]
          rw [← hmod_eq]
          by_cases hlt : mt.val < p
          · rw [(hstep_eq1 mt hlt).1]
            have : (mt.val + q) / k = 0 := Nat.div_eq_of_lt (by omega)
            omega
          · rw [(hstep_eq2 mt (by omega)).1]
            have h1 : k ≤ mt.val + q := by omega
            have h2 : mt.val + q < 2 * k := by have := mt.isLt; omega
            have : (mt.val + q) / k = 1 := by
              rw [show mt.val + q = k + (mt.val + q - k) by omega,
                Nat.add_div_left _ hkpos, Nat.div_eq_of_lt (by omega)]
            omega
        rw [ha_val, hmt_val]
        have hdiv := nat_div_add_mod_div (m.val + t * q) q k hkpos
        have hlin : m.val + (t + 1) * q = m.val + t * q + q := by ring
        rw [hlin]
        omega
    -- Monotone rank-sum injection into Finset.range (r + 1)
    let Φ : Fin k → ℕ := fun m => ∑ t ∈ Finset.Icc 1 r, (t + (m.val + t * q) / k)
    let base : ℕ := ∑ t ∈ Finset.Icc 1 r, (t + (t * q) / k)
    have hΦ_ge : ∀ m : Fin k, base ≤ Φ m := by
      intro m
      apply Finset.sum_le_sum
      intro t _
      have := Nat.div_le_div_right (c := k) (show t * q ≤ m.val + t * q by omega)
      omega
    have hΦ_le : ∀ m : Fin k, Φ m ≤ base + r := by
      intro m
      have hterm : ∀ t ∈ Finset.Icc 1 r,
          t + (m.val + t * q) / k ≤ (t + (t * q) / k) + 1 := by
        intro t _
        have hm_lt : m.val + t * q ≤ t * q + k := by have := m.isLt; omega
        have h1 := Nat.div_le_div_right (c := k) hm_lt
        rw [Nat.add_div_right _ hkpos] at h1
        omega
      calc Φ m ≤ ∑ t ∈ Finset.Icc 1 r, ((t + (t * q) / k) + 1) := Finset.sum_le_sum hterm
        _ = base + (Finset.Icc 1 r).card := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = base + r := by simp
    have hΦ_inj : Function.Injective Φ := by
      intro m₁ m₂ hEq
      have hEq_ord : ∀ a b : Fin k, a ≤ b → Φ a = Φ b → a = b := by
        intro a b hab hΦab
        have hmono : ∀ t ∈ Finset.Icc 1 r,
            t + (a.val + t * q) / k ≤ t + (b.val + t * q) / k := by
          intro t _
          have := Nat.div_le_div_right (c := k) (show a.val + t * q ≤ b.val + t * q by
            have : a.val ≤ b.val := hab; omega)
          omega
        have hterm_eq : ∀ t ∈ Finset.Icc 1 r,
            t + (a.val + t * q) / k = t + (b.val + t * q) / k := by
          by_contra hne
          push Not at hne
          obtain ⟨t₀, ht₀, hlt₀⟩ := hne
          have hlt_strict : t₀ + (a.val + t₀ * q) / k < t₀ + (b.val + t₀ * q) / k :=
            lt_of_le_of_ne (hmono t₀ ht₀) hlt₀
          have hsum_lt : Φ a < Φ b :=
            Finset.sum_lt_sum hmono ⟨t₀, ht₀, hlt_strict⟩
          omega
        have hseg_eq : segWord w (idx a) r = segWord w (idx b) r := by
          apply List.ext_getElem
          · simp [segWord]
          · intro s hs1 hs2
            have hs_lt : s < r := by simpa [segWord] using hs1
            simp only [segWord, List.getElem_map, List.getElem_range, ← hk_def]
            have h1 := hsegSum a (s + 1)
            have h2 := hsegSum b (s + 1)
            have h3 := hsegSum a s
            have h4 := hsegSum b s
            rw [Finset.sum_range_succ] at h1 h2
            have heq1 : (s + 1) + (a.val + (s + 1) * q) / k = (s + 1) + (b.val + (s + 1) * q) / k :=
              hterm_eq (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have heq0 : s + (a.val + s * q) / k = s + (b.val + s * q) / k := by
              rcases Nat.eq_zero_or_pos s with rfl | hspos
              · simp [Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt]
              · exact hterm_eq s (Finset.mem_Icc.mpr ⟨hspos, by omega⟩)
            omega
        have hrot_eq := segWord_inj_on_band hw ha hd hden hr_gt
          (hband (idx a + r)) (hband (idx b + r)) hseg_eq
        have hstep_eq : pos (idx a + r) = pos (idx b + r) := by
          apply e.injective; rw [hpos_spec, hpos_spec, hrot_eq]
        have hiter_eq : step^[r] a = step^[r] b := by
          rw [← hpos_idx a, ← hpos_idx b, hstep_iter_pos, hstep_iter_pos, hstep_eq]
        exact (hstep_bij.1.iterate r) hiter_eq
      rcases le_total m₁ m₂ with hle | hle
      · exact hEq_ord m₁ m₂ hle hEq
      · exact (hEq_ord m₂ m₁ hle hEq.symm).symm
    have hcard_le : k ≤ r + 1 := by
      have hsub : (Finset.univ : Finset (Fin k)).image (fun m => Φ m - base) ⊆ Finset.range (r + 1) := by
        intro v hv
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
        have h1 := hΦ_ge m
        have h2 := hΦ_le m
        exact Finset.mem_range.mpr (by omega)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_range, Finset.card_image_of_injective] at h1
      · simpa using h1
      · intro m₁ m₂ heq
        dsimp only at heq
        have h1' := hΦ_ge m₁
        have h2' := hΦ_ge m₂
        exact hΦ_inj (by omega)
    have hr1 : 1 ≤ r := by omega
    have hmin_r := hr_min hr1
    calc 2 * 3 ^ (k - 2) ≤ 2 * 3 ^ (r - 1) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ xMax - xMin := hmin_r
  exact ⟨hpart1, hpart2⟩

/-- **Flagship Unconditional Theorem 1A (Sub-Dyadic Cycle Obstruction — ZERO Rhin, ZERO Baker,
ZERO Barina):**
Every nontrivial primitive positive integral Collatz cycle word `w` with `xMax < 2 * xMin`
satisfies all three unconditional constraints:
1. `10 ^ 20 ≤ w.length`,
2. `2 * 3 ^ (w.length - 2) < xMin`, and
3. `cycleDenominator w < 2 * (w.length : ℤ)`. -/
theorem subdyadic_cycle_unconditional_bounds {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    (hnt : cycleRoot w ≠ 1)
    {xMin xMax : ℕ} (hband : ∀ i, xMin ≤ rotVal w i ∧ rotVal w i ≤ xMax)
    (hachMin : ∃ i, rotVal w i = xMin) (hachMax : ∃ i, rotVal w i = xMax)
    (hsub : xMax < 2 * xMin) :
    10 ^ 20 ≤ w.length ∧ 2 * 3 ^ (w.length - 2) < xMin ∧
      cycleDenominator w < 2 * (w.length : ℤ) := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hk2 : 2 ≤ w.length := by
    by_contra hlt
    have hk1 : w.length = 1 := by omega
    exact hnt (cycleRoot_eq_one_of_length_one hk1 hd hden)
  have hmin_ge : 1193 ≤ xMin := by
    by_contra hlt
    exact hnt (no_nontrivial_cycle_min_le_1192 hw ha hd hden (fun i => (hband i).1) hachMin (by omega))
  obtain ⟨_, hexp⟩ := subdyadic_exact_rigidity hw ha hd hden hprim hk2 hband hachMin hachMax hsub
  have hexp_lt : 2 * 3 ^ (w.length - 2) < xMin := by omega
  have hk_ge : 10 ^ 20 ≤ w.length := by
    by_contra hlt
    have hk_cf := log_form_cf_lower hkpos (by omega) (w.sum : ℤ)
    have hgap := cycle_log_gap_le hw hd hden (by omega) (fun i => (hband i).1)
    have h3lt2 : (3 : ℝ) ^ w.length < (2 : ℝ) ^ w.sum := by
      have : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum := sub_pos.mp hd
      exact_mod_cast this
    have hΛpos : 0 < (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
      have := Real.log_lt_log (by positivity) h3lt2
      rw [Real.log_pow, Real.log_pow] at this
      linarith
    simp only [Int.cast_natCast, abs_of_pos hΛpos] at hk_cf
    have h2lo_R : (2 : ℝ) * (xMin : ℝ) < 57 * (w.length : ℝ) ^ 2 := by
      have h1 : 2 / (171 * (w.length : ℝ)) < (w.length : ℝ) / (3 * (xMin : ℝ)) := lt_of_lt_of_le hk_cf hgap
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      nlinarith
    have h2lo : 2 * xMin < 57 * w.length ^ 2 := by exact_mod_cast h2lo_R
    have h4pow : 4 * 3 ^ (w.length - 2) < 57 * w.length ^ 2 := by omega
    have hk_le8 : w.length ≤ 8 := by
      by_contra hgt
      have := exp_beats_57_sq w.length (by omega)
      omega
    exact no_cycle_small_k_of_min_ge_1193 hw hd hden (by omega) (fun i => le_trans hmin_ge (hband i).1)
  -- Denominator bound: 2^S - 3^k < 2 * k via e^x - 1 <= x/(1-x) with x = k/(3*xMin) <= 1/4
  have hden_lt : cycleDenominator w < 2 * (w.length : ℤ) := by
    have hk9 : 9 ≤ w.length := by omega
    have h4k_le : 4 * w.length ≤ 3 * xMin := by
      have h1 := exp_beats_57_sq w.length hk9
      nlinarith
    have hgap := cycle_log_gap_le hw hd hden (by omega) (fun i => (hband i).1)
    set x : ℝ := (w.length : ℝ) / (3 * (xMin : ℝ))
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 4 := by
      dsimp only [x]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) * (w.length : ℝ) ≤ 3 * (xMin : ℝ) := by exact_mod_cast h4k_le
      linarith
    have h2S_le : ((2 : ℝ) ^ w.sum) / ((3 : ℝ) ^ w.length) ≤ Real.exp x := by
      have hlog_eq : Real.log (((2 : ℝ) ^ w.sum) / ((3 : ℝ) ^ w.length)) =
          (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      rw [← Real.exp_log (show (0 : ℝ) < ((2 : ℝ) ^ w.sum) / ((3 : ℝ) ^ w.length) by positivity), hlog_eq]
      exact Real.exp_le_exp.mpr hgap
    have hexp_le : Real.exp x - 1 ≤ (4 / 3 : ℝ) * x := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h1x : 0 < 1 - x := by linarith
      have h2 : Real.exp x ≤ 1 / (1 - x) := by
        rw [le_div_iff₀ h1x]
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        exact this
      have h3 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [h1x.ne']; ring
      have h4 : x / (1 - x) ≤ (4 / 3 : ℝ) * x := by
        rw [div_le_iff₀ h1x]; nlinarith
      linarith
    have h3k_lt : (3 : ℝ) ^ w.length < (9 / 2 : ℝ) * (xMin : ℝ) := by
      have h1 : 2 * 3 ^ w.length < 9 * xMin := by
        have hpow : 3 ^ w.length = 9 * 3 ^ (w.length - 2) := by
          conv_lhs => rw [show w.length = (w.length - 2) + 2 by omega, pow_add]
          ring
        rw [hpow]; omega
      have h1R : (2 : ℝ) * (3 : ℝ) ^ w.length < 9 * (xMin : ℝ) := by exact_mod_cast h1
      linarith
    have hdiff_R : (2 : ℝ) ^ w.sum - (3 : ℝ) ^ w.length < 2 * (w.length : ℝ) := by
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ w.length := by positivity
      have hstep1 : ((2 : ℝ) ^ w.sum - (3 : ℝ) ^ w.length) / (3 : ℝ) ^ w.length ≤ (4 / 3 : ℝ) * x := by
        rw [sub_div, div_self h3pos.ne']; linarith
      have hstep2 : (2 : ℝ) ^ w.sum - (3 : ℝ) ^ w.length ≤ (4 / 3 : ℝ) * x * (3 : ℝ) ^ w.length :=
        (div_le_iff₀ h3pos).mp hstep1
      have hstep3 : (4 / 3 : ℝ) * x * (3 : ℝ) ^ w.length < (4 / 3 : ℝ) * x * ((9 / 2 : ℝ) * (xMin : ℝ)) :=
        mul_lt_mul_of_pos_left h3k_lt (by positivity)
      have hstep4 : (4 / 3 : ℝ) * x * ((9 / 2 : ℝ) * (xMin : ℝ)) = 2 * (w.length : ℝ) := by
        dsimp only [x]
        have hxMin_ne : (xMin : ℝ) ≠ 0 := by positivity
        field_simp [hxMin_ne]; ring
      linarith
    have hden_eq : (cycleDenominator w : ℝ) = (2 : ℝ) ^ w.sum - (3 : ℝ) ^ w.length := by
      unfold cycleDenominator; push_cast; rfl
    have hden_R : (cycleDenominator w : ℝ) < 2 * (w.length : ℝ) := by linarith
    exact_mod_cast hden_R
  exact ⟨hk_ge, hexp_lt, hden_lt⟩

/-- **Flagship Unconditional Theorem 1B (Complete Unconditional Exclusion for Every Sub-Dyadic
Ratio `p / q < 2` with `p ≤ 10 ^ 20 * (2 * q - p)`):**
With **zero** external hypotheses (NO `RhinTwoLogBound`, NO Baker, NO Barina, NO primitivity,
NO `lo` cutoff), every positive integral Collatz cycle word `w` with odd states in `[lo, hi]`
and `q * hi ≤ p * lo` is trivial (`cycleRoot w = 1`). -/
theorem no_nontrivial_cycle_subdyadic_unconditional
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {lo hi p q : ℕ} (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hq : 0 < q) (hpq : p < 2 * q) (hmargin : p ≤ 10 ^ 20 * (2 * q - p))
    (hratio : q * hi ≤ p * lo) :
    cycleRoot w = 1 := by
  obtain ⟨u, hu, hua, hud, huden, huroot, huprim, husub⟩ :=
    exists_primitive_cycle_word hw ha hd hden
  rw [← huroot]
  have hu_band : ∀ i, lo ≤ rotVal u i ∧ rotVal u i ≤ hi := by
    intro i; obtain ⟨j, hj⟩ := husub i; rw [hj]; exact hband j
  have hkpos : 0 < u.length := List.length_pos_iff.mpr hu
  by_cases hk1 : u.length = 1
  · exact cycleRoot_eq_one_of_length_one hk1 hud huden
  have hk2 : 2 ≤ u.length := by omega
  -- Achieved minimum and maximum on u
  let vals := (Finset.range u.length).image (rotVal u)
  have hvals_ne : vals.Nonempty := ⟨rotVal u 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, rfl⟩⟩
  let xMin := vals.min' hvals_ne
  let xMax := vals.max' hvals_ne
  have hachMin : ∃ i, rotVal u i = xMin := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    exact ⟨i, hi⟩
  have hachMax : ∃ i, rotVal u i = xMax := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
    exact ⟨i, hi⟩
  have hband_u : ∀ i, xMin ≤ rotVal u i ∧ rotVal u i ≤ xMax := by
    intro i
    have hmem : rotVal u i ∈ vals := by
      rw [← rotVal_mod u i]
      exact Finset.mem_image.mpr ⟨i % u.length, Finset.mem_range.mpr (Nat.mod_lt i hkpos), rfl⟩
    exact ⟨Finset.min'_le vals _ hmem, Finset.le_max' vals _ hmem⟩
  have hlo_le : lo ≤ xMin := by obtain ⟨i, hi⟩ := hachMin; rw [← hi]; exact (hu_band i).1
  have hhi_ge : xMax ≤ hi := by obtain ⟨i, hi⟩ := hachMax; rw [← hi]; exact (hu_band i).2
  have hrat_u : q * xMax ≤ p * xMin := by nlinarith
  have hxMin_pos : 0 < xMin := by obtain ⟨i, hi⟩ := hachMin; rw [← hi]; exact rotVal_pos hud huden i
  have hsub_u : xMax < 2 * xMin := by nlinarith
  by_contra hnt
  obtain ⟨hpow_gt, _⟩ := subdyadic_exact_rigidity hu hua hud huden huprim hk2 hband_u hachMin hachMax hsub_u
  obtain ⟨hk_ge, _, _⟩ := subdyadic_cycle_unconditional_bounds hu hua hud huden huprim hnt
    hband_u hachMin hachMax hsub_u
  -- Derive (2 * q)^k < 2 * p^k from 2^(k-1) * xMin^k < xMax^k and q * xMax ≤ p * xMin
  have h2q_lt : (2 * q) ^ u.length < 2 * p ^ u.length := by
    have h1 : (2 * q) ^ u.length * xMin ^ u.length < 2 * p ^ u.length * xMin ^ u.length := by
      calc (2 * q) ^ u.length * xMin ^ u.length
          = 2 * (q ^ u.length * (2 ^ (u.length - 1) * xMin ^ u.length)) := by
              rw [mul_pow, show 2 ^ u.length = 2 * 2 ^ (u.length - 1) by
                conv_lhs => rw [show u.length = (u.length - 1) + 1 by omega, pow_succ, mul_comm]]
              ring
        _ < 2 * (q ^ u.length * xMax ^ u.length) := by
              exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpow_gt (pow_pos hq _)) (by norm_num)
        _ = 2 * (q * xMax) ^ u.length := by rw [mul_pow]
        _ ≤ 2 * (p * xMin) ^ u.length := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hrat_u _)
        _ = 2 * p ^ u.length * xMin ^ u.length := by rw [mul_pow]; ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hbern := bernoulli_nat_length_lt hkpos hpq h2q_lt
  have hd_pos : 0 < 2 * q - p := by omega
  have : 10 ^ 20 * (2 * q - p) ≤ u.length * (2 * q - p) := Nat.mul_le_mul_right _ hk_ge
  omega

/-- **Unconditional Ratio-199 Specialization (ZERO Rhin, ZERO Baker, ZERO Barina):**
Every positive integral Collatz cycle word `w` with `100 * hi ≤ 199 * lo` is trivial. -/
theorem no_nontrivial_cycle_ratio_199_unconditional
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {lo hi : ℕ} (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hratio : 100 * hi ≤ 199 * lo) :
    cycleRoot w = 1 :=
  no_nontrivial_cycle_subdyadic_unconditional hw ha hd hden hband
    (p := 199) (q := 100) (by norm_num) (by norm_num) (by norm_num) hratio

/-! ### Section 2: 5-line Sturmian monotonicity lemma and sub-dyadic band occupation -/

/-- **Sturmian Monotonicity Word-Count Lemma:**
If `u : ι → ℝ` maps `S` into `[0, 1)` and each `r`-step word `(a i 0, ..., a i (r-1))` satisfies
`∑_{s < t} a i s = ⌊u i + t * α⌋` for all `1 ≤ t ≤ r`, then word-injectivity on `S` forces
`S.card ≤ r + 1`. -/
theorem sturmian_floor_card_le {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u : ι → ℝ) (a : ι → ℕ → ℕ) (r : ℕ) (α : ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i < 1)
    (hfl : ∀ i ∈ S, ∀ t ∈ Finset.Icc 1 r,
      ((∑ s ∈ Finset.range t, a i s : ℕ) : ℝ) ≤ u i + (t : ℝ) * α ∧
        u i + (t : ℝ) * α < ((∑ s ∈ Finset.range t, a i s : ℕ) : ℝ) + 1)
    (hinj : Set.InjOn (fun i => (List.range r).map (a i)) (S : Set ι)) :
    S.card ≤ r + 1 := by
  classical
  let pref : ι → ℕ → ℕ := fun i t => ∑ s ∈ Finset.range t, a i s
  have hfloor_eq : ∀ i ∈ S, ∀ t ∈ Finset.Icc 1 r,
      (pref i t : ℤ) = ⌊u i + (t : ℝ) * α⌋ := by
    intro i hi t ht
    symm
    rw [Int.floor_eq_iff]
    simpa [pref] using hfl i hi t ht
  let Φ : ι → ℤ := fun i => ∑ t ∈ Finset.Icc 1 r, (pref i t : ℤ)
  let base : ℤ := ∑ t ∈ Finset.Icc 1 r, ⌊(t : ℝ) * α⌋
  have hΦ_ge : ∀ i ∈ S, base ≤ Φ i := by
    intro i hi
    apply Finset.sum_le_sum
    intro t ht
    rw [hfloor_eq i hi t ht]
    exact Int.floor_mono (by linarith [(hu i hi).1])
  have hΦ_le : ∀ i ∈ S, Φ i ≤ base + (r : ℤ) := by
    intro i hi
    have hterm : ∀ t ∈ Finset.Icc 1 r, (pref i t : ℤ) ≤ ⌊(t : ℝ) * α⌋ + 1 := by
      intro t ht
      rw [hfloor_eq i hi t ht]
      have hlt : u i + (t : ℝ) * α < (⌊(t : ℝ) * α⌋ : ℝ) + 2 := by
        have := Int.lt_floor_add_one ((t : ℝ) * α)
        linarith [(hu i hi).2]
      have h1 : ⌊u i + (t : ℝ) * α⌋ < ⌊(t : ℝ) * α⌋ + 2 := by
        rw [Int.floor_lt]
        exact_mod_cast hlt
      omega
    calc Φ i ≤ ∑ t ∈ Finset.Icc 1 r, (⌊(t : ℝ) * α⌋ + 1) := Finset.sum_le_sum hterm
      _ = base + ((Finset.Icc 1 r).card : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = base + (r : ℤ) := by simp
  have hΦ_inj : Set.InjOn Φ (S : Set ι) := by
    intro i hi j hj hEq
    have hord : ∀ x ∈ S, ∀ y ∈ S, u x ≤ u y → Φ x = Φ y → x = y := by
      intro x hx y hy huxy hΦxy
      have hmono : ∀ t ∈ Finset.Icc 1 r, (pref x t : ℤ) ≤ (pref y t : ℤ) := by
        intro t ht
        rw [hfloor_eq x hx t ht, hfloor_eq y hy t ht]
        exact Int.floor_mono (by linarith)
      have hterm_eq : ∀ t ∈ Finset.Icc 1 r, pref x t = pref y t := by
        by_contra hne
        push Not at hne
        obtain ⟨t₀, ht₀, hne₀⟩ := hne
        have hlt₀ : (pref x t₀ : ℤ) < (pref y t₀ : ℤ) :=
          lt_of_le_of_ne (hmono t₀ ht₀) (by exact_mod_cast hne₀)
        have hsum_lt : Φ x < Φ y := Finset.sum_lt_sum hmono ⟨t₀, ht₀, hlt₀⟩
        omega
      have hword_eq : (List.range r).map (a x) = (List.range r).map (a y) := by
        apply List.ext_getElem
        · simp
        · intro s hs1 _
          have hs_lt : s < r := by simpa using hs1
          simp only [List.getElem_map, List.getElem_range]
          have h1 : pref x (s + 1) = pref x s + a x s := Finset.sum_range_succ _ s
          have h2 : pref y (s + 1) = pref y s + a y s := Finset.sum_range_succ _ s
          have heq1 := hterm_eq (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have heq0 : pref x s = pref y s := by
            rcases Nat.eq_zero_or_pos s with rfl | hspos
            · simp [pref]
            · exact hterm_eq s (Finset.mem_Icc.mpr ⟨hspos, by omega⟩)
          omega
      exact hinj hx hy hword_eq
    rcases le_total (u i) (u j) with hle | hle
    · exact hord i hi j hj hle hEq
    · exact (hord j hj i hi hle hEq.symm).symm
  have hsub : S.image (fun i => (Φ i - base).toNat) ⊆ Finset.range (r + 1) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hΦ_ge i hi
    have h2 := hΦ_le i hi
    exact Finset.mem_range.mpr (by omega)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range, Finset.card_image_of_injOn] at hc
  · exact hc
  · intro i hi j hj heq
    dsimp only at heq
    have h1 := hΦ_ge i hi
    have h2 := hΦ_ge j hj
    have heqZ := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at heqZ
    exact hΦ_inj hi hj (by omega)

/-- Exact telescoping of log-height along `t` odd Collatz steps `2^(a s) * x (s+1) = 3 * x s + 1`. -/
lemma collatz_log_telescope {x a : ℕ → ℕ} {H : ℕ} (hH : 0 < H)
    (hx : ∀ s, H ≤ x s) (hstep : ∀ s, 2 ^ (a s) * x (s + 1) = 3 * x s + 1) :
    ∀ t : ℕ,
      Real.log ((x t : ℝ) / H) / Real.log 2 -
        (Real.log ((x 0 : ℝ) / H) / Real.log 2 + (t : ℝ) * log2_3 -
          ((∑ s ∈ Finset.range t, a s : ℕ) : ℝ)) ≥ 0 ∧
      Real.log ((x t : ℝ) / H) / Real.log 2 -
        (Real.log ((x 0 : ℝ) / H) / Real.log 2 + (t : ℝ) * log2_3 -
          ((∑ s ∈ Finset.range t, a s : ℕ) : ℝ)) ≤
        (t : ℝ) / (3 * Real.log 2 * (H : ℝ))
  | 0 => by simp
  | t + 1 => by
    obtain ⟨ih_lo, ih_hi⟩ := collatz_log_telescope hH hx hstep t
    have hHR : (0 : ℝ) < H := by exact_mod_cast hH
    have hxt_pos : (0 : ℝ) < x t := by exact_mod_cast (lt_of_lt_of_le hH (hx t))
    have hxt1_pos : (0 : ℝ) < x (t + 1) := by exact_mod_cast (lt_of_lt_of_le hH (hx (t + 1)))
    have hstR : (2 : ℝ) ^ (a t) * (x (t + 1) : ℝ) = 3 * (x t : ℝ) + 1 := by
      exact_mod_cast hstep t
    have hstep_log :
        Real.log ((x (t + 1) : ℝ) / H) / Real.log 2 - Real.log ((x t : ℝ) / H) / Real.log 2 =
          log2_3 - (a t : ℝ) + Real.log (1 + 1 / (3 * (x t : ℝ))) / Real.log 2 := by
      have hdiv : (x (t + 1) : ℝ) / (x t : ℝ) =
          (3 * (1 + 1 / (3 * (x t : ℝ)))) / (2 : ℝ) ^ (a t) := by
        have h2ne : (2 : ℝ) ^ (a t) ≠ 0 := by positivity
        rw [div_eq_div_iff hxt_pos.ne' h2ne]
        have h1 : 3 * (1 + 1 / (3 * (x t : ℝ))) * (x t : ℝ) = 3 * (x t : ℝ) + 1 := by
          field_simp [hxt_pos.ne']
        linarith
      have hlog1 : Real.log ((x (t + 1) : ℝ) / H) - Real.log ((x t : ℝ) / H) =
          Real.log ((x (t + 1) : ℝ) / (x t : ℝ)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [hHR.ne', hxt_pos.ne']
      have hlog2 : Real.log ((x (t + 1) : ℝ) / (x t : ℝ)) =
          Real.log 3 + Real.log (1 + 1 / (3 * (x t : ℝ))) - (a t : ℝ) * Real.log 2 := by
        rw [hdiv, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlog2_ne : Real.log 2 ≠ 0 := log2_pos.ne'
      unfold log2_3
      rw [← sub_div, hlog1, hlog2]
      field_simp [hlog2_ne]
      ring
    have herr_lo : 0 ≤ Real.log (1 + 1 / (3 * (x t : ℝ))) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) log2_pos.le
    have herr_hi : Real.log (1 + 1 / (3 * (x t : ℝ))) / Real.log 2 ≤
        1 / (3 * Real.log 2 * (H : ℝ)) := by
      have hlog_le : Real.log (1 + 1 / (3 * (x t : ℝ))) ≤ 1 / (3 * (x t : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x t : ℝ)) by positivity)
        linarith
      have hxge : (H : ℝ) ≤ (x t : ℝ) := by exact_mod_cast hx t
      have hinv_le : 1 / (3 * (x t : ℝ)) ≤ 1 / (3 * (H : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h1 : Real.log (1 + 1 / (3 * (x t : ℝ))) / Real.log 2 ≤
          (1 / (3 * (H : ℝ))) / Real.log 2 :=
        div_le_div_of_nonneg_right (le_trans hlog_le hinv_le) log2_pos.le
      have h2 : (1 / (3 * (H : ℝ))) / Real.log 2 = 1 / (3 * Real.log 2 * (H : ℝ)) := by
        field_simp [log2_pos.ne', hHR.ne']
      linarith
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hsplit_rhs : ((t : ℝ) + 1) / (3 * Real.log 2 * (H : ℝ)) =
        (t : ℝ) / (3 * Real.log 2 * (H : ℝ)) + 1 / (3 * Real.log 2 * (H : ℝ)) := add_div _ _ _
    rw [hsplit_rhs]
    constructor <;> linarith

lemma subdyadic_carry_lt_one {H U r : ℕ} (hH : 30 ≤ H) (hU : 10 * U ≤ 19 * H)
    (h7r : 7 * r < H) (hHU : H ≤ U) :
    Real.log ((U : ℝ) / H) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * (H : ℝ)) < 1 := by
  have hHpos : 0 < H := by omega
  have hUpos : 0 < U := by omega
  have hlog_le : Real.log ((U : ℝ) / H) / Real.log 2 ≤ 13 / 14 :=
    log_div_le_of_pow_lt (p := 19) (q := 10) (a := 13) (b := 14)
      hHpos hUpos (by norm_num) (by norm_num) (by norm_num) hU (by norm_num)
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have h7rR : (7 : ℝ) * (r : ℝ) < (H : ℝ) := by exact_mod_cast h7r
  have hcarry : (r : ℝ) / (3 * Real.log 2 * (H : ℝ)) < 1 / 14 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [three_mul_log2_gt_two, hHR, h7rR]
  linarith

/-- **Universal Sturmian Trajectory Word-Count Theorem:**
For ANY family of `r`-step Collatz trajectories indexed by `S` that remain inside a sub-dyadic
band `[H, U]` with `30 ≤ H`, `10 * U ≤ 19 * H`, `7 * r < H`, if their `r`-step exponent words
are pairwise distinct on `S`, then `S.card ≤ r + 1`. -/
theorem sturmian_trajectory_card_le {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℕ → ℕ) (a : ι → ℕ → ℕ) {H U r : ℕ}
    (hH : 30 ≤ H) (hU : 10 * U ≤ 19 * H) (h7r : 7 * r < H)
    (hstay : ∀ i ∈ S, ∀ t ≤ r, H ≤ x i t ∧ x i t ≤ U)
    (hstep : ∀ i ∈ S, ∀ t < r, 2 ^ (a i t) * x i (t + 1) = 3 * x i t + 1)
    (hinj : Set.InjOn (fun i => (List.range r).map (a i)) (S : Set ι)) :
    S.card ≤ r + 1 := by
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    have hHU : H ≤ U := le_trans (hstay i₀ hi₀ 0 (Nat.zero_le r)).1 (hstay i₀ hi₀ 0 (Nat.zero_le r)).2
    have hW := subdyadic_carry_lt_one hH hU h7r hHU
    have hHpos : 0 < H := by omega
    have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
    set δ : ℝ := (r : ℝ) / (3 * Real.log 2 * (H : ℝ))
    have hδ_nn : 0 ≤ δ := by positivity
    let u : ι → ℝ := fun i => Real.log ((x i 0 : ℝ) / H) / Real.log 2 + δ
    apply sturmian_floor_card_le S u a r log2_3
    · intro i hi
      have h0 := hstay i hi 0 (Nat.zero_le r)
      have h0ge : (1 : ℝ) ≤ (x i 0 : ℝ) / H := by
        rw [one_le_div hHR]; exact_mod_cast h0.1
      have h0le : (x i 0 : ℝ) / H ≤ (U : ℝ) / H :=
        div_le_div_of_nonneg_right (by exact_mod_cast h0.2) hHR.le
      have hlog_ge : 0 ≤ Real.log ((x i 0 : ℝ) / H) / Real.log 2 :=
        div_nonneg (Real.log_nonneg h0ge) log2_pos.le
      have hlog_le : Real.log ((x i 0 : ℝ) / H) / Real.log 2 ≤ Real.log ((U : ℝ) / H) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h0le) log2_pos.le
      exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
    · intro i hi t ht
      have ht_le : t ≤ r := (Finset.mem_Icc.mp ht).2
      -- Extend x i, a i beyond r by constant / dummy steps so collatz_log_telescope applies cleanly
      -- Actually, do direct induction up to t ≤ r!
      have htel : ∀ m ≤ r,
          0 ≤ Real.log ((x i m : ℝ) / H) / Real.log 2 -
            (Real.log ((x i 0 : ℝ) / H) / Real.log 2 + (m : ℝ) * log2_3 -
              ((∑ s ∈ Finset.range m, a i s : ℕ) : ℝ)) ∧
          Real.log ((x i m : ℝ) / H) / Real.log 2 -
            (Real.log ((x i 0 : ℝ) / H) / Real.log 2 + (m : ℝ) * log2_3 -
              ((∑ s ∈ Finset.range m, a i s : ℕ) : ℝ)) ≤
            (m : ℝ) / (3 * Real.log 2 * (H : ℝ)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hmr
          obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
          have hxm := hstay i hi m (by omega)
          have hxm1 := hstay i hi (m + 1) hmr
          have hxm_pos : (0 : ℝ) < x i m := by exact_mod_cast (lt_of_lt_of_le hHpos hxm.1)
          have hxm1_pos : (0 : ℝ) < x i (m + 1) := by exact_mod_cast (lt_of_lt_of_le hHpos hxm1.1)
          have hstR : (2 : ℝ) ^ (a i m) * (x i (m + 1) : ℝ) = 3 * (x i m : ℝ) + 1 := by
            exact_mod_cast hstep i hi m (by omega)
          have hstep_log :
              Real.log ((x i (m + 1) : ℝ) / H) / Real.log 2 - Real.log ((x i m : ℝ) / H) / Real.log 2 =
                log2_3 - (a i m : ℝ) + Real.log (1 + 1 / (3 * (x i m : ℝ))) / Real.log 2 := by
            have hdiv : (x i (m + 1) : ℝ) / (x i m : ℝ) =
                (3 * (1 + 1 / (3 * (x i m : ℝ)))) / (2 : ℝ) ^ (a i m) := by
              have h2ne : (2 : ℝ) ^ (a i m) ≠ 0 := by positivity
              rw [div_eq_div_iff hxm_pos.ne' h2ne]
              have h1 : 3 * (1 + 1 / (3 * (x i m : ℝ))) * (x i m : ℝ) = 3 * (x i m : ℝ) + 1 := by
                field_simp [hxm_pos.ne']
              linarith
            have hlog1 : Real.log ((x i (m + 1) : ℝ) / H) - Real.log ((x i m : ℝ) / H) =
                Real.log ((x i (m + 1) : ℝ) / (x i m : ℝ)) := by
              rw [← Real.log_div (by positivity) (by positivity)]
              congr 1; field_simp [hHR.ne', hxm_pos.ne']
            have hlog2 : Real.log ((x i (m + 1) : ℝ) / (x i m : ℝ)) =
                Real.log 3 + Real.log (1 + 1 / (3 * (x i m : ℝ))) - (a i m : ℝ) * Real.log 2 := by
              rw [hdiv, Real.log_div (by positivity) (by positivity),
                Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            unfold log2_3
            rw [← sub_div, hlog1, hlog2]
            field_simp [log2_pos.ne']
            ring
          have herr_lo : 0 ≤ Real.log (1 + 1 / (3 * (x i m : ℝ))) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) log2_pos.le
          have herr_hi : Real.log (1 + 1 / (3 * (x i m : ℝ))) / Real.log 2 ≤
              1 / (3 * Real.log 2 * (H : ℝ)) := by
            have hlog_le : Real.log (1 + 1 / (3 * (x i m : ℝ))) ≤ 1 / (3 * (x i m : ℝ)) := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x i m : ℝ)) by positivity)
              linarith
            have hxge : (H : ℝ) ≤ (x i m : ℝ) := by exact_mod_cast hxm.1
            have hinv_le : 1 / (3 * (x i m : ℝ)) ≤ 1 / (3 * (H : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            have h1 := div_le_div_of_nonneg_right (le_trans hlog_le hinv_le) log2_pos.le
            have h2 : (1 / (3 * (H : ℝ))) / Real.log 2 = 1 / (3 * Real.log 2 * (H : ℝ)) := by
              field_simp [log2_pos.ne', hHR.ne']
            linarith
          rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
          have hsplit_rhs : ((m : ℝ) + 1) / (3 * Real.log 2 * (H : ℝ)) =
              (m : ℝ) / (3 * Real.log 2 * (H : ℝ)) + 1 / (3 * Real.log 2 * (H : ℝ)) := add_div _ _ _
          rw [hsplit_rhs]
          constructor <;> linarith
      obtain ⟨ht_lo, ht_hi⟩ := htel t ht_le
      have hmt_le_δ : (t : ℝ) / (3 * Real.log 2 * (H : ℝ)) ≤ δ :=
        div_le_div_of_nonneg_right (by exact_mod_cast ht_le) (by positivity)
      have hxt := hstay i hi t ht_le
      have hxt_ge : 0 ≤ Real.log ((x i t : ℝ) / H) / Real.log 2 :=
        div_nonneg (Real.log_nonneg ((one_le_div hHR).mpr (by exact_mod_cast hxt.1))) log2_pos.le
      have hxt_pos : (0 : ℝ) < x i t := by exact_mod_cast (lt_of_lt_of_le hHpos hxt.1)
      have hxt_le : Real.log ((x i t : ℝ) / H) / Real.log 2 ≤ Real.log ((U : ℝ) / H) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos hxt_pos hHR) (div_le_div_of_nonneg_right (by exact_mod_cast hxt.2) hHR.le))
          log2_pos.le
      dsimp only [u]
      constructor <;> linarith
    · exact hinj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Helper: `7 * r < H` automatically whenever `30 ≤ H` and `2 * 3^(r-1) ≤ H` (for `r ≥ 1`). -/
lemma seven_mul_lt_of_three_pow {H r : ℕ} (hH : 30 ≤ H) (h3 : 0 < r → 2 * 3 ^ (r - 1) ≤ H) :
    7 * r < H := by
  have h5 : ∀ m : ℕ, 5 ≤ m → 7 * m < 2 * 3 ^ (m - 1) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm
      by_cases hm5 : m = 4
      · subst hm5; norm_num
      · have ih' := ih (by omega)
        have hpow : 3 ^ (m + 1 - 1) = 3 * 3 ^ (m - 1) := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]; omega
  by_cases hr : r ≤ 4
  · omega
  · exact lt_of_lt_of_le (h5 r (by omega)) (h3 (by omega))

/-- **Pillar 2 — Zero-Certificate Sturmian Band Occupation Theorem for Cycles:**
For any primitive positive integral Collatz cycle word `w` and ANY sub-dyadic band `[H, U]` with
`30 ≤ H`, `10 * U ≤ 19 * H`, `U - H < 2 * 3 ^ r`, and `7 * r < H`:
`inBand.card ≤ entrances * r + (r + 1)`. -/
theorem sturmian_cycle_band_occupation_le
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {H U r : ℕ} (hH : 30 ≤ H) (hU : 10 * U ≤ 19 * H)
    (hgap : U - H < 2 * 3 ^ r) (h7r : 7 * r < H) :
    ((Finset.range w.length).filter (fun i => H ≤ rotVal w i ∧ rotVal w i ≤ U)).card ≤
      ((Finset.range w.length).filter (fun i =>
        ¬(H ≤ rotVal w i ∧ rotVal w i ≤ U) ∧ (H ≤ rotVal w (i + 1) ∧ rotVal w (i + 1) ≤ U))).card * r +
      (r + 1) := by
  classical
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  let inB : ℕ → Prop := fun i => H ≤ rotVal w i ∧ rotVal w i ≤ U
  let inBand := (Finset.range w.length).filter inB
  let entrances := (Finset.range w.length).filter (fun i => ¬inB i ∧ inB (i + 1))
  let surv := (Finset.range w.length).filter (fun s => ∀ t ≤ r, inB (s + t))
  let shifted := (Finset.range w.length).filter (fun i =>
    ∃ t < r, ∃ e ∈ entrances, i = (e + 1 + t) % w.length)
  -- Every index in `inBand` either comes within `r` steps of an entrance or ends a surviving `r`-run
  have hcov : inBand.card ≤ shifted.card + surv.card := by
    let hitSurv := surv.image (fun s => (s + r) % w.length)
    have hsub : inBand ⊆ shifted ∪ hitSurv := by
      intro i hi
      have hi_lt : i < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi_in : inB i := (Finset.mem_filter.mp hi).2
      let m := i + r * w.length
      have hm_mod : m % w.length = i := by
        dsimp only [m]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt]
      have hinB_mod : ∀ n, inB (n % w.length) ↔ inB n := by
        intro n; dsimp only [inB]; rw [rotVal_mod]
      by_cases hall : ∀ t ≤ r, inB (m - t)
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(m - r) % w.length, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hkpos), ?_⟩
          intro t ht
          have hmod_eq : ((m - r) % w.length + t) % w.length = (m - (r - t)) % w.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; dsimp only [m]; have : r ≤ r * w.length := Nat.le_mul_of_pos_right r hkpos; omega
          rw [← hinB_mod, hmod_eq, hinB_mod]
          exact hall (r - t) (by omega)
        · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show m - r + r = m by dsimp only [m]; have := Nat.le_mul_of_pos_right r hkpos; omega, hm_mod]
      · apply Finset.mem_union_left
        push Not at hall
        let t₀ := Nat.find hall
        have ht₀_spec : t₀ ≤ r ∧ ¬inB (m - t₀) := Nat.find_spec hall
        have ht₀_pos : 0 < t₀ := by
          by_contra h0
          have ht0 : t₀ = 0 := by omega
          rw [ht0, Nat.sub_zero] at ht₀_spec
          exact ht₀_spec.2 ((hinB_mod m).mp (by rwa [hm_mod]))
        have hprev_in : inB (m - (t₀ - 1)) := by
          by_contra hnot
          have := Nat.find_min hall (show t₀ - 1 < t₀ by omega)
          exact this ⟨by omega, hnot⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, t₀ - 1, by omega, (m - t₀) % w.length, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hkpos), ?_, ?_⟩
          · rw [hinB_mod]; exact ht₀_spec.2
          · have h1 : ((m - t₀) % w.length + 1) % w.length = (m - (t₀ - 1)) % w.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; dsimp only [m]; have : r ≤ r * w.length := Nat.le_mul_of_pos_right r hkpos; omega
            rw [← hinB_mod, h1, hinB_mod]; exact hprev_in
        · rw [← hm_mod]
          have h1 : ((m - t₀) % w.length + 1 + (t₀ - 1)) % w.length = m % w.length := by
            rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; dsimp only [m]; have : r ≤ r * w.length := Nat.le_mul_of_pos_right r hkpos; omega
          exact h1.symm
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le shifted hitSurv
    have hc3 : hitSurv.card ≤ surv.card := Finset.card_image_le
    omega
  -- Bound `shifted.card ≤ entrances.card * r`
  have hshift_le : shifted.card ≤ entrances.card * r := by
    let pairs := entrances ×ˢ Finset.range r
    have hsub : shifted ⊆ pairs.image (fun p => (p.1 + 1 + p.2) % w.length) := by
      intro i hi
      obtain ⟨_, t, ht, e, he, rfl⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_image.mpr ⟨(e, t), Finset.mem_product.mpr ⟨he, Finset.mem_range.mpr ht⟩, rfl⟩
    calc shifted.card ≤ (pairs.image (fun p => (p.1 + 1 + p.2) % w.length)).card := Finset.card_le_card hsub
      _ ≤ pairs.card := Finset.card_image_le
      _ = entrances.card * r := by simp [pairs]
  -- Bound `surv.card ≤ r + 1` via `sturmian_trajectory_card_le` + `segWord_inj_on_band`
  have hsurv_le : surv.card ≤ r + 1 := by
    apply sturmian_trajectory_card_le surv
      (fun s t => rotVal w (s + t)) (fun s t => w.getD ((s + t) % w.length) 0) hH hU h7r
    · intro s hs t ht
      exact (Finset.mem_filter.mp hs).2 t ht
    · intro s _ t _
      have := rotVal_step hw hd hden (s + t)
      simpa [Nat.add_assoc] using this
    · intro s₁ hs₁ s₂ hs₂ hword
      have hseg : segWord w s₁ r = segWord w s₂ r := hword
      have hb₁ := (Finset.mem_filter.mp hs₁).2 r le_rfl
      have hb₂ := (Finset.mem_filter.mp hs₂).2 r le_rfl
      have hrot := segWord_inj_on_band hw ha hd hden hgap hb₁ hb₂ hseg
      have hmod := hprim ((s₁ + r) % w.length) (Nat.mod_lt _ hkpos)
        ((s₂ + r) % w.length) (Nat.mod_lt _ hkpos) (by simpa [rotVal_mod] using hrot)
      have h1 : s₁ < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
      have h2 : s₂ < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
      -- Cancel `+ r` modulo `w.length`
      have hsub1 : (s₁ + r) % w.length = (s₂ + r) % w.length := hmod
      have h3 : (s₁ + r + (w.length - r % w.length)) % w.length =
          (s₂ + r + (w.length - r % w.length)) % w.length := by
        rw [Nat.add_mod (s₁ + r), hsub1, ← Nat.add_mod (s₂ + r)]
      have hsimp : ∀ s < w.length, (s + r + (w.length - r % w.length)) % w.length = s := by
        intro s hs
        rw [Nat.add_assoc, Nat.add_mod s]
        have hzero : (r + (w.length - r % w.length)) % w.length = 0 := by
          have hlt : r % w.length < w.length := Nat.mod_lt r hkpos
          have hdiv := Nat.div_add_mod r w.length
          have hmul : r + (w.length - r % w.length) = w.length * (r / w.length + 1) := by
            rw [mul_add, mul_one]; omega
          rw [hmul, Nat.mul_mod_right]
        rw [hzero, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hs]
      rw [hsimp s₁ h1, hsimp s₂ h2] at h3
      exact h3
  change inBand.card ≤ entrances.card * r + (r + 1)
  omega

/-! ### Section 3: Sharp optimal sub-dyadic multi-shell bounds and Rhin stretched-exponential peak -/

/-- Exact rational sub-dyadic shell predicate: `(19/10)^j * lo ≤ x < (19/10)^(j+1) * lo`. -/
def subShellPred (lo j x : ℕ) : Prop :=
  19 ^ j * lo ≤ 10 ^ j * x ∧ 10 ^ (j + 1) * x < 19 ^ (j + 1) * lo

instance (lo j x : ℕ) : Decidable (subShellPred lo j x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Number of macro-entrances of cycle `w` into the `j`-th sub-dyadic shell. -/
def subShellEntrances (w : List ℕ) (lo j : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    ¬subShellPred lo j (rotVal w i) ∧ subShellPred lo j (rotVal w (i + 1)))).card

/-- Exact endpoints `[L_j, U_j]` of the `j`-th sub-dyadic shell. -/
def subShellLo (lo j : ℕ) : ℕ := (19 ^ j * lo + 10 ^ j - 1) / 10 ^ j
def subShellHi (lo j : ℕ) : ℕ := (19 ^ (j + 1) * lo - 1) / 10 ^ (j + 1)

lemma subShellPred_iff_bounds {lo j x : ℕ} (hlo : 1 ≤ lo) :
    subShellPred lo j x ↔ subShellLo lo j ≤ x ∧ x ≤ subShellHi lo j := by
  unfold subShellPred subShellLo subShellHi
  have h10 : 0 < 10 ^ j := by positivity
  have h10' : 0 < 10 ^ (j + 1) := by positivity
  have h19 : 1 ≤ 19 ^ (j + 1) * lo := by
    have : 1 ≤ 19 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.div_le_iff_le_mul_add_pred h10]; omega
    · rw [Nat.le_div_iff_mul_le h10', mul_comm]; omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.div_le_iff_le_mul_add_pred h10] at h1; omega
    · rw [Nat.le_div_iff_mul_le h10', mul_comm] at h2; omega

lemma subShell_ratio_and_width {lo j : ℕ} (hlo : 30 ≤ lo) :
    lo ≤ subShellLo lo j ∧
      10 * subShellHi lo j < 19 * subShellLo lo j ∧
      subShellHi lo j - subShellLo lo j < 2 ^ j * lo := by
  have h10 : 0 < 10 ^ j := by positivity
  have h10' : 0 < 10 ^ (j + 1) := by positivity
  have h19 : 1 ≤ 19 ^ (j + 1) * lo := by
    have : 1 ≤ 19 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hL_ge : 19 ^ j * lo ≤ 10 ^ j * subShellLo lo j := by
    have hrem : 19 ^ j * lo + 10 ^ j - 1 < 10 ^ j * subShellLo lo j + 10 ^ j := by
      unfold subShellLo
      have hdm := Nat.div_add_mod (19 ^ j * lo + 10 ^ j - 1) (10 ^ j)
      have hml := Nat.mod_lt (19 ^ j * lo + 10 ^ j - 1) h10
      omega
    omega
  have hU_lt : 10 ^ (j + 1) * subShellHi lo j < 19 ^ (j + 1) * lo := by
    unfold subShellHi
    have hdm := Nat.div_add_mod (19 ^ (j + 1) * lo - 1) (10 ^ (j + 1))
    omega
  have hlo_le : lo ≤ subShellLo lo j := by
    have hpow : 10 ^ j ≤ 19 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have h1 : 10 ^ j * lo ≤ 10 ^ j * subShellLo lo j := le_trans (Nat.mul_le_mul_right lo hpow) hL_ge
    exact Nat.le_of_mul_le_mul_left h1 h10
  have hrat : 10 * subShellHi lo j < 19 * subShellLo lo j := by
    have h1 : 10 ^ j * (10 * subShellHi lo j) < 10 ^ j * (19 * subShellLo lo j) := by
      have hA : 10 ^ j * (10 * subShellHi lo j) = 10 ^ (j + 1) * subShellHi lo j := by
        rw [pow_succ]; ring
      have hB : 19 ^ (j + 1) * lo = 19 * (19 ^ j * lo) := by rw [pow_succ]; ring
      have hC : 19 * (19 ^ j * lo) ≤ 19 * (10 ^ j * subShellLo lo j) := Nat.mul_le_mul_left 19 hL_ge
      have hD : 19 * (10 ^ j * subShellLo lo j) = 10 ^ j * (19 * subShellLo lo j) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hwidth : subShellHi lo j - subShellLo lo j < 2 ^ j * lo := by
    have h1 : 10 ^ (j + 1) * (subShellHi lo j - subShellLo lo j) < 10 ^ (j + 1) * (2 ^ j * lo) := by
      have hL10 : 10 * (19 ^ j * lo) ≤ 10 ^ (j + 1) * subShellLo lo j := by
        have := Nat.mul_le_mul_left 10 hL_ge
        rw [show 10 * (10 ^ j * subShellLo lo j) = 10 ^ (j + 1) * subShellLo lo j by
          rw [pow_succ]; ring] at this
        exact this
      have hdiff_mul : 10 ^ (j + 1) * (subShellHi lo j - subShellLo lo j) =
          10 ^ (j + 1) * subShellHi lo j - 10 ^ (j + 1) * subShellLo lo j := Nat.mul_sub_left_distrib _ _ _
      have h9 : 19 ^ (j + 1) * lo = 10 * (19 ^ j * lo) + 9 * 19 ^ j * lo := by
        rw [pow_succ]; ring
      have h19_le_20 : 19 ^ j ≤ 20 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have h20 : 10 * 20 ^ j * lo = 10 ^ (j + 1) * (2 ^ j * lo) := by
        rw [show (20 : ℕ) = 10 * 2 by norm_num, mul_pow, pow_succ]; ring
      have h9lt : 9 * 19 ^ j * lo < 10 * 20 ^ j * lo := by
        have hpos : 0 < 19 ^ j * lo := by positivity
        nlinarith
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  exact ⟨hlo_le, hrat, hwidth⟩

/-- **Flagship Unconditional Theorem 2 (Optimal Arbitrary-Span Sub-Dyadic Multi-Shell Theorem):**
With **zero** upper bound on `xMax` and **zero** external hypotheses, for any primitive positive
integral cycle word `w` with `30 ≤ lo`, `∀ i, lo ≤ rotVal w i`, and spanning `J ≥ 1` sub-dyadic
shells (`∀ i < w.length, 10 ^ J * rotVal w i < 19 ^ J * lo`), there exists `r₀` with
`3 ^ r₀ ≤ 2 * lo` satisfying BOTH:
1. the optimal `O(log lo / lo)` Eliahou log-defect bound (eliminating `StripPackingGapFree`'s `lo^(1/18)` loss), and
2. the polylogarithmic cycle-length bound `w.length ≤ ∑_{j<J} ((r₀ + j) * E_j + (r₀ + j + 1))`. -/
theorem cycle_subdyadic_shells_le
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo J : ℕ} (hlo : 30 ≤ lo) (hJ : 1 ≤ J) (hmin : ∀ i, lo ≤ rotVal w i)
    (htop : ∀ i < w.length, 10 ^ J * rotVal w i < 19 ^ J * lo) :
    ∃ r₀ : ℕ, 3 ^ r₀ ≤ 2 * lo ∧
      ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
        (1 / (3 * (lo : ℝ))) *
          (∑ j ∈ Finset.range J,
            ((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) / (19 / 10 : ℝ) ^ j) +
        ((r₀ + 2 : ℕ) : ℝ) / (lo : ℝ)) ∧
      (w.length ≤
        ∑ j ∈ Finset.range J, ((r₀ + j) * subShellEntrances w lo j + (r₀ + j + 1))) := by
  classical
  have hlo_pos : 0 < lo := by omega
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo_pos
  obtain ⟨r₀, hr0_gt, hr0_min⟩ := exists_min_three_pow lo
  have h3r0 : 3 ^ r₀ ≤ 2 * lo := by
    cases r₀ with
    | zero => omega
    | succ m =>
      have h1 := hr0_min (Nat.succ_pos m)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h1
      omega
  refine ⟨r₀, h3r0, ?_⟩
  let inShell (j : ℕ) : Finset ℕ := (Finset.range w.length).filter (fun i => subShellPred lo j (rotVal w i))
  have hcov : Finset.range w.length = (Finset.range J).biUnion inShell := by
    ext i
    rw [Finset.mem_biUnion]
    constructor
    · intro hi
      have hi_lt : i < w.length := Finset.mem_range.mp hi
      have hexj : ∃ j, 10 ^ (j + 1) * rotVal w i < 19 ^ (j + 1) * lo :=
        ⟨J - 1, by rw [Nat.sub_add_cancel hJ]; exact htop i hi_lt⟩
      let j := Nat.find hexj
      have hj_lt : 10 ^ (j + 1) * rotVal w i < 19 ^ (j + 1) * lo := Nat.find_spec hexj
      have hj_J : j < J := by
        have hle : j ≤ J - 1 := Nat.find_min' hexj (by rw [Nat.sub_add_cancel hJ]; exact htop i hi_lt)
        omega
      have hj_ge : 19 ^ j * lo ≤ 10 ^ j * rotVal w i := by
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · rw [hj0]; simpa using hmin i
        · have hnot := Nat.find_min hexj (Nat.sub_lt hjpos Nat.one_pos)
          have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
          rw [hsub] at hnot
          omega
      exact ⟨j, Finset.mem_range.mpr hj_J, Finset.mem_filter.mpr ⟨hi, hj_ge, hj_lt⟩⟩
    · rintro ⟨_, _, hj_mem⟩
      exact (Finset.mem_filter.mp hj_mem).1
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) inShell := by
    intro j₁ _ j₂ _ hne
    change Disjoint (inShell j₁) (inShell j₂)
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hb1 := (Finset.mem_filter.mp h1).2
    have hb2 := (Finset.mem_filter.mp h2).2
    have hstep : ∀ a b, a < b → subShellPred lo a (rotVal w i) → ¬subShellPred lo b (rotVal w i) := by
      intro a b hab ha_p hb_p
      have h1' := ha_p.2
      have h2' := hb_p.1
      -- (19/10)^(a+1) ≤ (19/10)^b
      have hpow : 10 ^ b * 19 ^ (a + 1) ≤ 10 ^ (a + 1) * 19 ^ b := by
        have h10 : 10 ^ b = 10 ^ (a + 1) * 10 ^ (b - (a + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h19 : 19 ^ b = 19 ^ (a + 1) * 19 ^ (b - (a + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [h10, h19]
        have h10_19 : 10 ^ (b - (a + 1)) ≤ 19 ^ (b - (a + 1)) := Nat.pow_le_pow_left (by norm_num) _
        calc 10 ^ (a + 1) * 10 ^ (b - (a + 1)) * 19 ^ (a + 1)
            = 10 ^ (a + 1) * 19 ^ (a + 1) * 10 ^ (b - (a + 1)) := by ring
          _ ≤ 10 ^ (a + 1) * 19 ^ (a + 1) * 19 ^ (b - (a + 1)) := Nat.mul_le_mul_left _ h10_19
          _ = 10 ^ (a + 1) * (19 ^ (a + 1) * 19 ^ (b - (a + 1))) := by ring
      have hlt1 : 10 ^ b * (10 ^ (a + 1) * rotVal w i) < 10 ^ b * (19 ^ (a + 1) * lo) :=
        Nat.mul_lt_mul_of_pos_left h1' (by positivity)
      have hle2 : 10 ^ (a + 1) * (19 ^ b * lo) ≤ 10 ^ (a + 1) * (10 ^ b * rotVal w i) :=
        Nat.mul_le_mul_left _ h2'
      have hle3 : 10 ^ b * (19 ^ (a + 1) * lo) ≤ 10 ^ (a + 1) * (19 ^ b * lo) := by
        calc 10 ^ b * (19 ^ (a + 1) * lo) = (10 ^ b * 19 ^ (a + 1)) * lo := by ring
          _ ≤ (10 ^ (a + 1) * 19 ^ b) * lo := Nat.mul_le_mul_right lo hpow
          _ = 10 ^ (a + 1) * (19 ^ b * lo) := by ring
      have heq : 10 ^ b * (10 ^ (a + 1) * rotVal w i) = 10 ^ (a + 1) * (10 ^ b * rotVal w i) := by ring
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstep j₁ j₂ hlt hb1 hb2
    · exact hstep j₂ j₁ hgt hb2 hb1
  -- Per-shell Sturmian occupation bound: (inShell j).card ≤ (r₀ + j) * E_j + (r₀ + j + 1)
  have hshell_card : ∀ j ∈ Finset.range J,
      (inShell j).card ≤ (r₀ + j) * subShellEntrances w lo j + (r₀ + j + 1) := by
    intro j _
    let Lj := subShellLo lo j
    let Uj := subShellHi lo j
    obtain ⟨hLj_ge_lo, hrat, hwidth⟩ := subShell_ratio_and_width (lo := lo) (j := j) hlo
    have hLj_ge : 30 ≤ Lj := le_trans hlo hLj_ge_lo
    obtain ⟨rj, hrj_gt, hrj_min⟩ := exists_min_three_pow (Uj - Lj)
    have hrj_le : rj ≤ r₀ + j := by
      by_contra hgt
      have h1 := hrj_min (by omega)
      have h2 : 3 ^ (r₀ + j) ≤ 3 ^ (rj - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have h4 : 2 ^ j * lo < 2 * 3 ^ (r₀ + j) := by
        rw [pow_add]
        calc 2 ^ j * lo < 2 ^ j * (2 * 3 ^ r₀) := Nat.mul_lt_mul_of_pos_left hr0_gt (by positivity)
          _ ≤ 3 ^ j * (2 * 3 ^ r₀) := Nat.mul_le_mul_right _ h3
          _ = 2 * (3 ^ r₀ * 3 ^ j) := by ring
      omega
    have h7r : 7 * rj < Lj := seven_mul_lt_of_three_pow hLj_ge (fun hrj_pos => by
      have h1 := hrj_min hrj_pos
      omega)
    have hocc := sturmian_cycle_band_occupation_le hw ha hd hden hprim hLj_ge (le_of_lt hrat) hrj_gt h7r
    have hiff : ∀ i, (Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj) ↔ subShellPred lo j (rotVal w i) :=
      fun i => (subShellPred_iff_bounds (by omega)).symm
    have hin_eq : ((Finset.range w.length).filter (fun i => Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj)).card =
        (inShell j).card := by
      congr 1; ext i; simp only [Finset.mem_filter, inShell, hiff]
    have hent_eq : ((Finset.range w.length).filter (fun i =>
        ¬(Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj) ∧ (Lj ≤ rotVal w (i + 1) ∧ rotVal w (i + 1) ≤ Uj))).card =
        subShellEntrances w lo j := by
      unfold subShellEntrances; congr 1; ext i; simp only [Finset.mem_filter, hiff]
    rw [hin_eq, hent_eq] at hocc
    calc (inShell j).card ≤ subShellEntrances w lo j * rj + (rj + 1) := hocc
      _ = rj * subShellEntrances w lo j + (rj + 1) := by ring
      _ ≤ (r₀ + j) * subShellEntrances w lo j + (r₀ + j + 1) := by nlinarith
  -- Part 2: Total length bound
  have hlen_le : w.length ≤ ∑ j ∈ Finset.range J, ((r₀ + j) * subShellEntrances w lo j + (r₀ + j + 1)) := by
    have hcard_eq : w.length = ∑ j ∈ Finset.range J, (inShell j).card := by
      have := congrArg Finset.card hcov
      rw [Finset.card_range, Finset.card_biUnion hdisj] at this
      exact this
    rw [hcard_eq]
    exact Finset.sum_le_sum hshell_card
  -- Part 1: Optimal Eliahou log-defect bound via geometric series with q = 10/19
  have hdef_le :
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
        (1 / (3 * (lo : ℝ))) *
          (∑ j ∈ Finset.range J,
            ((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) / (19 / 10 : ℝ) ^ j) +
        ((r₀ + 2 : ℕ) : ℝ) / (lo : ℝ) := by
    have hsum_shells :
        ∑ i ∈ Finset.range w.length, 1 / (3 * (rotVal w i : ℝ)) ≤
          ∑ j ∈ Finset.range J, ((inShell j).card : ℝ) / (3 * ((19 / 10 : ℝ) ^ j * (lo : ℝ))) := by
      conv_lhs => rw [hcov]
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_le_sum
      intro j _
      calc ∑ i ∈ inShell j, 1 / (3 * (rotVal w i : ℝ))
          ≤ ∑ _i ∈ inShell j, 1 / (3 * ((19 / 10 : ℝ) ^ j * (lo : ℝ))) := by
              apply Finset.sum_le_sum
              intro i hi_mem
              have hge_nat : 19 ^ j * lo ≤ 10 ^ j * rotVal w i := (Finset.mem_filter.mp hi_mem).2.1
              have hge_R : (19 / 10 : ℝ) ^ j * (lo : ℝ) ≤ (rotVal w i : ℝ) := by
                rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                have : (19 : ℝ) ^ j * (lo : ℝ) ≤ (10 : ℝ) ^ j * (rotVal w i : ℝ) := by exact_mod_cast hge_nat
                linarith
              exact one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = ((inShell j).card : ℝ) / (3 * ((19 / 10 : ℝ) ^ j * (lo : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hterm_le : ∀ j ∈ Finset.range J,
        ((inShell j).card : ℝ) / (3 * ((19 / 10 : ℝ) ^ j * (lo : ℝ))) ≤
          (1 / (3 * (lo : ℝ))) * (((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) / (19 / 10 : ℝ) ^ j) +
          (1 / (3 * (lo : ℝ))) * (((r₀ + j + 1 : ℕ) : ℝ) * (10 / 19 : ℝ) ^ j) := by
      intro j hj
      have hcardR : ((inShell j).card : ℝ) ≤
          ((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) + ((r₀ + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast hshell_card j hj
      have hdiv := div_le_div_of_nonneg_right hcardR (show (0 : ℝ) ≤ 3 * ((19 / 10 : ℝ) ^ j * (lo : ℝ)) by positivity)
      have hsimp :
          (((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) + ((r₀ + j + 1 : ℕ) : ℝ)) /
            (3 * ((19 / 10 : ℝ) ^ j * (lo : ℝ))) =
          (1 / (3 * (lo : ℝ))) * (((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) / (19 / 10 : ℝ) ^ j) +
          (1 / (3 * (lo : ℝ))) * (((r₀ + j + 1 : ℕ) : ℝ) * (10 / 19 : ℝ) ^ j) := by
        have h19ne : (19 / 10 : ℝ) ^ j ≠ 0 := by positivity
        have hinv : (10 / 19 : ℝ) ^ j = 1 / (19 / 10 : ℝ) ^ j := by
          rw [← one_div_pow]; congr 1; norm_num
        rw [hinv]
        field_simp [hloR.ne', h19ne]
      linarith
    have htot := le_trans (cycle_log_gap_exact_sum hw hd hden)
      (le_trans hsum_shells (Finset.sum_le_sum hterm_le))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htot
    have htail :
        (1 / (3 * (lo : ℝ))) * (∑ j ∈ Finset.range J, ((r₀ + j + 1 : ℕ) : ℝ) * (10 / 19 : ℝ) ^ j) ≤
          ((r₀ + 2 : ℕ) : ℝ) / (lo : ℝ) := by
      have hsplit :
          ∑ j ∈ Finset.range J, ((r₀ + j + 1 : ℕ) : ℝ) * (10 / 19 : ℝ) ^ j =
            ((r₀ + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range J, (10 / 19 : ℝ) ^ j) +
              ∑ j ∈ Finset.range J, (j : ℝ) * (10 / 19 : ℝ) ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _; push_cast; ring
      have hg0 : ∑ j ∈ Finset.range J, (10 / 19 : ℝ) ^ j ≤ 19 / 9 := by
        have := geom_sum_le_inv (q := 10 / 19) (by norm_num) (by norm_num) J
        linarith
      have hg1 : ∑ j ∈ Finset.range J, (j : ℝ) * (10 / 19 : ℝ) ^ j ≤ 190 / 81 := by
        have := geom_lin_sum_le (q := 10 / 19) (by norm_num) (by norm_num) J
        linarith
      have hr0_nn : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
      have hnum_le : ∑ j ∈ Finset.range J, ((r₀ + j + 1 : ℕ) : ℝ) * (10 / 19 : ℝ) ^ j ≤
          3 * ((r₀ + 2 : ℕ) : ℝ) := by
        rw [hsplit]; push_cast; nlinarith
      have h1 := mul_le_mul_of_nonneg_left hnum_le (show (0 : ℝ) ≤ 1 / (3 * (lo : ℝ)) by positivity)
      have h2 : (1 / (3 * (lo : ℝ))) * (3 * ((r₀ + 2 : ℕ) : ℝ)) = ((r₀ + 2 : ℕ) : ℝ) / (lo : ℝ) := by
        field_simp [hloR.ne']
      linarith
    linarith
  exact ⟨hdef_le, hlen_le⟩

/-- **Uniform-Entrance Arbitrary-Span Corollary (Unconditional):**
If a primitive positive integral cycle word `w` spans `J ≥ 1` sub-dyadic shells above `lo ≥ 30`
and makes at most `E` entrances into each shell `j < J`, then:
1. `S log 2 - k log 3 ≤ (r₀ + 2) * (E + 1) / lo`, and
2. `w.length ≤ (E + 1) * J * (r₀ + J)`. -/
theorem cycle_subdyadic_max_entrances_le
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo J E : ℕ} (hlo : 30 ≤ lo) (hJ : 1 ≤ J) (hmin : ∀ i, lo ≤ rotVal w i)
    (htop : ∀ i < w.length, 10 ^ J * rotVal w i < 19 ^ J * lo)
    (hent : ∀ j < J, subShellEntrances w lo j ≤ E) :
    ∃ r₀ : ℕ, 3 ^ r₀ ≤ 2 * lo ∧
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
        ((r₀ + 2 : ℕ) : ℝ) * ((E + 1 : ℕ) : ℝ) / (lo : ℝ) ∧
      w.length ≤ (E + 1) * J * (r₀ + J) := by
  obtain ⟨r₀, h3r0, hdef, hlen⟩ := cycle_subdyadic_shells_le hw ha hd hden hprim hlo hJ hmin htop
  refine ⟨r₀, h3r0, ?_, ?_⟩
  · have hloR : (0 : ℝ) < lo := by exact_mod_cast (show 0 < lo by omega)
    have hsum_le :
        ∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) / (19 / 10 : ℝ) ^ j ≤
          3 * ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) := by
      have h1 :
          ∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (subShellEntrances w lo j : ℝ) / (19 / 10 : ℝ) ^ j ≤
            ∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (E : ℝ) * (10 / 19 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        have hE : (subShellEntrances w lo j : ℝ) ≤ E := by exact_mod_cast hent j (Finset.mem_range.mp hj)
        have hinv : (10 / 19 : ℝ) ^ j = 1 / (19 / 10 : ℝ) ^ j := by
          rw [← one_div_pow]; congr 1; norm_num
        rw [hinv, mul_one_div]
        gcongr
      have h2 :
          ∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (E : ℝ) * (10 / 19 : ℝ) ^ j =
            (E : ℝ) * ((r₀ : ℝ) * (∑ j ∈ Finset.range J, (10 / 19 : ℝ) ^ j) +
              ∑ j ∈ Finset.range J, (j : ℝ) * (10 / 19 : ℝ) ^ j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; push_cast; ring
      have hg0 : ∑ j ∈ Finset.range J, (10 / 19 : ℝ) ^ j ≤ 19 / 9 := by
        have := geom_sum_le_inv (q := 10 / 19) (by norm_num) (by norm_num) J; linarith
      have hg1 : ∑ j ∈ Finset.range J, (j : ℝ) * (10 / 19 : ℝ) ^ j ≤ 190 / 81 := by
        have := geom_lin_sum_le (q := 10 / 19) (by norm_num) (by norm_num) J; linarith
      have hr0_nn : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
      have hE_nn : (0 : ℝ) ≤ E := Nat.cast_nonneg E
      have hinner : (r₀ : ℝ) * (∑ j ∈ Finset.range J, (10 / 19 : ℝ) ^ j) +
          ∑ j ∈ Finset.range J, (j : ℝ) * (10 / 19 : ℝ) ^ j ≤ 3 * ((r₀ + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have h3 := mul_le_mul_of_nonneg_left hinner hE_nn
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (3 * (lo : ℝ)) by positivity)
    have hsimp : (1 / (3 * (lo : ℝ))) * (3 * ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ)) =
        ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) / (lo : ℝ) := by field_simp [hloR.ne']
    have hcomb : ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) / (lo : ℝ) + ((r₀ + 2 : ℕ) : ℝ) / (lo : ℝ) ≤
        ((r₀ + 2 : ℕ) : ℝ) * ((E + 1 : ℕ) : ℝ) / (lo : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hloR.le
      have hE_nn : (0 : ℝ) ≤ E := Nat.cast_nonneg E
      push_cast; linarith
    linarith
  · have hsum_j : ∑ j ∈ Finset.range J, (r₀ + j + 1) ≤ J * (r₀ + J) := by
      have h1 : ∀ j ∈ Finset.range J, r₀ + j + 1 ≤ r₀ + J := by
        intro j hj; have := Finset.mem_range.mp hj; omega
      calc ∑ j ∈ Finset.range J, (r₀ + j + 1) ≤ ∑ _j ∈ Finset.range J, (r₀ + J) := Finset.sum_le_sum h1
        _ = J * (r₀ + J) := by simp
    have hsum_e : ∑ j ∈ Finset.range J, ((r₀ + j) * subShellEntrances w lo j + (r₀ + j + 1)) ≤
        ∑ j ∈ Finset.range J, (E + 1) * (r₀ + j + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hE := hent j (Finset.mem_range.mp hj)
      nlinarith
    calc w.length ≤ ∑ j ∈ Finset.range J, (E + 1) * (r₀ + j + 1) := le_trans hlen hsum_e
      _ = (E + 1) * ∑ j ∈ Finset.range J, (r₀ + j + 1) := by rw [← Finset.mul_sum]
      _ ≤ (E + 1) * (J * (r₀ + J)) := Nat.mul_le_mul_left _ hsum_j
      _ = (E + 1) * J * (r₀ + J) := by ring

/-- **Flagship Theorem 3 (Stretched-Exponential Peak / Macro-Oscillation Lower Bound under Rhin):**
Under `PeriodicRank.RhinTwoLogBound`, for ANY nontrivial primitive positive integral Collatz cycle
word `w` with achieved minimum `lo` spanning `J ≥ 1` sub-dyadic shells and making at most `E`
entrances into each shell:
`lo < 484 * (r₀ + 2) * (E + 1) ^ 15 * (J * (r₀ + J)) ^ 14` with `3 ^ r₀ ≤ 2 * lo`.
In particular, bounded-entrance cycles require stretched-exponential peak height
`J ≥ c * lo^(1/29)` (`xMax ≥ (19/10)^(c * lo^(1/29))`), and polynomial-span cycles require
`E ≥ c * lo^(1/15) / (log lo)^2` macro-entrances in some single sub-dyadic shell. -/
theorem cycle_stretched_exp_peak_of_rhin (hrhin : PeriodicRank.RhinTwoLogBound)
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    (hnt : cycleRoot w ≠ 1)
    {lo J E : ℕ} (hJ : 1 ≤ J) (hmin : ∀ i, lo ≤ rotVal w i) (hach : ∃ i, rotVal w i = lo)
    (htop : ∀ i < w.length, 10 ^ J * rotVal w i < 19 ^ J * lo)
    (hent : ∀ j < J, subShellEntrances w lo j ≤ E) :
    ∃ r₀ : ℕ, 3 ^ r₀ ≤ 2 * lo ∧
      lo < 484 * (r₀ + 2) * (E + 1) ^ 15 * (J * (r₀ + J)) ^ 14 := by
  have hlo : 1193 ≤ lo := by
    by_contra hlt
    exact hnt (no_nontrivial_cycle_min_le_1192 hw ha hd hden hmin hach (by omega))
  obtain ⟨r₀, h3r0, hdef, hlen⟩ :=
    cycle_subdyadic_max_entrances_le hw ha hd hden hprim (by omega) hJ hmin htop hent
  refine ⟨r₀, h3r0, ?_⟩
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have h3lt2 : (3 : ℝ) ^ w.length < (2 : ℝ) ^ w.sum := by
    have : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum := sub_pos.mp hd
    exact_mod_cast this
  have hΛpos : 0 < (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
    have := Real.log_lt_log (by positivity) h3lt2
    rw [Real.log_pow, Real.log_pow] at this; linarith
  have hrh := hrhin w.length hkpos (w.sum : ℤ)
  simp only [Int.cast_natCast, abs_of_pos hΛpos] at hrh
  have hk1 : (1 : ℝ) ≤ w.length := by exact_mod_cast hkpos
  have hp : (w.length : ℝ) ^ (133 / 10 : ℝ) ≤ (w.length : ℝ) ^ 14 := by
    rw [← Real.rpow_natCast (w.length : ℝ) 14]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hlb : 1 / (484 * (w.length : ℝ) ^ 14) <
      ((r₀ + 2 : ℕ) : ℝ) * ((E + 1 : ℕ) : ℝ) / (lo : ℝ) := by
    have h1 : 1 / (484 * (w.length : ℝ) ^ 14) ≤ 1 / (484 * (w.length : ℝ) ^ (133 / 10 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hloR : (0 : ℝ) < lo := by exact_mod_cast (show 0 < lo by omega)
  rw [div_lt_div_iff₀ (by positivity) hloR] at hlb
  have hlo_lt_k : lo < 484 * (r₀ + 2) * (E + 1) * w.length ^ 14 := by
    have hR : (lo : ℝ) < 484 * ((r₀ + 2 : ℕ) : ℝ) * ((E + 1 : ℕ) : ℝ) * (w.length : ℝ) ^ 14 := by
      linarith
    exact_mod_cast hR
  calc lo < 484 * (r₀ + 2) * (E + 1) * w.length ^ 14 := hlo_lt_k
    _ ≤ 484 * (r₀ + 2) * (E + 1) * ((E + 1) * J * (r₀ + J)) ^ 14 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 14)
    _ = 484 * (r₀ + 2) * (E + 1) ^ 15 * (J * (r₀ + J)) ^ 14 := by ring

/-! ### Section 4: Unconditional divergent-orbit packing and growth theorems (`NoDivergentOrbit`) -/

/-- Exact 2-adic valuation of `3 * x + 1` for the odd-accelerated Syracuse map. -/
def syrVal (x : ℕ) : ℕ := (3 * x + 1).factorization 2

/-- Odd-accelerated Syracuse step `x ↦ (3 * x + 1) / 2 ^ v₂(3 * x + 1)`. -/
def syrStep (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ syrVal x

lemma syrVal_pos {x : ℕ} (hodd : ¬Even x) : 1 ≤ syrVal x := by
  have hev : 2 ∣ 3 * x + 1 := by rw [Nat.even_iff] at hodd; omega
  have hne : 3 * x + 1 ≠ 0 := by omega
  have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne hev
  exact hpos

lemma syrStep_eq (x : ℕ) : 2 ^ syrVal x * syrStep x = 3 * x + 1 := by
  unfold syrStep syrVal
  exact Nat.mul_div_cancel' (Nat.ordProj_dvd (3 * x + 1) 2)

lemma syrStep_pos (x : ℕ) : 0 < syrStep x := by
  have h := syrStep_eq x
  by_contra h0
  have hz : syrStep x = 0 := by omega
  rw [hz, mul_zero] at h
  omega

lemma syrStep_odd (x : ℕ) : ¬Even (syrStep x) := by
  intro ⟨m, hm⟩
  have h := syrStep_eq x
  have hdvd : 2 ^ (syrVal x + 1) ∣ 3 * x + 1 := by
    refine ⟨m, ?_⟩
    rw [pow_succ, ← h, hm]; ring
  exact Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two hdvd

lemma syrStep_iter_odd {n₀ : ℕ} (hodd : ¬Even n₀) : ∀ t, ¬Even (syrStep^[t] n₀)
  | 0 => hodd
  | t + 1 => by rw [Function.iterate_succ_apply']; exact syrStep_odd _

lemma syrStep_iter_pos {n₀ : ℕ} (hpos : 0 < n₀) : ∀ t, 0 < syrStep^[t] n₀
  | 0 => hpos
  | t + 1 => by rw [Function.iterate_succ_apply']; exact syrStep_pos _

lemma collatzStep_iterate_eq_syrStep {x : ℕ} (hodd : ¬Even x) :
    collatzStep^[syrVal x + 1] x = syrStep x := by
  rw [Function.iterate_succ_apply]
  have h1 : collatzStep x = 2 ^ syrVal x * syrStep x := by
    unfold collatzStep
    simp only [hodd, ↓reduceIte, syrStep_eq]
  rw [h1, collatzStep_pow_two_mul _ (syrVal x) (syrVal x) le_rfl]
  simp

lemma collatzStep_reaches_syrIter {n₀ : ℕ} (hodd : ¬Even n₀) :
    ∀ t : ℕ, ∃ m : ℕ, collatzStep^[m] n₀ = syrStep^[t] n₀
  | 0 => ⟨0, rfl⟩
  | t + 1 => by
    obtain ⟨m, hm⟩ := collatzStep_reaches_syrIter hodd t
    refine ⟨m + (syrVal (syrStep^[t] n₀) + 1), ?_⟩
    rw [add_comm, Function.iterate_add_apply, hm,
      collatzStep_iterate_eq_syrStep (syrStep_iter_odd hodd t), Function.iterate_succ_apply']

lemma collatzStep_le_of_syr_bounded {n₀ B : ℕ} (hodd : ¬Even n₀)
    (hB : ∀ t, syrStep^[t] n₀ ≤ B) :
    ∀ m : ℕ, collatzStep^[m] n₀ ≤ 3 * B + 1 := by
  -- Every collatzStep iterate of odd n₀ is 2^d * syrStep^[t] n₀ for some t and d ≤ syrVal ...
  have hform : ∀ m : ℕ, ∃ t : ℕ, collatzStep^[m] n₀ = syrStep^[t] n₀ ∨
      ∃ d, 0 < d ∧ collatzStep^[m] n₀ = 2 ^ d * syrStep^[t] n₀ ∧
        2 ^ d * syrStep^[t] n₀ ≤ 3 * syrStep^[t - 1] n₀ + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨t, ht | ⟨d, hdpos, hdeq, hdle⟩⟩ := ih
      · rw [ht]
        have hodd_t := syrStep_iter_odd hodd t
        have h1 : collatzStep (syrStep^[t] n₀) = 2 ^ syrVal (syrStep^[t] n₀) * syrStep^[t + 1] n₀ := by
          unfold collatzStep
          simp only [hodd_t, ↓reduceIte, Function.iterate_succ_apply', syrStep_eq]
        refine ⟨t + 1, Or.inr ⟨syrVal (syrStep^[t] n₀), syrVal_pos hodd_t, h1, ?_⟩⟩
        rw [Nat.add_sub_cancel, Function.iterate_succ_apply', syrStep_eq]
      · rw [hdeq]
        have hev : Even (2 ^ d * syrStep^[t] n₀) := by
          refine ⟨2 ^ (d - 1) * syrStep^[t] n₀, ?_⟩
          have : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
          rw [this]; ring
        have hhalf : collatzStep (2 ^ d * syrStep^[t] n₀) = 2 ^ (d - 1) * syrStep^[t] n₀ := by
          unfold collatzStep
          simp only [hev, ↓reduceIte]
          have : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
          rw [this, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [hhalf]
        by_cases hd1 : d = 1
        · subst hd1; exact ⟨t, Or.inl (by simp)⟩
        · refine ⟨t, Or.inr ⟨d - 1, by omega, rfl, ?_⟩⟩
          have : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact le_trans (Nat.mul_le_mul_right _ this) hdle
  intro m
  obtain ⟨t, ht | ⟨_, _, hdeq, hdle⟩⟩ := hform m
  · have := hB t; omega
  · have := hB (t - 1); omega

/-- **Bridge to Official `NoDivergentOrbit`:**
Any positive integer `n` with an unbounded `collatzStep` orbit reduces (after dividing out its
initial power of `2`) to an odd positive integer `n₀` whose Syracuse orbit `t ↦ syrStep^[t] n₀`
is strictly injective and unbounded. -/
theorem unbounded_collatz_gives_injective_syr {n : ℕ} (hn : 0 < n)
    (hunb : ∀ B, ∃ m, B < collatzStep^[m] n) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ¬Even n₀ ∧
      Function.Injective (fun t => syrStep^[t] n₀) ∧
      (∀ B, ∃ t, B < syrStep^[t] n₀) := by
  let v := n.factorization 2
  let n₀ := n / 2 ^ v
  have hmul : 2 ^ v * n₀ = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hn₀_pos : 0 < n₀ := by
    by_contra h0; have hz : n₀ = 0 := Nat.eq_zero_of_not_pos h0; rw [hz, mul_zero] at hmul; omega
  have hn₀_odd : ¬Even n₀ := by
    intro ⟨m, hm⟩
    have hdvd : 2 ^ (v + 1) ∣ n := ⟨m, by rw [pow_succ, ← hmul, hm]; ring⟩
    exact Nat.pow_succ_factorization_not_dvd hn.ne' Nat.prime_two hdvd
  have hreach : collatzStep^[v] n = n₀ := by
    rw [← hmul, collatzStep_pow_two_mul n₀ v v le_rfl]; simp
  have hunb₀ : ∀ B, ∃ m, B < collatzStep^[m] n₀ := by
    intro B
    let prefMax := ∑ k ∈ Finset.range v, collatzStep^[k] n
    obtain ⟨m, hm⟩ := hunb (B + prefMax)
    by_cases hmv : m < v
    · have hle := Finset.single_le_sum (f := fun k => collatzStep^[k] n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hmv)
      omega
    · refine ⟨m - v, ?_⟩
      have heq : collatzStep^[m - v] n₀ = collatzStep^[m] n := by
        rw [← hreach, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [heq]; omega
  have hinj : Function.Injective (fun t => syrStep^[t] n₀) := by
    intro t₁ t₂ heq
    by_contra hne
    -- Periodic Syracuse orbit ⇒ bounded Syracuse orbit ⇒ bounded collatzStep orbit
    have hper : ∀ a b, a < b → syrStep^[a] n₀ = syrStep^[b] n₀ → False := by
      intro a b hab hEq
      let p := b - a
      have hp : 0 < p := by omega
      have hper_syr : ∀ t, syrStep^[t] n₀ ≤ ∑ j ∈ Finset.range (a + p), syrStep^[j] n₀ := by
        intro t
        by_cases hta : t < a + p
        · exact Finset.single_le_sum (f := fun j => syrStep^[j] n₀) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr hta)
        · have hmod : ∀ d, syrStep^[a + d] n₀ = syrStep^[a + d % p] n₀ := by
            intro d
            have hstep_p : ∀ r, syrStep^[a + p + r] n₀ = syrStep^[a + r] n₀ := by
              intro r
              rw [show a + p + r = r + (a + p) by omega, Function.iterate_add_apply,
                show a + p = b by omega, ← hEq, ← Function.iterate_add_apply, add_comm]
            have hdiv_eq : d = p * (d / p) + d % p := (Nat.div_add_mod d p).symm
            have hmul_p : ∀ q r, syrStep^[a + (p * q + r)] n₀ = syrStep^[a + r] n₀ := by
              intro q
              induction q with
              | zero => intro r; simp
              | succ q ih =>
                intro r
                rw [show a + (p * (q + 1) + r) = a + p + (p * q + r) by ring, hstep_p, ih]
            conv_lhs => rw [hdiv_eq]
            exact hmul_p (d / p) (d % p)
          have hred : syrStep^[t] n₀ = syrStep^[a + (t - a) % p] n₀ := by
            conv_lhs => rw [show t = a + (t - a) by omega]
            exact hmod (t - a)
          rw [hred]
          exact Finset.single_le_sum (f := fun j => syrStep^[j] n₀) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by have := Nat.mod_lt (t - a) hp; omega))
      let B := ∑ j ∈ Finset.range (a + p), syrStep^[j] n₀
      obtain ⟨m, hm⟩ := hunb₀ (3 * B + 1)
      have hle := collatzStep_le_of_syr_bounded hn₀_odd hper_syr m
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hper t₁ t₂ hlt heq
    · exact hper t₂ t₁ hgt heq.symm
  have hunb_syr : ∀ B, ∃ t, B < syrStep^[t] n₀ := by
    intro B
    by_contra hall
    push Not at hall
    obtain ⟨m, hm⟩ := hunb₀ (3 * B + 1)
    have := collatzStep_le_of_syr_bounded hn₀_odd hall m
    omega
  exact ⟨n₀, hn₀_pos, hn₀_odd, hinj, hunb_syr⟩

/-- `r`-step Syracuse exponent word starting at `x`. -/
def syrWord (x r : ℕ) : List ℕ :=
  (List.range r).map (fun t => syrVal (syrStep^[t] x))

/-- Pure-word affine constant `C(u)` satisfying `2^(u.sum) * x_r = 3^r * x_0 + C(u)`. -/
def syrWordConst : List ℕ → ℕ
  | [] => 0
  | a :: t => 3 ^ t.length + 2 ^ a * syrWordConst t

lemma syrWord_succ (x r : ℕ) :
    syrWord x (r + 1) = syrVal x :: syrWord (syrStep x) r := by
  unfold syrWord
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.iterate_zero, id_eq, Function.comp_def, Function.iterate_succ_apply]

lemma syrWord_affine (x : ℕ) : ∀ r : ℕ,
    2 ^ (syrWord x r).sum * syrStep^[r] x = 3 ^ r * x + syrWordConst (syrWord x r)
  | 0 => by simp [syrWord, syrWordConst]
  | r + 1 => by
    rw [syrWord_succ, List.sum_cons, pow_add, syrWordConst]
    have hlen : (syrWord (syrStep x) r).length = r := by simp [syrWord]
    rw [hlen, Function.iterate_succ_apply]
    have ih := syrWord_affine (syrStep x) r
    have h1 := syrStep_eq x
    calc 2 ^ syrVal x * 2 ^ (syrWord (syrStep x) r).sum * syrStep^[r] (syrStep x)
        = 2 ^ syrVal x * (2 ^ (syrWord (syrStep x) r).sum * syrStep^[r] (syrStep x)) := by ring
      _ = 2 ^ syrVal x * (3 ^ r * syrStep x + syrWordConst (syrWord (syrStep x) r)) := by rw [ih]
      _ = 3 ^ r * (2 ^ syrVal x * syrStep x) + 2 ^ syrVal x * syrWordConst (syrWord (syrStep x) r) := by ring
      _ = 3 ^ r * (3 * x + 1) + 2 ^ syrVal x * syrWordConst (syrWord (syrStep x) r) := by rw [h1]
      _ = 3 ^ (r + 1) * x + (3 ^ r + 2 ^ syrVal x * syrWordConst (syrWord (syrStep x) r)) := by
            rw [pow_succ]; ring

/-- 3-adic injectivity of `r`-step Syracuse words on ANY odd band `[H, U]` with `U - H < 2 * 3 ^ r`. -/
theorem syr_segWord_inj_on_band {n₀ r H U s₁ s₂ : ℕ} (hodd : ¬Even n₀)
    (hinj : Function.Injective (fun t => syrStep^[t] n₀))
    (hgap : U - H < 2 * 3 ^ r)
    (hb₁ : H ≤ syrStep^[s₁ + r] n₀ ∧ syrStep^[s₁ + r] n₀ ≤ U)
    (hb₂ : H ≤ syrStep^[s₂ + r] n₀ ∧ syrStep^[s₂ + r] n₀ ≤ U)
    (hword : syrWord (syrStep^[s₁] n₀) r = syrWord (syrStep^[s₂] n₀) r) :
    s₁ = s₂ := by
  have ha₁ := syrWord_affine (syrStep^[s₁] n₀) r
  have ha₂ := syrWord_affine (syrStep^[s₂] n₀) r
  rw [← Function.iterate_add_apply, add_comm r s₁] at ha₁
  rw [← Function.iterate_add_apply, add_comm r s₂] at ha₂
  rw [hword] at ha₁
  set S := (syrWord (syrStep^[s₂] n₀) r).sum
  have h3dvd : (3 : ℤ) ^ r ∣ ((syrStep^[s₁ + r] n₀ : ℤ) - (syrStep^[s₂ + r] n₀ : ℤ)) := by
    have hmul : (2 : ℤ) ^ S * ((syrStep^[s₁ + r] n₀ : ℤ) - (syrStep^[s₂ + r] n₀ : ℤ)) =
        (3 : ℤ) ^ r * ((syrStep^[s₁] n₀ : ℤ) - (syrStep^[s₂] n₀ : ℤ)) := by
      have h1 : (2 : ℤ) ^ S * (syrStep^[s₁ + r] n₀ : ℤ) =
          (3 : ℤ) ^ r * (syrStep^[s₁] n₀ : ℤ) + (syrWordConst (syrWord (syrStep^[s₂] n₀) r) : ℤ) := by
        exact_mod_cast ha₁
      have h2 : (2 : ℤ) ^ S * (syrStep^[s₂ + r] n₀ : ℤ) =
          (3 : ℤ) ^ r * (syrStep^[s₂] n₀ : ℤ) + (syrWordConst (syrWord (syrStep^[s₂] n₀) r) : ℤ) := by
        exact_mod_cast ha₂
      linarith
    have hcop : IsCoprime ((3 : ℤ) ^ r) ((2 : ℤ) ^ S) := by
      have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
      exact (h32.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left ⟨_, hmul⟩
  have h2dvd : (2 : ℤ) ∣ ((syrStep^[s₁ + r] n₀ : ℤ) - (syrStep^[s₂ + r] n₀ : ℤ)) := by
    have ho1 := syrStep_iter_odd hodd (s₁ + r)
    have ho2 := syrStep_iter_odd hodd (s₂ + r)
    rw [Nat.even_iff] at ho1 ho2
    refine ⟨((syrStep^[s₁ + r] n₀ : ℤ) - (syrStep^[s₂ + r] n₀ : ℤ)) / 2, ?_⟩
    omega
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hcop23 : IsCoprime (2 : ℤ) ((3 : ℤ) ^ r) := h23.pow_right
  have h23dvd : (2 * (3 : ℤ) ^ r) ∣ ((syrStep^[s₁ + r] n₀ : ℤ) - (syrStep^[s₂ + r] n₀ : ℤ)) :=
    hcop23.mul_dvd h2dvd h3dvd
  obtain ⟨c, hc⟩ := h23dvd
  have habs_lt : |(syrStep^[s₁ + r] n₀ : ℤ) - (syrStep^[s₂ + r] n₀ : ℤ)| < 2 * (3 : ℤ) ^ r := by
    have hgapZ : (U : ℤ) - (H : ℤ) < 2 * (3 : ℤ) ^ r := by
      have : H ≤ U := le_trans hb₁.1 hb₁.2
      exact_mod_cast (show (U - H : ℕ) < 2 * 3 ^ r from hgap)
    rw [abs_lt]
    have h1 : (H : ℤ) ≤ syrStep^[s₁ + r] n₀ ∧ (syrStep^[s₁ + r] n₀ : ℤ) ≤ U := ⟨by exact_mod_cast hb₁.1, by exact_mod_cast hb₁.2⟩
    have h2 : (H : ℤ) ≤ syrStep^[s₂ + r] n₀ ∧ (syrStep^[s₂ + r] n₀ : ℤ) ≤ U := ⟨by exact_mod_cast hb₂.1, by exact_mod_cast hb₂.2⟩
    constructor <;> linarith
  have hc0 : c = 0 := by
    by_contra hne
    have hc1 : 1 ≤ |c| := Int.one_le_abs hne
    have hpos : (0 : ℤ) < 2 * (3 : ℤ) ^ r := by positivity
    have : 2 * (3 : ℤ) ^ r ≤ |(syrStep^[s₁ + r] n₀ : ℤ) - (syrStep^[s₂ + r] n₀ : ℤ)| := by
      rw [hc, abs_mul, abs_of_pos hpos]; nlinarith
    linarith
  have heqZ : (syrStep^[s₁ + r] n₀ : ℤ) = (syrStep^[s₂ + r] n₀ : ℤ) := by rw [hc0, mul_zero] at hc; linarith
  have heqN : syrStep^[s₁ + r] n₀ = syrStep^[s₂ + r] n₀ := by exact_mod_cast heqZ
  have := hinj heqN
  omega

/-- **Flagship Divergent-Orbit Theorem 4A (Universal Sub-Dyadic Visit Cap):**
For ANY injective odd Syracuse orbit `x t := syrStep^[t] n₀`, ANY horizon `T`, and ANY sub-dyadic
band `[H, U]` with `30 ≤ H`, `10 * U ≤ 19 * H`, `U - H < 2 * 3 ^ r`, `7 * r < H`:
`visits_T ≤ r * (entrances_T + 1) + (r + 1)`. -/
theorem divergent_subdyadic_visits_le {n₀ T H U r : ℕ}
    (hodd : ¬Even n₀) (hinj : Function.Injective (fun t => syrStep^[t] n₀))
    (hH : 30 ≤ H) (hU : 10 * U ≤ 19 * H) (hgap : U - H < 2 * 3 ^ r) (h7r : 7 * r < H) :
    ((Finset.range T).filter (fun t => H ≤ syrStep^[t] n₀ ∧ syrStep^[t] n₀ ≤ U)).card ≤
      r * (((Finset.range T).filter (fun t =>
        ¬(H ≤ syrStep^[t] n₀ ∧ syrStep^[t] n₀ ≤ U) ∧
        (H ≤ syrStep^[t + 1] n₀ ∧ syrStep^[t + 1] n₀ ≤ U))).card + 1) + (r + 1) := by
  classical
  let inB : ℕ → Prop := fun t => H ≤ syrStep^[t] n₀ ∧ syrStep^[t] n₀ ≤ U
  let visits := (Finset.range T).filter inB
  let entrances := (Finset.range T).filter (fun t => ¬inB t ∧ inB (t + 1))
  let surv := (Finset.range T).filter (fun s => ∀ d ≤ r, inB (s + d))
  let nearStart := Finset.range r
  let nearEnt := (entrances ×ˢ Finset.range r).image (fun p => p.1 + 1 + p.2)
  let hitSurv := surv.image (fun s => s + r)
  have hsub : visits ⊆ nearStart ∪ (nearEnt ∪ hitSurv) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have ht_in : inB t := (Finset.mem_filter.mp ht).2
    by_cases htr : t < r
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr htr)
    · apply Finset.mem_union_right
      by_cases hall : ∀ d ≤ r, inB (t - d)
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨t - r, ?_, by omega⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        intro d hd
        rw [show t - r + d = t - (r - d) by omega]
        exact hall (r - d) (by omega)
      · apply Finset.mem_union_left
        push Not at hall
        let d₀ := Nat.find hall
        have hd₀_spec : d₀ ≤ r ∧ ¬inB (t - d₀) := Nat.find_spec hall
        have hd₀_pos : 0 < d₀ := by
          by_contra h0; have : d₀ = 0 := by omega
          rw [this, Nat.sub_zero] at hd₀_spec; exact hd₀_spec.2 ht_in
        have hprev : inB (t - (d₀ - 1)) := by
          by_contra hnot
          exact Nat.find_min hall (show d₀ - 1 < d₀ by omega) ⟨by omega, hnot⟩
        refine Finset.mem_image.mpr ⟨(t - d₀, d₀ - 1),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            hd₀_spec.2, by rwa [show t - d₀ + 1 = t - (d₀ - 1) by omega]⟩,
            Finset.mem_range.mpr (by omega)⟩, by omega⟩
  have hsurv_le : surv.card ≤ r + 1 := by
    apply sturmian_trajectory_card_le surv
      (fun s d => syrStep^[s + d] n₀) (fun s d => syrVal (syrStep^[s + d] n₀)) hH hU h7r
    · intro s hs d hd; exact (Finset.mem_filter.mp hs).2 d hd
    · intro s _ d _
      rw [show s + (d + 1) = (s + d) + 1 by omega, Function.iterate_succ_apply']
      exact syrStep_eq _
    · intro s₁ hs₁ s₂ hs₂ hword
      have hword' : syrWord (syrStep^[s₁] n₀) r = syrWord (syrStep^[s₂] n₀) r := by
        have hrew : ∀ s, (List.range r).map (fun d => syrVal (syrStep^[s + d] n₀)) =
            syrWord (syrStep^[s] n₀) r := by
          intro s; unfold syrWord; apply List.map_congr_left
          intro d _; rw [← Function.iterate_add_apply, add_comm d s]
        rw [← hrew s₁, ← hrew s₂]; exact hword
      exact syr_segWord_inj_on_band hodd hinj hgap
        ((Finset.mem_filter.mp hs₁).2 r le_rfl)
        ((Finset.mem_filter.mp hs₂).2 r le_rfl) hword'
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le nearStart (nearEnt ∪ hitSurv)
  have hc3 := Finset.card_union_le nearEnt hitSurv
  have hc_start : nearStart.card = r := Finset.card_range r
  have hc_ent : nearEnt.card ≤ entrances.card * r :=
    le_trans Finset.card_image_le (by simp)
  have hc_surv : hitSurv.card ≤ surv.card := Finset.card_image_le
  change visits.card ≤ r * (entrances.card + 1) + (r + 1)
  nlinarith

/-- **Flagship Divergent-Orbit Theorem 4B (Maximum Sub-Dyadic Sojourn Length):**
No injective odd Syracuse orbit can remain inside ANY sub-dyadic band `[H, U]`
(`30 ≤ H`, `10 * U ≤ 19 * H`, `U - H < 2 * 3 ^ r`, `7 * r < H`) for more than
`2 * r + 1` consecutive odd steps. -/
theorem divergent_subdyadic_sojourn_le {n₀ t₀ L H U r : ℕ}
    (hodd : ¬Even n₀) (hinj : Function.Injective (fun t => syrStep^[t] n₀))
    (hH : 30 ≤ H) (hU : 10 * U ≤ 19 * H) (hgap : U - H < 2 * 3 ^ r) (h7r : 7 * r < H)
    (hstay : ∀ d < L, H ≤ syrStep^[t₀ + d] n₀ ∧ syrStep^[t₀ + d] n₀ ≤ U) :
    L ≤ 2 * r + 1 := by
  by_cases hLr : L ≤ r
  · omega
  let S : Finset ℕ := (Finset.range (L - r)).image (fun d => t₀ + d)
  have hS_card : S.card = L - r := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hS_le : S.card ≤ r + 1 := by
    apply sturmian_trajectory_card_le S
      (fun s d => syrStep^[s + d] n₀) (fun s d => syrVal (syrStep^[s + d] n₀)) hH hU h7r
    · intro s hs d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hj_lt := Finset.mem_range.mp hj
      rw [Nat.add_assoc]
      exact hstay (j + d) (by omega)
    · intro s _ d _
      rw [show s + (d + 1) = (s + d) + 1 by omega, Function.iterate_succ_apply']
      exact syrStep_eq _
    · intro s₁ hs₁ s₂ hs₂ hword
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hs₂
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      have hword' : syrWord (syrStep^[t₀ + j₁] n₀) r = syrWord (syrStep^[t₀ + j₂] n₀) r := by
        have hrew : ∀ s, (List.range r).map (fun d => syrVal (syrStep^[s + d] n₀)) =
            syrWord (syrStep^[s] n₀) r := by
          intro s; unfold syrWord; apply List.map_congr_left
          intro d _; rw [← Function.iterate_add_apply, add_comm d s]
        rw [← hrew (t₀ + j₁), ← hrew (t₀ + j₂)]; exact hword
      exact syr_segWord_inj_on_band hodd hinj hgap
        (by rw [Nat.add_assoc]; exact hstay (j₁ + r) (by omega))
        (by rw [Nat.add_assoc]; exact hstay (j₂ + r) (by omega)) hword'
  omega

/-- Helper: an `r`-step Syracuse segment staying inside `[H, U]` produces a `StripWord W`. -/
lemma syrWord_stripWord {n₀ s r H U : ℕ} {W : ℝ} (hodd : ¬Even n₀) (hH : 0 < H)
    (hstay : ∀ t ≤ r, H ≤ syrStep^[s + t] n₀ ∧ syrStep^[s + t] n₀ ≤ U)
    (hW : Real.log ((U : ℝ) / H) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * H) ≤ W) :
    StripWord W (syrWord (syrStep^[s] n₀) r) := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hlen : (syrWord (syrStep^[s] n₀) r).length = r := by simp [syrWord]
  constructor
  · intro a ha
    unfold syrWord at ha
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    exact syrVal_pos (syrStep_iter_odd (syrStep_iter_odd hodd s) t)
  · intro i hi j hj
    rw [hlen] at hi hj
    -- Express drift(u.take m) = m * log2_3 - ∑_{t < m} a_t
    have hdrift : ∀ m ≤ r,
        drift ((syrWord (syrStep^[s] n₀) r).take m) =
          (m : ℝ) * log2_3 - ((∑ t ∈ Finset.range m, syrVal (syrStep^[s + t] n₀) : ℕ) : ℝ) := by
      intro m hm
      have htake : (syrWord (syrStep^[s] n₀) r).take m =
          (List.range m).map (fun t => syrVal (syrStep^[s + t] n₀)) := by
        unfold syrWord
        rw [← List.map_take, List.take_range, Nat.min_eq_left hm]
        apply List.map_congr_left
        intro t _; rw [← Function.iterate_add_apply, add_comm t s]
      rw [htake]
      clear htake hm
      induction m with
      | zero => simp [drift]
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, drift_append, ih,
          Finset.sum_range_succ]
        simp only [drift, List.length_singleton, List.sum_singleton, Nat.cast_one]
        push_cast
        ring
    -- Log-telescope on `s + m` for `m ≤ r`
    have htel : ∀ m ≤ r,
        0 ≤ Real.log ((syrStep^[s + m] n₀ : ℝ) / H) / Real.log 2 -
          (Real.log ((syrStep^[s] n₀ : ℝ) / H) / Real.log 2 +
            ((m : ℝ) * log2_3 - ((∑ t ∈ Finset.range m, syrVal (syrStep^[s + t] n₀) : ℕ) : ℝ))) ∧
        Real.log ((syrStep^[s + m] n₀ : ℝ) / H) / Real.log 2 -
          (Real.log ((syrStep^[s] n₀ : ℝ) / H) / Real.log 2 +
            ((m : ℝ) * log2_3 - ((∑ t ∈ Finset.range m, syrVal (syrStep^[s + t] n₀) : ℕ) : ℝ))) ≤
          (m : ℝ) / (3 * Real.log 2 * H) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmr
        obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
        have hxm := hstay m (by omega)
        have hxm1 := hstay (m + 1) hmr
        have hxm_pos : (0 : ℝ) < syrStep^[s + m] n₀ := by exact_mod_cast (lt_of_lt_of_le hH hxm.1)
        have hxm1_pos : (0 : ℝ) < syrStep^[s + (m + 1)] n₀ := by exact_mod_cast (lt_of_lt_of_le hH hxm1.1)
        have hstR : (2 : ℝ) ^ (syrVal (syrStep^[s + m] n₀)) * (syrStep^[s + (m + 1)] n₀ : ℝ) =
            3 * (syrStep^[s + m] n₀ : ℝ) + 1 := by
          rw [show s + (m + 1) = (s + m) + 1 by omega, Function.iterate_succ_apply']
          exact_mod_cast syrStep_eq _
        have hstep_log :
            Real.log ((syrStep^[s + (m + 1)] n₀ : ℝ) / H) / Real.log 2 -
              Real.log ((syrStep^[s + m] n₀ : ℝ) / H) / Real.log 2 =
            log2_3 - (syrVal (syrStep^[s + m] n₀) : ℝ) +
              Real.log (1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ))) / Real.log 2 := by
          have hdiv : (syrStep^[s + (m + 1)] n₀ : ℝ) / (syrStep^[s + m] n₀ : ℝ) =
              (3 * (1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ)))) / (2 : ℝ) ^ (syrVal (syrStep^[s + m] n₀)) := by
            have h2ne : (2 : ℝ) ^ (syrVal (syrStep^[s + m] n₀)) ≠ 0 := by positivity
            rw [div_eq_div_iff hxm_pos.ne' h2ne]
            have h1 : 3 * (1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ))) * (syrStep^[s + m] n₀ : ℝ) =
                3 * (syrStep^[s + m] n₀ : ℝ) + 1 := by field_simp [hxm_pos.ne']
            linarith
          have hlog1 : Real.log ((syrStep^[s + (m + 1)] n₀ : ℝ) / H) -
              Real.log ((syrStep^[s + m] n₀ : ℝ) / H) =
              Real.log ((syrStep^[s + (m + 1)] n₀ : ℝ) / (syrStep^[s + m] n₀ : ℝ)) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp [hHR.ne', hxm_pos.ne']
          have hlog2 : Real.log ((syrStep^[s + (m + 1)] n₀ : ℝ) / (syrStep^[s + m] n₀ : ℝ)) =
              Real.log 3 + Real.log (1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ))) -
                (syrVal (syrStep^[s + m] n₀) : ℝ) * Real.log 2 := by
            rw [hdiv, Real.log_div (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          unfold log2_3
          rw [← sub_div, hlog1, hlog2]
          field_simp [log2_pos.ne']; ring
        have herr_lo : 0 ≤ Real.log (1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ))) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) log2_pos.le
        have herr_hi : Real.log (1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ))) / Real.log 2 ≤
            1 / (3 * Real.log 2 * H) := by
          have hlog_le : Real.log (1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ))) ≤
              1 / (3 * (syrStep^[s + m] n₀ : ℝ)) := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (syrStep^[s + m] n₀ : ℝ)) by positivity)
            linarith
          have hxge : (H : ℝ) ≤ (syrStep^[s + m] n₀ : ℝ) := by exact_mod_cast hxm.1
          have hinv_le : 1 / (3 * (syrStep^[s + m] n₀ : ℝ)) ≤ 1 / (3 * (H : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have h1 := div_le_div_of_nonneg_right (le_trans hlog_le hinv_le) log2_pos.le
          have h2 : (1 / (3 * (H : ℝ))) / Real.log 2 = 1 / (3 * Real.log 2 * H) := by
            field_simp [log2_pos.ne', hHR.ne']
          linarith
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        have hsplit_rhs : ((m : ℝ) + 1) / (3 * Real.log 2 * H) =
            (m : ℝ) / (3 * Real.log 2 * H) + 1 / (3 * Real.log 2 * H) := add_div _ _ _
        rw [hsplit_rhs]
        constructor <;> linarith
    -- Combine bounds at i and j
    rw [hdrift j hj, hdrift i hi]
    obtain ⟨hi_lo, hi_hi⟩ := htel i hi
    obtain ⟨hj_lo, hj_hi⟩ := htel j hj
    have hxi := hstay i hi
    have hxj := hstay j hj
    have hxi_ge : 0 ≤ Real.log ((syrStep^[s + i] n₀ : ℝ) / H) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div hHR).mpr (by exact_mod_cast hxi.1))) log2_pos.le
    have hxj_pos : (0 : ℝ) < syrStep^[s + j] n₀ := by exact_mod_cast (lt_of_lt_of_le hH hxj.1)
    have hxj_le : Real.log ((syrStep^[s + j] n₀ : ℝ) / H) / Real.log 2 ≤
        Real.log ((U : ℝ) / H) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos hxj_pos hHR) (div_le_div_of_nonneg_right (by exact_mod_cast hxj.2) hHR.le))
        log2_pos.le
    have hi_r : (i : ℝ) / (3 * Real.log 2 * H) ≤ (r : ℝ) / (3 * Real.log 2 * H) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    linarith

/-- **Flagship Divergent-Orbit Theorem 4C (Positive-Entropy Sojourn Bound via `Cert A`):**
No injective odd Syracuse orbit can remain inside the positive-entropy band `[H, U]`
(`700 ≤ H`, `100 * U ≤ 206 * H`, `U - H < 2 * 3 ^ r`, `100 * r ≤ H`) for `L` consecutive odd
steps without satisfying `50 ^ r * (L - r) ≤ 2 * (r + 1) * 53 ^ r` (`L = O(H^(1/18) log H)`). -/
theorem divergent_pos_entropy_sojourn_le {n₀ t₀ L H U r : ℕ}
    (hodd : ¬Even n₀) (hinj : Function.Injective (fun t => syrStep^[t] n₀))
    (hH : 700 ≤ H) (hU : 100 * U ≤ 206 * H) (hgap : U - H < 2 * 3 ^ r) (hcarry : 100 * r ≤ H)
    (hstay : ∀ d < L, H ≤ syrStep^[t₀ + d] n₀ ∧ syrStep^[t₀ + d] n₀ ≤ U) :
    50 ^ r * (L - r) ≤ 2 * (r + 1) * 53 ^ r := by
  classical
  by_cases hLr : L ≤ r
  · rw [Nat.sub_eq_zero_of_le hLr, mul_zero]; exact Nat.zero_le _
  have hHU : H ≤ U := le_trans (hstay 0 (by omega)).1 (hstay 0 (by omega)).2
  have hW : Real.log ((U : ℝ) / H) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * H) ≤ (21 : ℝ) / 20 := by
    have hlog_ratio : Real.log ((U : ℝ) / H) / Real.log 2 ≤ (209 : ℝ) / 200 :=
      log_div_le_of_pow_lt (p := 103) (q := 50) (a := 209) (b := 200)
        (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hcarry_R : (r : ℝ) / (3 * Real.log 2 * H) ≤ 1 / 200 := by
      have hnum : (r : ℝ) * 200 ≤ 2 * (H : ℝ) := by
        have : (100 : ℝ) * r ≤ H := by exact_mod_cast hcarry
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hHR, three_mul_log2_gt_two]
    linarith
  let Wset : Finset (List ℕ) := (Finset.range (L - r)).image (fun d => syrWord (syrStep^[t₀ + d] n₀) r)
  have hWcard : Wset.card = L - r := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro d₁ hd₁ d₂ hd₂ hword
    have h1 := Finset.mem_range.mp hd₁
    have h2 := Finset.mem_range.mp hd₂
    have heq := syr_segWord_inj_on_band hodd hinj hgap
      (by rw [Nat.add_assoc]; exact hstay (d₁ + r) (by omega))
      (by rw [Nat.add_assoc]; exact hstay (d₂ + r) (by omega)) hword
    omega
  have hvmin := allBelow_le_get (by norm_num) certA_min
  have hpack := stripWord_card_le certA_ok hvmin r Wset (by
    intro u hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    have hd_lt := Finset.mem_range.mp hd
    refine ⟨by simp [syrWord], ?_⟩
    apply syrWord_stripWord hodd (by omega) _ hW
    intro t ht; rw [Nat.add_assoc]; exact hstay (d + t) (by omega))
  rw [hWcard] at hpack
  have h1 : 2042 ^ 2 * (50 ^ r * (L - r)) ≤ 2042 ^ 2 * (2 * (r + 1) * 53 ^ r) := by
    calc 2042 ^ 2 * (50 ^ r * (L - r))
        = 2042 ^ 2 * 50 ^ r * (L - r) := by ring
      _ ≤ (r + 1) * certA_v.get 0 * certA_v.get 219 * 53 ^ r := hpack
      _ = (r + 1) * (certA_v.get 0 * certA_v.get 219) * 53 ^ r := by ring
      _ ≤ (r + 1) * (2 * 2042 ^ 2) * 53 ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ certA_ends)
      _ = 2042 ^ 2 * (2 * (r + 1) * 53 ^ r) := by ring
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

/-- **Flagship Divergent-Orbit Theorem 4D (Bounded-Entrance Stretched-Exponential Escape):**
If an injective odd Syracuse orbit `x t := syrStep^[t] n₀` stays above `lo ≥ 30` and makes at most
`E` entrances into each sub-dyadic shell `[(19/10)^j lo, (19/10)^(j+1) lo)` up to time `T`, then
for every `J ≥ 1` the number of steps `t < T` with `10 ^ J * x t < 19 ^ J * lo` is at most
`(E + 2) * J * (r₀ + J)` (where `3 ^ r₀ ≤ 2 * lo`). -/
theorem divergent_bounded_entrances_visits_le {n₀ T lo J E : ℕ}
    (hodd : ¬Even n₀) (hinj : Function.Injective (fun t => syrStep^[t] n₀))
    (hlo : 30 ≤ lo) (hJ : 1 ≤ J) (hmin : ∀ t < T, lo ≤ syrStep^[t] n₀)
    (hent : ∀ j < J,
      ((Finset.range T).filter (fun t =>
        ¬subShellPred lo j (syrStep^[t] n₀) ∧ subShellPred lo j (syrStep^[t + 1] n₀))).card ≤ E) :
    ∃ r₀ : ℕ, 3 ^ r₀ ≤ 2 * lo ∧
      ((Finset.range T).filter (fun t => 10 ^ J * syrStep^[t] n₀ < 19 ^ J * lo)).card ≤
        (E + 2) * J * (r₀ + J) := by
  classical
  obtain ⟨r₀, hr0_gt, hr0_min⟩ := exists_min_three_pow lo
  have h3r0 : 3 ^ r₀ ≤ 2 * lo := by
    cases r₀ with
    | zero => omega
    | succ m =>
      have h1 := hr0_min (Nat.succ_pos m)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h1
      omega
  refine ⟨r₀, h3r0, ?_⟩
  let lowSet := (Finset.range T).filter (fun t => 10 ^ J * syrStep^[t] n₀ < 19 ^ J * lo)
  let inShell (j : ℕ) := (Finset.range T).filter (fun t => subShellPred lo j (syrStep^[t] n₀))
  have hsub : lowSet ⊆ (Finset.range J).biUnion inShell := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have ht_top : 10 ^ J * syrStep^[t] n₀ < 19 ^ J * lo := (Finset.mem_filter.mp ht).2
    have hexj : ∃ j, 10 ^ (j + 1) * syrStep^[t] n₀ < 19 ^ (j + 1) * lo :=
      ⟨J - 1, by rw [Nat.sub_add_cancel hJ]; exact ht_top⟩
    let j := Nat.find hexj
    have hj_lt : 10 ^ (j + 1) * syrStep^[t] n₀ < 19 ^ (j + 1) * lo := Nat.find_spec hexj
    have hj_J : j < J := by
      have hle : j ≤ J - 1 := Nat.find_min' hexj (by rw [Nat.sub_add_cancel hJ]; exact ht_top)
      omega
    have hj_ge : 19 ^ j * lo ≤ 10 ^ j * syrStep^[t] n₀ := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hj0]; simpa using hmin t ht_lt
      · have hnot := Nat.find_min hexj (Nat.sub_lt hjpos Nat.one_pos)
        rw [Nat.sub_add_cancel hjpos] at hnot
        omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_J,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, hj_ge, hj_lt⟩⟩
  have hshell_le : ∀ j ∈ Finset.range J, (inShell j).card ≤ (E + 2) * (r₀ + j + 1) := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    let Lj := subShellLo lo j
    let Uj := subShellHi lo j
    obtain ⟨hLj_ge_lo, hrat, hwidth⟩ := subShell_ratio_and_width (lo := lo) (j := j) hlo
    have hLj_ge : 30 ≤ Lj := le_trans hlo hLj_ge_lo
    obtain ⟨rj, hrj_gt, hrj_min⟩ := exists_min_three_pow (Uj - Lj)
    have hrj_le : rj ≤ r₀ + j := by
      by_contra hgt
      have h1 := hrj_min (by omega)
      have h2 : 3 ^ (r₀ + j) ≤ 3 ^ (rj - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have h4 : 2 ^ j * lo < 2 * 3 ^ (r₀ + j) := by
        rw [pow_add]
        calc 2 ^ j * lo < 2 ^ j * (2 * 3 ^ r₀) := Nat.mul_lt_mul_of_pos_left hr0_gt (by positivity)
          _ ≤ 3 ^ j * (2 * 3 ^ r₀) := Nat.mul_le_mul_right _ h3
          _ = 2 * (3 ^ r₀ * 3 ^ j) := by ring
      omega
    have h7r : 7 * rj < Lj := seven_mul_lt_of_three_pow hLj_ge (fun hrj_pos => by
      have h1 := hrj_min hrj_pos; omega)
    have hvis := divergent_subdyadic_visits_le (T := T) hodd hinj hLj_ge (le_of_lt hrat) hrj_gt h7r
    have hiff : ∀ t, (Lj ≤ syrStep^[t] n₀ ∧ syrStep^[t] n₀ ≤ Uj) ↔ subShellPred lo j (syrStep^[t] n₀) :=
      fun t => (subShellPred_iff_bounds (by omega)).symm
    have hin_eq : ((Finset.range T).filter (fun t => Lj ≤ syrStep^[t] n₀ ∧ syrStep^[t] n₀ ≤ Uj)).card =
        (inShell j).card := by
      congr 1; ext t; simp only [Finset.mem_filter, inShell, hiff]
    have hent_eq : ((Finset.range T).filter (fun t =>
        ¬(Lj ≤ syrStep^[t] n₀ ∧ syrStep^[t] n₀ ≤ Uj) ∧
        (Lj ≤ syrStep^[t + 1] n₀ ∧ syrStep^[t + 1] n₀ ≤ Uj))).card =
        ((Finset.range T).filter (fun t =>
          ¬subShellPred lo j (syrStep^[t] n₀) ∧ subShellPred lo j (syrStep^[t + 1] n₀))).card := by
      congr 1; ext t; simp only [Finset.mem_filter, hiff]
    rw [hin_eq, hent_eq] at hvis
    have hE := hent j hj_lt
    nlinarith
  have hsum_j : ∑ j ∈ Finset.range J, (r₀ + j + 1) ≤ J * (r₀ + J) := by
    calc ∑ j ∈ Finset.range J, (r₀ + j + 1) ≤ ∑ _j ∈ Finset.range J, (r₀ + J) :=
          Finset.sum_le_sum (fun j hj => by have := Finset.mem_range.mp hj; omega)
      _ = J * (r₀ + J) := by simp
  calc lowSet.card ≤ ((Finset.range J).biUnion inShell).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range J, (inShell j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range J, (E + 2) * (r₀ + j + 1) := Finset.sum_le_sum hshell_le
    _ = (E + 2) * ∑ j ∈ Finset.range J, (r₀ + j + 1) := by rw [← Finset.mul_sum]
    _ ≤ (E + 2) * (J * (r₀ + J)) := Nat.mul_le_mul_left _ hsum_j
    _ = (E + 2) * J * (r₀ + J) := by ring

/-- **Flagship Divergent-Orbit Theorem 4E (Stretched-Exponential Growth of Every Moving
Sub-Dyadic Tube Divergent Orbit):**
If an injective odd Syracuse orbit `x t := syrStep^[t] n₀` stays inside ANY monotone moving
sub-dyadic tube `f t ≤ x t` and `5 * x t ≤ 9 * f t` (`Monotone f`, `30 ≤ f 0`), then there exists
`r₀` with `3 ^ r₀ ≤ 2 * f 0` such that for **every** `t : ℕ`, there exists an epoch `J : ℕ` with:
1. `19 ^ J * f 0 ≤ 18 ^ J * syrStep^[t] n₀` (exponential height `(19/18)^J * f 0`), and
2. `t < (J + 1) * (2 * r₀ + J + 1)` (quadratic time, i.e. `x t ≥ (19/18)^(c * √t) * f 0`). -/
theorem divergent_subdyadic_tube_stretched_exp {n₀ : ℕ} {f : ℕ → ℕ}
    (hodd : ¬Even n₀) (hinj : Function.Injective (fun t => syrStep^[t] n₀))
    (hf_mono : Monotone f) (hf0 : 30 ≤ f 0)
    (htube : ∀ t, f t ≤ syrStep^[t] n₀ ∧ 5 * syrStep^[t] n₀ ≤ 9 * f t) :
    ∃ r₀ : ℕ, 3 ^ r₀ ≤ 2 * f 0 ∧
      ∀ t : ℕ, ∃ J : ℕ, 19 ^ J * f 0 ≤ 18 ^ J * syrStep^[t] n₀ ∧
        t < (J + 1) * (2 * r₀ + J + 1) := by
  classical
  obtain ⟨r₀, hr0_gt, hr0_min⟩ := exists_min_three_pow (f 0)
  have h3r0 : 3 ^ r₀ ≤ 2 * f 0 := by
    cases r₀ with
    | zero => omega
    | succ m =>
      have h1 := hr0_min (Nat.succ_pos m)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h1
      omega
  refine ⟨r₀, h3r0, ?_⟩
  -- Each epoch j = {s | (19/18)^j f 0 ≤ f s < (19/18)^(j+1) f 0} is a contiguous interval of length ≤ 2(r₀+j)+1
  have hepoch_len : ∀ j t₀ L,
      (∀ d < L, 19 ^ j * f 0 ≤ 18 ^ j * f (t₀ + d) ∧ 18 ^ (j + 1) * f (t₀ + d) < 19 ^ (j + 1) * f 0) →
      L ≤ 2 * (r₀ + j) + 1 := by
    intro j t₀ L hE
    by_cases hL0 : L = 0
    · omega
    let Hj := (19 ^ j * f 0 + 18 ^ j - 1) / 18 ^ j
    let Uj := (9 * 19 ^ (j + 1) * f 0 - 1) / (5 * 18 ^ (j + 1))
    have h18 : 0 < 18 ^ j := by positivity
    have h18' : 0 < 18 ^ (j + 1) := by positivity
    have h518 : 0 < 5 * 18 ^ (j + 1) := by positivity
    have hH_ge : 19 ^ j * f 0 ≤ 18 ^ j * Hj := by
      dsimp only [Hj]
      have hdm := Nat.div_add_mod (19 ^ j * f 0 + 18 ^ j - 1) (18 ^ j)
      have hml := Nat.mod_lt (19 ^ j * f 0 + 18 ^ j - 1) h18
      omega
    have hU_lt : 5 * 18 ^ (j + 1) * Uj < 9 * 19 ^ (j + 1) * f 0 := by
      dsimp only [Uj]
      have h19 : 1 ≤ 9 * 19 ^ (j + 1) * f 0 := by
        have : 1 ≤ 19 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      have hdm := Nat.div_add_mod (9 * 19 ^ (j + 1) * f 0 - 1) (5 * 18 ^ (j + 1))
      omega
    have hHj_ge_f0 : f 0 ≤ Hj := by
      have h18_19 : 18 ^ j ≤ 19 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have h1 : 18 ^ j * f 0 ≤ 18 ^ j * Hj := le_trans (Nat.mul_le_mul_right _ h18_19) hH_ge
      exact Nat.le_of_mul_le_mul_left h1 h18
    have hHj_30 : 30 ≤ Hj := le_trans hf0 hHj_ge_f0
    have hrat : 10 * Uj ≤ 19 * Hj := by
      -- (5 * 18^(j+1)) * Uj < 9 * 19^(j+1) * f 0 = 9 * 19 * (19^j * f 0) ≤ 9 * 19 * 18^j * Hj
      -- Notice 5 * 18^(j+1) = 90 * 18^j = 9 * 10 * 18^j! Exact cancellation of 9 * 18^j!
      have h1 : 9 * 18 ^ j * (10 * Uj) < 9 * 18 ^ j * (19 * Hj) := by
        have hL : 9 * 18 ^ j * (10 * Uj) = 5 * 18 ^ (j + 1) * Uj := by rw [pow_succ]; ring
        have hR : 9 * 19 ^ (j + 1) * f 0 = 9 * 19 * (19 ^ j * f 0) := by rw [pow_succ]; ring
        have hC : 9 * 19 * (19 ^ j * f 0) ≤ 9 * 19 * (18 ^ j * Hj) := Nat.mul_le_mul_left _ hH_ge
        have hD : 9 * 19 * (18 ^ j * Hj) = 9 * 18 ^ j * (19 * Hj) := by ring
        omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
    have hwidth : Uj - Hj < 2 ^ j * f 0 := by
      have h1 : 5 * 18 ^ (j + 1) * (Uj - Hj) < 5 * 18 ^ (j + 1) * (2 ^ j * f 0) := by
        have hH5 : 90 * (19 ^ j * f 0) ≤ 5 * 18 ^ (j + 1) * Hj := by
          have := Nat.mul_le_mul_left 90 hH_ge
          rw [show 90 * (18 ^ j * Hj) = 5 * 18 ^ (j + 1) * Hj by rw [pow_succ]; ring] at this
          exact this
        rw [Nat.mul_sub_left_distrib]
        have h91 : 9 * 19 ^ (j + 1) * f 0 = 90 * (19 ^ j * f 0) + 81 * 19 ^ j * f 0 := by
          rw [pow_succ]; ring
        have h19_36 : 19 ^ j ≤ 36 ^ j := Nat.pow_le_pow_left (by norm_num) j
        have h36 : 90 * 36 ^ j * f 0 = 5 * 18 ^ (j + 1) * (2 ^ j * f 0) := by
          rw [show (36 : ℕ) = 18 * 2 by norm_num, mul_pow, pow_succ]; ring
        have h81lt : 81 * 19 ^ j * f 0 < 90 * 36 ^ j * f 0 := by
          have hpos : 0 < 19 ^ j * f 0 := by positivity
          nlinarith
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    obtain ⟨rj, hrj_gt, hrj_min⟩ := exists_min_three_pow (Uj - Hj)
    have hrj_le : rj ≤ r₀ + j := by
      by_contra hgt
      have h1 := hrj_min (by omega)
      have h2 : 3 ^ (r₀ + j) ≤ 3 ^ (rj - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have h4 : 2 ^ j * f 0 < 2 * 3 ^ (r₀ + j) := by
        rw [pow_add]
        calc 2 ^ j * f 0 < 2 ^ j * (2 * 3 ^ r₀) := Nat.mul_lt_mul_of_pos_left hr0_gt (by positivity)
          _ ≤ 3 ^ j * (2 * 3 ^ r₀) := Nat.mul_le_mul_right _ h3
          _ = 2 * (3 ^ r₀ * 3 ^ j) := by ring
      omega
    have h7r : 7 * rj < Hj := seven_mul_lt_of_three_pow hHj_30 (fun hrj_pos => by
      have h1 := hrj_min hrj_pos; omega)
    have hstay : ∀ d < L, Hj ≤ syrStep^[t₀ + d] n₀ ∧ syrStep^[t₀ + d] n₀ ≤ Uj := by
      intro d hd
      obtain ⟨hlo_d, hhi_d⟩ := hE d hd
      obtain ⟨ht_lo, ht_hi⟩ := htube (t₀ + d)
      constructor
      · have h1 : 19 ^ j * f 0 ≤ 18 ^ j * syrStep^[t₀ + d] n₀ :=
          le_trans hlo_d (Nat.mul_le_mul_left _ ht_lo)
        dsimp only [Hj]
        rw [Nat.div_le_iff_le_mul_add_pred h18]; omega
      · have h1 : 5 * 18 ^ (j + 1) * syrStep^[t₀ + d] n₀ < 9 * 19 ^ (j + 1) * f 0 := by
          calc 5 * 18 ^ (j + 1) * syrStep^[t₀ + d] n₀
              = 18 ^ (j + 1) * (5 * syrStep^[t₀ + d] n₀) := by ring
            _ ≤ 18 ^ (j + 1) * (9 * f (t₀ + d)) := Nat.mul_le_mul_left _ ht_hi
            _ = 9 * (18 ^ (j + 1) * f (t₀ + d)) := by ring
            _ < 9 * (19 ^ (j + 1) * f 0) := Nat.mul_lt_mul_of_pos_left hhi_d (by norm_num)
            _ = 9 * 19 ^ (j + 1) * f 0 := by ring
        dsimp only [Uj]
        rw [Nat.le_div_iff_mul_le h518, mul_comm]; omega
    have hsoj := divergent_subdyadic_sojourn_le hodd hinj hHj_30 hrat hrj_gt h7r hstay
    omega
  -- Now for any t, partition {0, ..., t} into epochs j = 0, ..., J where J is the epoch of t
  intro t
  have hexJ : ∃ J, 18 ^ (J + 1) * f t < 19 ^ (J + 1) * f 0 := by
    -- Since (19/18)^n grows unboundedly: use 18^n * (1 + n/18) ≤ 19^n via nat_add_pow_ge
    refine ⟨18 * f t, ?_⟩
    have hbern := nat_add_pow_ge 18 1 (18 * f t + 1) (by omega)
    simp only [Nat.add_sub_cancel, mul_one] at hbern
    have h19 : (18 + 1) ^ (18 * f t + 1) = 19 ^ (18 * f t + 1) := rfl
    rw [h19] at hbern
    have h18_split : 18 ^ (18 * f t + 1) = 18 ^ (18 * f t) * 18 := by rw [pow_succ]
    have hge : 18 ^ (18 * f t + 1) * f t < (18 ^ (18 * f t + 1) + (18 * f t + 1) * 18 ^ (18 * f t)) * f 0 := by
      have hpos : 0 < 18 ^ (18 * f t) := by positivity
      have hL : 18 ^ (18 * f t + 1) * f t = 18 ^ (18 * f t) * (18 * f t) := by rw [h18_split]; ring
      have hR : (18 ^ (18 * f t + 1) + (18 * f t + 1) * 18 ^ (18 * f t)) * f 0 =
          18 ^ (18 * f t) * ((18 + (18 * f t + 1)) * f 0) := by rw [h18_split]; ring
      rw [hL, hR]
      apply Nat.mul_lt_mul_of_pos_left _ hpos
      nlinarith
    have hmul := Nat.mul_le_mul_right (f 0) hbern
    omega
  let J := Nat.find hexJ
  have hJ_lt : 18 ^ (J + 1) * f t < 19 ^ (J + 1) * f 0 := Nat.find_spec hexJ
  have hJ_ge : 19 ^ J * f 0 ≤ 18 ^ J * f t := by
    rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
    · rw [hJ0]; simpa using hf_mono (Nat.zero_le t)
    · have hnot := Nat.find_min hexJ (Nat.sub_lt hJpos Nat.one_pos)
      rw [Nat.sub_add_cancel hJpos] at hnot
      omega
  refine ⟨J, le_trans hJ_ge (Nat.mul_le_mul_left _ (htube t).1), ?_⟩
  -- Count elements of Finset.range (t + 1) in each epoch j ≤ J
  let epochSet (j : ℕ) := (Finset.range (t + 1)).filter (fun s =>
    19 ^ j * f 0 ≤ 18 ^ j * f s ∧ 18 ^ (j + 1) * f s < 19 ^ (j + 1) * f 0)
  have hcov : Finset.range (t + 1) ⊆ (Finset.range (J + 1)).biUnion epochSet := by
    intro s hs
    have hs_le : s ≤ t := by have := Finset.mem_range.mp hs; omega
    have hfs_le : f s ≤ f t := hf_mono hs_le
    have htop_s : 18 ^ (J + 1) * f s < 19 ^ (J + 1) * f 0 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hfs_le) hJ_lt
    have hex_s : ∃ j, 18 ^ (j + 1) * f s < 19 ^ (j + 1) * f 0 := ⟨J, htop_s⟩
    let j := Nat.find hex_s
    have hj_lt : 18 ^ (j + 1) * f s < 19 ^ (j + 1) * f 0 := Nat.find_spec hex_s
    have hj_le : j ≤ J := Nat.find_min' hex_s htop_s
    have hj_ge : 19 ^ j * f 0 ≤ 18 ^ j * f s := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hj0]; simpa using hf_mono (Nat.zero_le s)
      · have hnot := Nat.find_min hex_s (Nat.sub_lt hjpos Nat.one_pos)
        rw [Nat.sub_add_cancel hjpos] at hnot
        omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hs, hj_ge, hj_lt⟩⟩
  have hepoch_card : ∀ j ∈ Finset.range (J + 1), (epochSet j).card ≤ 2 * (r₀ + j) + 1 := by
    intro j _
    by_cases hne : (epochSet j).Nonempty
    · let a := (epochSet j).min' hne
      let b := (epochSet j).max' hne
      have ha_mem := Finset.min'_mem (epochSet j) hne
      have hb_mem := Finset.max'_mem (epochSet j) hne
      have ha_le_b : a ≤ b := Finset.min'_le (epochSet j) b hb_mem
      have hsub_int : epochSet j ⊆ (Finset.range (b - a + 1)).image (fun d => a + d) := by
        intro s hs
        have h1 : a ≤ s := Finset.min'_le (epochSet j) s hs
        have h2 : s ≤ b := Finset.le_max' (epochSet j) s hs
        exact Finset.mem_image.mpr ⟨s - a, Finset.mem_range.mpr (by omega), by omega⟩
      have hcard_le : (epochSet j).card ≤ b - a + 1 := by
        calc (epochSet j).card ≤ ((Finset.range (b - a + 1)).image (fun d => a + d)).card := Finset.card_le_card hsub_int
          _ ≤ (Finset.range (b - a + 1)).card := Finset.card_image_le
          _ = b - a + 1 := Finset.card_range _
      have hcontig : ∀ d < b - a + 1,
          19 ^ j * f 0 ≤ 18 ^ j * f (a + d) ∧ 18 ^ (j + 1) * f (a + d) < 19 ^ (j + 1) * f 0 := by
        intro d hd
        have ha_p := (Finset.mem_filter.mp ha_mem).2
        have hb_p := (Finset.mem_filter.mp hb_mem).2
        have h1 : f a ≤ f (a + d) := hf_mono (by omega)
        have h2 : f (a + d) ≤ f b := hf_mono (by omega)
        exact ⟨le_trans ha_p.1 (Nat.mul_le_mul_left _ h1),
          lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) hb_p.2⟩
      exact le_trans hcard_le (hepoch_len j a (b - a + 1) hcontig)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum_epoch : ∑ j ∈ Finset.range (J + 1), (2 * (r₀ + j) + 1) = (J + 1) * (2 * r₀ + J + 1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have htot : t + 1 ≤ (J + 1) * (2 * r₀ + J + 1) := by
    calc t + 1 = (Finset.range (t + 1)).card := (Finset.card_range (t + 1)).symm
      _ ≤ ((Finset.range (J + 1)).biUnion epochSet).card := Finset.card_le_card hcov
      _ ≤ ∑ j ∈ Finset.range (J + 1), (epochSet j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (J + 1), (2 * (r₀ + j) + 1) := Finset.sum_le_sum hepoch_card
      _ = (J + 1) * (2 * r₀ + J + 1) := hsum_epoch
  omega

#print axioms subdyadic_exact_rigidity
#print axioms subdyadic_cycle_unconditional_bounds
#print axioms no_nontrivial_cycle_subdyadic_unconditional
#print axioms no_nontrivial_cycle_ratio_199_unconditional
#print axioms sturmian_floor_card_le
#print axioms sturmian_trajectory_card_le
#print axioms sturmian_cycle_band_occupation_le
#print axioms cycle_subdyadic_shells_le
#print axioms cycle_subdyadic_max_entrances_le
#print axioms cycle_stretched_exp_peak_of_rhin
#print axioms unbounded_collatz_gives_injective_syr
#print axioms syr_segWord_inj_on_band
#print axioms divergent_subdyadic_visits_le
#print axioms divergent_subdyadic_sojourn_le
#print axioms divergent_pos_entropy_sojourn_le
#print axioms divergent_bounded_entrances_visits_le
#print axioms divergent_subdyadic_tube_stretched_exp

end CollatzConjecture.SturmianPacking
