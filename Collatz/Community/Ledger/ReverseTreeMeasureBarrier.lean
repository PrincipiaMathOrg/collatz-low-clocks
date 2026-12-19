import Collatz.Ledger.MixedResiduesMore
import Mathlib

/-!
# Universal Reverse-Tree Measure Barrier (`γ = 3/2`) and `(D - 1, 9D - 1)` Rigidity

Foundational obstruction results for reverse-tree rerouting on guarded `Row314`
components (Principia part `think-a9d4d8cb7889`):

1. **Universal `3`-adic Measure Barrier** (`reverse_tree_measure_lt`,
   `reverse_tree_intervalCost_lt`): Any finite prefix-free or non-redundant collection
   `W : Finset (List Bool)` of shrinking reverse shortcut words satisfying
   `C * 2 ^ w.length ≤ 3 ^ (oddCount w)` covers strictly less than `30 / (C * √C)`
   of the `3`-adic residue classes at depth `oddCount w`:
     `∑ w ∈ W, (1 : ℝ) / 3 ^ (oddCount w) < 30 / (C * √C)`.
   At `C = 2 ^ 4096 * 196609` (`Row314ExternalFrontier.intervalCost`), this total
   covered `3`-adic measure is strictly less than `2 ^ (-6165)`, proving that any
   bounded-depth or bounded-precision reverse-tree family (as in `n-3befe5adb4` /
   `n-804debd45f`) misses almost all ternary cylinders even before intersecting with
   binary lock families `Q_n`.

2. **Exact Forward Even-Shift Rigidity** (`evalWordRev_affine`,
   `evenShiftRev_one_false_no_nine_ratio`): Formalizes the exact shortcut word
   recurrence `2 ^ |w| * (T_w x + 1) = 3 ^ o * (x + 1) + evenShiftRev w` and proves
   that no two equal-length words with one even step (`e = 1`, `o = L - 1`) satisfy
   the `(D - 1, 9D - 1)` synchronization ratio `evenShiftRev w₂ = 9 * evenShiftRev w₁`.
-/

namespace CollatzConjecture.ReverseTreeMeasureBarrier

open Function

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-! ## Section 1: Shortcut Word Space & `γ = 3/2` Growth Rate -/

def oddCount : List Bool → ℕ
  | [] => 0
  | true :: t => oddCount t + 1
  | false :: t => oddCount t

@[simp] private theorem oddCount_false (w : List Bool) :
    oddCount (false :: w) = oddCount w := rfl

@[simp] private theorem oddCount_true (w : List Bool) :
    oddCount (true :: w) = oddCount w + 1 := rfl

def wordsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 =>
    ((wordsOfLen L).image (false :: ·)) ∪ ((wordsOfLen L).image (true :: ·))

theorem mem_wordsOfLen {L : ℕ} {w : List Bool} : w ∈ wordsOfLen L ↔ w.length = L := by
  induction L generalizing w with
  | zero =>
    simp [wordsOfLen]
  | succ L ih =>
    simp only [wordsOfLen, Finset.mem_union, Finset.mem_image]
    cases w with
    | nil => simp
    | cons b t =>
      cases b
      · constructor
        · rintro (⟨u, hu, h⟩ | ⟨u, _, h⟩)
          · injection h with _ hut
            subst hut
            simp [(ih.mp hu)]
          · cases h
        · intro hl
          left
          refine ⟨t, ih.mpr (by simpa using hl), rfl⟩
      · constructor
        · rintro (⟨u, _, h⟩ | ⟨u, hu, h⟩)
          · cases h
          · injection h with _ hut
            subst hut
            simp [(ih.mp hu)]
        · intro hl
          right
          refine ⟨t, ih.mpr (by simpa using hl), rfl⟩

noncomputable def weight32 (w : List Bool) : ℝ :=
  (Real.sqrt 3) ^ oddCount w / (2 * Real.sqrt 2) ^ w.length

theorem weight32_nonneg (w : List Bool) : 0 ≤ weight32 w := by
  unfold weight32
  positivity

theorem weight32_false (w : List Bool) :
    weight32 (false :: w) = (1 / (2 * Real.sqrt 2)) * weight32 w := by
  unfold weight32
  simp only [oddCount_false, List.length_cons, pow_succ']
  have hne : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hpow : (2 * Real.sqrt 2 : ℝ) ^ w.length ≠ 0 := pow_ne_zero _ hne
  field_simp

theorem weight32_true (w : List Bool) :
    weight32 (true :: w) = (Real.sqrt 3 / (2 * Real.sqrt 2)) * weight32 w := by
  unfold weight32
  simp only [oddCount_true, List.length_cons, pow_succ']
  have hne : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hpow : (2 * Real.sqrt 2 : ℝ) ^ w.length ≠ 0 := pow_ne_zero _ hne
  field_simp

noncomputable def r32 : ℝ := (Real.sqrt 3 + 1) / (2 * Real.sqrt 2)

theorem r32_pos : 0 < r32 := by
  unfold r32
  positivity

theorem r32_lt : r32 < 966 / 1000 := by
  unfold r32
  have hden : 0 < (2 * Real.sqrt 2 : ℝ) := by positivity
  rw [div_lt_iff₀ hden]
  have hs3 : Real.sqrt 3 < 1.7321 := by
    have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hsq : Real.sqrt 3 ^ 2 < (1.7321 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hs2 : (1.4142 : ℝ) < Real.sqrt 2 := by
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : (1.4142 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  linarith

theorem sum_wordsOfLen_weight32 (L : ℕ) :
    (wordsOfLen L).sum weight32 = r32 ^ L := by
  induction L with
  | zero =>
    simp [wordsOfLen, weight32, oddCount]
  | succ L ih =>
    have hdisj : Disjoint ((wordsOfLen L).image (false :: ·))
        ((wordsOfLen L).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨u, _, rfl⟩ := h1
      obtain ⟨v, _, hv⟩ := h2
      cases hv
    have hinjF : Function.Injective (fun w : List Bool => false :: w) :=
      fun _ _ h => List.cons.inj h |>.2
    have hinjT : Function.Injective (fun w : List Bool => true :: w) :=
      fun _ _ h => List.cons.inj h |>.2
    rw [wordsOfLen, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => hinjF h),
      Finset.sum_image (fun _ _ _ _ h => hinjT h)]
    have hF : ∑ w ∈ wordsOfLen L, weight32 (false :: w) =
        (1 / (2 * Real.sqrt 2)) * (wordsOfLen L).sum weight32 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => weight32_false w
    have hT : ∑ w ∈ wordsOfLen L, weight32 (true :: w) =
        (Real.sqrt 3 / (2 * Real.sqrt 2)) * (wordsOfLen L).sum weight32 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => weight32_true w
    rw [hF, hT, ih, pow_succ']
    unfold r32
    ring

private theorem geom_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have hmul : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ']
      ring
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hle1 : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) ≤ 1 := by linarith
  exact (le_div_iff₀ hpos).mpr hle1

theorem sum_all_words_lt_thirty (N : ℕ) :
    (∑ L ∈ Finset.range N, (wordsOfLen L).sum weight32) < 30 := by
  have hr1 : r32 < 1 := r32_lt.trans (by norm_num)
  have h1r : 0 < 1 - r32 := sub_pos.mpr hr1
  have h1r_ge : (34 / 1000 : ℝ) < 1 - r32 := by linarith [r32_lt]
  have hsum : ∑ L ∈ Finset.range N, (wordsOfLen L).sum weight32 =
      ∑ L ∈ Finset.range N, r32 ^ L :=
    Finset.sum_congr rfl fun L _ => sum_wordsOfLen_weight32 L
  rw [hsum]
  refine (geom_sum_le r32 (le_of_lt r32_pos) hr1 N).trans_lt ?_
  rw [div_lt_iff₀ h1r]
  linarith [r32_lt]

/-! ## Section 2: Universal `3`-Adic Measure Barrier for Shrinking Reverse Words -/

theorem measure_term_le {C : ℝ} (hC : 0 < C) (w : List Bool)
    (hfit : C * (2 : ℝ) ^ w.length ≤ (3 : ℝ) ^ oddCount w) :
    C * Real.sqrt C * (1 / (3 : ℝ) ^ oddCount w) ≤ weight32 w := by
  set o := oddCount w
  set L := w.length
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ o := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ L := by positivity
  have hden_pos : (0 : ℝ) < (2 * Real.sqrt 2 : ℝ) ^ L := by positivity
  have hsq_den : ((2 * Real.sqrt 2 : ℝ) ^ L) ^ 2 = (8 : ℝ) ^ L := by
    rw [← pow_mul, mul_comm L 2, pow_mul, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq_num : ((Real.sqrt 3 : ℝ) ^ o) ^ 2 = (3 : ℝ) ^ o := by
    rw [← pow_mul, mul_comm o 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hcube : (C * (2 : ℝ) ^ L) ^ 3 ≤ ((3 : ℝ) ^ o) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hfit 3
  have hcube_rw : C ^ 3 * (8 : ℝ) ^ L ≤ (3 : ℝ) ^ o * (3 : ℝ) ^ (2 * o) := by
    have hlhs : (C * (2 : ℝ) ^ L) ^ 3 = C ^ 3 * (8 : ℝ) ^ L := by
      rw [mul_pow, ← pow_mul, mul_comm L 3, pow_mul]
      norm_num
    have hrhs : ((3 : ℝ) ^ o) ^ 3 = (3 : ℝ) ^ o * (3 : ℝ) ^ (2 * o) := by
      rw [← pow_mul, show o * 3 = o + 2 * o by omega, pow_add]
    linarith
  have hlhs_sq : (C * Real.sqrt C * (1 / (3 : ℝ) ^ o)) ^ 2 =
      C ^ 3 / (3 : ℝ) ^ (2 * o) := by
    have hsC : Real.sqrt C ^ 2 = C := Real.sq_sqrt (le_of_lt hC)
    rw [mul_pow, mul_pow, div_pow, one_pow, ← pow_mul, mul_comm o 2, pow_mul, hsC]
    ring
  have hrhs_sq : (weight32 w) ^ 2 = (3 : ℝ) ^ o / (8 : ℝ) ^ L := by
    unfold weight32
    rw [div_pow, hsq_num, hsq_den]
  have hsq_le : (C * Real.sqrt C * (1 / (3 : ℝ) ^ o)) ^ 2 ≤ (weight32 w) ^ 2 := by
    rw [hlhs_sq, hrhs_sq, div_le_div_iff₀ (by positivity) h8pos]
    exact hcube_rw
  nlinarith [weight32_nonneg w]

theorem reverse_tree_measure_lt {C : ℝ} (hC : 0 < C) (W : Finset (List Bool))
    (hW : ∀ w ∈ W, C * (2 : ℝ) ^ w.length ≤ (3 : ℝ) ^ oddCount w) :
    (∑ w ∈ W, (1 : ℝ) / (3 : ℝ) ^ oddCount w) < 30 / (C * Real.sqrt C) := by
  let N := W.sup List.length + 1
  have hsub : W ⊆ (Finset.range N).biUnion wordsOfLen := by
    intro w hw
    rw [Finset.mem_biUnion]
    refine ⟨w.length, Finset.mem_range.mpr ?_, mem_wordsOfLen.mpr rfl⟩
    have hle : w.length ≤ W.sup List.length := Finset.le_sup hw
    omega
  have hdisj : ∀ L₁ ∈ Finset.range N, ∀ L₂ ∈ Finset.range N, L₁ ≠ L₂ →
      Disjoint (wordsOfLen L₁) (wordsOfLen L₂) := by
    intro L₁ _ L₂ _ hne
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_wordsOfLen] at h1 h2
    exact hne (h1.symm.trans h2)
  have hW_le : ∑ w ∈ W, C * Real.sqrt C * (1 / (3 : ℝ) ^ oddCount w) ≤
      ∑ w ∈ W, weight32 w :=
    Finset.sum_le_sum fun w hw => measure_term_le hC w (hW w hw)
  have hW_union : ∑ w ∈ W, weight32 w ≤
      ∑ w ∈ (Finset.range N).biUnion wordsOfLen, weight32 w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => weight32_nonneg w)
  have hbi : ∑ w ∈ (Finset.range N).biUnion wordsOfLen, weight32 w =
      ∑ L ∈ Finset.range N, (wordsOfLen L).sum weight32 :=
    Finset.sum_biUnion hdisj
  have htot : C * Real.sqrt C * ∑ w ∈ W, (1 : ℝ) / (3 : ℝ) ^ oddCount w < 30 := by
    rw [Finset.mul_sum]
    exact hW_le.trans_lt (hW_union.trans_lt (hbi ▸ sum_all_words_lt_thirty N))
  exact (lt_div_iff₀' (by positivity)).mpr htot

private theorem two_pow_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n :=
  pow_pos (by norm_num) n

/-- At `C = (2 ^ 256) ^ 16 * 196609 = 2 ^ 4096 * 196609` (`Row314ExternalFrontier.intervalCost`),
    any finite set of shrinking reverse-tree words covers strictly less than
    `((2 ^ 256) ^ 24 * 2 ^ 21)⁻¹ = 2 ^ (-6165)` of the `3`-adic residue space. -/
noncomputable def intervalCostR : ℝ := ((2 : ℝ) ^ 256) ^ 16 * 196609

theorem reverse_tree_intervalCost_lt (W : Finset (List Bool))
    (hW : ∀ w ∈ W, intervalCostR * (2 : ℝ) ^ w.length ≤ (3 : ℝ) ^ oddCount w) :
    (∑ w ∈ W, (1 : ℝ) / (3 : ℝ) ^ oddCount w) < 1 / (((2 : ℝ) ^ 256) ^ 24 * (2 : ℝ) ^ 21) := by
  have h256 : (0 : ℝ) < (2 : ℝ) ^ 256 := two_pow_pos 256
  have h2_8_pos : (0 : ℝ) < ((2 : ℝ) ^ 256) ^ 8 := pow_pos h256 8
  have h2_16_pos : (0 : ℝ) < ((2 : ℝ) ^ 256) ^ 16 := pow_pos h256 16
  have h2_24_pos : (0 : ℝ) < ((2 : ℝ) ^ 256) ^ 24 := pow_pos h256 24
  have h2_21_pos : (0 : ℝ) < (2 : ℝ) ^ 21 := two_pow_pos 21
  have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ 256) ^ 24 * (2 : ℝ) ^ 21 := mul_pos h2_24_pos h2_21_pos
  have hC : 0 < intervalCostR := by
    unfold intervalCostR
    exact mul_pos h2_16_pos (by norm_num)
  refine (reverse_tree_measure_lt hC W hW).trans ?_
  have h2sq : ((2 : ℝ) ^ 256) ^ 16 = (((2 : ℝ) ^ 256) ^ 8) ^ 2 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul]
  have hsqrtC : Real.sqrt intervalCostR = ((2 : ℝ) ^ 256) ^ 8 * Real.sqrt 196609 := by
    unfold intervalCostR
    rw [Real.sqrt_mul (le_of_lt h2_16_pos), h2sq, Real.sqrt_sq (le_of_lt h2_8_pos)]
  have hs196 : (443 : ℝ) < Real.sqrt 196609 := by
    have hpos : 0 ≤ Real.sqrt 196609 := Real.sqrt_nonneg _
    have hsq : (443 : ℝ) ^ 2 < Real.sqrt 196609 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have h30 : (30 : ℝ) * (2 : ℝ) ^ 21 < 196609 * Real.sqrt 196609 := by
    have : (30 : ℝ) * (2 : ℝ) ^ 21 < 196609 * 443 := by norm_num
    linarith
  have hpow24 : ((2 : ℝ) ^ 256) ^ 16 * ((2 : ℝ) ^ 256) ^ 8 = ((2 : ℝ) ^ 256) ^ 24 := by
    rw [← pow_add]
  have hprod : intervalCostR * Real.sqrt intervalCostR =
      ((2 : ℝ) ^ 256) ^ 24 * (196609 * Real.sqrt 196609) := by
    rw [hsqrtC]
    unfold intervalCostR
    rw [mul_assoc, mul_left_comm 196609 (((2 : ℝ) ^ 256) ^ 8), ← mul_assoc, hpow24]
  have hnum_lt : 30 * (((2 : ℝ) ^ 256) ^ 24 * (2 : ℝ) ^ 21) <
      intervalCostR * Real.sqrt intervalCostR := by
    calc 30 * (((2 : ℝ) ^ 256) ^ 24 * (2 : ℝ) ^ 21)
        = ((2 : ℝ) ^ 256) ^ 24 * ((30 : ℝ) * (2 : ℝ) ^ 21) := by ring
      _ < ((2 : ℝ) ^ 256) ^ 24 * (196609 * Real.sqrt 196609) :=
          mul_lt_mul_of_pos_left h30 h2_24_pos
      _ = intervalCostR * Real.sqrt intervalCostR := hprod.symm
  have hsqrtC_pos : 0 < intervalCostR * Real.sqrt intervalCostR := by
    rw [hprod]
    exact mul_pos h2_24_pos (mul_pos (by norm_num) (lt_trans (by norm_num) hs196))
  rw [div_lt_div_iff₀ hsqrtC_pos hden_pos, one_mul]
  exact hnum_lt

/-! ## Section 3: Exact Affine Rigidity of the `(D - 1, 9D - 1)` Pair -/

def shortcutWordStep (b : Bool) (x : ℕ) : ℕ :=
  if b then (3 * x + 1) / 2 else x / 2

def evalWordRev : List Bool → ℕ → ℕ
  | [], x => x
  | b :: t, x => shortcutWordStep b (evalWordRev t x)

def evenShiftRev : List Bool → ℕ
  | [] => 0
  | true :: t => 3 * evenShiftRev t
  | false :: t => evenShiftRev t + 2 ^ t.length

/-- Exact forward even-shift identity (when parity matches `w`, in exact step order):
    we formulate directly via `shortcutStep` when every prefix step has parity `b`. -/
def ValidParityRev : List Bool → ℕ → Prop
  | [], _ => True
  | true :: t, x => ValidParityRev t x ∧ evalWordRev t x % 2 = 1
  | false :: t, x => ValidParityRev t x ∧ evalWordRev t x % 2 = 0

theorem evalWordRev_eq_shortcutStep {w : List Bool} {x : ℕ} (hv : ValidParityRev w x) :
    evalWordRev w x =
      (match w with
      | [] => x
      | _ :: t => shortcutStep (evalWordRev t x)) := by
  cases w with
  | nil => rfl
  | cons b t =>
    simp only [evalWordRev, shortcutWordStep]
    cases b
    · have hp : evalWordRev t x % 2 = 0 := hv.2
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold shortcutStep
      rw [ite_eq_left (Nat.even_iff.mpr hp)]
    · have hp : evalWordRev t x % 2 = 1 := hv.2
      simp only [↓reduceIte]
      unfold shortcutStep
      rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

theorem evalWordRev_affine {w : List Bool} {x : ℕ} (hv : ValidParityRev w x) :
    2 ^ w.length * (evalWordRev w x + 1) =
      3 ^ oddCount w * (x + 1) + evenShiftRev w := by
  induction w with
  | nil => simp [evalWordRev, oddCount, evenShiftRev]
  | cons b t ih =>
    cases b
    · have ih' := ih hv.1
      have hp : evalWordRev t x % 2 = 0 := hv.2
      have hdiv : 2 * (evalWordRev t x / 2 + 1) = evalWordRev t x + 2 := by omega
      simp only [evalWordRev, shortcutWordStep, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, oddCount_false, evenShiftRev, pow_succ']
      calc 2 * 2 ^ t.length * (evalWordRev t x / 2 + 1)
          = 2 ^ t.length * (2 * (evalWordRev t x / 2 + 1)) := by ring
        _ = 2 ^ t.length * (evalWordRev t x + 1 + 1) := by rw [hdiv]
        _ = 2 ^ t.length * (evalWordRev t x + 1) + 2 ^ t.length := by ring
        _ = 3 ^ oddCount t * (x + 1) + (evenShiftRev t + 2 ^ t.length) := by
            rw [ih']; ring
    · have ih' := ih hv.1
      have hp : evalWordRev t x % 2 = 1 := hv.2
      have hdiv : 2 * ((3 * evalWordRev t x + 1) / 2 + 1) = 3 * (evalWordRev t x + 1) := by omega
      simp only [evalWordRev, shortcutWordStep, ↓reduceIte,
        List.length_cons, oddCount_true, evenShiftRev]
      rw [pow_succ', pow_succ']
      calc 2 * 2 ^ t.length * ((3 * evalWordRev t x + 1) / 2 + 1)
          = 2 ^ t.length * (2 * ((3 * evalWordRev t x + 1) / 2 + 1)) := by ring
        _ = 3 * (2 ^ t.length * (evalWordRev t x + 1)) := by rw [hdiv]; ring
        _ = 3 * (3 ^ oddCount t * (x + 1) + evenShiftRev t) := by rw [ih']
        _ = 3 * 3 ^ oddCount t * (x + 1) + 3 * evenShiftRev t := by ring

theorem evenShiftRev_all_true (w : List Bool) (hall : oddCount w = w.length) :
    evenShiftRev w = 0 := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b
    · have hle : oddCount t ≤ t.length := by
        clear ih hall
        induction t with
        | nil => simp [oddCount]
        | cons b' t' ih' => cases b' <;> simp [oddCount] at * <;> omega
      simp [oddCount] at hall
      omega
    · simp [oddCount, evenShiftRev] at hall ⊢
      exact ih hall

theorem evenShiftRev_one_false_form (w : List Bool) (he : oddCount w + 1 = w.length) :
    ∃ i j : ℕ, i + j + 1 = w.length ∧ evenShiftRev w = 2 ^ i * 3 ^ j := by
  induction w with
  | nil => simp [oddCount] at he
  | cons b t ih =>
    cases b
    · simp only [oddCount, List.length_cons] at he
      have hall : oddCount t = t.length := by omega
      refine ⟨t.length, 0, by simp, ?_⟩
      simp [evenShiftRev, evenShiftRev_all_true t hall]
    · simp only [oddCount, List.length_cons] at he
      obtain ⟨i, j, hlen, hval⟩ := ih (by omega)
      refine ⟨i, j + 1, by simp; omega, ?_⟩
      simp only [evenShiftRev, hval, pow_succ']
      ring

private theorem pow2_mul_pow3_inj {i₁ j₁ i₂ j₂ : ℕ}
    (h : 2 ^ i₁ * 3 ^ j₁ = 2 ^ i₂ * 3 ^ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : 2 ^ (i₁ + 1) ∣ 2 ^ i₂ * 3 ^ j₂ :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hlt) _
      rw [← h, pow_succ] at hd
      have h2pos : 0 < 2 ^ i₁ := Nat.pow_pos (by decide)
      have hd3 : 2 ∣ 3 ^ j₁ := Nat.dvd_of_mul_dvd_mul_left h2pos hd
      have hcop : Nat.Coprime 2 (3 ^ j₁) := (by decide : Nat.Coprime 2 3).pow_right j₁
      exact (by decide : ¬ 2 ∣ 1) (hcop.dvd_of_dvd_mul_right (by simpa using hd3))
    · have hd : 2 ^ (i₂ + 1) ∣ 2 ^ i₁ * 3 ^ j₁ :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hgt) _
      rw [h, pow_succ] at hd
      have h2pos : 0 < 2 ^ i₂ := Nat.pow_pos (by decide)
      have hd3 : 2 ∣ 3 ^ j₂ := Nat.dvd_of_mul_dvd_mul_left h2pos hd
      have hcop : Nat.Coprime 2 (3 ^ j₂) := (by decide : Nat.Coprime 2 3).pow_right j₂
      exact (by decide : ¬ 2 ∣ 1) (hcop.dvd_of_dvd_mul_right (by simpa using hd3))
  subst hi
  have hj : 3 ^ j₁ = 3 ^ j₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h
  exact ⟨rfl, Nat.pow_right_injective (by decide) hj⟩

/-- No two equal-length words with one even step each can satisfy `evenShiftRev w₂ = 9 * evenShiftRev w₁`
    (the `(D - 1, 9D - 1)` synchronization ratio fails algebraically at `e = 1`). -/
theorem evenShiftRev_one_false_no_nine_ratio {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length)
    (he₁ : oddCount w₁ + 1 = w₁.length) (he₂ : oddCount w₂ + 1 = w₂.length) :
    evenShiftRev w₂ ≠ 9 * evenShiftRev w₁ := by
  intro heq
  obtain ⟨i₁, j₁, hl₁, hv₁⟩ := evenShiftRev_one_false_form w₁ he₁
  obtain ⟨i₂, j₂, hl₂, hv₂⟩ := evenShiftRev_one_false_form w₂ he₂
  rw [hv₁, hv₂] at heq
  have hmul : 2 ^ i₂ * 3 ^ j₂ = 2 ^ i₁ * 3 ^ (j₁ + 2) := by
    calc 2 ^ i₂ * 3 ^ j₂ = 9 * (2 ^ i₁ * 3 ^ j₁) := heq
      _ = 2 ^ i₁ * (3 ^ j₁ * 3 ^ 2) := by ring
      _ = 2 ^ i₁ * 3 ^ (j₁ + 2) := by rw [← pow_add]
  obtain ⟨hi, hj⟩ := pow2_mul_pow3_inj hmul
  omega

#print axioms r32_lt
#print axioms sum_wordsOfLen_weight32
#print axioms sum_all_words_lt_thirty
#print axioms measure_term_le
#print axioms reverse_tree_measure_lt
#print axioms reverse_tree_intervalCost_lt
#print axioms evalWordRev_affine
#print axioms evenShiftRev_one_false_no_nine_ratio

end CollatzConjecture.ReverseTreeMeasureBarrier
