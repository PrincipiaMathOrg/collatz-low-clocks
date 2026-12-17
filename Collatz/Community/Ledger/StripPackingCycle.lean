import Mathlib
import Collatz.Ledger.CycleComparison
import Collatz.Ledger.CycleRealization
import Collatz.Community.Ledger.PeriodicRankExclusion

/-!
# Backward 3-adic strip-entropy packing for general positive Collatz cycles

A general method for excluding positive-entropy bounded-span Collatz cycles and bounding
band occupation / excursion frequencies on arbitrary positive Collatz cycles, without
requiring long repeated stretches, coprimality, dimer alphabets, or zero-defect rank forcing.

## Main components

1. **Exact rational bracket for `log₂ 3`** (`log2_3_gt`, `log2_3_lt`):
   `1054 / 665 < log 3 / log 2 < 485 / 306`.
2. **Minimum-split nonlinear Markov supersolution** (`pointWalk_weighted_sum_le`,
   `stripWord_card_le`): any positive integer vector `v` of length `M` passing the pure-`ℕ`
   certificate check `certCheck wNum wDen M aMax P Q v = true` bounds the cardinality of any
   finite set `S` of length-`r` words in `StripWord (wNum / wDen)` by
   `vmin^2 * Q^r * S.card ≤ (r + 1) * v[0] * v[M - 1] * P^r`.
3. **Backward 3-adic cycle packing & universal excursion bound** (`segWord_inj_on_band`,
   `cycle_band_occupation_le`, `cycle_length_le_of_strip`): for any positive integral cycle
   word `w`, distinct cycle states in a band `[lo, hi]` with `hi - lo < 2 * 3^r` have
   pairwise distinct `r`-step past valuation words; hence band occupation is bounded by
   `entrances * r + stripCount`.
4. **Certified positive topological entropy** (`exists_exponential_strip_words_21_20`):
   inside `W = 21 / 20`, explicit length-12 and length-41 branching blocks produce at least
   `2^m` distinct words of exact length `41 * m` in `StripWord (21 / 20)`.
5. **Certified cycle exclusions & unconditional Diophantine power bounds**:
   * `no_cycle_ratio_206_of_rhin`: under `PeriodicRank.RhinTwoLogBound`, no nontrivial
     primitive integral cycle with `100 * xMax ≤ 206 * xMin` and `700 ≤ xMin` has length
     `≥ 10^20` (pure-`ℕ` elimination via `(53/50)^18 < 3`).
   * `diophantine_power_bound_229`: unconditionally, `100 * xMax ≤ 229 * xMin` and
     `1000 ≤ xMin` force `k^6 ≤ (3 * (r + 1))^6 * 3^r` (beating Wu–Wang's exponent `4.117`).
   * `legendre_threshold_ratio_340`: unconditionally (zero external hypotheses),
     `10 * xMax ≤ 34 * xMin` and `500 ≤ xMin` force `k^15 ≤ (2 * (r + 1))^15 * 3^(7 * r)`
     and hence `0 < w.sum / w.length - log₂ 3 < 1 / (2 * w.length^2)` for all sufficiently
     large `w.length`, placing `w.sum / w.length` inside Legendre's convergent threshold.
-/

namespace CollatzConjecture.StripPackingCycle

open Finset

/-! ### Section 1: Exact rational bracket for `log₂ 3` -/

noncomputable def log2_3 : ℝ := Real.log 3 / Real.log 2

lemma log2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma pow_lt_pow_log {x y a b : ℕ} (hx : 0 < x) (h : x ^ a < y ^ b) :
    (a : ℝ) * Real.log (x : ℝ) < (b : ℝ) * Real.log (y : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hR : ((x : ℝ) ^ a) < (y : ℝ) ^ b := by exact_mod_cast h
  have hlog := Real.log_lt_log (pow_pos hxR a) hR
  rwa [Real.log_pow, Real.log_pow] at hlog

lemma log2_3_gt : (1054 : ℝ) / 665 < log2_3 := by
  unfold log2_3
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 665) log2_pos]
  have hpowN : (2 : ℕ) ^ 1054 < 3 ^ 665 := by
    rw [show (1054 : ℕ) = 200 * 5 + 54 by rfl, show (665 : ℕ) = 200 * 3 + 65 by rfl,
      pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  have hlog := pow_lt_pow_log (x := 2) (y := 3) (a := 1054) (b := 665) (by norm_num) hpowN
  norm_num at hlog
  linarith

lemma log2_3_lt : log2_3 < (485 : ℝ) / 306 := by
  unfold log2_3
  rw [div_lt_div_iff₀ log2_pos (by norm_num : (0 : ℝ) < 306)]
  have hpowN : (3 : ℕ) ^ 306 < 2 ^ 485 := by
    rw [show (306 : ℕ) = 153 * 2 by rfl, show (485 : ℕ) = 242 * 2 + 1 by rfl,
      pow_add, pow_mul, pow_mul]
    norm_num
  have hlog := pow_lt_pow_log (x := 3) (y := 2) (a := 306) (b := 485) (by norm_num) hpowN
  norm_num at hlog
  linarith

lemma three_mul_log2_gt_two : (2 : ℝ) < 3 * Real.log 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 < 8 := by
    have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) h2
  rw [Real.log_exp] at hlog
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  linarith

/-! ### Section 2: Strip words, minimum-split, and Markov supersolution certificates -/

noncomputable def drift (u : List ℕ) : ℝ :=
  (u.length : ℝ) * log2_3 - (u.sum : ℝ)

lemma drift_nil : drift [] = 0 := by simp [drift]

lemma drift_cons (a : ℕ) (u : List ℕ) :
    drift (a :: u) = (log2_3 - (a : ℝ)) + drift u := by
  simp only [drift, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
  ring

lemma drift_append (u v : List ℕ) : drift (u ++ v) = drift u + drift v := by
  simp only [drift, List.length_append, List.sum_append, Nat.cast_add]
  ring

lemma drift_reverse (u : List ℕ) : drift u.reverse = drift u := by
  simp [drift]

/-- A word `u` starting at height `h₀` stays in `[0, W]` at every prefix. -/
def PointWalk (W h₀ : ℝ) (u : List ℕ) : Prop :=
  (∀ a ∈ u, 1 ≤ a) ∧ ∀ t ≤ u.length, 0 ≤ h₀ + drift (u.take t) ∧ h₀ + drift (u.take t) ≤ W

/-- A word `u` has total drift oscillation at most `W`. -/
def StripWord (W : ℝ) (u : List ℕ) : Prop :=
  (∀ a ∈ u, 1 ≤ a) ∧ ∀ i ≤ u.length, ∀ j ≤ u.length, drift (u.take j) - drift (u.take i) ≤ W

lemma pointWalk_cons_iff {W h₀ : ℝ} {a : ℕ} {u : List ℕ} :
    PointWalk W h₀ (a :: u) ↔
      1 ≤ a ∧ 0 ≤ h₀ ∧ h₀ ≤ W ∧ PointWalk W (h₀ + (log2_3 - (a : ℝ))) u := by
  constructor
  · rintro ⟨ha, hbd⟩
    have h0 := hbd 0 (Nat.zero_le _)
    simp only [List.take_zero, drift_nil, add_zero] at h0
    refine ⟨ha a (by simp), h0.1, h0.2, fun b hb => ha b (by simp [hb]), ?_⟩
    intro t ht
    have h1 := hbd (t + 1) (by simp; omega)
    simp only [List.take_succ_cons, drift_cons] at h1
    constructor <;> linarith
  · rintro ⟨ha1, h0lo, h0hi, hu_pos, hu_bd⟩
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha1
      · exact hu_pos b hb
    · intro t ht
      cases t with
      | zero => simp [drift_nil, h0lo, h0hi]
      | succ t =>
        simp only [List.length_cons] at ht
        have h1 := hu_bd t (by omega)
        simp only [List.take_succ_cons, drift_cons]
        constructor <;> linarith

/-- Zero-inflation minimum-split decomposition: every strip word splits at its minimum
prefix drift into a reversed walk starting at `W` and a forward walk starting at `0`. -/
lemma exists_pointWalk_split {W : ℝ} {u : List ℕ} (hu : StripWord W u) :
    ∃ t ≤ u.length, PointWalk W W (u.take t).reverse ∧ PointWalk W 0 (u.drop t) := by
  obtain ⟨hpos, hosc⟩ := hu
  have hne : (Finset.range (u.length + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image (Finset.range (u.length + 1))
    (fun i => drift (u.take i)) hne
  have ht : t ≤ u.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
  refine ⟨t, ht, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a ha
    rw [List.mem_reverse] at ha
    exact hpos a (List.mem_of_mem_take ha)
  · intro m hm
    rw [List.length_reverse, List.length_take_of_le ht] at hm
    have hsplit : u.take (t - m) ++ ((u.take t).reverse.take m).reverse = u.take t := by
      have h1 : (u.take t).reverse.take m = ((u.take t).drop (t - m)).reverse := by
        rw [List.take_reverse, List.length_take_of_le ht]
      rw [h1, List.reverse_reverse]
      have h2 : u.take (t - m) = (u.take t).take (t - m) := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [h2, List.take_append_drop]
    have hdr : drift ((u.take t).reverse.take m) = drift (u.take t) - drift (u.take (t - m)) := by
      have := congrArg drift hsplit
      rw [drift_append, drift_reverse] at this
      linarith
    have hle1 : drift (u.take t) ≤ drift (u.take (t - m)) :=
      ht_min (t - m) (Finset.mem_range.mpr (by omega))
    have hle2 : drift (u.take (t - m)) - drift (u.take t) ≤ W :=
      hosc t ht (t - m) (by omega)
    rw [hdr]
    constructor <;> linarith
  · intro a ha
    exact hpos a (List.mem_of_mem_drop ha)
  · intro m hm
    rw [List.length_drop] at hm
    have hsplit : u.take t ++ (u.drop t).take m = u.take (t + m) := by
      rw [List.take_add]
    have hdr : drift ((u.drop t).take m) = drift (u.take (t + m)) - drift (u.take t) := by
      have := congrArg drift hsplit
      rw [drift_append] at this
      linarith
    have hle1 : drift (u.take t) ≤ drift (u.take (t + m)) :=
      ht_min (t + m) (Finset.mem_range.mpr (by omega))
    have hle2 : drift (u.take (t + m)) - drift (u.take t) ≤ W :=
      hosc t ht (t + m) (by omega)
    rw [hdr]
    constructor <;> linarith

/-- Balanced binary tree for `O(log M)` kernel-depth lookup of supersolution weights `v[i]`. -/
inductive NatTree where
  | leaf (val : ℕ)
  | node (even odd : NatTree)

/-- Depth-8 bitwise lookup on `NatTree`. -/
def NatTree.get : NatTree → ℕ → ℕ
  | .leaf x, _ => x
  | .node e o, i => if i % 2 = 0 then e.get (i / 2) else o.get (i / 2)

/-- Divide-and-conquer boolean check over `[lo, lo + 2^d) ∩ [0, M)` with recursion depth `d`. -/
def allBelow (M : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => if lo < M then f lo else true
  | d + 1, lo => allBelow M f d lo && allBelow M f d (lo + 2 ^ d)

lemma allBelow_sound (M : ℕ) (f : ℕ → Bool) :
    ∀ d lo, allBelow M f d lo = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → i < M → f i = true
  | 0, lo, h, i, h1, h2, hM => by
    have : i = lo := by omega
    subst this
    simpa [allBelow, hM] using h
  | d + 1, lo, h, i, h1, h2, hM => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hlt : i < lo + 2 ^ d
    · exact allBelow_sound M f d lo h.1 i h1 hlt hM
    · exact allBelow_sound M f d (lo + 2 ^ d) h.2 i (by omega) (by rw [pow_succ] at h2; omega) hM

/-- Pure-`ℕ` maximum of `v.get j` over `j ∈ [jLo, jLo + k]`. -/
def binMaxGo (v : NatTree) (jLo : ℕ) : ℕ → ℕ
  | 0 => v.get jLo
  | k + 1 => max (binMaxGo v jLo k) (v.get (jLo + k + 1))

def binMax (v : NatTree) (jLo jHi : ℕ) : ℕ :=
  binMaxGo v jLo (jHi - jLo)

lemma get_le_binMaxGo (v : NatTree) (jLo : ℕ) :
    ∀ k j, jLo ≤ j → j ≤ jLo + k → v.get j ≤ binMaxGo v jLo k
  | 0, j, h1, h2 => by
    have : j = jLo := by omega
    subst this; exact le_rfl
  | k + 1, j, h1, h2 => by
    by_cases hj : j = jLo + k + 1
    · subst hj; exact le_max_right _ _
    · exact le_trans (get_le_binMaxGo v jLo k j h1 (by omega)) (le_max_left _ _)

lemma get_le_binMax (v : NatTree) {jLo jHi j : ℕ} (hj1 : jLo ≤ j) (hj2 : j ≤ jHi) :
    v.get j ≤ binMax v jLo jHi :=
  get_le_binMaxGo v jLo (jHi - jLo) j hj1 (by omega)

/-- Pure-`ℕ` contribution of step `a` from bin `i` in the rational-bracketed Markov cover. -/
def stepContrib (wNum wDen M : ℕ) (v : NatTree) (i a : ℕ) : ℕ :=
  let U := 306 * wNum
  let V := 665 * wNum
  let lhsHi := (i + 1) * U + 485 * wDen * M
  let rhsHi := a * (306 * wDen * M)
  let lhsLo := i * V + 1054 * wDen * M
  let rhsLo := a * (665 * wDen * M)
  if rhsHi ≤ lhsHi ∧ lhsLo ≤ M * V + rhsLo then
    let jHi := min (M - 1) ((lhsHi - rhsHi) / U)
    let jLo := if lhsLo ≤ rhsLo then 0 else (lhsLo - rhsLo - 1) / V
    if jLo ≤ jHi then binMax v jLo jHi else 0
  else 0

/-- Total Markov upper-bound sum from bin `i` over `a ∈ [1, aMax]`. -/
def stepSum (wNum wDen M : ℕ) (v : NatTree) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => stepSum wNum wDen M v i a + stepContrib wNum wDen M v i (a + 1)

/-- Pure-`ℕ` low-depth verifier for a nonlinear Markov supersolution `(v, P/Q)`. -/
def certCheck (wNum wDen M aMax P Q : ℕ) (v : NatTree) : Bool :=
  decide (0 < wNum) && decide (0 < wDen) && decide (0 < M) && decide (M ≤ 256) &&
  decide (0 < Q) && decide (306 * wNum + 485 * wDen ≤ 306 * wDen * (aMax + 1)) &&
  allBelow M (fun i => decide (Q * stepSum wNum wDen M v i aMax ≤ P * v.get i)) 8 0

/-- Bin index of `h ∈ [0, W]` in the `M`-bin uniform partition of `[0, W]`. -/
noncomputable def binOf (W : ℝ) (M : ℕ) (h : ℝ) : ℕ :=
  min (M - 1) (Nat.floor (h * (M : ℝ) / W))

lemma binOf_lt {W : ℝ} {M : ℕ} (hM : 0 < M) (h : ℝ) : binOf W M h < M := by
  unfold binOf
  omega

lemma binOf_zero {W : ℝ} {M : ℕ} : binOf W M 0 = 0 := by
  simp [binOf]

lemma binOf_top {W : ℝ} {M : ℕ} (hW : 0 < W) (hM : 0 < M) : binOf W M W = M - 1 := by
  unfold binOf
  have h1 : W * (M : ℝ) / W = (M : ℝ) := by field_simp [hW.ne']
  rw [h1, Nat.floor_natCast]
  omega

lemma binOf_bounds {W : ℝ} {M : ℕ} (hW : 0 < W) (hM : 0 < M) {h : ℝ}
    (hlo : 0 ≤ h) (hhi : h ≤ W) :
    ((binOf W M h : ℕ) : ℝ) * (W / (M : ℝ)) ≤ h ∧
      h ≤ (((binOf W M h : ℕ) + 1 : ℕ) : ℝ) * (W / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hqnn : 0 ≤ h * (M : ℝ) / W := by positivity
  set n := Nat.floor (h * (M : ℝ) / W) with hn
  unfold binOf
  rw [← hn]
  by_cases hlt : n < M
  · have hmin : min (M - 1) n = n := by omega
    rw [hmin]
    have hfl1 : (n : ℝ) ≤ h * (M : ℝ) / W := Nat.floor_le hqnn
    have hfl2 : h * (M : ℝ) / W < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hW] at hfl1
    rw [div_lt_iff₀ hW] at hfl2
    constructor
    · rw [mul_div_assoc', div_le_iff₀ hMpos]; linarith
    · push_cast; rw [mul_div_assoc', le_div_iff₀ hMpos]; linarith
  · have hmin : min (M - 1) n = M - 1 := by omega
    rw [hmin]
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM]; norm_num
    have hMge : (M : ℝ) ≤ h * (M : ℝ) / W := by
      have : M ≤ n := by omega
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hqnn)
    rw [le_div_iff₀ hW] at hMge
    have hEq : h = W := by nlinarith
    rw [hEq]
    constructor
    · rw [hM1, mul_div_assoc', div_le_iff₀ hMpos]; nlinarith
    · rw [show (M - 1) + 1 = M by omega]
      rw [mul_div_assoc', le_div_iff₀ hMpos]; nlinarith

lemma step_le_aMax {wNum wDen aMax : ℕ} (hDpos : 0 < wDen)
    (haMax : 306 * wNum + 485 * wDen ≤ 306 * wDen * (aMax + 1))
    {h : ℝ} {a : ℕ} (hh : h ≤ (wNum : ℝ) / wDen)
    (hnext : 0 ≤ h + (log2_3 - (a : ℝ))) : a ≤ aMax := by
  have h1 : (a : ℝ) < (wNum : ℝ) / wDen + 485 / 306 := by
    linarith [log2_3_lt]
  have hD : (0 : ℝ) < wDen := by exact_mod_cast hDpos
  have h2 : (a : ℝ) * (306 * (wDen : ℝ)) < 306 * (wNum : ℝ) + 485 * (wDen : ℝ) := by
    have := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < 306 * wDen by positivity)
    field_simp [hD.ne'] at this
    linarith
  have h3 : a * (306 * wDen) < 306 * wNum + 485 * wDen := by exact_mod_cast h2
  have h4 : a * (306 * wDen) < (aMax + 1) * (306 * wDen) := by
    calc a * (306 * wDen) < 306 * wNum + 485 * wDen := h3
      _ ≤ 306 * wDen * (aMax + 1) := haMax
      _ = (aMax + 1) * (306 * wDen) := by ring
  have h5 : a < aMax + 1 := Nat.lt_of_mul_lt_mul_right h4
  omega

/-- Soundness of `stepContrib`: if a step `a` maps `h ∈ bin i` to `h' ∈ bin j` inside `[0, W]`,
then `v.get j ≤ stepContrib wNum wDen M v i a`. -/
lemma get_le_stepContrib {wNum wDen M : ℕ} (v : NatTree)
    (hwNum : 0 < wNum) (hwDen : 0 < wDen) (hM : 0 < M)
    {h : ℝ} {a : ℕ}
    (h0 : 0 ≤ h) (h1 : h ≤ (wNum : ℝ) / wDen)
    (h0' : 0 ≤ h + (log2_3 - (a : ℝ))) (h1' : h + (log2_3 - (a : ℝ)) ≤ (wNum : ℝ) / wDen) :
    v.get (binOf ((wNum : ℝ) / wDen) M (h + (log2_3 - (a : ℝ)))) ≤
      stepContrib wNum wDen M v (binOf ((wNum : ℝ) / wDen) M h) a := by
  set W : ℝ := (wNum : ℝ) / wDen
  have hW : 0 < W := div_pos (by exact_mod_cast hwNum) (by exact_mod_cast hwDen)
  set i := binOf W M h
  set j := binOf W M (h + (log2_3 - (a : ℝ)))
  have hi_bd := binOf_bounds hW hM h0 h1
  have hj_bd := binOf_bounds hW hM h0' h1'
  have hj_lt : j < M := binOf_lt hM _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hDpos : (0 : ℝ) < wDen := by exact_mod_cast hwDen
  have hUpR : (j : ℝ) * (W / M) ≤ ((i + 1 : ℕ) : ℝ) * (W / M) + 485 / 306 - (a : ℝ) := by
    linarith [hi_bd.2, hj_bd.1, log2_3_lt]
  have hUpN : j * (306 * wNum) + a * (306 * wDen * M) ≤
      (i + 1) * (306 * wNum) + 485 * wDen * M := by
    have hm : (0 : ℝ) < 306 * wDen * M := by positivity
    have hmul := mul_le_mul_of_nonneg_right hUpR hm.le
    have hW_eq : W / (M : ℝ) * (306 * (wDen : ℝ) * (M : ℝ)) = 306 * (wNum : ℝ) := by
      dsimp only [W]; field_simp [hDpos.ne', hMpos.ne']
    have hmul' : (j : ℝ) * (306 * wNum) + (a : ℝ) * (306 * wDen * M) ≤
        ((i + 1 : ℕ) : ℝ) * (306 * wNum) + 485 * wDen * M := by
      have t1 : (j : ℝ) * (W / M) * (306 * wDen * M) = (j : ℝ) * (306 * wNum) := by
        rw [mul_assoc, hW_eq]
      have t2 : ((i + 1 : ℕ) : ℝ) * (W / M) * (306 * wDen * M) =
          ((i + 1 : ℕ) : ℝ) * (306 * wNum) := by
        rw [mul_assoc, hW_eq]
      linarith
    exact_mod_cast hmul'
  have hLoR : (i : ℝ) * (W / M) + 1054 / 665 - (a : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (W / M) := by
    linarith [hi_bd.1, hj_bd.2, log2_3_gt]
  have hLoN : i * (665 * wNum) + 1054 * wDen * M ≤
      (j + 1) * (665 * wNum) + a * (665 * wDen * M) := by
    have hm : (0 : ℝ) < 665 * wDen * M := by positivity
    have hmul := mul_le_mul_of_nonneg_right hLoR hm.le
    have hW_eq : W / (M : ℝ) * (665 * (wDen : ℝ) * (M : ℝ)) = 665 * (wNum : ℝ) := by
      dsimp only [W]; field_simp [hDpos.ne', hMpos.ne']
    have hmul' : (i : ℝ) * (665 * wNum) + 1054 * wDen * M ≤
        ((j + 1 : ℕ) : ℝ) * (665 * wNum) + (a : ℝ) * (665 * wDen * M) := by
      have t1 : (i : ℝ) * (W / M) * (665 * wDen * M) = (i : ℝ) * (665 * wNum) := by
        rw [mul_assoc, hW_eq]
      have t2 : ((j + 1 : ℕ) : ℝ) * (W / M) * (665 * wDen * M) =
          ((j + 1 : ℕ) : ℝ) * (665 * wNum) := by
        rw [mul_assoc, hW_eq]
      linarith
    exact_mod_cast hmul'
  unfold stepContrib
  dsimp only
  have hUpos : 0 < 306 * wNum := by positivity
  have hVpos : 0 < 665 * wNum := by positivity
  have hcond1 : a * (306 * wDen * M) ≤ (i + 1) * (306 * wNum) + 485 * wDen * M := by omega
  have hcond2 : i * (665 * wNum) + 1054 * wDen * M ≤ M * (665 * wNum) + a * (665 * wDen * M) := by
    have hjM : j + 1 ≤ M := hj_lt
    have := Nat.mul_le_mul_right (665 * wNum) hjM
    omega
  simp only [hcond1, hcond2, and_self, ↓reduceIte]
  have hj_le_hi : j ≤ min (M - 1) (((i + 1) * (306 * wNum) + 485 * wDen * M - a * (306 * wDen * M)) / (306 * wNum)) := by
    rw [le_min_iff]
    refine ⟨by omega, ?_⟩
    rw [Nat.le_div_iff_mul_le hUpos]
    omega
  have hj_ge_lo : (if i * (665 * wNum) + 1054 * wDen * M ≤ a * (665 * wDen * M) then 0
      else (i * (665 * wNum) + 1054 * wDen * M - a * (665 * wDen * M) - 1) / (665 * wNum)) ≤ j := by
    set X := i * (665 * wNum) + 1054 * wDen * M
    set Y := a * (665 * wDen * M)
    set V := 665 * wNum
    split_ifs with hle
    · exact Nat.zero_le j
    · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hVpos).mpr ?_)
      change X - Y - 1 < (j + 1) * V
      have hXle : X ≤ (j + 1) * V + Y := hLoN
      omega
  simp only [le_trans hj_ge_lo hj_le_hi, ↓reduceIte]
  exact get_le_binMax v hj_ge_lo hj_le_hi

/-- Helper: extracting the properties encoded in `certCheck = true`. -/
lemma certCheck_spec {wNum wDen M aMax P Q : ℕ} {v : NatTree}
    (hc : certCheck wNum wDen M aMax P Q v = true) :
    0 < wNum ∧ 0 < wDen ∧ 0 < M ∧ M ≤ 256 ∧ 0 < Q ∧
    306 * wNum + 485 * wDen ≤ 306 * wDen * (aMax + 1) ∧
    (∀ i < M, Q * stepSum wNum wDen M v i aMax ≤ P * v.get i) := by
  unfold certCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨h1, h2, h3, h4, h5, h6, fun i hi => ?_⟩
  have := allBelow_sound M (fun i => decide (Q * stepSum wNum wDen M v i aMax ≤ P * v.get i))
    8 0 h7 i (Nat.zero_le _) (by omega) hi
  exact decide_eq_true_eq.mp this

lemma sum_Icc_eq_stepSum (wNum wDen M : ℕ) (v : NatTree) (i : ℕ) :
    ∀ aMax, ∑ a ∈ Finset.Icc 1 aMax, stepContrib wNum wDen M v i a =
      stepSum wNum wDen M v i aMax
  | 0 => by simp [stepSum]
  | a + 1 => by
    have hIcc : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), sum_Icc_eq_stepSum wNum wDen M v i a, stepSum, add_comm]

/-- Pure-`ℕ` weighted counting bound on any finite set of length-`r` point walks from `h₀`. -/
theorem pointWalk_weighted_sum_le {wNum wDen M aMax P Q : ℕ} {v : NatTree}
    (hc : certCheck wNum wDen M aMax P Q v = true)
    (r : ℕ) (h₀ : ℝ) (h0lo : 0 ≤ h₀) (h0hi : h₀ ≤ (wNum : ℝ) / wDen)
    (S : Finset (List ℕ))
    (hS : ∀ u ∈ S, u.length = r ∧ PointWalk ((wNum : ℝ) / wDen) h₀ u) :
    Q ^ r * ∑ u ∈ S, v.get (binOf ((wNum : ℝ) / wDen) M (h₀ + drift u)) ≤
      P ^ r * v.get (binOf ((wNum : ℝ) / wDen) M h₀) := by
  obtain ⟨hwNum, hwDen, hM, _, _, haMax, hstep⟩ := certCheck_spec hc
  set W : ℝ := (wNum : ℝ) / wDen
  induction r generalizing h₀ S with
  | zero =>
    simp only [pow_zero, one_mul]
    by_cases hne : S.Nonempty
    · have hsub : S ⊆ ({[]} : Finset (List ℕ)) := by
        intro u hu
        have hlen := (hS u hu).1
        simp [List.length_eq_zero_iff.mp hlen]
      have hle := Finset.sum_le_sum_of_subset
        (f := fun u => v.get (binOf W M (h₀ + drift u))) hsub
      simpa [drift_nil] using hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  | succ r ih =>
    let fiber (a : ℕ) : Finset (List ℕ) := S.filter (fun u => u.head? = some a)
    let tails (a : ℕ) : Finset (List ℕ) := (fiber a).image List.tail
    have hcover : S = (Finset.Icc 1 aMax).biUnion fiber := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, fiber]
      constructor
      · intro hu
        obtain ⟨hlen, hpw⟩ := hS u hu
        cases u with
        | nil => simp at hlen
        | cons a u' =>
          rw [pointWalk_cons_iff] at hpw
          have ha_le : a ≤ aMax := step_le_aMax hwDen haMax h0hi (by
            have := hpw.2.2.2.2 0 (Nat.zero_le _)
            simpa [drift_nil] using this.1)
          exact ⟨a, ⟨hpw.1, ha_le⟩, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 aMax : Set ℕ) fiber := by
      intro a₁ _ a₂ _ hne
      change Disjoint (fiber a₁) (fiber a₂)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, fiber] at hu1 hu2
      have : some a₁ = some a₂ := hu1.2.symm.trans hu2.2
      exact hne (Option.some.inj this)
    have hsum_part :
        ∑ u ∈ S, v.get (binOf W M (h₀ + drift u)) =
          ∑ a ∈ Finset.Icc 1 aMax, ∑ u ∈ fiber a, v.get (binOf W M (h₀ + drift u)) := by
      conv_lhs => rw [hcover]
      exact Finset.sum_biUnion hdisj
    have hfiber_le : ∀ a ∈ Finset.Icc 1 aMax,
        Q ^ r * ∑ u ∈ fiber a, v.get (binOf W M (h₀ + drift u)) ≤
          P ^ r * stepContrib wNum wDen M v (binOf W M h₀) a := by
      intro a _
      by_cases hne : (fiber a).Nonempty
      · obtain ⟨u0, hu0⟩ := hne
        have hu0_S : u0 ∈ S := (Finset.mem_filter.mp hu0).1
        have hu0_hd : u0.head? = some a := (Finset.mem_filter.mp hu0).2
        cases u0 with
        | nil => simp at hu0_hd
        | cons a' u0' =>
          have haeq : a' = a := Option.some.inj hu0_hd
          subst a'
          have hpw0 := (hS (a :: u0') hu0_S).2
          rw [pointWalk_cons_iff] at hpw0
          have hnext_bd := hpw0.2.2.2.2 0 (Nat.zero_le _)
          simp only [List.take_zero, drift_nil, add_zero] at hnext_bd
          set h₁ := h₀ + (log2_3 - (a : ℝ))
          have hsum_eq :
              ∑ u ∈ fiber a, v.get (binOf W M (h₀ + drift u)) =
                ∑ t ∈ tails a, v.get (binOf W M (h₁ + drift t)) := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro u hu
              have hu_hd := (Finset.mem_filter.mp hu).2
              cases u with
              | nil => simp at hu_hd
              | cons au tu =>
                have h_eq : au = a := Option.some.inj hu_hd
                subst au
                simp only [List.tail_cons, drift_cons, h₁]
                congr 2; ring
            · intro x hx y hy hxy
              have hx_hd := (Finset.mem_filter.mp hx).2
              have hy_hd := (Finset.mem_filter.mp hy).2
              cases x with
              | nil => simp at hx_hd
              | cons ax tx =>
                cases y with
                | nil => simp at hy_hd
                | cons ay ty =>
                  have : ax = ay := Option.some.inj (hx_hd.trans hy_hd.symm)
                  simp only [List.tail_cons] at hxy
                  rw [this, hxy]
          rw [hsum_eq]
          have htails : ∀ t ∈ tails a, t.length = r ∧ PointWalk W h₁ t := by
            intro t ht
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
            have hu_S := (Finset.mem_filter.mp hu).1
            have hu_hd := (Finset.mem_filter.mp hu).2
            cases u with
            | nil => simp at hu_hd
            | cons au tu =>
              have h_eq : au = a := Option.some.inj hu_hd
              subst au
              obtain ⟨hlen, hpw⟩ := hS (a :: tu) hu_S
              rw [pointWalk_cons_iff] at hpw
              exact ⟨by simpa using hlen, hpw.2.2.2⟩
          have hih := ih h₁ hnext_bd.1 (tails a) hnext_bd.2 htails
          have hsc := get_le_stepContrib v hwNum hwDen hM h0lo h0hi hnext_bd.1 hnext_bd.2
          exact le_trans hih (Nat.mul_le_mul_left (P ^ r) hsc)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    have hstepSum_eq :
        ∑ a ∈ Finset.Icc 1 aMax, stepContrib wNum wDen M v (binOf W M h₀) a =
          stepSum wNum wDen M v (binOf W M h₀) aMax :=
      sum_Icc_eq_stepSum wNum wDen M v (binOf W M h₀) aMax
    calc
      Q ^ (r + 1) * ∑ u ∈ S, v.get (binOf W M (h₀ + drift u))
          = Q * (Q ^ r * ∑ a ∈ Finset.Icc 1 aMax, ∑ u ∈ fiber a, v.get (binOf W M (h₀ + drift u))) := by
              rw [hsum_part, pow_succ]; ring
      _ = Q * ∑ a ∈ Finset.Icc 1 aMax, (Q ^ r * ∑ u ∈ fiber a, v.get (binOf W M (h₀ + drift u))) := by
              rw [Finset.mul_sum]
      _ ≤ Q * ∑ a ∈ Finset.Icc 1 aMax, (P ^ r * stepContrib wNum wDen M v (binOf W M h₀) a) := by
              exact Nat.mul_le_mul_left Q (Finset.sum_le_sum hfiber_le)
      _ = P ^ r * (Q * ∑ a ∈ Finset.Icc 1 aMax, stepContrib wNum wDen M v (binOf W M h₀) a) := by
              rw [← Finset.mul_sum]; ring
      _ = P ^ r * (Q * stepSum wNum wDen M v (binOf W M h₀) aMax) := by
              rw [hstepSum_eq]
      _ ≤ P ^ r * (P * v.get (binOf W M h₀)) := by
              exact Nat.mul_le_mul_left (P ^ r) (hstep _ (binOf_lt hM h₀))
      _ = P ^ (r + 1) * v.get (binOf W M h₀) := by
              rw [pow_succ]; ring

/-- Pure-`ℕ` cardinality bound for point walks from a single height `h₀ ∈ [0, W]`. -/
theorem pointWalk_card_le {wNum wDen M aMax P Q vmin : ℕ} {v : NatTree}
    (hc : certCheck wNum wDen M aMax P Q v = true)
    (hvmin : ∀ i < M, vmin ≤ v.get i)
    (r : ℕ) (h₀ : ℝ) (h0lo : 0 ≤ h₀) (h0hi : h₀ ≤ (wNum : ℝ) / wDen)
    (S : Finset (List ℕ))
    (hS : ∀ u ∈ S, u.length = r ∧ PointWalk ((wNum : ℝ) / wDen) h₀ u) :
    vmin * Q ^ r * S.card ≤ P ^ r * v.get (binOf ((wNum : ℝ) / wDen) M h₀) := by
  obtain ⟨_, _, hM, _, _, _, _⟩ := certCheck_spec hc
  have hwt := pointWalk_weighted_sum_le hc r h₀ h0lo h0hi S hS
  have hlb : S.card * vmin ≤ ∑ u ∈ S, v.get (binOf ((wNum : ℝ) / wDen) M (h₀ + drift u)) := by
    calc S.card * vmin = ∑ _u ∈ S, vmin := by simp
      _ ≤ ∑ u ∈ S, v.get (binOf ((wNum : ℝ) / wDen) M (h₀ + drift u)) :=
        Finset.sum_le_sum (fun u _ => hvmin _ (binOf_lt hM _))
  calc vmin * Q ^ r * S.card = Q ^ r * (S.card * vmin) := by ring
    _ ≤ Q ^ r * ∑ u ∈ S, v.get (binOf ((wNum : ℝ) / wDen) M (h₀ + drift u)) :=
      Nat.mul_le_mul_left _ hlb
    _ ≤ P ^ r * v.get (binOf ((wNum : ℝ) / wDen) M h₀) := hwt

/-- Zero-inflation minimum-split cardinality bound for arbitrary strip words of length `r`. -/
theorem stripWord_card_le {wNum wDen M aMax P Q vmin : ℕ} {v : NatTree}
    (hc : certCheck wNum wDen M aMax P Q v = true)
    (hvmin : ∀ i < M, vmin ≤ v.get i)
    (r : ℕ) (S : Finset (List ℕ))
    (hS : ∀ u ∈ S, u.length = r ∧ StripWord ((wNum : ℝ) / wDen) u) :
    vmin ^ 2 * Q ^ r * S.card ≤ (r + 1) * v.get 0 * v.get (M - 1) * P ^ r := by
  classical
  obtain ⟨hwNum, hwDen, hM, _, _, _, _⟩ := certCheck_spec hc
  set W : ℝ := (wNum : ℝ) / wDen
  have hW : 0 < W := div_pos (by exact_mod_cast hwNum) (by exact_mod_cast hwDen)
  let slice (t : ℕ) : Finset (List ℕ) :=
    S.filter (fun u => PointWalk W W (u.take t).reverse ∧ PointWalk W 0 (u.drop t))
  have hcov : S ⊆ (Finset.range (r + 1)).biUnion slice := by
    intro u hu
    obtain ⟨hlen, hsw⟩ := hS u hu
    obtain ⟨t, ht, hL, hR⟩ := exists_pointWalk_split hsw
    rw [Finset.mem_biUnion]
    exact ⟨t, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hu, hL, hR⟩⟩
  have hcard_sum : S.card ≤ ∑ t ∈ Finset.range (r + 1), (slice t).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hslice_le : ∀ t ∈ Finset.range (r + 1),
      vmin ^ 2 * Q ^ r * (slice t).card ≤ v.get 0 * v.get (M - 1) * P ^ r := by
    intro t ht_mem
    have ht : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
    let L := (slice t).image (fun u => (u.take t).reverse)
    let R := (slice t).image (fun u => u.drop t)
    have hinj : (slice t).card ≤ L.card * R.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun u => ((u.take t).reverse, u.drop t))
      · intro u hu
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩
      · intro u₁ _ u₂ _ hpair
        have h1 : (u₁.take t).reverse = (u₂.take t).reverse := (Prod.mk.inj hpair).1
        have h2 : u₁.drop t = u₂.drop t := (Prod.mk.inj hpair).2
        have h1' : u₁.take t = u₂.take t := List.reverse_injective h1
        rw [← List.take_append_drop t u₁, ← List.take_append_drop t u₂, h1', h2]
    have hL : vmin * Q ^ t * L.card ≤ P ^ t * v.get (M - 1) := by
      have h := pointWalk_card_le hc hvmin t W hW.le le_rfl L (by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        have huS := (Finset.mem_filter.mp hu).1
        have huP := (Finset.mem_filter.mp hu).2.1
        have hlen := (hS u huS).1
        exact ⟨by simp [List.length_take_of_le (by omega : t ≤ u.length)], huP⟩)
      rwa [binOf_top hW hM] at h
    have hR : vmin * Q ^ (r - t) * R.card ≤ P ^ (r - t) * v.get 0 := by
      have h := pointWalk_card_le hc hvmin (r - t) 0 le_rfl hW.le R (by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        have huS := (Finset.mem_filter.mp hu).1
        have huP := (Finset.mem_filter.mp hu).2.2
        have hlen := (hS u huS).1
        exact ⟨by simp [hlen], huP⟩)
      rwa [binOf_zero] at h
    have hmul := Nat.mul_le_mul hL hR
    have hQpow : Q ^ t * Q ^ (r - t) = Q ^ r := by rw [← pow_add, Nat.add_sub_of_le ht]
    have hPpow : P ^ t * P ^ (r - t) = P ^ r := by rw [← pow_add, Nat.add_sub_of_le ht]
    calc vmin ^ 2 * Q ^ r * (slice t).card
        ≤ vmin ^ 2 * Q ^ r * (L.card * R.card) := Nat.mul_le_mul_left _ hinj
      _ = (vmin * Q ^ t * L.card) * (vmin * Q ^ (r - t) * R.card) := by
            rw [← hQpow]; ring
      _ ≤ (P ^ t * v.get (M - 1)) * (P ^ (r - t) * v.get 0) := hmul
      _ = v.get 0 * v.get (M - 1) * P ^ r := by
            rw [← hPpow]; ring
  calc vmin ^ 2 * Q ^ r * S.card
      ≤ vmin ^ 2 * Q ^ r * ∑ t ∈ Finset.range (r + 1), (slice t).card :=
          Nat.mul_le_mul_left _ hcard_sum
    _ = ∑ t ∈ Finset.range (r + 1), (vmin ^ 2 * Q ^ r * (slice t).card) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ _t ∈ Finset.range (r + 1), (v.get 0 * v.get (M - 1) * P ^ r) :=
          Finset.sum_le_sum hslice_le
    _ = (r + 1) * v.get 0 * v.get (M - 1) * P ^ r := by
          simp [Finset.sum_const, Finset.card_range]; ring

/-! ### Section 3: Backward 3-adic cycle packing and universal excursion bound -/

/-- The `i`-th odd state along the integral cycle word `w`. -/
def rotVal (w : List ℕ) (i : ℕ) : ℕ := cycleValue (w.rotate i)

/-- The `r`-step valuation segment of `w` starting at cyclic index `s`. -/
def segWord (w : List ℕ) (s r : ℕ) : List ℕ :=
  (List.range r).map (fun t => w.getD ((s + t) % w.length) 0)

lemma segWord_length (w : List ℕ) (s r : ℕ) : (segWord w s r).length = r := by
  simp [segWord]

lemma segWord_zero (w : List ℕ) (s : ℕ) : segWord w s 0 = [] := by
  simp [segWord]

lemma segWord_succ (w : List ℕ) (s r : ℕ) :
    segWord w s (r + 1) = w.getD (s % w.length) 0 :: segWord w (s + 1) r := by
  unfold segWord
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t _
  congr 2; omega

lemma rotVal_periodic (w : List ℕ) (i : ℕ) : rotVal w (i + w.length) = rotVal w i := by
  unfold rotVal
  rw [← List.rotate_rotate, ← List.length_rotate (l := w) (n := i), List.rotate_length]

lemma rotVal_mod (w : List ℕ) (i : ℕ) : rotVal w (i % w.length) = rotVal w i := by
  unfold rotVal
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod]
  simp

lemma rotVal_step {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) (i : ℕ) :
    2 ^ (w.getD (i % w.length) 0) * rotVal w (i + 1) = 3 * rotVal w i + 1 := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hmod : i % w.length < w.length := Nat.mod_lt i hkpos
  have hrot_cons : w.rotate i = w.getD (i % w.length) 0 :: (w.rotate i).tail := by
    have hne : w.rotate i ≠ [] := by simp [hw]
    have hhead : (w.rotate i).head hne = w.getD (i % w.length) 0 := by
      have h0 : (w.rotate i)[0]'(List.length_pos_iff.mpr hne) = w[i % w.length]'hmod := by
        simp [List.getElem_rotate]
      rw [List.head_eq_getElem_zero, h0, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hmod]
      rfl
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [hhead]
  have hrot_succ : w.rotate (i + 1) = (w.rotate i).tail ++ [w.getD (i % w.length) 0] := by
    rw [show i + 1 = i + 1 from rfl, ← List.rotate_rotate, hrot_cons, List.rotate_cons_succ]
    simp
  have hd_i : 0 < cycleDenominator (w.rotate i) := by
    rwa [cycleDenominator_list_rotate]
  have hden_i : (cycleRoot (w.rotate i)).den = 1 := by
    rwa [cycleRoot_den_list_rotate w i hd]
  have haff : AffineWord [w.getD (i % w.length) 0] (rotVal w i) (rotVal w (i + 1)) := by
    unfold rotVal
    have hd_c : 0 < cycleDenominator ([w.getD (i % w.length) 0] ++ (w.rotate i).tail) := by
      change 0 < cycleDenominator (w.getD (i % w.length) 0 :: (w.rotate i).tail)
      rwa [← hrot_cons]
    have hden_c : (cycleRoot ([w.getD (i % w.length) 0] ++ (w.rotate i).tail)).den = 1 := by
      change (cycleRoot (w.getD (i % w.length) 0 :: (w.rotate i).tail)).den = 1
      rwa [← hrot_cons]
    have h := affineWord_prefix_of_integral_root [w.getD (i % w.length) 0] (w.rotate i).tail hd_c hden_c
    change AffineWord _ (cycleValue (w.getD (i % w.length) 0 :: (w.rotate i).tail)) _ at h
    rwa [← hrot_cons, ← hrot_succ] at h
  cases haff with
  | cons hstep htail =>
    cases htail
    exact hstep

lemma affineWord_segWord {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) (s r : ℕ) :
    AffineWord (segWord w s r) (rotVal w s) (rotVal w (s + r)) := by
  induction r generalizing s with
  | zero =>
    simpa [segWord_zero] using AffineWord.nil (rotVal w s)
  | succ r ih =>
    rw [segWord_succ]
    refine AffineWord.cons (rotVal_step hw hd hden s) ?_
    simpa only [show s + 1 + r = s + (r + 1) by omega] using ih (s + 1)

lemma rotVal_not_even {w : List ℕ} (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) (i : ℕ) :
    ¬Even (rotVal w i) := by
  unfold rotVal
  apply cycleValue_not_even
  · rwa [cycleDenominator_list_rotate]
  · rwa [cycleRoot_den_list_rotate w i hd]
  · intro a hmem
    exact ha a (List.mem_rotate.mp hmem)

lemma rotVal_pos {w : List ℕ}
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) (i : ℕ) :
    0 < rotVal w i := by
  unfold rotVal
  apply cycleValue_pos
  · rwa [cycleDenominator_list_rotate]
  · rwa [cycleRoot_den_list_rotate w i hd]

/-- **Backward 3-adic separation:** equal `r`-step past words ending in `[lo, hi]` with
`hi - lo < 2 * 3^r` force equal endpoints. -/
theorem segWord_inj_on_band {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {r lo hi s₁ s₂ : ℕ} (hgap : hi - lo < 2 * 3 ^ r)
    (hb₁ : lo ≤ rotVal w (s₁ + r) ∧ rotVal w (s₁ + r) ≤ hi)
    (hb₂ : lo ≤ rotVal w (s₂ + r) ∧ rotVal w (s₂ + r) ≤ hi)
    (hseg : segWord w s₁ r = segWord w s₂ r) :
    rotVal w (s₁ + r) = rotVal w (s₂ + r) := by
  have h1 := affineWord_segWord hw hd hden s₁ r
  have h2 := affineWord_segWord hw hd hden s₂ r
  rw [← hseg] at h2
  have hdvd3 : (3 : ℤ) ^ r ∣ (rotVal w (s₁ + r) : ℤ) - (rotVal w (s₂ + r) : ℤ) := by
    simpa [segWord_length] using affineWord_end_difference_dvd h1 h2
  have hodd1 := Nat.not_even_iff_odd.mp (rotVal_not_even ha hd hden (s₁ + r))
  have hodd2 := Nat.not_even_iff_odd.mp (rotVal_not_even ha hd hden (s₂ + r))
  have hdvd2 : (2 : ℤ) ∣ (rotVal w (s₁ + r) : ℤ) - (rotVal w (s₂ + r) : ℤ) := by
    obtain ⟨m1, hm1⟩ := hodd1
    obtain ⟨m2, hm2⟩ := hodd2
    refine ⟨(m1 : ℤ) - m2, ?_⟩
    omega
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime (2 : ℤ) ((3 : ℤ) ^ r) := h23.pow_right
  have hdvd6 : (2 : ℤ) * (3 : ℤ) ^ r ∣ (rotVal w (s₁ + r) : ℤ) - (rotVal w (s₂ + r) : ℤ) :=
    hcop.mul_dvd hdvd2 hdvd3
  obtain ⟨q, hq⟩ := hdvd6
  have hgapZ : (hi : ℤ) - (lo : ℤ) < (2 : ℤ) * (3 : ℤ) ^ r := by
    have h1 : hi < lo + 2 * 3 ^ r := by omega
    have h2 : (hi : ℤ) < (lo : ℤ) + 2 * (3 : ℤ) ^ r := by exact_mod_cast h1
    linarith
  have habs : |(rotVal w (s₁ + r) : ℤ) - (rotVal w (s₂ + r) : ℤ)| < (2 : ℤ) * (3 : ℤ) ^ r := by
    rw [abs_lt]
    constructor <;> omega
  have hq0 : q = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
    have hpos : (0 : ℤ) < 2 * 3 ^ r := by positivity
    have : (2 : ℤ) * 3 ^ r ≤ |(rotVal w (s₁ + r) : ℤ) - (rotVal w (s₂ + r) : ℤ)| := by
      rw [hq, abs_mul, abs_of_pos hpos]
      nlinarith
    linarith
  have heqZ : (rotVal w (s₁ + r) : ℤ) = (rotVal w (s₂ + r) : ℤ) := by
    rw [hq0, mul_zero] at hq
    omega
  exact_mod_cast heqZ

/-- Exact logarithmic strip containment for a cycle segment staying inside `[lo, hi]`. -/
lemma segWord_stripWord {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {s r lo hi : ℕ} {W : ℝ} (hlo : 0 < lo)
    (hstay : ∀ t ≤ r, lo ≤ rotVal w (s + t) ∧ rotVal w (s + t) ≤ hi)
    (hW : Real.log ((hi : ℝ) / lo) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * lo) ≤ W) :
    StripWord W (segWord w s r) := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hpos_seg : ∀ a ∈ segWord w s r, 1 ≤ a := by
    intro a hmem
    unfold segWord at hmem
    rw [List.mem_map] at hmem
    obtain ⟨t, _, rfl⟩ := hmem
    have hmod : (s + t) % w.length < w.length := Nat.mod_lt _ hkpos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod]
    exact ha _ (List.getElem_mem hmod)
  refine ⟨hpos_seg, ?_⟩
  -- For any t ≤ r, relate log₂(rotVal w (s + t)) - log₂(rotVal w s) to drift((segWord w s r).take t)
  have htake : ∀ t ≤ r, (segWord w s r).take t = segWord w s t := by
    intro t ht
    unfold segWord
    rw [← List.map_take, List.take_range, min_eq_left ht]
  have hdrift_step : ∀ t ≤ r,
      0 ≤ (Real.log (rotVal w (s + t) : ℝ) - Real.log (rotVal w s : ℝ)) / Real.log 2 -
            drift (segWord w s t) ∧
      (Real.log (rotVal w (s + t) : ℝ) - Real.log (rotVal w s : ℝ)) / Real.log 2 -
            drift (segWord w s t) ≤ (t : ℝ) / (3 * Real.log 2 * lo) := by
    intro t ht
    induction t with
    | zero => simp [segWord_zero, drift_nil]
    | succ t ih =>
      obtain ⟨ihlo, ihhi⟩ := ih (by omega)
      have hseg_eq : segWord w s (t + 1) = segWord w s t ++ [w.getD ((s + t) % w.length) 0] := by
        unfold segWord
        rw [List.range_succ, List.map_append, List.map_singleton]
      have hdr : drift (segWord w s (t + 1)) =
          drift (segWord w s t) + (log2_3 - (w.getD ((s + t) % w.length) 0 : ℝ)) := by
        rw [hseg_eq, drift_append, drift_cons, drift_nil, add_zero]
      have hst := rotVal_step hw hd hden (s + t)
      have hy0_pos : (0 : ℝ) < rotVal w (s + t) := by exact_mod_cast rotVal_pos hd hden (s + t)
      have hy1_pos : (0 : ℝ) < rotVal w (s + t + 1) := by
        exact_mod_cast rotVal_pos hd hden (s + t + 1)
      have hy0_lo : (lo : ℝ) ≤ rotVal w (s + t) := by exact_mod_cast (hstay t (by omega)).1
      have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
      have hstep_R : (2 : ℝ) ^ (w.getD ((s + t) % w.length) 0) * (rotVal w (s + t + 1) : ℝ) =
          3 * (rotVal w (s + t) : ℝ) + 1 := by exact_mod_cast hst
      -- Compute log difference at this single step:
      -- log(y1) - log(y0) = log 3 - a * log 2 + log(1 + 1/(3*y0))
      have hlog_eq :
          Real.log (rotVal w (s + t + 1) : ℝ) - Real.log (rotVal w (s + t) : ℝ) =
            Real.log 3 - (w.getD ((s + t) % w.length) 0 : ℝ) * Real.log 2 +
              Real.log (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) := by
        have h1 : (rotVal w (s + t + 1) : ℝ) / (rotVal w (s + t) : ℝ) =
            (3 * (1 + 1 / (3 * (rotVal w (s + t) : ℝ)))) /
              (2 : ℝ) ^ (w.getD ((s + t) % w.length) 0) := by
          have h3 : 3 * (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) * (rotVal w (s + t) : ℝ) =
              3 * (rotVal w (s + t) : ℝ) + 1 := by field_simp [hy0_pos.ne']
          rw [div_eq_div_iff hy0_pos.ne' (by positivity)]
          linarith [hstep_R, h3]
        rw [← Real.log_div hy1_pos.ne' hy0_pos.ne', h1,
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        ring
      have hinc_nn : 0 ≤ Real.log (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) :=
        Real.log_nonneg (by
          have : (0 : ℝ) ≤ 1 / (3 * (rotVal w (s + t) : ℝ)) := by positivity
          linarith)
      have hinc_ub : Real.log (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) ≤ 1 / (3 * (lo : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (rotVal w (s + t) : ℝ)) by positivity)
        have h2 : 1 / (3 * (rotVal w (s + t) : ℝ)) ≤ 1 / (3 * (lo : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        linarith
      have hdiff_eq :
          (Real.log (rotVal w (s + (t + 1)) : ℝ) - Real.log (rotVal w s : ℝ)) / Real.log 2 -
            drift (segWord w s (t + 1)) =
          ((Real.log (rotVal w (s + t) : ℝ) - Real.log (rotVal w s : ℝ)) / Real.log 2 -
            drift (segWord w s t)) +
            Real.log (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) / Real.log 2 := by
        rw [show s + (t + 1) = s + t + 1 by omega, hdr]
        have hsplit : Real.log (rotVal w (s + t + 1) : ℝ) - Real.log (rotVal w s : ℝ) =
            (Real.log (rotVal w (s + t) : ℝ) - Real.log (rotVal w s : ℝ)) +
            (Real.log (rotVal w (s + t + 1) : ℝ) - Real.log (rotVal w (s + t) : ℝ)) := by ring
        rw [hsplit, hlog_eq]
        unfold log2_3
        field_simp [log2_pos.ne']
        ring
      rw [hdiff_eq]
      constructor
      · have : 0 ≤ Real.log (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) / Real.log 2 :=
          div_nonneg hinc_nn log2_pos.le
        linarith
      · have hstep_ub :
            Real.log (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) / Real.log 2 ≤
              1 / (3 * Real.log 2 * lo) := by
          have := div_le_div_of_nonneg_right hinc_ub log2_pos.le
          calc Real.log (1 + 1 / (3 * (rotVal w (s + t) : ℝ))) / Real.log 2
              ≤ (1 / (3 * (lo : ℝ))) / Real.log 2 := this
            _ = 1 / (3 * Real.log 2 * (lo : ℝ)) := by field_simp [log2_pos.ne', hloR.ne']
        have hcast : ((t + 1 : ℕ) : ℝ) / (3 * Real.log 2 * lo) =
            (t : ℝ) / (3 * Real.log 2 * lo) + 1 / (3 * Real.log 2 * lo) := by
          push_cast; ring
        linarith
  intro i hi_len j hj_len
  rw [segWord_length] at hi_len hj_len
  rw [htake i hi_len, htake j hj_len]
  obtain ⟨hilo, hihi⟩ := hdrift_step i hi_len
  obtain ⟨hjlo, hjhi⟩ := hdrift_step j hj_len
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhi_pos : (0 : ℝ) < hi := by
    have := (hstay 0 (Nat.zero_le _)).1
    have := (hstay 0 (Nat.zero_le _)).2
    have : 0 < hi := by omega
    exact_mod_cast this
  have hyi_ge : (lo : ℝ) ≤ rotVal w (s + i) := by exact_mod_cast (hstay i hi_len).1
  have hyj_le : (rotVal w (s + j) : ℝ) ≤ hi := by exact_mod_cast (hstay j hj_len).2
  have hlog_band :
      (Real.log (rotVal w (s + j) : ℝ) - Real.log (rotVal w (s + i) : ℝ)) / Real.log 2 ≤
        Real.log ((hi : ℝ) / lo) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ log2_pos.le
    rw [Real.log_div hhi_pos.ne' hloR.ne']
    have h1 : Real.log (rotVal w (s + j) : ℝ) ≤ Real.log (hi : ℝ) :=
      Real.log_le_log (by exact_mod_cast rotVal_pos hd hden _) hyj_le
    have h2 : Real.log (lo : ℝ) ≤ Real.log (rotVal w (s + i) : ℝ) :=
      Real.log_le_log hloR hyi_ge
    linarith
  have hi_le_r : (i : ℝ) / (3 * Real.log 2 * lo) ≤ (r : ℝ) / (3 * Real.log 2 * lo) := by
    apply div_le_div_of_nonneg_right (by exact_mod_cast hi_len) (by positivity)
  have hsub : drift (segWord w s j) - drift (segWord w s i) =
      (Real.log (rotVal w (s + j) : ℝ) - Real.log (rotVal w (s + i) : ℝ)) / Real.log 2 +
      ((Real.log (rotVal w (s + i) : ℝ) - Real.log (rotVal w s : ℝ)) / Real.log 2 -
        drift (segWord w s i)) -
      ((Real.log (rotVal w (s + j) : ℝ) - Real.log (rotVal w s : ℝ)) / Real.log 2 -
        drift (segWord w s j)) := by ring
  linarith

/-- **Universal Excursion-Frequency & Band-Occupation Theorem** (NO bounded-span assumption!):
For any primitive positive integral cycle word `w`, any band `[lo, hi]` with
`hi - lo < 2 * 3^r`, and any certified Markov supersolution `(v, P/Q)` at strip width
`W = wNum / wDen ≥ log₂(hi/lo) + r / (3 ln 2 · lo)`, the number of cycle states in `[lo, hi]`
is bounded by `entrances * r + stripCount`. -/
theorem cycle_band_occupation_le {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {r lo hi wNum wDen M aMax P Q vmin : ℕ} {v : NatTree}
    (hc : certCheck wNum wDen M aMax P Q v = true)
    (hvmin : ∀ i < M, vmin ≤ v.get i)
    (hlo : 0 < lo) (hgap : hi - lo < 2 * 3 ^ r)
    (hW : Real.log ((hi : ℝ) / lo) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * lo) ≤
      (wNum : ℝ) / wDen) :
    let inB (i : ℕ) := lo ≤ rotVal w i ∧ rotVal w i ≤ hi
    let inBand := (Finset.range w.length).filter inB
    let entrances := (Finset.range w.length).filter (fun i => ¬inB i ∧ inB (i + 1))
    vmin ^ 2 * Q ^ r * inBand.card ≤
      vmin ^ 2 * Q ^ r * (entrances.card * r) +
        (r + 1) * v.get 0 * v.get (M - 1) * P ^ r := by
  intro inB inBand entrances
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  -- Every index j ∈ inBand is either:
  -- (a) interior: all r preceding states rotVal w (s + t) (0 ≤ t ≤ r) lie in [lo, hi], where s + r ≡ j mod k, or
  -- (b) boundary: within distance 1..r after some entrance e ∈ entrances.
  -- Choose shift offset off = k - (r % k) so (j + off + r) % k = j % k.
  let k := w.length
  let startOf (j : ℕ) : ℕ := (j + (r / k + 1) * k - r) % k
  have hstart_add : ∀ j < k, (startOf j + r) % k = j := by
    intro j hj
    dsimp only [startOf]
    rw [Nat.mod_add_mod]
    have hge : r ≤ (r / k + 1) * k := by
      have := Nat.div_add_mod r k
      have := Nat.mod_lt r hkpos
      nlinarith
    have hsub : j + (r / k + 1) * k - r + r = j + (r / k + 1) * k := by omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hrot_end : ∀ j < k, rotVal w (startOf j + r) = rotVal w j := by
    intro j hj
    rw [← rotVal_mod w (startOf j + r), hstart_add j hj]
  let interior := inBand.filter (fun j => ∀ t ≤ r, inB (startOf j + t))
  let boundary := inBand.filter (fun j => ¬∀ t ≤ r, inB (startOf j + t))
  have hsplit_card : inBand.card = interior.card + boundary.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext j; simp only [interior, boundary, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Bound boundary.card ≤ entrances.card * r
  have hbd_le : boundary.card ≤ entrances.card * r := by
    -- Map each j ∈ boundary to a pair (e, d) ∈ entrances × range r with (e + 1 + d) % k = j
    have hsub : boundary ⊆ (entrances ×ˢ Finset.range r).image (fun p => (p.1 + 1 + p.2) % k) := by
      intro j hj
      have hj_inB : j ∈ inBand := (Finset.mem_filter.mp hj).1
      have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj_inB).1
      have hj_ok : inB j := (Finset.mem_filter.mp hj_inB).2
      have hnotall : ∃ t ≤ r, ¬inB (startOf j + t) := by
        have := (Finset.mem_filter.mp hj).2
        push Not at this; exact this
      -- Take the LARGEST t ≤ r with ¬inB (startOf j + t)
      let bads := (Finset.range (r + 1)).filter (fun t => ¬inB (startOf j + t))
      have hbads_ne : bads.Nonempty := by
        obtain ⟨t, ht, hnt⟩ := hnotall
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnt⟩⟩
      let t0 := bads.max' hbads_ne
      have ht0_mem : t0 ∈ bads := Finset.max'_mem bads hbads_ne
      have ht0_le : t0 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1)
      have ht0_bad : ¬inB (startOf j + t0) := (Finset.mem_filter.mp ht0_mem).2
      have ht0_lt : t0 < r := by
        by_contra hge
        have heq : t0 = r := by omega
        rw [heq] at ht0_bad
        have : inB (startOf j + r) := by
          dsimp only [inB]; rw [hrot_end j hj_lt]; exact hj_ok
        exact ht0_bad this
      have ht0_next : inB (startOf j + (t0 + 1)) := by
        by_contra hbad
        have hmem : t0 + 1 ∈ bads :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad⟩
        have hle := Finset.le_max' bads (t0 + 1) hmem
        omega
      let e := (startOf j + t0) % k
      let d := r - (t0 + 1)
      rw [Finset.mem_image]
      refine ⟨(e, d), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hkpos), ?_, ?_⟩
        · dsimp only [inB, e]; rw [rotVal_mod]; exact ht0_bad
        · dsimp only [inB, e]
          have hmod1 : rotVal w ((startOf j + t0) % k + 1) = rotVal w (startOf j + (t0 + 1)) := by
            rw [← rotVal_mod w ((startOf j + t0) % k + 1), ← rotVal_mod w (startOf j + (t0 + 1))]
            congr 1
            rw [Nat.mod_add_mod, show startOf j + (t0 + 1) = startOf j + t0 + 1 by omega]
          rw [hmod1]; exact ht0_next
      · dsimp only [e, d]
        rw [Nat.add_assoc, Nat.mod_add_mod]
        have : startOf j + t0 + (1 + (r - (t0 + 1))) = startOf j + r := by omega
        rw [this]
        exact hstart_add j hj_lt
    calc boundary.card
        ≤ ((entrances ×ˢ Finset.range r).image (fun p => (p.1 + 1 + p.2) % k)).card :=
            Finset.card_le_card hsub
      _ ≤ (entrances ×ˢ Finset.range r).card := Finset.card_image_le
      _ = entrances.card * r := by rw [Finset.card_product, Finset.card_range]
  -- Bound interior.card via stripWord_card_le
  let words := interior.image (fun j => segWord w (startOf j) r)
  have hint_eq : interior.card = words.card := by
    symm
    apply Finset.card_image_of_injOn
    intro j₁ hj₁ j₂ hj₂ hseg
    have hj₁_in := (Finset.mem_filter.mp hj₁).1
    have hj₂_in := (Finset.mem_filter.mp hj₂).1
    have hj₁_lt : j₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₁_in).1
    have hj₂_lt : j₂ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₂_in).1
    have hb₁ : lo ≤ rotVal w (startOf j₁ + r) ∧ rotVal w (startOf j₁ + r) ≤ hi := by
      rw [hrot_end j₁ hj₁_lt]; exact (Finset.mem_filter.mp hj₁_in).2
    have hb₂ : lo ≤ rotVal w (startOf j₂ + r) ∧ rotVal w (startOf j₂ + r) ≤ hi := by
      rw [hrot_end j₂ hj₂_lt]; exact (Finset.mem_filter.mp hj₂_in).2
    have heq_val := segWord_inj_on_band hw ha hd hden hgap hb₁ hb₂ hseg
    rw [hrot_end j₁ hj₁_lt, hrot_end j₂ hj₂_lt] at heq_val
    exact hprim j₁ hj₁_lt j₂ hj₂_lt heq_val
  have hwords_strip : ∀ u ∈ words, u.length = r ∧ StripWord ((wNum : ℝ) / wDen) u := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨segWord_length w (startOf j) r, ?_⟩
    exact segWord_stripWord hw ha hd hden hlo (Finset.mem_filter.mp hj).2 hW
  have hstrip := stripWord_card_le hc hvmin r words hwords_strip
  rw [← hint_eq] at hstrip
  calc vmin ^ 2 * Q ^ r * inBand.card
      = vmin ^ 2 * Q ^ r * boundary.card + vmin ^ 2 * Q ^ r * interior.card := by
          rw [hsplit_card]; ring
    _ ≤ vmin ^ 2 * Q ^ r * (entrances.card * r) +
          (r + 1) * v.get 0 * v.get (M - 1) * P ^ r :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hbd_le) hstrip

/-- Specialization when the entire cycle stays in `[lo, hi]`: zero entrances! -/
theorem cycle_length_le_of_strip {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {r lo hi wNum wDen M aMax P Q vmin : ℕ} {v : NatTree}
    (hc : certCheck wNum wDen M aMax P Q v = true)
    (hvmin : ∀ i < M, vmin ≤ v.get i)
    (hlo : 0 < lo) (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hgap : hi - lo < 2 * 3 ^ r)
    (hW : Real.log ((hi : ℝ) / lo) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * lo) ≤
      (wNum : ℝ) / wDen) :
    vmin ^ 2 * Q ^ r * w.length ≤ (r + 1) * v.get 0 * v.get (M - 1) * P ^ r := by
  have hocc := cycle_band_occupation_le hw ha hd hden hprim hc hvmin hlo hgap hW
  have hin : ((Finset.range w.length).filter (fun i => lo ≤ rotVal w i ∧ rotVal w i ≤ hi)).card =
      w.length := by
    rw [Finset.filter_true_of_mem (fun i _ => hband i), Finset.card_range]
  have hent : ((Finset.range w.length).filter (fun i =>
      ¬(lo ≤ rotVal w i ∧ rotVal w i ≤ hi) ∧
      (lo ≤ rotVal w (i + 1) ∧ rotVal w (i + 1) ≤ hi))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    exact h.1 (hband i)
  simpa only [hin, hent, zero_mul, mul_zero, zero_add] using hocc

/-! ### Section 4: Elementary cycle-minimum inequality and Rhin bound -/

lemma sum_range_getD (l : List ℕ) : ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero,
      List.getD_cons_succ, add_comm]
    rw [ih]

lemma cycle_word_product {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) :
    2 ^ w.sum * ∏ i ∈ Finset.range w.length, rotVal w i =
      ∏ i ∈ Finset.range w.length, (3 * rotVal w i + 1) := by
  have hshift : ∏ i ∈ Finset.range w.length, rotVal w (i + 1) =
      ∏ i ∈ Finset.range w.length, rotVal w i := by
    have h1 := Finset.prod_range_succ (rotVal w) w.length
    have h2 := Finset.prod_range_succ' (rotVal w) w.length
    have hper : rotVal w w.length = rotVal w 0 := by
      simpa using rotVal_periodic w 0
    rw [hper] at h1
    exact Nat.eq_of_mul_eq_mul_right (rotVal_pos hd hden 0) (h2.symm.trans h1)
  have hsum_eq : ∑ i ∈ Finset.range w.length, w.getD (i % w.length) 0 = w.sum := by
    have : ∀ i ∈ Finset.range w.length, w.getD (i % w.length) 0 = w.getD i 0 := by
      intro i hi
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl this]
    exact sum_range_getD w
  calc 2 ^ w.sum * ∏ i ∈ Finset.range w.length, rotVal w i
      = 2 ^ (∑ i ∈ Finset.range w.length, w.getD (i % w.length) 0) *
          ∏ i ∈ Finset.range w.length, rotVal w (i + 1) := by rw [hsum_eq, hshift]
    _ = (∏ i ∈ Finset.range w.length, 2 ^ (w.getD (i % w.length) 0)) *
          ∏ i ∈ Finset.range w.length, rotVal w (i + 1) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = ∏ i ∈ Finset.range w.length, (2 ^ (w.getD (i % w.length) 0) * rotVal w (i + 1)) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i ∈ Finset.range w.length, (3 * rotVal w i + 1) := by
          apply Finset.prod_congr rfl
          intro i _
          exact rotVal_step hw hd hden i

/-- Unconditional Eliahou product inequality: `S log 2 - k log 3 ≤ k / (3 * lo)`. -/
theorem cycle_log_gap_le {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {lo : ℕ} (hlo : 0 < lo) (hmin : ∀ i, lo ≤ rotVal w i) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤ (w.length : ℝ) / (3 * (lo : ℝ)) := by
  have hprod := cycle_word_product hw hd hden
  have hPpos : 0 < ∏ i ∈ Finset.range w.length, rotVal w i :=
    Finset.prod_pos (fun i _ => rotVal_pos hd hden i)
  -- (3*lo)^k * ∏ (3*y_i + 1) ≤ (3*lo + 1)^k * 3^k * ∏ y_i
  have hineq : 2 ^ w.sum * (3 * lo) ^ w.length ≤ 3 ^ w.length * (3 * lo + 1) ^ w.length := by
    have hfac : ∀ i ∈ Finset.range w.length,
        (3 * lo) * (3 * rotVal w i + 1) ≤ ((3 * lo + 1) * 3) * rotVal w i := by
      intro i _
      have := hmin i
      nlinarith
    have hpr := Finset.prod_le_prod hfac
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hpr
    rw [← hprod] at hpr
    have h1 : (2 ^ w.sum * (3 * lo) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i ≤
        (3 ^ w.length * (3 * lo + 1) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i := by
      calc (2 ^ w.sum * (3 * lo) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i
          = 3 ^ w.length * lo ^ w.length * (2 ^ w.sum * ∏ i ∈ Finset.range w.length, rotVal w i) := by
              rw [mul_pow]; ring
        _ ≤ (3 * lo + 1) ^ w.length * 3 ^ w.length * ∏ i ∈ Finset.range w.length, rotVal w i := hpr
        _ = (3 ^ w.length * (3 * lo + 1) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i := by ring
    exact Nat.le_of_mul_le_mul_right h1 hPpos
  have hineqR : ((2 : ℝ) ^ w.sum) * (3 * (lo : ℝ)) ^ w.length ≤
      (3 : ℝ) ^ w.length * (3 * (lo : ℝ) + 1) ^ w.length := by exact_mod_cast hineq
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hlog := Real.log_le_log (by positivity) hineqR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hrat : Real.log (3 * (lo : ℝ) + 1) - Real.log (3 * (lo : ℝ)) ≤ 1 / (3 * (lo : ℝ)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have h1 : (3 * (lo : ℝ) + 1) / (3 * (lo : ℝ)) = 1 + 1 / (3 * (lo : ℝ)) := by
      field_simp [hloR.ne']
    rw [h1]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (lo : ℝ)) by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg w.length)
  have hdiv : (w.length : ℝ) * (1 / (3 * (lo : ℝ))) = (w.length : ℝ) / (3 * (lo : ℝ)) := by ring
  linarith

/-- Direct `k`-indexed Rhin minimum bound (no `2^15` loss from `S < 2k`):
under `PeriodicRank.RhinTwoLogBound`, `lo ≤ 162 * w.length ^ 15`. -/
theorem cycle_min_le_of_rhin (hrhin : PeriodicRank.RhinTwoLogBound)
    {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {lo : ℕ} (hlo : 0 < lo) (hmin : ∀ i, lo ≤ rotVal w i) :
    lo ≤ 162 * w.length ^ 15 := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hgap := cycle_log_gap_le hw hd hden hlo hmin
  have h3lt2 : (3 : ℝ) ^ w.length < (2 : ℝ) ^ w.sum := by
    have : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum := sub_pos.mp hd
    exact_mod_cast this
  have hΛpos : 0 < (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
    have := Real.log_lt_log (by positivity) h3lt2
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hrh := hrhin w.length hkpos (w.sum : ℤ)
  simp only [Int.cast_natCast, abs_of_pos hΛpos] at hrh
  have hk1 : (1 : ℝ) ≤ w.length := by exact_mod_cast hkpos
  have hp : (w.length : ℝ) ^ (133 / 10 : ℝ) ≤ (w.length : ℝ) ^ 14 := by
    rw [← Real.rpow_natCast (w.length : ℝ) 14]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hlb : 1 / (484 * (w.length : ℝ) ^ 14) < (w.length : ℝ) / (3 * (lo : ℝ)) := by
    have h1 : 1 / (484 * (w.length : ℝ) ^ 14) ≤ 1 / (484 * (w.length : ℝ) ^ (133 / 10 : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    linarith
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlb
  have h3lo : 3 * (lo : ℝ) < 484 * (w.length : ℝ) ^ 15 := by
    have : (w.length : ℝ) * (484 * (w.length : ℝ) ^ 14) = 484 * (w.length : ℝ) ^ 15 := by ring
    linarith
  have hloR' : (lo : ℝ) < 162 * (w.length : ℝ) ^ 15 := by
    have : (0 : ℝ) < (w.length : ℝ) ^ 15 := by positivity
    linarith
  have hloN : lo < 162 * w.length ^ 15 := by exact_mod_cast hloR'
  omega

/-! ### Section 5: Certified positive topological entropy inside `W = 21 / 20` -/

def tail10 : List ℕ := [2, 1, 2, 1, 2, 2, 1, 2, 1, 2]

def tail39 : List ℕ :=
  [2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2,
   1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2]

/-- Pure-`ℤ` interval propagator for `checkBranchBlock` (`lo` scaled by `66500`, `hi` by `76500`,
with `21 / 20 = 80325 / 76500`). -/
def checkBranchBlockGo (tLo tHi : ℤ) : List ℕ → ℤ → ℤ → Bool
  | [], lo, hi => decide (tLo ≤ lo ∧ hi ≤ tHi)
  | a :: rest, lo, hi =>
    let lo' := lo + 105400 - (a : ℤ) * 66500
    let hi' := hi + 121250 - (a : ℤ) * 76500
    decide (1 ≤ a ∧ 0 ≤ lo' ∧ hi' ≤ 80325) && checkBranchBlockGo tLo tHi rest lo' hi'

/-- Pure-`ℤ` check that block `w` maps `[lo0/66500, hi0/76500]` into `[tLo/66500, tHi/76500]`
while staying inside `[0, 21/20]`. -/
def checkBranchBlock (w : List ℕ) (lo0 hi0 tLo tHi : ℤ) : Bool :=
  decide (0 ≤ lo0 ∧ hi0 ≤ 80325) && checkBranchBlockGo tLo tHi w lo0 hi0

lemma checkBranchBlockGo_sound (w : List ℕ) (lo hi tLo tHi : ℤ) (h : ℝ)
    (hlo : (lo : ℝ) / 66500 ≤ h) (hhi : h ≤ (hi : ℝ) / 76500)
    (h0 : 0 ≤ h) (h1 : h ≤ (21 : ℝ) / 20)
    (hchk : checkBranchBlockGo tLo tHi w lo hi = true) :
    PointWalk ((21 : ℝ) / 20) h w ∧
      (tLo : ℝ) / 66500 ≤ h + drift w ∧ h + drift w ≤ (tHi : ℝ) / 76500 := by
  induction w generalizing lo hi h with
  | nil =>
    simp only [checkBranchBlockGo, decide_eq_true_eq] at hchk
    refine ⟨⟨by simp, fun t ht => ?_⟩, ?_, ?_⟩
    · simp only [List.length_nil, Nat.le_zero] at ht; subst ht
      simp [drift_nil, h0, h1]
    · simp only [drift_nil, add_zero]
      have ht1 : (tLo : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hchk.1
      linarith
    · simp only [drift_nil, add_zero]
      have ht2 : (hi : ℝ) ≤ (tHi : ℝ) := by exact_mod_cast hchk.2
      linarith
  | cons a rest ih =>
    simp only [checkBranchBlockGo, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨ha1, hlo'0, hhi'W⟩, hrest⟩
    set h' := h + (log2_3 - (a : ℝ))
    have hlo'_R : ((lo + 105400 - (a : ℤ) * 66500 : ℤ) : ℝ) / 66500 ≤ h' := by
      push_cast; linarith [log2_3_gt]
    have hhi'_R : h' ≤ ((hi + 121250 - (a : ℤ) * 76500 : ℤ) : ℝ) / 76500 := by
      push_cast; linarith [log2_3_lt]
    have h0' : 0 ≤ h' := by
      have : (0 : ℝ) ≤ ((lo + 105400 - (a : ℤ) * 66500 : ℤ) : ℝ) := by exact_mod_cast hlo'0
      linarith
    have h1' : h' ≤ (21 : ℝ) / 20 := by
      have : ((hi + 121250 - (a : ℤ) * 76500 : ℤ) : ℝ) ≤ 80325 := by exact_mod_cast hhi'W
      linarith
    obtain ⟨hpw, hendlo, hendhi⟩ := ih _ _ h' hlo'_R hhi'_R h0' h1' hrest
    refine ⟨pointWalk_cons_iff.mpr ⟨ha1, h0, h1, hpw⟩, ?_, ?_⟩
    · rw [drift_cons]; linarith
    · rw [drift_cons]; linarith

lemma checkBranchBlock_sound {w : List ℕ} {lo0 hi0 tLo tHi : ℤ}
    (hchk : checkBranchBlock w lo0 hi0 tLo tHi = true)
    (h : ℝ) (hlo : (lo0 : ℝ) / 66500 ≤ h) (hhi : h ≤ (hi0 : ℝ) / 76500) :
    PointWalk ((21 : ℝ) / 20) h w ∧
      (tLo : ℝ) / 66500 ≤ h + drift w ∧ h + drift w ≤ (tHi : ℝ) / 76500 := by
  unfold checkBranchBlock at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have h0 : 0 ≤ h := by
    have : (0 : ℝ) ≤ (lo0 : ℝ) := by exact_mod_cast hchk.1.1
    linarith
  have h1 : h ≤ (21 : ℝ) / 20 := by
    have : (hi0 : ℝ) ≤ 80325 := by exact_mod_cast hchk.1.2
    linarith
  exact checkBranchBlockGo_sound w lo0 hi0 tLo tHi h hlo hhi h0 h1 hchk.2

lemma branch_blocks_ok :
    checkBranchBlock (1 :: 2 :: tail10) 27664 33660 27664 35496 = true ∧
    checkBranchBlock (2 :: 1 :: tail10) 27664 33660 27664 35496 = true ∧
    checkBranchBlock (1 :: 2 :: tail39) 29260 35496 27664 35496 = true ∧
    checkBranchBlock (2 :: 1 :: tail39) 29260 35496 27664 35496 = true := by
  decide

lemma pointWalk_append {W h₀ : ℝ} {u v : List ℕ}
    (hu : PointWalk W h₀ u) (hv : PointWalk W (h₀ + drift u) v) :
    PointWalk W h₀ (u ++ v) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hu.1 a h1
    · exact hv.1 a h2
  · intro t ht
    rw [List.length_append] at ht
    by_cases htu : t ≤ u.length
    · rw [List.take_append_of_le_length htu]
      exact hu.2 t htu
    · have h1 : (u ++ v).take t = u ++ v.take (t - u.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [h1, drift_append, ← add_assoc]
      exact hv.2 (t - u.length) (by omega)

lemma stripWord_of_pointWalk {W h₀ : ℝ} {u : List ℕ} (hu : PointWalk W h₀ u) :
    StripWord W u := by
  refine ⟨hu.1, ?_⟩
  intro i hi j hj
  have h1 := hu.2 i hi
  have h2 := hu.2 j hj
  linarith

/-- Recursive construction of a branching walk of `m` macro-blocks from `h ∈ [52/125, 58/125]`. -/
noncomputable def branchWalk : (m : ℕ) → ℝ → (Fin m → Bool) → List ℕ
  | 0, _, _ => []
  | m + 1, h, bits =>
    let blk :=
      if h ≤ (11 : ℝ) / 25 then
        if bits 0 then 2 :: 1 :: tail10 else 1 :: 2 :: tail10
      else
        if bits 0 then 2 :: 1 :: tail39 else 1 :: 2 :: tail39
    blk ++ branchWalk m (h + drift blk) (fun i => bits i.succ)

lemma branchWalk_spec : ∀ (m : ℕ) (h : ℝ) (bits : Fin m → Bool),
    (52 : ℝ) / 125 ≤ h → h ≤ (58 : ℝ) / 125 →
    PointWalk ((21 : ℝ) / 20) h (branchWalk m h bits) ∧
      (52 : ℝ) / 125 ≤ h + drift (branchWalk m h bits) ∧
      h + drift (branchWalk m h bits) ≤ (58 : ℝ) / 125 ∧
      m ≤ (branchWalk m h bits).length ∧ (branchWalk m h bits).length ≤ 41 * m := by
  intro m
  induction m with
  | zero =>
    intro h bits hlo hhi
    simp only [branchWalk, drift_nil, add_zero, List.length_nil, mul_zero]
    refine ⟨⟨by simp, fun t ht => ?_⟩, hlo, hhi, le_rfl, le_rfl⟩
    simp only [List.length_nil, Nat.le_zero] at ht; subst ht
    simp [drift_nil]; constructor <;> linarith
  | succ m ih =>
    intro h bits hlo hhi
    unfold branchWalk
    set blk :=
      if h ≤ (11 : ℝ) / 25 then
        if bits 0 then 2 :: 1 :: tail10 else 1 :: 2 :: tail10
      else
        if bits 0 then 2 :: 1 :: tail39 else 1 :: 2 :: tail39
    have hblk : PointWalk ((21 : ℝ) / 20) h blk ∧
        (52 : ℝ) / 125 ≤ h + drift blk ∧ h + drift blk ≤ (58 : ℝ) / 125 ∧
        1 ≤ blk.length ∧ blk.length ≤ 41 := by
      dsimp only [blk]
      split_ifs with hmid hb1 hb2
      · have hchk := checkBranchBlock_sound branch_blocks_ok.2.1 h
          (by norm_num; linarith) (by norm_num; linarith)
        exact ⟨hchk.1, by norm_num at hchk; linarith, by norm_num at hchk; linarith, by decide, by decide⟩
      · have hchk := checkBranchBlock_sound branch_blocks_ok.1 h
          (by norm_num; linarith) (by norm_num; linarith)
        exact ⟨hchk.1, by norm_num at hchk; linarith, by norm_num at hchk; linarith, by decide, by decide⟩
      · have hchk := checkBranchBlock_sound branch_blocks_ok.2.2.2 h
          (by norm_num; linarith) (by norm_num; linarith)
        exact ⟨hchk.1, by norm_num at hchk; linarith, by norm_num at hchk; linarith, by decide, by decide⟩
      · have hchk := checkBranchBlock_sound branch_blocks_ok.2.2.1 h
          (by norm_num; linarith) (by norm_num; linarith)
        exact ⟨hchk.1, by norm_num at hchk; linarith, by norm_num at hchk; linarith, by decide, by decide⟩
    obtain ⟨hpw_tail, hlo_t, hhi_t, hlen_lo, hlen_hi⟩ :=
      ih (h + drift blk) (fun i => bits i.succ) hblk.2.1 hblk.2.2.1
    refine ⟨pointWalk_append hblk.1 hpw_tail, ?_, ?_, ?_, ?_⟩
    · rw [drift_append, ← add_assoc]; exact hlo_t
    · rw [drift_append, ← add_assoc]; exact hhi_t
    · rw [List.length_append]; omega
    · rw [List.length_append]; omega

lemma branchWalk_prefix_inj : ∀ (m : ℕ) (h : ℝ) (b₁ b₂ : Fin m → Bool) (r₁ r₂ : List ℕ),
    branchWalk m h b₁ ++ r₁ = branchWalk m h b₂ ++ r₂ → b₁ = b₂ := by
  intro m
  induction m with
  | zero =>
    intro h b₁ b₂ _ _ _
    funext i; exact i.elim0
  | succ m ih =>
    intro h b₁ b₂ r₁ r₂ heq
    unfold branchWalk at heq
    rw [List.append_assoc, List.append_assoc] at heq
    have hb0 : b₁ 0 = b₂ 0 := by
      by_cases hmid : h ≤ (11 : ℝ) / 25
      · simp only [hmid, ↓reduceIte] at heq
        cases hb1 : b₁ 0 <;> cases hb2 : b₂ 0 <;> simp [hb1, hb2] at heq ⊢
      · simp only [hmid, ↓reduceIte] at heq
        cases hb1 : b₁ 0 <;> cases hb2 : b₂ 0 <;> simp [hb1, hb2] at heq ⊢
    -- First blocks are identical, so cancel them!
    have hblk_eq :
        (if h ≤ (11 : ℝ) / 25 then if b₁ 0 then 2 :: 1 :: tail10 else 1 :: 2 :: tail10
          else if b₁ 0 then 2 :: 1 :: tail39 else 1 :: 2 :: tail39) =
        (if h ≤ (11 : ℝ) / 25 then if b₂ 0 then 2 :: 1 :: tail10 else 1 :: 2 :: tail10
          else if b₂ 0 then 2 :: 1 :: tail39 else 1 :: 2 :: tail39) := by rw [hb0]
    rw [hblk_eq] at heq
    have htail_eq := List.append_cancel_left heq
    have htail := ih _ (fun i => b₁ i.succ) (fun i => b₂ i.succ) r₁ r₂ htail_eq
    funext i
    refine Fin.cases hb0 (fun j => congrFun htail j) i

/-- **Certified Positive Topological Entropy in `[0, 21/20]`:**
For every `m : ℕ`, there exist `2^m` distinct words of exact length `41 * m` in
`StripWord (21 / 20)`. Thus the excluded class `xMax / xMin ≤ 2.06` has strictly positive
topological entropy (at least `2^(1/41) > 1.0170` per step), completely beyond zero-entropy
Sturmian / Christoffel / bounded-defect families. -/
theorem exists_exponential_strip_words_21_20 (m : ℕ) :
    ∃ S : Finset (List ℕ), S.card = 2 ^ m ∧
      ∀ u ∈ S, u.length = 41 * m ∧ StripWord ((21 : ℝ) / 20) u := by
  let h0 : ℝ := (11 : ℝ) / 25
  have hh0_lo : (52 : ℝ) / 125 ≤ h0 := by norm_num [h0]
  have hh0_hi : h0 ≤ (58 : ℝ) / 125 := by norm_num [h0]
  -- Pad any m-block walk to exact length 41 * m by appending 41 * m more blocks and taking 41 * m.
  let padWord (bits : Fin m → Bool) : List ℕ :=
    let w1 := branchWalk m h0 bits
    let w2 := branchWalk (41 * m) (h0 + drift w1) (fun _ => false)
    (w1 ++ w2).take (41 * m)
  let S : Finset (List ℕ) := Finset.univ.image padWord
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro b₁ b₂ heq
      have h1 := branchWalk_spec m h0 b₁ hh0_lo hh0_hi
      have h2 := branchWalk_spec m h0 b₂ hh0_lo hh0_hi
      have h1len : (branchWalk m h0 b₁).length ≤ 41 * m := h1.2.2.2.2
      have h2len : (branchWalk m h0 b₂).length ≤ 41 * m := h2.2.2.2.2
      dsimp only [padWord] at heq
      rw [List.take_append, List.take_of_length_le h1len,
        List.take_append, List.take_of_length_le h2len] at heq
      exact branchWalk_prefix_inj m h0 b₁ b₂ _ _ heq
  · intro u hu
    obtain ⟨bits, _, rfl⟩ := Finset.mem_image.mp hu
    dsimp only [padWord]
    let w1 := branchWalk m h0 bits
    let w2 := branchWalk (41 * m) (h0 + drift w1) (fun _ => false)
    have h1 := branchWalk_spec m h0 bits hh0_lo hh0_hi
    have h2 := branchWalk_spec (41 * m) (h0 + drift w1) (fun _ => false) h1.2.1 h1.2.2.1
    have htot_len : 41 * m ≤ (w1 ++ w2).length := by
      rw [List.length_append]
      have : 41 * m ≤ w2.length := h2.2.2.2.1
      omega
    have hpw := pointWalk_append h1.1 h2.1
    have hpw_take : PointWalk ((21 : ℝ) / 20) h0 ((w1 ++ w2).take (41 * m)) := by
      refine ⟨fun a ha => hpw.1 a (List.mem_of_mem_take ha), fun t ht => ?_⟩
      rw [List.length_take_of_le htot_len] at ht
      rw [List.take_take, min_eq_left ht]
      exact hpw.2 t (le_trans ht htot_len)
    exact ⟨List.length_take_of_le htot_len, stripWord_of_pointWalk hpw_take⟩

/-! ### Section 6: Exact `decide`-verified certificates and flagship cycle theorems -/

/-- Certificate A: `W = 21 / 20`, `M = 220`, `P / Q = 53 / 50`, `c_split ≤ 2`, `(53/50)^18 < 3`. -/
def certA_v : NatTree := (.node
  (.node
    (.node
      (.node (.node (.node (.node (.node (.leaf 2632) (.leaf 2635)) (.node (.leaf 3368) (.leaf 3507))) (.node (.node (.leaf 3011) (.leaf 3109)) (.node (.leaf 4038) (.leaf 0)))) (.node (.node (.node (.leaf 3987) (.leaf 4099)) (.node (.leaf 2548) (.leaf 2660))) (.node (.node (.leaf 2280) (.leaf 4671)) (.node (.leaf 3280) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2253) (.leaf 4219)) (.node (.leaf 3301) (.leaf 2935))) (.node (.node (.leaf 2871) (.leaf 2410)) (.node (.leaf 3737) (.leaf 0)))) (.node (.node (.node (.leaf 3648) (.leaf 3184)) (.node (.leaf 4954) (.leaf 2385))) (.node (.node (.leaf 4386) (.leaf 3660)) (.node (.leaf 2848) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2603) (.leaf 2158)) (.node (.leaf 3368) (.leaf 3459))) (.node (.node (.leaf 2944) (.leaf 2797)) (.node (.leaf 3769) (.leaf 0)))) (.node (.node (.node (.leaf 3924) (.leaf 3442)) (.node (.leaf 2548) (.leaf 2617))) (.node (.node (.leaf 4434) (.leaf 4472)) (.node (.leaf 2848) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3987) (.leaf 4168)) (.node (.leaf 3102) (.leaf 2693))) (.node (.node (.leaf 2372) (.leaf 4724)) (.node (.leaf 3694) (.leaf 0)))) (.node (.node (.node (.leaf 3011) (.leaf 3152)) (.node (.leaf 4854) (.leaf 0))) (.node (.node (.leaf 3844) (.leaf 3562)) (.node (.leaf 2777) (.leaf 0)))))))
    (.node
      (.node (.node (.node (.node (.node (.leaf 2621) (.leaf 2375)) (.node (.leaf 3368) (.leaf 3497))) (.node (.node (.leaf 2978) (.leaf 3036)) (.node (.leaf 3769) (.leaf 0)))) (.node (.node (.node (.leaf 3935) (.leaf 3850)) (.node (.leaf 2548) (.leaf 2624))) (.node (.node (.leaf 4464) (.leaf 4644)) (.node (.leaf 2943) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2042) (.leaf 4219)) (.node (.leaf 3269) (.leaf 2693))) (.node (.node (.leaf 2653) (.leaf 2410)) (.node (.leaf 3708) (.leaf 0)))) (.node (.node (.node (.leaf 3263) (.leaf 3184)) (.node (.leaf 4941) (.leaf 2130))) (.node (.node (.leaf 4233) (.leaf 3562)) (.node (.leaf 2788) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2495) (.leaf 2158)) (.node (.leaf 3311) (.leaf 3275))) (.node (.node (.leaf 2936) (.leaf 2503)) (.node (.leaf 3769) (.leaf 0)))) (.node (.node (.node (.leaf 3874) (.leaf 3184)) (.node (.leaf 5000) (.leaf 2567))) (.node (.node (.leaf 4409) (.leaf 4053)) (.node (.leaf 2848) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3987) (.leaf 4157)) (.node (.leaf 2783) (.leaf 2693))) (.node (.node (.leaf 2280) (.leaf 4695)) (.node (.leaf 3587) (.leaf 0)))) (.node (.node (.node (.leaf 3011) (.leaf 3119)) (.node (.leaf 4521) (.leaf 0))) (.node (.node (.leaf 3465) (.leaf 3562)) (.node (.leaf 2756) (.leaf 0))))))))
  (.node
    (.node
      (.node (.node (.node (.node (.node (.leaf 2624) (.leaf 2515)) (.node (.leaf 3368) (.leaf 3501))) (.node (.node (.leaf 3011) (.leaf 3088)) (.node (.leaf 3866) (.leaf 0)))) (.node (.node (.node (.leaf 3956) (.leaf 4006)) (.node (.leaf 2548) (.leaf 2632))) (.node (.node (.leaf 4464) (.leaf 4665)) (.node (.leaf 3095) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2130) (.leaf 4219)) (.node (.leaf 3293) (.leaf 2788))) (.node (.node (.leaf 2783) (.leaf 2410)) (.node (.leaf 3715) (.leaf 0)))) (.node (.node (.node (.leaf 3458) (.leaf 3184)) (.node (.leaf 4948) (.leaf 2253))) (.node (.node (.leaf 4337) (.leaf 3562)) (.node (.leaf 2814) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2567) (.leaf 2158)) (.node (.leaf 3336) (.leaf 3393))) (.node (.node (.leaf 2942) (.leaf 2640)) (.node (.leaf 3769) (.leaf 0)))) (.node (.node (.node (.leaf 3911) (.leaf 3281)) (.node (.leaf 2548) (.leaf 2603))) (.node (.node (.leaf 4415) (.leaf 4286)) (.node (.leaf 2848) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3987) (.leaf 4162)) (.node (.leaf 2950) (.leaf 2693))) (.node (.node (.leaf 2280) (.leaf 4724)) (.node (.leaf 3661) (.leaf 0)))) (.node (.node (.node (.leaf 3011) (.leaf 3127)) (.node (.leaf 4724) (.leaf 0))) (.node (.node (.leaf 3630) (.leaf 3562)) (.node (.leaf 2772) (.leaf 0)))))))
    (.node
      (.node (.node (.node (.node (.node (.leaf 2617) (.leaf 2248)) (.node (.leaf 3368) (.leaf 3488))) (.node (.node (.leaf 2952) (.leaf 2938)) (.node (.leaf 3769) (.leaf 0)))) (.node (.node (.node (.leaf 3929) (.leaf 3646)) (.node (.leaf 2548) (.leaf 2621))) (.node (.node (.leaf 4464) (.leaf 4588)) (.node (.leaf 2848) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2042) (.leaf 4188)) (.node (.leaf 3210) (.leaf 2693))) (.node (.node (.leaf 2504) (.leaf 2410)) (.node (.leaf 3705) (.leaf 0)))) (.node (.node (.node (.leaf 3107) (.leaf 3184)) (.node (.leaf 4917) (.leaf 2042))) (.node (.node (.leaf 4062) (.leaf 3562)) (.node (.leaf 2780) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2385) (.leaf 4219)) (.node (.leaf 3304) (.leaf 3111))) (.node (.node (.leaf 2917) (.leaf 2410)) (.node (.leaf 3769) (.leaf 0)))) (.node (.node (.node (.leaf 3791) (.leaf 3184)) (.node (.leaf 4972) (.leaf 2495))) (.node (.node (.leaf 4404) (.leaf 3828)) (.node (.leaf 2848) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3987) (.leaf 4142)) (.node (.leaf 2641) (.leaf 2693))) (.node (.node (.leaf 2280) (.leaf 4677)) (.node (.leaf 3456) (.leaf 0)))) (.node (.node (.node (.leaf 3011) (.leaf 3116)) (.node (.leaf 4273) (.leaf 0))) (.node (.node (.leaf 3368) (.leaf 3531)) (.node (.leaf 2715) (.leaf 0)))))))))

lemma certA_ok : certCheck 21 20 220 4 53 50 certA_v = true := by decide

lemma certA_min : allBelow 220 (fun i => decide (2042 ≤ certA_v.get i)) 8 0 = true := by decide

lemma certA_ends : certA_v.get 0 * certA_v.get 219 ≤ 2 * 2042 ^ 2 := by decide

/-- Certificate B: `W = 6 / 5`, `M = 200`, `P / Q = 119 / 100`, `c_split ≤ 3`, `(119/100)^6 < 3`. -/
def certB_v : NatTree := (.node
  (.node
    (.node
      (.node (.node (.node (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2973) (.leaf 2102))) (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 3536) (.leaf 0)))) (.node (.node (.node (.leaf 2500) (.leaf 4204)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 1487)) (.node (.leaf 2973) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1487) (.leaf 2102)) (.node (.leaf 5000) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 2973)) (.node (.leaf 1768) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 2102))) (.node (.node (.leaf 2102) (.leaf 2973)) (.node (.leaf 3536) (.leaf 0)))) (.node (.node (.node (.leaf 2500) (.leaf 2102)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2973) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2500) (.leaf 4204)) (.node (.leaf 2500) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 2973)) (.node (.leaf 1487) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 3536) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 0)))))))
    (.node
      (.node (.node (.node (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 2102))) (.node (.node (.leaf 2102) (.leaf 2973)) (.node (.leaf 3536) (.leaf 0)))) (.node (.node (.node (.leaf 2500) (.leaf 2102)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 1768) (.leaf 2500)) (.node (.leaf 2973) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1487) (.leaf 4204)) (.node (.leaf 5000) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 2973)) (.node (.leaf 1768) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 1487) (.leaf 2500)) (.node (.leaf 5000) (.leaf 2102))) (.node (.node (.leaf 1768) (.leaf 2973)) (.node (.leaf 3536) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2973) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2500) (.leaf 4204)) (.node (.leaf 2500) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 1487)) (.node (.leaf 2973) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 3536) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2102)) (.node (.leaf 2500) (.leaf 0))))))))
  (.node
    (.node
      (.node (.node (.node (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 2102))) (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 3536) (.leaf 0)))) (.node (.node (.node (.leaf 2500) (.leaf 4204)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 1768) (.leaf 1487)) (.node (.leaf 2973) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1487) (.leaf 2102)) (.node (.leaf 5000) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 2973)) (.node (.leaf 1768) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 5000) (.leaf 2102))) (.node (.node (.leaf 2102) (.leaf 2973)) (.node (.leaf 3536) (.leaf 0)))) (.node (.node (.node (.leaf 2500) (.leaf 3536)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2973) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2500) (.leaf 4204)) (.node (.leaf 2500) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 1487)) (.node (.leaf 2973) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 3536) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2102)) (.node (.leaf 2500) (.leaf 0)))))))
    (.node
      (.node (.node (.node (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 2102))) (.node (.node (.leaf 2102) (.leaf 2973)) (.node (.leaf 3536) (.leaf 0)))) (.node (.node (.node (.leaf 2500) (.leaf 2102)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2973) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2500) (.leaf 4204)) (.node (.leaf 5000) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 2973)) (.node (.leaf 1768) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 2500) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 1487) (.leaf 2102)) (.node (.leaf 5000) (.leaf 2102))) (.node (.node (.leaf 1768) (.leaf 2973)) (.node (.leaf 1768) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 4204) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2500)) (.node (.leaf 1487) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2500) (.leaf 4204)) (.node (.leaf 2500) (.leaf 0))) (.node (.node (.leaf 3536) (.leaf 1487)) (.node (.leaf 2973) (.leaf 0)))) (.node (.node (.node (.leaf 2102) (.leaf 3536)) (.node (.leaf 3536) (.leaf 0))) (.node (.node (.leaf 2973) (.leaf 2102)) (.node (.leaf 2500) (.leaf 0)))))))))

lemma certB_ok : certCheck 6 5 200 4 119 100 certB_v = true := by decide

lemma certB_min : allBelow 200 (fun i => decide (1487 ≤ certB_v.get i)) 8 0 = true := by decide

lemma certB_ends : certB_v.get 0 * certB_v.get 199 ≤ 3 * 1487 ^ 2 := by decide

/-- Certificate C: `W = 9 / 5`, `M = 200`, `P / Q = 208 / 125`, `c_split ≤ 2`, `(208/125)^15 < 3^7`. -/
def certC_v : NatTree := (.node
  (.node
    (.node
      (.node (.node (.node (.node (.node (.leaf 2272) (.leaf 4189)) (.node (.leaf 3778) (.leaf 3484))) (.node (.node (.leaf 2962) (.leaf 4097)) (.node (.leaf 4927) (.leaf 0)))) (.node (.node (.node (.leaf 2141) (.leaf 2962)) (.node (.leaf 3562) (.leaf 0))) (.node (.node (.leaf 4097) (.leaf 3778)) (.node (.leaf 4543) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2173) (.leaf 2049)) (.node (.leaf 2464) (.leaf 0))) (.node (.node (.leaf 2834) (.leaf 3920)) (.node (.leaf 4714) (.leaf 0)))) (.node (.node (.node (.leaf 2049) (.leaf 2834)) (.node (.leaf 3408) (.leaf 0))) (.node (.node (.leaf 3920) (.leaf 3615)) (.node (.leaf 4347) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2222) (.leaf 4098)) (.node (.leaf 3696) (.leaf 3408))) (.node (.node (.leaf 2897) (.leaf 4008)) (.node (.leaf 4819) (.leaf 0)))) (.node (.node (.node (.leaf 2095) (.leaf 2897)) (.node (.leaf 3484) (.leaf 0))) (.node (.node (.leaf 4008) (.leaf 3696)) (.node (.leaf 4444) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2173) (.leaf 3006)) (.node (.leaf 3615) (.leaf 0))) (.node (.node (.leaf 2792) (.leaf 3862)) (.node (.leaf 4645) (.leaf 0)))) (.node (.node (.node (.leaf 3006) (.leaf 2792)) (.node (.leaf 5000) (.leaf 0))) (.node (.node (.leaf 3862) (.leaf 3562)) (.node (.leaf 4283) (.leaf 0)))))))
    (.node
      (.node (.node (.node (.node (.node (.leaf 2272) (.leaf 4189)) (.node (.leaf 3778) (.leaf 3484))) (.node (.node (.leaf 2897) (.leaf 4008)) (.node (.leaf 4819) (.leaf 0)))) (.node (.node (.node (.leaf 2095) (.leaf 2897)) (.node (.leaf 3484) (.leaf 0))) (.node (.node (.leaf 4097) (.leaf 3778)) (.node (.leaf 4543) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2173) (.leaf 3006)) (.node (.leaf 3615) (.leaf 0))) (.node (.node (.leaf 2834) (.leaf 3920)) (.node (.leaf 4714) (.leaf 0)))) (.node (.node (.node (.leaf 2019) (.leaf 2792)) (.node (.leaf 3358) (.leaf 0))) (.node (.node (.leaf 3920) (.leaf 3615)) (.node (.leaf 4347) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2222) (.leaf 4098)) (.node (.leaf 3696) (.leaf 3408))) (.node (.node (.leaf 2834) (.leaf 3920)) (.node (.leaf 4714) (.leaf 0)))) (.node (.node (.node (.leaf 2049) (.leaf 2834)) (.node (.leaf 3408) (.leaf 0))) (.node (.node (.leaf 4008) (.leaf 3696)) (.node (.leaf 4444) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2141) (.leaf 2962)) (.node (.leaf 3562) (.leaf 0))) (.node (.node (.leaf 4158) (.leaf 3862)) (.node (.leaf 4645) (.leaf 0)))) (.node (.node (.node (.leaf 2962) (.leaf 4097)) (.node (.leaf 4927) (.leaf 0))) (.node (.node (.leaf 3862) (.leaf 3562)) (.node (.leaf 4283) (.leaf 0))))))))
  (.node
    (.node
      (.node (.node (.node (.node (.node (.leaf 2272) (.leaf 4189)) (.node (.leaf 3778) (.leaf 3484))) (.node (.node (.leaf 2962) (.leaf 4097)) (.node (.leaf 4927) (.leaf 0)))) (.node (.node (.node (.leaf 2095) (.leaf 2897)) (.node (.leaf 3484) (.leaf 0))) (.node (.node (.leaf 4097) (.leaf 3778)) (.node (.leaf 4543) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2173) (.leaf 2019)) (.node (.leaf 3615) (.leaf 0))) (.node (.node (.leaf 2834) (.leaf 3920)) (.node (.leaf 4714) (.leaf 0)))) (.node (.node (.node (.leaf 2049) (.leaf 2834)) (.node (.leaf 3408) (.leaf 0))) (.node (.node (.leaf 3920) (.leaf 3615)) (.node (.leaf 4347) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2222) (.leaf 4098)) (.node (.leaf 3696) (.leaf 3408))) (.node (.node (.leaf 2897) (.leaf 4008)) (.node (.leaf 4819) (.leaf 0)))) (.node (.node (.node (.leaf 2049) (.leaf 2834)) (.node (.leaf 3408) (.leaf 0))) (.node (.node (.leaf 4008) (.leaf 3696)) (.node (.leaf 4444) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2141) (.leaf 2962)) (.node (.leaf 3562) (.leaf 0))) (.node (.node (.leaf 2792) (.leaf 3862)) (.node (.leaf 4645) (.leaf 0)))) (.node (.node (.node (.leaf 3006) (.leaf 4158)) (.node (.leaf 5000) (.leaf 0))) (.node (.node (.leaf 3862) (.leaf 3562)) (.node (.leaf 4283) (.leaf 0)))))))
    (.node
      (.node (.node (.node (.node (.node (.leaf 2272) (.leaf 4189)) (.node (.leaf 3778) (.leaf 3484))) (.node (.node (.leaf 2897) (.leaf 4008)) (.node (.leaf 4819) (.leaf 0)))) (.node (.node (.node (.leaf 2095) (.leaf 2897)) (.node (.leaf 3484) (.leaf 0))) (.node (.node (.leaf 4008) (.leaf 3696)) (.node (.leaf 4444) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2173) (.leaf 3006)) (.node (.leaf 3615) (.leaf 0))) (.node (.node (.leaf 2792) (.leaf 3862)) (.node (.leaf 4645) (.leaf 0)))) (.node (.node (.node (.leaf 3006) (.leaf 2792)) (.node (.leaf 3358) (.leaf 0))) (.node (.node (.leaf 3920) (.leaf 3615)) (.node (.leaf 4347) (.leaf 0))))))
      (.node (.node (.node (.node (.node (.leaf 2222) (.leaf 4098)) (.node (.leaf 3696) (.leaf 3408))) (.node (.node (.leaf 2834) (.leaf 3920)) (.node (.leaf 4714) (.leaf 0)))) (.node (.node (.node (.leaf 2049) (.leaf 2834)) (.node (.leaf 3408) (.leaf 0))) (.node (.node (.leaf 3920) (.leaf 2464)) (.node (.leaf 4347) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2141) (.leaf 2962)) (.node (.leaf 3562) (.leaf 0))) (.node (.node (.leaf 4097) (.leaf 3778)) (.node (.leaf 4543) (.leaf 0)))) (.node (.node (.node (.leaf 2962) (.leaf 4097)) (.node (.leaf 4927) (.leaf 0))) (.node (.node (.leaf 3862) (.leaf 3562)) (.node (.leaf 4283) (.leaf 0)))))))))

lemma certC_ok : certCheck 9 5 200 5 208 125 certC_v = true := by decide

lemma certC_min : allBelow 200 (fun i => decide (2019 ≤ certC_v.get i)) 8 0 = true := by decide

lemma certC_ends : certC_v.get 0 * certC_v.get 199 ≤ 2 * 2019 ^ 2 := by decide

lemma allBelow_le_get {v : NatTree} {M vmin : ℕ} (hM : M ≤ 256)
    (hall : allBelow M (fun i => decide (vmin ≤ v.get i)) 8 0 = true) :
    ∀ i < M, vmin ≤ v.get i := fun i hi =>
  decide_eq_true_eq.mp (allBelow_sound M (fun i => decide (vmin ≤ v.get i)) 8 0 hall i
    (Nat.zero_le _) (by omega) hi)

/-- Pure-`ℕ` induction for the strict 5th-power elimination bound
`162 * 324^5 * (2*(r+1))^90 < 3^(r-1)` for `r ≥ 615`. -/
lemma exp_beats_poly90 : ∀ r : ℕ, 615 ≤ r → 162 * 324 ^ 5 * (2 * (r + 1)) ^ 90 < 3 ^ (r - 1) := by
  intro r hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero =>
    rw [show 615 + 0 - 1 = 200 * 3 + 14 by rfl, pow_add, pow_mul]
    norm_num
  | succ d ih =>
    have hstep : (615 + d + 1 + 1) ^ 90 ≤ 3 * (615 + d + 1) ^ 90 := by
      have h1 : (615 + d + 2) * 616 ≤ (615 + d + 1) * 617 := by omega
      have hpow := Nat.pow_le_pow_left h1 90
      rw [mul_pow, mul_pow] at hpow
      have hratio : 617 ^ 90 ≤ 3 * 616 ^ 90 := by norm_num
      have h2 : (615 + d + 2) ^ 90 * 616 ^ 90 ≤ 3 * (615 + d + 1) ^ 90 * 616 ^ 90 := by
        calc (615 + d + 2) ^ 90 * 616 ^ 90
            ≤ (615 + d + 1) ^ 90 * 617 ^ 90 := hpow
          _ ≤ (615 + d + 1) ^ 90 * (3 * 616 ^ 90) := Nat.mul_le_mul_left _ hratio
          _ = 3 * (615 + d + 1) ^ 90 * 616 ^ 90 := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    calc 162 * 324 ^ 5 * (2 * (615 + (d + 1) + 1)) ^ 90
        = 162 * 324 ^ 5 * 2 ^ 90 * (615 + d + 1 + 1) ^ 90 := by ring
      _ ≤ 162 * 324 ^ 5 * 2 ^ 90 * (3 * (615 + d + 1) ^ 90) := Nat.mul_le_mul_left _ hstep
      _ = 3 * (162 * 324 ^ 5 * (2 * (615 + d + 1)) ^ 90) := by ring
      _ < 3 * 3 ^ (615 + d - 1) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (615 + (d + 1) - 1) := by
          rw [show 615 + (d + 1) - 1 = (615 + d - 1) + 1 by omega, pow_succ, mul_comm]

/-- Minimal `r` with `N < 2 * 3^r`. -/
lemma exists_min_three_pow (N : ℕ) :
    ∃ r : ℕ, N < 2 * 3 ^ r ∧ (0 < r → 2 * 3 ^ (r - 1) ≤ N) := by
  have hex : ∃ r, N < 2 * 3 ^ r := ⟨N, by
    have : N < 3 ^ N := Nat.lt_pow_self (by norm_num)
    omega⟩
  let r := Nat.find hex
  refine ⟨r, Nat.find_spec hex, fun hr => ?_⟩
  have hnot := Nat.find_min hex (show r - 1 < r by omega)
  omega

lemma carry_bound_of_three_pow {r lo : ℕ} (hlo : 700 ≤ lo) (h3 : 3 ^ (r - 1) ≤ lo) :
    100 * r ≤ lo := by
  by_cases hr : r ≤ 7
  · omega
  · have h8 : 8 ≤ r := by omega
    have hpow : ∀ n, 8 ≤ n → 100 * n ≤ 3 ^ (n - 1) := by
      intro n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction d with
      | zero => norm_num
      | succ d ih =>
        rw [show 8 + (d + 1) - 1 = (8 + d - 1) + 1 by omega, pow_succ]
        omega
    exact le_trans (hpow r h8) h3

lemma log_div_le_of_pow_lt {lo hi p q a b : ℕ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hrat : q * hi ≤ p * lo)
    (hpow : p ^ b < 2 ^ a * q ^ b) :
    Real.log ((hi : ℝ) / lo) / Real.log 2 ≤ (a : ℝ) / b := by
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ log2_pos]
  have hle : (hi : ℝ) / lo ≤ (p : ℝ) / q := by
    rw [div_le_div_iff₀ hloR hqR]
    have : hi * q ≤ p * lo := by linarith
    exact_mod_cast this
  have h1 : Real.log ((hi : ℝ) / lo) ≤ Real.log ((p : ℝ) / q) :=
    Real.log_le_log (div_pos hhiR hloR) hle
  rw [Real.log_div hpR.ne' hqR.ne'] at h1
  have hpowR : (p : ℝ) ^ b < (2 : ℝ) ^ a * (q : ℝ) ^ b := by exact_mod_cast hpow
  have h2 := Real.log_lt_log (pow_pos hpR b) hpowR
  rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) a).ne' (pow_pos hqR b).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at h2
  have h3 : (b : ℝ) * (Real.log p - Real.log q) < (a : ℝ) * Real.log 2 := by linarith
  have h4 : Real.log p - Real.log q < ((a : ℝ) / b) * Real.log 2 := by
    have := (lt_div_iff₀' hbR).mpr h3
    calc Real.log p - Real.log q < (a : ℝ) * Real.log 2 / b := this
      _ = (a : ℝ) / b * Real.log 2 := by ring
  linarith

lemma strip_power_elim {Q P k r c e t : ℕ} (hQ : 0 < Q)
    (hpack : Q ^ r * k ≤ c * (r + 1) * P ^ r) (hpow : P ^ e ≤ 3 ^ t * Q ^ e) :
    k ^ e ≤ (c * (r + 1)) ^ e * 3 ^ (t * r) := by
  have hPr : (P ^ r) ^ e ≤ 3 ^ (t * r) * (Q ^ r) ^ e := by
    calc (P ^ r) ^ e = (P ^ e) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (3 ^ t * Q ^ e) ^ r := Nat.pow_le_pow_left hpow r
      _ = (3 ^ t) ^ r * (Q ^ e) ^ r := mul_pow _ _ _
      _ = 3 ^ (t * r) * (Q ^ r) ^ e := by rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm e r]
  have hp := Nat.pow_le_pow_left hpack e
  rw [mul_pow, mul_pow] at hp
  have hmul : (Q ^ r) ^ e * k ^ e ≤ (Q ^ r) ^ e * ((c * (r + 1)) ^ e * 3 ^ (t * r)) := by
    calc (Q ^ r) ^ e * k ^ e ≤ (c * (r + 1)) ^ e * (P ^ r) ^ e := hp
      _ ≤ (c * (r + 1)) ^ e * (3 ^ (t * r) * (Q ^ r) ^ e) := Nat.mul_le_mul_left _ hPr
      _ = (Q ^ r) ^ e * ((c * (r + 1)) ^ e * 3 ^ (t * r)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma pack_simplify {vmin Q P k r c v0 vM : ℕ} (hv : 0 < vmin)
    (hpack : vmin ^ 2 * Q ^ r * k ≤ (r + 1) * v0 * vM * P ^ r)
    (hends : v0 * vM ≤ c * vmin ^ 2) :
    Q ^ r * k ≤ c * (r + 1) * P ^ r := by
  have h1 : vmin ^ 2 * (Q ^ r * k) ≤ vmin ^ 2 * (c * (r + 1) * P ^ r) := by
    calc vmin ^ 2 * (Q ^ r * k) = vmin ^ 2 * Q ^ r * k := by ring
      _ ≤ (r + 1) * v0 * vM * P ^ r := hpack
      _ = (r + 1) * (v0 * vM) * P ^ r := by ring
      _ ≤ (r + 1) * (c * vmin ^ 2) * P ^ r := by gcongr
      _ = vmin ^ 2 * (c * (r + 1) * P ^ r) := by ring
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

/-- **Flagship Theorem 1 (Positive-Entropy Bounded-Span Cycle Exclusion under Rhin):**
Under the ledger's named hypothesis `PeriodicRank.RhinTwoLogBound`, no nontrivial primitive
positive integral cycle word `w` with odd height ratio `xMax / xMin ≤ 206 / 100` (a strip of
strictly positive topological entropy by `exists_exponential_strip_words_21_20`) and `700 ≤ xMin`
can have length `w.length ≥ 10^20`. -/
theorem no_cycle_ratio_206_of_rhin (hrhin : PeriodicRank.RhinTwoLogBound)
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo hi : ℕ} (hlo : 700 ≤ lo) (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hratio : 100 * hi ≤ 206 * lo) :
    w.length < 10 ^ 20 := by
  have hlo_pos : 0 < lo := by omega
  have hhi_pos : 0 < hi := by have := (hband 0).1; have := (hband 0).2; omega
  obtain ⟨r, hr_gt, hr_min⟩ := exists_min_three_pow (hi - lo)
  have h3_le_lo : 3 ^ (r - 1) ≤ lo := by
    by_cases hr0 : r = 0
    · subst hr0; omega
    · have h1 := hr_min (by omega); omega
  have h3r_lt : 3 ^ r ≤ 2 * lo := by
    cases r with
    | zero => omega
    | succ m =>
      have h1 := hr_min (Nat.succ_pos m)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h1
      omega
  have hcarry_nat : 100 * r ≤ lo := carry_bound_of_three_pow hlo h3_le_lo
  have hW : Real.log ((hi : ℝ) / lo) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * lo) ≤
      (21 : ℝ) / 20 := by
    have hlog_ratio : Real.log ((hi : ℝ) / lo) / Real.log 2 ≤ (209 : ℝ) / 200 :=
      log_div_le_of_pow_lt (p := 103) (q := 50) (a := 209) (b := 200)
        hlo_pos hhi_pos (by norm_num) (by norm_num) (by norm_num)
        (by omega) (by norm_num)
    have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo_pos
    have hcarry_R : (r : ℝ) / (3 * Real.log 2 * lo) ≤ 1 / 200 := by
      have hnum : (r : ℝ) * 200 ≤ 2 * (lo : ℝ) := by
        have : (100 : ℝ) * r ≤ lo := by exact_mod_cast hcarry_nat
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hloR, three_mul_log2_gt_two]
    linarith
  have hvmin := allBelow_le_get (by norm_num) certA_min
  have hpack := cycle_length_le_of_strip hw ha hd hden hprim certA_ok hvmin hlo_pos hband hr_gt hW
  have hpack' : 50 ^ r * w.length ≤ 2 * (r + 1) * 53 ^ r :=
    pack_simplify (by norm_num) hpack certA_ends
  have h18 : w.length ^ 18 ≤ (2 * (r + 1)) ^ 18 * 3 ^ r := by
    simpa using strip_power_elim (t := 1) (by norm_num) hpack' (by norm_num)
  -- Combine with Rhin minimum bound: lo ≤ 162 * k^15
  have hrhin_lo := cycle_min_le_of_rhin hrhin hw hd hden hlo_pos (fun i => (hband i).1)
  have h3r_k : 3 ^ r ≤ 324 * w.length ^ 15 := by omega
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hk3 : w.length ^ 3 ≤ 324 * (2 * (r + 1)) ^ 18 := by
    have h1 : w.length ^ 15 * w.length ^ 3 ≤ w.length ^ 15 * (324 * (2 * (r + 1)) ^ 18) := by
      calc w.length ^ 15 * w.length ^ 3 = w.length ^ 18 := by ring
        _ ≤ (2 * (r + 1)) ^ 18 * 3 ^ r := h18
        _ ≤ (2 * (r + 1)) ^ 18 * (324 * w.length ^ 15) := Nat.mul_le_mul_left _ h3r_k
        _ = w.length ^ 15 * (324 * (2 * (r + 1)) ^ 18) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  -- 5th-power elimination: 3^(r-1) ≤ lo ≤ 162 * k^15 ≤ 162 * 324^5 * (2*(r+1))^90 => r ≤ 614
  have hr_le : r ≤ 614 := by
    by_contra hgt
    have hr615 : 615 ≤ r := by omega
    have hk15 : w.length ^ 15 ≤ 324 ^ 5 * (2 * (r + 1)) ^ 90 := by
      have h5 := Nat.pow_le_pow_left hk3 5
      rw [← pow_mul, mul_pow, ← pow_mul] at h5
      exact h5
    have hupper : 3 ^ (r - 1) ≤ 162 * 324 ^ 5 * (2 * (r + 1)) ^ 90 := by
      calc 3 ^ (r - 1) ≤ lo := h3_le_lo
        _ ≤ 162 * w.length ^ 15 := hrhin_lo
        _ ≤ 162 * (324 ^ 5 * (2 * (r + 1)) ^ 90) := Nat.mul_le_mul_left 162 hk15
        _ = 162 * 324 ^ 5 * (2 * (r + 1)) ^ 90 := by ring
    have hstrict := exp_beats_poly90 r hr615
    omega
  have hk3_ub : w.length ^ 3 < (10 ^ 20) ^ 3 := by
    calc w.length ^ 3 ≤ 324 * (2 * (r + 1)) ^ 18 := hk3
      _ ≤ 324 * (2 * (614 + 1)) ^ 18 := by gcongr
      _ < (10 ^ 20) ^ 3 := by norm_num
  by_contra hge
  push Not at hge
  have := Nat.pow_le_pow_left hge 3
  omega

/-- **Flagship Theorem 2 (Unconditional Wu–Wang-Regime Power Bound at `xMax / xMin ≤ 2.29`):**
Unconditionally (zero external hypotheses), every primitive integral cycle word `w` with
`100 * xMax ≤ 229 * xMin` and `1000 ≤ xMin` satisfies `w.length ^ 6 ≤ (3 * (r + 1)) ^ 6 * 3 ^ r`
with `3 ^ r ≤ 2 * xMin` (hence `S log 2 - k log 3 ≪ (log k)^6 / k^5`, beating Wu–Wang's
exponent `4.117`). -/
theorem diophantine_power_bound_229
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo hi : ℕ} (hlo : 1000 ≤ lo) (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hratio : 100 * hi ≤ 229 * lo) :
    ∃ r : ℕ, 3 ^ r ≤ 2 * lo ∧ w.length ^ 6 ≤ (3 * (r + 1)) ^ 6 * 3 ^ r := by
  have hlo_pos : 0 < lo := by omega
  have hhi_pos : 0 < hi := by have := (hband 0).1; have := (hband 0).2; omega
  obtain ⟨r, hr_gt, hr_min⟩ := exists_min_three_pow (hi - lo)
  have h3_le_lo : 3 ^ (r - 1) ≤ lo := by
    by_cases hr0 : r = 0
    · subst hr0; omega
    · have h1 := hr_min (by omega); omega
  have h3r_le : 3 ^ r ≤ 2 * lo := by
    cases r with
    | zero => omega
    | succ m =>
      have h1 := hr_min (Nat.succ_pos m)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h1
      omega
  have hcarry_nat : 125 * r ≤ lo := by
    by_cases hr : r ≤ 8
    · omega
    · have h9 : 9 ≤ r := by omega
      have hpow : ∀ n, 9 ≤ n → 125 * n ≤ 3 ^ (n - 1) := by
        intro n hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => norm_num
        | succ d ih =>
          rw [show 9 + (d + 1) - 1 = (9 + d - 1) + 1 by omega, pow_succ]; omega
      exact le_trans (hpow r h9) h3_le_lo
  have hW : Real.log ((hi : ℝ) / lo) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * lo) ≤
      (6 : ℝ) / 5 := by
    have hpow229 : (229 : ℕ) ^ 250 < 2 ^ 299 * 100 ^ 250 := by
      rw [show (299 : ℕ) = 149 * 2 + 1 by rfl, pow_add, pow_mul]
      norm_num
    have hlog_ratio : Real.log ((hi : ℝ) / lo) / Real.log 2 ≤ (299 : ℝ) / 250 :=
      log_div_le_of_pow_lt (p := 229) (q := 100) (a := 299) (b := 250)
        hlo_pos hhi_pos (by norm_num) (by norm_num) (by norm_num) hratio hpow229
    have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo_pos
    have hcarry_R : (r : ℝ) / (3 * Real.log 2 * lo) ≤ 1 / 250 := by
      have hnum : (r : ℝ) * 250 ≤ 2 * (lo : ℝ) := by
        have : (125 : ℝ) * r ≤ lo := by exact_mod_cast hcarry_nat
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hloR, three_mul_log2_gt_two]
    linarith
  have hvmin := allBelow_le_get (by norm_num) certB_min
  have hpack := cycle_length_le_of_strip hw ha hd hden hprim certB_ok hvmin hlo_pos hband hr_gt hW
  have hpack' : 100 ^ r * w.length ≤ 3 * (r + 1) * 119 ^ r :=
    pack_simplify (by norm_num) hpack certB_ends
  refine ⟨r, h3r_le, ?_⟩
  simpa using strip_power_elim (t := 1) (by norm_num) hpack' (by norm_num)

/-- **Flagship Theorem 3 (Unconditional Legendre-Regime Power Bound at `xMax / xMin ≤ 3.4`):**
With ZERO external hypotheses (no Rhin, no Wu–Wang, no Barina, no coprimality), every
primitive positive integral cycle word `w` with `10 * xMax ≤ 34 * xMin` and `500 ≤ xMin`
satisfies `w.length ^ 15 ≤ (2 * (r + 1)) ^ 15 * 3 ^ (7 * r)` with `3 ^ r ≤ 4 * xMin`,
forcing `0 < w.sum / w.length - log₂ 3 < 1 / (2 * w.length^2)` (Legendre's continued-fraction
convergent threshold!) for all sufficiently large `w.length`. -/
theorem diophantine_power_bound_340
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo hi : ℕ} (hlo : 500 ≤ lo) (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hratio : 10 * hi ≤ 34 * lo) :
    ∃ r : ℕ, 3 ^ r ≤ 4 * lo ∧ w.length ^ 15 ≤ (2 * (r + 1)) ^ 15 * 3 ^ (7 * r) := by
  have hlo_pos : 0 < lo := by omega
  have hhi_pos : 0 < hi := by have := (hband 0).1; have := (hband 0).2; omega
  obtain ⟨r, hr_gt, hr_min⟩ := exists_min_three_pow (hi - lo)
  have h3_le : 3 ^ (r - 1) ≤ 2 * lo := by
    by_cases hr0 : r = 0
    · subst hr0; omega
    · have h1 := hr_min (by omega); omega
  have h3r_le : 3 ^ r ≤ 4 * lo := by
    cases r with
    | zero => omega
    | succ m =>
      have h1 := hr_min (Nat.succ_pos m)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h1
      omega
  have hcarry_nat : 40 * r ≤ lo := by
    by_cases hr : r ≤ 12
    · omega
    · have h13 : 13 ≤ r := by omega
      have hpow : ∀ n, 13 ≤ n → 80 * n ≤ 3 ^ (n - 1) := by
        intro n hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => norm_num
        | succ d ih =>
          rw [show 13 + (d + 1) - 1 = (13 + d - 1) + 1 by omega, pow_succ]; omega
      have := le_trans (hpow r h13) h3_le; omega
  have hW : Real.log ((hi : ℝ) / lo) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * lo) ≤
      (9 : ℝ) / 5 := by
    have hlog_ratio : Real.log ((hi : ℝ) / lo) / Real.log 2 ≤ (177 : ℝ) / 100 :=
      log_div_le_of_pow_lt (p := 17) (q := 5) (a := 177) (b := 100)
        hlo_pos hhi_pos (by norm_num) (by norm_num) (by norm_num)
        (by omega) (by norm_num)
    have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo_pos
    have hcarry_R : (r : ℝ) / (3 * Real.log 2 * lo) ≤ 3 / 100 := by
      have hnum : (r : ℝ) * 100 ≤ 6 * (lo : ℝ) := by
        have : (40 : ℝ) * r ≤ lo := by exact_mod_cast hcarry_nat
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hloR, three_mul_log2_gt_two]
    linarith
  have hvmin := allBelow_le_get (by norm_num) certC_min
  have hpack := cycle_length_le_of_strip hw ha hd hden hprim certC_ok hvmin hlo_pos hband hr_gt hW
  have hpack' : 125 ^ r * w.length ≤ 2 * (r + 1) * 208 ^ r :=
    pack_simplify (by norm_num) hpack certC_ends
  exact ⟨r, h3r_le, strip_power_elim (by norm_num) hpack' (by norm_num)⟩

/-- **Unconditional Legendre Convergent Corollary:**
If `10 * xMax ≤ 34 * xMin`, `500 ≤ xMin`, and `w.length ≥ 10 ^ 55`, then
`0 < w.sum / w.length - log₂ 3 < 1 / (2 * w.length ^ 2)` — zero external hypotheses! -/
theorem legendre_threshold_ratio_340
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo hi : ℕ} (hlo : 500 ≤ lo) (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hratio : 10 * hi ≤ 34 * lo) (hlarge : 10 ^ 55 ≤ w.length) :
    0 < (w.sum : ℝ) / (w.length : ℝ) - log2_3 ∧
      (w.sum : ℝ) / (w.length : ℝ) - log2_3 < 1 / (2 * (w.length : ℝ) ^ 2) := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hkR : (0 : ℝ) < w.length := by exact_mod_cast hkpos
  have hlo_pos : 0 < lo := by omega
  have h3lt2 : (3 : ℝ) ^ w.length < (2 : ℝ) ^ w.sum := by
    have : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum := sub_pos.mp hd
    exact_mod_cast this
  have hΛpos : 0 < (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
    have := Real.log_lt_log (by positivity) h3lt2
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hpos_diff : 0 < (w.sum : ℝ) / (w.length : ℝ) - log2_3 := by
    unfold log2_3
    have : ((w.sum : ℝ) / w.length - Real.log 3 / Real.log 2) * (w.length * Real.log 2) =
        (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
      field_simp [hkR.ne', log2_pos.ne']
    nlinarith [mul_pos hkR log2_pos]
  refine ⟨hpos_diff, ?_⟩
  obtain ⟨r, h3r_le, hpow15⟩ := diophantine_power_bound_340 hw ha hd hden hprim hlo hband hratio
  -- Show 2 * w.length ^ 2 < 3 * lo * Real.log 2, i.e., 4 * w.length ^ 2 < 3 * lo
  -- Sufficient: (4 * k^2)^7 < (3 * lo)^7, since 3^(7*r) ≤ (4*lo)^7 => k^15 ≤ (2*(r+1))^15 * (4*lo)^7!
  --Wait: let's prove 4 * w.length^2 < 3 * lo directly!
  have hlo_big : 4 * w.length ^ 2 < 3 * lo := by
    by_contra hle
    push Not at hle
    -- Then 4 * lo ≤ 6 * w.length^2, so 3^r ≤ 6 * k^2, hence k^15 ≤ (2*(r+1))^15 * (6 * k^2)^7 = (2*(r+1))^15 * 6^7 * k^14
    -- Cancel k^14 => k ≤ 6^7 * (2*(r+1))^15, AND 3^r ≤ 6 * k^2 ≤ 6 * (6^7 * (2*(r+1))^15)^2 = 6^15 * (2*(r+1))^30!
    have h4lo : 4 * lo ≤ 6 * w.length ^ 2 := by omega
    have h3r_k : 3 ^ r ≤ 6 * w.length ^ 2 := le_trans h3r_le h4lo
    have h1 : w.length ^ 15 ≤ (2 * (r + 1)) ^ 15 * (6 * w.length ^ 2) ^ 7 := by
      calc w.length ^ 15 ≤ (2 * (r + 1)) ^ 15 * 3 ^ (7 * r) := hpow15
        _ = (2 * (r + 1)) ^ 15 * (3 ^ r) ^ 7 := by rw [← pow_mul, mul_comm 7 r]
        _ ≤ (2 * (r + 1)) ^ 15 * (6 * w.length ^ 2) ^ 7 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3r_k 7)
    have hk_le : w.length ≤ 6 ^ 7 * (2 * (r + 1)) ^ 15 := by
      have h2 : w.length ^ 14 * w.length ≤ w.length ^ 14 * (6 ^ 7 * (2 * (r + 1)) ^ 15) := by
        calc w.length ^ 14 * w.length = w.length ^ 15 := by ring
          _ ≤ (2 * (r + 1)) ^ 15 * (6 * w.length ^ 2) ^ 7 := h1
          _ = w.length ^ 14 * (6 ^ 7 * (2 * (r + 1)) ^ 15) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)
    have h3r_r : 3 ^ r ≤ 6 ^ 15 * (2 * (r + 1)) ^ 30 := by
      calc 3 ^ r ≤ 6 * w.length ^ 2 := h3r_k
        _ ≤ 6 * (6 ^ 7 * (2 * (r + 1)) ^ 15) ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hk_le 2)
        _ = 6 ^ 15 * (2 * (r + 1)) ^ 30 := by ring
    -- Prove r ≤ 250 by induction for r ≥ 251: 6^15 * (2*(r+1))^30 < 3^r
    have hr_le : r ≤ 250 := by
      by_contra hgt
      have h251 : 251 ≤ r := by omega
      have hbeat : ∀ n, 251 ≤ n → 6 ^ 15 * (2 * (n + 1)) ^ 30 < 3 ^ n := by
        intro n hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => norm_num
        | succ d ih =>
          have hst : (251 + d + 2) ^ 30 ≤ 3 * (251 + d + 1) ^ 30 := by
            have h1' : (251 + d + 2) * 252 ≤ (251 + d + 1) * 253 := by omega
            have hp := Nat.pow_le_pow_left h1' 30
            rw [mul_pow, mul_pow] at hp
            have hrat : 253 ^ 30 ≤ 3 * 252 ^ 30 := by norm_num
            have h2' : (251 + d + 2) ^ 30 * 252 ^ 30 ≤ 3 * (251 + d + 1) ^ 30 * 252 ^ 30 := by
              calc (251 + d + 2) ^ 30 * 252 ^ 30 ≤ (251 + d + 1) ^ 30 * 253 ^ 30 := hp
                _ ≤ (251 + d + 1) ^ 30 * (3 * 252 ^ 30) := Nat.mul_le_mul_left _ hrat
                _ = 3 * (251 + d + 1) ^ 30 * 252 ^ 30 := by ring
            exact Nat.le_of_mul_le_mul_right h2' (by positivity)
          calc 6 ^ 15 * (2 * (251 + (d + 1) + 1)) ^ 30
              = 6 ^ 15 * 2 ^ 30 * (251 + d + 2) ^ 30 := by ring
            _ ≤ 6 ^ 15 * 2 ^ 30 * (3 * (251 + d + 1) ^ 30) := Nat.mul_le_mul_left _ hst
            _ = 3 * (6 ^ 15 * (2 * (251 + d + 1)) ^ 30) := by ring
            _ < 3 * 3 ^ (251 + d) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
            _ = 3 ^ (251 + (d + 1)) := by rw [show 251 + (d + 1) = (251 + d) + 1 by omega, pow_succ, mul_comm]
      exact not_lt_of_ge h3r_r (hbeat r h251)
    have hk_ub : w.length < 10 ^ 55 := by
      calc w.length ≤ 6 ^ 7 * (2 * (r + 1)) ^ 15 := hk_le
        _ ≤ 6 ^ 7 * (2 * (250 + 1)) ^ 15 := by gcongr
        _ < 10 ^ 55 := by norm_num
    omega
  -- Now conclude from cycle_log_gap_le!
  have hgap := cycle_log_gap_le hw hd hden hlo_pos (fun i => (hband i).1)
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo_pos
  have hdiff_le : (w.sum : ℝ) / (w.length : ℝ) - log2_3 ≤ 1 / (3 * (lo : ℝ) * Real.log 2) := by
    unfold log2_3
    have hmul : ((w.sum : ℝ) / w.length - Real.log 3 / Real.log 2) * (w.length * Real.log 2) =
        (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
      field_simp [hkR.ne', log2_pos.ne']
    have h1 : ((w.sum : ℝ) / w.length - Real.log 3 / Real.log 2) * (w.length * Real.log 2) ≤
        (w.length : ℝ) / (3 * (lo : ℝ)) := by linarith
    have h2 : (w.sum : ℝ) / w.length - Real.log 3 / Real.log 2 ≤
        ((w.length : ℝ) / (3 * (lo : ℝ))) / (w.length * Real.log 2) :=
      (le_div_iff₀ (mul_pos hkR log2_pos)).mpr h1
    have h3 : ((w.length : ℝ) / (3 * (lo : ℝ))) / (w.length * Real.log 2) =
        1 / (3 * (lo : ℝ) * Real.log 2) := by field_simp [hkR.ne', hloR.ne', log2_pos.ne']
    linarith
  have hdenom : 2 * (w.length : ℝ) ^ 2 < 3 * (lo : ℝ) * Real.log 2 := by
    have h4 : 4 * (w.length : ℝ) ^ 2 < 3 * (lo : ℝ) := by exact_mod_cast hlo_big
    nlinarith [three_mul_log2_gt_two, hloR]
  exact lt_of_le_of_lt hdiff_le (one_div_lt_one_div_of_lt (by positivity) hdenom)

#print axioms log2_3_gt
#print axioms log2_3_lt
#print axioms pointWalk_weighted_sum_le
#print axioms stripWord_card_le
#print axioms segWord_inj_on_band
#print axioms cycle_band_occupation_le
#print axioms cycle_length_le_of_strip
#print axioms exists_exponential_strip_words_21_20
#print axioms no_cycle_ratio_206_of_rhin
#print axioms diophantine_power_bound_229
#print axioms diophantine_power_bound_340
#print axioms legendre_threshold_ratio_340

end CollatzConjecture.StripPackingCycle
