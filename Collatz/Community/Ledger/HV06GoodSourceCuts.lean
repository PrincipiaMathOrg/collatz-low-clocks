import Collatz.Community.Ledger.AdaptiveRestartParity
import Collatz.Community.Ledger.ForwardEditObstruction

/-!
# HV06: actual good sources, coefficient cuts and uniform affine budgets

Supporting result for the EXISTING HV06/Last Exit parent m-4d5251f32f34,
in the early-cut lane explicitly coordinated with the parent holder.
No new route, native task or full-HV06 conclusion is introduced.

The already counted good-restart event yields actual nearby slope records,
a global .49/.51 parity band, the first population-coefficient cut, and a
post-cut buffer. Actual positive complete words have a bounded crossing gap
and a pre-cut prefix above both roots 13 and 53. Actual affine slopes and
offsets have uniform bounds on every covered subinterval.

A SINGLE exceptional set on original physical source labels removes both
bad dyadic cores and small cores. Its mass under any nonnegative pairing
with both marginals capped by 1/N is at most 2*Phi(l)+4*2^(-l), tending to
zero uniformly under the stated numeric budgets. All initial dyadic lifts
are covered by Nat.log2 N without a supplied exponent bound.

The global witness-union counting, actual alignment/model assembly and the
full capacity limit remain separate obligations. No Subspace Theorem or
desired typicality statement is an axiom or premise of these theorems.
-/

set_option maxHeartbeats 2000000

/-! Component: ParityGluing -/

/-! # Gluing short parity windows into global bounds

A full window of length `Q` absorbs its boundary error `B ≤ Q` into one
additional point of the rate. Strong induction leaves a single boundary
error for the final short window. No global estimate is a hypothesis.
-/

namespace CollatzConjecture.HV06GoodCut

/-- The local rates `99/200` and `101/200` on all windows of length at most
`Q` give global rates `98/200` and `102/200`, with just one boundary error. -/
theorem global_parity_bounds
    (J : ℕ → ℝ) (T Q : ℕ) (B : ℝ) (hQ : 0 < Q)
    (hB : 0 ≤ B ∧ B ≤ (Q : ℝ))
    (hlocal : ∀ a b : ℕ, a ≤ b → b ≤ T → b - a ≤ Q →
      99 * ((b : ℝ) - (a : ℝ)) - B ≤ 200 * (J b - J a) ∧
      200 * (J b - J a) ≤ 101 * ((b : ℝ) - (a : ℝ)) + B) :
    ∀ a b : ℕ, a ≤ b → b ≤ T →
      98 * ((b : ℝ) - (a : ℝ)) - B ≤ 200 * (J b - J a) ∧
      200 * (J b - J a) ≤ 102 * ((b : ℝ) - (a : ℝ)) + B := by
  have hglobal : ∀ d : ℕ, ∀ a b : ℕ, a ≤ b → b ≤ T → b - a = d →
      98 * ((b : ℝ) - (a : ℝ)) - B ≤ 200 * (J b - J a) ∧
      200 * (J b - J a) ≤ 102 * ((b : ℝ) - (a : ℝ)) + B := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab hb hd
      by_cases hdQ : d ≤ Q
      · have hshort : b - a ≤ Q := hd.trans_le hdQ
        have hh := hlocal a b hab hb hshort
        have hspan : 0 ≤ (b : ℝ) - (a : ℝ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr hab)
        constructor
        · linarith only [hh.1, hspan]
        · linarith only [hh.2, hspan]
      · let c : ℕ := a + Q
        have hac : a ≤ c := by dsimp [c]; omega
        have hcb : c ≤ b := by dsimp [c]; omega
        have hacQ : c - a ≤ Q := by dsimp [c]; omega
        have hfirst := hlocal a c hac (hcb.trans hb) hacQ
        have hlen : b - c < d := by dsimp [c]; omega
        have hrest := ih (b - c) hlen c b hcb hb rfl
        have hchunk : (c : ℝ) - (a : ℝ) = (Q : ℝ) := by
          dsimp [c]
          push_cast
          ring
        constructor
        · linarith only [hfirst.1, hrest.1, hchunk, hB.2]
        · linarith only [hfirst.2, hrest.2, hchunk, hB.2]
  intro a b hab hb
  exact hglobal (b - a) a b hab hb rfl

/-- The same global estimate after dividing by `200`. -/
theorem global_parity_bounds_divided
    (J : ℕ → ℝ) (T Q : ℕ) (B : ℝ) (hQ : 0 < Q)
    (hB : 0 ≤ B ∧ B ≤ (Q : ℝ))
    (hlocal : ∀ a b : ℕ, a ≤ b → b ≤ T → b - a ≤ Q →
      99 * ((b : ℝ) - (a : ℝ)) - B ≤ 200 * (J b - J a) ∧
      200 * (J b - J a) ≤ 101 * ((b : ℝ) - (a : ℝ)) + B) :
    ∀ a b : ℕ, a ≤ b → b ≤ T →
      (49 / 100 : ℝ) * ((b : ℝ) - (a : ℝ)) - B / 200 ≤ J b - J a ∧
      J b - J a ≤ (51 / 100 : ℝ) * ((b : ℝ) - (a : ℝ)) + B / 200 := by
  intro a b hab hb
  have hh := global_parity_bounds J T Q B hQ hB hlocal a b hab hb
  constructor
  · linarith only [hh.1]
  · linarith only [hh.2]

/-- A version with casts of natural interval lengths, for discrete clocks. -/
theorem global_parity_bounds_nat_diff
    (J : ℕ → ℝ) (T Q : ℕ) (B : ℝ) (hQ : 0 < Q)
    (hB : 0 ≤ B ∧ B ≤ (Q : ℝ))
    (hlocal : ∀ a b : ℕ, a ≤ b → b ≤ T → b - a ≤ Q →
      99 * ((b - a : ℕ) : ℝ) - B ≤ 200 * (J b - J a) ∧
      200 * (J b - J a) ≤ 101 * ((b - a : ℕ) : ℝ) + B) :
    ∀ a b : ℕ, a ≤ b → b ≤ T →
      98 * ((b - a : ℕ) : ℝ) - B ≤ 200 * (J b - J a) ∧
      200 * (J b - J a) ≤ 102 * ((b - a : ℕ) : ℝ) + B := by
  have hreal : ∀ a b : ℕ, a ≤ b → b ≤ T → b - a ≤ Q →
      99 * ((b : ℝ) - (a : ℝ)) - B ≤ 200 * (J b - J a) ∧
      200 * (J b - J a) ≤ 101 * ((b : ℝ) - (a : ℝ)) + B := by
    intro a b hab hb hshort
    simpa only [Nat.cast_sub hab] using hlocal a b hab hb hshort
  intro a b hab hb
  simpa only [Nat.cast_sub hab] using
    global_parity_bounds J T Q B hQ hB hreal a b hab hb

end CollatzConjecture.HV06GoodCut

/-! Component: RecordWindows -/

namespace CollatzConjecture.HV06GoodCut

open Function Finset

def rawSlope (n t : ℕ) : ℚ := HV06Restart.slope (AdaptiveRestart.trace t n)

theorem rawSlope_pos (n t : ℕ) : 0 < rawSlope n t :=
  HV06Restart.slope_pos _

theorem rawSlope_succ (n t : ℕ) :
    rawSlope n (t + 1) = HV06Restart.factor (AdaptiveRestart.orbitBit n) *
      rawSlope (shortcutStep n) t := rfl

theorem factor_pos (b : Bool) : 0 < HV06Restart.factor b := by
  cases b <;> norm_num [HV06Restart.factor]

theorem record_iff_prefix_min (n t : ℕ) :
    AdaptiveRestart.Record t n ↔ ∀ s ≤ t, rawSlope n t ≤ rawSlope n s := by
  induction t generalizing n with
  | zero => simp [AdaptiveRestart.Record, AdaptiveRestart.trace, rawSlope, HV06Restart.record]
  | succ t ih =>
    have hfactor := factor_pos (AdaptiveRestart.orbitBit n)
    change (rawSlope n (t + 1) ≤ 1 ∧ AdaptiveRestart.Record t (shortcutStep n)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨hfirst, hrest⟩ s hs
      cases s with
      | zero => simpa [rawSlope, AdaptiveRestart.trace, HV06Restart.slope] using hfirst
      | succ s =>
        rw [rawSlope_succ, rawSlope_succ]
        exact mul_le_mul_of_nonneg_left (hrest s (by omega)) hfactor.le
    · intro h
      refine ⟨?_, ?_⟩
      · simpa [rawSlope, AdaptiveRestart.trace, HV06Restart.slope] using h 0 (by omega)
      · intro s hs
        have hh := h (s + 1) (by omega)
        rw [rawSlope_succ, rawSlope_succ] at hh
        exact le_of_mul_le_mul_left hh hfactor

theorem rawSlope_add (n s t : ℕ) :
    rawSlope n (s + t) = rawSlope n s * rawSlope (shortcutStep^[s] n) t := by
  induction s generalizing n with
  | zero => simp [rawSlope, AdaptiveRestart.trace, HV06Restart.slope]
  | succ s ih =>
    rw [Nat.succ_add, rawSlope_succ, rawSlope_succ, iterate_succ_apply, ih]
    ring

theorem oddCount_add (n s t : ℕ) :
    shortcutOddCount (s + t) n = shortcutOddCount s n +
      shortcutOddCount t (shortcutStep^[s] n) := by
  induction s generalizing n with
  | zero => simp [shortcutOddCount]
  | succ s ih =>
    rw [Nat.succ_add, shortcutOddCount, shortcutOddCount, iterate_succ_apply, ih]
    omega

theorem rawSlope_eq (n t : ℕ) :
    rawSlope n t = (3 : ℚ) ^ shortcutOddCount t n / 2 ^ t :=
  AdaptiveRestart.trace_slope t n

theorem local_contracts {d j B : ℕ} (hd : B < d)
    (hj : 200 * j < 101 * d + B) :
    (3 : ℚ) ^ j / 2 ^ d < 1 := by
  have hexp : 8 * j < 5 * d := by omega
  have hp : ((3 : ℕ) ^ j) ^ 5 < ((2 : ℕ) ^ d) ^ 5 := by
    calc
      _ = ((3 : ℕ) ^ 5) ^ j := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ ((2 : ℕ) ^ 8) ^ j := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 : ℕ) ^ (8 * j) := (pow_mul _ _ _).symm
      _ < (2 : ℕ) ^ (5 * d) := Nat.pow_lt_pow_right (by decide) hexp
      _ = ((2 : ℕ) ^ d) ^ 5 := by rw [← pow_mul]; congr 1; omega
  have hb : (3 : ℕ) ^ j < (2 : ℕ) ^ d :=
    (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp hp
  apply (div_lt_one (by positivity : (0 : ℚ) < 2 ^ d)).mpr
  exact_mod_cast hb

theorem rawSlope_cast (n t : ℕ) :
    (rawSlope n t : ℝ) = AdaptiveRestart.scale t (shortcutOddCount t n) := by
  rw [rawSlope_eq]
  unfold AdaptiveRestart.scale
  push_cast
  rfl

theorem good_record_window {N T H B n r K : ℕ}
    (hn : n ≤ N) (hgood : n ∉ AdaptiveRestartParity.badSources N T H B)
    (hKT : K ≤ T) (hrK : r < K) (hr : AdaptiveRestart.Record r n)
    (hres : (2 : ℝ) ^ H + T + 1 ≤ (rawSlope n r : ℝ) * N) :
    ¬ AdaptiveRestartParity.BadDeviation H B (shortcutStep^[r] n) := by
  intro hbad
  apply hgood
  apply (AdaptiveRestartParity.bad_sources_mem N T H B n).mpr
  refine ⟨hn, r, by omega, hr, ?_, hbad⟩
  rw [← rawSlope_cast]
  have hrR : (r : ℝ) ≤ T := by exact_mod_cast (show r ≤ T by omega)
  linarith

/-- Before a resolved cutoff, every clock has a prefix-minimum slope time
at most `B` clocks earlier. The restart is derived, not supplied. -/
theorem nearby_record {N T H B n K k : ℕ}
    (hn : n ≤ N) (hgood : n ∉ AdaptiveRestartParity.badSources N T H B)
    (hKT : K ≤ T) (hBH : B < H) (hk : k < K)
    (hres : ∀ r < K, (2 : ℝ) ^ H + T + 1 ≤ (rawSlope n r : ℝ) * N) :
    ∃ r, r ≤ k ∧ k - r ≤ B ∧ AdaptiveRestart.Record r n := by
  classical
  obtain ⟨r, hr, hmin⟩ := (range (k + 1)).exists_min_image (rawSlope n)
    (by simp : (range (k + 1)).Nonempty)
  have hrk : r ≤ k := by have := mem_range.mp hr; omega
  have hrecord : AdaptiveRestart.Record r n := (record_iff_prefix_min n r).mpr
    (fun s hs => hmin s (mem_range.mpr (by omega)))
  refine ⟨r, hrk, ?_, hrecord⟩
  by_contra hfar
  let d := min H (k - r)
  have hdB : B < d := by dsimp [d]; omega
  have hdH : d ≤ H := Nat.min_le_left _ _
  have hrd : r + d ≤ k := by dsimp [d]; omega
  have hbad := good_record_window hn hgood hKT (show r < K by omega) hrecord
    (hres r (by omega))
  have hupper : 200 * shortcutOddCount d (shortcutStep^[r] n) < 101 * d + B := by
    by_contra hu
    apply hbad
    refine ⟨0, d, by omega, Or.inl ?_⟩
    simpa using (show 101 * d + B ≤ 200 * shortcutOddCount d (shortcutStep^[r] n) by omega)
  have hcontract := local_contracts hdB hupper
  rw [← rawSlope_eq] at hcontract
  have hslt : rawSlope n (r + d) < rawSlope n r := by
    rw [rawSlope_add]
    nlinarith [rawSlope_pos n r]
  have hminimum := hmin (r + d) (mem_range.mpr (by omega))
  exact (not_lt_of_ge hminimum) hslt

/-- Every short window through the post-cut buffer lies in a resolved
restart test. This supplies the complete-gap crossing buffer. -/
theorem local_band_through_buffer {N T H B n K a b : ℕ}
    (hn : n ≤ N) (hgood : n ∉ AdaptiveRestartParity.badSources N T H B)
    (hK : 0 < K) (hKT : K ≤ T) (hH : 2 * B + 2 ≤ H)
    (hres : ∀ r < K, (2 : ℝ) ^ H + T + 1 ≤ (rawSlope n r : ℝ) * N)
    (hab : a ≤ b) (hb : b ≤ K + (H - B - 1)) (hshort : b - a ≤ H - B - 1) :
    99 * ((b : ℝ) - a) - B ≤
        200 * ((shortcutOddCount b n : ℝ) - shortcutOddCount a n) ∧
    200 * ((shortcutOddCount b n : ℝ) - shortcutOddCount a n) ≤
        101 * ((b : ℝ) - a) + B := by
  have hcover : ∃ r, r ≤ a ∧ r < K ∧ AdaptiveRestart.Record r n ∧ b - r ≤ H := by
    by_cases haK : a < K
    · obtain ⟨r, hra, hdist, hrec⟩ := nearby_record hn hgood hKT (by omega) haK hres
      exact ⟨r, hra, by omega, hrec, by omega⟩
    · obtain ⟨r, hrk, hdist, hrec⟩ := nearby_record hn hgood hKT (by omega)
        (show K - 1 < K by omega) hres
      exact ⟨r, by omega, by omega, hrec, by omega⟩
  obtain ⟨r, hra, hrK, hrec, hbr⟩ := hcover
  have hbad := good_record_window hn hgood hKT hrK hrec (hres r hrK)
  have hiter : shortcutStep^[a - r] (shortcutStep^[r] n) = shortcutStep^[a] n := by
    rw [← iterate_add_apply]
    congr 1
    omega
  have hboth : ¬ (101 * (b - a) + B ≤
      200 * shortcutOddCount (b - a) (shortcutStep^[a] n) ∨
      200 * shortcutOddCount (b - a) (shortcutStep^[a] n) + B ≤ 99 * (b - a)) := by
    intro hh
    apply hbad
    refine ⟨a - r, b - a, by omega, ?_⟩
    rw [hiter]
    exact hh
  have hu : 200 * shortcutOddCount (b - a) (shortcutStep^[a] n) ≤ 101 * (b - a) + B := by omega
  have hl : 99 * (b - a) ≤ 200 * shortcutOddCount (b - a) (shortcutStep^[a] n) + B := by omega
  have hj := oddCount_add n a (b - a)
  rw [Nat.add_sub_of_le hab] at hj
  have hjR := congrArg (fun z : ℕ => (z : ℝ)) hj
  push_cast at hjR
  have huR : 200 * (shortcutOddCount (b - a) (shortcutStep^[a] n) : ℝ) ≤
      101 * ((b - a : ℕ) : ℝ) + B := by exact_mod_cast hu
  have hlR : 99 * ((b - a : ℕ) : ℝ) ≤
      200 * (shortcutOddCount (b - a) (shortcutStep^[a] n) : ℝ) + B := by exact_mod_cast hl
  rw [Nat.cast_sub hab] at huR hlR
  constructor <;> linarith

end CollatzConjecture.HV06GoodCut

/-! Component: StoppedGoodCut -/

namespace CollatzConjecture.HV06GoodCut

open Function Finset

def GlobalBand (n Z : ℕ) (D : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ Z →
    (49 / 100 : ℝ) * ((b : ℝ) - a) - D ≤
        (shortcutOddCount b n : ℝ) - shortcutOddCount a n ∧
    (shortcutOddCount b n : ℝ) - shortcutOddCount a n ≤
        (51 / 100 : ℝ) * ((b : ℝ) - a) + D

/-- The global all-interval band is a consequence of the counted good
restart event. It holds through a buffer after the last resolved prefix. -/
theorem global_band_of_good_prefix {N T H B n K : ℕ}
    (hn : n ≤ N) (hgood : n ∉ AdaptiveRestartParity.badSources N T H B)
    (hK : 0 < K) (hKT : K ≤ T) (hH : 2 * B + 2 ≤ H)
    (hres : ∀ r < K, (2 : ℝ) ^ H + T + 1 ≤ (rawSlope n r : ℝ) * N) :
    GlobalBand n (K + (H - B - 1)) ((B : ℝ) / 200) := by
  apply global_parity_bounds_divided (fun t => (shortcutOddCount t n : ℝ))
    (K + (H - B - 1)) (H - B - 1) B (by omega)
  · constructor
    · positivity
    · exact_mod_cast (show B ≤ H - B - 1 by omega)
  · intro a b hab hb hshort
    exact local_band_through_buffer hn hgood hK hKT hH hres hab hb hshort

theorem ternary_dyadic_compare {j L t : ℕ} (h : 8 * j + 5 * L < 5 * t) :
    (3 : ℕ) ^ j * 2 ^ L < 2 ^ t := by
  have hp : ((3 : ℕ) ^ j * 2 ^ L) ^ 5 < ((2 : ℕ) ^ t) ^ 5 := by
    calc
      _ = ((3 : ℕ) ^ 5) ^ j * 2 ^ (5 * L) := by
        simp only [mul_pow, ← pow_mul, Nat.mul_comm]
      _ ≤ ((2 : ℕ) ^ 8) ^ j * 2 ^ (5 * L) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = (2 : ℕ) ^ (8 * j + 5 * L) := by simp only [← pow_mul, pow_add]
      _ < (2 : ℕ) ^ (5 * t) := Nat.pow_lt_pow_right (by decide) h
      _ = ((2 : ℕ) ^ t) ^ 5 := by rw [← pow_mul]; congr 1; omega
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp hp

theorem horizon_scale_lt_one {n N L B T : ℕ}
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hcount : 200 * shortcutOddCount T n ≤ 102 * T + B) :
    (rawSlope n T : ℝ) * N < 1 := by
  have hexp : 8 * shortcutOddCount T n + 5 * L < 5 * T := by omega
  have hpow := ternary_dyadic_compare hexp
  have hpowN : (3 : ℕ) ^ shortcutOddCount T n * N < 2 ^ T :=
    (Nat.mul_le_mul_left _ hN).trans_lt hpow
  rw [rawSlope_eq]
  push_cast
  rw [div_mul_eq_mul_div, div_lt_one (by positivity : (0 : ℝ) < 2 ^ T)]
  exact_mod_cast hpowN

theorem rawSlope_next_lower (n t : ℕ) : rawSlope n t / 2 ≤ rawSlope n (t + 1) := by
  rw [rawSlope_add]
  have hsmall : (1 / 2 : ℚ) ≤ rawSlope (shortcutStep^[t] n) 1 := by
    unfold rawSlope
    simp only [AdaptiveRestart.trace, HV06Restart.slope, mul_one]
    cases AdaptiveRestart.orbitBit (shortcutStep^[t] n) <;> norm_num [HV06Restart.factor]
  nlinarith [rawSlope_pos n t]

/-- The actual first coefficient crossing exists by the stated horizon,
has at most a factor-two overshoot, and carries a derived global parity
band through a positive post-cut buffer. -/
theorem exists_good_cut {N T H B n L : ℕ} {S : ℝ}
    (hn : n ≤ N) (hgood : n ∉ AdaptiveRestartParity.badSources N T H B)
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hH : 2 * B + 2 ≤ H) (hS1 : 1 ≤ S) (hSN : S ≤ N)
    (hS : (2 : ℝ) ^ H + T + 1 ≤ S) :
    ∃ K : ℕ, 0 < K ∧ K ≤ T ∧
      S / 2 ≤ (rawSlope n K : ℝ) * N ∧ (rawSlope n K : ℝ) * N < S ∧
      (∀ t < K, S ≤ (rawSlope n t : ℝ) * N) ∧
      GlobalBand n (K + (H - B - 1)) ((B : ℝ) / 200) := by
  classical
  have hex : ∃ t : ℕ, t ≤ T ∧ (rawSlope n t : ℝ) * N < S := by
    by_contra hnone
    have hall : ∀ t ≤ T, S ≤ (rawSlope n t : ℝ) * N := by
      intro t ht
      exact le_of_not_gt (fun hlt => hnone ⟨t, ht, hlt⟩)
    have hband := global_band_of_good_prefix hn hgood (K := T) (by omega) le_rfl hH
      (fun r hr => hS.trans (hall r (by omega)))
    have hc := hband 0 T (by omega) (by omega)
    simp only [shortcutOddCount, Nat.cast_zero, sub_zero] at hc
    have hcountR : (200 : ℝ) * shortcutOddCount T n ≤ 102 * T + B := by linarith [hc.2]
    have hcount : 200 * shortcutOddCount T n ≤ 102 * T + B := by exact_mod_cast hcountR
    have hlt := horizon_scale_lt_one hN hT hcount
    have hge := hall T le_rfl
    linarith
  let K := Nat.find hex
  have hdata : K ≤ T ∧ (rawSlope n K : ℝ) * N < S := Nat.find_spec hex
  have hprefix : ∀ t < K, S ≤ (rawSlope n t : ℝ) * N := by
    intro t ht
    apply le_of_not_gt
    intro hlt
    exact Nat.find_min hex ht ⟨by omega, hlt⟩
  have hK : 0 < K := by
    by_contra hzero
    have hz : K = 0 := by omega
    have hh := hdata.2
    simp only [hz, rawSlope, AdaptiveRestart.trace, HV06Restart.slope, Rat.cast_one, one_mul] at hh
    linarith
  have hlower : S / 2 ≤ (rawSlope n K : ℝ) * N := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    have hp := hprefix k (by omega)
    have hs := rawSlope_next_lower n k
    have hsR : (rawSlope n k : ℝ) / 2 ≤ (rawSlope n (k + 1) : ℝ) := by exact_mod_cast hs
    have hmult := mul_le_mul_of_nonneg_right hsR (show 0 ≤ (N : ℝ) by positivity)
    rw [hk]
    nlinarith
  refine ⟨K, hK, hdata.1, hlower, hdata.2, hprefix, ?_⟩
  exact global_band_of_good_prefix hn hgood hK hdata.1 hH
    (fun r hr => hS.trans (hprefix r hr))

end CollatzConjecture.HV06GoodCut

/-! Component: WordOffset -/

/-! # Offset control within a bounded clock distance of an actual record

Concatenation is proved for arbitrary parity words. A record controls the
prefix offset, and the suffix estimates then give a uniform offset bound
at every clock at most `B` steps after that record.
-/

namespace CollatzConjecture.HV06GoodCut

open Function

/-- Actual shortcut parity traces concatenate at every deterministic clock. -/
theorem trace_add (r d n : ℕ) :
    AdaptiveRestart.trace (r + d) n = AdaptiveRestart.trace r n ++
      AdaptiveRestart.trace d (shortcutStep^[r] n) := by
  induction r generalizing n with
  | zero => simp [AdaptiveRestart.trace]
  | succ r ih =>
    simp only [Nat.succ_add, AdaptiveRestart.trace, ih, List.cons_append,
      iterate_succ_apply]

theorem word_slope_append (v w : List Bool) :
    HV06Restart.slope (v ++ w) = HV06Restart.slope v * HV06Restart.slope w := by
  induction v with
  | nil => simp [HV06Restart.slope]
  | cons b v ih =>
    simp only [List.cons_append, HV06Restart.slope, ih]
    ring

/-- Composition in chronological order multiplies the old offset by the
suffix slope, then adds the suffix offset. -/
theorem word_offset_append (v w : List Bool) :
    HV06Restart.offset (v ++ w) =
      HV06Restart.slope w * HV06Restart.offset v + HV06Restart.offset w := by
  induction v with
  | nil => simp [HV06Restart.offset]
  | cons b v ih =>
    simp only [List.cons_append, HV06Restart.offset, word_slope_append, ih]
    ring

theorem word_slope_le_pow_two (w : List Bool) :
    HV06Restart.slope w ≤ (2 : ℚ) ^ w.length := by
  induction w with
  | nil => norm_num [HV06Restart.slope]
  | cons b w ih =>
    have hfactor : HV06Restart.factor b ≤ (2 : ℚ) := by
      cases b <;> norm_num [HV06Restart.factor]
    calc
      HV06Restart.slope (b :: w) ≤ 2 * HV06Restart.slope w :=
        mul_le_mul_of_nonneg_right hfactor (HV06Restart.slope_pos w).le
      _ ≤ 2 * (2 : ℚ) ^ w.length := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℚ) ^ (b :: w).length := by simp [pow_succ]; ring

theorem word_offset_nonneg (w : List Bool) : 0 ≤ HV06Restart.offset w := by
  induction w with
  | nil => simp [HV06Restart.offset]
  | cons b w ih =>
    have hbit : (0 : ℚ) ≤ (if b then 1 / 2 else 0) := by cases b <;> norm_num
    exact add_nonneg (mul_nonneg hbit (HV06Restart.slope_pos w).le) ih

theorem word_offset_le_pow_two_sub_one (w : List Bool) :
    HV06Restart.offset w ≤ (2 : ℚ) ^ w.length - 1 := by
  induction w with
  | nil => norm_num [HV06Restart.offset]
  | cons b w ih =>
    have hbit : (if b then 1 / 2 else 0 : ℚ) ≤ 1 := by cases b <;> norm_num
    have hterm : (if b then 1 / 2 else 0 : ℚ) * HV06Restart.slope w ≤
        (2 : ℚ) ^ w.length := by
      calc
        _ ≤ 1 * HV06Restart.slope w :=
          mul_le_mul_of_nonneg_right hbit (HV06Restart.slope_pos w).le
        _ ≤ _ := by simpa only [one_mul] using word_slope_le_pow_two w
    change (if b then 1 / 2 else 0 : ℚ) * HV06Restart.slope w +
      HV06Restart.offset w ≤ (2 : ℚ) ^ (w.length + 1) - 1
    rw [pow_succ]
    linarith only [hterm, ih]

/-- Near an actual record, no bound on the intervening parity word is
needed beyond its length. The conclusion concerns the full actual trace. -/
theorem offset_near_record_bound {n r d T B : ℕ}
    (hr : AdaptiveRestart.Record r n) (hrT : r ≤ T) (hdB : d ≤ B) :
    HV06Restart.offset (AdaptiveRestart.trace (r + d) n) ≤
      (2 : ℚ) ^ B * ((T : ℚ) + 1) := by
  obtain ⟨hprefix0, hprefix2⟩ := HV06Restart.restart_offset (AdaptiveRestart.trace r n) hr
  rw [AdaptiveRestart.trace_length] at hprefix2
  have hrTQ : (r : ℚ) ≤ T := by exact_mod_cast hrT
  have hprefix : HV06Restart.offset (AdaptiveRestart.trace r n) ≤ (T : ℚ) := by
    linarith only [hprefix0, hprefix2, hrTQ]
  let w := AdaptiveRestart.trace d (shortcutStep^[r] n)
  have hslope : HV06Restart.slope w ≤ (2 : ℚ) ^ d := by
    simpa only [w, AdaptiveRestart.trace_length] using word_slope_le_pow_two w
  have hoffset : HV06Restart.offset w ≤ (2 : ℚ) ^ d - 1 := by
    simpa only [w, AdaptiveRestart.trace_length] using word_offset_le_pow_two_sub_one w
  have hproduct : HV06Restart.slope w * HV06Restart.offset (AdaptiveRestart.trace r n) ≤
      (2 : ℚ) ^ d * (T : ℚ) :=
    mul_le_mul hslope hprefix hprefix0 (by positivity)
  have hpower : (2 : ℚ) ^ d ≤ 2 ^ B :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hdB
  rw [trace_add, word_offset_append]
  change HV06Restart.slope w * HV06Restart.offset (AdaptiveRestart.trace r n) +
    HV06Restart.offset w ≤ _
  calc
    _ ≤ (2 : ℚ) ^ d * (T : ℚ) + ((2 : ℚ) ^ d - 1) := add_le_add hproduct hoffset
    _ = (2 : ℚ) ^ d * ((T : ℚ) + 1) - 1 := by ring
    _ ≤ (2 : ℚ) ^ d * ((T : ℚ) + 1) := sub_le_self _ (by norm_num)
    _ ≤ (2 : ℚ) ^ B * ((T : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right hpower (by positivity)

end CollatzConjecture.HV06GoodCut

/-! Component: PointwiseHeight -/

/-! # Pointwise offset and height control from the derived global band

Every clock in the global band has a nearby actual prefix-slope record.
This remains true in the post-cut buffer and supplies the offset envelope
without any further resolved-restart hypothesis.
-/

namespace CollatzConjecture.HV06GoodCut

open Function Finset

/-- The global upper parity band forces a prefix-minimum record within
`B` clocks of every `t ≤ Z`. -/
theorem nearby_record_of_global_band {n Z B : ℕ}
    (hband : GlobalBand n Z ((B : ℝ) / 200)) {t : ℕ} (ht : t ≤ Z) :
    ∃ r : ℕ, r ≤ t ∧ t - r ≤ B ∧ AdaptiveRestart.Record r n := by
  classical
  obtain ⟨r, hr, hmin⟩ := (range (t + 1)).exists_min_image (rawSlope n)
    (by simp : (range (t + 1)).Nonempty)
  have hrt : r ≤ t := by have := mem_range.mp hr; omega
  have hrecord : AdaptiveRestart.Record r n := (record_iff_prefix_min n r).mpr
    (fun s hs => hmin s (mem_range.mpr (by omega)))
  refine ⟨r, hrt, ?_, hrecord⟩
  by_contra hfar
  let d : ℕ := t - r
  have hdB : B < d := by dsimp [d]; omega
  have hrd : r + d = t := by dsimp [d]; omega
  have hu := (hband r t hrt ht).2
  have hadd := oddCount_add n r d
  rw [hrd] at hadd
  have haddR := congrArg (fun k : ℕ => (k : ℝ)) hadd
  push_cast at haddR
  have hdR : (d : ℝ) = (t : ℝ) - r := by
    dsimp [d]
    rw [Nat.cast_sub hrt]
  have hcountR : 200 * (shortcutOddCount d (shortcutStep^[r] n) : ℝ) ≤
      102 * (d : ℝ) + B := by
    linarith only [hu, haddR, hdR]
  have hcount : 200 * shortcutOddCount d (shortcutStep^[r] n) ≤ 102 * d + B := by
    exact_mod_cast hcountR
  have hexp : 8 * shortcutOddCount d (shortcutStep^[r] n) + 5 * 0 < 5 * d := by omega
  have hpower : (3 : ℕ) ^ shortcutOddCount d (shortcutStep^[r] n) < 2 ^ d := by
    simpa only [Nat.mul_zero, pow_zero, mul_one] using ternary_dyadic_compare hexp
  have hcontract : rawSlope (shortcutStep^[r] n) d < 1 := by
    rw [rawSlope_eq]
    apply (div_lt_one (by positivity : (0 : ℚ) < 2 ^ d)).mpr
    exact_mod_cast hpower
  have hslt : rawSlope n (r + d) < rawSlope n r := by
    rw [rawSlope_add]
    nlinarith only [hcontract, rawSlope_pos n r]
  rw [hrd] at hslt
  exact (not_lt_of_ge (hmin t (mem_range.mpr (by omega)))) hslt

/-- The actual affine offset is uniformly bounded at every clock covered
by the global band, including clocks after the original stopping time. -/
theorem affine_offset_of_global_band {n Z B : ℕ}
    (hband : GlobalBand n Z ((B : ℝ) / 200)) {t : ℕ} (ht : t ≤ Z) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ (2 : ℝ) ^ B * ((Z : ℝ) + 1) ∧
      (shortcutStep^[t] n : ℝ) = (rawSlope n t : ℝ) * (n : ℝ) + e := by
  obtain ⟨r, hrt, hdB, hrecord⟩ := nearby_record_of_global_band hband ht
  have hoff := offset_near_record_bound hrecord (hrt.trans ht) hdB
  rw [Nat.add_sub_of_le hrt] at hoff
  refine ⟨(HV06Restart.offset (AdaptiveRestart.trace t n) : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast word_offset_nonneg (AdaptiveRestart.trace t n)
  · exact_mod_cast hoff
  · have heq := congrArg (fun q : ℚ => (q : ℝ)) (AdaptiveRestart.trace_affine t n)
    push_cast at heq
    simpa only [rawSlope] using heq

/-- An initial source upper bound gives a pointwise actual height upper
bound through the entire covered horizon. -/
theorem height_upper_of_global_band {n N Z B : ℕ}
    (hband : GlobalBand n Z ((B : ℝ) / 200)) (hn : n ≤ N)
    {t : ℕ} (ht : t ≤ Z) :
    (shortcutStep^[t] n : ℝ) ≤ (rawSlope n t : ℝ) * (N : ℝ) +
      (2 : ℝ) ^ B * ((Z : ℝ) + 1) := by
  obtain ⟨e, _, he, heq⟩ := affine_offset_of_global_band hband ht
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hpos : 0 ≤ (rawSlope n t : ℝ) := by exact_mod_cast (rawSlope_pos n t).le
  have hmul := mul_le_mul_of_nonneg_left hnR hpos
  linarith only [he, heq, hmul]

end CollatzConjecture.HV06GoodCut

/-! Component: SubintervalBudget -/

/-! # Uniform affine budgets on all covered subintervals

The global parity band survives every deterministic time shift. Nearby
prefix-minimum records then bound each subinterval's actual slope and offset.
All coefficients are those of the actual shortcut parity trace.
-/

namespace CollatzConjecture.HV06GoodCut

open Function

/-- A global parity band restricts to the actual orbit after any covered
restart. The initial odd-input count cancels from every shifted interval. -/
theorem global_band_shift {n Z s : ℕ} {D : ℝ}
    (hband : GlobalBand n Z D) (hs : s ≤ Z) :
    GlobalBand (shortcutStep^[s] n) (Z - s) D := by
  intro a b hab hb
  have hab' : s + a ≤ s + b := by omega
  have hb' : s + b ≤ Z := by omega
  have hh := hband (s + a) (s + b) hab' hb'
  have haR := congrArg (fun k : ℕ => (k : ℝ)) (oddCount_add n s a)
  have hbR := congrArg (fun k : ℕ => (k : ℝ)) (oddCount_add n s b)
  push_cast at haR hbR hh
  constructor
  · linarith only [hh.1, haR, hbR]
  · linarith only [hh.2, haR, hbR]

/-- Every covered actual prefix has a uniformly bounded slope. A nearby
record supplies the factor at most one; its suffix has length at most `B`. -/
theorem rawSlope_le_pow_two_of_global_band {n Z B : ℕ}
    (hband : GlobalBand n Z ((B : ℝ) / 200)) {t : ℕ} (ht : t ≤ Z) :
    rawSlope n t ≤ (2 : ℚ) ^ B := by
  obtain ⟨r, hrt, hdist, hrecord⟩ := nearby_record_of_global_band hband ht
  have hprefix := (record_iff_prefix_min n r).mp hrecord 0 (Nat.zero_le r)
  change rawSlope n r ≤ 1 at hprefix
  have htail : rawSlope (shortcutStep^[r] n) (t - r) ≤ (2 : ℚ) ^ (t - r) := by
    simpa only [rawSlope, AdaptiveRestart.trace_length] using
      word_slope_le_pow_two (AdaptiveRestart.trace (t - r) (shortcutStep^[r] n))
  have htailB : rawSlope (shortcutStep^[r] n) (t - r) ≤ (2 : ℚ) ^ B :=
    htail.trans (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hdist)
  calc
    rawSlope n t = rawSlope n r * rawSlope (shortcutStep^[r] n) (t - r) := by
      rw [← rawSlope_add, Nat.add_sub_of_le hrt]
    _ ≤ 1 * (2 : ℚ) ^ B :=
      mul_le_mul hprefix htailB (rawSlope_pos _ _).le (by norm_num)
    _ = (2 : ℚ) ^ B := one_mul _

/-- The offset in the actual rational parity-word formula is the offset
controlled by the real affine envelope. -/
theorem trace_offset_le_of_global_band {n Z B : ℕ}
    (hband : GlobalBand n Z ((B : ℝ) / 200)) {t : ℕ} (ht : t ≤ Z) :
    HV06Restart.offset (AdaptiveRestart.trace t n) ≤
      (2 : ℚ) ^ B * ((Z : ℚ) + 1) := by
  obtain ⟨e, _, he, heq⟩ := affine_offset_of_global_band hband ht
  have hactual := congrArg (fun q : ℚ => (q : ℝ)) (AdaptiveRestart.trace_affine t n)
  push_cast at hactual
  change (shortcutStep^[t] n : ℝ) =
    (rawSlope n t : ℝ) * (n : ℝ) +
      (HV06Restart.offset (AdaptiveRestart.trace t n) : ℝ) at hactual
  have hoff : (HV06Restart.offset (AdaptiveRestart.trace t n) : ℝ) ≤
      (2 : ℝ) ^ B * ((Z : ℝ) + 1) := by
    linarith only [he, heq, hactual]
  exact_mod_cast hoff

/-- Every actual subinterval inside the covered horizon has the same
uniform slope/offset budget. The horizon in the final bound is the original
`Z`, so it can be used simultaneously for all common-run subintervals. -/
theorem subinterval_affine_budget {n Z B s d : ℕ}
    (hband : GlobalBand n Z ((B : ℝ) / 200)) (hsd : s + d ≤ Z) :
    HV06Restart.slope (AdaptiveRestart.trace d (shortcutStep^[s] n)) ≤ (2 : ℚ) ^ B ∧
      0 ≤ HV06Restart.offset (AdaptiveRestart.trace d (shortcutStep^[s] n)) ∧
      HV06Restart.offset (AdaptiveRestart.trace d (shortcutStep^[s] n)) ≤
        (2 : ℚ) ^ B * ((Z : ℚ) + 1) := by
  have hs : s ≤ Z := by omega
  have hd : d ≤ Z - s := by omega
  have hshift := global_band_shift hband hs
  refine ⟨rawSlope_le_pow_two_of_global_band hshift hd, word_offset_nonneg _, ?_⟩
  have hoff := trace_offset_le_of_global_band hshift hd
  have hZ : ((Z - s : ℕ) : ℚ) ≤ (Z : ℚ) := by exact_mod_cast Nat.sub_le Z s
  have hZ1 : ((Z - s : ℕ) : ℚ) + 1 ≤ (Z : ℚ) + 1 := by linarith only [hZ]
  exact hoff.trans (mul_le_mul_of_nonneg_left hZ1 (by positivity))

end CollatzConjecture.HV06GoodCut

/-! Component: SmallCoreExceptional -/

/-! # Small cores among original physical source labels

All lifts `2^e*u`, including collisions between different representations,
are counted from their finite parameter set. Pairing estimates then charge
each exceptional label through its actual row or column capacity.
-/

namespace CollatzConjecture.HV06GoodCut

open Finset

noncomputable def smallCoreLabels (N U E : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n => ∃ e ≤ E, ∃ u ∈ Icc 1 U, n = 2 ^ e * u

theorem mem_smallCoreLabels {N U E n : ℕ} :
    n ∈ smallCoreLabels N U E ↔
      n ∈ Icc 1 N ∧ ∃ e ≤ E, ∃ u ∈ Icc 1 U, n = 2 ^ e * u := by
  classical
  simp [smallCoreLabels]

theorem smallCoreLabels_subset (N U E : ℕ) : smallCoreLabels N U E ⊆ Icc 1 N := by
  intro n hn
  exact (mem_smallCoreLabels.mp hn).1

theorem smallCoreLabels_card_le (N U E : ℕ) :
    (smallCoreLabels N U E).card ≤ (E + 1) * U := by
  classical
  let T := (range (E + 1)).product (Icc 1 U)
  have hsub : smallCoreLabels N U E ⊆ T.image (fun p => 2 ^ p.1 * p.2) := by
    intro n hn
    obtain ⟨_, e, he, u, hu, hnu⟩ := mem_smallCoreLabels.mp hn
    exact mem_image.mpr ⟨(e, u), mem_product.mpr ⟨mem_range.mpr (by omega), hu⟩,
      hnu.symm⟩
  calc
    _ ≤ (T.image (fun p => 2 ^ p.1 * p.2)).card := card_le_card hsub
    _ ≤ T.card := card_image_le
    _ = _ := by simp [T]

/-- Integer division makes the cutoff smaller, so no rounding loss is needed. -/
theorem smallCoreLabels_fraction_le {N κ E : ℕ} (hN : 0 < N) (hκ : 0 < κ) :
    ((smallCoreLabels N (N / κ) E).card : ℝ) / (N : ℝ) ≤
      ((E : ℝ) + 1) / (κ : ℝ) := by
  have hcard := smallCoreLabels_card_le N (N / κ) E
  have hdiv : (N / κ) * κ ≤ N := Nat.div_mul_le_self N κ
  have hbound : (smallCoreLabels N (N / κ) E).card * κ ≤ (E + 1) * N := by
    calc
      _ ≤ ((E + 1) * (N / κ)) * κ := Nat.mul_le_mul_right κ hcard
      _ = (E + 1) * ((N / κ) * κ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left (E + 1) hdiv
  apply (div_le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)
    (by exact_mod_cast hκ : (0 : ℝ) < κ)).mpr
  exact_mod_cast hbound

private theorem row_indicator_mass_le (A S : Finset ℕ) (hS : S ⊆ A)
    (ρ : ℕ → ℕ → ℝ) (r : ℝ)
    (hrow : ∀ n ∈ A, (∑ m ∈ A, ρ n m) ≤ r) :
    (∑ n ∈ A, ∑ m ∈ A, if n ∈ S then ρ n m else 0) ≤ (S.card : ℝ) * r := by
  classical
  have hfilter : A.filter (fun n => n ∈ S) = S := by
    ext n
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have heq : (∑ n ∈ A, ∑ m ∈ A, if n ∈ S then ρ n m else 0) =
      ∑ n ∈ A, if n ∈ S then (∑ m ∈ A, ρ n m) else 0 := by
    apply sum_congr rfl
    intro n hn
    by_cases h : n ∈ S <;> simp [h]
  rw [heq, ← sum_filter, hfilter]
  calc
    _ ≤ ∑ n ∈ S, r := sum_le_sum fun n hn => hrow n (hS hn)
    _ = _ := by simp

/-- Union bound through both actual marginals. The lifting map need not
be injective, and the two exceptional endpoint events may overlap. -/
theorem pairing_mass_on_either_le (A S : Finset ℕ) (hS : S ⊆ A)
    (ρ : ℕ → ℕ → ℝ) (r : ℝ)
    (hρ : ∀ n ∈ A, ∀ m ∈ A, 0 ≤ ρ n m)
    (hrow : ∀ n ∈ A, (∑ m ∈ A, ρ n m) ≤ r)
    (hcol : ∀ m ∈ A, (∑ n ∈ A, ρ n m) ≤ r) :
    (∑ n ∈ A, ∑ m ∈ A, if n ∈ S ∨ m ∈ S then ρ n m else 0) ≤
      2 * (S.card : ℝ) * r := by
  classical
  have hleft := row_indicator_mass_le A S hS ρ r hrow
  have hright : (∑ n ∈ A, ∑ m ∈ A, if m ∈ S then ρ n m else 0) ≤
      (S.card : ℝ) * r := by
    rw [sum_comm]
    exact row_indicator_mass_le A S hS (fun m n => ρ n m) r hcol
  calc
    _ ≤ ∑ n ∈ A, ∑ m ∈ A,
        ((if n ∈ S then ρ n m else 0) + (if m ∈ S then ρ n m else 0)) := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro m hm
      have hnonneg := hρ n hn m hm
      by_cases hnS : n ∈ S <;> by_cases hmS : m ∈ S <;> simp [hnS, hmS, hnonneg]
    _ = (∑ n ∈ A, ∑ m ∈ A, if n ∈ S then ρ n m else 0) +
        (∑ n ∈ A, ∑ m ∈ A, if m ∈ S then ρ n m else 0) := by
      simp only [sum_add_distrib]
    _ ≤ (S.card : ℝ) * r + (S.card : ℝ) * r := add_le_add hleft hright
    _ = _ := by ring

noncomputable def smallCorePairingMass (N U E : ℕ) (ρ : ℕ → ℕ → ℝ) : ℝ := by
  classical
  exact ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
    if n ∈ smallCoreLabels N U E ∨ m ∈ smallCoreLabels N U E then ρ n m else 0

theorem smallCorePairingMass_le {N κ E : ℕ} (hN : 0 < N) (hκ : 0 < κ)
    (ρ : ℕ → ℕ → ℝ)
    (hρ : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m)
    (hrow : ∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ))
    (hcol : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) :
    smallCorePairingMass N (N / κ) E ρ ≤ 2 * ((E : ℝ) + 1) / (κ : ℝ) := by
  classical
  have hmass := pairing_mass_on_either_le (Icc 1 N) (smallCoreLabels N (N / κ) E)
    (smallCoreLabels_subset _ _ _) ρ (1 / (N : ℝ)) hρ hrow hcol
  change smallCorePairingMass N (N / κ) E ρ ≤ _ at hmass
  calc
    _ ≤ 2 * ((smallCoreLabels N (N / κ) E).card : ℝ) * (1 / (N : ℝ)) := hmass
    _ = 2 * (((smallCoreLabels N (N / κ) E).card : ℝ) / (N : ℝ)) := by ring
    _ ≤ 2 * (((E : ℝ) + 1) / (κ : ℝ)) :=
      mul_le_mul_of_nonneg_left (smallCoreLabels_fraction_le hN hκ) (by norm_num)
    _ = _ := by ring

/-- The useful global-good profile: all initial lifts through `2^l` cost
at most a geometric exceptional mass when the core cutoff is `N/2^(2l)`. -/
theorem smallCorePairingMass_le_profile {N E l : ℕ} (hN : 0 < N) (hE : E ≤ 2 ^ l)
    (ρ : ℕ → ℕ → ℝ)
    (hρ : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m)
    (hrow : ∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ))
    (hcol : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) :
    smallCorePairingMass N (N / 2 ^ (2 * l)) E ρ ≤ 4 * (1 / 2 : ℝ) ^ l := by
  have hbase := smallCorePairingMass_le (E := E) hN (by positivity : 0 < (2 : ℕ) ^ (2 * l))
    ρ hρ hrow hcol
  have hE' : (E : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ l := by
    have hle : E + 1 ≤ 2 * 2 ^ l := by
      have hpow : 1 ≤ (2 : ℕ) ^ l := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
      omega
    exact_mod_cast hle
  have hden : (2 : ℝ) ^ (2 * l) = ((2 : ℝ) ^ l) ^ 2 := by
    rw [show 2 * l = l * 2 by omega, pow_mul]
  have hA : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  calc
    _ ≤ 2 * ((E : ℝ) + 1) / (2 : ℝ) ^ (2 * l) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbase
    _ ≤ 4 / (2 : ℝ) ^ l := by
      rw [hden]
      apply (div_le_div_iff₀ (sq_pos_of_pos hA) hA).mpr
      nlinarith
    _ = _ := by simp [div_eq_mul_inv]

theorem smallCoreEnvelope_tendsto_zero :
    Filter.Tendsto (fun l : ℕ => 4 * (1 / 2 : ℝ) ^ l) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 : ℝ)

/-- One cutoff works uniformly for every physical population size, lift
budget and nonnegative pairing satisfying the stated marginal capacities. -/
theorem smallCorePairingMass_uniform_eventually_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ N E : ℕ, 0 < N → E ≤ 2 ^ l →
      ∀ ρ : ℕ → ℕ → ℝ,
      (∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m) →
      (∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      (∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      smallCorePairingMass N (N / 2 ^ (2 * l)) E ρ < ε := by
  have hsmall := smallCoreEnvelope_tendsto_zero.eventually (gt_mem_nhds hε)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨L, ?_⟩
  intro l hl N E hN hE ρ hρ hrow hcol
  exact (smallCorePairingMass_le_profile hN hE ρ hρ hrow hcol).trans_lt (hL l hl)

end CollatzConjecture.HV06GoodCut

/-! Component: PhysicalExceptional -/

/-! # One exceptional event on original physical source labels

Removing this event makes every supplied dyadic core good at all resolved
restarts and places it strictly above the small-core cutoff. Both endpoint
events are charged through their original marginal capacities.
-/

namespace CollatzConjecture.HV06GoodCut

open Finset Filter
open scoped Topology

noncomputable def badPhysical (N E T H B κ : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun x =>
    x ∈ AdaptiveRestartParity.dyadicBadSources N E T H B ∨
      x ∈ smallCoreLabels N (N / κ) E

theorem mem_badPhysical {N E T H B κ x : ℕ} :
    x ∈ badPhysical N E T H B κ ↔ x ∈ Icc 1 N ∧
      (x ∈ AdaptiveRestartParity.dyadicBadSources N E T H B ∨
        x ∈ smallCoreLabels N (N / κ) E) := by
  classical
  simp only [badPhysical, mem_filter]

theorem badPhysical_subset (N E T H B κ : ℕ) :
    badPhysical N E T H B κ ⊆ Icc 1 N := by
  intro x hx
  exact (mem_badPhysical.mp hx).1

/-- Outside the physical exceptional event, any supplied positive dyadic
core is good and exceeds the cutoff. No core-count hypothesis is supplied. -/
theorem good_core_of_not_badPhysical {N E T H B κ x u e : ℕ}
    (hx : x ∈ Icc 1 N) (hgood : x ∉ badPhysical N E T H B κ)
    (hrep : x = 2 ^ e * u) (hu : 0 < u) (he : e ≤ E) (hκ : 0 < κ) :
    u ≤ N ∧ u ∉ AdaptiveRestartParity.badSources N T H B ∧ N < κ * u := by
  classical
  have hxN : x ≤ N := (mem_Icc.mp hx).2
  have hnotD : x ∉ AdaptiveRestartParity.dyadicBadSources N E T H B := by
    intro hd
    exact hgood (mem_badPhysical.mpr ⟨hx, Or.inl hd⟩)
  have hnotS : x ∉ smallCoreLabels N (N / κ) E := by
    intro hs
    exact hgood (mem_badPhysical.mpr ⟨hx, Or.inr hs⟩)
  have huN : u ≤ N := by
    have hux : u ≤ 2 ^ e * u := Nat.le_mul_of_pos_left u (by positivity)
    rw [← hrep] at hux
    exact hux.trans hxN
  refine ⟨huN, ?_, ?_⟩
  · intro hbad
    apply hnotD
    simp only [AdaptiveRestartParity.dyadicBadSources, mem_filter]
    exact ⟨mem_Icc.mpr ⟨by omega, hxN⟩, e, he, u, hbad, hrep⟩
  · by_contra! hsmall
    have hule : u ≤ N / κ := (Nat.le_div_iff_mul_le hκ).mpr (by
      simpa only [Nat.mul_comm] using hsmall)
    exact hnotS (mem_smallCoreLabels.mpr
      ⟨hx, e, he, u, mem_Icc.mpr ⟨by omega, hule⟩, hrep⟩)

noncomputable def badPhysicalPairingMass (N E T H B κ : ℕ)
    (ρ : ℕ → ℕ → ℝ) : ℝ := by
  classical
  exact ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
    if n ∈ badPhysical N E T H B κ ∨ m ∈ badPhysical N E T H B κ
      then ρ n m else 0

/-- The two exceptional causes may overlap. The split charges each of
them through the original row and column marginals. -/
theorem badPhysicalPairingMass_le_profile {N E T H l : ℕ}
    (hN : 0 < N) (hE : E ≤ 2 ^ l) (hT : T ≤ 2 ^ l) (hH : H ≤ (l + 1) ^ 3)
    (ρ : ℕ → ℕ → ℝ)
    (hρ : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m)
    (hrow : ∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ))
    (hcol : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) :
    badPhysicalPairingMass N E T H (50000 * l) (2 ^ (2 * l)) ρ ≤
      2 * AdaptiveRestartParity.envelope l + 4 * (1 / 2 : ℝ) ^ l := by
  classical
  let A := Icc 1 N
  let D := A.filter fun n => n ∈ AdaptiveRestartParity.dyadicBadSources N E T H (50000 * l)
  let S := smallCoreLabels N (N / 2 ^ (2 * l)) E
  have hDsub : D ⊆ A := by intro n hn; exact (mem_filter.mp hn).1
  have hDsub' : D ⊆ AdaptiveRestartParity.dyadicBadSources N E T H (50000 * l) := by
    intro n hn
    exact (mem_filter.mp hn).2
  have hDcard : (D.card : ℝ) ≤ AdaptiveRestartParity.envelope l * N := by
    have hc : (D.card : ℝ) ≤
        (AdaptiveRestartParity.dyadicBadSources N E T H (50000 * l)).card := by
      exact_mod_cast card_le_card hDsub'
    exact hc.trans (AdaptiveRestartParity.dyadic_count_le_envelope N E T H l hE hT hH)
  have hDmass := pairing_mass_on_either_le A D hDsub ρ (1 / (N : ℝ)) hρ hrow hcol
  have hDmass' : (∑ n ∈ A, ∑ m ∈ A, if n ∈ D ∨ m ∈ D then ρ n m else 0) ≤
      2 * AdaptiveRestartParity.envelope l := by
    calc
      _ ≤ 2 * (D.card : ℝ) * (1 / (N : ℝ)) := hDmass
      _ ≤ 2 * (AdaptiveRestartParity.envelope l * N) * (1 / (N : ℝ)) := by
        gcongr
      _ = _ := by field_simp
  have hSmass := smallCorePairingMass_le_profile hN hE ρ hρ hrow hcol
  have hmem (n : ℕ) (hn : n ∈ A) :
      n ∈ badPhysical N E T H (50000 * l) (2 ^ (2 * l)) ↔ n ∈ D ∨ n ∈ S := by
    constructor
    · intro hbad
      rcases (mem_badPhysical.mp hbad).2 with hd | hs
      · exact Or.inl (mem_filter.mpr ⟨hn, hd⟩)
      · exact Or.inr hs
    · intro hbad
      refine mem_badPhysical.mpr ⟨hn, ?_⟩
      rcases hbad with hd | hs
      · exact Or.inl (mem_filter.mp hd).2
      · exact Or.inr hs
  calc
    _ ≤ (∑ n ∈ A, ∑ m ∈ A, if n ∈ D ∨ m ∈ D then ρ n m else 0) +
        smallCorePairingMass N (N / 2 ^ (2 * l)) E ρ := by
      unfold badPhysicalPairingMass smallCorePairingMass
      change (∑ n ∈ A, ∑ m ∈ A,
          if n ∈ badPhysical N E T H (50000 * l) (2 ^ (2 * l)) ∨
            m ∈ badPhysical N E T H (50000 * l) (2 ^ (2 * l)) then ρ n m else 0) ≤
        (∑ n ∈ A, ∑ m ∈ A, if n ∈ D ∨ m ∈ D then ρ n m else 0) +
          ∑ n ∈ A, ∑ m ∈ A, if n ∈ S ∨ m ∈ S then ρ n m else 0
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro n hn
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro m hm
      have hevent : (n ∈ badPhysical N E T H (50000 * l) (2 ^ (2 * l)) ∨
          m ∈ badPhysical N E T H (50000 * l) (2 ^ (2 * l))) ↔
          ((n ∈ D ∨ m ∈ D) ∨ (n ∈ S ∨ m ∈ S)) := by
        rw [hmem n hn, hmem m hm]
        tauto
      simp only [hevent]
      have hnonneg := hρ n hn m hm
      by_cases hd : n ∈ D ∨ m ∈ D <;> by_cases hs : n ∈ S ∨ m ∈ S <;>
        simp only [hd, hs, or_true, or_false,
          ite_true, ite_false] <;> linarith
    _ ≤ _ := add_le_add hDmass' hSmass

noncomputable def badPhysicalEnvelope (l : ℕ) : ℝ :=
  2 * AdaptiveRestartParity.envelope l + 4 * (1 / 2 : ℝ) ^ l

theorem badPhysicalEnvelope_nonneg (l : ℕ) : 0 ≤ badPhysicalEnvelope l := by
  exact add_nonneg (mul_nonneg (by norm_num) (AdaptiveRestartParity.envelope_nonneg l))
    (by positivity)

theorem badPhysicalEnvelope_tendsto_zero :
    Tendsto badPhysicalEnvelope atTop (𝓝 0) := by
  change Tendsto (fun l : ℕ => 2 * AdaptiveRestartParity.envelope l +
    4 * (1 / 2 : ℝ) ^ l) atTop (𝓝 0)
  have h := (AdaptiveRestartParity.envelope_tendsto.const_mul (2 : ℝ)).add
    smallCoreEnvelope_tendsto_zero
  simpa only [mul_zero, add_zero] using h

/-- One error cutoff works for all physical population sizes and all
pairings with the stated original-label marginal capacities. -/
theorem badPhysicalPairingMass_uniform_eventually_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ N E T H : ℕ, 0 < N → E ≤ 2 ^ l → T ≤ 2 ^ l →
      H ≤ (l + 1) ^ 3 → ∀ ρ : ℕ → ℕ → ℝ,
      (∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m) →
      (∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      (∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      badPhysicalPairingMass N E T H (50000 * l) (2 ^ (2 * l)) ρ < ε := by
  have hsmall := badPhysicalEnvelope_tendsto_zero.eventually (gt_mem_nhds hε)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hsmall
  refine ⟨L, ?_⟩
  intro l hl N E T H hN hE hT hH ρ hρ hrow hcol
  exact (badPhysicalPairingMass_le_profile hN hE hT hH ρ hρ hrow hcol).trans_lt (hL l hl)

end CollatzConjecture.HV06GoodCut

/-! Component: ActualGapBound -/

/-! # An actual gap cap derived from the global parity band

The exact odd count is supplied by the accepted positive affine-word slope
theorem. A putative longer gap then contradicts the lower global band on its
first `B` shortcut steps. No gap cap or assumed singleton count is an input.
-/

namespace CollatzConjecture.HV06GoodCut

open Function

/-- Every actual positive affine singleton beginning before the cut finishes
within `B` shortcut clocks. Positivity of `K` already follows from `p < K`. -/
theorem actual_gap_le_of_globalBand {n K Q B p a y : ℕ}
    (hB : 3 ≤ B) (hBQ : B ≤ Q)
    (hband : GlobalBand n (K + Q) ((B : ℝ) / 200))
    (hp : p < K) (ha : 0 < a)
    (hword : AffineWord [a] (shortcutStep^[p] n) y) : a ≤ B := by
  have hcount : shortcutOddCount a (shortcutStep^[p] n) = 1 := by
    have hpos : ∀ b ∈ ([a] : List ℕ), 0 < b := by simpa using ha
    have hs := ForwardWordSlope.shortcutSlope_affineWord hword hpos
    simp only [List.sum_singleton, List.length_singleton] at hs
    rw [shortcutSlope_eq_three_pow] at hs
    exact Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ)) hs
  by_contra hlong
  have hBa : B ≤ a := by omega
  have hprefix : shortcutOddCount B (shortcutStep^[p] n) ≤ 1 := by
    have hadd := oddCount_add (shortcutStep^[p] n) B (a - B)
    rw [Nat.add_sub_of_le hBa] at hadd
    omega
  have hprefixR : (shortcutOddCount B (shortcutStep^[p] n) : ℝ) ≤ 1 := by
    exact_mod_cast hprefix
  have hlower := (hband p (p + B) (by omega) (by omega)).1
  have hadd := congrArg (fun k : ℕ => (k : ℝ)) (oddCount_add n p B)
  push_cast at hadd hlower
  have hBR : (3 : ℝ) ≤ B := by exact_mod_cast hB
  nlinarith only [hlower, hadd, hprefixR, hBR]

end CollatzConjecture.HV06GoodCut

/-! Component: PrefixCrossing -/

/-! # Selecting the complete list entry crossing a positive cutoff -/

namespace CollatzConjecture.HV06GoodCut

/-- A list reaching the positive clock cutoff has a complete crossing
entry whose preceding sum is within the supplied pre-cut gap bound.
Entries may be zero; no positivity assumption on the word is required. -/
theorem exists_prefix_crossing_of_gap_bound
    (w : List ℕ) {K B : ℕ} (hK : 0 < K) (hreach : K ≤ w.sum)
    (hgap : ∀ p a q, w = p ++ a :: q → p.sum < K → a ≤ B) :
    ∃ p a q, w = p ++ a :: q ∧ p.sum < K ∧ K ≤ p.sum + a ∧
      a ≤ B ∧ K - B ≤ p.sum := by
  induction w generalizing K with
  | nil => simp only [List.sum_nil] at hreach; omega
  | cons a w ih =>
    by_cases hKa : K ≤ a
    · have haB : a ≤ B := hgap [] a w (by simp) (by simpa using hK)
      refine ⟨[], a, w, by simp, by simpa using hK, by simpa using hKa, haB, ?_⟩
      simp only [List.sum_nil]
      omega
    · have haK : a < K := by omega
      have htailK : 0 < K - a := by omega
      have htailreach : K - a ≤ w.sum := by
        simp only [List.sum_cons] at hreach
        omega
      have htailgap : ∀ p b q, w = p ++ b :: q → p.sum < K - a → b ≤ B := by
        intro p b q hdec hp
        apply hgap (a :: p) b q
        · simpa only [List.cons_append] using congrArg (List.cons a) hdec
        · simp only [List.sum_cons]
          omega
      obtain ⟨p, b, q, hdec, hp, hcross, hb, hlo⟩ := ih htailK htailreach htailgap
      refine ⟨a :: p, b, q, ?_, ?_, ?_, hb, ?_⟩
      · simpa only [List.cons_append] using congrArg (List.cons a) hdec
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons]
        omega

end CollatzConjecture.HV06GoodCut

/-! Component: ActualWordCut -/

namespace CollatzConjecture.HV06GoodCut

open Function

theorem trajectory_affine_lower (n t : ℕ) :
    (rawSlope n t : ℝ) * n ≤ (shortcutStep^[t] n : ℝ) := by
  have heq := congrArg (fun q : ℚ => (q : ℝ)) (AdaptiveRestart.trace_affine t n)
  push_cast at heq
  have he : (0 : ℝ) ≤ (HV06Restart.offset (AdaptiveRestart.trace t n) : ℝ) := by
    exact_mod_cast word_offset_nonneg (AdaptiveRestart.trace t n)
  change (shortcutStep^[t] n : ℝ) = (rawSlope n t : ℝ) * n + _ at heq
  linarith

theorem terminal_population_bound {u N κ W z : ℕ}
    (hcore : N < κ * u) (hκ : 0 < κ)
    (hend : shortcutStep^[W] u = z) :
    (rawSlope u W : ℝ) * N < (κ : ℝ) * z := by
  have hq : (0 : ℝ) < (rawSlope u W : ℝ) := by exact_mod_cast rawSlope_pos u W
  have hc : (N : ℝ) < (κ : ℝ) * u := by exact_mod_cast hcore
  have hl := trajectory_affine_lower u W
  rw [hend] at hl
  calc
    _ < (rawSlope u W : ℝ) * ((κ : ℝ) * u) := mul_lt_mul_of_pos_left hc hq
    _ = (κ : ℝ) * ((rawSlope u W : ℝ) * u) := by ring
    _ ≤ (κ : ℝ) * z := mul_le_mul_of_nonneg_left hl (by positivity)

theorem precut_state_gt {u N κ t : ℕ} {S : ℝ}
    (hcore : N < κ * u) (hκ : 0 < κ)
    (hS : (53 : ℝ) * κ < S) (hscale : S ≤ (rawSlope u t : ℝ) * N) :
    53 < shortcutStep^[t] u := by
  have hc := terminal_population_bound hcore hκ (W := t) rfl
  have hκR : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hstateR : (53 : ℝ) < shortcutStep^[t] u := by nlinarith
  exact_mod_cast hstateR

theorem cut_le_terminal {u N κ K W z : ℕ} {S : ℝ}
    (hcore : N < κ * u) (hκ : 0 < κ) (hz : z ≤ 53)
    (hend : shortcutStep^[W] u = z) (hS : (53 : ℝ) * κ < S)
    (hbefore : ∀ t < K, S ≤ (rawSlope u t : ℝ) * N) : K ≤ W := by
  by_contra hKW
  have hscale := hbefore W (by omega)
  have hendpop := terminal_population_bound hcore hκ hend
  have hzR : (z : ℝ) ≤ 53 := by exact_mod_cast hz
  have hm := mul_le_mul_of_nonneg_left hzR (show (0 : ℝ) ≤ κ by positivity)
  nlinarith

theorem affineWord_split {p q : List ℕ} {u z : ℕ}
    (hw : AffineWord (p ++ q) u z) :
    ∃ x : ℕ, AffineWord p u x ∧ AffineWord q x z := by
  induction p generalizing u with
  | nil => exact ⟨u, .nil u, hw⟩
  | cons a p ih =>
    cases hw with
    | cons hstep htail =>
      obtain ⟨x, hp, hq⟩ := ih htail
      exact ⟨x, .cons hstep hp, hq⟩

theorem prefix_population_le {u p K : ℕ} (hpK : p ≤ K) :
    rawSlope u p ≤ (2 : ℚ) ^ (K - p) * rawSlope u K := by
  have hK : K = p + (K - p) := by omega
  have hmul : (2 : ℚ) ^ (K - p) * rawSlope u K =
      rawSlope u p * (3 : ℚ) ^ shortcutOddCount (K - p) (shortcutStep^[p] u) := by
    conv_lhs => arg 2; rw [hK, rawSlope_add]
    rw [rawSlope_eq (shortcutStep^[p] u)]
    field_simp
  rw [hmul]
  have hp : (1 : ℚ) ≤ 3 ^ shortcutOddCount (K - p) (shortcutStep^[p] u) :=
    one_le_pow₀ (by norm_num)
  nlinarith [rawSlope_pos u p]

/-- An actual positive word reaching 13 or 53 has a complete-gap prefix
strictly before the derived coefficient cut, with only `B` clocks of loss.
Its actual state remains above both roots, and its height is controlled. -/
theorem actual_word_cut {u N κ K Q B T z : ℕ} {w : List ℕ} {S : ℝ}
    (hw : AffineWord w u z) (hpos : ∀ a ∈ w, 0 < a) (hz : z ≤ 53)
    (huN : u ≤ N) (hcore : N < κ * u) (hκ : 0 < κ)
    (hB : 3 ≤ B) (hBQ : B ≤ Q) (hK : 0 < K) (hKT : K ≤ T)
    (hS : (53 : ℝ) * κ < S)
    (hcross : (rawSlope u K : ℝ) * N < S)
    (hbefore : ∀ t < K, S ≤ (rawSlope u t : ℝ) * N)
    (hband : GlobalBand u (K + Q) ((B : ℝ) / 200)) :
    ∃ p : List ℕ, ∃ a : ℕ, ∃ q : List ℕ, ∃ x : ℕ,
      w = p ++ a :: q ∧ AffineWord p u x ∧
      K - B ≤ p.sum ∧ p.sum < K ∧ a ≤ B ∧ 53 < x ∧
      S ≤ (rawSlope u p.sum : ℝ) * N ∧
      (rawSlope u p.sum : ℝ) * N < (2 : ℝ) ^ B * S ∧
      (x : ℝ) ≤ (rawSlope u p.sum : ℝ) * N +
        (2 : ℝ) ^ B * ((T + Q : ℕ) + 1) := by
  have hreach : K ≤ w.sum := cut_le_terminal hcore hκ hz
    (InitialSiblingMerger.shortcut_of_affineWord hw hpos) hS hbefore
  have hgap : ∀ p a q, w = p ++ a :: q → p.sum < K → a ≤ B := by
    intro p a q hshape hpK
    have hw' : AffineWord (p ++ a :: q) u z := hshape ▸ hw
    obtain ⟨x, hp, htail⟩ := affineWord_split hw'
    have hposp : ∀ b ∈ p, 0 < b := by
      intro b hb
      exact hpos b (by rw [hshape]; simp [hb])
    have ha : 0 < a := hpos a (by rw [hshape]; simp)
    have hstate := InitialSiblingMerger.shortcut_of_affineWord hp hposp
    cases htail with
    | cons hstep hrest =>
      apply actual_gap_le_of_globalBand hB hBQ hband hpK ha
      rw [hstate]
      exact .cons hstep (.nil _)
  obtain ⟨p, a, q, hshape, hpK, hKpa, haB, hlower⟩ :=
    exists_prefix_crossing_of_gap_bound w hK hreach hgap
  have hw' : AffineWord (p ++ a :: q) u z := hshape ▸ hw
  obtain ⟨x, hp, _⟩ := affineWord_split hw'
  have hposp : ∀ b ∈ p, 0 < b := by
    intro b hb
    exact hpos b (by rw [hshape]; simp [hb])
  have hstate := InitialSiblingMerger.shortcut_of_affineWord hp hposp
  have hhigh := precut_state_gt hcore hκ hS (hbefore p.sum hpK)
  rw [hstate] at hhigh
  have hq := prefix_population_le (u := u) hpK.le
  have hqR : (rawSlope u p.sum : ℝ) ≤ (2 : ℝ) ^ (K - p.sum) * (rawSlope u K : ℝ) := by
    exact_mod_cast hq
  have hmul := mul_le_mul_of_nonneg_right hqR (show (0 : ℝ) ≤ N by positivity)
  have hsmall : (rawSlope u p.sum : ℝ) * N < (2 : ℝ) ^ B * S := by
    calc
      _ ≤ (2 : ℝ) ^ (K - p.sum) * ((rawSlope u K : ℝ) * N) := by nlinarith [hmul]
      _ ≤ (2 : ℝ) ^ B * ((rawSlope u K : ℝ) * N) := by
        apply mul_le_mul_of_nonneg_right
        · exact pow_le_pow_right₀ (by norm_num) (by omega)
        · exact mul_nonneg (by exact_mod_cast (rawSlope_pos u K).le) (by positivity)
      _ < (2 : ℝ) ^ B * S := mul_lt_mul_of_pos_left hcross (by positivity)
  have hheight := height_upper_of_global_band hband huN (t := p.sum) (by omega)
  rw [hstate] at hheight
  have hKTQ : (K + Q : ℕ) ≤ T + Q := by omega
  have hKTQR : ((K + Q : ℕ) : ℝ) ≤ (T + Q : ℕ) := by exact_mod_cast hKTQ
  have hheight' : (x : ℝ) ≤ (rawSlope u p.sum : ℝ) * N +
      (2 : ℝ) ^ B * ((T + Q : ℕ) + 1) := by nlinarith [hheight, hKTQR, pow_pos (by norm_num : (0:ℝ)<2) B]
  exact ⟨p, a, q, x, hshape, hp, hlower, hpK, haB, hhigh,
    hbefore p.sum hpK, hsmall, hheight'⟩

end CollatzConjecture.HV06GoodCut

/-! Component: PhysicalGoodCut -/

namespace CollatzConjecture.HV06GoodCut

open Finset

/-- The single exceptional event is defined on original physical labels.
Outside it, every represented positive dyadic core has an actual good cut. -/
theorem physical_source_good_cut {N E T H B L κ x u e : ℕ} {S : ℝ}
    (hx : x ∈ Icc 1 N) (hgood : x ∉ badPhysical N E T H B κ)
    (hrep : x = 2 ^ e * u) (hu : 0 < u) (he : e ≤ E) (hκ : 0 < κ)
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hH : 2 * B + 2 ≤ H) (hS1 : 1 ≤ S) (hSN : S ≤ N)
    (hS : (2 : ℝ) ^ H + T + 1 ≤ S) :
    N < κ * u ∧ ∃ K : ℕ, 0 < K ∧ K ≤ T ∧
      S / 2 ≤ (rawSlope u K : ℝ) * N ∧ (rawSlope u K : ℝ) * N < S ∧
      (∀ t < K, S ≤ (rawSlope u t : ℝ) * N) ∧
      GlobalBand u (K + (H - B - 1)) ((B : ℝ) / 200) := by
  obtain ⟨huN, hugood, hcore⟩ := good_core_of_not_badPhysical hx hgood hrep hu he hκ
  exact ⟨hcore, exists_good_cut huN hugood hN hT hH hS1 hSN hS⟩

/-- A complete positive first-hit word to either root has a genuine
pre-cut complete-gap prefix, derived from the original-label good event.
The theorem applies to any positive word reaching a target at most 53. -/
theorem physical_word_good_prefix {N E T H B L κ x u e z : ℕ}
    {w : List ℕ} {S : ℝ}
    (hx : x ∈ Icc 1 N) (hgood : x ∉ badPhysical N E T H B κ)
    (hrep : x = 2 ^ e * u) (hu : 0 < u) (he : e ≤ E) (hκ : 0 < κ)
    (hw : AffineWord w u z) (hpos : ∀ a ∈ w, 0 < a) (hz : z ≤ 53)
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hB : 3 ≤ B) (hH : 2 * B + 2 ≤ H)
    (hS1 : 1 ≤ S) (hSN : S ≤ N) (hS : (2 : ℝ) ^ H + T + 1 ≤ S)
    (hroot : (53 : ℝ) * κ < S) :
    ∃ K : ℕ, ∃ p : List ℕ, ∃ a : ℕ, ∃ q : List ℕ, ∃ y : ℕ,
      0 < K ∧ K ≤ T ∧
      GlobalBand u (K + (H - B - 1)) ((B : ℝ) / 200) ∧
      w = p ++ a :: q ∧ AffineWord p u y ∧
      K - B ≤ p.sum ∧ p.sum < K ∧ a ≤ B ∧ 53 < y ∧
      S ≤ (rawSlope u p.sum : ℝ) * N ∧
      (rawSlope u p.sum : ℝ) * N < (2 : ℝ) ^ B * S ∧
      (y : ℝ) ≤ (rawSlope u p.sum : ℝ) * N +
        (2 : ℝ) ^ B * ((T + (H - B - 1) : ℕ) + 1) := by
  obtain ⟨huN, hugood, hcore⟩ := good_core_of_not_badPhysical hx hgood hrep hu he hκ
  obtain ⟨K, hK, hKT, _, hcross, hbefore, hband⟩ :=
    exists_good_cut huN hugood hN hT hH hS1 hSN hS
  obtain ⟨p, a, q, y, hshape, hp, hlo, hsmall, haB, hy, hpoplo, hpophi, hheight⟩ :=
    actual_word_cut hw hpos hz huN hcore hκ hB (by omega) hK hKT hroot hcross hbefore hband
  exact ⟨K, p, a, q, y, hK, hKT, hband, hshape, hp, hlo, hsmall, haB,
    hy, hpoplo, hpophi, hheight⟩

/-- Every initial dyadic lift of a positive original label is covered by
the concrete `Nat.log2 N` lift budget; no exponent bound is supplied. -/
theorem physical_word_good_prefix_all_lifts {N T H B L κ x u e z : ℕ}
    {w : List ℕ} {S : ℝ}
    (hx : x ∈ Icc 1 N) (hgood : x ∉ badPhysical N (Nat.log2 N) T H B κ)
    (hrep : x = 2 ^ e * u) (hu : 0 < u) (hκ : 0 < κ)
    (hw : AffineWord w u z) (hpos : ∀ a ∈ w, 0 < a) (hz : z ≤ 53)
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hB : 3 ≤ B) (hH : 2 * B + 2 ≤ H)
    (hS1 : 1 ≤ S) (hSN : S ≤ N) (hS : (2 : ℝ) ^ H + T + 1 ≤ S)
    (hroot : (53 : ℝ) * κ < S) :
    ∃ K : ℕ, ∃ p : List ℕ, ∃ a : ℕ, ∃ q : List ℕ, ∃ y : ℕ,
      0 < K ∧ K ≤ T ∧
      GlobalBand u (K + (H - B - 1)) ((B : ℝ) / 200) ∧
      w = p ++ a :: q ∧ AffineWord p u y ∧
      K - B ≤ p.sum ∧ p.sum < K ∧ a ≤ B ∧ 53 < y ∧
      S ≤ (rawSlope u p.sum : ℝ) * N ∧
      (rawSlope u p.sum : ℝ) * N < (2 : ℝ) ^ B * S ∧
      (y : ℝ) ≤ (rawSlope u p.sum : ℝ) * N +
        (2 : ℝ) ^ B * ((T + (H - B - 1) : ℕ) + 1) := by
  have he := AdaptiveRestartParity.dyadic_exponent_bound hu (mem_Icc.mp hx).2 hrep
  exact physical_word_good_prefix hx hgood hrep hu he hκ hw hpos hz hN hT
    hB hH hS1 hSN hS hroot

end CollatzConjecture.HV06GoodCut

/-! Component: ActualWordBudget -/

/-! # Actual positive odd words inherit the subinterval affine budget

The numerator quotient is identified with the offset of the actual shortcut
parity trace, rather than supplied as an additional envelope hypothesis.
-/

namespace CollatzConjecture.HV06GoodCut

open Function

theorem affineWord_oddCount_exact {w : List ℕ} {x y : ℕ}
    (hw : AffineWord w x y) (hpos : ∀ a ∈ w, 0 < a) :
    shortcutOddCount w.sum x = w.length := by
  have hs := ForwardWordSlope.shortcutSlope_affineWord hw hpos
  rw [shortcutSlope_eq_three_pow] at hs
  exact Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ)) hs

/-- Both affine descriptions have the same actual endpoint and slope, so
their additive terms agree exactly, including for the empty word. -/
theorem affineWord_numerator_eq_trace_offset {w : List ℕ} {x y : ℕ}
    (hw : AffineWord w x y) (hpos : ∀ a ∈ w, 0 < a) :
    (wordNumerator w : ℚ) / (2 : ℚ) ^ w.sum =
      HV06Restart.offset (AdaptiveRestart.trace w.sum x) := by
  have hcount := affineWord_oddCount_exact hw hpos
  have htrace := AdaptiveRestart.trace_affine w.sum x
  rw [InitialSiblingMerger.shortcut_of_affineWord hw hpos] at htrace
  change (y : ℚ) = rawSlope x w.sum * (x : ℚ) +
    HV06Restart.offset (AdaptiveRestart.trace w.sum x) at htrace
  rw [rawSlope_eq, hcount] at htrace
  have hformula : (2 : ℚ) ^ w.sum * (y : ℚ) =
      (3 : ℚ) ^ w.length * (x : ℚ) + (wordNumerator w : ℚ) := by
    exact_mod_cast affineWord_formula hw
  apply (div_eq_iff (by positivity : (2 : ℚ) ^ w.sum ≠ 0)).mpr
  field_simp at htrace
  nlinarith only [htrace, hformula]

/-- An actual positive-gap word entirely inside the covered horizon has
the same uniform slope and numerator budget as its actual parity trace. -/
theorem actual_word_affine_budget {n Z B s y : ℕ} {w : List ℕ}
    (hband : GlobalBand n Z ((B : ℝ) / 200))
    (hw : AffineWord w (shortcutStep^[s] n) y)
    (hpos : ∀ a ∈ w, 0 < a) (hsz : s + w.sum ≤ Z) :
    (3 : ℚ) ^ w.length / 2 ^ w.sum ≤ (2 : ℚ) ^ B ∧
      (wordNumerator w : ℚ) / 2 ^ w.sum ≤ (2 : ℚ) ^ B * ((Z : ℚ) + 1) := by
  obtain ⟨hslope, _, hoffset⟩ := subinterval_affine_budget hband hsz
  refine ⟨?_, ?_⟩
  · change rawSlope (shortcutStep^[s] n) w.sum ≤ (2 : ℚ) ^ B at hslope
    simpa only [rawSlope_eq, affineWord_oddCount_exact hw hpos] using hslope
  · rw [affineWord_numerator_eq_trace_offset hw hpos]
    exact hoffset

end CollatzConjecture.HV06GoodCut
