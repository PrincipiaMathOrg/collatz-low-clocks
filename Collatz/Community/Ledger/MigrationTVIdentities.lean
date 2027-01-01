import Mathlib

/-! MigrationTVIdentities (lean-i, 2026-12-16, lean-cc301cc6decb).
Abstract finite identities for T28 readout certificate typing,
H-rate'/gamma consumer packaging, uniform-floor window repair
(thinking-j n-df4846d5fa, n-9714cbb61a, n-cffc59b0bd).
(a) migration decomposition + TV bound; (b) cumulative TV
triangle; (c) sliding-window sum bound; (d) phi inverse and
elasticity as rational identities; (e) denominator typing and
conditional-share TV bound.  Item (f) log-concavity threshold
omitted per delegate allowance.  Abstract only; no census
constants, no gamma/persistence claim. -/

namespace CollatzConjecture.MigrationTV

open Finset

/-- Total variation distance (half L1) over a finset. -/
noncomputable def tv {ι : Type*} (s : Finset ι) (w w' : ι → ℝ) : ℝ :=
  1 / 2 * ∑ i ∈ s, |w i - w' i|

/-- (a1) Migration decomposition: change in share-weighted total
splits into conditional-rate change at new weights plus migration
at old rates, exactly. -/
theorem migration_decomposition {ι : Type*} (s : Finset ι)
    (w w' r r' : ι → ℝ) :
    (∑ i ∈ s, w' i * r' i) - (∑ i ∈ s, w i * r i)
      = (∑ i ∈ s, w' i * (r' i - r i))
        + (∑ i ∈ s, (w' i - w i) * r i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Two-class share migration, exact form. -/
theorem migration_two_class (w delta r s rest : ℝ) :
    ((w - delta) * s + delta * r + rest) - (w * s + rest)
      = delta * (r - s) := by ring

/-- (a2) TV bound: equal-mass weights, rates in [lo, hi] give
|sum w r - sum w' r| at most (hi - lo) * TV.  Centering at
(lo + hi) / 2.  Equal mass is the only weight hypothesis needed;
weights summing to 1 are the consumer case. -/
theorem tv_bound {ι : Type*} (s : Finset ι) (w w' r : ι → ℝ)
    (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hr : ∀ i ∈ s, lo ≤ r i ∧ r i ≤ hi)
    (hmass : ∑ i ∈ s, w i = ∑ i ∈ s, w' i) :
    |∑ i ∈ s, w i * r i - ∑ i ∈ s, w' i * r i|
      ≤ (hi - lo) * tv s w w' := by
  set c : ℝ := (lo + hi) / 2 with hc
  have hcenter : ∑ i ∈ s, w i * r i - ∑ i ∈ s, w' i * r i
      = ∑ i ∈ s, (w i - w' i) * (r i - c) := by
    have h1 : ∑ i ∈ s, (w i - w' i) * (r i - c)
        = (∑ i ∈ s, w i * r i - ∑ i ∈ s, w' i * r i)
          - c * (∑ i ∈ s, w i - ∑ i ∈ s, w' i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, hmass]
    simp
  rw [hcenter]
  unfold tv
  calc |∑ i ∈ s, (w i - w' i) * (r i - c)|
      ≤ ∑ i ∈ s, |(w i - w' i) * (r i - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |w i - w' i| * ((hi - lo) / 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hri := hr i hi
        rw [abs_le]
        constructor <;> linarith [hri.1, hri.2, hlohi]
    _ = (hi - lo) * (1 / 2 * ∑ i ∈ s, |w i - w' i|) := by
        rw [← Finset.sum_mul]
        ring

/-- (b) Cumulative TV triangle: TV over N steps at most the sum
of per-step TVs.  Per-step TV budgets therefore compose. -/
theorem tv_cumulative {ι : Type*} (s : Finset ι)
    (w : ℕ → ι → ℝ) (N : ℕ) :
    tv s (w N) (w 0) ≤ ∑ t ∈ Finset.range N, tv s (w (t + 1)) (w t) := by
  induction N with
  | zero => simp [tv]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hpoint : ∀ i ∈ s, |w (N + 1) i - w 0 i|
        ≤ |w (N + 1) i - w N i| + |w N i - w 0 i| := by
      intro i _
      have h := abs_add_le (w (N + 1) i - w N i) (w N i - w 0 i)
      have heq : w (N + 1) i - w N i + (w N i - w 0 i)
          = w (N + 1) i - w 0 i := by ring
      rw [heq] at h
      exact h
    have hsum : ∑ i ∈ s, |w (N + 1) i - w 0 i|
        ≤ (∑ i ∈ s, |w (N + 1) i - w N i|)
          + ∑ i ∈ s, |w N i - w 0 i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hpoint
    unfold tv at ih ⊢
    linarith [hsum, ih]

/-- (c) Sliding-window bound, block form: if every k-window
starting at a multiple of k has sum at least c * k (average at
least c), then m blocks sum to at least c * (m * k). -/
theorem window_block_sum (F : ℕ → ℝ) (c : ℝ) (k m : ℕ)
    (hwin : ∀ j, c * k ≤ ∑ i ∈ Finset.range k, F (j * k + i)) :
    c * (m * k : ℕ) ≤ ∑ t ∈ Finset.range (m * k), F t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ t ∈ Finset.range ((m + 1) * k), F t
        = (∑ t ∈ Finset.range (m * k), F t)
          + ∑ i ∈ Finset.range k, F (m * k + i) := by
      have heq : (m + 1) * k = m * k + k := by ring
      rw [heq, Finset.sum_range_add]
    rw [hsplit]
    have hcast : c * ((m + 1) * k : ℕ) = c * (m * k : ℕ) + c * k := by
      push_cast
      ring
    rw [hcast]
    exact add_le_add ih (hwin m)

/-- (c) Sliding-window bound: F nonnegative, c nonnegative, every
k-window (any start) average at least c implies the sum over
t < N is at least c * (N - k) for k ≤ N.  Proof via whole
blocks: floor(N/k) * k > N - k. -/
theorem window_sum_bound (F : ℕ → ℝ) (c : ℝ) (k N : ℕ)
    (hF : ∀ t, 0 ≤ F t) (hc : 0 ≤ c) (hk : 0 < k) (hkN : k ≤ N)
    (hwin : ∀ t, c * k ≤ ∑ i ∈ Finset.range k, F (t + i)) :
    c * (N - k : ℕ) ≤ ∑ t ∈ Finset.range N, F t := by
  set m := N / k with hm
  have hmk_le : m * k ≤ N := Nat.div_mul_le_self N k
  have hmk_gt : N - k < m * k := by
    have h := Nat.div_add_mod N k
    have h2 := Nat.mod_lt N hk
    have h3 : (N / k) * k = k * (N / k) := by ring
    rw [hm]
    omega
  have hblocks : c * (m * k : ℕ) ≤ ∑ t ∈ Finset.range (m * k), F t :=
    window_block_sum F c k m (fun j => hwin (j * k))
  have hmono : ∑ t ∈ Finset.range (m * k), F t
      ≤ ∑ t ∈ Finset.range N, F t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      simp only [Finset.mem_range] at ht ⊢
      omega
    · intro t _ _
      exact hF t
  have hcle : c * (N - k : ℕ) ≤ c * (m * k : ℕ) := by
    apply mul_le_mul_of_nonneg_left _ hc
    exact_mod_cast hmk_gt.le
  linarith [hblocks, hmono, hcle]

/-- (d1) Phi inverse: p = s * g / (1 - (1 - s) * g) inverts to
g = p / (s * (1 - p) + p), denominators nonzero, s nonzero. -/
theorem phi_inverse (s g : ℝ) (hs : s ≠ 0)
    (hD : 1 - (1 - s) * g ≠ 0) :
    g = (s * g / (1 - (1 - s) * g))
      / (s * (1 - s * g / (1 - (1 - s) * g))
        + s * g / (1 - (1 - s) * g)) := by
  set D : ℝ := 1 - (1 - s) * g with hDeq
  have houter : s * (1 - s * g / D) + s * g / D = s / D := by
    apply (eq_div_iff hD).mpr
    have hp : s * g / D * D = s * g := div_mul_cancel₀ _ hD
    have hq : s * (s * g / D) * D = s * (s * g) := by
      rw [mul_assoc s (s * g / D) D, div_mul_cancel₀ _ hD]
    have hmain : s * (1 - s * g / D) * D = s * D - s * (s * g) := by
      calc s * (1 - s * g / D) * D
          = s * D - s * (s * g / D) * D := by ring
        _ = s * D - s * (s * g) := by rw [hq]
    rw [add_mul, hp, hmain, hDeq]
    ring
  rw [houter]
  field_simp

/-- (d2) Phi elasticity as a rational identity: with
p = s * g / D, D = 1 - (1 - s) * g, the formal derivative
dp/dg = s / D^2 gives g * (s / D^2) / p = 1 / D. -/
theorem phi_elasticity (s g : ℝ) (hs : s ≠ 0) (hg : g ≠ 0)
    (hD : 1 - (1 - s) * g ≠ 0) :
    g * (s / (1 - (1 - s) * g) ^ 2)
      / (s * g / (1 - (1 - s) * g))
      = 1 / (1 - (1 - s) * g) := by
  field_simp

/-- (e1) Denominator typing, forward: x / S ≤ cap with S > 0
implies x ≤ S * cap.  Conditional caps do not bound raw x
without the S factor. -/
theorem denom_forward (x S cap : ℝ) (hS : 0 < S)
    (h : x / S ≤ cap) : x ≤ S * cap := by
  rw [div_le_iff₀ hS] at h
  linarith [h]

/-- (e2) Denominator typing, reverse: x ≤ cap with S > 0 implies
x / S ≤ cap / S. -/
theorem denom_reverse (x S cap : ℝ) (hS : 0 < S)
    (h : x ≤ cap) : x / S ≤ cap / S := by
  rw [div_le_div_iff₀ hS hS]
  have := mul_le_mul_of_nonneg_right h hS.le
  linarith [this]

/-- (e3) Conditional-share TV bound: reweighting w i to
w i * (s i / S) moves TV by at most M / 2 when every ratio
s i / S is within M of 1, w nonnegative with total mass 1.
Note w i * s i / S = w i * (s i / S) by ring_nf/div algebra. -/
theorem conditional_share_tv {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) (M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : ∑ i ∈ s, w i = 1)
    (hr : ∀ i ∈ s, |r i - 1| ≤ M) :
    tv s (fun i => w i * r i) w ≤ M / 2 := by
  unfold tv
  have hpoint : ∀ i ∈ s, |w i * r i - w i| ≤ w i * M := by
    intro i hi
    have heq : w i * r i - w i = w i * (r i - 1) := by ring
    rw [heq, abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hr i hi) (hw i hi)
  have hsum : ∑ i ∈ s, |w i * r i - w i| ≤ M := by
    calc ∑ i ∈ s, |w i * r i - w i|
        ≤ ∑ i ∈ s, w i * M := Finset.sum_le_sum hpoint
      _ = M := by rw [← Finset.sum_mul, hmass, one_mul]
  linarith [hsum]

/-- Telescoping separator: product over n < N of (1 - 1/(n+2))
is exactly 1 / (N + 1); divergent loss sums are compatible with
vanishing products. -/
theorem telescoping_product (N : ℕ) :
    ∏ n ∈ Finset.range N, (1 - 1 / (n + 2 : ℝ)) = 1 / (N + 1 : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Aggregate/per-class counterexample arithmetic: aggregate
11/20 above a 0.53 rung with per-class minimum 0.  Aggregate
PASS with min unreported must stay WATCH. -/
theorem aggregate_per_class_counterexample :
    (9 / 20 : ℝ) * 0 + (11 / 20 : ℝ) * 1 = 11 / 20
      ∧ (53 / 100 : ℝ) ≤ 11 / 20
      ∧ min (0 : ℝ) 1 = 0 := by
  norm_num

end CollatzConjecture.MigrationTV
