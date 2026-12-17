import Mathlib
import Collatz.Community.Ledger.FloorChain

/-!
# Floor escape is an intersection + restricted-sum floor transfer

Follow-up to landed `F34FloorIdentities.lean`
(lean-00a8b17b3e5d: `F3 = S1 + gain12 + S3`, `F4 = F3 + S4`)
and `FloorChain.lean` (lean-42c8c506f374), formalizing two
paper statements with named consumers on the persistence route:

(a) Escape intersection (thinking-b note n-1beca04aae §1,
    think-ea7439314b25): every floor component is nonnegative,
    so `F3 = 0` iff `S1 = gain12 = S3 = 0` simultaneously,
    `F4 = 0` iff additionally `S4 = 0`, and likewise
    `F' = Lambda + gain12 + S3 = 0` iff all three vanish.
    Sequence form: for nonnegative component sequences,
    the floor tends to `0` iff every component tends to `0`
    (`sum3_tendsto_zero_iff`, `sum4_tendsto_zero_iff`).
    A channel list is a list of simultaneous requirements,
    not a menu.

(b) Restricted-sum floor transfer (compute-b note
    n-04cff54626: `F4(m ≤ 6)` is 93.6/92.9% of `F4` at
    T16/T20, the widest-margin restricted scalar; coordinator
    persistence budget n-c201d4bd0f): for a nonnegative
    summand, the sum over a filtered subset (e.g. bounded
    height `m i ≤ 6`) is at most the total, the total splits
    exactly as restricted + tail, a floor `c` on the
    restricted sum is a floor `c` on the total, and a floor
    `c` on the total with tail `≤ ε` gives restricted
    `≥ c - ε`.

(c) `S4 = 0` (hence `F4 = F3`) when no node is a
    fourth-differ node (n-1beca04aae §2(d): in the
    application `S4` is supported only on `v = 0` keys;
    here the support condition is the explicit hypothesis
    that no `db i = 3 ∧ P i` node exists).

Component nonnegativity hypotheses are explicit wherever
used; `contractionSum_nonneg_of_s_nonneg` and
`gain12_nonneg_of_L_nonneg` discharge them from pointwise
`s ≥ 0` / `L ≥ 0`. Not claimed: census values, uniform
positivity of any floor over restarts, `Lambda ≤ S1`
(false per key), Sigma realizability, S cover / StepOnS,
pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.F34FloorIdentities

open CollatzConjecture.FPrimeTelescoping
open CollatzConjecture.CapFloorGeneral
open Filter Topology

variable {ι : Type*}

/-- Contraction sums are nonnegative when `s ≥ 0` on the
layer's differ nodes. -/
theorem contractionSum_nonneg_of_s_nonneg {nodes : Finset ι}
    {s : ι → ℝ} {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hs : ∀ i ∈ nodes, P i → 0 ≤ s i) (k : ℕ) :
    0 ≤ contractionSum nodes s db P k := by
  rw [contractionSum, layerSum]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  exact hs i hi'.1 hi'.2.2

/-- `gain12 ≥ 0` when every local loss is nonnegative
(it is the `db = 1` layer loss). -/
theorem gain12_nonneg_of_L_nonneg {nodes : Finset ι}
    {L : ι → ℝ} {db : ι → ℕ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i) :
    0 ≤ gain12 nodes L db := by
  rw [gain12_eq_layer]
  exact layerLoss_nonneg hL 1

/-- (a) `F3 = 0` iff `S1`, `gain12` and `S3` all vanish,
given each component nonnegative. -/
theorem F3_eq_zero_iff {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hS1 : 0 ≤ contractionSum nodes s db P 0)
    (hgain : 0 ≤ gain12 nodes L db)
    (hS3 : 0 ≤ contractionSum nodes s db P 2) :
    F3 nodes L s db P = 0 ↔
      contractionSum nodes s db P 0 = 0
        ∧ gain12 nodes L db = 0
        ∧ contractionSum nodes s db P 2 = 0 := by
  rw [F3]
  constructor
  · intro h
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    ring

/-- (a) `F4 = 0` iff `S1`, `gain12`, `S3` and `S4` all
vanish, given each component nonnegative. -/
theorem F4_eq_zero_iff {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hS1 : 0 ≤ contractionSum nodes s db P 0)
    (hgain : 0 ≤ gain12 nodes L db)
    (hS3 : 0 ≤ contractionSum nodes s db P 2)
    (hS4 : 0 ≤ contractionSum nodes s db P 3) :
    F4 nodes L s db P = 0 ↔
      contractionSum nodes s db P 0 = 0
        ∧ gain12 nodes L db = 0
        ∧ contractionSum nodes s db P 2 = 0
        ∧ contractionSum nodes s db P 3 = 0 := by
  rw [F4, F3]
  constructor
  · intro h
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    ring

/-- (a) `F' = Lambda + gain12 + S3 = 0` iff all three
components vanish, given each nonnegative. `Lambda` is an
explicit real; no relation between `Lambda` and `S1` is
asserted. -/
theorem fprime_eq_zero_iff {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    {Lambda : ℝ}
    (hLambda : 0 ≤ Lambda)
    (hgain : 0 ≤ gain12 nodes L db)
    (hS3 : 0 ≤ s3Sum nodes s db P) :
    Lambda + gain12 nodes L db + s3Sum nodes s db P = 0 ↔
      Lambda = 0 ∧ gain12 nodes L db = 0
        ∧ s3Sum nodes s db P = 0 := by
  constructor
  · intro h
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    ring

/-- (a), sequence form: a sum of three nonnegative
sequences tends to `0` iff each component does. Applied
with `(S1, gain12, S3)` this is `F3 → 0` iff all three
escape channels close simultaneously; with
`(Lambda, gain12, S3)` it is the same for `F'`. -/
theorem sum3_tendsto_zero_iff {a b c : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) :
    Tendsto (fun n => a n + b n + c n) atTop (𝓝 0) ↔
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0)
        ∧ Tendsto c atTop (𝓝 0) := by
  constructor
  · intro h
    refine ⟨squeeze_zero ha (fun n => by
      have := hb n; have := hc n; linarith) h,
      squeeze_zero hb (fun n => by
        have := ha n; have := hc n; linarith) h,
      squeeze_zero hc (fun n => by
        have := ha n; have := hb n; linarith) h⟩
  · rintro ⟨h1, h2, h3⟩
    have := (h1.add h2).add h3
    simpa using this

/-- (a), sequence form for `F4`: a sum of four nonnegative
sequences tends to `0` iff each component does. -/
theorem sum4_tendsto_zero_iff {a b c d : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (hd : ∀ n, 0 ≤ d n) :
    Tendsto (fun n => a n + b n + c n + d n) atTop (𝓝 0) ↔
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0)
        ∧ Tendsto c atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) := by
  have h3 := sum3_tendsto_zero_iff
    (a := fun n => a n + b n + c n) (b := d) (c := fun _ => 0)
    (fun n => by
      have := ha n; have := hb n; have := hc n; linarith)
    hd (fun _ => le_rfl)
  constructor
  · intro h
    have h' : Tendsto (fun n => (a n + b n + c n) + d n + 0)
        atTop (𝓝 0) := by simpa using h
    obtain ⟨habc, hd', -⟩ := h3.mp h'
    obtain ⟨ha', hb', hc'⟩ :=
      (sum3_tendsto_zero_iff ha hb hc).mp habc
    exact ⟨ha', hb', hc', hd'⟩
  · rintro ⟨ha', hb', hc', hd'⟩
    have habc : Tendsto (fun n => a n + b n + c n) atTop (𝓝 0) :=
      (sum3_tendsto_zero_iff ha hb hc).mpr ⟨ha', hb', hc'⟩
    have h' := h3.mpr ⟨habc, hd', tendsto_const_nhds⟩
    simpa using h'

/-- (b) The restricted sum over a filtered subset is at
most the total, for a nonnegative summand. In the
application the filter is bounded height `m i ≤ 6`. -/
theorem restricted_sum_le_total {nodes : Finset ι}
    {f : ι → ℝ} {p : ι → Prop} [DecidablePred p]
    (hf : ∀ i ∈ nodes, 0 ≤ f i) :
    ∑ i ∈ nodes.filter p, f i ≤ ∑ i ∈ nodes, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset p nodes)
    (fun i hi _ => hf i hi)

/-- (b) Exact split: total = restricted + tail. -/
theorem total_eq_restricted_add_tail {nodes : Finset ι}
    {f : ι → ℝ} {p : ι → Prop} [DecidablePred p] :
    ∑ i ∈ nodes, f i
      = (∑ i ∈ nodes.filter p, f i)
        + ∑ i ∈ nodes.filter (fun i => ¬ p i), f i :=
  (Finset.sum_filter_add_sum_filter_not nodes p f).symm

/-- (b) A floor `c` on the restricted sum is a floor `c`
on the total: bounded-height persistence implies total
persistence at the same constant. -/
theorem floor_of_restricted_floor {nodes : Finset ι}
    {f : ι → ℝ} {p : ι → Prop} [DecidablePred p] {c : ℝ}
    (hf : ∀ i ∈ nodes, 0 ≤ f i)
    (hc : c ≤ ∑ i ∈ nodes.filter p, f i) :
    c ≤ ∑ i ∈ nodes, f i :=
  le_trans hc (restricted_sum_le_total hf)

/-- (b) Converse direction with a tail bound: a floor `c`
on the total with tail `≤ ε` gives restricted `≥ c - ε`. -/
theorem restricted_floor_of_total_floor_tail_le
    {nodes : Finset ι} {f : ι → ℝ} {p : ι → Prop}
    [DecidablePred p] {c ε : ℝ}
    (hc : c ≤ ∑ i ∈ nodes, f i)
    (hε : ∑ i ∈ nodes.filter (fun i => ¬ p i), f i ≤ ε) :
    c - ε ≤ ∑ i ∈ nodes.filter p, f i := by
  have hsplit := total_eq_restricted_add_tail
    (nodes := nodes) (f := f) (p := p)
  rw [hsplit] at hc
  linarith

/-- (c) `S4 = 0` when no node is a fourth-differ node. -/
theorem s4_eq_zero_of_no_fourth {nodes : Finset ι}
    {s : ι → ℝ} {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (h : ∀ i ∈ nodes, ¬ (db i = 3 ∧ P i)) :
    contractionSum nodes s db P 3 = 0 := by
  rw [contractionSum, layerSum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  exact absurd ⟨hi'.2.1, hi'.2.2⟩ (h i hi'.1)

/-- (c) Hence `F4 = F3` when no node is a fourth-differ
node: the `S4` advantage is exactly the fourth-differ
reach, nothing else. -/
theorem F4_eq_F3_of_no_fourth {nodes : Finset ι}
    {L s : ι → ℝ} {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (h : ∀ i ∈ nodes, ¬ (db i = 3 ∧ P i)) :
    F4 nodes L s db P = F3 nodes L s db P := by
  rw [F4, s4_eq_zero_of_no_fourth h, add_zero]

#print axioms contractionSum_nonneg_of_s_nonneg
#print axioms gain12_nonneg_of_L_nonneg
#print axioms F3_eq_zero_iff
#print axioms F4_eq_zero_iff
#print axioms fprime_eq_zero_iff
#print axioms sum3_tendsto_zero_iff
#print axioms sum4_tendsto_zero_iff
#print axioms restricted_sum_le_total
#print axioms total_eq_restricted_add_tail
#print axioms floor_of_restricted_floor
#print axioms restricted_floor_of_total_floor_tail_le
#print axioms s4_eq_zero_of_no_fourth
#print axioms F4_eq_F3_of_no_fourth

end CollatzConjecture.F34FloorIdentities
