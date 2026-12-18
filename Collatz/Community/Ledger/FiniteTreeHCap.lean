import Mathlib
import Collatz.Community.Ledger.VaryingFloorIteration

/-!
# Finite-tree H-cap lemma: stopping domination, `R_K ∈ [0,1]`,
# cap-loss monotone in `K` (delegate `lean-9b51a8aaf0b2`)

Source: thinking-b note `n-1d73e561f7` §2–§3. Abstract finite-tree
statement only; no Sigma/census input, no `H-id1..5` item is
asserted, and no scalar floor is proved here.

Model. Nodes are paths `w : List ℕ` from the root `[]`;
`children w : Finset ℕ` is the finite child set of `w` (in the
application the two census children, but nothing below uses the
branching number). `U : List ℕ → ℝ` is the node weight, already
including the edge factor: the child term `U (w ++ [c])` is
`w_c * U(child_c)` of the note, and exit children are instantiated
by `U = 0` on the exit subtree (`retained_eq_zero_of_U_eq_zero`).
The only per-node hypothesis is H-step,
`∑ c ∈ children w, U (w ++ [c]) ≤ U w`, with `U ≥ 0`.
`marked : List ℕ → Bool` labels marked/differ nodes (the root's
label is never read).

`retained U children marked r w k` is the stopped frontier weight
with remaining horizon `r` and `k` marked nodes still allowed:
stepping to a marked child consumes one unit of `k`; the node at
which `k` reaches `0` (the `K`-th marked node, inclusive)
contributes `U` once and is not expanded; nodes reaching
remaining horizon `0` contribute `U`. Thus the retained weight at
cap `K`, horizon `L` is `retained U children marked L [] K`,
matching `tau_K = min(step of K-th differ node inclusive, L)` for
every finite `L` (in particular `L ≤ 4`).

Proved in full:
(1) `retained_le` / `retained_nonneg`: for every stopping cap
    `K` and horizon `L`, `0 ≤ retained … L [] K ≤ U []`, so
    `ratioK … L K := retained … L [] K / U [] ∈ [0,1]`
    (`ratioK_mem`) when `U [] > 0`, and
    `capLossK … L K := 1 - ratioK … L K ∈ [0,1]`
    (`capLossK_mem`). Further evolution is dominated nodewise:
    `full_le_retained` (the full depth-`L` frontier weight is
    `≤` the retained weight at every cap), and a cap `K ≥ L`
    never binds: `retained_eq_full_of_le`.
(2) `retained_succ_le` / `antitone_retained`: retained weight is
    antitone in `K` (this is `tau_K` nondecreasing in `K`, in
    frontier-weight form), hence `ratioK` is antitone and
    `capLossK` is monotone in `K` (`capLossK_mono`).
(3) Root-law averaging, `U`-weighted form. For a finite root set
    `s`, root weights `a i ≥ 0`, retained weights `b i` with
    `0 ≤ b i ≤ a i`, total `Utot = ∑ i ∈ s, a i > 0`, law
    `mu i = a i / Utot` (the `U`-weighted law `mu_n` of the note;
    this same-law point is essential — with an unweighted law the
    identity below is false in general) and per-root ratio
    `R i = b i / a i`: `capAvg s a b := ∑ i ∈ s, mu i * (1 - R i)`
    satisfies `capAvg ∈ [0,1]` (`capAvg_mem`),
    `∑ i ∈ s, b i = (1 - capAvg s a b) * Utot`
    (`sum_retained_eq`), and `capAvg` is monotone in the cap
    when `b` is pointwise antitone in `K` (`capAvg_mono`).
    Roots with `a i = 0` contribute `0` throughout (`b i = 0` is
    forced by the bounds), so no per-root positivity is needed.
(4) Merger-identification form: `merger_le` — a chain of
    identifications/removals `w 0, w 1, …, w n` each not
    increasing total weight ends at `w n ≤ w 0`; applied with
    `w 0` the retained weight, true frontier weight obtained
    this way is `≤` retained weight at every cap `K`.
    `hcap_of_hid` packages the corollary with `H-id1..5`
    (restart = true frontier, key sufficiency, merger
    domination, exit truth, alive support; note §3) as five
    explicit `Prop` hypotheses plus an explicit bridge
    hypothesis `H1 → … → H5 → trueNext ≤ ∑ i ∈ s, b i`: none of
    `H1..H5` is asserted, and the conclusion is the STEP form
    `trueNext ≤ (1 - capAvg s a b) * Utot` with
    `capAvg s a b ∈ [0,1]`, exactly the factor form consumed by
    landed `VaryingFloorIteration` (`F ∈ [0,1]`,
    `U (n+1) ≤ (1 - F n) * U n`); `tendsto_zero_of_hcap_step`
    is that consumer corollary under a divergent floor-sum.
    Absorbing zero is separate: `absorbing_zero` — if
    `Utot = 0` then every `a i` and `b i` is `0`, and any
    `trueNext ≤ ∑ i ∈ s, b i` satisfies `trueNext ≤ 0`.

Not claimed: any `H-id1..5` item, H-step for the actual Sigma+
child ratios, a scalar floor (`F'`/`Lambda_k`/`F4(m≤6)`),
census values, S cover / StepOnS, pointwise `Q(B)`, callbacks,
ChartAsk.
-/

namespace CollatzConjecture.FiniteTreeHCap

open Filter Topology
open CollatzConjecture.VaryingFloorIteration

/-- Stopped frontier (retained) weight: remaining horizon `r`,
current node `w`, `k` marked nodes still allowed. A marked child
consumes one unit of `k`; reaching `k = 0` stops at that node
(inclusive). -/
def retained (U : List ℕ → ℝ) (children : List ℕ → Finset ℕ)
    (marked : List ℕ → Bool) : ℕ → List ℕ → ℕ → ℝ
  | 0, w, _ => U w
  | _ + 1, w, 0 => U w
  | r + 1, w, k + 1 =>
      ∑ c ∈ children w,
        retained U children marked r (w ++ [c])
          (if marked (w ++ [c]) then k else k + 1)

/-- Full frontier weight at remaining horizon `r` (no cap). -/
def full (U : List ℕ → ℝ) (children : List ℕ → Finset ℕ) :
    ℕ → List ℕ → ℝ
  | 0, w => U w
  | r + 1, w => ∑ c ∈ children w, full U children r (w ++ [c])

variable {U : List ℕ → ℝ} {children : List ℕ → Finset ℕ}
  {marked : List ℕ → Bool}

/-- (1) Stopping domination: retained weight never exceeds the
node weight, for every horizon and cap. -/
theorem retained_le
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      retained U children marked r w k ≤ U w := by
  intro r
  induction r with
  | zero => intro w k; simp [retained]
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp [retained]
      | succ k =>
          simp only [retained]
          exact le_trans
            (Finset.sum_le_sum fun c _ => ih _ _) (hstep w)

/-- The full frontier weight never exceeds the node weight. -/
theorem full_le
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ), full U children r w ≤ U w := by
  intro r
  induction r with
  | zero => intro w; simp [full]
  | succ r ih =>
      intro w
      simp only [full]
      exact le_trans
        (Finset.sum_le_sum fun c _ => ih _) (hstep w)

/-- Nonnegativity of retained weight. -/
theorem retained_nonneg (hUnn : ∀ w, 0 ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      0 ≤ retained U children marked r w k := by
  intro r
  induction r with
  | zero => intro w k; simp only [retained]; exact hUnn w
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp only [retained]; exact hUnn w
      | succ k =>
          simp only [retained]
          exact Finset.sum_nonneg fun c _ => ih _ _

/-- (1), further evolution: the full frontier weight is below
the retained weight at every cap, nodewise. -/
theorem full_le_retained
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      full U children r w ≤ retained U children marked r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [full, retained]
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          simp only [retained]
          exact full_le hstep (r + 1) w
      | succ k =>
          simp only [full, retained]
          exact Finset.sum_le_sum fun c _ => ih _ _

/-- A cap at least the remaining horizon never binds. -/
theorem retained_eq_full_of_le :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ), r ≤ k →
      retained U children marked r w k = full U children r w := by
  intro r
  induction r with
  | zero => intro w k _; simp [retained, full]
  | succ r ih =>
      intro w k hk
      cases k with
      | zero => omega
      | succ k =>
          simp only [retained, full]
          refine Finset.sum_congr rfl fun c _ => ?_
          exact ih _ _ (by split <;> omega)

/-- Exit subtrees contribute nothing: `U w = 0` forces every
retained weight below `w` to be `0`. -/
theorem retained_eq_zero_of_U_eq_zero
    (hUnn : ∀ w, 0 ≤ U w)
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ), U w = 0 →
      retained U children marked r w k = 0 := by
  intro r
  induction r with
  | zero => intro w k hw; simp [retained, hw]
  | succ r ih =>
      intro w k hw
      cases k with
      | zero => simp [retained, hw]
      | succ k =>
          have hsum0 : ∑ c ∈ children w, U (w ++ [c]) = 0 :=
            le_antisymm (by have h := hstep w; rw [hw] at h; exact h)
              (Finset.sum_nonneg fun c _ => hUnn _)
          have hchild : ∀ c ∈ children w, U (w ++ [c]) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg
              (fun c _ => hUnn _)).mp hsum0
          simp only [retained]
          exact Finset.sum_eq_zero fun c hc => ih _ _ (hchild c hc)

/-- (2) One more allowed marked node only tightens the retained
weight. -/
theorem retained_succ_le
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      retained U children marked r w (k + 1)
        ≤ retained U children marked r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [retained]
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          simp only [retained]
          exact retained_le hstep (r + 1) w 1
      | succ k =>
          simp only [retained]
          refine Finset.sum_le_sum fun c _ => ?_
          cases marked (w ++ [c]) <;> simp only [Bool.false_eq_true,
            ite_true, ite_false] <;> exact ih _ _

/-- (2), packaged: retained weight is antitone in the cap `K`. -/
theorem antitone_retained
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w)
    (L : ℕ) (w : List ℕ) :
    Antitone (fun K => retained U children marked L w K) :=
  antitone_nat_of_succ_le
    (fun K => retained_succ_le hstep L w K)

/-- Per-root retained ratio `R_K = E[U_{tau_K}] / U(root)`. -/
noncomputable def ratioK (U : List ℕ → ℝ)
    (children : List ℕ → Finset ℕ) (marked : List ℕ → Bool)
    (L K : ℕ) : ℝ :=
  retained U children marked L [] K / U []

/-- Per-root cap loss `1 - R_K`. -/
noncomputable def capLossK (U : List ℕ → ℝ)
    (children : List ℕ → Finset ℕ) (marked : List ℕ → Bool)
    (L K : ℕ) : ℝ :=
  1 - ratioK U children marked L K

/-- (1) `R_K ∈ [0,1]` for every cap `K` and horizon `L`. -/
theorem ratioK_mem (hUnn : ∀ w, 0 ≤ U w)
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w)
    (hroot : 0 < U []) (L K : ℕ) :
    0 ≤ ratioK U children marked L K
      ∧ ratioK U children marked L K ≤ 1 := by
  unfold ratioK
  constructor
  · exact div_nonneg (retained_nonneg hUnn L [] K) hroot.le
  · rw [div_le_one hroot]
    exact retained_le hstep L [] K

/-- (1) `capLossK ∈ [0,1]` for every cap `K` and horizon `L`. -/
theorem capLossK_mem (hUnn : ∀ w, 0 ≤ U w)
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w)
    (hroot : 0 < U []) (L K : ℕ) :
    0 ≤ capLossK U children marked L K
      ∧ capLossK U children marked L K ≤ 1 := by
  have h := ratioK_mem (marked := marked) hUnn hstep hroot L K
  unfold capLossK
  constructor <;> linarith

/-- (2) Cap loss is monotone (nondecreasing) in the cap `K`. -/
theorem capLossK_mono (_hUnn : ∀ w, 0 ≤ U w)
    (hstep : ∀ w, ∑ c ∈ children w, U (w ++ [c]) ≤ U w)
    (hroot : 0 < U []) (L : ℕ) :
    Monotone (fun K => capLossK U children marked L K) := by
  intro K₁ K₂ hK
  have hret := antitone_retained (marked := marked) hstep L [] hK
  unfold capLossK ratioK
  have hdiv : retained U children marked L [] K₂ / U []
      ≤ retained U children marked L [] K₁ / U [] :=
    div_le_div_of_nonneg_right hret hroot.le
  linarith

section Averaging

variable {ι : Type*} {s : Finset ι} {a b : ι → ℝ}

/-- `U`-weighted average cap loss over a finite root set:
`∑ i ∈ s, (a i / Utot) * (1 - b i / a i)` with
`Utot = ∑ i ∈ s, a i`. The law is the `U`-weighted law; with an
unweighted law the identity `sum_retained_eq` is false in
general. -/
noncomputable def capAvg (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (a i / ∑ j ∈ s, a j) * (1 - b i / a i)

/-- (3) Averaging identity: total retained weight is exactly
`(1 - capAvg) * Utot`, no inequality lost in averaging. -/
theorem sum_retained_eq (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ a i)
    (htot : 0 < ∑ i ∈ s, a i) :
    ∑ i ∈ s, b i
      = (1 - capAvg s a b) * ∑ i ∈ s, a i := by
  have hcap : capAvg s a b * ∑ i ∈ s, a i
      = ∑ i ∈ s, (a i - b i) := by
    unfold capAvg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hai : a i = 0
    · have hbi : b i = 0 :=
        le_antisymm (by have h := (hb i hi).2; rw [hai] at h; exact h)
          (hb i hi).1
      simp [hai, hbi]
    · field_simp
  have hsum : ∑ i ∈ s, (a i - b i)
      = ∑ i ∈ s, a i - ∑ i ∈ s, b i :=
    Finset.sum_sub_distrib _ _
  linarith [hcap, hsum]

/-- (3) The averaged cap loss lies in `[0,1]` under any
`U`-weighted root law. -/
theorem capAvg_mem (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ a i)
    (htot : 0 < ∑ i ∈ s, a i) :
    0 ≤ capAvg s a b ∧ capAvg s a b ≤ 1 := by
  have hterm : ∀ i ∈ s,
      0 ≤ (a i / ∑ j ∈ s, a j) * (1 - b i / a i)
        ∧ (a i / ∑ j ∈ s, a j) * (1 - b i / a i)
          ≤ a i / ∑ j ∈ s, a j := by
    intro i hi
    by_cases hai : a i = 0
    · simp [hai]
    · have hapos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
      have hratio : 0 ≤ b i / a i ∧ b i / a i ≤ 1 :=
        ⟨div_nonneg (hb i hi).1 hapos.le,
          by rw [div_le_one hapos]; exact (hb i hi).2⟩
      have hmu : 0 ≤ a i / ∑ j ∈ s, a j :=
        div_nonneg (ha i hi) htot.le
      constructor
      · exact mul_nonneg hmu (by linarith)
      · calc (a i / ∑ j ∈ s, a j) * (1 - b i / a i)
            ≤ (a i / ∑ j ∈ s, a j) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) hmu
          _ = a i / ∑ j ∈ s, a j := mul_one _
  have hmusum : ∑ i ∈ s, a i / ∑ j ∈ s, a j = 1 := by
    rw [← Finset.sum_div]
    exact div_self htot.ne'
  constructor
  · unfold capAvg
    exact Finset.sum_nonneg fun i hi => (hterm i hi).1
  · unfold capAvg
    calc ∑ i ∈ s, (a i / ∑ j ∈ s, a j) * (1 - b i / a i)
        ≤ ∑ i ∈ s, a i / ∑ j ∈ s, a j :=
          Finset.sum_le_sum fun i hi => (hterm i hi).2
      _ = 1 := hmusum

/-- (3) Averaged cap loss is monotone in the cap when retained
weight is pointwise antitone in `K`. -/
theorem capAvg_mono (ha : ∀ i ∈ s, 0 ≤ a i)
    (htot : 0 < ∑ i ∈ s, a i)
    {bK : ℕ → ι → ℝ}
    (hbK : ∀ i ∈ s, Antitone (fun K => bK K i)) :
    Monotone (fun K => capAvg s a (bK K)) := by
  intro K₁ K₂ hK
  unfold capAvg
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hai : a i = 0
  · simp [hai]
  · have hapos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
    have hmu : 0 ≤ a i / ∑ j ∈ s, a j :=
      div_nonneg (ha i hi) htot.le
    have hdiv : bK K₂ i / a i ≤ bK K₁ i / a i :=
      div_le_div_of_nonneg_right (hbK i hi hK) hapos.le
    exact mul_le_mul_of_nonneg_left (by linarith) hmu

/-- Absorbing zero, stated separately: total root weight `0`
forces every root and retained weight to be `0`, and any true
next weight dominated by total retained weight is `≤ 0`. -/
theorem absorbing_zero (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ a i)
    (htot : ∑ i ∈ s, a i = 0) {trueNext : ℝ}
    (htrue : trueNext ≤ ∑ i ∈ s, b i) :
    (∀ i ∈ s, a i = 0 ∧ b i = 0) ∧ trueNext ≤ 0 := by
  have hai : ∀ i ∈ s, a i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg ha).mp htot
  refine ⟨fun i hi => ⟨hai i hi, ?_⟩, ?_⟩
  · exact le_antisymm (by have h := (hb i hi).2; rw [hai i hi] at h; exact h)
      (hb i hi).1
  · refine le_trans htrue ?_
    rw [Finset.sum_eq_zero fun i hi =>
      le_antisymm (by have h := (hb i hi).2; rw [hai i hi] at h; exact h)
        (hb i hi).1]

end Averaging

/-- (4) Merger-identification chain: identifications/removals
each not increasing total weight end below the start. Applied
with `w 0` the retained weight at cap `K`, true frontier weight
obtained this way is `≤` retained weight for every `K`. -/
theorem merger_le {w : ℕ → ℝ} {n : ℕ}
    (hstep : ∀ i, i < n → w (i + 1) ≤ w i) :
    w n ≤ w 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      exact le_trans (hstep n (Nat.lt_succ_self n))
        (ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi)))

section HId

variable {ι : Type*} {s : Finset ι} {a b : ι → ℝ}

/-- (4) H-cap corollary with `H-id1..5` as explicit hypotheses.
`H1` restart = true frontier, `H2` key sufficiency, `H3` merger
domination, `H4` exit truth, `H5` alive support (note
`n-1d73e561f7` §3): none is asserted here; the bridge hypothesis
says they together identify true next weight as dominated by
total retained weight. Conclusion is the STEP form consumed by
`VaryingFloorIteration`, with the cap factor in `[0,1]`. -/
theorem hcap_of_hid (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ a i)
    (htot : 0 < ∑ i ∈ s, a i)
    {H1 H2 H3 H4 H5 : Prop} (h1 : H1) (h2 : H2) (h3 : H3)
    (h4 : H4) (h5 : H5)
    {trueNext : ℝ}
    (hbridge : H1 → H2 → H3 → H4 → H5 →
      trueNext ≤ ∑ i ∈ s, b i) :
    trueNext ≤ (1 - capAvg s a b) * ∑ i ∈ s, a i
      ∧ 0 ≤ capAvg s a b ∧ capAvg s a b ≤ 1 := by
  refine ⟨?_, capAvg_mem ha hb htot⟩
  rw [← sum_retained_eq ha hb htot]
  exact hbridge h1 h2 h3 h4 h5

end HId

/-- Consumer corollary: an H-cap STEP bound at every restart
plus a divergent floor-sum gives `U n → 0`, by landed
`VaryingFloorIteration.tendsto_zero_of_sum_tendsto_atTop`.
The floor `F n ≤ capKloss n` matching (cap `K ≥ K_F`) and the
divergent sum are explicit hypotheses, not asserted. -/
theorem tendsto_zero_of_hcap_step {U F capKloss : ℕ → ℝ}
    (hU : ∀ n, 0 ≤ U n)
    (hF : ∀ n, F n ≤ capKloss n)
    (hF01 : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - capKloss n) * U n)
    (hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, F i)
      atTop atTop) :
    Tendsto U atTop (𝓝 0) := by
  refine tendsto_zero_of_sum_tendsto_atTop
    (fun n => (hF01 n).2) hU (fun n => ?_) hsum
  refine le_trans (hstep n) ?_
  refine mul_le_mul_of_nonneg_right ?_ (hU n)
  have h := hF n
  linarith

#print axioms retained_le
#print axioms full_le_retained
#print axioms retained_eq_full_of_le
#print axioms retained_eq_zero_of_U_eq_zero
#print axioms antitone_retained
#print axioms ratioK_mem
#print axioms capLossK_mem
#print axioms capLossK_mono
#print axioms sum_retained_eq
#print axioms capAvg_mem
#print axioms capAvg_mono
#print axioms absorbing_zero
#print axioms merger_le
#print axioms hcap_of_hid
#print axioms tendsto_zero_of_hcap_step

end CollatzConjecture.FiniteTreeHCap
