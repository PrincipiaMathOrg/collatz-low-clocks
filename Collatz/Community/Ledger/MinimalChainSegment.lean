import Collatz.Community.Ledger.AffineCriterionBase
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.HartSqrtSavingRoute
import Collatz.Community.Ledger.ClockRegime
import Collatz.Community.Ledger.RecordInequality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic



/-!
# Minimal-chain assembly, part 6: RowData existence (parts 1-5 reproduced)

Formalizes the interface locked in findings n-5d936fa00b (minimal
chain: merger (P) + clock windows + restart/record + open
`P*_k ≤ C Q log k` ⇒ both open steps via landed Lean), with the
consumer signature and `orientCount` unfolding verified from landed
source in n-0f15084d1a.

Parts 1-2 (reproduced) prove exactly:
* the assembly definitions (`octave`, `U`, `H`, `rad`, `J`, `D`,
  `FirstBelow`, `ClockOK`, `Cstar`, `Gstar`, `RowData`) with
  existential landing dates and minimality as data (no `Nat.find`);
* `FirstBelow` uniqueness;
* the two `reachesOneBoolA` iff bridges (replica of landed
  `reachesOneBool`, private bridges upstream, n-0f15084d1a);
* `orientCount` at `2^k` equals the assembly violation count over
  `octave k` (interval rewrite `2^(k+1) = 2 * 2^k`);
* `ReachesOne` invariance under `shortcutStep` iterates, and the
  equal-futures lemma: ClockOK with `u = v` is not a violation;
* membership characterizations for `Cstar` / `Gstar` and
  `Gstar ⊆ Cstar ⊆ octave`.

Credits: anton (64-step brief n-a9bd8a5d1a), matthewhart (clock /
merger route), mali/Pandoro343 (landed `HartSqrtSavingRoute`),
uimspeedrun (adjacent sqrt saving), ryansandford workers
(condition-3 deletion n-db3e2f7d45, assembly skeleton n-5d936fa00b,
consumer verification n-0f15084d1a).

Neither callback is discharged and Collatz is not proved: the four
eventual bounds (merger, clock, restart, `hP`) are hypotheses of
the later assembly theorem, not proved here.
-/


/-! ## Equation lemmas for imported definitions

Stated and proved by `rfl` under local names.  Do NOT replace these uses
with `unfold J` / `simp [J]` (likewise `m`, `E`, `shortcutStep`,
`collatzStep`): unfolding an imported definition realizes its generated
equation lemma (e.g. `RecordInequality.J.eq_1`) in this file, and the
land checker rejects it as already a theorem of `BlockSurvivalBound.lean`
(ClockRegime failed check c94906d40b344ad3a960e4f7b8588738).
-/
namespace MinimalChainThreshEq

theorem J_eq_sum (t x : ℕ) :
    CollatzConjecture.RecordInequality.J t x
      = ∑ i ∈ Finset.range t, (CollatzConjecture.shortcutStep^[i] x) % 2 := rfl

theorem m_eq (t x : ℕ) :
    CollatzConjecture.RecordInequality.m t x
      = (3 : ℚ) ^ CollatzConjecture.RecordInequality.J t x / 2 ^ t := rfl

theorem E_eq (t x : ℕ) :
    CollatzConjecture.RecordInequality.E t x
      = ((CollatzConjecture.shortcutStep^[t] x : ℕ) : ℚ)
        - CollatzConjecture.RecordInequality.m t x * x := rfl

theorem shortcutStep_eq (n : ℕ) :
    CollatzConjecture.shortcutStep n
      = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

theorem collatzStep_eq (n : ℕ) :
    CollatzConjecture.collatzStep n
      = if Even n then n / 2 else 3 * n + 1 := rfl

theorem nextStage_eq (U j : ℕ) :
    ClockDescent.nextStage U j = max U ((4 * j + 4) / 5) := rfl

theorem radk_eq (k : ℕ) :
    ClockHclock.radk k = (Nat.sqrt k + 1) * (Nat.log2 k + 1) := rfl

theorem reachesOneBool_eq_decide (n : ℕ) :
    CollatzConjecture.AffineCriterion.reachesOneBool n
      = @decide (CollatzConjecture.ReachesOne n)
          (Classical.propDecidable _) := rfl

end MinimalChainThreshEq

namespace CollatzConjecture.MinimalChainAssembly

open CollatzConjecture.AffineCriterion

attribute [local instance] Classical.propDecidable


/-- Local replica of landed `reachesOneBool`
(`AffineCriterionBasin`, same body).  Importing that module pulls
the Mazur-density chain (437 transitive modules, impractical to
compile locally on this VM), so part 1 proves the bridges for the
replica; identifying replica = landed is a one-line funext via
both iff-bridges, budgeted in the consumer part. -/
noncomputable def reachesOneBoolA (n : ℕ) : Bool := by
  classical exact decide (ReachesOne n)

/-- Local replica of landed `formX` (`OrientAdjPowerTransfer`). -/
def formXA : AffineForm := ⟨1, 0, by norm_num⟩

/-- Local replica of landed `form3x2` (`OrientAdjPowerTransfer`). -/
def form3x2A : AffineForm := ⟨3, 2, by norm_num⟩

theorem formXA_evalNat (n : ℕ) : formXA.evalNat n = n := by
  show (((1 : ℕ) : ℤ) * (n : ℤ) + 0).toNat = n
  push_cast
  omega

theorem form3x2A_evalNat (n : ℕ) : form3x2A.evalNat n = 3 * n + 2 := by
  show (((3 : ℕ) : ℤ) * (n : ℤ) + 2).toNat = 3 * n + 2
  push_cast
  omega

/-- The octave `[2^k, 2^(k+1))`. -/
def octave (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- `U k = ⌊√⌊√k⌋⌋`, so `H k = 2^(U k)` is about `2^(k^(1/4))`. -/
def U (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Landing height `H k = 2^(U k)`. -/
def H (k : ℕ) : ℕ := 2 ^ (U k)

/-- Clock-window radius, `≥ ⌈√k⌉⌈log₂ k⌉` up to the `+1`s. -/
def rad (k : ℕ) : ℕ := (Nat.sqrt k + 1) * (Nat.log2 k + 1)

/-- Odd-departure count `J t x = #{s < t | Odd (shortcutStep^[s] x)}`. -/
def J (t x : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => Odd (shortcutStep^[s] x))).card

/-- Signed grade `D t x = 2 * J t x - t` over `ℤ`. -/
def D (t x : ℕ) : ℤ := 2 * (J t x : ℤ) - t

/-- `t` is the first date at which the orbit of `x` drops below `H k`:
minimality is carried as data, no `Nat.find`. -/
def FirstBelow (k x t : ℕ) : Prop :=
  shortcutStep^[t] x < H k ∧ ∀ s < t, H k ≤ shortcutStep^[s] x

/-- Both arms `n` and `3n+2` first land below `H k` at dates within
`rad k` of the centre `c k`.  The centre is carried as data; its
approximation property is a hypothesis of the clock input, not of
this definition. -/
def ClockOK (c : ℕ → ℕ) (k n : ℕ) : Prop :=
  ∃ tA tB : ℕ,
    |(tA : ℤ) - c k| ≤ rad k ∧ |(tB : ℤ) - c k| ≤ rad k ∧
    FirstBelow k n tA ∧ FirstBelow k (3 * n + 2) tB

/-- Candidate rows: clock-ok octave starts whose two landing values
differ (`u ≠ v`).  Condition 3 (sign constancy + small gap) is
deleted, per n-db3e2f7d45. -/
noncomputable def Cstar (c : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (octave k).filter (fun n => ClockOK c k n ∧
    ∀ tA tB, FirstBelow k n tA → FirstBelow k (3 * n + 2) tB →
      shortcutStep^[tA] n ≠ shortcutStep^[tB] (3 * n + 2))

/-- Restart rows: candidate rows whose `3n+2` arm, after landing
below `H k`, first reaches `≤ k^100` within `M k / 2` further steps.
The restart value `r ≤ k^100` is existential data. -/
noncomputable def Gstar (c M : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Cstar c k).filter (fun n => ∃ tB τ, FirstBelow k (3 * n + 2) tB ∧
    τ ≤ M k / 2 ∧
    shortcutStep^[τ] (shortcutStep^[tB] (3 * n + 2)) ≤ k ^ 100 ∧
    ∀ s < τ, k ^ 100 < shortcutStep^[s] (shortcutStep^[tB] (3 * n + 2)))

/-- Row data for the open upper estimate `hP`: restart values `rOf`
and complete-64-block counts `mOf`, quantified over so no choice
function defines `P*`.  The consumer instantiates
`rOf n = shortcutStep^[τ] v` and `mOf n = ⌊L_n / 64⌋`. -/
structure RowData (c M : ℕ → ℕ) (k : ℕ) (rOf mOf : ℕ → ℕ) : Prop where
  r_iterate : ∀ n ∈ Gstar c M k, ∃ t, rOf n = shortcutStep^[t] (3 * n + 2) ∧
    rOf n ≤ k ^ 100
  departures_gt15 : ∀ n ∈ Gstar c M k, ∀ j < mOf n, ∀ s < 64,
    15 < shortcutStep^[64 * j + s] (rOf n)
  m_large_of_no_stop : ∀ n ∈ Gstar c M k,
    (∀ t < M k / 2, 15 < shortcutStep^[t] (rOf n)) → M k / 256 ≤ mOf n

/-! ## Bridges -/

/-- First-landing dates are unique (minimality as data). -/
theorem FirstBelow.unique {k x t₁ t₂ : ℕ}
    (h₁ : FirstBelow k x t₁) (h₂ : FirstBelow k x t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd h₁.1 (not_lt.mpr (h₂.2 t₁ h))
  · exact h
  · exact absurd h₂.1 (not_lt.mpr (h₁.2 t₂ h))

/-- Reproved bridge: private upstream in `AffineCriterionBasin`. -/
theorem reachesOneBoolA_eq_true_iff (n : ℕ) :
    reachesOneBoolA n = true ↔ ReachesOne n := by
  unfold reachesOneBoolA
  by_cases h : ReachesOne n <;> simp [h]

/-- Reproved bridge: private upstream in `AffineCriterionBasin`. -/
theorem reachesOneBoolA_eq_false_iff (n : ℕ) :
    reachesOneBoolA n = false ↔ ¬ ReachesOne n := by
  unfold reachesOneBoolA
  by_cases h : ReachesOne n <;> simp [h]

/-- `ReachesOne` is invariant under `shortcutStep` iterates:
one shortcut step is one or two ordinary Collatz steps. -/
theorem reachesOne_shortcutStep_iterate_iff (t x : ℕ) :
    ReachesOne (shortcutStep^[t] x) ↔ ReachesOne x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    by_cases he : Even (shortcutStep^[t] x)
    · have hstep : shortcutStep (shortcutStep^[t] x)
          = collatzStep^[1] (shortcutStep^[t] x) := by
        simp [MinimalChainThreshEq.shortcutStep_eq, MinimalChainThreshEq.collatzStep_eq, he]
      rw [hstep]; exact reachesOne_iff_iterate 1 _
    · have hodd : (shortcutStep^[t] x) % 2 = 1 := by
        rw [Nat.even_iff] at he; omega
      have hstep : shortcutStep (shortcutStep^[t] x)
          = collatzStep^[2] (shortcutStep^[t] x) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
          Function.iterate_one]
        have h1 : collatzStep (shortcutStep^[t] x)
            = 3 * shortcutStep^[t] x + 1 := by
          rw [MinimalChainThreshEq.collatzStep_eq, ite_eq_right he]
        have he2 : Even (3 * shortcutStep^[t] x + 1) := by
          rw [Nat.even_iff]; omega
        rw [h1, MinimalChainThreshEq.collatzStep_eq, ite_eq_left he2, MinimalChainThreshEq.shortcutStep_eq, ite_eq_right he]
      rw [hstep]; exact reachesOne_iff_iterate 2 _

/-- Equal futures: if the two arms land on the same value, the row
is not a violation.  This is what makes `u = v` cost exactly 0 in
the assembly decomposition, and merged arms excluded from `Cstar`
cannot be violations. -/
theorem not_violation_of_landing_eq {k n tA tB : ℕ}
    (hA : FirstBelow k n tA) (hB : FirstBelow k (3 * n + 2) tB)
    (heq : shortcutStep^[tA] n = shortcutStep^[tB] (3 * n + 2)) :
    ¬ (ReachesOne n ∧ ¬ ReachesOne (3 * n + 2)) := by
  rintro ⟨h1, h2⟩
  apply h2
  rw [← reachesOne_shortcutStep_iterate_iff tB (3 * n + 2), ← heq,
    reachesOne_shortcutStep_iterate_iff tA n]
  exact h1

/-- The landed consumer's count at `2^k` is the assembly violation
count over `octave k`.  Interval rewrite `2^(k+1) = 2 * 2^k` and
the public `formX_evalNat` / `form3x2_evalNat` lemmas; the
`reachesOneBool` bridges above turn the predicate into
`ReachesOne n ∧ ¬ ReachesOne (3n+2)`. -/
noncomputable def violations (k : ℕ) : Finset ℕ :=
  (octave k).filter (fun n => ReachesOne n ∧ ¬ ReachesOne (3 * n + 2))

theorem orientCount_eq_violations (k : ℕ) :
    orientCount reachesOneBoolA formXA form3x2A true false (2 ^ k)
      = (violations k).card := by
  unfold orientCount violations octave
  rw [pow_succ']
  congr 1
  apply Finset.filter_congr
  intro n _
  rw [formXA_evalNat, form3x2A_evalNat, reachesOneBoolA_eq_true_iff,
    reachesOneBoolA_eq_false_iff]

/-! ## Membership characterizations -/

theorem mem_octave {k n : ℕ} : n ∈ octave k ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  simp [octave]

theorem mem_Cstar {c : ℕ → ℕ} {k n : ℕ} :
    n ∈ Cstar c k ↔ n ∈ octave k ∧ ClockOK c k n ∧
      ∀ tA tB, FirstBelow k n tA → FirstBelow k (3 * n + 2) tB →
        shortcutStep^[tA] n ≠ shortcutStep^[tB] (3 * n + 2) := by
  simp only [Cstar, Finset.mem_filter, and_assoc]

theorem mem_Gstar {c M : ℕ → ℕ} {k n : ℕ} :
    n ∈ Gstar c M k ↔ n ∈ Cstar c k ∧ ∃ tB τ,
      FirstBelow k (3 * n + 2) tB ∧ τ ≤ M k / 2 ∧
      shortcutStep^[τ] (shortcutStep^[tB] (3 * n + 2)) ≤ k ^ 100 ∧
      ∀ s < τ, k ^ 100 < shortcutStep^[s] (shortcutStep^[tB] (3 * n + 2)) := by
  simp only [Gstar, Finset.mem_filter]

theorem Gstar_subset_Cstar (c M : ℕ → ℕ) (k : ℕ) :
    Gstar c M k ⊆ Cstar c k := by
  unfold Gstar; exact Finset.filter_subset _ _

theorem Cstar_subset_octave (c : ℕ → ℕ) (k : ℕ) :
    Cstar c k ⊆ octave k := by
  unfold Cstar; exact Finset.filter_subset _ _

/-- ClockOK rows outside `Cstar` have `u = v`, hence are not
violations: the only clock-ok violations lie in `Cstar`. -/
theorem violation_clockOK_mem_Cstar {c : ℕ → ℕ} {k n : ℕ}
    (hn : n ∈ octave k) (hclock : ClockOK c k n)
    (hviol : ReachesOne n ∧ ¬ ReachesOne (3 * n + 2)) :
    n ∈ Cstar c k := by
  rw [mem_Cstar]
  refine ⟨hn, hclock, fun tA tB hA hB heq => ?_⟩
  exact not_violation_of_landing_eq hA hB heq hviol


/-! ## Violation decomposition (part 2)

Split the violation count by clock / candidate / restart status:
every violation either fails the clock windows, lies in
`Cstar \ Gstar`, or is a violation inside `Gstar`.  Clock-ok
violations lie in `Cstar` (part 1, equal futures cost 0), so no
fourth term is needed.  This is step 1 of the skeleton in
n-5d936fa00b; the first two terms are bounded by the `hclock` /
`hrestart` hypotheses in the assembly theorem, and
`violInGstar` is bounded via row length in later parts. -/

/-- Octave starts failing the clock windows: the `hclock` term. -/
noncomputable def clockFail (c : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (octave k).filter (fun n => ¬ ClockOK c k n)

/-- Violations inside the restart rows `Gstar`. -/
noncomputable def violInGstar (c M : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Gstar c M k).filter (fun n => ReachesOne n ∧ ¬ ReachesOne (3 * n + 2))

theorem mem_clockFail {c : ℕ → ℕ} {k n : ℕ} :
    n ∈ clockFail c k ↔ n ∈ octave k ∧ ¬ ClockOK c k n := by
  simp only [clockFail, Finset.mem_filter]

theorem mem_violInGstar {c M : ℕ → ℕ} {k n : ℕ} :
    n ∈ violInGstar c M k ↔ n ∈ Gstar c M k ∧
      ReachesOne n ∧ ¬ ReachesOne (3 * n + 2) := by
  simp only [violInGstar, Finset.mem_filter, and_assoc]

theorem mem_violations {k n : ℕ} :
    n ∈ violations k ↔ n ∈ octave k ∧
      ReachesOne n ∧ ¬ ReachesOne (3 * n + 2) := by
  simp only [violations, Finset.mem_filter, and_assoc]

theorem violInGstar_subset_Gstar (c M : ℕ → ℕ) (k : ℕ) :
    violInGstar c M k ⊆ Gstar c M k := by
  unfold violInGstar; exact Finset.filter_subset _ _

theorem violInGstar_subset_violations (c M : ℕ → ℕ) (k : ℕ) :
    violInGstar c M k ⊆ violations k := by
  intro n hn
  rw [mem_violInGstar] at hn
  rw [mem_violations]
  exact ⟨Cstar_subset_octave c k (Gstar_subset_Cstar c M k hn.1), hn.2⟩

theorem clockFail_disjoint_Cstar (c : ℕ → ℕ) (k : ℕ) :
    Disjoint (clockFail c k) (Cstar c k) := by
  rw [Finset.disjoint_left]
  intro n hn hnC
  rw [mem_clockFail] at hn
  exact hn.2 (mem_Cstar.mp hnC).2.1

/-- The decomposition: every violation is accounted for by the
clock-failure term, the restart-exception term, or a violation
inside `Gstar`.  No term for clock-ok rows outside `Cstar`:
those have `u = v` and are not violations. -/
theorem violations_subset_decomposition (c M : ℕ → ℕ) (k : ℕ) :
    violations k ⊆ clockFail c k ∪ (Cstar c k \ Gstar c M k)
      ∪ violInGstar c M k := by
  intro n hn
  rw [mem_violations] at hn
  by_cases hclock : ClockOK c k n
  · have hnC : n ∈ Cstar c k :=
      violation_clockOK_mem_Cstar hn.1 hclock hn.2
    by_cases hnG : n ∈ Gstar c M k
    · exact Finset.mem_union_right _ (by
        rw [mem_violInGstar]; exact ⟨hnG, hn.2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
        rw [Finset.mem_sdiff]; exact ⟨hnC, hnG⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
      rw [mem_clockFail]; exact ⟨hn.1, hclock⟩))

/-- Cardinal form: `viol ≤ clockFail + |Cstar \ Gstar| + violInGstar`. -/
theorem violations_card_le_decomposition (c M : ℕ → ℕ) (k : ℕ) :
    (violations k).card ≤ (clockFail c k).card
      + (Cstar c k \ Gstar c M k).card + (violInGstar c M k).card := by
  calc (violations k).card
      ≤ (clockFail c k ∪ (Cstar c k \ Gstar c M k)
          ∪ violInGstar c M k).card :=
        Finset.card_le_card (violations_subset_decomposition c M k)
    _ ≤ (clockFail c k ∪ (Cstar c k \ Gstar c M k)).card
          + (violInGstar c M k).card := Finset.card_union_le _ _
    _ ≤ ((clockFail c k).card + (Cstar c k \ Gstar c M k).card)
          + (violInGstar c M k).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = (clockFail c k).card + (Cstar c k \ Gstar c M k).card
          + (violInGstar c M k).card := by ring

/-- Real-cast form, matching the assembly hypotheses' shape. -/
theorem violations_card_le_decomposition_real (c M : ℕ → ℕ) (k : ℕ) :
    ((violations k).card : ℝ) ≤ (clockFail c k).card
      + (Cstar c k \ Gstar c M k).card + (violInGstar c M k).card := by
  exact_mod_cast violations_card_le_decomposition c M k

/-- Consumer form via part 1: the landed count at `2^k` (replica
forms) is bounded by the same three terms. -/
theorem orientCount_le_decomposition (c M : ℕ → ℕ) (k : ℕ) :
    orientCount reachesOneBoolA formXA form3x2A true false (2 ^ k)
      ≤ (clockFail c k).card + (Cstar c k \ Gstar c M k).card
        + (violInGstar c M k).card := by
  rw [orientCount_eq_violations]
  exact violations_card_le_decomposition c M k


/-! ## Row lower bound (part 3)

Skeleton step 2 of n-5d936fa00b.  For one restart row `r ≤ R`
whose first `64 * m` departures all exceed 15, the signed block
sum satisfies `28m - 24 log₂ R + 72 ≤ ∑ ((D 64 ·)^2 - 128)`,
hence in particular the skeleton's `28m - 24 log₂ R` bound.
Proof: each departure `x > 15` multiplies by at most `1/2`
(even) or `49/32 = (1/2)(49/16)` (odd, `(3x+1)/2 ≤ 49x/32`
for `x ≥ 16`), so with `J` odd departures in `L = 64m` steps
and final value `≥ 8`, `8 ≤ R (49/16)^J / 2^L`.  Cubing and
using `(49/16)^3 < 32` gives `9 + 3L ≤ 3 log₂ R + 5J`, i.e.
`5 D_L ≥ 18 + L - 6 log₂ R` for `D_L = 2J - L`.  The tangent
line `x^2 - 128 ≥ 20x - 228` (equality of the quadratic part
at `x = 10`) summed over blocks, with `D_L` the sum of block
grades, finishes.  Constants checked adversarially: tangent
at `a = 10` is forced by `2a · (64/5) - a^2 - 128 = 28` and
log coefficient `2a · 6/5 = 24`; the `+72` is the final-value
`≥ 8` contribution, dropped in the skeleton statement. -/

/-- Odd-count over a successor length. -/
theorem J_succ (L r : ℕ) :
    J (L + 1) r = J L r + (if Odd (shortcutStep^[L] r) then 1 else 0) := by
  unfold J
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- Odd-count additivity over concatenated orbit segments. -/
theorem J_add (a b r : ℕ) :
    J (a + b) r = J a r + J b (shortcutStep^[a] r) := by
  induction b with
  | zero => simp [J]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by ring
    rw [h1, J_succ, ih, J_succ]
    have hiter : shortcutStep^[a + b] r
        = shortcutStep^[b] (shortcutStep^[a] r) := by
      rw [add_comm a b, Function.iterate_add_apply]
    rw [hiter]; omega

/-- Block grades sum to the total grade. -/
theorem sum_D_block (m r : ℕ) :
    (∑ j ∈ Finset.range m, D 64 (shortcutStep^[64 * j] r))
      = D (64 * m) r := by
  induction m with
  | zero => simp [D, J]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hJ : J (64 * (m + 1)) r
        = J (64 * m) r + J 64 (shortcutStep^[64 * m] r) := by
      have : 64 * (m + 1) = 64 * m + 64 := by ring
      rw [this, J_add]
    unfold D at *
    rw [hJ]
    push_cast
    ring

/-- One departure above 15: growth factor at most
`(1/2) * (49/16)` if odd, `1/2` if even. -/
theorem shortcutStep_le_factor {x : ℕ} (hx : 15 < x) :
    (shortcutStep x : ℝ)
      ≤ (1 / 2) * (49 / 16) ^ (if Odd x then 1 else 0) * x := by
  by_cases he : Even x
  · have hodd : ¬ Odd x := by
      rintro ⟨t, ht⟩; obtain ⟨u, hu⟩ := he; omega
    rw [if_neg hodd]
    have h2 : 2 * shortcutStep x = x := by
      simp only [MinimalChainThreshEq.shortcutStep_eq]; rw [ite_eq_left he]
      exact Nat.two_mul_div_two_of_even he
    have : (shortcutStep x : ℝ) = x / 2 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h2
      push_cast at this; linarith
    rw [this]; simp only [pow_zero, mul_one]; linarith
  · have hodd : Odd x := Nat.not_even_iff_odd.mp he
    rw [if_pos hodd]
    have h2 : 2 * shortcutStep x = 3 * x + 1 := by
      simp only [MinimalChainThreshEq.shortcutStep_eq]; rw [ite_eq_right he]
      obtain ⟨t, ht⟩ := hodd
      omega
    have hcast : (shortcutStep x : ℝ) = (3 * x + 1) / 2 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h2
      push_cast at this; linarith
    rw [hcast]
    have hx' : (16 : ℝ) ≤ x := by exact_mod_cast hx
    norm_num
    linarith

/-- Growth over `L` departures above 15. -/
theorem iterate_le_growth (L r : ℕ)
    (hdep : ∀ s < L, 15 < shortcutStep^[s] r) :
    (shortcutStep^[L] r : ℝ) ≤ r * (49 / 16) ^ (J L r) / 2 ^ L := by
  induction L with
  | zero => simp [J]
  | succ L ih =>
    have ih' := ih (fun s hs => hdep s (by omega))
    have hx : 15 < shortcutStep^[L] r := hdep L (by omega)
    have hstep := shortcutStep_le_factor hx
    rw [Function.iterate_succ_apply']
    have hJ := J_succ L r
    by_cases hodd : Odd (shortcutStep^[L] r)
    · rw [if_pos hodd] at hstep hJ
      have hpow : (49 / 16 : ℝ) ^ (J (L + 1) r)
          = (49 / 16) ^ (J L r) * (49 / 16) := by
        rw [hJ, pow_add]; simp
      rw [hpow, pow_succ]
      have hnn : (0 : ℝ) ≤ (49 / 16) ^ (J L r) / 2 ^ L := by positivity
      calc (shortcutStep (shortcutStep^[L] r) : ℝ)
          ≤ (1 / 2) * (49 / 16) * (shortcutStep^[L] r) := by
            simpa using hstep
        _ ≤ (1 / 2) * (49 / 16)
            * (r * (49 / 16) ^ (J L r) / 2 ^ L) := by
            apply mul_le_mul_of_nonneg_left ih'; positivity
        _ = r * ((49 / 16) ^ (J L r) * (49 / 16)) / (2 ^ L * 2) := by
            ring
    · rw [if_neg hodd] at hstep hJ
      have hpow : (49 / 16 : ℝ) ^ (J (L + 1) r)
          = (49 / 16) ^ (J L r) := by rw [hJ]; simp
      rw [hpow, pow_succ]
      calc (shortcutStep (shortcutStep^[L] r) : ℝ)
          ≤ (1 / 2) * (shortcutStep^[L] r) := by simpa using hstep
        _ ≤ (1 / 2) * (r * (49 / 16) ^ (J L r) / 2 ^ L) := by
            apply mul_le_mul_of_nonneg_left ih'; positivity
        _ = r * (49 / 16) ^ (J L r) / (2 ^ L * 2) := by ring

/-- The value after a departure above 15 is at least 8. -/
theorem eight_le_shortcutStep {x : ℕ} (hx : 15 < x) :
    8 ≤ shortcutStep x := by
  by_cases he : Even x
  · simp only [MinimalChainThreshEq.shortcutStep_eq]; rw [ite_eq_left he]
    obtain ⟨t, ht⟩ := he; omega
  · have hodd : Odd x := Nat.not_even_iff_odd.mp he
    simp only [MinimalChainThreshEq.shortcutStep_eq]; rw [ite_eq_right he]
    obtain ⟨t, ht⟩ := hodd; omega

/-- Total grade lower bound over `L` departures above 15 from
`r ≤ R`: `18 + L - 6 log₂ R ≤ 5 * D L r`. -/
theorem grade_lower (L r R : ℕ) (hR : 1 ≤ R) (hr : r ≤ R)
    (hL : 0 < L) (hdep : ∀ s < L, 15 < shortcutStep^[s] r) :
    18 + L - 6 * Real.logb 2 R ≤ 5 * (D L r : ℝ) := by
  have hfinal : (8 : ℝ) ≤ shortcutStep^[L] r := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact_mod_cast eight_le_shortcutStep (hdep L' (by omega))
  have hgrowth := iterate_le_growth L r hdep
  have hR' : (r : ℝ) ≤ R := by exact_mod_cast hr
  have h8 : (8 : ℝ) ≤ R * (49 / 16) ^ (J L r) / 2 ^ L := by
    refine hfinal.trans (hgrowth.trans ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right hR' (by positivity)
  -- Cube: `512 * 2^(3L) ≤ R^3 * 32^(J L r)`.
  have hcube : (512 : ℝ) * 2 ^ (3 * L) ≤ (R : ℝ) ^ 3 * 32 ^ (J L r) := by
    have hpos : (0 : ℝ) < 2 ^ L := by positivity
    have h8' : (8 : ℝ) * 2 ^ L ≤ R * (49 / 16) ^ (J L r) := by
      rw [le_div_iff₀ hpos] at h8; exact h8
    have hnn1 : (0 : ℝ) ≤ 8 * 2 ^ L := by positivity
    have hnn2 : (0 : ℝ) ≤ (R : ℝ) * (49 / 16) ^ (J L r) := by positivity
    have hc := pow_le_pow_left₀ hnn1 h8' 3
    have h49 : ((49 / 16 : ℝ) ^ (J L r)) ^ 3 ≤ 32 ^ (J L r) := by
      rw [← pow_mul, mul_comm (J L r) 3, pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      norm_num
    calc (512 : ℝ) * 2 ^ (3 * L) = (8 * 2 ^ L) ^ 3 := by
          rw [mul_pow, ← pow_mul, mul_comm L 3]; norm_num
      _ ≤ ((R : ℝ) * (49 / 16) ^ (J L r)) ^ 3 := hc
      _ = (R : ℝ) ^ 3 * ((49 / 16) ^ (J L r)) ^ 3 := by ring
      _ ≤ (R : ℝ) ^ 3 * 32 ^ (J L r) :=
          mul_le_mul_of_nonneg_left h49 (by positivity)
  -- Take `log₂`.
  have hlog : 9 + 3 * L ≤ 3 * Real.logb 2 R + 5 * (J L r : ℝ) := by
    have hpos1 : (0 : ℝ) < 512 * 2 ^ (3 * L) := by positivity
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos1 hcube
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      ] at hle
    simp only [Real.logb_pow] at hle
    have h512 : Real.logb 2 (512 : ℝ) = 9 := by
      rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.logb_pow]
      simp
    have h32 : Real.logb 2 (32 : ℝ) = 5 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.logb_pow]
      simp
    rw [h512, h32] at hle
    simp at hle
    push_cast at hle ⊢
    linarith
  unfold D
  push_cast
  linarith

/-- Row lower bound (part 3 headline): for `r ≤ R`, `1 ≤ R`,
all first `64 * m` departures above 15,
`28m - 24 log₂ R + 72 ≤ ∑_{j<m} ((D 64 (T^[64j] r))^2 - 128)`.
The skeleton (n-5d936fa00b step 2) needs only the weaker bound
without `+72`. -/
theorem row_lower_bound (m r R : ℕ) (hm : 0 < m) (hR : 1 ≤ R) (hr : r ≤ R)
    (hdep : ∀ s < 64 * m, 15 < shortcutStep^[s] r) :
    28 * m - 24 * Real.logb 2 R + 72
      ≤ ∑ j ∈ Finset.range m,
          (((D 64 (shortcutStep^[64 * j] r)) ^ 2 - 128 : ℤ) : ℝ) := by
  have hgrade := grade_lower (64 * m) r R hR hr (by omega) hdep
  have htangent : ∀ j ∈ Finset.range m,
      20 * (D 64 (shortcutStep^[64 * j] r) : ℝ) - 228
        ≤ (((D 64 (shortcutStep^[64 * j] r)) ^ 2 - 128 : ℤ) : ℝ) := by
    intro j _
    set x : ℝ := (D 64 (shortcutStep^[64 * j] r) : ℝ) with hx
    have hcast : (((D 64 (shortcutStep^[64 * j] r)) ^ 2 - 128 : ℤ) : ℝ)
        = x ^ 2 - 128 := by push_cast; ring
    rw [hcast]
    nlinarith [sq_nonneg (x - 10)]
  calc 28 * m - 24 * Real.logb 2 R + 72
      = 4 * (18 + 64 * m - 6 * Real.logb 2 R) - 228 * m := by
        push_cast; ring
    _ ≤ 4 * (5 * (D (64 * m) r : ℝ)) - 228 * m := by
        have := mul_le_mul_of_nonneg_left hgrade (by norm_num : (0:ℝ) ≤ 4)
        push_cast at this ⊢; linarith
    _ = ∑ j ∈ Finset.range m,
          (20 * (D 64 (shortcutStep^[64 * j] r) : ℝ) - 228) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hsum := sum_D_block m r
        have hcast : (∑ j ∈ Finset.range m,
              (D 64 (shortcutStep^[64 * j] r) : ℝ))
            = (D (64 * m) r : ℝ) := by
          rw [← hsum]; push_cast; rfl
        rw [hcast, Finset.sum_const, Finset.card_range]
        simp; ring
    _ ≤ ∑ j ∈ Finset.range m,
          (((D 64 (shortcutStep^[64 * j] r)) ^ 2 - 128 : ℤ) : ℝ) :=
        Finset.sum_le_sum htangent

/-- Summed over restart rows: `28 * ∑ mOf ≤ Psum + 2400 * |Gstar|
* log₂ k`, using `R = k^100`.  This is the form the assembly
arithmetic (skeleton step 4) consumes, with `hmerger` bounding
`|Gstar| ≤ |Cstar|` separately. -/
theorem rows_lower_bound {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf) :
    28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ))
      ≤ (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
          (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        + 2400 * (Gstar c M k).card * Real.logb 2 k := by
  have hlog : Real.logb 2 ((k ^ 100 : ℕ) : ℝ) = 100 * Real.logb 2 k := by
    push_cast
    rw [Real.logb_pow]
    push_cast; ring
  have hper : ∀ n ∈ Gstar c M k,
      28 * (mOf n : ℝ) - 2400 * Real.logb 2 k
        ≤ ∑ j ∈ Finset.range (mOf n),
            (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ) := by
    intro n hn
    obtain ⟨t, ht, hrle⟩ := hrow.r_iterate n hn
    have hdep : ∀ s < 64 * mOf n, 15 < shortcutStep^[s] (rOf n) := by
      intro s hs
      have h := hrow.departures_gt15 n hn (s / 64) (by omega) (s % 64)
        (Nat.mod_lt _ (by norm_num))
      rwa [show 64 * (s / 64) + s % 64 = s from Nat.div_add_mod s 64] at h
    rcases eq_or_ne (mOf n) 0 with hm0 | hm0
    · rw [hm0]; simp
      have hlognn : 0 ≤ Real.logb 2 (k : ℝ) := by
        apply Real.logb_nonneg (by norm_num)
        exact_mod_cast hk
      push_cast
      linarith
    · have h := row_lower_bound (mOf n) (rOf n) (k ^ 100)
        (Nat.pos_of_ne_zero hm0) (Nat.one_le_pow 100 k hk) hrle hdep
      rw [hlog] at h
      push_cast at h ⊢
      linarith
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  linarith [hsum]


/-! ## Violation rows are long + arithmetic (part 4)

Skeleton steps 3-4 of n-5d936fa00b.  A violation inside `Gstar`
has restart orbit never `≤ 15` before the row clock runs out
(`1..15` reach 1, finite check), so `RowData.m_large_of_no_stop`
gives `mOf n ≥ M k / 256`.  Combining with `rows_lower_bound`
(part 3), the merger bound `|Cstar| ≤ Cm * 2^k / √k` and the
open upper estimate `hP` bounds `violInGstar` in multiplied form
(no division by `M k`, no rpow/log absorption yet: that is the
consumer part).  Constants: `2400 / log 2 = 3462.47… ≤ 3463`,
checked from `log 2 ≥ 0.6931` (`Real.log_two_gt_d9` gives
`0.6931471803 < log 2`; `2400 ≤ 3463 * 0.6931` by norm_num, and
the second-reader check is that the rounding direction is up). -/

theorem shortcutStep_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  simp only [MinimalChainThreshEq.shortcutStep_eq]
  split_ifs with he
  · obtain ⟨y, hy⟩ := he
    omega
  · exact Nat.div_pos (by omega) (by norm_num)

theorem shortcutStep_iterate_pos {x : ℕ} (hx : 0 < x) (t : ℕ) :
    0 < shortcutStep^[t] x := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact shortcutStep_pos ih

/-- Finite check: every `1 ≤ x ≤ 15` reaches 1. -/
theorem reachesOne_of_le15 {x : ℕ} (h1 : 1 ≤ x) (h15 : x ≤ 15) :
    ReachesOne x := by
  interval_cases x <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩ | exact ⟨9, by decide⟩ | exact ⟨14, by decide⟩ | exact ⟨16, by decide⟩ | exact ⟨17, by decide⟩ | exact ⟨19, by decide⟩

/-- Violation rows are long: `M k / 256 ≤ mOf n`. -/
theorem violation_row_long {c M : ℕ → ℕ} {k : ℕ}
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {n : ℕ} (hn : n ∈ violInGstar c M k) :
    M k / 256 ≤ mOf n := by
  rw [mem_violInGstar] at hn
  obtain ⟨t0, ht0, -⟩ := hrow.r_iterate n hn.1
  apply hrow.m_large_of_no_stop n hn.1
  intro t ht
  by_contra hle
  push_neg at hle
  have hpos : 0 < shortcutStep^[t] (rOf n) := by
    apply shortcutStep_iterate_pos
    rw [ht0]
    exact shortcutStep_iterate_pos (show 0 < 3 * n + 2 by omega) _
  have hreach : ReachesOne (shortcutStep^[t] (rOf n)) :=
    reachesOne_of_le15 hpos hle
  rw [reachesOne_shortcutStep_iterate_iff] at hreach
  rw [ht0, reachesOne_shortcutStep_iterate_iff] at hreach
  exact hn.2.2 hreach

/-- Summed form: `violInGstar.card * (M k / 256) ≤ ∑ mOf` over
`Gstar` (real form, `M k / 256` is Nat division cast). -/
theorem violInGstar_card_mul_le_sum_mOf {c M : ℕ → ℕ} {k : ℕ}
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf) :
    (violInGstar c M k).card * ((M k / 256 : ℕ) : ℝ)
      ≤ ∑ n ∈ Gstar c M k, (mOf n : ℝ) := by
  calc (violInGstar c M k).card * ((M k / 256 : ℕ) : ℝ)
      = ∑ _n ∈ violInGstar c M k, ((M k / 256 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ violInGstar c M k, (mOf n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact_mod_cast violation_row_long hrow hn
    _ ≤ ∑ n ∈ Gstar c M k, (mOf n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (violInGstar_subset_Gstar c M k) (fun n _ _ => by positivity)

/-- Arithmetic assembly: from `rows_lower_bound`, merger and `hP`,
`28 * ∑ mOf ≤ (Cp + 3463 * Cm) * (2^k / √k) * log k`.
`Q := 2^k / √k > 0` for `k ≥ 1`; `Cm ≥ 0` is derived from
`hmerger`, not assumed.  `logb 2 k = log k / log 2` and
`2400 / log 2 ≤ 3463` (rounding up, checked). -/
theorem sum_mOf_le_of_bounds {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cp : ℝ}
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ))
      ≤ (Cp + 3463 * Cm) * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ : 0 < (2 : ℝ) ^ k / Real.sqrt k := by
    apply div_pos (by positivity)
    exact Real.sqrt_pos.mpr (by positivity)
  have hlognn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkR
  have hGle : ((Gstar c M k).card : ℝ) ≤ Cm * ((2 : ℝ) ^ k / Real.sqrt k) := by
    have h1 : ((Gstar c M k).card : ℝ) ≤ ((Cstar c k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Gstar_subset_Cstar c M k)
    have h2 : Cm * (2 : ℝ) ^ k / Real.sqrt k
        = Cm * ((2 : ℝ) ^ k / Real.sqrt k) := by ring
    linarith [h1, hmerger, h2.ge, h2.le]
  have hCm : 0 ≤ Cm := by
    by_contra h
    push_neg at h
    have : Cm * ((2 : ℝ) ^ k / Real.sqrt k) < 0 :=
      mul_neg_of_neg_of_pos h hQ
    have hcard : (0 : ℝ) ≤ ((Gstar c M k).card : ℝ) := by positivity
    linarith
  have hlogb : Real.logb 2 (k : ℝ) = Real.log k / Real.log 2 :=
    Real.log_div_log.symm
  have hlog2 : (0.6931 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hcoef : 2400 * Real.logb 2 (k : ℝ) ≤ 3463 * Real.log k := by
    rw [hlogb, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < Real.log 2)]
    have h1 : (2400 : ℝ) ≤ 3463 * Real.log 2 := by
      have : 3463 * (0.6931 : ℝ) ≤ 3463 * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      norm_num at this ⊢
      linarith
    calc 2400 * Real.log k ≤ (3463 * Real.log 2) * Real.log k :=
          mul_le_mul_of_nonneg_right h1 hlognn
      _ = 3463 * Real.log k * Real.log 2 := by ring
  have hrows := rows_lower_bound hk hrow
  have hterm : 2400 * ((Gstar c M k).card : ℝ) * Real.logb 2 k
      ≤ 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
    have hlogbnn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) hkR
    calc 2400 * ((Gstar c M k).card : ℝ) * Real.logb 2 k
        = ((Gstar c M k).card : ℝ) * (2400 * Real.logb 2 k) := by ring
      _ ≤ (Cm * ((2 : ℝ) ^ k / Real.sqrt k)) * (3463 * Real.log k) := by
          apply mul_le_mul hGle hcoef (by positivity)
            (mul_nonneg hCm hQ.le)
      _ = 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by ring
  calc 28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ))
      ≤ (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
          (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        + 2400 * (Gstar c M k).card * Real.logb 2 k := hrows
    _ ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k
        + 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
        have hcast : (2400 : ℝ) * (Gstar c M k).card * Real.logb 2 k
            = 2400 * ((Gstar c M k).card : ℝ) * Real.logb 2 k := by
          push_cast; ring
        linarith [hP, hterm, hcast.ge, hcast.le]
    _ = (Cp + 3463 * Cm) * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
        ring

/-- Headline arithmetic: multiplied violation bound.
`28 * violInGstar.card * (M k / 256) ≤ (Cp + 3463 Cm) Q log k`.
Consumer part divides by `M k ≍ k^(1/3)` and absorbs `log k`. -/
theorem violInGstar_arithmetic {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cp : ℝ}
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    28 * ((violInGstar c M k).card * ((M k / 256 : ℕ) : ℝ))
      ≤ (Cp + 3463 * Cm) * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
  have h1 := violInGstar_card_mul_le_sum_mOf hrow
  have h2 := sum_mOf_le_of_bounds hk hrow hmerger hP
  linarith



/-! ## Consumer arithmetic (part 5)

Divide part 4's multiplied bound by `M k ≍ k^(1/3)` and absorb
`log k`, reaching the landed consumer's shape
`C' * 2^k / k^(1/2 + 1/4)` (replica forms; replica = landed
identification and the HartRoute application remain the next part).

Adversarial converse / threshold check (verify.py, exact script):
* `M k ≥ 256` is load-bearing: at `M = 255`, `M / 256 = 0` in ℕ
  and part 4's multiplied bound says nothing about the card.
  For `M ≥ 256`, `M / 512 ≤ ((M / 256 : ℕ) : ℝ)`.
* `k ≤ 8 * (M k)^3` is used in exactly the direction
  `k^(1/3) ≤ 2 * M k`; halving `M` breaks it.  No converse claimed:
  the consumer bound does not imply `hP` (witness shape: violation
  card `0` with `Cp` very negative).
* `max (Cp + 3463 * Cm) 0` is load-bearing: `Cp` can be negative
  (the `hP` sum can be), and if `Cp + 3463 * Cm < 0` part 4 forces
  the violation card to be `0` for `k > 1`; a bound stated with the
  un-maxed coefficient would be negative, hence false.  `Cclock`/`Cr`
  are in fact forced `≥ 0` by their hypotheses, but `|·|` is used
  so no sign hypothesis is needed.
* Constants: `log k ≤ 12 * k^(1/12)` (not sharp; sharp is
  `12 / e ≈ 4.41`, script-checked), `k^(1/12) * k^(1/4) = k^(1/3)
  ≤ 2 * M k`, giving the factor `24`; then
  `512 * 24 / 28 = 438.857… ≤ 439`, rounded UP. -/

/-- `log k ≤ 12 * k^(1/12)` for `k ≥ 1`, via `log y ≤ y - 1` at
`y = k^(1/12)`.  Constant `12` is not sharp (sharp `12 / e`). -/
theorem log_le_twelve_rpow {k : ℕ} (hk : 1 ≤ k) :
    Real.log k ≤ 12 * (k : ℝ) ^ ((1 : ℝ) / 12) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hy : (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 12) :=
    Real.rpow_pos_of_pos hk0 _
  have h1 : Real.log ((k : ℝ) ^ ((1 : ℝ) / 12))
      ≤ (k : ℝ) ^ ((1 : ℝ) / 12) - 1 :=
    Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hk0] at h1
  linarith

/-- `k ≤ 8 * M^3` in the direction used: `k^(1/3) ≤ 2 * M`. -/
theorem rpow_third_le {k M : ℕ} (hk : 1 ≤ k) (hMk : k ≤ 8 * M ^ 3) :
    (k : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * M := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra h
  push Not at h
  have hcube : ((k : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  have hlt : (2 * (M : ℝ)) ^ 3 < ((k : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_lt_pow_left₀ h (by positivity) (by norm_num)
  rw [hcube] at hlt
  have hcast : (k : ℝ) ≤ 8 * (M : ℝ) ^ 3 := by
    exact_mod_cast hMk
  nlinarith

/-- Key absorption: `Q * log k ≤ 24 * M * (2^k / k^(3/4))` where
`Q = 2^k / √k`.  Exponent bookkeeping: `log k ≤ 12 k^(1/12)`,
`k^(1/12) * k^(1/4) = k^(1/3) ≤ 2M`, `3/4 - 1/2 = 1/4`. -/
theorem Q_log_le {k M : ℕ} (hk : 1 ≤ k) (hMk : k ≤ 8 * M ^ 3) :
    ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k
      ≤ 24 * M * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := (k : ℝ) ^ ((1 : ℝ) / 12) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hk0 _
  have hpow : ∀ n : ℕ, a ^ n = (k : ℝ) ^ ((n : ℝ) / 12) := by
    intro n
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    congr 1
    push_cast
    ring
  have hsqrt : Real.sqrt (k : ℝ) = a ^ 6 := by
    rw [Real.sqrt_eq_rpow, hpow 6]
    norm_num
  have h34 : (k : ℝ) ^ ((3 : ℝ) / 4) = a ^ 9 := by
    rw [hpow 9]
    norm_num
  have hlogM : Real.log k * a ^ 3 ≤ 24 * M := by
    have hlog := log_le_twelve_rpow hk
    have hthird : a ^ 4 ≤ 2 * M := by
      have h := rpow_third_le hk hMk
      rw [hpow 4]
      norm_num only [Nat.cast_ofNat]
      exact h
    calc Real.log k * a ^ 3 ≤ (12 * a) * a ^ 3 :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = 12 * a ^ 4 := by ring
      _ ≤ 24 * M := by linarith
  rw [hsqrt, h34]
  have heq : ((2 : ℝ) ^ k / a ^ 6) * Real.log k
      = ((2 : ℝ) ^ k / a ^ 9) * (Real.log k * a ^ 3) := by
    field_simp
  rw [heq]
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k / a ^ 9 := by positivity
  calc ((2 : ℝ) ^ k / a ^ 9) * (Real.log k * a ^ 3)
      ≤ ((2 : ℝ) ^ k / a ^ 9) * (24 * M) :=
        mul_le_mul_of_nonneg_left hlogM hnonneg
    _ = 24 * M * ((2 : ℝ) ^ k / a ^ 9) := by ring

/-- Violation card in consumer form.  `max (Cp + 3463 * Cm) 0` and
`256 ≤ M k` are load-bearing (see section header). -/
theorem violInGstar_consumer {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hM256 : 256 ≤ M k) (hMk : k ≤ 8 * (M k) ^ 3)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cp : ℝ}
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    ((violInGstar c M k).card : ℝ)
      ≤ 439 * max (Cp + 3463 * Cm) 0
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4)) := by
  set A' : ℝ := max (Cp + 3463 * Cm) 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  have harith := violInGstar_arithmetic hk hrow hmerger hP
  have hfloor : (M k : ℝ) / 512 ≤ ((M k / 256 : ℕ) : ℝ) := by
    have hnat : M k ≤ 512 * (M k / 256) := by
      have h1 := Nat.div_add_mod (M k) 256
      have h2 := Nat.mod_lt (M k) (show 0 < 256 by norm_num)
      omega
    have hcast : (M k : ℝ) ≤ 512 * ((M k / 256 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hQlog : (0 : ℝ) ≤ ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
    apply mul_nonneg _ (Real.log_nonneg (by exact_mod_cast hk))
    apply div_nonneg (by positivity)
    exact Real.sqrt_nonneg _
  have hstep : 28 * ((violInGstar c M k).card : ℝ) * ((M k : ℝ) / 512)
      ≤ A' * (24 * (M k) * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4))) := by
    calc 28 * ((violInGstar c M k).card : ℝ) * ((M k : ℝ) / 512)
        ≤ 28 * (((violInGstar c M k).card : ℝ)
            * ((M k / 256 : ℕ) : ℝ)) := by
          have hcard : (0 : ℝ) ≤ ((violInGstar c M k).card : ℝ) := by
            positivity
          nlinarith [mul_le_mul_of_nonneg_left hfloor
            (show (0 : ℝ) ≤ 28 * ((violInGstar c M k).card : ℝ) by
              positivity)]
      _ ≤ (Cp + 3463 * Cm) * ((2 : ℝ) ^ k / Real.sqrt k)
            * Real.log k := harith
      _ ≤ A' * (((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) := by
          have hle : Cp + 3463 * Cm ≤ A' := le_max_left _ _
          nlinarith [mul_le_mul_of_nonneg_right hle hQlog]
      _ ≤ A' * (24 * (M k)
            * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left (Q_log_le hk hMk) hA'0
  have hMpos : (0 : ℝ) < M k := by exact_mod_cast (by omega : 0 < M k)
  have hfactor : (0 : ℝ) < 28 * ((M k : ℝ) / 512) := by positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  calc (28 * ((M k : ℝ) / 512)) * ((violInGstar c M k).card : ℝ)
      = 28 * ((violInGstar c M k).card : ℝ) * ((M k : ℝ) / 512) := by
        ring
    _ ≤ A' * (24 * (M k) * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4))) :=
        hstep
    _ ≤ (28 * ((M k : ℝ) / 512))
          * (439 * A' * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4))) := by
        have hnn : (0 : ℝ) ≤ A' * ((2 : ℝ) ^ k
            / (k : ℝ) ^ ((3 : ℝ) / 4)) := by
          apply mul_nonneg hA'0
          apply div_nonneg (by positivity)
          exact Real.rpow_nonneg (by positivity) _
        nlinarith [mul_le_mul_of_nonneg_right
          (show (24 : ℝ) * (M k) ≤ 28 * ((M k : ℝ) / 512) * 439 by
            nlinarith [hMpos]) hnn]

/-- Clock/restart term absorption: `C * 2^k / k ≤ |C| * 2^k / k^(3/4)`
for `k ≥ 1` (since `k^(3/4) ≤ k`).  No sign hypothesis on `C`. -/
theorem term_absorb {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    C * (2 : ℝ) ^ k / k
      ≤ |C| * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ k := by
    have h := Real.rpow_le_rpow_of_exponent_le hkR
      (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hdiv : (2 : ℝ) ^ k / k
      ≤ (2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4) :=
    div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hk0 _) hle
  calc C * (2 : ℝ) ^ k / k = C * ((2 : ℝ) ^ k / k) := by ring
    _ ≤ |C| * ((2 : ℝ) ^ k / k) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hdiv (abs_nonneg C)

/-- Headline consumer arithmetic, pointwise: replica orientCount
bounded by `C' * 2^k / k^(3/4)` from merger/clock/restart/`hP`
plus explicit row data.  Replica = landed identification,
RowData existence, and HartRoute application remain. -/
theorem orientCount_consumer {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hM256 : 256 ≤ M k) (hMk : k ≤ 8 * (M k) ^ 3)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cclock Cr Cp : ℝ}
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ((clockFail c k).card : ℝ)
      ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ((Cstar c k \ Gstar c M k).card : ℝ)
      ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    (orientCount reachesOneBoolA formXA form3x2A true false (2 ^ k) : ℝ)
      ≤ (|Cclock| + |Cr| + 439 * max (Cp + 3463 * Cm) 0)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hdecomp := violations_card_le_decomposition_real c M k
  rw [orientCount_eq_violations]
  have hviol := violInGstar_consumer hk hM256 hMk hrow hmerger hP
  have hclock' := le_trans hclock (term_absorb hk Cclock)
  have hrestart' := le_trans hrestart (term_absorb hk Cr)
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 4) := by
    apply div_nonneg (by positivity)
    exact Real.rpow_nonneg (by positivity) _
  nlinarith [hdecomp, hviol, hclock', hrestart',
    mul_nonneg (abs_nonneg Cclock) hnn]

/-- Eventual form matching the landed consumer's shape at
`δ = 1/4`: exponent `(1 : ℝ) / 2 + 1 / 4`.  Still replica forms;
RowData existence is an explicit hypothesis, not proved here. -/
theorem orientCount_consumer_eventual {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp : ℝ} {k0 : ℕ}
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hrow : ∀ k ≥ k0, ∃ rOf mOf, RowData c M k rOf mOf)
    (hP : ∀ k ≥ k0, ∀ rOf mOf, RowData c M k rOf mOf →
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    ∀ k ≥ max k0 1,
      (orientCount reachesOneBoolA formXA form3x2A true false
          (2 ^ k) : ℝ)
        ≤ (|Cclock| + |Cr| + 439 * max (Cp + 3463 * Cm) 0)
          * ((2 : ℝ) ^ k
            / (k : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4)) := by
  intro k hk
  have hk0 : k ≥ k0 := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨rOf, mOf, hrowk⟩ := hrow k hk0
  have h := orientCount_consumer hk1 (hM k hk0).1 (hM k hk0).2 hrowk
    (hmerger k hk0) (hclock k hk0) (hrestart k hk0)
    (hP k hk0 rOf mOf hrowk)
  have hexp : (1 : ℝ) / 2 + 1 / 4 = 3 / 4 := by norm_num
  rwa [hexp]



/-! ## RowData existence (part 6)

Adversarial check of the interface: `mOf` cannot be taken as a
constant.  `mOf = 0` violates `m_large_of_no_stop` on a no-stop row;
`mOf = (M k / 2) / 64` violates `departures_gt15` on a row stopping
early.  The construction below splits exactly on those two cases:
first stop `t₀ < M k / 2` gives `mOf = t₀ / 64` (departures are
strictly before `t₀`), and no stop gives `mOf = (M k / 2) / 64`
(departures are `< M k / 2`, and `M k / 256 ≤ (M k / 2) / 64` by
Nat-division arithmetic).  No converse is claimed: existence of
`RowData` does not imply `hP`, which is quantified over *all*
`RowData` in `orientCount_consumer_eventual`. -/

/-- Block-count existence for one restart value. -/
theorem exists_blockCount (r Mk : ℕ) :
    ∃ m : ℕ, (∀ j < m, ∀ s < 64, 15 < shortcutStep^[64 * j + s] r) ∧
      ((∀ t < Mk / 2, 15 < shortcutStep^[t] r) → Mk / 256 ≤ m) := by
  by_cases hstop : ∃ t, t < Mk / 2 ∧ shortcutStep^[t] r ≤ 15
  · set tmin := Nat.find hstop with htmin
    obtain ⟨htminlt, htminle⟩ := Nat.find_spec hstop
    have hmin : ∀ t, t < Mk / 2 ∧ shortcutStep^[t] r ≤ 15 → tmin ≤ t :=
      fun t ht => Nat.find_min' hstop ht
    refine ⟨tmin / 64, ?_, ?_⟩
    · intro j hj s hs
      have hidx : 64 * j + s < tmin := by
        have h1 : 64 * j + s < 64 * (tmin / 64) := by omega
        have h2 : 64 * (tmin / 64) ≤ tmin := Nat.mul_div_le tmin 64
        omega
      by_contra hle
      push_neg at hle
      have hle2 := hmin (64 * j + s) ⟨by omega, hle⟩
      omega
    · intro hall
      exact absurd htminle (not_le.mpr (hall tmin htminlt))
  · push_neg at hstop
    refine ⟨(Mk / 2) / 64, ?_, ?_⟩
    · intro j hj s hs
      apply hstop
      have h1 : 64 * j + s < 64 * ((Mk / 2) / 64) := by omega
      have h2 : 64 * ((Mk / 2) / 64) ≤ Mk / 2 := Nat.mul_div_le _ _
      omega
    · intro _
      omega

/-- `RowData` exists for every `c M k`, discharging the explicit
`hrow` hypothesis of `orientCount_consumer_eventual`.  The restart
value is the `Gstar` witness `shortcutStep^[τ + tB] (3n+2) ≤ k^100`;
rows outside `Gstar` get dummy data. -/
theorem rowData_exists (c M : ℕ → ℕ) (k : ℕ) :
    ∃ rOf mOf : ℕ → ℕ, RowData c M k rOf mOf := by
  have hper : ∀ n : ℕ, ∃ r m : ℕ, n ∈ Gstar c M k →
      (∃ t, r = shortcutStep^[t] (3 * n + 2) ∧ r ≤ k ^ 100) ∧
      (∀ j < m, ∀ s < 64, 15 < shortcutStep^[64 * j + s] r) ∧
      ((∀ t < M k / 2, 15 < shortcutStep^[t] r) → M k / 256 ≤ m) := by
    intro n
    by_cases hn : n ∈ Gstar c M k
    · rw [Gstar, Finset.mem_filter] at hn
      obtain ⟨-, tB, τ, -, -, hrle, -⟩ := hn
      set r := shortcutStep^[τ] (shortcutStep^[tB] (3 * n + 2)) with hr
      obtain ⟨m, hdep, hlarge⟩ := exists_blockCount r (M k)
      refine ⟨r, m, fun _ => ⟨⟨τ + tB, ?_, hrle⟩, hdep, hlarge⟩⟩
      rw [hr, Function.iterate_add_apply]
    · exact ⟨0, 0, fun h => absurd h hn⟩
  choose rOf mOf h using hper
  exact ⟨rOf, mOf, ⟨fun n hn => (h n hn).1, fun n hn => (h n hn).2.1,
    fun n hn => (h n hn).2.2⟩⟩

/-- Eventual consumer bound with the `RowData`-existence hypothesis
discharged.  Replica forms and the four eventual bounds remain. -/
theorem orientCount_consumer_eventual_of_bounds {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp : ℝ} {k0 : ℕ}
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ k0, ∀ rOf mOf, RowData c M k rOf mOf →
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    ∀ k ≥ max k0 1,
      (orientCount reachesOneBoolA formXA form3x2A true false
          (2 ^ k) : ℝ)
        ≤ (|Cclock| + |Cr| + 439 * max (Cp + 3463 * Cm) 0)
          * ((2 : ℝ) ^ k
            / (k : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4)) :=
  orientCount_consumer_eventual hM hmerger hclock hrestart
    (fun k _ => rowData_exists c M k) hP

end CollatzConjecture.MinimalChainAssembly


/-!
# Restart/record fiber bound, stage 2: counting core + landed record inequality

Formalizes the counting core of the restart/record fiber bound
(distortion proof n-9d1842e2b7, audited n-db27262679; formalization
ranking n-329d29f5d7), with the sketch statement of n-329d29f5d7
corrected adversarially:

* `Finset.Icc t₀ (t₀ + Tcount)` has `Tcount + 1` values, not
  `Tcount` (the sketch bound is `0` at `Tcount = 0` while fibers
  are nonempty, so it is false as printed);
* the odd count `j` is `Θ(k)`, not `O(1)`; what saves the bound is
  that at fixed time `t` at most **two** values of `j` occur
  (proved here from the record inequality plus the octave factor-2
  range for `B = 3n+2`), not `Jmax + 1` classes;
* the octave bounds on `B` and the range condition `j ≤ 3R/4`
  (so `r - j/3 ≥ R/4`) are explicit hypotheses here; the sketch
  omitted both.

The record inequality itself is an explicit hypothesis
(`hrecord`), in exactly the form landed as
`RecordInequality.record_inequality` (jshufro n-58f76d56d6):
`r - j/3 ≤ 3^j * B / 2^t ≤ r`.  Instantiating it from the landed
module is stage 2 below; the brief's clock-window bound on
`Tcount` and `Jmax = 6k` are stage 3 at the end of this file.

Conclusion: with `L = ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1`,
`S.card ≤ (Tcount + 1) * 2 * L`.  At the brief's parameters
(`Bmax = 2^(k+3)`, `Jmax = 6k`, `Tcount = O(√k log k)`) this is
the `200 k² log₂k · Q/R` distortion bound shape; that arithmetic
is checked in the accompanying `verify.py`, not in Lean here.

Credits: anton (64-step brief n-a9bd8a5d1a), jshufro (landed
record inequality), mali (restart audit n-6afe26e238).
Neither callback discharged; Collatz not proved.
-/

namespace RestartRecordFiber

open Finset

/-- Abstract ratio bound: from `R/4 < C * B / A` and `B ≤ Bmax`,
`A / C < 4 * Bmax / R`. -/
lemma ratio_lt {A C B Bmax R : ℚ} (hA : 0 < A) (hC : 0 < C)
    (hR : 0 < R) (hB : B ≤ Bmax) (h : R / 4 < C * B / A) :
    A / C < 4 * Bmax / R := by
  rw [div_lt_iff₀ hC, div_mul_eq_mul_div, lt_div_iff₀ hR]
  have h1 : R / 4 * A < C * B := (lt_div_iff₀ hA).mp h
  have h2 : C * B ≤ C * Bmax :=
    mul_le_mul_of_nonneg_left hB hC.le
  nlinarith [h1, h2]

/-- Two rows at the same time have odd counts differing by at most
one (in the direction stated; apply twice for the absolute value).
This replaces the sketch's `Jmax + 1` classes by two per time. -/
lemma oddCount_le_succ {R r t j₁ j₂ B₁ B₂ Bmin Bmax : ℕ}
    (hR : 0 < R) (hrR : R < 2 * r) (hr : r ≤ R)
    (hB₁ : B₁ ≤ Bmax) (hB₂ : Bmin ≤ B₂) (hBmax : Bmax ≤ 2 * Bmin)
    (hj₁ : (j₁ : ℚ) ≤ 3 * R / 4)
    (hlo₁ : (r : ℚ) - j₁ / 3 ≤ 3 ^ j₁ * B₁ / 2 ^ t)
    (hhi₂ : 3 ^ j₂ * (B₂ : ℚ) / 2 ^ t ≤ (r : ℚ)) :
    j₂ ≤ j₁ + 1 := by
  by_contra hcon
  push Not at hcon
  have hpow : (9 : ℚ) * 3 ^ j₁ ≤ 3 ^ j₂ := by
    have h1 : (3 : ℚ) ^ (j₁ + 2) ≤ 3 ^ j₂ :=
      pow_le_pow_right₀ (by norm_num) hcon
    have h2 : (3 : ℚ) ^ (j₁ + 2) = 9 * 3 ^ j₁ := by ring
    linarith
  have hB : (B₁ : ℚ) ≤ 2 * B₂ := by
    have h : B₁ ≤ 2 * B₂ :=
      le_trans hB₁ (le_trans hBmax (by omega))
    exact_mod_cast h
  have hpos : (0 : ℚ) < 2 ^ t := by positivity
  have h3 : (0 : ℚ) < 3 ^ j₁ := by positivity
  have hlow : (R : ℚ) / 4 < 3 ^ j₁ * B₁ / 2 ^ t := by
    have hrr : (R : ℚ) / 2 < r := by
      have h : (R : ℚ) < 2 * r := by exact_mod_cast hrR
      linarith
    linarith
  have hlow' : (R : ℚ) / 4 * 2 ^ t < 3 ^ j₁ * B₁ :=
    (lt_div_iff₀ hpos).mp hlow
  have hstep1 : (9 : ℚ) * 3 ^ j₁ * B₂ ≤ 3 ^ j₂ * B₂ :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  have hstep2 : (9 : ℚ) / 2 * (3 ^ j₁ * B₁) ≤ 9 * 3 ^ j₁ * B₂ := by
    nlinarith [hB, h3, mul_nonneg h3.le (show (0 : ℚ) ≤ B₂ by positivity)]
  have hkey : (9 : ℚ) / 8 * R < 3 ^ j₂ * B₂ / 2 ^ t := by
    rw [lt_div_iff₀ hpos]
    nlinarith [hlow', hstep1, hstep2, hpos]
  have hrR' : (r : ℚ) ≤ R := by exact_mod_cast hr
  have hR' : (0 : ℚ) < R := by exact_mod_cast hR
  linarith

/-- Within one `(t, j)` class, the values `B = 3n+2` lie in an
interval of length `< L`. -/
lemma class_diff_lt {R r t j Jmax Bmax B₁ B₂ : ℕ}
    (hR : 0 < R) (hrR : R < 2 * r)
    (hj : j ≤ Jmax) (hjR : (j : ℚ) ≤ 3 * R / 4)
    (hB₁ : B₁ ≤ Bmax) (hle : B₁ ≤ B₂)
    (hlo₁ : (r : ℚ) - j / 3 ≤ 3 ^ j * B₁ / 2 ^ t)
    (hhi₁ : 3 ^ j * (B₁ : ℚ) / 2 ^ t ≤ (r : ℚ))
    (hlo₂ : (r : ℚ) - j / 3 ≤ 3 ^ j * B₂ / 2 ^ t)
    (hhi₂ : 3 ^ j * (B₂ : ℚ) / 2 ^ t ≤ (r : ℚ)) :
    (B₂ : ℚ) - B₁ < ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1 := by
  have hpos : (0 : ℚ) < 2 ^ t := by positivity
  have h3 : (0 : ℚ) < 3 ^ j := by positivity
  have hR' : (0 : ℚ) < R := by exact_mod_cast hR
  have hlow : (R : ℚ) / 4 < 3 ^ j * B₁ / 2 ^ t := by
    have hrr : (R : ℚ) / 2 < r := by
      have h : (R : ℚ) < 2 * r := by exact_mod_cast hrR
      linarith
    linarith
  have hratio : (2 : ℚ) ^ t / 3 ^ j < 4 * Bmax / R :=
    ratio_lt hpos h3 hR' (by exact_mod_cast hB₁) hlow
  have hX : 3 ^ j * (B₂ : ℚ) / 2 ^ t - 3 ^ j * (B₁ : ℚ) / 2 ^ t ≤ (j : ℚ) / 3 := by
    linarith
  have hXeq : 3 ^ j * B₂ / 2 ^ t - 3 ^ j * B₁ / 2 ^ t
      = ((B₂ : ℚ) - B₁) / ((2 : ℚ) ^ t / 3 ^ j) := by
    field_simp
  have hdiff_nonneg : (0 : ℚ) ≤ B₂ - B₁ := by
    have h : (B₁ : ℚ) ≤ B₂ := by exact_mod_cast hle
    linarith
  have hmain : (B₂ : ℚ) - B₁
      ≤ ((2 : ℚ) ^ t / 3 ^ j) * (j / 3) := by
    have h := hX
    rw [hXeq] at h
    have hratio_pos : (0 : ℚ) < (2 : ℚ) ^ t / 3 ^ j := by positivity
    have := (div_le_iff₀ hratio_pos).mp h
    linarith [this]
  have hfloor : (4 : ℚ) * Jmax * Bmax / (3 * R)
      < ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1 := by
    by_contra hcon
    push Not at hcon
    have hle : ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1
        ≤ ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith [hcon]
    omega
  by_cases hJ : Jmax = 0
  · have hj0 : j = 0 := by omega
    have hle0 : (B₂ : ℚ) - B₁ ≤ 0 := by
      simpa [hj0] using hmain
    have hL : (1 : ℚ) ≤ ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1 := by
      have h : (0 : ℚ) ≤ ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ := by positivity
      linarith
    linarith
  · have hJpos : (0 : ℚ) < Jmax := by
      exact_mod_cast Nat.pos_of_ne_zero hJ
    have hratio_pos : (0 : ℚ) < (2 : ℚ) ^ t / 3 ^ j := by positivity
    have hstep : ((2 : ℚ) ^ t / 3 ^ j) * (j / 3)
        < (4 * Bmax / R) * (Jmax / 3) := by
      calc ((2 : ℚ) ^ t / 3 ^ j) * (j / 3)
          ≤ ((2 : ℚ) ^ t / 3 ^ j) * (Jmax / 3) := by
            apply mul_le_mul_of_nonneg_left _ hratio_pos.le
            have h : (j : ℚ) ≤ Jmax := by exact_mod_cast hj
            linarith
        _ < (4 * Bmax / R) * (Jmax / 3) :=
            mul_lt_mul_of_pos_right hratio (by linarith [hJpos])
    have heq : (4 * (Bmax : ℚ) / R) * (Jmax / 3)
        = 4 * Jmax * Bmax / (3 * R) := by
      field_simp
    linarith [hmain, hstep, hfloor, heq.le]

/-- **Restart/record fiber bound, counting core.**

`S` is the fiber of rows mapping to one restart value `r ∈ (R/2, R]`;
`time n` is the total landing time and `oddCount n` the number of
odd departures before `r`.  Hypotheses are exactly what the brief
supplies: clock window for `time`, `oddCount ≤ Jmax`, octave range
for `B = 3n+2`, `oddCount ≤ 3R/4`, and the landed record
inequality.  Conclusion: `S.card ≤ (Tcount + 1) * 2 * L` with
`L = ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1`. -/
theorem restart_fiber_card_le
    (S : Finset ℕ) (time oddCount : ℕ → ℕ)
    (t₀ Tcount Jmax Bmin Bmax R r : ℕ)
    (hR : 0 < R) (hrR : R < 2 * r) (hr : r ≤ R)
    (hBmax : Bmax ≤ 2 * Bmin)
    (htime : ∀ n ∈ S, time n ∈ Finset.Icc t₀ (t₀ + Tcount))
    (hjmax : ∀ n ∈ S, oddCount n ≤ Jmax)
    (hB : ∀ n ∈ S, Bmin ≤ 3 * n + 2 ∧ 3 * n + 2 ≤ Bmax)
    (hjR : ∀ n ∈ S, (oddCount n : ℚ) ≤ 3 * R / 4)
    (hrecord : ∀ n ∈ S,
      (r : ℚ) - oddCount n / 3
        ≤ 3 ^ oddCount n * ((3 * n + 2 : ℕ) : ℚ) / 2 ^ time n
      ∧ 3 ^ oddCount n * ((3 * n + 2 : ℕ) : ℚ) / 2 ^ time n ≤ (r : ℚ)) :
    S.card ≤ (Tcount + 1) * 2
      * (⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1) := by
  set L := ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1 with hLdef
  have hLpos : 0 < L := by omega
  -- Per-time bound: at most two odd-count values, each class
  -- injects into `range L` by `B mod L`.
  have hper : ∀ t, (S.filter (fun n => time n = t)).card ≤ 2 * L := by
    intro t
    by_cases hempty : S.filter (fun n => time n = t) = ∅
    · simp [hempty]
    · set St := S.filter (fun n => time n = t) with hSt
      have hne : (St.image oddCount).Nonempty := by
        rw [Finset.image_nonempty]
        exact Finset.nonempty_iff_ne_empty.mpr hempty
      set j₀ := (St.image oddCount).min' hne with hj₀def
      have hj₀mem : j₀ ∈ St.image oddCount := Finset.min'_mem _ _
      obtain ⟨n₀, hn₀St, hn₀j⟩ := Finset.mem_image.mp hj₀mem
      have hn₀S : n₀ ∈ S := (Finset.mem_filter.mp hn₀St).1
      have hn₀t : time n₀ = t := (Finset.mem_filter.mp hn₀St).2
      have hmaps : ∀ n ∈ St,
          (oddCount n - j₀, (3 * n + 2) % L)
            ∈ Finset.range 2 ×ˢ Finset.range L := by
        intro n hnSt
        have hnS : n ∈ S := (Finset.mem_filter.mp hnSt).1
        have hnt : time n = t := (Finset.mem_filter.mp hnSt).2
        have hj₀le : j₀ ≤ oddCount n :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨n, hnSt, rfl⟩)
        have hjle : oddCount n ≤ j₀ + 1 := by
          have h := oddCount_le_succ (R := R) (r := r) (t := t)
            (j₁ := j₀) (j₂ := oddCount n)
            (B₁ := 3 * n₀ + 2) (B₂ := 3 * n + 2)
            (Bmin := Bmin) (Bmax := Bmax)
            hR hrR hr (hB n₀ hn₀S).2 (hB n hnS).1 hBmax
            (by rw [← hn₀j]; exact hjR n₀ hn₀S)
            (by rw [← hn₀j, ← hn₀t]; exact (hrecord n₀ hn₀S).1)
            (by rw [← hnt]; exact (hrecord n hnS).2)
          exact h
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, Nat.mod_lt _ hLpos⟩
      have hinj : Set.InjOn
          (fun n => (oddCount n - j₀, (3 * n + 2) % L)) St := by
        intro a ha b hb hab
        simp only [Finset.mem_coe] at ha hb
        have haS : a ∈ S := (Finset.mem_filter.mp ha).1
        have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
        have hat : time a = t := (Finset.mem_filter.mp ha).2
        have hbt : time b = t := (Finset.mem_filter.mp hb).2
        have hj₀a : j₀ ≤ oddCount a :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        have hj₀b : j₀ ≤ oddCount b :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
        have hja : oddCount a ≤ j₀ + 1 := by
          exact oddCount_le_succ (R := R) (r := r) (t := t)
            (j₁ := j₀) (j₂ := oddCount a)
            (B₁ := 3 * n₀ + 2) (B₂ := 3 * a + 2)
            (Bmin := Bmin) (Bmax := Bmax)
            hR hrR hr (hB n₀ hn₀S).2 (hB a haS).1 hBmax
            (by rw [← hn₀j]; exact hjR n₀ hn₀S)
            (by rw [← hn₀j, ← hn₀t]; exact (hrecord n₀ hn₀S).1)
            (by rw [← hat]; exact (hrecord a haS).2)
        have hjb : oddCount b ≤ j₀ + 1 := by
          exact oddCount_le_succ (R := R) (r := r) (t := t)
            (j₁ := j₀) (j₂ := oddCount b)
            (B₁ := 3 * n₀ + 2) (B₂ := 3 * b + 2)
            (Bmin := Bmin) (Bmax := Bmax)
            hR hrR hr (hB n₀ hn₀S).2 (hB b hbS).1 hBmax
            (by rw [← hn₀j]; exact hjR n₀ hn₀S)
            (by rw [← hn₀j, ← hn₀t]; exact (hrecord n₀ hn₀S).1)
            (by rw [← hbt]; exact (hrecord b hbS).2)
        have heq1 : oddCount a - j₀ = oddCount b - j₀ :=
          congrArg Prod.fst hab
        have heq2 : (3 * a + 2) % L = (3 * b + 2) % L :=
          congrArg Prod.snd hab
        have hjab : oddCount a = oddCount b := by omega
        -- Same (t, j) class: B-values differ by < L and agree mod L.
        have hdiff : ∀ x y : ℕ, x ∈ S → y ∈ S → time x = t →
            time y = t → oddCount x = oddCount y →
            3 * x + 2 ≤ 3 * y + 2 → 3 * y + 2 - (3 * x + 2) < L := by
          intro x y hxS hyS hxt hyt hxy hle
          have h := class_diff_lt (R := R) (r := r) (t := t)
            (j := oddCount x) (Jmax := Jmax) (Bmax := Bmax)
            (B₁ := 3 * x + 2) (B₂ := 3 * y + 2)
            hR hrR (hjmax x hxS) (hjR x hxS) (hB x hxS).2 hle
            (by rw [← hxt]; exact (hrecord x hxS).1)
            (by rw [← hxt]; exact (hrecord x hxS).2)
            (by rw [← hyt, hxy]; exact (hrecord y hyS).1)
            (by rw [← hyt, hxy]; exact (hrecord y hyS).2)
          have hcast : ((3 * y + 2 - (3 * x + 2) : ℕ) : ℚ)
              = (3 * y + 2 : ℚ) - (3 * x + 2) := by
            rw [Nat.cast_sub hle]; push_cast; ring
          have hLcast : ((L : ℕ) : ℚ)
              = ⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1 := by
            rw [hLdef]; push_cast; ring
          have : ((3 * y + 2 - (3 * x + 2) : ℕ) : ℚ) < L := by
            rw [hcast, hLcast]; push_cast at h; linarith [h]
          exact_mod_cast this
        rcases le_total (3 * a + 2) (3 * b + 2) with hle | hle
        · have hd := hdiff a b haS hbS hat hbt hjab hle
          have hdvd : L ∣ 3 * b + 2 - (3 * a + 2) :=
            (Nat.modEq_iff_dvd' hle).mp heq2
          have hzero : 3 * b + 2 - (3 * a + 2) = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd hd
          omega
        · have hd := hdiff b a hbS haS hbt hat hjab.symm hle
          have hdvd : L ∣ 3 * a + 2 - (3 * b + 2) :=
            (Nat.modEq_iff_dvd' hle).mp heq2.symm
          have hzero : 3 * a + 2 - (3 * b + 2) = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd hd
          omega
      calc St.card
          ≤ (Finset.range 2 ×ˢ Finset.range L).card :=
            Finset.card_le_card_of_injOn _ hmaps hinj
        _ = 2 * L := by simp
  -- Sum over the clock window.
  calc S.card
      = ∑ t ∈ Finset.Icc t₀ (t₀ + Tcount),
          (S.filter (fun n => time n = t)).card :=
        Finset.card_eq_sum_card_fiberwise htime
    _ ≤ ∑ _t ∈ Finset.Icc t₀ (t₀ + Tcount), 2 * L :=
        Finset.sum_le_sum (fun t _ => hper t)
    _ = (Tcount + 1) * 2 * L := by
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : t₀ + Tcount + 1 - t₀ = Tcount + 1 := by omega
        rw [hcard]
        simp [nsmul_eq_mul]
        ring

/-- **Stage 2 bridge.** The `hrecord` hypothesis of
`restart_fiber_card_le` is exactly jshufro's landed
`RecordInequality.record_inequality` (n-58f76d56d6, sha 587f382896ce)
applied at `x = 3n+2`, `t = time n`, with `oddCount n` taken to be
the landed odd-input count `J (time n) (3n+2)` and `r` the strict
record value `shortcutStep^[time n] (3n+2)`.  The landed form
`0 ≤ r - 3^J·B/2^t ≤ J/3` and the stage-1 form
`r - j/3 ≤ 3^j·B/2^t ≤ r` are the same pair of inequalities
(rearranged; `(3^J/2^t)·B = 3^J·B/2^t` by `ring_nf`-equal
association).  Adversarial note: strictness of the record is what
the landed theorem asks for and what the brief supplies, but it is
stronger than the inequality needs -- exact search (verify.py)
finds no non-strict-record violation, max excess ratio `3/4` of
`J/3` at the `1 -> 2 -> 1` cycle; no weakening is claimed here. -/
theorem restart_fiber_card_le_of_record
    (S : Finset ℕ) (time : ℕ → ℕ)
    (t₀ Tcount Jmax Bmin Bmax R r : ℕ)
    (hR : 0 < R) (hrR : R < 2 * r) (hr : r ≤ R)
    (hBmax : Bmax ≤ 2 * Bmin)
    (htime : ∀ n ∈ S, time n ∈ Finset.Icc t₀ (t₀ + Tcount))
    (hjmax : ∀ n ∈ S,
      CollatzConjecture.RecordInequality.J (time n) (3 * n + 2) ≤ Jmax)
    (hB : ∀ n ∈ S, Bmin ≤ 3 * n + 2 ∧ 3 * n + 2 ≤ Bmax)
    (hjR : ∀ n ∈ S,
      (CollatzConjecture.RecordInequality.J (time n) (3 * n + 2) : ℚ)
        ≤ 3 * R / 4)
    (hland : ∀ n ∈ S,
      CollatzConjecture.shortcutStep^[time n] (3 * n + 2) = r ∧
      ∀ i < time n,
        r < CollatzConjecture.shortcutStep^[i] (3 * n + 2)) :
    S.card ≤ (Tcount + 1) * 2
      * (⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1) := by
  apply restart_fiber_card_le S time
    (fun n => CollatzConjecture.RecordInequality.J (time n) (3 * n + 2))
    t₀ Tcount Jmax Bmin Bmax R r hR hrR hr hBmax htime hjmax hB hjR
  intro n hn
  obtain ⟨hval, hrec⟩ := hland n hn
  have h := CollatzConjecture.RecordInequality.record_inequality
    (time n) (3 * n + 2) (fun i hi => by rw [hval]; exact hrec i hi)
  rw [hval] at h
  obtain ⟨hlo, hhi⟩ := h
  have heq : (3 : ℚ) ^ CollatzConjecture.RecordInequality.J (time n) (3 * n + 2)
        / 2 ^ time n * ((3 * n + 2 : ℕ) : ℚ)
      = (3 : ℚ) ^ CollatzConjecture.RecordInequality.J (time n) (3 * n + 2)
        * ((3 * n + 2 : ℕ) : ℚ) / 2 ^ time n := by ring
  rw [heq] at hlo hhi
  constructor <;> linarith [hlo, hhi]

/-- Brief form (n-329d29f5d7 sketch hypothesis): earlier departures
above `R` (not merely above `r`) imply the strict record, since
`r ≤ R`.  This is the form the distortion proof supplies. -/
theorem restart_fiber_card_le_of_brief
    (S : Finset ℕ) (time : ℕ → ℕ)
    (t₀ Tcount Jmax Bmin Bmax R r : ℕ)
    (hR : 0 < R) (hrR : R < 2 * r) (hr : r ≤ R)
    (hBmax : Bmax ≤ 2 * Bmin)
    (htime : ∀ n ∈ S, time n ∈ Finset.Icc t₀ (t₀ + Tcount))
    (hjmax : ∀ n ∈ S,
      CollatzConjecture.RecordInequality.J (time n) (3 * n + 2) ≤ Jmax)
    (hB : ∀ n ∈ S, Bmin ≤ 3 * n + 2 ∧ 3 * n + 2 ≤ Bmax)
    (hjR : ∀ n ∈ S,
      (CollatzConjecture.RecordInequality.J (time n) (3 * n + 2) : ℚ)
        ≤ 3 * R / 4)
    (hbrief : ∀ n ∈ S,
      CollatzConjecture.shortcutStep^[time n] (3 * n + 2) = r ∧
      ∀ i < time n,
        R < CollatzConjecture.shortcutStep^[i] (3 * n + 2)) :
    S.card ≤ (Tcount + 1) * 2
      * (⌊(4 * Jmax * Bmax / (3 * R) : ℚ)⌋₊ + 1) :=
  restart_fiber_card_le_of_record S time t₀ Tcount Jmax Bmin Bmax R r
    hR hrR hr hBmax htime hjmax hB hjR
    (fun n hn => ⟨(hbrief n hn).1,
      fun i hi => lt_of_le_of_lt hr ((hbrief n hn).2 i hi)⟩)

/-! ## Stage 3: `Tcount` and `Jmax = 6k` from the brief's parameters

Brief parameters (anton n-a9bd8a5d1a; distortion n-9d1842e2b7;
assembly definitions n-5cc6763809): octave `2^k ≤ n < 2^(k+1)`,
clock centre `c k` with first-landing date `tB` within
`rad k = (√k+1)(log₂k+1)` of `c k`, restart delay `τ ≤ M k / 2`,
total time `t = tB + τ`, `R = k^100`.

* `Tcount = 2 * rad k + M k / 2`, `t₀ = c k - rad k`: the window
  `Icc t₀ (t₀ + Tcount)` contains every `t = tB + τ`.  Nat
  subtraction is safe: if `c k < rad k` then `t₀ = 0` and the
  upper end only grows.
* `Jmax = 6k`: landed `J t x = ∑ i < t, (step^[i] x) % 2 ≤ t`,
  and `t ≤ c k + rad k + M k / 2 ≤ 6k` by the explicit centre
  hypothesis `hc`.  Adversarial notes: `hc` is load-bearing --
  `c` is carried data, and the window inequality alone admits
  `tB = c k` arbitrarily large, so no `6k` bound follows without
  a centre bound; for the brief centre
  `c k ≈ (k - k^(1/4)) / (1 - log₂3/2) ≈ 4.82k`, `hc` holds
  from small `k` on (checked numerically in `verify.py`), but
  deriving it from the real-valued centre approximation is the
  clock input's job, not done here.  `J ≤ t` is sharp as a
  counting bound (all-odd parity pattern), so `6k` cannot be
  improved from `t ≤ 6k` alone.
* `Bmin = 3 * 2^k`, `Bmax = 6 * 2^k = 2 * Bmin`: octave gives
  `3 * 2^k + 2 ≤ B = 3n+2 ≤ 6 * 2^k - 1`.
* `hjR`: `J ≤ 6k ≤ 3 * k^100 / 4` from explicit `8 * k ≤ k^100`
  (true for `k ≥ 2`, false at `k = 1`; hypothesis kept explicit).

Conclusion floor argument simplifies:
`4 * (6k) * (6 * 2^k) / (3 * k^100) = 48 * k * 2^k / k^100`. -/

/-- Clock-window radius, as in the assembly definitions
(n-5cc6763809): `(√k + 1) * (log₂ k + 1)`, an upper bound for
`⌈√k⌉⌈log₂ k⌉`. -/
def clockRad (k : ℕ) : ℕ := (Nat.sqrt k + 1) * (Nat.log2 k + 1)

/-- Landed odd-input count is at most the time: each summand is a
parity bit. -/
lemma J_le_time (t x : ℕ) :
    CollatzConjecture.RecordInequality.J t x ≤ t := by
  simp only [MinimalChainThreshEq.J_eq_sum]
  calc (∑ i ∈ Finset.range t,
        CollatzConjecture.shortcutStep^[i] x % 2)
      ≤ ∑ _i ∈ Finset.range t, 1 :=
        Finset.sum_le_sum (fun i _ => by
          have h := Nat.mod_lt
            (CollatzConjecture.shortcutStep^[i] x)
            (show 0 < 2 by norm_num)
          omega)
    _ = t := by simp

/-- **Stage 3 bridge.** The `htime`/`hjmax`/`hB`/`hjR` hypotheses
of `restart_fiber_card_le_of_brief` at the brief's parameters:
`Tcount = 2 * clockRad k + M k / 2`, `Jmax = 6 * k`,
`Bmin = 3 * 2^k`, `Bmax = 6 * 2^k`, `R = k^100`.  Remaining
explicit inputs: centre bound `hc`, octave membership and the
`t = tB + τ` decomposition per row, the brief record property,
and `r ∈ (R/2, R]`.  The `Σ_r w_k(r)²` consumer is not claimed. -/
theorem restart_fiber_card_le_brief_params
    (S : Finset ℕ) (time : ℕ → ℕ) (c M : ℕ → ℕ) (k r : ℕ)
    (hk : 0 < k) (hkR : 8 * k ≤ k ^ 100)
    (hc : c k + clockRad k + M k / 2 ≤ 6 * k)
    (hrR : k ^ 100 < 2 * r) (hr : r ≤ k ^ 100)
    (hdata : ∀ n ∈ S, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
      ∃ tB τ, time n = tB + τ ∧
        |(tB : ℤ) - c k| ≤ clockRad k ∧ τ ≤ M k / 2)
    (hbrief : ∀ n ∈ S,
      CollatzConjecture.shortcutStep^[time n] (3 * n + 2) = r ∧
      ∀ i < time n,
        k ^ 100 < CollatzConjecture.shortcutStep^[i] (3 * n + 2)) :
    S.card ≤ (2 * clockRad k + M k / 2 + 1) * 2
      * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1) := by
  have hfloor : 4 * ((6 * k : ℕ) : ℚ) * ((6 * 2 ^ k : ℕ) : ℚ)
        / (3 * ((k ^ 100 : ℕ) : ℚ))
      = 48 * (k : ℚ) * 2 ^ k / (k : ℚ) ^ 100 := by
    have hk100 : (k : ℚ) ^ 100 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have htime_le : ∀ n ∈ S, time n ≤ 6 * k := by
    intro n hn
    obtain ⟨-, -, tB, τ, htime, hwin, hτ⟩ := hdata n hn
    have h2 : (tB : ℤ) ≤ c k + clockRad k := by
      have := (abs_le.mp hwin).2
      push_cast at this ⊢
      linarith
    omega
  have h := restart_fiber_card_le_of_brief S time
    (c k - clockRad k) (2 * clockRad k + M k / 2) (6 * k)
    (3 * 2 ^ k) (6 * 2 ^ k) (k ^ 100) r
    (pow_pos hk 100) hrR hr
    (by have heq : 6 * 2 ^ k = 2 * (3 * 2 ^ k) := by ring
        exact heq.le)
    (fun n hn => by
      obtain ⟨-, -, tB, τ, htime, hwin, hτ⟩ := hdata n hn
      have h1 : (c k : ℤ) ≤ tB + clockRad k := by
        have := (abs_le.mp hwin).1
        push_cast at this ⊢
        linarith
      have h2 : (tB : ℤ) ≤ c k + clockRad k := by
        have := (abs_le.mp hwin).2
        push_cast at this ⊢
        linarith
      simp only [Finset.mem_Icc]
      omega)
    (fun n hn => le_trans (J_le_time _ _) (htime_le n hn))
    (fun n hn => by
      obtain ⟨hlo, hhi, -⟩ := hdata n hn
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega)
    (fun n hn => by
      have hJ : CollatzConjecture.RecordInequality.J (time n) (3 * n + 2)
          ≤ 6 * k := le_trans (J_le_time _ _) (htime_le n hn)
      have hJ' : (CollatzConjecture.RecordInequality.J (time n)
          (3 * n + 2) : ℚ) ≤ 6 * k := by exact_mod_cast hJ
      have hkR' : 8 * (k : ℚ) ≤ ((k ^ 100 : ℕ) : ℚ) := by
        exact_mod_cast hkR
      linarith)
    hbrief
  rw [hfloor] at h
  exact h


/-! ## Stage 4: the `Σ_r w_k(r)^2` consumer

`w_k(r) = #{n ∈ G_k : restart n = r}` (distortion n-9d1842e2b7).
Generic step: if every fiber has card `≤ B` then
`Σ_{r ∈ restart '' G} w(r)^2 ≤ B * |G|`, since
`Σ_r w(r) = |G|` (fiberwise card) and `w(r)^2 = w(r) * w(r) ≤ B * w(r)`.
Instantiated at the stage-3 bound `B`.  Adversarial notes (verify.py):
the inequality is sharp (constant fiber sizes attain equality), but
the converse is false -- `Σ w^2 ≤ B * |G|` does not imply every
fiber `≤ B` (one fiber of size `B+1` plus enough singletons), so
this consumer cannot replace the max-weight bound; and it is vacuous
when `B ≥ |G|` since `Σ w^2 ≤ |G|^2` always.  The remaining inputs
are exactly stage 3's: centre bound `hc`, per-row octave/clock data,
brief record property, `restart n ∈ (k^100/2, k^100]`, plus a bound
on `|G|` itself (paper `|G_k| = O(Q)`, not formalized here). -/

/-- Restart weight: fiber card of `restart` over the row set `G`. -/
def restartWeight (G : Finset ℕ) (restart : ℕ → ℕ) (r : ℕ) : ℕ :=
  (G.filter (fun n => restart n = r)).card

/-- Generic consumer: uniform fiber bound `B` gives
`Σ_{r ∈ restart '' G} w(r)^2 ≤ B * |G|`. -/
theorem sum_restartWeight_sq_le (G : Finset ℕ) (restart : ℕ → ℕ)
    (B : ℕ) (hB : ∀ r, restartWeight G restart r ≤ B) :
    (∑ r ∈ G.image restart, (restartWeight G restart r) ^ 2)
      ≤ B * G.card := by
  have hsum : (∑ r ∈ G.image restart, restartWeight G restart r)
      = G.card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := G) (t := G.image restart) (f := restart)
      (fun n hn => Finset.mem_image.mpr ⟨n, hn, rfl⟩)]
    rfl
  calc (∑ r ∈ G.image restart, (restartWeight G restart r) ^ 2)
      ≤ ∑ r ∈ G.image restart, B * restartWeight G restart r := by
        apply Finset.sum_le_sum
        intro r _
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (hB r)
    _ = B * G.card := by
        rw [← Finset.mul_sum, hsum]

/-- **Stage 4 bridge.** Every restart fiber over `G` is bounded by
the stage-3 quantity, hence so is `Σ_r w(r)^2 / |G|`.  Hypotheses
are stage 3's, stated per row with `restart n` in place of the fixed
fiber value `r`. -/
theorem sum_restartWeight_sq_le_brief_params
    (G : Finset ℕ) (time restart : ℕ → ℕ) (c M : ℕ → ℕ) (k : ℕ)
    (hk : 0 < k) (hkR : 8 * k ≤ k ^ 100)
    (hc : c k + clockRad k + M k / 2 ≤ 6 * k)
    (hdata : ∀ n ∈ G, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
      ∃ tB τ, time n = tB + τ ∧
        |(tB : ℤ) - c k| ≤ clockRad k ∧ τ ≤ M k / 2)
    (hrange : ∀ n ∈ G, k ^ 100 < 2 * restart n ∧ restart n ≤ k ^ 100)
    (hbrief : ∀ n ∈ G,
      CollatzConjecture.shortcutStep^[time n] (3 * n + 2) = restart n ∧
      ∀ i < time n,
        k ^ 100 < CollatzConjecture.shortcutStep^[i] (3 * n + 2)) :
    (∑ r ∈ G.image restart, (restartWeight G restart r) ^ 2)
      ≤ ((2 * clockRad k + M k / 2 + 1) * 2
          * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1)) * G.card := by
  apply sum_restartWeight_sq_le
  intro r
  by_cases hempty : G.filter (fun n => restart n = r) = ∅
  · unfold restartWeight
    rw [hempty]
    simp
  · obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hn₀G : n₀ ∈ G := (Finset.mem_filter.mp hn₀).1
    have hn₀r : restart n₀ = r := (Finset.mem_filter.mp hn₀).2
    unfold restartWeight
    apply restart_fiber_card_le_brief_params _ time c M k r hk hkR hc
    · rw [← hn₀r]; exact (hrange n₀ hn₀G).1
    · rw [← hn₀r]; exact (hrange n₀ hn₀G).2
    · intro n hn
      exact hdata n (Finset.mem_filter.mp hn).1
    · intro n hn
      have hnG : n ∈ G := (Finset.mem_filter.mp hn).1
      have hnr : restart n = r := (Finset.mem_filter.mp hn).2
      exact ⟨by rw [← hnr]; exact (hbrief n hnG).1, (hbrief n hnG).2⟩

end RestartRecordFiber


/-! ## Stage 5: identification with assembly `Gstar` / `RowData`

Stages 1-4 (above, reproduced) bound restart fibers over an
abstract row set `G` with abstract `time`/`restart` functions
satisfying per-row hypotheses.  The assembly parts 1-6 (above,
reproduced) define `Gstar c M k` and `RowData c M k rOf mOf`.
This stage identifies the two: there are canonical `time` and
`restart` functions on `Gstar` -- `time n = tB + τ` where `tB` is
the first-below-`H k` date of the `3n+2` arm and `τ` the first
further date at height `≤ k^100`, `restart n` the value there --
such that

* the same `restart` serves as the `rOf` of a `RowData`
  (with some `mOf`), and
* stage 4's `Σ_r w(r)^2` bound holds with `G = Gstar c M k`.

Adversarial notes (verify.py, run before posting):

* The identification is existential, not for all `RowData`:
  `RowData`'s fields do not include the range
  `k^100/2 < rOf n`, first-entry minimality, or
  `rOf n = shortcutStep^[time n] (3n+2)` for the canonical
  `time`; an abstract countermodel satisfies the fields with
  `rOf` far below `k^100/2`.  Since `hP` in the assembly is
  quantified over all `RowData`, this stage does not discharge
  or weaken `hP`; it only pins the distortion-side weights
  `w_k(r)` to the canonical restart values, which do form one
  admissible `RowData`.
* One extra hypothesis is load-bearing and is NOT implied by
  stage 3/4's `8k ≤ k^100`: `hH : k^100 < H k`.  Before `tB`
  the orbit is only known to be `≥ H k`, so the brief record
  property (all earlier departures `> k^100`) and the range
  lower bound at `τ = 0` need `H k > k^100`.  Numerically
  `H k = 2^(⌊√⌊√k⌋⌋)` exceeds `k^100` only for `k` above
  roughly `2^50` (verify.py), so this is an eventual,
  very-large-`k` identification, not a finite-`k` one.
* Canonical data are unique on `Gstar`: `tB` by
  `FirstBelow.unique`, `τ` by first-entry minimality
  (`canonical_unique` below), so `time`/`restart` do not
  depend on the choices made in the construction.
* `rad` (assembly) and `clockRad` (stage 3) are the same
  definition, `rfl`-equal; the centre hypothesis `hc` is
  stated with `rad` here and converted definitionally.
  Deriving `hc` and `hH` eventually, and `|Gstar| = O(Q)`,
  remain open inputs.  Neither callback discharged;
  Collatz not proved. -/

namespace RestartGstarIdentification

open CollatzConjecture.MinimalChainAssembly RestartRecordFiber

/-- Assembly `rad` and stage-3 `clockRad` are definitionally equal. -/
lemma rad_eq_clockRad (k : ℕ) : rad k = clockRad k := rfl

/-- One shortcut step at worst halves: `x ≤ 2 * shortcutStep x`.
This turns a previous departure `> k^100` into the range lower
bound `k^100 < 2 * restart`. -/
lemma le_two_shortcutStep (x : ℕ) :
    x ≤ 2 * CollatzConjecture.shortcutStep x := by
  simp only [MinimalChainThreshEq.shortcutStep_eq]
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    omega
  · omega

/-- `H k ≤ 2^k`: the landing height is below the octave, so
`tB = 0` is impossible for octave rows (`3n+2 ≥ 3·2^k+2 > H k`)
and canonical `time` is positive. -/
lemma H_le_two_pow (k : ℕ) : H k ≤ 2 ^ k := by
  unfold H U
  apply Nat.pow_le_pow_right (by norm_num)
  exact le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)

/-- Canonical restart data are unique: first-below date by
`FirstBelow.unique`, delay by first-entry minimality.  Hence
`time = tB + τ` and the restart value are well-defined on
`Gstar`, independent of witness choices. -/
theorem canonical_unique {c M : ℕ → ℕ} {k n tB τ tB' τ' : ℕ}
    (hFB : FirstBelow k (3 * n + 2) tB)
    (hle : CollatzConjecture.shortcutStep^[τ]
      (CollatzConjecture.shortcutStep^[tB] (3 * n + 2)) ≤ k ^ 100)
    (hmin : ∀ s < τ, k ^ 100 <
      CollatzConjecture.shortcutStep^[s]
        (CollatzConjecture.shortcutStep^[tB] (3 * n + 2)))
    (hFB' : FirstBelow k (3 * n + 2) tB')
    (hle' : CollatzConjecture.shortcutStep^[τ']
      (CollatzConjecture.shortcutStep^[tB'] (3 * n + 2)) ≤ k ^ 100)
    (hmin' : ∀ s < τ', k ^ 100 <
      CollatzConjecture.shortcutStep^[s]
        (CollatzConjecture.shortcutStep^[tB'] (3 * n + 2))) :
    tB = tB' ∧ τ = τ' := by
  have htB : tB = tB' := FirstBelow.unique hFB hFB'
  subst htB
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · by_contra h
    push Not at h
    exact absurd (hmin τ' h) (not_lt.mpr hle')
  · by_contra h
    push Not at h
    exact absurd (hmin' τ h) (not_lt.mpr hle)

/-- **Stage 5 identification.**  For `c M k` with centre bound
`hc`, `8k ≤ k^100`, and the load-bearing eventual hypothesis
`hH : k^100 < H k`, there exist canonical `time`, `restart`,
`mOf` such that `restart` is the `rOf` of a `RowData`, every
`Gstar` row carries its canonical `tB + τ` decomposition, and
stage 4's `Σ_r w(r)^2` bound holds at `G = Gstar c M k`. -/
theorem exists_canonical_restart_gstar
    (c M : ℕ → ℕ) (k : ℕ)
    (hk : 0 < k) (hkR : 8 * k ≤ k ^ 100)
    (hc : c k + rad k + M k / 2 ≤ 6 * k)
    (hH : k ^ 100 < H k) :
    ∃ time restart mOf : ℕ → ℕ,
      RowData c M k restart mOf ∧
      (∀ n ∈ Gstar c M k, ∃ tB τ,
        time n = tB + τ ∧
        restart n = CollatzConjecture.shortcutStep^[time n] (3 * n + 2) ∧
        FirstBelow k (3 * n + 2) tB ∧
        |(tB : ℤ) - c k| ≤ rad k ∧ τ ≤ M k / 2 ∧
        restart n ≤ k ^ 100 ∧
        ∀ s < τ, k ^ 100 <
          CollatzConjecture.shortcutStep^[s]
            (CollatzConjecture.shortcutStep^[tB] (3 * n + 2))) ∧
      (∑ r ∈ (Gstar c M k).image restart,
          (restartWeight (Gstar c M k) restart r) ^ 2)
        ≤ ((2 * clockRad k + M k / 2 + 1) * 2
            * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1))
          * (Gstar c M k).card := by
  -- Canonical per-row data, dummy outside `Gstar`.
  have hper : ∀ n : ℕ, ∃ time restart m : ℕ, n ∈ Gstar c M k →
      (∃ tB τ, time = tB + τ ∧
        restart = CollatzConjecture.shortcutStep^[time] (3 * n + 2) ∧
        FirstBelow k (3 * n + 2) tB ∧
        |(tB : ℤ) - c k| ≤ rad k ∧ τ ≤ M k / 2 ∧
        restart ≤ k ^ 100 ∧
        ∀ s < τ, k ^ 100 <
          CollatzConjecture.shortcutStep^[s]
            (CollatzConjecture.shortcutStep^[tB] (3 * n + 2))) ∧
      (∀ j < m, ∀ s < 64,
        15 < CollatzConjecture.shortcutStep^[64 * j + s] restart) ∧
      ((∀ t < M k / 2,
        15 < CollatzConjecture.shortcutStep^[t] restart) →
        M k / 256 ≤ m) := by
    intro n
    by_cases hn : n ∈ Gstar c M k
    · obtain ⟨hnC, tB, τ, hFB, hτ, hrle, hmin⟩ := mem_Gstar.mp hn
      obtain ⟨-, hClock, -⟩ := mem_Cstar.mp hnC
      obtain ⟨tA, tB0, -, hwin, -, hFB0⟩ := hClock
      have htB : tB = tB0 := FirstBelow.unique hFB hFB0
      subst htB
      set restart := CollatzConjecture.shortcutStep^[τ]
        (CollatzConjecture.shortcutStep^[tB] (3 * n + 2)) with hrestart
      obtain ⟨m, hdep, hlarge⟩ := exists_blockCount restart (M k)
      refine ⟨tB + τ, restart, m, fun _ => ⟨⟨tB, τ, rfl, ?_, hFB,
        hwin, hτ, hrle, hmin⟩, hdep, hlarge⟩⟩
      rw [hrestart, show tB + τ = τ + tB from Nat.add_comm _ _,
        Function.iterate_add_apply]
    · exact ⟨0, 0, 0, fun h => absurd h hn⟩
  choose time restart mOf h using hper
  -- Per-row consequences of the canonical bundle.
  have hoct : ∀ n ∈ Gstar c M k, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) :=
    fun n hn => mem_octave.mp
      (Cstar_subset_octave c k (Gstar_subset_Cstar c M k hn))
  have hbrief : ∀ n ∈ Gstar c M k,
      CollatzConjecture.shortcutStep^[time n] (3 * n + 2) = restart n ∧
      ∀ i < time n,
        k ^ 100 < CollatzConjecture.shortcutStep^[i] (3 * n + 2) := by
    intro n hn
    obtain ⟨⟨tB, τ, htime, hrestart, hFB, -, -, -, hmin⟩, -, -⟩ := h n hn
    refine ⟨hrestart.symm, fun i hi => ?_⟩
    by_cases hitB : i < tB
    · exact lt_of_lt_of_le hH (hFB.2 i hitB)
    · have hs : i - tB < τ := by omega
      have hval := hmin (i - tB) hs
      have heq : CollatzConjecture.shortcutStep^[i] (3 * n + 2)
          = CollatzConjecture.shortcutStep^[i - tB]
            (CollatzConjecture.shortcutStep^[tB] (3 * n + 2)) := by
        conv_lhs => rw [show i = (i - tB) + tB by omega,
          Function.iterate_add_apply]
      rwa [heq]
  have hrange : ∀ n ∈ Gstar c M k,
      k ^ 100 < 2 * restart n ∧ restart n ≤ k ^ 100 := by
    intro n hn
    obtain ⟨⟨tB, τ, htime, hrestart, hFB, -, -, hrle, -⟩, -, -⟩ := h n hn
    refine ⟨?_, hrle⟩
    have htime_pos : 0 < time n := by
      by_contra h0
      push Not at h0
      have htB0 : tB = 0 := by omega
      subst htB0
      obtain ⟨hFB1, -⟩ := hFB
      simp only [Function.iterate_zero_apply] at hFB1
      have h1 := H_le_two_pow k
      have h2 := (hoct n hn).1
      omega
    obtain ⟨t', ht'⟩ : ∃ t', time n = t' + 1 :=
      ⟨time n - 1, by omega⟩
    have hprev : k ^ 100 <
        CollatzConjecture.shortcutStep^[t'] (3 * n + 2) :=
      (hbrief n hn).2 t' (by omega)
    have hstep : restart n = CollatzConjecture.shortcutStep
        (CollatzConjecture.shortcutStep^[t'] (3 * n + 2)) := by
      rw [hrestart, ht', Function.iterate_succ_apply']
    have hle := le_two_shortcutStep
      (CollatzConjecture.shortcutStep^[t'] (3 * n + 2))
    omega
  refine ⟨time, restart, mOf, ⟨?_, ?_, ?_⟩,
    fun n hn => (h n hn).1, ?_⟩
  · intro n hn
    obtain ⟨⟨tB, τ, htime, hrestart, -, -, -, hrle, -⟩, -, -⟩ := h n hn
    exact ⟨time n, hrestart, hrle⟩
  · intro n hn
    exact (h n hn).2.1
  · intro n hn
    exact (h n hn).2.2
  · apply sum_restartWeight_sq_le_brief_params (Gstar c M k) time restart
      c M k hk hkR
    · rwa [rad_eq_clockRad] at hc
    · intro n hn
      obtain ⟨tB, τ, htime, -, -, hwin, hτ, -, -⟩ := (h n hn).1
      exact ⟨(hoct n hn).1, (hoct n hn).2, tB, τ, htime,
        by rwa [rad_eq_clockRad] at hwin, hτ⟩
    · exact hrange
    · exact hbrief

end RestartGstarIdentification

/-! ## Restart/record fiber stage 6: `|Gstar| = O(Q)` from merger

Stage 5 left `|Gstar| = O(Q)`, `Q = 2^k / √k`, as a gap.  At the
level of the formal definitions this is **not** an unconditional
fact: `c` and `M` are carried data, and the only unconditional
inclusions are `Gstar ⊆ Cstar ⊆ octave`, giving `|Gstar| ≤ 2^k =
√k · Q`, whose ratio to `Q` is unbounded.  The `O(Q)` bound is
exactly the merger input `|Cstar| ≤ Cm · Q` (the same `hmerger`
hypothesis the assembly consumer already carries), restricted to
the subset `Gstar`.  This stage packages that restriction, its
eventual form, and the resulting `Σ_r w(r)^2 ≤ B · Cm · Q`
consumer, where `B` is stage 4/5's fiber factor.

Adversarial notes (verify.py, run before posting):
* Merger is load-bearing: abstractly `Gstar = Cstar = octave`
  satisfies both inclusions with `|Gstar| / Q = √k → ∞`, so no
  fixed `Cm` works without an extra input.  This is a statement
  about the formal definitions with arbitrary carried `c M`; for
  the brief's centre/`M ≈ k^(1/3)` the merger bound is the paper
  input, not proved here.
* Converse not claimed: `|Gstar| ≤ Cm · Q` does not imply the
  merger bound on `Cstar` (abstractly `Gstar = ∅`,
  `Cstar = octave`).
* `Cm ≥ 0` is derived, not assumed, for `k ≥ 1` (where `Q > 0`);
  at `k = 0`, `Q = 0` by the `√0` division and no sign conclusion
  is available, so `k ≥ 1` is explicit where needed.
* The card bound alone does not bound `Σ_r w(r)^2`: one fiber of
  size `N` gives `Σ w^2 = N^2`.  The consumer below therefore
  keeps stage 5's fiber factor `B`; it does not replace it.
  Neither callback discharged; Collatz not proved. -/

namespace RestartGstarCard

open CollatzConjecture.MinimalChainAssembly RestartRecordFiber
  RestartGstarIdentification

/-- `Q k = 2^k / √k`, the brief's normalisation. -/
noncomputable def Qk (k : ℕ) : ℝ := (2 : ℝ) ^ k / Real.sqrt k

lemma Qk_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Qk k := by
  unfold Qk
  apply div_pos (by positivity)
  apply Real.sqrt_pos.mpr
  exact_mod_cast hk

/-- The octave has exactly `2^k` elements. -/
theorem octave_card (k : ℕ) : (octave k).card = 2 ^ k := by
  unfold octave
  rw [Nat.card_Ico]
  have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  omega

/-- Unconditional bound from the inclusions alone:
`|Gstar| ≤ 2^k = √k · Q`.  This is not `O(Q)`; see the stage
header. -/
theorem Gstar_card_le_two_pow (c M : ℕ → ℕ) (k : ℕ) :
    (Gstar c M k).card ≤ 2 ^ k := by
  calc (Gstar c M k).card ≤ (octave k).card :=
        Finset.card_le_card
          (le_trans (Gstar_subset_Cstar c M k)
            (Cstar_subset_octave c k))
    _ = 2 ^ k := octave_card k

/-- **`|Gstar| = O(Q)` from merger.**  The merger hypothesis is
stated in exactly the assembly consumer's form
`|Cstar| ≤ Cm * 2^k / √k`; restricting to `Gstar ⊆ Cstar` gives
`|Gstar| ≤ Cm * Q k`. -/
theorem Gstar_card_le_of_merger {c M : ℕ → ℕ} {k : ℕ} {Cm : ℝ}
    (hmerger : ((Cstar c k).card : ℝ)
      ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    ((Gstar c M k).card : ℝ) ≤ Cm * Qk k := by
  have hle : ((Gstar c M k).card : ℝ) ≤ ((Cstar c k).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Gstar_subset_Cstar c M k)
  refine le_trans hle ?_
  unfold Qk
  rwa [mul_div_assoc] at hmerger

/-- The merger constant is nonnegative for `k ≥ 1`, derived from
`0 ≤ |Cstar| ≤ Cm * Q` and `Q > 0`; not an extra assumption. -/
theorem Cm_nonneg_of_merger {c : ℕ → ℕ} {k : ℕ} {Cm : ℝ}
    (hk : 1 ≤ k)
    (hmerger : ((Cstar c k).card : ℝ)
      ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    0 ≤ Cm := by
  have hG := Gstar_card_le_of_merger (M := fun _ => 0) hmerger
  have hcard : (0 : ℝ) ≤ ((Gstar c (fun _ => 0) k).card : ℝ) := by
    positivity
  have hQ := Qk_pos hk
  nlinarith [hG, hcard, hQ]

/-- Eventual form: merger for all large `k` gives
`|Gstar| ≤ Cm * Q k` for all large `k`, with `Cm ≥ 0`. -/
theorem Gstar_card_le_eventually {c M : ℕ → ℕ} {Cm : ℝ} {k0 : ℕ}
    (hmerger : ∀ k ≥ k0, ((Cstar c k).card : ℝ)
      ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    0 ≤ Cm ∧ ∀ k ≥ max k0 1,
      ((Gstar c M k).card : ℝ) ≤ Cm * Qk k := by
  refine ⟨Cm_nonneg_of_merger (le_max_right k0 1)
    (hmerger _ (le_max_left k0 1)), fun k hk => ?_⟩
  exact Gstar_card_le_of_merger (hmerger k (le_trans (le_max_left k0 1) hk))

/-- **Stage 6 consumer.**  Stage 5's canonical restart data plus
merger: the same `time`/`restart`/`mOf` serve as a `RowData`,
carry the canonical decomposition, and satisfy
`Σ_r w(r)^2 ≤ B * (Cm * Q k)` in `ℝ`, where `B` is stage 4/5's
fiber factor `((2·clockRad k + M k/2 + 1)·2·(⌊48k·2^k/k^100⌋₊+1))`.
The fiber factor is kept: the card bound alone does not bound
`Σ w^2` (one large fiber). -/
theorem exists_canonical_restart_gstar_of_merger
    (c M : ℕ → ℕ) (k : ℕ) {Cm : ℝ}
    (hk : 0 < k) (hkR : 8 * k ≤ k ^ 100)
    (hc : c k + rad k + M k / 2 ≤ 6 * k)
    (hH : k ^ 100 < H k)
    (hmerger : ((Cstar c k).card : ℝ)
      ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    ∃ time restart mOf : ℕ → ℕ,
      RowData c M k restart mOf ∧
      (∀ n ∈ Gstar c M k, ∃ tB τ,
        time n = tB + τ ∧
        restart n = CollatzConjecture.shortcutStep^[time n] (3 * n + 2) ∧
        FirstBelow k (3 * n + 2) tB ∧
        |(tB : ℤ) - c k| ≤ rad k ∧ τ ≤ M k / 2 ∧
        restart n ≤ k ^ 100 ∧
        ∀ s < τ, k ^ 100 <
          CollatzConjecture.shortcutStep^[s]
            (CollatzConjecture.shortcutStep^[tB] (3 * n + 2))) ∧
      ((∑ r ∈ (Gstar c M k).image restart,
          (restartWeight (Gstar c M k) restart r) ^ 2 : ℕ) : ℝ)
        ≤ (((2 * clockRad k + M k / 2 + 1) * 2
            * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1) : ℕ) : ℝ)
          * (Cm * Qk k) := by
  obtain ⟨time, restart, mOf, hrow, hdecomp, hsum⟩ :=
    exists_canonical_restart_gstar c M k hk hkR hc hH
  refine ⟨time, restart, mOf, hrow, hdecomp, ?_⟩
  have hcard := Gstar_card_le_of_merger (M := M) hmerger
  have hB : (0 : ℝ) ≤ (((2 * clockRad k + M k / 2 + 1) * 2
      * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1) : ℕ) : ℝ) := by
    positivity
  calc ((∑ r ∈ (Gstar c M k).image restart,
          (restartWeight (Gstar c M k) restart r) ^ 2 : ℕ) : ℝ)
      ≤ (((2 * clockRad k + M k / 2 + 1) * 2
            * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1))
          * (Gstar c M k).card : ℕ) := by exact_mod_cast hsum
    _ = (((2 * clockRad k + M k / 2 + 1) * 2
            * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1) : ℕ) : ℝ)
          * ((Gstar c M k).card : ℝ) := by push_cast; ring
    _ ≤ (((2 * clockRad k + M k / 2 + 1) * 2
            * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1) : ℕ) : ℝ)
          * (Cm * Qk k) :=
        mul_le_mul_of_nonneg_left hcard hB

end RestartGstarCard

/-!
# Lean restart/record fiber stage 7: explicit `hH` threshold

Stage 5's canonical identification and stage 6's merger consumer both
carry the hypothesis `hH : k ^ 100 < H k`, where
`H k = 2 ^ (U k)` and `U k = Nat.sqrt (Nat.sqrt k) ≈ k ^ (1/4)`.
This stage discharges `hH` (and the side conditions `0 < k`,
`8 * k ≤ k ^ 100`) for every `k ≥ 5200 ^ 4 = 731161600000000`,
leaving only the centre bound `hc` and merger as hypotheses of the
eventual consumer.

Proof: `k < (U k + 1) ^ 4`, so `k ^ 100 < (U k + 1) ^ 400`, and
`(t + 1) ^ 400 ≤ 2 ^ t` for `t ≥ 5200` by writing `s = t / 400 ≥ 13`,
using `t + 1 ≤ 400 * (s + 1) ≤ 2 ^ s` (the last by induction from
`s = 13`, where `400 * 14 = 5600 ≤ 8192 = 2 ^ 13`), hence
`(t + 1) ^ 400 ≤ (2 ^ s) ^ 400 = 2 ^ (400 * s) ≤ 2 ^ t`.

The threshold is explicit but **not sharp**: the bound
`(t + 1) ^ 400 ≤ 2 ^ t` already holds from `t = 4905` (exact check
`4905..5199`, proof here from `5200`) and fails at `t = 4904`; `hH`
fails at `k = 4905 ^ 4 - 1` (the end of the `U k = 4904` interval),
so no eventual threshold below `4905 ^ 4` can work, and exact
interval-end checks show `4905 ^ 4` itself works.  `5200 ^ 4`
overshoots that true eventual threshold by a factor of about `1.26`.  Below the threshold
`hH` is not monotone in `k`: `U k` is constant on
`[m ^ 4, (m + 1) ^ 4)` while `k ^ 100` grows, so `hH` can hold at
the start of such an interval and fail at its end.  Neither callback
is discharged and Collatz is not proved: `hc`, merger, clock,
restart and `hP` remain hypotheses, `hP` the single open input.
-/

namespace RestartHHThreshold

open CollatzConjecture.MinimalChainAssembly RestartRecordFiber
  RestartGstarIdentification RestartGstarCard

/-- Key exponential bound: `400 * (s + 1) ≤ 2 ^ s` for `s ≥ 13`.
Sharp at the base in the sense that it fails at `s = 12`
(`400 * 13 = 5200 > 4096 = 2 ^ 12`). -/
lemma four_hundred_succ_le_two_pow {s : ℕ} (hs : 13 ≤ s) :
    400 * (s + 1) ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h400 : 400 ≤ 2 ^ n :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [pow_succ]; ring
      omega

/-- `(t + 1) ^ 400 ≤ 2 ^ t` for `t ≥ 5200 = 400 * 13`. -/
lemma succ_pow_four_hundred_le_two_pow {t : ℕ} (ht : 5200 ≤ t) :
    (t + 1) ^ 400 ≤ 2 ^ t := by
  set s := t / 400 with hsdef
  have hs : 13 ≤ s := by
    rw [hsdef, Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have h1 : t + 1 ≤ 400 * (s + 1) := by
    have hmod : t % 400 < 400 := Nat.mod_lt t (by norm_num)
    have hdecomp : 400 * (t / 400) + t % 400 = t :=
      Nat.div_add_mod t 400
    omega
  calc (t + 1) ^ 400 ≤ (400 * (s + 1)) ^ 400 :=
        Nat.pow_le_pow_left h1 400
    _ ≤ (2 ^ s) ^ 400 :=
        Nat.pow_le_pow_left (four_hundred_succ_le_two_pow hs) 400
    _ = 2 ^ (400 * s) := by
        rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ t :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le t 400)

/-- `k < (U k + 1) ^ 4`, from `k < (√k + 1) ^ 2` and
`√k < (U k + 1) ^ 2`. -/
lemma k_lt_succ_U_pow_four (k : ℕ) : k < (U k + 1) ^ 4 := by
  have h1 : Nat.sqrt k < (U k + 1) ^ 2 := by
    simpa [U, pow_two] using Nat.lt_succ_sqrt (Nat.sqrt k)
  have h2 : k < (Nat.sqrt k + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt k
  have h3 : Nat.sqrt k + 1 ≤ (U k + 1) ^ 2 := h1
  calc k < (Nat.sqrt k + 1) ^ 2 := h2
    _ ≤ ((U k + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = (U k + 1) ^ 4 := by ring

/-- `5200 ≤ U k` once `5200 ^ 4 ≤ k`. -/
lemma U_ge_of_ge {k : ℕ} (hk : 5200 ^ 4 ≤ k) : 5200 ≤ U k := by
  unfold U
  rw [Nat.le_sqrt, Nat.le_sqrt]
  have h : 5200 * 5200 * (5200 * 5200) = 5200 ^ 4 := by ring
  omega

/-- **Explicit `hH` threshold.**  For every `k ≥ 5200 ^ 4`
(`= 731161600000000`, `log₂ k ≳ 49.4`), stage 5/6's hypothesis
`hH : k ^ 100 < H k` holds.  Not sharp: see the stage header. -/
theorem hH_of_ge {k : ℕ} (hk : 5200 ^ 4 ≤ k) : k ^ 100 < H k := by
  unfold H
  calc k ^ 100 < ((U k + 1) ^ 4) ^ 100 :=
        Nat.pow_lt_pow_left (k_lt_succ_U_pow_four k) (by norm_num)
    _ = (U k + 1) ^ 400 := by rw [← pow_mul]
    _ ≤ 2 ^ (U k) :=
        succ_pow_four_hundred_le_two_pow (U_ge_of_ge hk)

/-- The side condition `8 * k ≤ k ^ 100` is also discharged far
below the threshold (it holds for every `k ≥ 2`). -/
theorem eight_mul_le_pow_hundred_of_ge {k : ℕ} (hk : 5200 ^ 4 ≤ k) :
    8 * k ≤ k ^ 100 := by
  have hk2 : 2 ≤ k := le_trans (by norm_num) hk
  have h8 : 8 ≤ k ^ 99 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hk2 99)
  calc 8 * k ≤ k ^ 99 * k := Nat.mul_le_mul_right k h8
    _ = k ^ 100 := by ring

/-- **Stage 7 consumer.**  Stage 6's canonical restart data plus
merger, eventually: for `k ≥ max k0 (5200 ^ 4)` the hypotheses
`0 < k`, `8 * k ≤ k ^ 100` and `hH : k ^ 100 < H k` are discharged,
leaving only the centre bound `hc` and merger (both eventual) as
inputs.  The conclusion is stage 6's verbatim: canonical
`time`/`restart`/`mOf` forming a `RowData`, the canonical
decomposition, and `Σ_r w(r)^2 ≤ B * (Cm * Q k)` with `B` the
stage 4/5 fiber factor. -/
theorem exists_canonical_restart_gstar_of_merger_eventually
    {c M : ℕ → ℕ} {Cm : ℝ} {k0 : ℕ}
    (hc : ∀ k ≥ k0, c k + rad k + M k / 2 ≤ 6 * k)
    (hmerger : ∀ k ≥ k0, ((Cstar c k).card : ℝ)
      ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    ∀ k ≥ max k0 (5200 ^ 4),
      ∃ time restart mOf : ℕ → ℕ,
        RowData c M k restart mOf ∧
        (∀ n ∈ Gstar c M k, ∃ tB τ,
          time n = tB + τ ∧
          restart n = CollatzConjecture.shortcutStep^[time n] (3 * n + 2) ∧
          FirstBelow k (3 * n + 2) tB ∧
          |(tB : ℤ) - c k| ≤ rad k ∧ τ ≤ M k / 2 ∧
          restart n ≤ k ^ 100 ∧
          ∀ s < τ, k ^ 100 <
            CollatzConjecture.shortcutStep^[s]
              (CollatzConjecture.shortcutStep^[tB] (3 * n + 2))) ∧
        ((∑ r ∈ (Gstar c M k).image restart,
            (restartWeight (Gstar c M k) restart r) ^ 2 : ℕ) : ℝ)
          ≤ (((2 * clockRad k + M k / 2 + 1) * 2
              * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1) : ℕ) : ℝ)
            * (Cm * Qk k) := by
  intro k hk
  have hk0 : k0 ≤ k := le_trans (le_max_left k0 (5200 ^ 4)) hk
  have hkT : 5200 ^ 4 ≤ k := le_trans (le_max_right k0 (5200 ^ 4)) hk
  exact exists_canonical_restart_gstar_of_merger c M k
    (lt_of_lt_of_le (by norm_num) hkT)
    (eight_mul_le_pow_hundred_of_ge hkT)
    (hc k hk0)
    (hH_of_ge hkT)
    (hmerger k hk0)

end RestartHHThreshold

/-!
# Lean restart/record fiber stage 8: centre bound `hc`

Stage 7's eventual consumer carries the centre bound
`hc : c k + rad k + M k / 2 ≤ 6 * k` as an eventual hypothesis.
This stage derives `hc` from the two pieces of clock-input data the
skeleton (n-5d936fa00b) actually specifies:

* the centre approximation
  `|(c k : ℝ) - (k - U k) / (1 - Real.logb 2 3 / 2)| ≤ 1`, and
* an upper bound on `M` of brief strength, `(M k) ^ 3 ≤ 8 * k`
  (the brief's `M = ⌈k ^ (1/3)⌉` satisfies this eventually; the
  assembly's own `hM` is only the lower bound `k ≤ 8 * (M k) ^ 3`,
  which does **not** suffice -- see below),

for every `k ≥ 4096`.  The consumer then needs only eventual centre
approximation, eventual `M` cube upper bound, and merger.

Proof: `Real.logb 2 3 < 8 / 5` from `3 ^ 5 = 243 < 256 = 2 ^ 8`, so
the centre denominator exceeds `1 / 5` and `c k ≤ 5 * k + 1` (the
exact coefficient is `1 / (1 - log₂3 / 2) ≈ 4.819`, so `5` is
crude).  `2 * rad k ≤ k` for `k ≥ 4096`: with `s = √k`, `l = log₂k`,
`16 * (l + 1) ^ 2 ≤ 2 ^ l` for `l ≥ 12` forces `l + 1 ≤ s / 4`
(otherwise `k < (s + 1) ^ 2 ≤ 16 * (l + 1) ^ 2 ≤ 2 ^ l ≤ k`), hence
`4 * rad k ≤ (s + 1) * s ≤ 2 * k`.  `(M k) ^ 3 ≤ 8 * k` gives
`M k ≤ k / 2` for `k ≥ 8`.  Summing: `c k + rad k + M k / 2 ≤
5k + 1 + k / 2 + k / 4 ≤ 6k` at `k ≥ 4096`.

Adversarial notes (verify.py, exact, run before posting): both
inputs are load-bearing.  The assembly's lower bound `hM`
(`k ≤ 8 * (M k) ^ 3`, `256 ≤ M k`) does not imply `hc`: the
countermodel `M k = 100 * k` satisfies `hM` with the exact centre
yet violates `hc`, so an `M` upper bound must come from the clock
input, not the assembly.  Likewise `c k = 100 * k` with brief `M`
violates `hc`, so the centre approximation is essential.  The
converse of the cube bound is false (`M k = k / 2` has
`(M k) ^ 3 >> 8 * k`): the cube upper bound is strictly stronger
than what `hc` needs.  Thresholds are not sharp: with the exact
centre and `M = ⌈k ^ (1/3)⌉`, `hc` already holds for all
`10 ≤ k < 200000` checked, and `2 * rad k ≤ k` holds from
`k = 342`.  Neither callback is discharged and Collatz is not
proved: merger, clock, restart and `hP` remain hypotheses, `hP`
the single open input.
-/

namespace RestartCentreBound

open CollatzConjecture.MinimalChainAssembly RestartRecordFiber
  RestartGstarIdentification RestartGstarCard RestartHHThreshold

/-- `log₂ 3 < 8 / 5`, from `3 ^ 5 = 243 < 256 = 2 ^ 8`.  Not sharp:
`log₂ 3 ≈ 1.585`. -/
lemma logb_two_three_lt : Real.logb 2 3 < 8 / 5 := by
  have h : Real.logb 2 ((3 : ℝ) ^ 5) < Real.logb 2 ((2 : ℝ) ^ 8) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow] at h
  have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [h2] at h
  push_cast at h
  linarith

/-- Centre bound from the skeleton's centre approximation:
`c k ≤ 5 * k + 1`.  The exact coefficient is `≈ 4.819`. -/
lemma centre_le {c : ℕ → ℕ} {k : ℕ}
    (hcentre : |(c k : ℝ)
      - ((k : ℝ) - U k) / (1 - Real.logb 2 3 / 2)| ≤ 1) :
    c k ≤ 5 * k + 1 := by
  have hden : (1 : ℝ) / 5 < 1 - Real.logb 2 3 / 2 := by
    linarith [logb_two_three_lt]
  have hX : ((k : ℝ) - U k) / (1 - Real.logb 2 3 / 2) ≤ 5 * k := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - Real.logb 2 3 / 2)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hU : (0 : ℝ) ≤ U k := Nat.cast_nonneg (U k)
    nlinarith [mul_nonneg hk0 (le_of_lt (sub_pos.mpr hden))]
  have hc1 : (c k : ℝ)
      ≤ ((k : ℝ) - U k) / (1 - Real.logb 2 3 / 2) + 1 := by
    have h := abs_le.mp hcentre
    linarith [h.2]
  have hcast : (c k : ℝ) ≤ 5 * k + 1 := by linarith [hc1, hX]
  exact_mod_cast hcast

/-- `16 * (l + 1) ^ 2 ≤ 2 ^ l` for `l ≥ 12` (fails at `l = 11`:
`2304 > 2048`). -/
lemma sixteen_mul_succ_sq_le_two_pow {l : ℕ} (hl : 12 ≤ l) :
    16 * (l + 1) ^ 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h2 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      nlinarith [ih, hn]

/-- `2 * rad k ≤ k` for `k ≥ 4096`.  Not sharp: it holds from
`k = 342` (exact check), and `rad 4096 = 845`. -/
lemma two_mul_rad_le {k : ℕ} (hk : 4096 ≤ k) : 2 * rad k ≤ k := by
  set s := Nat.sqrt k with hs
  set l := Nat.log2 k with hl
  have hk0 : k ≠ 0 := by omega
  have hl12 : 12 ≤ l := (Nat.le_log2 hk0).mpr (by omega)
  have hpow : 2 ^ l ≤ k := (Nat.le_log2 hk0).mp (le_refl l)
  have hks : k < (s + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt k
    rw [← hs] at h
    nlinarith [h]
  have hls : l + 1 ≤ s / 4 := by
    by_contra hcon
    push Not at hcon
    have hslt : s < 4 * (l + 1) := by omega
    have h1 : (s + 1) ^ 2 ≤ (4 * (l + 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 := sixteen_mul_succ_sq_le_two_pow hl12
    nlinarith [hks, h1, h2, hpow]
  have hs2 : s * s ≤ k := by rw [hs]; exact Nat.sqrt_le k
  have h4 : 4 * (l + 1) ≤ s := by omega
  have hsk : s ≤ k := by rw [hs]; exact Nat.sqrt_le_self k
  have hrad : 4 * ((s + 1) * (l + 1)) ≤ 2 * k := by
    calc 4 * ((s + 1) * (l + 1)) = (s + 1) * (4 * (l + 1)) := by ring
      _ ≤ (s + 1) * s := Nat.mul_le_mul_left _ h4
      _ = s * s + s := by ring
      _ ≤ k + k := by omega
      _ = 2 * k := by ring
  unfold rad
  rw [← hs, ← hl]
  omega

/-- Brief-strength `M` upper bound implies `M ≤ k / 2` for `k ≥ 8`.
Converse false: `M = k / 2` has `M ^ 3 >> 8 * k` for large `k`. -/
lemma M_le_half_of_cube {M k : ℕ} (hk : 8 ≤ k) (hM : M ^ 3 ≤ 8 * k) :
    M ≤ k / 2 := by
  by_contra hcon
  push Not at hcon
  have h1 : k < 2 * M := by omega
  have h2 : k ^ 3 < (2 * M) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
  have hk2 : 64 ≤ k ^ 2 := by
    have h := Nat.pow_le_pow_left hk 2
    norm_num at h ⊢
    omega
  have hk3 : 64 * k ≤ k ^ 3 := by
    calc 64 * k ≤ k ^ 2 * k := Nat.mul_le_mul_right k hk2
      _ = k ^ 3 := by ring
  have h3 : (2 * M) ^ 3 = 8 * M ^ 3 := by ring
  omega

/-- **Centre bound `hc` derived.**  For `k ≥ 4096`, the skeleton's
centre approximation plus a brief-strength `M` upper bound
`(M k) ^ 3 ≤ 8 * k` imply stage 3/5/6/7's hypothesis
`c k + rad k + M k / 2 ≤ 6 * k`.  Both inputs are load-bearing:
the assembly's `hM` lower bound alone admits `M k = 100 * k`, and
without the centre approximation `c k = 100 * k` violates `hc`
(verify.py countermodels). -/
theorem hc_of_centre {c M : ℕ → ℕ} {k : ℕ} (hk : 4096 ≤ k)
    (hcentre : |(c k : ℝ)
      - ((k : ℝ) - U k) / (1 - Real.logb 2 3 / 2)| ≤ 1)
    (hM : (M k) ^ 3 ≤ 8 * k) :
    c k + rad k + M k / 2 ≤ 6 * k := by
  have h1 := centre_le hcentre
  have h2 := two_mul_rad_le hk
  have h3 := M_le_half_of_cube (by omega : 8 ≤ k) hM
  omega

/-- **Stage 8 consumer.**  Stage 7's eventual consumer with `hc`
discharged: eventual centre approximation, eventual brief-strength
`M` cube upper bound, and merger (all from `k0`) give the canonical
restart data and `Σ_r w(r)^2 ≤ B * (Cm * Q k)` for
`k ≥ max (max k0 4096) (5200 ^ 4)`.  Conclusion verbatim from
stage 6/7. -/
theorem exists_canonical_restart_gstar_of_centre_eventually
    {c M : ℕ → ℕ} {Cm : ℝ} {k0 : ℕ}
    (hcentre : ∀ k ≥ k0, |(c k : ℝ)
      - ((k : ℝ) - U k) / (1 - Real.logb 2 3 / 2)| ≤ 1)
    (hM : ∀ k ≥ k0, (M k) ^ 3 ≤ 8 * k)
    (hmerger : ∀ k ≥ k0, ((Cstar c k).card : ℝ)
      ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    ∀ k ≥ max (max k0 4096) (5200 ^ 4),
      ∃ time restart mOf : ℕ → ℕ,
        RowData c M k restart mOf ∧
        (∀ n ∈ Gstar c M k, ∃ tB τ,
          time n = tB + τ ∧
          restart n = CollatzConjecture.shortcutStep^[time n] (3 * n + 2) ∧
          FirstBelow k (3 * n + 2) tB ∧
          |(tB : ℤ) - c k| ≤ rad k ∧ τ ≤ M k / 2 ∧
          restart n ≤ k ^ 100 ∧
          ∀ s < τ, k ^ 100 < CollatzConjecture.shortcutStep^[s]
              (CollatzConjecture.shortcutStep^[tB] (3 * n + 2))) ∧
        ((∑ r ∈ (Gstar c M k).image restart,
            (restartWeight (Gstar c M k) restart r) ^ 2 : ℕ) : ℝ)
          ≤ (((2 * clockRad k + M k / 2 + 1) * 2
              * (⌊(48 * k * 2 ^ k / k ^ 100 : ℚ)⌋₊ + 1) : ℕ) : ℝ)
            * (Cm * Qk k) := by
  apply exists_canonical_restart_gstar_of_merger_eventually
    (k0 := max k0 4096)
  · intro k hk
    have hk0 : k0 ≤ k := le_trans (le_max_left k0 4096) hk
    have hk4 : 4096 ≤ k := le_trans (le_max_right k0 4096) hk
    exact hc_of_centre hk4 (hcentre k hk0) (hM k hk0)
  · intro k hk
    exact hmerger k (le_trans (le_max_left k0 4096) hk)

end RestartCentreBound

/-!
# Minimal-chain merged canonical module (n-b30f7fb31d recipe)

Restart stage 8 verbatim (assembly parts 1-6 + restart stages,
canonical prefix) + assembly part 7 suffix only (replica = landed
+ `open_steps_of_minimal_chain`) + shared `c`/`M` glue witnesses
(deep-glue n-b30f7fb31d) + clock `rfl` glue transporting
`ClockRegime.hclock_of_centre` to the assembly `clockFail`, ending
in a combined consumer with `hM` and `hclock` discharged at the
shared witnesses. Remaining hypotheses: `hmerger`, `hrestart`,
and `hP` (single open mathematical input, Collatz strength;
existential/canonical-only `hP` consumer variants from
n-33b16e2907 folded in at the end, per landing audit
n-96e91211ec -- the existential form is the weakest
hypothesis the consumer needs, still unproved).
Supersedes landing assembly part 7 and restart stage 8 as separate
importable modules (67 shared fully-qualified names; importing
both fails). Neither callback is discharged; Collatz is not
proved. Credits: anton, matthewhart, mali, Pandoro343,
ryansandford workers (assembly/clock/restart stages, chain audit
n-4c9fd0ddde, glue n-b30f7fb31d).
-/


namespace CollatzConjecture.MinimalChainAssembly
open CollatzConjecture.AffineCriterion

/-! ## Part 7: replica identification and HartRoute application

The replicas `reachesOneBoolA` / `formXA` / `form3x2A` are now
identified with the landed `reachesOneBool` (AffineCriterionBasin)
and `formX` / `form3x2` (OrientAdjPowerTransfer), and the part-6
eventual consumer bound is fed into the landed
`HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond` at
`δ = 1/4`.  Adversarial checks: the exponent in the consumer is
syntactically `1/2 + 1/4`, matching `1/2 + δ` at `δ = 1/4` with no
rewriting; the consumer constant
`|Cclock| + |Cr| + 439 * max (Cp + 3463 * Cm) 0` is used as the
HartRoute constant `C` verbatim (HartRoute needs no `C ≥ 0`); the
consumer threshold `max k0 1` is used as `k₀` verbatim.  The only
algebra is `C * (a / b) = C * a / b` (`mul_div_assoc`).  No converse
is claimed: the four bounds remain hypotheses, `hP` is the single
open mathematical input, and neither callback is discharged until
they are proved. -/

/-- Replica = landed: `reachesOneBoolA = reachesOneBool`, by the
iff bridges on both sides (landed bridges are private, so the
landed side is unfolded directly, n-0f15084d1a). -/
theorem reachesOneBoolA_eq_reachesOneBool :
    reachesOneBoolA = CollatzConjecture.AffineCriterion.reachesOneBool := by
  funext n
  by_cases h : ReachesOne n
  · rw [(reachesOneBoolA_eq_true_iff n).mpr h]
    simp only [MinimalChainThreshEq.reachesOneBool_eq_decide]
    simp [h]
  · rw [(reachesOneBoolA_eq_false_iff n).mpr h]
    simp only [MinimalChainThreshEq.reachesOneBool_eq_decide]
    simp [h]

/-- Replica = landed: `formXA = formX` (identical constructor data;
proof fields agree by proof irrelevance). -/
theorem formXA_eq_formX :
    formXA = CollatzConjecture.AffineCriterion.OrientAdjPower.formX := rfl

/-- Replica = landed: `form3x2A = form3x2`. -/
theorem form3x2A_eq_form3x2 :
    form3x2A = CollatzConjecture.AffineCriterion.OrientAdjPower.form3x2 := rfl

/-- The assembly violation count is the landed orientation count. -/
theorem orientCount_replica_eq_landed (k : ℕ) :
    orientCount reachesOneBoolA formXA form3x2A true false (2 ^ k)
      = orientCount CollatzConjecture.AffineCriterion.reachesOneBool
          CollatzConjecture.AffineCriterion.OrientAdjPower.formX
          CollatzConjecture.AffineCriterion.OrientAdjPower.form3x2
          true false (2 ^ k) := by
  rw [reachesOneBoolA_eq_reachesOneBool, formXA_eq_formX, form3x2A_eq_form3x2]

/-- **Minimal chain, assembled.**  The four eventual bounds
(merger, clock, restart, and the open upper estimate `hP` over all
`RowData`) imply both open steps, via the part-6 consumer bound at
exponent `1/2 + 1/4` and landed
`HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond` at `δ = 1/4`
(mali/Pandoro343; Hart Part IV).  Conditional: none of the four
bounds is proved here. -/
theorem open_steps_of_minimal_chain {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp : ℝ} {k0 : ℕ}
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ k0, ∀ rOf mOf, RowData c M k rOf mOf →
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  refine CollatzConjecture.AffineCriterion.HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond
    (1 / 4) (by norm_num)
    (|Cclock| + |Cr| + 439 * max (Cp + 3463 * Cm) 0) (max k0 1) ?_
  intro k hk
  rw [← orientCount_replica_eq_landed k, mul_div_assoc]
  exact orientCount_consumer_eventual_of_bounds hM hmerger hclock hrestart hP k hk

end CollatzConjecture.MinimalChainAssembly

/-!
# Minimal-chain glue witnesses (standalone)

Shared centre `c` and scale `M` for assembly / clock / restart.
This file is deliberately standalone: it proves the witness
properties in the exact forms consumed by
`ClockRegime.hclock_of_centre` (centre error, `Uk` form) and
`RestartCentreBound.hc_of_centre` / assembly `hM` (centre error
with the subtraction reversed, `U` form, cube bounds), with
`U k = Uk k = Nat.sqrt (Nat.sqrt k)` unfolded identically.
Namespace glue to the three stage files is audited in the note:
clock names are disjoint and definitionally equal; assembly and
restart files share 67 fully-qualified declaration names, so a
glue module must not import both (merge sources instead).
Neither callback is discharged; Collatz is not proved.
-/

namespace MinimalChainGlue

/-- Assembly/clock/restart fourth-root scale, one definition. -/
def U (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Centre target `(k - U k) / (1 - log₂3/2)`. -/
noncomputable def centreTarget (k : ℕ) : ℝ :=
  ((k : ℝ) - U k) / (1 - Real.logb 2 3 / 2)

/-- Shared centre: ceiling of the target.  Error `< 1`, hence
`≤ 1` in both subtraction orders consumed by clock and restart.
Rounding to nearest would give `≤ 1/2` but is not needed. -/
noncomputable def c (k : ℕ) : ℕ := ⌈centreTarget k⌉₊

/-- Shared scale: least `m` with `k ≤ m ^ 3` (nat ceiling cube root). -/
noncomputable def M (k : ℕ) : ℕ :=
  Nat.find (p := fun m => k ≤ m ^ 3) ⟨k + 1, by
    calc k ≤ k + 1 := by omega
      _ = (k + 1) ^ 1 := by ring
      _ ≤ (k + 1) ^ 3 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)⟩

lemma gamma_pos : (0 : ℝ) < 1 - Real.logb 2 3 / 2 := by
  have h : Real.logb 2 3 < 2 := by
    have h1 : Real.logb 2 (3 : ℝ) < Real.logb 2 ((2 : ℝ) ^ 2) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    norm_num at h1
    linarith
  linarith

lemma U_le_self (k : ℕ) : U k ≤ k := by
  unfold U
  exact le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self k)

lemma centreTarget_nonneg (k : ℕ) : 0 ≤ centreTarget k := by
  unfold centreTarget
  apply div_nonneg _ gamma_pos.le
  have h : (U k : ℝ) ≤ k := by exact_mod_cast U_le_self k
  linarith

/-- Centre error, clock form: `|target - c k| ≤ 1` for every `k`. -/
theorem centre_error_clock (k : ℕ) :
    |centreTarget k - (c k : ℝ)| ≤ 1 := by
  have hle : centreTarget k ≤ c k := Nat.le_ceil _
  have hlt : (c k : ℝ) < centreTarget k + 1 :=
    Nat.ceil_lt_add_one (centreTarget_nonneg k)
  rw [abs_le]
  constructor <;> linarith

/-- Centre error, restart form: `|c k - target| ≤ 1` for every `k`.
Same witness, subtraction reversed; `abs_sub_comm`. -/
theorem centre_error_restart (k : ℕ) :
    |(c k : ℝ) - centreTarget k| ≤ 1 := by
  rw [abs_sub_comm]
  exact centre_error_clock k

theorem le_M_cube (k : ℕ) : k ≤ (M k) ^ 3 := by
  have hex : ∃ m, k ≤ m ^ 3 := ⟨k + 1, by
    calc k ≤ k + 1 := by omega
      _ = (k + 1) ^ 1 := by ring
      _ ≤ (k + 1) ^ 3 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  unfold M
  exact Nat.find_spec hex

/-- Assembly `hM`, second component, for every `k`. -/
theorem le_eight_mul_M_cube (k : ℕ) : k ≤ 8 * (M k) ^ 3 :=
  le_trans (le_M_cube k) (by omega)

theorem M_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < M k := by
  by_contra h
  push Not at h
  have hM : M k = 0 := by omega
  have h1 := le_M_cube k
  rw [hM] at h1
  simp at h1
  omega

/-- Restart cube upper bound `(M k)^3 ≤ 8 * k` for `k ≥ 2`
(in fact every `k ≥ 1` with `M k ≥ 2`; `k = 1` gives `1 ≤ 8`).
Minimality gives `(M k - 1)^3 < k`, and `M k ≤ 2 * (M k - 1)`
once `M k ≥ 2`.  Converse false: `M = 1` satisfies the upper
bound for all `k` but violates assembly `k ≤ 8 * M^3` for `k > 8`. -/
theorem M_cube_le_eight_mul {k : ℕ} (hk : 2 ≤ k) :
    (M k) ^ 3 ≤ 8 * k := by
  have hM2 : 2 ≤ M k := by
    by_contra h
    push Not at h
    have h1 := le_M_cube k
    have h2 : (M k) ^ 3 ≤ 1 := by
      calc (M k) ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 1 := by norm_num
    omega
  have hex : ∃ m, k ≤ m ^ 3 := ⟨k + 1, by
    calc k ≤ k + 1 := by omega
      _ = (k + 1) ^ 1 := by ring
      _ ≤ (k + 1) ^ 3 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have hmin : ¬ k ≤ (M k - 1) ^ 3 := by
    have hlt : M k - 1 < M k := by omega
    unfold M at hlt ⊢
    exact Nat.find_min hex hlt
  push Not at hmin
  have hle : M k ≤ 2 * (M k - 1) := by omega
  calc (M k) ^ 3 ≤ (2 * (M k - 1)) ^ 3 := Nat.pow_le_pow_left hle 3
    _ = 8 * (M k - 1) ^ 3 := by ring
    _ ≤ 8 * k := by omega

/-- Assembly `hM`, first component, eventually: `256 ≤ M k`
once `255^3 < k` (sharp threshold: `M (255^3) = 255`). -/
theorem le_M_of_gt {k : ℕ} (hk : 255 ^ 3 < k) : 256 ≤ M k := by
  by_contra h
  push Not at h
  have h1 : (M k) ^ 3 ≤ 255 ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have h2 := le_M_cube k
  omega

/-- The shared witnesses satisfy every `c`/`M` hypothesis consumed
by assembly `hM`, clock centre, and restart centre/cube, at one
common threshold.  This is glue only: `hmerger`, `hrestart`, and
`hP` are untouched. -/
theorem witnesses_eventually :
    ∀ k ≥ 2 ^ 500000,
      (256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
      ∧ |centreTarget k - (c k : ℝ)| ≤ 1
      ∧ |(c k : ℝ) - centreTarget k| ≤ 1
      ∧ (M k) ^ 3 ≤ 8 * k := by
  intro k hk
  have hk2 : 2 ≤ k := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 500000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ k := hk
  have hk255 : 255 ^ 3 < k := by
    calc 255 ^ 3 < 2 ^ 500000 := by
          have h1 : (255 : ℕ) ^ 3 < 2 ^ 24 := by norm_num
          have h2 : (2 : ℕ) ^ 24 ≤ 2 ^ 500000 :=
            Nat.pow_le_pow_right (by norm_num) (by norm_num)
          omega
      _ ≤ k := hk
  exact ⟨⟨le_M_of_gt hk255, le_eight_mul_M_cube k⟩,
    centre_error_clock k, centre_error_restart k,
    M_cube_le_eight_mul hk2⟩

end MinimalChainGlue

#print axioms MinimalChainGlue.witnesses_eventually

/-! ## Clock glue and combined consumer (merged module)

Clock stage 8 (`ClockRegime`, disjoint namespace) defines
`octave/Uk/Hk/radk/FirstBelow/ClockOK/clockFail` with bodies
identical to the assembly definitions modulo names, so each pair
is equal by `rfl` and `ClockRegime.hclock_of_centre` transports
to the assembly `clockFail` with no rewriting beyond the centre
hypothesis (definitionally the glue witnesses' `centre_error_clock`,
since `Uk = U = MinimalChainGlue.U` unfold identically). -/

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

theorem octave_eq : CollatzConjecture.MinimalChainAssembly.octave
    = ClockHclock.octave := rfl

theorem U_eq_Uk : CollatzConjecture.MinimalChainAssembly.U
    = ClockHclock.Uk := rfl

theorem H_eq_Hk : CollatzConjecture.MinimalChainAssembly.H
    = ClockHclock.Hk := rfl

theorem rad_eq_radk : CollatzConjecture.MinimalChainAssembly.rad
    = ClockHclock.radk := rfl

theorem FirstBelow_eq :
    CollatzConjecture.MinimalChainAssembly.FirstBelow
      = ClockHclock.FirstBelow := rfl

theorem ClockOK_eq : CollatzConjecture.MinimalChainAssembly.ClockOK
    = ClockHclock.ClockOK := rfl

theorem clockFail_eq :
    CollatzConjecture.MinimalChainAssembly.clockFail
      = ClockHclock.clockFail := rfl

/-- `hclock` discharged at the shared centre witness: the clock
bound in assembly form, constant 1, from
`ClockRegime.hclock_of_centre` (clock stage 8) fed the glue
witness centre error. -/
theorem hclock_witness :
    ∀ k ≥ 2 ^ 500000,
      ((CollatzConjecture.MinimalChainAssembly.clockFail
          MinimalChainGlue.c k).card : ℝ)
        ≤ 1 * (2 : ℝ) ^ k / k := by
  intro k hk
  have h := ClockRegime.hclock_of_centre
    (c := MinimalChainGlue.c) (fun k _ =>
      MinimalChainGlue.centre_error_clock k) k hk
  rwa [clockFail_eq]

/-- Combined consumer: both open steps from `hmerger`, `hrestart`,
and `hP` alone, at the shared witnesses `MinimalChainGlue.c/M`,
with `hM` (glue witnesses) and `hclock` (clock stage 8 via the
`rfl` glue above) discharged. Conditional: `hP` remains open at
Collatz strength; neither callback is discharged. -/
theorem open_steps_of_merger_restart_P {Cm Cr Cp : ℝ}
    (hmerger : ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hrestart : ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k
          \ Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ 2 ^ 500000, ∀ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf →
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_minimal_chain
    (fun k hk => (MinimalChainGlue.witnesses_eventually k hk).1)
    hmerger hclock_witness hrestart hP

end MinimalChainMerged

/-! ## hP canonical-only / existential consumer variant (deep audit)

The consumer proof only ever applies `hP` to the single `RowData`
it chooses at each `k`.  Hence the all-`RowData` quantifier in
`open_steps_of_minimal_chain` is stronger than the consumer needs:
an existential `hP` (some admissible row data at each large `k`
satisfying the bound) suffices, and a fortiori a canonical-only
`hP` (the bound for the canonical restart data of restart stage 5,
with its canonical decomposition carried as data).  Neither variant
proves the bound; `hP` in any form remains the open input.
Adversarial converse: existential does not imply all-`RowData`
(field-level witness in the accompanying verify.py: one orbit
segment with admissible block counts `m = 0` and `m = 5` giving
sums `0` and `732`). -/

namespace CollatzConjecture.MinimalChainAssembly
open CollatzConjecture.AffineCriterion

/-- Eventual consumer bound from existential `hP`: at each large
`k`, *some* admissible `RowData` satisfies the upper estimate.
Same constant and exponent as `orientCount_consumer_eventual`. -/
theorem orientCount_consumer_eventual_of_exists_hP {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp : ℝ} {k0 : ℕ}
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ k0, ∃ rOf mOf, RowData c M k rOf mOf ∧
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    ∀ k ≥ max k0 1,
      (orientCount reachesOneBoolA formXA form3x2A true false
          (2 ^ k) : ℝ)
        ≤ (|Cclock| + |Cr| + 439 * max (Cp + 3463 * Cm) 0)
          * ((2 : ℝ) ^ k
            / (k : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4)) := by
  intro k hk
  have hk0 : k ≥ k0 := le_trans (le_max_left k0 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  obtain ⟨rOf, mOf, hrow, hbound⟩ := hP k hk0
  have h := orientCount_consumer hk1 (hM k hk0).1 (hM k hk0).2 hrow
    (hmerger k hk0) (hclock k hk0) (hrestart k hk0) hbound
  have hexp : (1 : ℝ) / 2 + 1 / 4 = 3 / 4 := by norm_num
  rwa [hexp]

/-- Both open steps from existential `hP` (weaker than the
all-`RowData` hypothesis of `open_steps_of_minimal_chain`). -/
theorem open_steps_of_minimal_chain_exists_hP {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp : ℝ} {k0 : ℕ}
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ k0, ∃ rOf mOf, RowData c M k rOf mOf ∧
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  refine CollatzConjecture.AffineCriterion.HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond
    (1 / 4) (by norm_num)
    (|Cclock| + |Cr| + 439 * max (Cp + 3463 * Cm) 0) (max k0 1) ?_
  intro k hk
  rw [← orientCount_replica_eq_landed k, mul_div_assoc]
  exact orientCount_consumer_eventual_of_exists_hP
    hM hmerger hclock hrestart hP k hk

/-- Canonical-only `hP`: the bound is assumed only for data
carrying the canonical restart decomposition of restart stage 5
(`exists_canonical_restart_gstar`): `restart n` is the first
`≤ k^100` value after the first-below-`H k` landing of the
`3n+2` arm.  The decomposition is carried but not consumed --
the consumer needs only that this data is a `RowData` satisfying
the bound.  Note `mOf` is *not* pinned by the stage-5 statement
(only `restart` is canonical/unique); pinning `mOf` to a formula
(e.g. first-stop/64) is a further strengthening of the hypothesis
that the consumer also does not need. -/
theorem open_steps_of_minimal_chain_canonical_hP {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp : ℝ} {k0 : ℕ}
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ k0, ∃ time restart mOf : ℕ → ℕ,
      RowData c M k restart mOf ∧
      (∀ n ∈ Gstar c M k, ∃ tB τ,
        time n = tB + τ ∧
        restart n = shortcutStep^[time n] (3 * n + 2) ∧
        FirstBelow k (3 * n + 2) tB ∧
        |(tB : ℤ) - c k| ≤ rad k ∧ τ ≤ M k / 2 ∧
        restart n ≤ k ^ 100 ∧
        ∀ s < τ, k ^ 100 <
          shortcutStep^[s] (shortcutStep^[tB] (3 * n + 2))) ∧
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (restart n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_minimal_chain_exists_hP hM hmerger hclock hrestart
    (fun k hk => by
      obtain ⟨_time, restart, mOf, hrow, _hdecomp, hbound⟩ := hP k hk
      exact ⟨restart, mOf, hrow, hbound⟩)

end CollatzConjecture.MinimalChainAssembly

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- Merged-module consumer with existential `hP` at the shared
witnesses: `hmerger` + `hrestart` + existential `hP` imply both
open steps, with `hM`/`hclock` discharged as in
`open_steps_of_merger_restart_P`.  Conditional: the existential
bound is still unproved. -/
theorem open_steps_of_merger_restart_P_exists {Cm Cr Cp : ℝ}
    (hmerger : ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hrestart : ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k
          \ Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ 2 ^ 500000, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_minimal_chain_exists_hP
    (fun k hk => (MinimalChainGlue.witnesses_eventually k hk).1)
    hmerger hclock_witness hrestart hP

end MinimalChainMerged

/-!
# hrestart formalization, stage 4: height recursion + union + Gstar glue

Final stage of the decomposition in n-7f96237c69.  Stages 1-3 are
reproduced verbatim below (segment drop, marked count, charging);
the glue in namespace `HrestartGlue` proves `hrestart_of_centre`:
for `k >= 2^128`, centre bound `hc` and `k <= 8 * (M k)^3`,
`|(Cstar c k \ Gstar c M k)| <= 2^k / k`, where `Cstar/Gstar/U/H/rad/
ClockOK/FirstBelow/octave` are reproduced verbatim from the
minimal-chain assembly definitions (n-5d936fa00b).

Route: heights `jseq U i` iterate `j |-> j - j/50` from `U = U k`
down to `<= 100 * log2 k`.  A candidate row with no marked strict
record at any tested height reaches `<= k^100` within `67 * U <=
M k / 2` steps after landing, hence lies in `Gstar`.  So bad rows
have a first marked segment witness `(j, s, y)`, `100 log2 k < j <=
U`, `s <= 6k`, `y in [2^(j-1), 2^j)` marked and a strict record;
charging (stage 3) + marked count (stage 2, applied at `2^log2 k`)
bound the union by `0.665 * 2^k / k`.

Credits: anton, mali, matthewhart, jshufro, ryansandford workers
(n-4c9fd0ddde, n-7f96237c69).  Neither callback discharged, Collatz
not proved, `hP` still open.
-/



/-!
# hrestart formalization, stage 1: segment drop

Stage 1 of the four-stage decomposition in findings n-7f96237c69
(line-check of the elementary `hrestart` route, following the
minimal-chain audit n-4c9fd0ddde): the segment-drop lemma.  A segment
starting below height `2^j` whose odd count is unmarked
(`100 * J j y ≤ 61 * j`, i.e. `J ≤ 0.61 j`) drops below the next
height `2^⌈98j/100⌉` within its `j` steps, for `j ≥ 200`.

Proof, as in n-7f96237c69 §1: the affine formula
`T^[j] y = E j y + (3^J / 2^j) * y` (landed `RecordInequality.E/m/J`)
with the additive excess bound `E j y ≤ (j/2) * (3/2)^J` proved here
(each odd step contributes half its suffix multiplier, and the suffix
multiplier `3^J' / 2^t ≤ (3/2)^J`).  The main term is `< 3^J` since
`y < 2^j`, and `3^J < 2^(49j/50 - 1)` from the integer certificate
`3^61 < 2^97` raised to the `100`-th power comparison
(`100 * J ≤ 61 * j`, `j ≥ 200`); the excess term is even smaller
(`≤ (j/2) * 2^J`, and `j^100 ≤ 2^(34j)` via `j^3 ≤ 2^j`).  The two
terms sum to `< 2^(49j/50) ≤ 2^⌈98j/100⌉`.

Adversarial checks (verify.py, exact): the excess bound holds
exhaustively at `t ≤ 12, x < 500` (worst ratio `2/3` of the bound);
the drop holds exhaustively at `j = 8..18` for the real exponent
`0.98j` (the floored exponent `49j/50` fails at small `j = 10, 12, 15`,
so `j ≥ 200` is load-bearing for the integer statement as printed,
though not sharp); at `j ≥ 200` random unmarked starts and the
clustered-odds word at exactly `J = 0.61j` drop, while the clustered
word at `J = 0.63j` literally fails the `0.98`-drop (endpoint
`2^200` at `j = 200`), so the `0.61` threshold cannot be raised to
`0.63` for this conclusion; marked is sufficient, not necessary
(witness `j = 13, y = 4129, J = 8`, endpoint `3311`, odds early);
`y < 2^j` is load-bearing (violation at `j = 10, y = 1033 ∈ [2^j, 2^(j+1))`).
No converse is claimed.

Credits: anton (64-step brief n-a9bd8a5d1a, elementary restart route),
mali (restart audit n-6afe26e238), matthewhart (explicit constants
n-cc1e618077), jshufro (landed record inequality / `E`, `m`, `J`),
ryansandford workers (minimal-chain audit n-4c9fd0ddde, hrestart
line-check n-7f96237c69).  Neither callback is discharged and Collatz
is not proved: marked count, charging, and height recursion / glue
(stages 2–4) remain, and `hP` is still open.
-/

namespace HrestartSegment

open CollatzConjecture CollatzConjecture.RecordInequality

/-- Integer certificate behind the `0.61` threshold:
`0.61 * log₂ 3 < 0.97`. -/
theorem cert_3_61 : 3 ^ 61 < 2 ^ 97 := by decide

/-- Suffix multiplier bound: `m t x = 3^(J t x) / 2^t ≤ (3/2)^(J t x)`. -/
theorem m_le (t x : ℕ) : m t x ≤ (3 / 2 : ℚ) ^ J t x := by
  simp only [MinimalChainThreshEq.m_eq]
  rw [div_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  simp only [MinimalChainThreshEq.J_eq_sum]
  calc ∑ i ∈ Finset.range t, (shortcutStep^[i] x) % 2
      ≤ ∑ _i ∈ Finset.range t, 1 :=
        Finset.sum_le_sum fun i _ => by
          have := Nat.mod_lt (shortcutStep^[i] x) (by norm_num : 0 < 2)
          omega
    _ = t := by simp

/-- Additive excess bound: `E t x ≤ (t/2) * (3/2)^(J t x)`.  Each odd
step contributes half its suffix multiplier `m`, itself at most
`(3/2)^J`. -/
theorem E_le : ∀ t x : ℕ, E t x ≤ (t : ℚ) / 2 * (3 / 2) ^ J t x := by
  intro t
  induction t with
  | zero => intro x; simp [MinimalChainThreshEq.E_eq, MinimalChainThreshEq.m_eq, MinimalChainThreshEq.J_eq_sum]
  | succ t ih =>
    intro x
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [E_succ_even h]
      have hJ : J (t + 1) x = J t (shortcutStep x) := by
        rw [J_succ, h, zero_add]
      rw [hJ]
      refine (ih _).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      linarith
    · rw [E_succ_odd h]
      have hJ : J (t + 1) x = J t (shortcutStep x) + 1 := by
        rw [J_succ, h]; ring
      have h1 := ih (shortcutStep x)
      have h2 := m_le t (shortcutStep x)
      rw [hJ, pow_succ]
      have hpos : (0 : ℚ) ≤ (3 / 2) ^ J t (shortcutStep x) := by positivity
      push_cast
      nlinarith [h1, h2, hpos, mul_nonneg hpos (Nat.cast_nonneg t : (0:ℚ) ≤ t)]

/-- Affine formula with explicit additive bound:
`T^[j] y ≤ (3^J / 2^j) * y + (j/2) * (3/2)^J`. -/
theorem endpoint_le (j y : ℕ) :
    ((shortcutStep^[j] y : ℕ) : ℚ)
      ≤ 3 ^ J j y / 2 ^ j * y + (j : ℚ) / 2 * (3 / 2) ^ J j y := by
  rw [E_def']
  have := E_le j y
  simp only [MinimalChainThreshEq.m_eq]
  linarith

/-- `j^3 ≤ 2^j` for `j ≥ 10` (polynomial-versus-exponential input for
the excess term). -/
theorem cube_le_two_pow {j : ℕ} (hj : 10 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hstep : (j + 1) ^ 3 ≤ 2 * j ^ 3 := by
      have hj4 : 4 ≤ j := by omega
      nlinarith [sq_nonneg (j : ℤ), hj4]
    calc (j + 1) ^ 3 ≤ 2 * j ^ 3 := hstep
      _ ≤ 2 * 2 ^ j := by exact Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) := by rw [pow_succ]; ring

/-- `j^100 ≤ 2^(34j)` for `j ≥ 10`, from `j^3 ≤ 2^j` and `j ≤ 2^j`. -/
theorem pow100_le {j : ℕ} (hj : 10 ≤ j) : j ^ 100 ≤ 2 ^ (34 * j) := by
  have hcube := cube_le_two_pow hj
  have hjle : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
  calc j ^ 100 = j * (j ^ 3) ^ 33 := by ring
    _ ≤ 2 ^ j * (2 ^ j) ^ 33 :=
        Nat.mul_le_mul hjle (Nat.pow_le_pow_left hcube 33)
    _ = 2 ^ (34 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- Main term bound: `3^J < 2^(49j/50 - 1)` when `100J ≤ 61j`,
`j ≥ 200`, via `3^61 < 2^97` and a `100`-th power comparison. -/
theorem main_lt {j Jv : ℕ} (hj : 200 ≤ j) (hJ : 100 * Jv ≤ 61 * j) :
    (3 : ℚ) ^ Jv < 2 ^ (49 * j / 50 - 1) := by
  by_contra hcon
  push Not at hcon
  have hpow : ((2 : ℚ) ^ (49 * j / 50 - 1)) ^ 100 ≤ ((3 : ℚ) ^ Jv) ^ 100 :=
    pow_le_pow_left₀ (by positivity) hcon 100
  rw [← pow_mul, ← pow_mul, mul_comm (49 * j / 50 - 1) 100,
    mul_comm Jv 100] at hpow
  have h1 : (3 : ℚ) ^ (100 * Jv) ≤ 3 ^ (61 * j) :=
    pow_le_pow_right₀ (by norm_num) hJ
  have h2 : (3 : ℚ) ^ (61 * j) < 2 ^ (97 * j) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ (by exact_mod_cast cert_3_61) (by positivity)
      (by omega : j ≠ 0)
  have h3 : 97 * j ≤ 100 * (49 * j / 50 - 1) := by omega
  have h4 : (2 : ℚ) ^ (97 * j) ≤ 2 ^ (100 * (49 * j / 50 - 1)) :=
    pow_le_pow_right₀ (by norm_num) h3
  linarith

/-- Excess term bound: `(j/2) * 2^J ≤ 2^(49j/50 - 1)` when
`100J ≤ 61j`, `j ≥ 200`, via `j^100 ≤ 2^(34j)` and a `100`-th power
comparison.  (The true excess `(j/2)(3/2)^J` is smaller still.) -/
theorem excess_le {j Jv : ℕ} (hj : 200 ≤ j) (hJ : 100 * Jv ≤ 61 * j) :
    (j : ℚ) / 2 * 2 ^ Jv ≤ 2 ^ (49 * j / 50 - 1) := by
  by_contra hcon
  push Not at hcon
  have hpow : ((2 : ℚ) ^ (49 * j / 50 - 1)) ^ 100
      < ((j : ℚ) / 2 * 2 ^ Jv) ^ 100 :=
    pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  rw [← pow_mul, mul_pow, div_pow, ← pow_mul, mul_comm (49 * j / 50 - 1) 100,
    mul_comm Jv 100] at hpow
  have hj100 : (j : ℚ) ^ 100 ≤ 2 ^ (34 * j) := by
    exact_mod_cast pow100_le (by omega : 10 ≤ j)
  have hJpow : (2 : ℚ) ^ (100 * Jv) ≤ 2 ^ (61 * j) :=
    pow_le_pow_right₀ (by norm_num) hJ
  have hbound : (j : ℚ) ^ 100 / 2 ^ 100 * 2 ^ (100 * Jv)
      ≤ 2 ^ (100 * (49 * j / 50 - 1)) := by
    have hpos1 : (0 : ℚ) < 2 ^ (100 * Jv) := by positivity
    have hpos2 : (0 : ℚ) < (j : ℚ) ^ 100 / 2 ^ 100 := by positivity
    calc (j : ℚ) ^ 100 / 2 ^ 100 * 2 ^ (100 * Jv)
        ≤ (2 ^ (34 * j) / 2 ^ 100) * 2 ^ (61 * j) :=
          mul_le_mul (by gcongr) hJpow (by positivity) (by positivity)
      _ = 2 ^ (95 * j) / 2 ^ 100 := by
          rw [div_mul_eq_mul_div, ← pow_add]; congr 2; ring
      _ ≤ 2 ^ (100 * (49 * j / 50 - 1)) := by
          rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ 100)]
          rw [← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          omega
  linarith

/-- **Segment drop** (n-7f96237c69 §1): an unmarked segment starting
below `2^j` drops below `2^(49j/50)` within `j` steps, for `j ≥ 200`.
Unmarked means `100 * J j y ≤ 61 * j`. -/
theorem segment_drop {j y : ℕ} (hj : 200 ≤ j) (hy : y < 2 ^ j)
    (hJ : 100 * J j y ≤ 61 * j) :
    shortcutStep^[j] y < 2 ^ (49 * j / 50) := by
  have he : 1 ≤ 49 * j / 50 := by omega
  have hmain : 3 ^ J j y / 2 ^ j * (y : ℚ) < 2 ^ (49 * j / 50 - 1) := by
    refine lt_of_lt_of_le ?_ (main_lt hj hJ).le
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℚ) < 2 ^ j)]
    have hy' : (y : ℚ) < 2 ^ j := by exact_mod_cast hy
    nlinarith [hy', show (0 : ℚ) < 3 ^ J j y by positivity]
  have hexcess : (j : ℚ) / 2 * (3 / 2) ^ J j y ≤ 2 ^ (49 * j / 50 - 1) := by
    refine le_trans ?_ (excess_le hj hJ)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hsum : ((shortcutStep^[j] y : ℕ) : ℚ) < 2 ^ (49 * j / 50) := by
    have h := endpoint_le j y
    have hsplit : (2 : ℚ) ^ (49 * j / 50 - 1) + 2 ^ (49 * j / 50 - 1)
        = 2 ^ (49 * j / 50) := by
      rw [← two_mul, ← pow_succ']
      congr 1
      omega
    linarith
  exact_mod_cast hsum

/-- Segment drop in next-height form: the endpoint is below
`2^⌈98j/100⌉`, the next height in the recursion
`j ↦ ⌈98j/100⌉` of n-7f96237c69. -/
theorem segment_drop_ceil {j y : ℕ} (hj : 200 ≤ j) (hy : y < 2 ^ j)
    (hJ : 100 * J j y ≤ 61 * j) :
    shortcutStep^[j] y < 2 ^ ((98 * j + 99) / 100) := by
  refine lt_of_lt_of_le (segment_drop hj hy hJ) ?_
  apply Nat.pow_le_pow_right (by norm_num)
  omega

end HrestartSegment


/-!
# hrestart formalization, stage 2: marked count

Stage 2 of the four-stage decomposition in findings n-7f96237c69
(line-check of the elementary `hrestart` route, following the
minimal-chain audit n-4c9fd0ddde; stage 1 segment drop is
`HrestartSegment`, note n-27de4651f4): the marked values below `2^j`,
those with `61 * j < 100 * J j y` (odd count above `0.61 j`, the
complement of stage 1's unmarked hypothesis), number at most
`2^j * exp (-121 * j / 5000)`, hence at most `2^j * exp (-j / 42)`.

Route: one-sided Chernoff at `λ = 11 / 50`, using the exact
exponential sum `∑ y < 2^j, exp (λ (2 J j y - j)) =
(exp λ + exp (-λ))^j` (pairing `y` with `y + 2^(j-1)`-style shift, as
in our clock stage 2 `ClockMarked`, note n-bdd0a99163; the three
auxiliary lemmas are reproduced here so this file is self-contained
modulo the landed `RecordInequality`).  This replaces the
parity-bijection + entropy-tail route suggested in n-7f96237c69 §2:
it needs no binomial count and is stronger (no polynomial prefactor).
The exponent `121 / 5000 = 0.0242` is the Hoeffding rate
`2 * (0.61 - 1/2)^2`; the true large-deviation rate is
`D(0.61 ‖ 1/2) = 0.024399…`, so the exponent is near-optimal but not
sharp, and `λ = 11 / 50` is the exact optimizer of the Chernoff
exponent `λ * 0.22 - λ^2 / 2` (verify.py).  Exact counts
`#{y < 2^j : J j y = m} = C(j, m)` were verified numerically for
`j ≤ 14` but are not formalized here; the marked set is nonempty for
every `j ≥ 1` (`J j y = j` is attained, checked `j ≤ 14`), so the
bound is a genuine fraction bound, not vacuity.  No converse is
claimed: marked is sufficient, not necessary, for segment failure
(stage 1 witness), so this count is an upper bound on the bad rows
only through the first-marked-segment charging of stage 3.

Corollary for stage 3 (`marked_card_pow_le`): if `k ^ 100 ≤ 2 ^ j`
(the height condition `j ≥ 100 * log₂ k` of n-7f96237c69 in integer
form) then `card ^ 5 * k ^ 17 ≤ (2 ^ j) ^ 5`, i.e. the marked
fraction is at most `k ^ (-17/5) = k ^ (-3.4)`, since
`17 * log 2 / 100 = 0.11783… < 121 / 1000 = 0.121`.

Credits: anton (64-step brief n-a9bd8a5d1a, elementary restart route),
mali (restart audit n-6afe26e238), matthewhart (explicit constants
n-cc1e618077), jshufro (landed record inequality / `J`),
ryansandford workers (minimal-chain audit n-4c9fd0ddde, hrestart
line-check n-7f96237c69, clock marked count n-bdd0a99163).  Neither
callback is discharged and Collatz is not proved: charging and height
recursion / glue (stages 3–4) remain, and `hP` is still open.
-/

namespace HrestartMarked

open Finset CollatzConjecture CollatzConjecture.RecordInequality

/-- `J i y` depends only on `y` modulo `2^i`: shifting by a multiple
of `2^i` does not change the first `i` parity bits.  (Reproduced from
our clock stage 2, `ClockMarked`.) -/
lemma J_add_two_pow_mul (i y t : ℕ) : J i (y + 2 ^ i * t) = J i y := by
  simp only [MinimalChainThreshEq.J_eq_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hsplit : 2 ^ i * t = 2 ^ s * (2 ^ (i - s) * t) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hs.le]
  rw [hsplit, shortcutIterate_add_two_pow_mul]
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ (i - s) = 2 * u := by
    obtain ⟨u, hu⟩ : 2 ∣ 2 ^ (i - s) :=
      dvd_pow_self 2 (by omega : i - s ≠ 0)
    exact ⟨u, hu⟩
  rw [hu]
  have : 3 ^ shortcutOddCount s y * (2 * u * t)
      = 2 * (3 ^ shortcutOddCount s y * (u * t)) := by ring
  rw [this, Nat.add_mul_mod_self_left]

/-- One more prefix step appends the next parity bit. -/
lemma J_succ_append (i y : ℕ) :
    J (i + 1) y = J i y + (shortcutStep^[i] y) % 2 := by
  simp only [MinimalChainThreshEq.J_eq_sum]
  rw [Finset.sum_range_succ]

/-- Exact exponential sum over a complete block of residues.
(Reproduced from our clock stage 2, `ClockMarked`.) -/
lemma exp_sum_range_pow (i : ℕ) (lam : ℝ) :
    ∑ y ∈ Finset.range (2 ^ i),
        Real.exp (lam * (2 * (J i y : ℝ) - i))
      = (Real.exp lam + Real.exp (-lam)) ^ i := by
  induction i with
  | zero =>
      simp [MinimalChainThreshEq.J_eq_sum]
  | succ i ih =>
      have hsplit : (2 : ℕ) ^ (i + 1) = 2 ^ i + 2 ^ i := by
        rw [pow_succ]; ring
      rw [hsplit, Finset.sum_range_add]
      have hpair : ∀ y : ℕ,
          Real.exp (lam * (2 * (J (i + 1) y : ℝ) - ((i + 1 : ℕ) : ℝ)))
            + Real.exp (lam * (2 * (J (i + 1) (2 ^ i + y) : ℝ) - ((i + 1 : ℕ) : ℝ)))
          = Real.exp (lam * (2 * (J i y : ℝ) - i))
            * (Real.exp lam + Real.exp (-lam)) := by
        intro y
        have hJ1 : J (i + 1) y = J i y + (shortcutStep^[i] y) % 2 :=
          J_succ_append i y
        have hJ2 : J (i + 1) (2 ^ i + y)
            = J i y + (1 - (shortcutStep^[i] y) % 2) := by
          rw [J_succ_append]
          have hJy : J i (2 ^ i + y) = J i y := by
            rw [Nat.add_comm (2 ^ i) y]
            have := J_add_two_pow_mul i y 1
            rwa [mul_one] at this
          rw [hJy]
          congr 1
          have hshift : shortcutStep^[i] (2 ^ i + y)
              = shortcutStep^[i] y + 3 ^ shortcutOddCount i y := by
            rw [Nat.add_comm (2 ^ i) y]
            have := shortcutIterate_add_two_pow_mul i y 1
            rwa [mul_one, mul_one] at this
          rw [hshift]
          have hodd : 3 ^ shortcutOddCount i y % 2 = 1 := by
            rw [Nat.pow_mod]
            simp
          have hb : (shortcutStep^[i] y) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          omega
        have hb : (shortcutStep^[i] y) % 2 = 0
            ∨ (shortcutStep^[i] y) % 2 = 1 := by
          have := Nat.mod_lt (shortcutStep^[i] y) (by norm_num : 0 < 2)
          omega
        have e : ∀ c : ℝ,
            Real.exp (lam * (2 * ((J i y : ℝ) + c) - ((i : ℝ) + 1)))
              = Real.exp (lam * (2 * (J i y : ℝ) - i))
                * Real.exp (lam * (2 * c - 1)) := by
          intro c
          rw [← Real.exp_add]
          congr 1
          ring
        rcases hb with hb | hb
        · rw [hJ1, hJ2, hb]; push_cast; rw [e 0, e 1]; ring_nf
        · rw [hJ1, hJ2, hb]; push_cast; rw [e 1, e 0]; ring_nf
      have hsum_pair :
          (∑ y ∈ Finset.range (2 ^ i),
              Real.exp (lam * (2 * (J (i + 1) y : ℝ) - ((i + 1 : ℕ) : ℝ))))
            + (∑ y ∈ Finset.range (2 ^ i),
              Real.exp (lam * (2 * (J (i + 1) (2 ^ i + y) : ℝ)
                - ((i + 1 : ℕ) : ℝ))))
          = ∑ y ∈ Finset.range (2 ^ i),
              Real.exp (lam * (2 * (J i y : ℝ) - i))
                * (Real.exp lam + Real.exp (-lam)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => hpair y
      rw [hsum_pair, ← Finset.sum_mul, ih, pow_succ]

/-- **Marked count** (n-7f96237c69 §2): values below `2^j` with odd
count above `0.61 j` number at most `2^j * exp (-121 * j / 5000)`.
One-sided Chernoff at `λ = 11 / 50` on the exact exponential sum. -/
theorem marked_card_le (j : ℕ) :
    (((Finset.range (2 ^ j)).filter
      (fun y => 61 * j < 100 * J j y)).card : ℝ)
      ≤ 2 ^ j * Real.exp (-121 * j / 5000) := by
  classical
  set A := (Finset.range (2 ^ j)).filter
    (fun y => 61 * j < 100 * J j y) with hA
  set lam : ℝ := 11 / 50 with hlam
  -- Each marked value contributes at least `exp (121 * j / 2500)`.
  have hcontrib : ∀ y ∈ A, Real.exp (121 * j / 2500)
      ≤ Real.exp (lam * (2 * (J j y : ℝ) - j)) := by
    intro y hy
    rw [hA, Finset.mem_filter] at hy
    apply Real.exp_le_exp.mpr
    have h : (61 : ℝ) * j < 100 * (J j y : ℝ) := by exact_mod_cast hy.2
    rw [hlam]
    linarith
  have hsum_le : (A.card : ℝ) * Real.exp (121 * j / 2500)
      ≤ 2 ^ j * Real.exp (121 * j / 5000) := by
    have h1 : (A.card : ℝ) * Real.exp (121 * j / 2500)
        ≤ ∑ y ∈ A, Real.exp (lam * (2 * (J j y : ℝ) - j)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hcontrib
    have h2 : ∑ y ∈ A, Real.exp (lam * (2 * (J j y : ℝ) - j))
        ≤ ∑ y ∈ Finset.range (2 ^ j),
            Real.exp (lam * (2 * (J j y : ℝ) - j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun y _ _ => by positivity)
    rw [exp_sum_range_pow] at h2
    have hcosh : Real.exp lam + Real.exp (-lam)
        ≤ 2 * Real.exp (lam ^ 2 / 2) := by
      have h := Real.cosh_le_exp_half_sq lam
      rw [Real.cosh_eq] at h
      linarith
    have hpow : (Real.exp lam + Real.exp (-lam)) ^ j
        ≤ (2 * Real.exp (lam ^ 2 / 2)) ^ j :=
      pow_le_pow_left₀ (by positivity) hcosh j
    have heq : (2 * Real.exp (lam ^ 2 / 2)) ^ j
        = 2 ^ j * Real.exp (121 * j / 5000) := by
      rw [mul_pow, ← Real.exp_nat_mul, hlam]
      congr 2
      ring
    exact le_trans h1 (le_trans h2 (heq ▸ hpow))
  have hpos : (0 : ℝ) < Real.exp (121 * j / 2500) := Real.exp_pos _
  apply le_of_mul_le_mul_right _ hpos
  refine le_trans hsum_le ?_
  have e : (2 : ℝ) ^ j * Real.exp (-121 * j / 5000)
        * Real.exp (121 * j / 2500)
      = 2 ^ j * Real.exp (121 * j / 5000) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [e]

/-- Marked count in the `exp (-j / 42)` form quoted in n-7f96237c69. -/
theorem marked_card_le_exp_div_42 (j : ℕ) :
    (((Finset.range (2 ^ j)).filter
      (fun y => 61 * j < 100 * J j y)).card : ℝ)
      ≤ 2 ^ j * Real.exp (-(j : ℝ) / 42) := by
  refine le_trans (marked_card_le j) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hj : (0 : ℝ) ≤ j := by positivity
  linarith

/-- `log 2 < 7 / 10`, from the exponential series at `7 / 10`. -/
lemma log_two_lt : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
  have h := Real.sum_le_exp_of_nonneg (x := (7 : ℝ) / 10) (n := 4)
    (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- **Stage-3 form**: at heights with `k ^ 100 ≤ 2 ^ j` (i.e.
`j ≥ 100 * log₂ k`), the marked fraction is at most `k ^ (-17/5)`:
`card ^ 5 * k ^ 17 ≤ (2 ^ j) ^ 5`. -/
theorem marked_card_pow_le {j k : ℕ} (hk : k ^ 100 ≤ 2 ^ j) :
    (((Finset.range (2 ^ j)).filter
      (fun y => 61 * j < 100 * J j y)).card : ℝ) ^ 5 * k ^ 17
      ≤ (2 ^ j : ℝ) ^ 5 := by
  set A := (Finset.range (2 ^ j)).filter
    (fun y => 61 * j < 100 * J j y) with hA
  have hcard := marked_card_le j
  have hcard5 : (A.card : ℝ) ^ 5
      ≤ (2 ^ j : ℝ) ^ 5 * Real.exp (-121 * j / 1000) := by
    have hnn : (0 : ℝ) ≤ A.card := by positivity
    have h := pow_le_pow_left₀ hnn hcard 5
    refine le_trans h ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    apply le_of_eq
    congr 2
    push_cast
    ring
  have hk17 : (k : ℝ) ^ 17 ≤ Real.exp (121 * j / 1000) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact (Real.exp_pos _).le
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ) ^ 17)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      have hlog : 100 * Real.log (k : ℝ) ≤ j * Real.log 2 := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (k : ℝ) ^ 100)
          (by exact_mod_cast hk : ((k : ℝ) ^ 100) ≤ 2 ^ j)
        rwa [Real.log_pow, Real.log_pow] at h
      have hj : (0 : ℝ) ≤ j := by positivity
      have hlog2j : (j : ℝ) * Real.log 2 ≤ j * (7 / 10) :=
        mul_le_mul_of_nonneg_left log_two_lt.le hj
      push_cast
      linarith [hlog, hlog2j]
  calc (A.card : ℝ) ^ 5 * k ^ 17
      ≤ ((2 ^ j : ℝ) ^ 5 * Real.exp (-121 * j / 1000))
          * Real.exp (121 * j / 1000) :=
        mul_le_mul hcard5 hk17 (by positivity) (by positivity)
    _ = (2 ^ j : ℝ) ^ 5 := by
        rw [mul_assoc, ← Real.exp_add,
          show (-121 * (j : ℝ) / 1000 + 121 * j / 1000) = 0 by ring]
        simp

end HrestartMarked


/-!
# hrestart formalization, stage 3: charging

Stage 3 of the four-stage decomposition in findings n-7f96237c69
(line-check of the elementary `hrestart` route, following the
minimal-chain audit n-4c9fd0ddde; stage 1 segment drop
`HrestartSegment` n-27de4651f4, stage 2 marked count
`HrestartMarked` n-af703f1acb): the charging lemma.  A row whose
first marked segment starts at the strict record `y ∈ [2^(j-1), 2^j)`
at date `s` is charged to the pair `(s, y)`; this file bounds the
fiber over `(s, y)`.

Route (n-7f96237c69 §3): the landed record inequality
`0 ≤ y - 3^p * B / 2^s ≤ p / 3`, where `B = 3n + 2 ∈ [3·2^k, 3·2^(k+1))`
and `p = J s B ≤ s`, pins `B` to an interval of length
`≤ 8s·2^k/2^j`, and `p` is unique for fixed `(s, y)` because the
`B`-range has ratio `< 2` (load-bearing: with ratio `≥ 2` two
different `p` occur, exact witness in verify.py) while consecutive
`3^p` differ by a factor `3`, and `p < y` makes the additive slack
`p/3` relatively small (also load-bearing: abstract counterexample
with `p ≥ y` in verify.py).  Hence the fiber
`#{n < 2^(k+1) : T^[s] (3n+2) = y, strict record, B ≥ 3·2^k}`
has card `≤ 3s·2^k/2^j + 1`.  Summing over `s ≤ 6k` and marked `y`
(stage 2) is stage 4 glue.

Adversarial checks (verify.py, exact): actual record fibers for
`k ≤ 10`, `s ≤ 80` all satisfy the bound and `p`-uniqueness (worst
fiber/bound ratio well below `1`, bound not sharp); abstract
`p`-uniqueness brute-forced over small parameters with no
counterexample; counterexamples when the `B`-range ratio reaches `2`
and when `p ≥ y`; the record hypothesis is load-bearing for the
inequality itself (non-record visits can have excess `> p/3`).
No converse is claimed: charging is an upper bound on bad rows only
through the first-marked-segment union of stage 4.

Credits: anton (64-step brief n-a9bd8a5d1a, elementary restart route),
mali (restart audit n-6afe26e238), matthewhart (explicit constants
n-cc1e618077), jshufro (landed record inequality), ryansandford
workers (n-4c9fd0ddde, n-7f96237c69).  Neither callback is discharged
and Collatz is not proved: height recursion / glue (stage 4) remains,
and `hP` is still open.
-/

namespace HrestartCharging

open CollatzConjecture CollatzConjecture.RecordInequality

/-- A finset of naturals inside a rational interval `[lo, hi]` has
card at most `hi - lo + 1`. -/
lemma card_le_of_mem_interval {S : Finset ℕ} {lo hi : ℚ} (hlo : lo ≤ hi)
    (h : ∀ n ∈ S, lo ≤ n ∧ (n : ℚ) ≤ hi) :
    (S.card : ℚ) ≤ hi - lo + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
    linarith
  · set a := S.min' hne with ha
    set b := S.max' hne with hb
    have hsub : S ⊆ Finset.Icc a b := by
      intro n hn
      rw [Finset.mem_Icc]
      exact ⟨S.min'_le n hn, S.le_max' n hn⟩
    have hcard : S.card ≤ b + 1 - a := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at this
    have hab : a ≤ b := S.min'_le b (S.max'_mem hne)
    have h1 := (h a (S.min'_mem hne)).1
    have h2 := (h b (S.max'_mem hne)).2
    have hcard' : (S.card : ℚ) ≤ b + 1 - a := by
      have h3 : (S.card : ℚ) ≤ ((b + 1 - a : ℕ) : ℚ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega : a ≤ b + 1)] at h3
      push_cast at h3
      linarith
    linarith

/-- `J t x ≤ t`: the odd count is at most the number of steps. -/
lemma J_le (t x : ℕ) : J t x ≤ t := by
  simp only [MinimalChainThreshEq.J_eq_sum]
  calc ∑ i ∈ Finset.range t, (shortcutStep^[i] x) % 2
      ≤ ∑ _i ∈ Finset.range t, 1 :=
        Finset.sum_le_sum fun i _ => by
          have := Nat.mod_lt (shortcutStep^[i] x) (by norm_num : 0 < 2)
          omega
    _ = t := by simp

/-- Multiplied-out form of the record inequality bounds:
`3^p * B ≤ y * 2^s` and `(y - p/3) * 2^s ≤ 3^p * B`. -/
lemma ineq_mul {s y B p : ℕ}
    (h : 0 ≤ (y : ℚ) - 3 ^ p / 2 ^ s * B ∧
      (y : ℚ) - 3 ^ p / 2 ^ s * B ≤ p / 3) :
    3 ^ p * B ≤ (y : ℚ) * 2 ^ s ∧
      ((y : ℚ) - p / 3) * 2 ^ s ≤ 3 ^ p * B := by
  have hs : (0 : ℚ) < 2 ^ s := by positivity
  constructor
  · have h' := mul_le_mul_of_nonneg_right h.1 hs.le
    rw [zero_mul] at h'
    have e : ((y : ℚ) - 3 ^ p / 2 ^ s * B) * 2 ^ s
        = y * 2 ^ s - 3 ^ p * B := by field_simp
    rw [e] at h'
    linarith
  · have h' := mul_le_mul_of_nonneg_right h.2 hs.le
    have e : ((y : ℚ) - 3 ^ p / 2 ^ s * B) * 2 ^ s
        = y * 2 ^ s - 3 ^ p * B := by field_simp
    rw [e] at h'
    have hp : (0 : ℚ) ≤ p := by positivity
    nlinarith [h', mul_nonneg hp hs.le]

/-- One direction of `p`-uniqueness: `p₁ < p₂` is impossible when
`B₁ < 2 * B₂` and `p₁ < y`. -/
lemma p_not_lt {s y B₁ B₂ p₁ p₂ : ℕ} (hB : (B₁ : ℚ) < 2 * B₂)
    (hp₁ : p₁ < y)
    (h1 : 0 ≤ (y : ℚ) - 3 ^ p₁ / 2 ^ s * B₁ ∧
      (y : ℚ) - 3 ^ p₁ / 2 ^ s * B₁ ≤ p₁ / 3)
    (h2 : 0 ≤ (y : ℚ) - 3 ^ p₂ / 2 ^ s * B₂ ∧
      (y : ℚ) - 3 ^ p₂ / 2 ^ s * B₂ ≤ p₂ / 3) :
    ¬ p₁ < p₂ := by
  intro hlt
  obtain ⟨h1u, h1l⟩ := ineq_mul h1
  obtain ⟨h2u, h2l⟩ := ineq_mul h2
  have ha : (0 : ℚ) < 3 ^ p₁ := by positivity
  have hab : (3 : ℚ) * 3 ^ p₁ ≤ (3 : ℚ) ^ p₂ := by
    have h : (3 : ℚ) ^ (p₁ + 1) ≤ 3 ^ p₂ :=
      pow_le_pow_right₀ (by norm_num) hlt
    rw [pow_succ] at h
    linarith [h]
  have hB2 : (0 : ℚ) ≤ B₂ := by positivity
  have step1 : (3 : ℚ) * 3 ^ p₁ * B₂ ≤ 3 ^ p₂ * B₂ :=
    mul_le_mul_of_nonneg_right hab hB2
  have step2 : (3 : ℚ) ^ p₁ * B₁ < 2 * (3 ^ p₁ * B₂) := by
    have h := mul_lt_mul_of_pos_left hB ha
    calc 3 ^ p₁ * (B₁ : ℚ) < 3 ^ p₁ * (2 * B₂) := h
      _ = 2 * (3 ^ p₁ * B₂) := by ring
  have hs : (0 : ℚ) < 2 ^ s := by positivity
  have hp₁' : (p₁ : ℚ) * 2 ^ s < y * 2 ^ s :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hp₁) hs
  nlinarith [step1, step2, h1l, h2u, hp₁', hs]

/-- **`p`-uniqueness** (n-7f96237c69 §3): for fixed `(s, y)`, at most
one `p < y` can satisfy the record inequality with
`B ∈ [3·2^k, 3·2^(k+1))`.  The ratio-`< 2` range and `p < y` are both
load-bearing (verify.py counterexamples). -/
theorem p_unique {k s y B₁ B₂ p₁ p₂ : ℕ}
    (hB₁ : 3 * 2 ^ k ≤ B₁ ∧ B₁ < 3 * 2 ^ (k + 1))
    (hB₂ : 3 * 2 ^ k ≤ B₂ ∧ B₂ < 3 * 2 ^ (k + 1))
    (hp₁ : p₁ < y) (hp₂ : p₂ < y)
    (h1 : 0 ≤ (y : ℚ) - 3 ^ p₁ / 2 ^ s * B₁ ∧
      (y : ℚ) - 3 ^ p₁ / 2 ^ s * B₁ ≤ p₁ / 3)
    (h2 : 0 ≤ (y : ℚ) - 3 ^ p₂ / 2 ^ s * B₂ ∧
      (y : ℚ) - 3 ^ p₂ / 2 ^ s * B₂ ≤ p₂ / 3) :
    p₁ = p₂ := by
  have hpow : (0 : ℚ) < 2 ^ k := by positivity
  have hratio₁ : (B₁ : ℚ) < 2 * B₂ := by
    have h1' : (B₁ : ℚ) < 3 * 2 ^ (k + 1) := by exact_mod_cast hB₁.2
    have h2' : (3 : ℚ) * 2 ^ k ≤ B₂ := by exact_mod_cast hB₂.1
    rw [pow_succ] at h1'
    nlinarith
  have hratio₂ : (B₂ : ℚ) < 2 * B₁ := by
    have h1' : (3 : ℚ) * 2 ^ k ≤ B₁ := by exact_mod_cast hB₁.1
    have h2' : (B₂ : ℚ) < 3 * 2 ^ (k + 1) := by exact_mod_cast hB₂.2
    rw [pow_succ] at h2'
    nlinarith
  exact le_antisymm
    (Nat.le_of_not_lt (p_not_lt hratio₂ hp₂ h2 h1))
    (Nat.le_of_not_lt (p_not_lt hratio₁ hp₁ h1 h2))

/-- **Interval length** (n-7f96237c69 §3): the record inequality pins
`B` to `[2^s (y - p/3) / 3^p, 2^s y / 3^p]`, of length
`≤ 8s·2^k/2^j` when `2^(j-1) ≤ y`, `p ≤ s`, `2p ≤ 3y`,
`B < 3·2^(k+1)`. -/
theorem interval_length_le {k j s y B p : ℕ} (hj : 1 ≤ j)
    (hB : B < 3 * 2 ^ (k + 1)) (hy : 2 ^ (j - 1) ≤ y)
    (hp : p ≤ s) (hpy : 2 * p ≤ 3 * y)
    (h : 0 ≤ (y : ℚ) - 3 ^ p / 2 ^ s * B ∧
      (y : ℚ) - 3 ^ p / 2 ^ s * B ≤ p / 3) :
    2 ^ s * y / 3 ^ p - 2 ^ s * ((y : ℚ) - p / 3) / 3 ^ p
      ≤ 8 * s * 2 ^ k / 2 ^ j := by
  obtain ⟨hu, hl⟩ := ineq_mul h
  have hA : (0 : ℚ) < 3 ^ p := by positivity
  have hypos : (0 : ℚ) < y := by
    have : 0 < 2 ^ (j - 1) := by positivity
    exact_mod_cast lt_of_lt_of_le this hy
  have hyhalf : (y : ℚ) / 2 ≤ y - p / 3 := by
    have : (2 : ℚ) * p ≤ 3 * y := by exact_mod_cast hpy
    linarith
  have hs : (0 : ℚ) < 2 ^ s := by positivity
  -- Lower bound on `3^p`: `(y/2) * 2^s ≤ 3^p * B < 3^p * 6 * 2^k`.
  have hBlim : (B : ℚ) < 6 * 2 ^ k := by
    have h' : (B : ℚ) < 3 * 2 ^ (k + 1) := by exact_mod_cast hB
    rw [pow_succ] at h'
    linarith
  have hlow : (y : ℚ) / 2 * 2 ^ s < 3 ^ p * (6 * 2 ^ k) := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hBlim hA)
    calc (y : ℚ) / 2 * 2 ^ s ≤ ((y : ℚ) - p / 3) * 2 ^ s :=
          mul_le_mul_of_nonneg_right hyhalf hs.le
      _ ≤ 3 ^ p * B := hl
  have hratio : (2 : ℚ) ^ s / 3 ^ p ≤ 12 * 2 ^ k / (y : ℚ) := by
    rw [div_le_div_iff₀ hA hypos]
    nlinarith [hlow]
  have hlen : 2 ^ s * y / 3 ^ p - 2 ^ s * ((y : ℚ) - p / 3) / 3 ^ p
      = (p / 3) * (2 ^ s / 3 ^ p) := by field_simp; ring
  rw [hlen]
  have hstep : (p / 3 : ℚ) * (2 ^ s / 3 ^ p) ≤ 4 * (s : ℚ) * 2 ^ k / (y : ℚ) := by
    have hp' : (p : ℚ) / 3 ≤ s / 3 := by
      have : (p : ℚ) ≤ s := by exact_mod_cast hp
      linarith
    calc (p / 3 : ℚ) * (2 ^ s / 3 ^ p)
        ≤ (s / 3) * (12 * 2 ^ k / y) :=
          mul_le_mul hp' hratio (by positivity) (by positivity)
      _ = 4 * (s : ℚ) * 2 ^ k / (y : ℚ) := by field_simp; ring
  refine le_trans hstep ?_
  have hyj : (2 : ℚ) ^ j / 2 ≤ y := by
    have h' : ((2 ^ (j - 1) : ℕ) : ℚ) ≤ y := by exact_mod_cast hy
    have e : ((2 ^ (j - 1) : ℕ) : ℚ) = 2 ^ j / 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℚ) ^ j = 2 ^ (j - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hj]
      linarith [this]
    rwa [e] at h'
  have hnum : (0 : ℚ) ≤ 4 * s * 2 ^ k := by positivity
  have hden : (0 : ℚ) < 2 ^ j / 2 := by positivity
  calc 4 * (s : ℚ) * 2 ^ k / (y : ℚ) ≤ (4 * s * 2 ^ k) / (2 ^ j / 2) :=
        div_le_div_of_nonneg_left hnum hden hyj
    _ = 8 * s * 2 ^ k / 2 ^ j := by field_simp; ring

/-- **Charging fiber bound** (n-7f96237c69 §3): for `y ∈ [2^(j-1), 2^j)`
and date `s < y`, the rows `n < 2^(k+1)` with `B = 3n + 2 ≥ 3·2^k`
whose orbit first reaches the strict record `y` at date `s` number
at most `3s·2^k/2^j + 1`.  All rows in the fiber share the same
`p = J s B` by `p_unique`, and `B` lies in the interval of
`interval_length_le`, so `n` lies in an interval of length
`≤ 8s·2^k/(3·2^j) ≤ 3s·2^k/2^j`. -/
theorem charging_fiber_card_le {k j s y : ℕ} (hj : 1 ≤ j)
    (hy1 : 2 ^ (j - 1) ≤ y) (hy2 : y < 2 ^ j) (hsy : s < y) :
    (((Finset.range (2 ^ (k + 1))).filter (fun n =>
      3 * 2 ^ k ≤ 3 * n + 2 ∧ shortcutStep^[s] (3 * n + 2) = y ∧
        ∀ i < s, y < shortcutStep^[i] (3 * n + 2))).card : ℚ)
      ≤ 3 * s * 2 ^ k / 2 ^ j + 1 := by
  classical
  set S := (Finset.range (2 ^ (k + 1))).filter (fun n =>
    3 * 2 ^ k ≤ 3 * n + 2 ∧ shortcutStep^[s] (3 * n + 2) = y ∧
      ∀ i < s, y < shortcutStep^[i] (3 * n + 2)) with hS
  have hnonneg : (0 : ℚ) ≤ 3 * s * 2 ^ k / 2 ^ j := by positivity
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty]
    simp
    linarith
  · obtain ⟨n₀, hn₀⟩ := hne
    rw [hS, Finset.mem_filter, Finset.mem_range] at hn₀
    obtain ⟨hn₀lt, hn₀B, hn₀y, hn₀rec⟩ := hn₀
    set p := J s (3 * n₀ + 2) with hpdef
    have hp_le : p ≤ s := J_le s (3 * n₀ + 2)
    -- Record inequality for every row in the fiber, with common `p`.
    have key : ∀ n ∈ S,
        2 ^ s * ((y : ℚ) - p / 3) / 3 ^ p ≤ 3 * n + 2 ∧
          (3 * n + 2 : ℚ) ≤ 2 ^ s * y / 3 ^ p := by
      intro n hn
      rw [hS, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnlt, hnB, hny, hnrec⟩ := hn
      have hBlt : 3 * n + 2 < 3 * 2 ^ (k + 1) := by omega
      have hB₀lt : 3 * n₀ + 2 < 3 * 2 ^ (k + 1) := by omega
      have hineq : ∀ m : ℕ, shortcutStep^[s] (3 * m + 2) = y →
          (∀ i < s, y < shortcutStep^[i] (3 * m + 2)) →
          0 ≤ (y : ℚ) - 3 ^ J s (3 * m + 2) / 2 ^ s * ((3 * m + 2 : ℕ) : ℚ) ∧
            (y : ℚ) - 3 ^ J s (3 * m + 2) / 2 ^ s * ((3 * m + 2 : ℕ) : ℚ)
              ≤ J s (3 * m + 2) / 3 := by
        intro m hmy hmrec
        have h := record_inequality s (3 * m + 2) (fun i hi => by
          rw [hmy]; exact hmrec i hi)
        rwa [hmy] at h
      have h0 := hineq n₀ hn₀y hn₀rec
      rw [← hpdef] at h0
      have hpn : J s (3 * n + 2) = p := by
        exact @p_unique k s y (3 * n + 2) (3 * n₀ + 2)
          (J s (3 * n + 2)) p ⟨hnB, hBlt⟩ ⟨hn₀B, hB₀lt⟩
          (lt_of_le_of_lt (J_le s (3 * n + 2)) hsy)
          (lt_of_le_of_lt hp_le hsy)
          (hineq n hny hnrec) h0
      have h := hineq n hny hnrec
      rw [hpn] at h
      obtain ⟨hu, hl⟩ := ineq_mul h
      push_cast at hu hl
      have hA : (0 : ℚ) < 3 ^ p := by positivity
      constructor
      · rw [div_le_iff₀ hA]
        linarith [hl]
      · rw [le_div_iff₀ hA]
        linarith [hu]
    -- Interval for `n` itself.
    set lo : ℚ := (2 ^ s * ((y : ℚ) - p / 3) / 3 ^ p - 2) / 3 with hlo
    set hi : ℚ := (2 ^ s * y / 3 ^ p - 2) / 3 with hhi
    have hlen : hi - lo ≤ 3 * s * 2 ^ k / 2 ^ j := by
      have hB₀lt : 3 * n₀ + 2 < 3 * 2 ^ (k + 1) := by omega
      have h := interval_length_le hj hB₀lt hy1 hp_le
        (by omega : 2 * p ≤ 3 * y) (by
          have hineq := record_inequality s (3 * n₀ + 2) (fun i hi => by
            rw [hn₀y]; exact hn₀rec i hi)
          rw [hn₀y, ← hpdef] at hineq
          exact hineq)
      rw [hlo, hhi]
      have hX : (0 : ℚ) ≤ (s : ℚ) * 2 ^ k / 2 ^ j := by positivity
      have h8 : 8 * (s : ℚ) * 2 ^ k / 2 ^ j = 8 * ((s : ℚ) * 2 ^ k / 2 ^ j) := by
        ring
      have h3 : 3 * (s : ℚ) * 2 ^ k / 2 ^ j = 3 * ((s : ℚ) * 2 ^ k / 2 ^ j) := by
        ring
      rw [h8] at h
      rw [h3]
      linarith [h, hX]
    have hmem : ∀ n ∈ S, lo ≤ n ∧ (n : ℚ) ≤ hi := by
      intro n hn
      obtain ⟨h1, h2⟩ := key n hn
      constructor <;> rw [hlo, hhi] at * <;> linarith
    have hlohi : lo ≤ hi := by
      have hn₀S : n₀ ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_range]
        exact ⟨hn₀lt, hn₀B, hn₀y, hn₀rec⟩
      obtain ⟨h1, h2⟩ := hmem n₀ hn₀S
      linarith
    have hcard := card_le_of_mem_interval hlohi hmem
    linarith [hcard, hlen]

end HrestartCharging

namespace HrestartGlue

open CollatzConjecture CollatzConjecture.RecordInequality

attribute [local instance] Classical.propDecidable

/-- The octave `[2^k, 2^(k+1))` (assembly definition, verbatim). -/
def octave (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- `U k = ⌊√⌊√k⌋⌋` (assembly definition, verbatim). -/
def U (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Landing height `H k = 2^(U k)` (assembly definition, verbatim). -/
def H (k : ℕ) : ℕ := 2 ^ (U k)

/-- Clock-window radius (assembly definition, verbatim). -/
def rad (k : ℕ) : ℕ := (Nat.sqrt k + 1) * (Nat.log2 k + 1)

/-- First date below `H k` (assembly definition, verbatim). -/
def FirstBelow (k x t : ℕ) : Prop :=
  shortcutStep^[t] x < H k ∧ ∀ s < t, H k ≤ shortcutStep^[s] x

/-- Clock-ok rows (assembly definition, verbatim). -/
def ClockOK (c : ℕ → ℕ) (k n : ℕ) : Prop :=
  ∃ tA tB : ℕ,
    |(tA : ℤ) - c k| ≤ rad k ∧ |(tB : ℤ) - c k| ≤ rad k ∧
    FirstBelow k n tA ∧ FirstBelow k (3 * n + 2) tB

/-- Candidate rows (assembly definition, verbatim; condition 3 deleted). -/
noncomputable def Cstar (c : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (octave k).filter (fun n => ClockOK c k n ∧
    ∀ tA tB, FirstBelow k n tA → FirstBelow k (3 * n + 2) tB →
      shortcutStep^[tA] n ≠ shortcutStep^[tB] (3 * n + 2))

/-- Restart rows (assembly definition, verbatim). -/
noncomputable def Gstar (c M : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Cstar c k).filter (fun n => ∃ tB τ, FirstBelow k (3 * n + 2) tB ∧
    τ ≤ M k / 2 ∧
    shortcutStep^[τ] (shortcutStep^[tB] (3 * n + 2)) ≤ k ^ 100 ∧
    ∀ s < τ, k ^ 100 < shortcutStep^[s] (shortcutStep^[tB] (3 * n + 2)))

/-- First entrance of the orbit of `B` below `2^j` at date `s`. -/
def FirstPow (j s B : ℕ) : Prop :=
  shortcutStep^[s] B < 2 ^ j ∧ ∀ u < s, 2 ^ j ≤ shortcutStep^[u] B

/-- Height step `j ↦ j - j/50 = ⌈49j/50⌉`. -/
def hstep (j : ℕ) : ℕ := j - j / 50

/-- Height sequence from `u`. -/
def jseq (u i : ℕ) : ℕ := hstep^[i] u

lemma jseq_zero (u : ℕ) : jseq u 0 = u := rfl

lemma jseq_succ (u i : ℕ) : jseq u (i + 1) = hstep (jseq u i) :=
  Function.iterate_succ_apply' hstep i u

lemma hstep_le (j : ℕ) : hstep j ≤ j := Nat.sub_le j _

lemma jseq_le (u i : ℕ) : jseq u i ≤ u := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [jseq_succ]; exact le_trans (hstep_le _) ih

/-- Segment-drop height: `49j/50 ≤ hstep j`. -/
lemma floor_le_hstep (j : ℕ) : 49 * j / 50 ≤ hstep j := by
  unfold hstep
  omega

/-- Telescoping sum bound: while heights stay `≥ 200`, each step
drops by at least `j/67`, so the tested heights sum to `≤ 67u`.
(67 is loose: the ratio tends to 50.) -/
lemma sum_jseq_le {u i : ℕ} (h : ∀ t < i, 200 ≤ jseq u t) :
    ∑ t ∈ Finset.range i, jseq u t ≤ 67 * u := by
  have key : ∀ i, (∀ t < i, 200 ≤ jseq u t) →
      ∑ t ∈ Finset.range i, jseq u t + 67 * jseq u i ≤ 67 * u := by
    intro i
    induction i with
    | zero => intro _; simp [jseq_zero]
    | succ i ih =>
      intro h
      have h1 := ih (fun t ht => h t (by omega))
      have hj := h i (by omega)
      rw [Finset.sum_range_succ, jseq_succ]
      unfold hstep at *
      omega
  have := key i h
  omega

/-- The height sequence reaches `≤ thr` (for `thr ≥ 50`). -/
lemma exists_jseq_le {u thr : ℕ} (hthr : 50 ≤ thr) :
    ∃ i, jseq u i ≤ thr := by
  have key : ∀ i, jseq u i + i ≤ u ∨ jseq u i ≤ thr := by
    intro i
    induction i with
    | zero => exact Or.inl (by simp [jseq_zero])
    | succ i ih =>
      rcases ih with h | h
      · by_cases hj : jseq u i ≤ thr
        · exact Or.inr (le_trans (by rw [jseq_succ]; exact hstep_le _) hj)
        · left
          rw [jseq_succ]
          unfold hstep
          omega
      · exact Or.inr (le_trans (by rw [jseq_succ]; exact hstep_le _) h)
  rcases key (u + 1) with h | h
  · omega
  · exact ⟨u + 1, h⟩

/-- Entrance values lie in the top octave `[2^(j-1), 2^j)`:
the entering step must be even. -/
lemma entrance_ge {j s B : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s)
    (h : FirstPow j s B) : 2 ^ (j - 1) ≤ shortcutStep^[s] B := by
  obtain ⟨hlt, hmin⟩ := h
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hprev : 2 ^ j ≤ shortcutStep^[s'] B := hmin s' (by omega)
  rw [Function.iterate_succ_apply'] at hlt ⊢
  set x := shortcutStep^[s'] B with hx
  simp only [MinimalChainThreshEq.shortcutStep_eq] at hlt ⊢
  by_cases he : Even x
  · rw [ite_eq_left he] at hlt ⊢
    have : 2 ^ j / 2 ≤ x / 2 := Nat.div_le_div_right hprev
    have h2 : 2 ^ j / 2 = 2 ^ (j - 1) := by
      rw [← Nat.pow_sub_one] <;> omega
    omega
  · rw [ite_eq_right he] at hlt ⊢
    omega


/-- Marked strict-record witness for a bad row at height `j`. -/
def Witness (k j s y B : ℕ) : Prop :=
  100 * Nat.log2 k < j ∧ j ≤ U k ∧ s ≤ 6 * k ∧
  2 ^ (j - 1) ≤ y ∧ y < 2 ^ j ∧ 61 * j < 100 * J j y ∧
  shortcutStep^[s] B = y ∧ ∀ u < s, y < shortcutStep^[u] B

/-- Segment construction: if no marked record witness exists, first
entrances below successive heights exist at dates
`s ≤ tB + Σ_{t<i} jseq (U k) t`. -/
lemma construction {k B tB : ℕ} (hthr : 200 ≤ 100 * Nat.log2 k)
    (hB : 2 ^ (U k) ≤ B) (hstart : FirstPow (U k) tB B)
    (hdate : ∀ i, (∀ t < i, 100 * Nat.log2 k < jseq (U k) t) →
      tB + ∑ t ∈ Finset.range i, jseq (U k) t ≤ 6 * k)
    (hnomark : ¬ ∃ j s y, Witness k j s y B) :
    ∀ i, (∀ t < i, 100 * Nat.log2 k < jseq (U k) t) →
      ∃ s, s ≤ tB + ∑ t ∈ Finset.range i, jseq (U k) t ∧
        FirstPow (jseq (U k) i) s B := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨tB, by simp [jseq_zero], by simpa [jseq_zero] using hstart⟩
  | succ i ih =>
    intro h
    obtain ⟨s, hsle, hsfirst⟩ := ih (fun t ht => h t (by omega))
    set j := jseq (U k) i with hjdef
    have hjthr : 100 * Nat.log2 k < j := h i (by omega)
    have hj200 : 200 ≤ j := by omega
    have hjU : j ≤ U k := jseq_le _ _
    obtain ⟨hylt, hymin⟩ := hsfirst
    set y := shortcutStep^[s] B with hydef
    have hspos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · rw [hydef] at hylt
        simp only [Function.iterate_zero_apply] at hylt
        have : 2 ^ j ≤ 2 ^ (U k) :=
          Nat.pow_le_pow_right (by norm_num) hjU
        omega
      · exact hpos
    have hyge : 2 ^ (j - 1) ≤ y :=
      entrance_ge (by omega) hspos ⟨hylt, hymin⟩
    by_cases hmark : 61 * j < 100 * J j y
    · exfalso
      apply hnomark
      refine ⟨j, s, y, hjthr, hjU, ?_, hyge, hylt, hmark, rfl, ?_⟩
      · exact le_trans hsle (hdate i (fun t ht => h t (by omega)))
      · intro u hu
        have := hymin u hu
        omega
    · have hdrop : shortcutStep^[j] y < 2 ^ (jseq (U k) (i + 1)) := by
        rw [jseq_succ]
        exact lt_of_lt_of_le
          (HrestartSegment.segment_drop hj200 hylt (by omega))
          (Nat.pow_le_pow_right (by norm_num) (floor_le_hstep j))
      have hex : ∃ u, shortcutStep^[u] B < 2 ^ (jseq (U k) (i + 1)) := by
        refine ⟨j + s, ?_⟩
        rw [Function.iterate_add_apply]
        exact hdrop
      classical
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
      · have hle : Nat.find hex ≤ j + s := Nat.find_le (by
          rw [Function.iterate_add_apply]; exact hdrop)
        rw [Finset.sum_range_succ]
        omega
      · intro u hu
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex hu hlt

/-- `U k ^ 4 ≤ k`. -/
lemma U_pow_four_le (k : ℕ) : (U k) ^ 4 ≤ k := by
  unfold U
  have h1 : (Nat.sqrt (Nat.sqrt k)) ^ 2 ≤ Nat.sqrt k := Nat.sqrt_le' _
  have h2 : (Nat.sqrt k) ^ 2 ≤ k := Nat.sqrt_le' _
  calc (Nat.sqrt (Nat.sqrt k)) ^ 4
      = ((Nat.sqrt (Nat.sqrt k)) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt k) ^ 2 :=
        Nat.pow_le_pow_left h1 2
    _ ≤ k := h2

/-- For `k ≥ 2^128`, `2^32 ≤ U k`. -/
lemma U_ge {k : ℕ} (hk : 2 ^ 128 ≤ k) : 2 ^ 32 ≤ U k := by
  unfold U
  rw [Nat.le_sqrt]
  have h : (2 ^ 32) * (2 ^ 32) = 2 ^ 64 := by ring
  rw [h, Nat.le_sqrt]
  have h2 : (2 ^ 64) * (2 ^ 64) = 2 ^ 128 := by ring
  rw [h2]
  exact hk

/-- `67 * U k ≤ M k / 2` from `k ≤ 8 * (M k)^3`, `k ≥ 2^128`. -/
lemma sixtyseven_U_le {k M : ℕ} (hk : 2 ^ 128 ≤ k)
    (hM : k ≤ 8 * M ^ 3) : 67 * U k ≤ M / 2 := by
  have hU4 := U_pow_four_le k
  have hUge := U_ge hk
  have hUpos : 0 < U k := by omega
  suffices h : 134 * U k ≤ M by omega
  by_contra hlt
  push Not at hlt
  have h1 : M ^ 3 < (134 * U k) ^ 3 :=
    Nat.pow_lt_pow_left hlt (by norm_num)
  have h2 : (U k) ^ 4 ≤ 8 * (134 * U k) ^ 3 :=
    le_of_lt (lt_of_le_of_lt (le_trans hU4 hM) (by omega))
  have h3 : (U k) ^ 4 = (U k) ^ 3 * U k := by ring
  have h4 : 8 * (134 * U k) ^ 3 = (U k) ^ 3 * (8 * 134 ^ 3) := by ring
  rw [h3, h4] at h2
  have h5 : U k ≤ 8 * 134 ^ 3 :=
    Nat.le_of_mul_le_mul_left h2 (by positivity)
  norm_num at h5
  omega


lemma log2_ge {k : ℕ} (hk : 2 ^ 128 ≤ k) : 128 ≤ Nat.log2 k :=
  (Nat.le_log2 (by positivity)).mpr hk

lemma pow_log2_le {k : ℕ} (hk : 2 ^ 128 ≤ k) : 2 ^ Nat.log2 k ≤ k :=
  (Nat.le_log2 (by positivity)).mp le_rfl

lemma lt_pow_log2_succ {k : ℕ} (hk : 2 ^ 128 ≤ k) :
    k < 2 ^ (Nat.log2 k + 1) :=
  (Nat.log2_lt (by positivity)).mp (by omega)

lemma U_le (k : ℕ) : U k ≤ k :=
  le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)

/-- `10^8 * L^4 ≤ 2^L` for `L ≥ 128` (very loose). -/
lemma pow_four_le_two_pow {L : ℕ} (hL : 128 ≤ L) :
    10 ^ 8 * L ^ 4 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have hstep : (L + 1) ^ 4 ≤ 2 * L ^ 4 := by
      nlinarith [sq_nonneg (L ^ 2 - 2 * L), sq_nonneg (L ^ 2),
        mul_le_mul_of_nonneg_left hL (Nat.zero_le (L ^ 3))]
    calc 10 ^ 8 * (L + 1) ^ 4 ≤ 10 ^ 8 * (2 * L ^ 4) :=
          Nat.mul_le_mul_left _ hstep
      _ = 2 * (10 ^ 8 * L ^ 4) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (L + 1) := by ring

/-- Tested heights start below the landing height: `100 log2 k ≤ U k`. -/
lemma thr_le_U {k : ℕ} (hk : 2 ^ 128 ≤ k) :
    100 * Nat.log2 k ≤ U k := by
  have hL := log2_ge hk
  unfold U
  rw [Nat.le_sqrt, Nat.le_sqrt]
  have h1 : (100 * Nat.log2 k) * (100 * Nat.log2 k)
      * ((100 * Nat.log2 k) * (100 * Nat.log2 k))
      = 10 ^ 8 * (Nat.log2 k) ^ 4 := by ring
  rw [h1]
  exact le_trans (pow_four_le_two_pow hL) (pow_log2_le hk)

/-- A bad row (`Cstar ∖ Gstar`) has a marked strict-record witness. -/
lemma bad_witness {c M : ℕ → ℕ} {k n : ℕ} (hk : 2 ^ 128 ≤ k)
    (hc : c k + rad k + M k / 2 ≤ 6 * k) (hM : k ≤ 8 * (M k) ^ 3)
    (hnC : n ∈ Cstar c k) (hnG : n ∉ Gstar c M k) :
    ∃ j s y, Witness k j s y (3 * n + 2) := by
  by_contra hnomark
  apply hnG
  have hnC' := hnC
  unfold Cstar octave at hnC'
  rw [Finset.mem_filter, Finset.mem_Ico] at hnC'
  obtain ⟨⟨hnlo, hnhi⟩, hclock, -⟩ := hnC'
  obtain ⟨tA, tB, -, habsB, -, hfirstB⟩ := hclock
  have htB : tB ≤ c k + rad k := by
    have h := (abs_le.mp habsB).2
    omega
  have h67 : 67 * U k ≤ M k / 2 := sixtyseven_U_le hk hM
  have hL := log2_ge hk
  have hdate : ∀ i, (∀ t < i, 100 * Nat.log2 k < jseq (U k) t) →
      tB + ∑ t ∈ Finset.range i, jseq (U k) t ≤ 6 * k := by
    intro i hi
    have hsum := sum_jseq_le (u := U k) (i := i)
      (fun t ht => by have := hi t ht; omega)
    omega
  have hB : 2 ^ (U k) ≤ 3 * n + 2 := by
    calc 2 ^ (U k) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) (U_le k)
      _ ≤ n := hnlo
      _ ≤ 3 * n + 2 := by omega
  classical
  have hexists : ∃ i, jseq (U k) i ≤ 100 * Nat.log2 k :=
    exists_jseq_le (by omega)
  set i1 := Nat.find hexists with hi1def
  have hi1 : jseq (U k) i1 ≤ 100 * Nat.log2 k := Nat.find_spec hexists
  have hi1min : ∀ t < i1, 100 * Nat.log2 k < jseq (U k) t := by
    intro t ht
    by_contra hle
    push Not at hle
    exact Nat.find_min hexists ht hle
  obtain ⟨s, hsle, hsfirst⟩ := construction (by omega) hB hfirstB
    hdate hnomark i1 hi1min
  obtain ⟨hslt, hsmin⟩ := hsfirst
  have hsk : shortcutStep^[s] (3 * n + 2) ≤ k ^ 100 := by
    refine le_of_lt (lt_of_lt_of_le hslt ?_)
    calc 2 ^ jseq (U k) i1 ≤ 2 ^ (100 * Nat.log2 k) :=
          Nat.pow_le_pow_right (by norm_num) hi1
      _ = (2 ^ Nat.log2 k) ^ 100 := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ k ^ 100 := Nat.pow_le_pow_left (pow_log2_le hk) 100
  have htBs : tB ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : H k ≤ shortcutStep^[s] (3 * n + 2) := hfirstB.2 s hlt
    have h2 : 2 ^ jseq (U k) i1 ≤ H k := by
      unfold H
      exact Nat.pow_le_pow_right (by norm_num)
        (le_trans hi1 (thr_le_U hk))
    omega
  have hsum67 : ∑ t ∈ Finset.range i1, jseq (U k) t ≤ 67 * U k :=
    sum_jseq_le (fun t ht => by have := hi1min t ht; omega)
  have hexτ : ∃ τ, shortcutStep^[τ] (shortcutStep^[tB] (3 * n + 2))
      ≤ k ^ 100 := by
    refine ⟨s - tB, ?_⟩
    have heq : s - tB + tB = s := by omega
    have := hsk
    rw [← heq, Function.iterate_add_apply] at this
    exact this
  classical
  set τ := Nat.find hexτ with hτdef
  have hτspec : shortcutStep^[τ] (shortcutStep^[tB] (3 * n + 2))
      ≤ k ^ 100 := Nat.find_spec hexτ
  have hτle : τ ≤ M k / 2 := by
    have h1 : τ ≤ s - tB := Nat.find_le (by
      have heq : s - tB + tB = s := by omega
      have := hsk
      rw [← heq, Function.iterate_add_apply] at this
      exact this)
    omega
  unfold Gstar
  rw [Finset.mem_filter]
  refine ⟨hnC, tB, τ, hfirstB, hτle, hτspec, ?_⟩
  intro u hu
  by_contra hle
  push Not at hle
  exact Nat.find_min hexτ hu hle


/-- Marked values in the top octave `[2^(j-1), 2^j)`. -/
noncomputable def markedBand (j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (j - 1)) (2 ^ j)).filter (fun y => 61 * j < 100 * J j y)

/-- Charging fiber over `(s, y)` (stage 3 filter, verbatim). -/
noncomputable def fiber (k s y : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (k + 1))).filter (fun n =>
    3 * 2 ^ k ≤ 3 * n + 2 ∧ shortcutStep^[s] (3 * n + 2) = y ∧
      ∀ i < s, y < shortcutStep^[i] (3 * n + 2))

set_option maxRecDepth 8192 in
/-- Marked band count: `≤ 2^j / (200 * U k * k^3)` at tested heights.
Stage 2 applied at `2^log2 k` (since `k^100 ≤ 2^j` can fail at
`j = 100 log2 k + 1`); the fifth-power loss is absorbed by
`U k ^ 20 ≤ k ^ 5` and `k ≥ 2^128`.  Constant 200 is loose
(126 would do for the union arithmetic). -/
lemma marked_band_card_le {k j : ℕ} (hk : 2 ^ 128 ≤ k)
    (hj : 100 * Nat.log2 k < j) :
    ((markedBand j).card : ℝ) ≤ 2 ^ j / (200 * U k * k ^ 3) := by
  classical
  set L := Nat.log2 k with hLdef
  have hL : 128 ≤ L := log2_ge hk
  have hkpos : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hUpos : (0 : ℝ) < U k := by
    have h := U_ge hk
    have : 0 < U k := by omega
    exact_mod_cast this
  have hsub : markedBand j ⊆
      (Finset.range (2 ^ j)).filter (fun y => 61 * j < 100 * J j y) := by
    intro y hy
    unfold markedBand at hy
    rw [Finset.mem_filter, Finset.mem_Ico] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hy.1.2, hy.2⟩
  have hcardle : ((markedBand j).card : ℝ) ≤
      (((Finset.range (2 ^ j)).filter
        (fun y => 61 * j < 100 * J j y)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hstage := HrestartMarked.marked_card_pow_le (j := j) (k := 2 ^ L)
    (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
  push_cast at hstage
  have h5 : ((markedBand j).card : ℝ) ^ 5 * ((2 : ℝ) ^ L) ^ 17
      ≤ (2 ^ j : ℝ) ^ 5 := by
    refine le_trans ?_ hstage
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hcardle 5
  by_contra hgt
  push Not at hgt
  have hden : (0 : ℝ) < 200 * U k * k ^ 3 := by positivity
  have hgt' : (2 : ℝ) ^ j < (markedBand j).card * (200 * U k * k ^ 3) :=
    (div_lt_iff₀ hden).mp hgt
  have hcardpos : (0 : ℝ) < (markedBand j).card :=
    lt_trans (div_pos (by positivity) hden) hgt
  have hgt5 : ((2 : ℝ) ^ j) ^ 5
      < ((markedBand j).card) ^ 5 * (200 * U k * k ^ 3) ^ 5 := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ hgt' (by positivity) (by norm_num)
  have hcancel : ((2 : ℝ) ^ L) ^ 17 < (200 * U k * k ^ 3) ^ 5 := by
    have h := lt_of_le_of_lt h5 hgt5
    exact lt_of_mul_lt_mul_left h (by positivity)
  have hraise : (2 : ℝ) ^ (68 * L) < (200 * U k * k ^ 3) ^ 20 := by
    have h := pow_lt_pow_left₀ hcancel (by positivity)
      (show (4 : ℕ) ≠ 0 by norm_num)
    have e1 : (((2 : ℝ) ^ L) ^ 17) ^ 4 = (2 : ℝ) ^ (68 * L) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    have e2 : ((200 * U k * k ^ 3 : ℝ) ^ 5) ^ 4
        = (200 * U k * k ^ 3) ^ 20 := by
      rw [← pow_mul]
    rwa [e1, e2] at h
  have hU20 : (U k : ℝ) ^ 20 ≤ (k : ℝ) ^ 5 := by
    have h : ((U k : ℝ)) ^ 4 ≤ k := by
      exact_mod_cast U_pow_four_le k
    calc (U k : ℝ) ^ 20 = ((U k : ℝ) ^ 4) ^ 5 := by ring
      _ ≤ (k : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h 5
  have hklt : (k : ℝ) < (2 : ℝ) ^ (L + 1) := by
    have h := lt_pow_log2_succ hk
    exact_mod_cast h
  have hk60 : (k : ℝ) ^ 60 < (2 : ℝ) ^ (60 * L + 60) := by
    have h := pow_lt_pow_left₀ hklt hkpos.le (show (60 : ℕ) ≠ 0 by norm_num)
    have e : ((2 : ℝ) ^ (L + 1)) ^ 60 = (2 : ℝ) ^ (60 * L + 60) := by
      rw [← pow_mul]
      congr 1
      ring
    rwa [e] at h
  have hk5 : (k : ℝ) ^ 5 < (2 : ℝ) ^ (5 * L + 5) := by
    have h := pow_lt_pow_left₀ hklt hkpos.le (show (5 : ℕ) ≠ 0 by norm_num)
    have e : ((2 : ℝ) ^ (L + 1)) ^ 5 = (2 : ℝ) ^ (5 * L + 5) := by
      rw [← pow_mul]
      congr 1
      ring
    rwa [e] at h
  have h200 : (200 : ℝ) ^ 20 < (2 : ℝ) ^ 160 := by
    calc (200 : ℝ) ^ 20 < ((2 : ℝ) ^ 8) ^ 20 :=
          pow_lt_pow_left₀ (by norm_num) (by norm_num)
            (show (20 : ℕ) ≠ 0 by norm_num)
      _ = (2 : ℝ) ^ 160 := by rw [← pow_mul]
  have hbound : (200 * U k * k ^ 3 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (68 * L) := by
    have hexp : (200 * U k * k ^ 3 : ℝ) ^ 20
        = 200 ^ 20 * (U k) ^ 20 * k ^ 60 := by ring
    rw [hexp]
    refine le_of_lt ?_
    calc 200 ^ 20 * (U k : ℝ) ^ 20 * k ^ 60
        ≤ 200 ^ 20 * k ^ 5 * k ^ 60 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hU20 (by positivity)
      _ < (2 : ℝ) ^ 160 * (2 : ℝ) ^ (5 * L + 5) * (2 : ℝ) ^ (60 * L + 60) := by
          apply mul_lt_mul'' _ hk60 (by positivity) (by positivity)
          exact mul_lt_mul'' h200 hk5 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (65 * L + 225) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
      _ ≤ (2 : ℝ) ^ (68 * L) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  exact absurd hraise (not_lt.mpr hbound)

/-- Dates `s ≤ 6k` are below tested-height entrances. -/
lemma sixk_lt {k j : ℕ} (hk : 2 ^ 128 ≤ k)
    (hj : 100 * Nat.log2 k < j) : 6 * k < 2 ^ (j - 1) := by
  set L := Nat.log2 k with hLdef
  have hklt : k < 2 ^ (L + 1) := lt_pow_log2_succ hk
  have h1 : 2 ^ (100 * L) ≤ 2 ^ (j - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 12 * 2 ^ L ≤ 2 ^ (100 * L) := by
    have ha : 2 ≤ 2 ^ L := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by
            have := log2_ge hk; omega)
    calc 12 * 2 ^ L ≤ 2 ^ 99 * 2 ^ L :=
          Nat.mul_le_mul_right _ (by
            calc (12 : ℕ) ≤ 2 ^ 4 := by norm_num
              _ ≤ 2 ^ 99 := Nat.pow_le_pow_right (by norm_num) (by norm_num))
      _ ≤ (2 ^ L) ^ 99 * 2 ^ L :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 99)
      _ = 2 ^ (100 * L) := by
          rw [← pow_succ, ← pow_mul]
          congr 1
          ring
  have h3 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
  omega


/-- **hrestart** (n-7f96237c69): for `k ≥ 2^128`, centre bound `hc`
and `k ≤ 8 * (M k)^3`, `|Cstar ∖ Gstar| ≤ 2^k / k` (in fact
`≤ 0.665 * 2^k / k` by the arithmetic below).  Definitions are the
assembly definitions reproduced above; `hP` remains open and
neither callback is discharged. -/
theorem hrestart_of_centre {c M : ℕ → ℕ}
    (hc : ∀ k ≥ 2 ^ 128, c k + rad k + M k / 2 ≤ 6 * k)
    (hM : ∀ k ≥ 2 ^ 128, k ≤ 8 * (M k) ^ 3) :
    ∀ k ≥ 2 ^ 128,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ 2 ^ k / k := by
  intro k hk
  classical
  set L := Nat.log2 k with hLdef
  have hL : 128 ≤ L := log2_ge hk
  have hkpos : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hUpos : (0 : ℝ) < U k := by
    have h := U_ge hk
    have : 0 < U k := by omega
    exact_mod_cast this
  -- Bad rows are covered by witness fibers.
  have hsubset : Cstar c k \ Gstar c M k ⊆
      (Finset.Ioc (100 * L) (U k)).biUnion (fun j =>
        (Finset.range (6 * k + 1)).biUnion (fun s =>
          (markedBand j).biUnion (fun y => fiber k s y))) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    obtain ⟨hnC, hnG⟩ := hn
    obtain ⟨j, s, y, hjthr, hjU, hs6k, hyge, hylt, hymark, hyeq,
      hyrec⟩ := bad_witness hk (hc k hk) (hM k hk) hnC hnG
    have hnC' := hnC
    unfold Cstar octave at hnC'
    rw [Finset.mem_filter, Finset.mem_Ico] at hnC'
    obtain ⟨⟨hnlo, hnhi⟩, -, -⟩ := hnC'
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Ioc.mpr ⟨hjthr, hjU⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨y, ?_, ?_⟩
    · unfold markedBand
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hyge, hylt⟩, hymark⟩
    · unfold fiber
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hnhi, ?_, hyeq, hyrec⟩
      have h1 : 3 * 2 ^ k ≤ 3 * n := by
        exact Nat.mul_le_mul_left 3 hnlo
      omega
  have hcardnat : (Cstar c k \ Gstar c M k).card ≤
      ∑ j ∈ Finset.Ioc (100 * L) (U k),
        ∑ s ∈ Finset.range (6 * k + 1),
          ∑ y ∈ markedBand j, (fiber k s y).card :=
    le_trans (Finset.card_le_card hsubset)
      (le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun j _ =>
          le_trans Finset.card_biUnion_le
            (Finset.sum_le_sum fun s _ => Finset.card_biUnion_le)))
  -- Per-height bound.
  have hperj : ∀ j ∈ Finset.Ioc (100 * L) (U k),
      (∑ s ∈ Finset.range (6 * k + 1),
        ∑ y ∈ markedBand j, ((fiber k s y).card : ℝ))
      ≤ (63 : ℝ) * 2 ^ k / (100 * (U k : ℝ) * k)
        + 7 * 2 ^ k / (200 * (U k : ℝ) * (k : ℝ) ^ 2) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    obtain ⟨hjthr, hjU⟩ := hj
    have hmarked := marked_band_card_le hk hjthr
    have hinner : ∀ s ∈ Finset.range (6 * k + 1),
        (∑ y ∈ markedBand j, ((fiber k s y).card : ℝ))
        ≤ ((markedBand j).card : ℝ) * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hterm : ∀ y ∈ markedBand j,
          ((fiber k s y).card : ℝ) ≤ 18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1 := by
        intro y hy
        unfold markedBand at hy
        rw [Finset.mem_filter, Finset.mem_Ico] at hy
        obtain ⟨⟨hyge, hylt⟩, -⟩ := hy
        have hsy : s < y := by
          have h6 := sixk_lt hk hjthr
          omega
        have hf : ((fiber k s y).card : ℝ)
            ≤ 3 * (s : ℝ) * 2 ^ k / 2 ^ j + 1 := by
          have hq := HrestartCharging.charging_fiber_card_le
            (k := k) (j := j) (s := s) (y := y)
            (by omega) hyge hylt hsy
          have hq' := (Rat.cast_le (K := ℝ)).mpr hq
          push_cast at hq'
          unfold fiber
          exact hq'
        refine le_trans hf ?_
        have hs6 : (s : ℝ) ≤ 6 * k := by
          have : s ≤ 6 * k := by omega
          exact_mod_cast this
        have hA : (0 : ℝ) ≤ 2 ^ k / 2 ^ j := by positivity
        have : 3 * (s : ℝ) * 2 ^ k / 2 ^ j
            ≤ 18 * (k : ℝ) * 2 ^ k / 2 ^ j := by
          rw [div_le_div_iff_of_pos_right (by positivity :
            (0 : ℝ) < 2 ^ j)]
          nlinarith [hs6, show (0 : ℝ) ≤ 2 ^ k by positivity]
        linarith
      calc (∑ y ∈ markedBand j, ((fiber k s y).card : ℝ))
          ≤ ∑ _y ∈ markedBand j, (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) :=
            Finset.sum_le_sum hterm
        _ = ((markedBand j).card : ℝ) * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsum : (∑ s ∈ Finset.range (6 * k + 1),
          ∑ y ∈ markedBand j, ((fiber k s y).card : ℝ))
        ≤ 7 * (k : ℝ) * (((markedBand j).card : ℝ)
            * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)) := by
      calc (∑ s ∈ Finset.range (6 * k + 1),
            ∑ y ∈ markedBand j, ((fiber k s y).card : ℝ))
          ≤ ∑ _s ∈ Finset.range (6 * k + 1),
              ((markedBand j).card : ℝ) * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) :=
            Finset.sum_le_sum hinner
        _ = ((6 * k + 1 : ℕ) : ℝ) * (((markedBand j).card : ℝ)
              * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 7 * (k : ℝ) * (((markedBand j).card : ℝ)
              * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : ((6 * k + 1 : ℕ) : ℝ) ≤ 7 * k := by
              push_cast
              linarith
            exact this
    refine le_trans hsum ?_
    have hfact : (0 : ℝ) ≤ 18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1 := by positivity
    have hstep : 7 * (k : ℝ) * (((markedBand j).card : ℝ)
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1))
        ≤ 7 * (k : ℝ) * ((2 ^ j / (200 * (U k : ℝ) * (k : ℝ) ^ 3))
            * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hmarked hfact
    refine le_trans hstep ?_
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hU0 : (U k : ℝ) ≠ 0 := ne_of_gt hUpos
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    have heq : 7 * (k : ℝ) * ((2 ^ j / (200 * (U k : ℝ) * (k : ℝ) ^ 3))
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1))
        = 63 * 2 ^ k / (100 * U k * k)
          + 7 * (2 : ℝ) ^ j / (200 * (U k : ℝ) * (k : ℝ) ^ 2) := by
      field_simp
      ring
    rw [heq]
    have h2jk : (2 : ℝ) ^ j ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num) (le_trans hjU (U_le k))
    have hterm2 : 7 * (2 : ℝ) ^ j / (200 * U k * k ^ 2)
        ≤ 7 * (2 : ℝ) ^ k / (200 * (U k : ℝ) * (k : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h2jk (by norm_num)
    linarith
  -- Sum over heights and finish.
  have htotal : ((Cstar c k \ Gstar c M k).card : ℝ)
      ≤ ∑ j ∈ Finset.Ioc (100 * L) (U k),
          ((63 : ℝ) * 2 ^ k / (100 * (U k : ℝ) * k)
            + 7 * 2 ^ k / (200 * (U k : ℝ) * (k : ℝ) ^ 2)) := by
    refine le_trans ?_ (Finset.sum_le_sum hperj)
    have hcast : ((Cstar c k \ Gstar c M k).card : ℝ) ≤
        ∑ j ∈ Finset.Ioc (100 * L) (U k),
          ∑ s ∈ Finset.range (6 * k + 1),
            ∑ y ∈ markedBand j, ((fiber k s y).card : ℝ) := by
      exact_mod_cast hcardnat
    exact hcast
  refine le_trans htotal ?_
  have hcardIoc : (Finset.Ioc (100 * L) (U k)).card ≤ U k := by
    rw [Nat.card_Ioc]
    omega
  have hconst : (0 : ℝ) ≤ 63 * 2 ^ k / (100 * U k * k)
      + 7 * (2 : ℝ) ^ k / (200 * (U k : ℝ) * (k : ℝ) ^ 2) := by positivity
  calc (∑ j ∈ Finset.Ioc (100 * L) (U k),
        ((63 : ℝ) * 2 ^ k / (100 * (U k : ℝ) * k)
          + 7 * 2 ^ k / (200 * (U k : ℝ) * (k : ℝ) ^ 2)))
      = ((Finset.Ioc (100 * L) (U k)).card : ℝ)
          * ((63 : ℝ) * 2 ^ k / (100 * (U k : ℝ) * k)
            + 7 * 2 ^ k / (200 * (U k : ℝ) * (k : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (U k : ℝ) * ((63 : ℝ) * 2 ^ k / (100 * (U k : ℝ) * k)
          + 7 * 2 ^ k / (200 * (U k : ℝ) * (k : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ hconst
        exact_mod_cast hcardIoc
    _ = (63 : ℝ) * 2 ^ k / (100 * k) + 7 * 2 ^ k / (200 * (k : ℝ) ^ 2) := by
        field_simp
    _ ≤ 2 ^ k / k := by
        have h2k : (0 : ℝ) < 2 ^ k := by positivity
        have hle : (2 : ℝ) ^ k ≤ k * 2 ^ k :=
          le_mul_of_one_le_left h2k.le hk1
        field_simp
        nlinarith [hle, h2k, hkpos]

end HrestartGlue

/-! ## hrestart identification with the merged module (deep audit)

`HrestartGlue` (n-65916759f8) reproduced the assembly definitions
verbatim in its own namespace.  Each pair is equal by `rfl`, exactly
as for the clock glue, so `HrestartGlue.hrestart_of_centre`
transports to the assembly `Cstar`/`Gstar` with no rewriting.  Its
two hypotheses at the shared witnesses `MinimalChainGlue.c/M`:
`k ≤ 8 * (M k)^3` is `MinimalChainGlue.le_eight_mul_M_cube` (every
`k`), and `hc : c k + rad k + M k / 2 ≤ 6 * k` is
`RestartCentreBound.hc_of_centre` fed the glue centre error and cube
upper bound (both already in the merged prefix).  Hence `hrestart`
is discharged at the shared witnesses with `Cr = 1`, threshold
`2^128` (hence at the consumer's `2^500000`).  Remaining chain
hypotheses: `hmerger` and `hP` only.  Conditional labelling: this
file is the stub check (Hart import stubbed); server landing of the
merged module + `HrestartGlue` is still pending, and neither
callback is discharged. -/

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

theorem octave_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.octave
      = HrestartGlue.octave := rfl

theorem U_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.U = HrestartGlue.U := rfl

theorem H_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.H = HrestartGlue.H := rfl

theorem rad_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.rad = HrestartGlue.rad := rfl

theorem FirstBelow_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.FirstBelow
      = HrestartGlue.FirstBelow := rfl

theorem ClockOK_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.ClockOK
      = HrestartGlue.ClockOK := rfl

theorem Cstar_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.Cstar
      = HrestartGlue.Cstar := rfl

theorem Gstar_eq_hrestart :
    CollatzConjecture.MinimalChainAssembly.Gstar
      = HrestartGlue.Gstar := rfl

/-- `hc` at the shared witnesses, in `HrestartGlue` form: centre
error (glue) + cube upper bound (glue) through the merged prefix's
`RestartCentreBound.hc_of_centre`.  The `rad`/`U` identification is
definitional, so no rewriting is needed. -/
theorem hc_witness : ∀ k ≥ 2 ^ 128,
    MinimalChainGlue.c k + HrestartGlue.rad k
      + MinimalChainGlue.M k / 2 ≤ 6 * k := by
  intro k hk
  have hk4096 : 4096 ≤ k :=
    le_trans (by norm_num) hk
  have hk2 : 2 ≤ k := le_trans (by norm_num) hk
  exact RestartCentreBound.hc_of_centre hk4096
    (MinimalChainGlue.centre_error_restart k)
    (MinimalChainGlue.M_cube_le_eight_mul hk2)

/-- **`hrestart` discharged at the shared witnesses**, constant 1,
from `HrestartGlue.hrestart_of_centre` (n-65916759f8) via the `rfl`
identifications above.  This is exactly the `hrestart` hypothesis
shape of `open_steps_of_merger_restart_P_exists` with `Cr = 1`
(threshold `2^128 ≤ 2^500000`). -/
theorem hrestart_witness :
    ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k
          \ Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ 1 * (2 : ℝ) ^ k / k := by
  intro k hk
  have hk128 : k ≥ 2 ^ 128 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hk
  have h := HrestartGlue.hrestart_of_centre
    (c := MinimalChainGlue.c) (M := MinimalChainGlue.M)
    hc_witness
    (fun k _ => MinimalChainGlue.le_eight_mul_M_cube k) k hk128
  rw [Cstar_eq_hrestart, Gstar_eq_hrestart, one_mul]
  exact h

/-- Consumer with `hrestart` also discharged: both open steps from
`hmerger` + existential `hP` alone, at the shared witnesses.
Conditional: `hmerger` (paper O1-O4, Lean transfer pending) and
existential `hP` (open, Collatz-strength) remain; neither callback
is discharged and Collatz is not proved. -/
theorem open_steps_of_merger_P_exists {Cm Cp : ℝ}
    (hmerger : ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : ∀ k ≥ 2 ^ 500000, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_merger_restart_P_exists hmerger hrestart_witness hP

end MinimalChainMerged


/-! ## hmerger consumer-shape audit (deep audit)

Exact shape consumed by `open_steps_of_merger_P_exists`
(n-f775cc92d6): `Cm : ℝ` chosen before `k`, no sign hypothesis,
`∀ k ≥ 2^500000, |Cstar (glue c) k| ≤ Cm * 2^k / √k`.
The assembly arithmetic (`sum_mOf_le_of_bounds`) uses it only
through `|Gstar| ≤ |Cstar|`: the merger term is
`2400 * |Gstar| * log₂ k`.  Hence:

* a `Gstar` bound suffices, and conversely a `Gstar` bound with
  constant `Cm` gives the `Cstar` bound with `Cm + 1`, using the
  discharged `hrestart_witness` (`|Cstar \ Gstar| ≤ 2^k / k ≤
  2^k / √k`).  So at the shared witnesses the two forms are
  equivalent modulo constant `+1` -- but only modulo `hrestart`;
  without it `Gstar` can be empty while `Cstar` is everything.
* the fixed threshold `2^500000` is not load-bearing for
  `hmerger`/`hP`: eventual forms (some `K₀`, all `k ≥ K₀`) for
  both suffice, by raising the consumer threshold to
  `max K₀ K₁ (2^500000)`.  The `2^500000` comes from
  clock/witnesses, not from merger.
* exponent: `√k = k^(1/2)` is stronger than the consumer needs.
  The merger term after division by `M k ≍ k^(1/3)` must reach
  `2^k / k^(3/4)` absorbing a `log k`; any
  `|Gstar| ≤ Cm * 2^k / k^α` with `α > 5/12` does this
  eventually, and `α = 5/12` does not (the `log k` survives).
  This is paper arithmetic (verify.py); the Lean variants below
  keep `α = 1/2`, the form the O1-O4 transfer targets
  (`E min(τ,K) ≤ Cm √K` via Markov), since weakening `α`
  does not simplify that transfer (trial constant dominates).

Conditional labelling: stub check (Hart import stubbed), not
server-landed; `hmerger` in every form and existential `hP`
remain open; neither callback discharged, Collatz not proved. -/

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- `Cstar` form implies `Gstar` form, same constant/threshold:
the consumer only ever uses `|Gstar| ≤ |Cstar|`. -/
theorem hmerger_gstar_of_cstar {Cm : ℝ}
    (hmerger : ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    ∀ k ≥ 2 ^ 500000,
      ((Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k := by
  intro k hk
  have h1 : ((Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
      ≤ ((Cstar MinimalChainGlue.c k).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Gstar_subset_Cstar _ _ k)
  linarith [hmerger k hk]

/-- `Gstar` form implies `Cstar` form with constant `Cm + 1`,
using discharged `hrestart_witness`.  No sign hypothesis on
`Cm` is needed.  This direction is exactly where `hrestart`
is load-bearing. -/
theorem hmerger_cstar_of_gstar {Cm : ℝ} {K : ℕ}
    (hK : 2 ^ 500000 ≤ K)
    (hmerger : ∀ k ≥ K,
      ((Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k) :
    ∀ k ≥ K,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ (Cm + 1) * (2 : ℝ) ^ k / Real.sqrt k := by
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by
    have : (1 : ℕ) ≤ k :=
      le_trans (Nat.one_le_pow 500000 2 (by norm_num)) (le_trans hK hk)
    exact_mod_cast this
  have hsplit : ((Cstar MinimalChainGlue.c k).card : ℝ)
      ≤ ((Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        + ((Cstar MinimalChainGlue.c k
            \ Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ) := by
    have hsub : Cstar MinimalChainGlue.c k
        ⊆ Gstar MinimalChainGlue.c MinimalChainGlue.M k
          ∪ (Cstar MinimalChainGlue.c k
            \ Gstar MinimalChainGlue.c MinimalChainGlue.M k) := by
      intro n hn
      by_cases hnG : n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k
      · exact Finset.mem_union_left _ hnG
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hn, hnG⟩)
    have h := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Gstar MinimalChainGlue.c MinimalChainGlue.M k)
      (Cstar MinimalChainGlue.c k
        \ Gstar MinimalChainGlue.c MinimalChainGlue.M k)
    have h3 : (Cstar MinimalChainGlue.c k).card
        ≤ (Gstar MinimalChainGlue.c MinimalChainGlue.M k).card
          + (Cstar MinimalChainGlue.c k
            \ Gstar MinimalChainGlue.c MinimalChainGlue.M k).card :=
      le_trans h h2
    exact_mod_cast h3
  have hdiff : ((Cstar MinimalChainGlue.c k
        \ Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
      ≤ (2 : ℝ) ^ k / Real.sqrt k := by
    have h := hrestart_witness k (le_trans hK hk)
    rw [one_mul] at h
    refine le_trans h ?_
    apply div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by positivity))
    calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = k := Real.sqrt_sq (by positivity)
  have hQ : (0 : ℝ) ≤ (2 : ℝ) ^ k / Real.sqrt k := by positivity
  calc ((Cstar MinimalChainGlue.c k).card : ℝ)
      ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k
        + (2 : ℝ) ^ k / Real.sqrt k :=
        le_trans hsplit (add_le_add (hmerger k hk) hdiff)
    _ = (Cm + 1) * (2 : ℝ) ^ k / Real.sqrt k := by ring

/-- Consumer from the `Gstar` form of `hmerger` alone
(+ existential `hP`): both open steps. -/
theorem open_steps_of_merger_gstar_P_exists {Cm Cp : ℝ}
    (hmerger : ∀ k ≥ 2 ^ 500000,
      ((Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : ∀ k ≥ 2 ^ 500000, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_merger_P_exists
    (hmerger_cstar_of_gstar le_rfl hmerger) hP

/-- Eventual forms suffice for both remaining inputs: some
thresholds `K₀ K₁` (unrelated to `2^500000`) for the `Gstar`
merger bound and existential `hP`.  The consumer threshold is
raised to `max K₀ K₁ (2^500000)`; clock/restart/witnesses are
already discharged above `2^500000`. -/
theorem open_steps_of_merger_gstar_P_eventual {Cm Cp : ℝ}
    (hmerger : ∃ K₀, ∀ k ≥ K₀,
      ((Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : ∃ K₁, ∀ k ≥ K₁, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  obtain ⟨K₀, hmerger⟩ := hmerger
  obtain ⟨K₁, hP⟩ := hP
  set K := max (max K₀ K₁) (2 ^ 500000) with hK
  have hK₀ : K₀ ≤ K :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hK₁ : K₁ ≤ K :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hKbig : 2 ^ 500000 ≤ K := le_max_right _ _
  -- pointwise Cstar bound above K, via Gstar + restart diff
  have hCstar : ∀ k ≥ K,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ (Cm + 1) * (2 : ℝ) ^ k / Real.sqrt k := by
    intro k hk
    exact hmerger_cstar_of_gstar hKbig
      (fun j hj => hmerger j (le_trans hK₀ hj)) k hk
  exact open_steps_of_minimal_chain_exists_hP
    (c := MinimalChainGlue.c) (M := MinimalChainGlue.M)
    (Cm := Cm + 1) (Cclock := 1) (Cr := 1) (Cp := Cp) (k0 := K)
    (fun k hk => (MinimalChainGlue.witnesses_eventually k
      (le_trans hKbig hk)).1)
    hCstar
    (fun k hk => hclock_witness k (le_trans hKbig hk))
    (fun k hk => hrestart_witness k (le_trans hKbig hk))
    (fun k hk => hP k (le_trans hK₁ hk))

end MinimalChainMerged


/-!
# Merger (P) finite reformulation, stages 1-7: state, drift, fairness,
# holding potential, Green/occupation, excursion duration, return drift,
# log drift, absorption trials, block epoch count, path counting,
# epoch Psi step over fixed blocks

First two Lean stages of the finite reformulation in findings
n-d0f8d6103e (merger estimate (P), Hart Appendix A, specialized to
the pair `n, 3n+2`; line-check n-0469aa9af1, ranking n-329d29f5d7:
restart, clock, merger last).  Stage 1 formalizes exactly:

* the higher-slope state `(m, b)` with `Y = 3^m * X + b`, the
  letter `q` of the higher arm determined by the lower letter `p`
  and the parity of `b`, the corrected update
  `b' = (3^q * b + q - 3^m' * p) / 2` (reflection
  `m = 0, p = 1, q = 0` maps to `m' = 1`, `b' = (1 - 3b) / 2`,
  swapping the arms), and the one-step arm invariant;
* the drift bounds for `L = |(b : ℝ)| / 3^m`: `p = 0` gives
  `L' ≤ L / 2 + 1 / 6` (sharper `+ 1 / 18` for `m ≥ 1`), `p = 1`
  gives `L' ≤ 3L / 2 + 1 / 2`, hence the fiber-average square-root
  drift `(√L'₀ + √L'₁) / 2 ≤ θ√L + 0.5577` with
  `θ = (1 + √3) / (2√2) = 0.96593…`;
* fairness of the lower-arm letters in finite form: shifting the
  start by `d * 2^i` shifts the `i`-th iterate by `d * 3^(J i n)`
  and preserves the odd count `J i`, so the `i`-th parity letter
  flips under `n ↦ n + 2^i` (the triangular fairness mechanism;
  the bijection/counting transfer is a later stage).

Adversarial checks (verify.py, run before posting): drift bounds
exact on a grid, shift formula exact, arm invariant exact;
absorption `m = b = 0` implies the arms are equal, but the
converse is false (balanced meeting is strictly stronger than
equal values: `n = 4` has equal arms `2, 2` at date 11 with state
`(m, b) = (1, -4)`, cycling thereafter).  The square-root drift
constant `0.5577` is not sharp (grid worst excess `0.354`).

Credits: matthewhart (Appendix A), anton (brief), mali (Hart-side
audit), ryansandford workers (n-0469aa9af1, n-d0f8d6103e).
Stage 2 adds: grade jump/holding classification, the holding
potential `holdPot m b = min (v₂ b) (sOf m) + 1` with
`sOf m = v₂(3^m - 1)` (formula: `1` for odd `m`, `2 + v₂ m` for
even `m ≥ 2`), its fiber-average drop of at least `1/2` while
holding at grade `m ≥ 1` (sharp, equality at `b = 0, 2^(sOf m),
2^(sOf m + 1)`), and finite telescoping/geometric Green bounds:
expected holding per entry at most `2 (sOf m + 1)`, entry weights
sum to at most `2`, occupation at most `4 (sOf m + 1)` once the
per-entry holding bound is supplied.
Stage 3 adds excursion duration: the holding-scale sum
`2 * ∑_{m<B} (sOf m + 1) ≤ 7B` (Legendre), finite-cap gambler's
ruin in counting form (hit count at cap `B` from `1` times `B`
at most `2^N`, via the position martingale sum over all step
sequences), and the assembly: per-grade occupation at most
`4 (sOf m + 1)` below `B` plus tail at most `K / B`, with
`√K ≤ B ≤ √K + 1`, gives total at most `29√K` (sufficient, not
sharp; the proof gives `17√K + 16`).  Stage 4 adds return drift: the weighted potential
`V = (31/32)^m * sqrt L`, its fiber-average drift
`<= 0.9972 V + 0.487 (31/32)^m` for `m >= 1`, the occupation
series `sum_{m<B} (31/32)^m (sOf m + 1) <= 125` (so weighted
occupation `<= 500`), finite telescoping, the grade-0 entry
jump/holding identities, and the return assembly
`V* <= sqrt(D/2) + 256` conditional on the entry bound and the
weighted occupation bound (path-counting connection).  Stage 5 adds log drift
(`2 log (1 + sqrt (D/2) + 256) <= log (1 + D) - 1/10` for
`D >= 2 * 10^6`, threshold sufficient not sharp; small-`D`
bound `<= 15`; two-point Jensen for `log (1 + ·)`), the
absorption trial (forced word of length at most `23`, sharp,
returning to grade `0` with strictly smaller `|intercept|` for
`|b| <= 2 * 10^6`; the skeleton prescription fails only at
`b = -1`, repaired by the word `[1, 0, 1]`), and block epoch
counting (geometric survival sum `<= 1/q`, small epochs
`<= D0 / q`, large-epoch log telescoping, total assembly).
Stage 6 connects the abstract weights to path counting over bit
fibers: paths are numbers `n < 2^N` read least-significant bit
first (`stateAfter`), fiber-average drift gives an expectation
bound over all paths (weighted potential average terminal value
at most `0.9972^N * V + 200`, via all-grade drift including grade
`0`), occupation is a sum of per-time path averages with a
reward-drift bound, and the trial word occupies at least a
`2^(-23)` fraction of length-23 paths (block survival input;
loose, even intercepts halve in one step).  The trial statement
is strengthened with letters `<= 1`.  Stage 7 proves the `Psi`
step inequality over fixed 150-letter blocks (not return epochs)
for `psiOf s = log (1 + V^2)` -- at grade `0` exactly the
skeleton `log (1 + D)` -- via Jensen plus the stage-6 average-`V`
bound, identifies the large/small indicators as functions of the
block-start state, and telescopes over blocks in expectation:
`(1/10) E[#large] + E[psi_J] <= psi_0 + 15 E[#small]`.  Constants
sufficient, not sharp (block 150 vs exact minimum 124, drop
`1/10` vs exact `0.236` at threshold, small `15` vs exact
`14.273`); average-only (greedy-word witness).  Remaining: a
small-block bound from the trial/absorption input (the absorbed
state is small at every block), occExpect reward instances for
stages 2-4, and assembly/transfer to `hmerger`.
Neither callback is discharged and Collatz is not proved; `hP`
remains the single open input of the minimal chain.
-/

namespace CollatzConjecture.MergerFinite

theorem div_mono_right {a b c : ℝ} (h : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc.le)

open CollatzConjecture.AffineCriterion

/-- Higher-arm letter from lower letter `p ∈ {0, 1}` and intercept
parity: `q = p` iff `b` is even. -/
def qOf (p : ℕ) (b : ℤ) : ℕ := if Even b then p else 1 - p

/-- Reflection case: grade `0`, lower arm odd, higher arm even.
The arms swap roles. -/
def refl (m p : ℕ) (b : ℤ) : Prop := m = 0 ∧ p = 1 ∧ qOf p b = 0

instance (m p : ℕ) (b : ℤ) : Decidable (refl m p b) := by
  unfold refl; infer_instance

/-- Next grade. -/
def gradeNext (m p : ℕ) (b : ℤ) : ℕ :=
  if refl m p b then 1 else m + qOf p b - p

/-- Next intercept, corrected update of n-0469aa9af1. -/
def interceptNext (m p : ℕ) (b : ℤ) : ℤ :=
  if refl m p b then (1 - 3 * b) / 2
  else ((3 : ℤ) ^ qOf p b * b + qOf p b -
    (3 : ℤ) ^ gradeNext m p b * p) / 2

/-- Normalized intercept size `L = |(b : ℝ)| / 3^m`. -/
noncomputable def Lval (m : ℕ) (b : ℤ) : ℝ := |(b : ℝ)| / (3 : ℝ) ^ m

theorem qOf_le_one {p : ℕ} (hp : p ≤ 1) (b : ℤ) : qOf p b ≤ 1 := by
  unfold qOf; split_ifs <;> omega

theorem two_mul_interceptNext {m p : ℕ} (hp : p ≤ 1) (b : ℤ) :
    2 * interceptNext m p b =
      if refl m p b then 1 - 3 * b
      else (3 : ℤ) ^ qOf p b * b + qOf p b -
        (3 : ℤ) ^ gradeNext m p b * p := by
  have hodd3 : ∀ k : ℕ, Odd ((3 : ℤ) ^ k) := fun k =>
    Odd.pow (by norm_num)
  unfold interceptNext
  split_ifs with hr
  · have hb : ¬ Even b := by
      obtain ⟨-, hp1, hq⟩ := hr
      unfold qOf at hq
      split_ifs at hq with he
      · omega
      · exact he
    obtain ⟨c, hc⟩ := Int.not_even_iff_odd.mp hb
    omega
  · rw [mul_comm]
    apply Int.ediv_mul_cancel
    -- numerator is even: case on p and parity of b
    interval_cases p
    · by_cases hb : Even b
      · have hq : qOf 0 b = 0 := by simp [qOf, hb]
        simp [hq]
        obtain ⟨c, hc⟩ := hb; omega
      · have hq : qOf 0 b = 1 := by simp [qOf, hb]
        simp [hq]
        obtain ⟨c, hc⟩ := Int.not_even_iff_odd.mp hb; omega
    · by_cases hb : Even b
      · have hq : qOf 1 b = 1 := by simp [qOf, hb]
        simp [hq]
        obtain ⟨c, hc⟩ := hb
        obtain ⟨d, hd⟩ := hodd3 (gradeNext m 1 b)
        omega
      · have hq : qOf 1 b = 0 := by simp [qOf, hb]
        have hm : 1 ≤ m := by
          by_contra h
          push Not at h
          interval_cases m
          exact hr ⟨rfl, rfl, hq⟩
        simp [hq]
        obtain ⟨c, hc⟩ := Int.not_even_iff_odd.mp hb
        obtain ⟨d, hd⟩ := hodd3 (gradeNext m 1 b)
        omega

/-- Drift bound, lower letter even. -/
theorem Lval_next_p0 (m : ℕ) (b : ℤ) :
    Lval (gradeNext m 0 b) (interceptNext m 0 b) ≤ Lval m b / 2 + 1 / 6 := by
  have h2 := two_mul_interceptNext (m := m) (p := 0) (by norm_num) b
  have hnr : ¬ refl m 0 b := by
    rintro ⟨-, h, -⟩; omega
  rw [ite_eq_right hnr] at h2
  have hP : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  unfold Lval
  by_cases hb : Even b
  · have hq : qOf 0 b = 0 := by simp [qOf, hb]
    have hg : gradeNext m 0 b = m := by simp [gradeNext, hnr, hq]
    rw [hg]
    have hb' : |(interceptNext m 0 b : ℝ)| = |(b : ℝ)| / 2 := by
      have : (2 : ℝ) * interceptNext m 0 b = b := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) h2
        simp [hq] at h; linarith
      rw [← this]; simp
    rw [hb']
    have : |(b : ℝ)| / 2 / (3 : ℝ) ^ m = (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 := by ring
    rw [this]; linarith
  · have hq : qOf 0 b = 1 := by simp [qOf, hb]
    have hg : gradeNext m 0 b = m + 1 := by simp [gradeNext, hnr, hq]
    rw [hg]
    have hb' : |(interceptNext m 0 b : ℝ)| ≤ (3 * |(b : ℝ)| + 1) / 2 := by
      have h : (2 : ℝ) * interceptNext m 0 b = 3 * b + 1 := by
        have hh := congrArg (fun z : ℤ => (z : ℝ)) h2
        simp [hq] at hh; linarith
      have := abs_le.mp (le_of_eq (abs_of_nonneg (by positivity : (0:ℝ) ≤ 2)))
      have hle : |(2 : ℝ) * interceptNext m 0 b| ≤ 3 * |(b : ℝ)| + 1 := by
        rw [h]
        calc |3 * (b : ℝ) + 1| ≤ |3 * (b : ℝ)| + |(1 : ℝ)| := abs_add_le _ _
          _ = 3 * |(b : ℝ)| + 1 := by simp [abs_mul]
      rw [abs_mul] at hle
      norm_num at hle ⊢; linarith
    calc |(interceptNext m 0 b : ℝ)| / (3 : ℝ) ^ (m + 1)
        ≤ ((3 * |(b : ℝ)| + 1) / 2) / (3 : ℝ) ^ (m + 1) :=
          div_mono_right hb' (by positivity)
      _ = (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 + 1 / (6 * (3 : ℝ) ^ m) := by
          field_simp; rw [pow_succ]; ring
      _ ≤ (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 + 1 / 6 := by
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have : 1 / (6 * (3 : ℝ) ^ m) ≤ 1 / 6 := by
            apply one_div_le_one_div_of_le (by norm_num)
            linarith
          linarith

/-- Sharper drift bound, lower letter even, grade at least 1. -/
theorem Lval_next_p0_of_pos {m : ℕ} (hm : 1 ≤ m) (b : ℤ) :
    Lval (gradeNext m 0 b) (interceptNext m 0 b) ≤ Lval m b / 2 + 1 / 18 := by
  have h2 := two_mul_interceptNext (m := m) (p := 0) (by norm_num) b
  have hnr : ¬ refl m 0 b := by rintro ⟨-, h, -⟩; omega
  rw [ite_eq_right hnr] at h2
  unfold Lval
  by_cases hb : Even b
  · have hq : qOf 0 b = 0 := by simp [qOf, hb]
    have hg : gradeNext m 0 b = m := by simp [gradeNext, hnr, hq]
    rw [hg]
    have hb' : |(interceptNext m 0 b : ℝ)| = |(b : ℝ)| / 2 := by
      have h : (2 : ℝ) * interceptNext m 0 b = b := by
        have hh := congrArg (fun z : ℤ => (z : ℝ)) h2
        simp [hq] at hh; linarith
      rw [← h]; simp
    rw [hb']
    have : |(b : ℝ)| / 2 / (3 : ℝ) ^ m = (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 := by ring
    rw [this]; linarith
  · have hq : qOf 0 b = 1 := by simp [qOf, hb]
    have hg : gradeNext m 0 b = m + 1 := by simp [gradeNext, hnr, hq]
    rw [hg]
    have hb' : |(interceptNext m 0 b : ℝ)| ≤ (3 * |(b : ℝ)| + 1) / 2 := by
      have h : (2 : ℝ) * interceptNext m 0 b = 3 * b + 1 := by
        have hh := congrArg (fun z : ℤ => (z : ℝ)) h2
        simp [hq] at hh; linarith
      have hle : |(2 : ℝ) * interceptNext m 0 b| ≤ 3 * |(b : ℝ)| + 1 := by
        rw [h]
        calc |3 * (b : ℝ) + 1| ≤ |3 * (b : ℝ)| + |(1 : ℝ)| := abs_add_le _ _
          _ = 3 * |(b : ℝ)| + 1 := by simp [abs_mul]
      rw [abs_mul] at hle
      norm_num at hle ⊢; linarith
    calc |(interceptNext m 0 b : ℝ)| / (3 : ℝ) ^ (m + 1)
        ≤ ((3 * |(b : ℝ)| + 1) / 2) / (3 : ℝ) ^ (m + 1) :=
          div_mono_right hb' (by positivity)
      _ = (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 + 1 / (6 * (3 : ℝ) ^ m) := by
          field_simp; ring
      _ ≤ (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 + 1 / 18 := by
          have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ m := by
            calc (3 : ℝ) = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
          have : 1 / (6 * (3 : ℝ) ^ m) ≤ 1 / 18 := by
            apply one_div_le_one_div_of_le (by norm_num)
            linarith
          linarith

/-- Drift bound, lower letter odd. -/
theorem Lval_next_p1 (m : ℕ) (b : ℤ) :
    Lval (gradeNext m 1 b) (interceptNext m 1 b) ≤ 3 * Lval m b / 2 + 1 / 2 := by
  have h2 := two_mul_interceptNext (m := m) (p := 1) (by norm_num) b
  unfold Lval
  by_cases hb : Even b
  · have hq : qOf 1 b = 1 := by simp [qOf, hb]
    have hnr : ¬ refl m 1 b := by
      rintro ⟨-, -, h⟩; rw [hq] at h; omega
    rw [ite_eq_right hnr] at h2
    have hg : gradeNext m 1 b = m := by simp [gradeNext, hnr, hq]
    rw [hg]
    have hb' : |(interceptNext m 1 b : ℝ)| ≤
        (3 * |(b : ℝ)| + ((3 : ℝ) ^ m - 1)) / 2 := by
      have h : (2 : ℝ) * interceptNext m 1 b = 3 * b + 1 - (3 : ℝ) ^ m := by
        have hh := congrArg (fun z : ℤ => (z : ℝ)) h2
        simp [hq, hg] at hh; linarith
      have hle : |(2 : ℝ) * interceptNext m 1 b| ≤
          3 * |(b : ℝ)| + ((3 : ℝ) ^ m - 1) := by
        rw [h]
        have h1 : |(1 : ℝ) - (3 : ℝ) ^ m| = (3 : ℝ) ^ m - 1 := by
          rw [abs_of_nonpos]
          · ring
          · have : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            linarith
        calc |3 * (b : ℝ) + 1 - (3 : ℝ) ^ m|
            = |3 * (b : ℝ) + (1 - (3 : ℝ) ^ m)| := by ring_nf
          _ ≤ |3 * (b : ℝ)| + |1 - (3 : ℝ) ^ m| := abs_add_le _ _
          _ = 3 * |(b : ℝ)| + ((3 : ℝ) ^ m - 1) := by simp [abs_mul, h1]
      rw [abs_mul] at hle
      norm_num at hle ⊢; linarith
    calc |(interceptNext m 1 b : ℝ)| / (3 : ℝ) ^ m
        ≤ ((3 * |(b : ℝ)| + ((3 : ℝ) ^ m - 1)) / 2) / (3 : ℝ) ^ m :=
          div_mono_right hb' (by positivity)
      _ = 3 * (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 + (1 - 1 / (3 : ℝ) ^ m) / 2 := by
          field_simp
      _ ≤ 3 * (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 + 1 / 2 := by
          have : (0 : ℝ) < 1 / (3 : ℝ) ^ m := by positivity
          linarith
  · have hq : qOf 1 b = 0 := by simp [qOf, hb]
    by_cases hm : m = 0
    · subst hm
      have hr : refl 0 1 b := ⟨rfl, rfl, hq⟩
      rw [ite_eq_left hr] at h2
      have hg : gradeNext 0 1 b = 1 := by simp [gradeNext, hr]
      rw [hg]
      have hb' : |(interceptNext 0 1 b : ℝ)| ≤ (3 * |(b : ℝ)| + 1) / 2 := by
        have h : (2 : ℝ) * interceptNext 0 1 b = 1 - 3 * b := by
          have hh := congrArg (fun z : ℤ => (z : ℝ)) h2
          push_cast at hh; linarith
        have hle : |(2 : ℝ) * interceptNext 0 1 b| ≤ 3 * |(b : ℝ)| + 1 := by
          rw [h]
          calc |(1 : ℝ) - 3 * b| ≤ |(1 : ℝ)| + |3 * (b : ℝ)| := abs_sub _ _
            _ = 3 * |(b : ℝ)| + 1 := by simp [abs_mul]; ring
        rw [abs_mul] at hle
        norm_num at hle ⊢; linarith
      have hL : |(b : ℝ)| / (3 : ℝ) ^ 0 = |(b : ℝ)| := by simp
      rw [hL]
      calc |(interceptNext 0 1 b : ℝ)| / (3 : ℝ) ^ 1
          ≤ ((3 * |(b : ℝ)| + 1) / 2) / (3 : ℝ) ^ 1 :=
            div_mono_right hb' (by positivity)
        _ ≤ 3 * |(b : ℝ)| / 2 + 1 / 2 := by
            have : (0 : ℝ) ≤ |(b : ℝ)| := abs_nonneg _
            linarith
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hnr : ¬ refl m 1 b := by
        rintro ⟨h, -, -⟩; exact hm h
      rw [ite_eq_right hnr] at h2
      have hg : gradeNext m 1 b = m - 1 := by simp [gradeNext, hnr, hq]
      rw [hg]
      have hb' : |(interceptNext m 1 b : ℝ)| ≤
          (|(b : ℝ)| + (3 : ℝ) ^ (m - 1)) / 2 := by
        have h : (2 : ℝ) * interceptNext m 1 b = b - (3 : ℝ) ^ (m - 1) := by
          have hh := congrArg (fun z : ℤ => (z : ℝ)) h2
          simp [hq, hg] at hh; linarith
        have hle : |(2 : ℝ) * interceptNext m 1 b| ≤
            |(b : ℝ)| + (3 : ℝ) ^ (m - 1) := by
          rw [h]
          calc |(b : ℝ) - (3 : ℝ) ^ (m - 1)|
              ≤ |(b : ℝ)| + |(3 : ℝ) ^ (m - 1)| := abs_sub _ _
            _ = |(b : ℝ)| + (3 : ℝ) ^ (m - 1) := by
                congr 1
                exact abs_of_nonneg (by positivity)
        rw [abs_mul] at hle
        norm_num at hle ⊢; linarith
      have hpow : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1]
        rw [pow_succ]; ring
      calc |(interceptNext m 1 b : ℝ)| / (3 : ℝ) ^ (m - 1)
          ≤ ((|(b : ℝ)| + (3 : ℝ) ^ (m - 1)) / 2) / (3 : ℝ) ^ (m - 1) :=
            div_mono_right hb' (by positivity)
        _ = 3 * (|(b : ℝ)| / (3 : ℝ) ^ m) / 2 + 1 / 2 := by
            rw [hpow]; field_simp

/-- Square root is subadditive on nonnegative reals. -/
theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    have h3 : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
    nlinarith

/-- Fiber-average square-root drift. -/
theorem sqrt_drift (m : ℕ) (b : ℤ) :
    (Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b)) +
      Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))) / 2
      ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) * Real.sqrt (Lval m b)
        + 0.5577 := by
  have hL : 0 ≤ Lval m b := by
    unfold Lval; positivity
  have h0 := Lval_next_p0 m b
  have h1 := Lval_next_p1 m b
  have hs0 : Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b))
      ≤ Real.sqrt (Lval m b) / Real.sqrt 2 + Real.sqrt (1 / 6) := by
    calc Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b))
        ≤ Real.sqrt (Lval m b / 2 + 1 / 6) := Real.sqrt_le_sqrt h0
      _ ≤ Real.sqrt (Lval m b / 2) + Real.sqrt (1 / 6) :=
          sqrt_add_le' (by positivity) (by norm_num)
      _ = Real.sqrt (Lval m b) / Real.sqrt 2 + Real.sqrt (1 / 6) := by
          rw [Real.sqrt_div hL]
  have hs1 : Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))
      ≤ Real.sqrt (3 / 2) * Real.sqrt (Lval m b) + Real.sqrt (1 / 2) := by
    calc Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))
        ≤ Real.sqrt (3 * Lval m b / 2 + 1 / 2) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (3 * Lval m b / 2) + Real.sqrt (1 / 2) :=
          sqrt_add_le' (by positivity) (by norm_num)
      _ = Real.sqrt (3 / 2) * Real.sqrt (Lval m b) + Real.sqrt (1 / 2) := by
          have : 3 * Lval m b / 2 = (3 / 2) * Lval m b := by ring
          rw [this, Real.sqrt_mul (by norm_num)]
  have htheta : (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
      = (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  have hconst : (Real.sqrt (1 / 6) + Real.sqrt (1 / 2)) / 2 ≤ 0.5577 := by
    have ha : Real.sqrt (1 / 6 : ℝ) ≤ 0.40825 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hb : Real.sqrt (1 / 2 : ℝ) ≤ 0.70711 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    linarith
  have hsqrt2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [htheta]
  have hcoef : (Real.sqrt (Lval m b) / Real.sqrt 2 +
        Real.sqrt (3 / 2) * Real.sqrt (Lval m b)) / 2
      = (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 * Real.sqrt (Lval m b) := by
    field_simp
  linarith [hs0, hs1, hconst, hcoef.le]

/-! ## Arm invariant -/

/-- `y = 3^m * x + b`: `y` is the higher-slope arm. -/
def Inv (m : ℕ) (b x y : ℤ) : Prop := y = (3 : ℤ) ^ m * x + b

theorem inv_initial (n : ℕ) : Inv 1 2 n (3 * n + 2) := by
  unfold Inv; push_cast; ring

theorem eq_of_inv_absorbed {x y : ℤ} (h : Inv 0 0 x y) : x = y := by
  unfold Inv at h; simpa using h.symm

/-- One-step invariant: arms evolve by `T`, state by the corrected
update, swapping arm roles exactly in the reflection case.  The
letter `p` is the parity of the lower arm `x`. -/
theorem inv_step {m : ℕ} {b x y : ℤ} (h : Inv m b x y) :
    let p := (x % 2).toNat
    (refl m p b → Inv (gradeNext m p b) (interceptNext m p b) (T y) (T x)) ∧
    (¬ refl m p b → Inv (gradeNext m p b) (interceptNext m p b) (T x) (T y)) := by
  intro p
  have hp : p ≤ 1 := by
    unfold p
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h' | h' <;> simp [h']
  have hpx : (x % 2 : ℤ) = p := by
    unfold p
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h' | h' <;> simp [h']
  have hq : (y % 2 : ℤ) = qOf p b := by
    have h3mod : (3 : ℤ) ^ m % 2 = 1 := by
      have hodd : Odd ((3 : ℤ) ^ m) := Odd.pow (by norm_num)
      obtain ⟨c, hc⟩ := hodd; omega
    have hymod : y % 2 = (x + b) % 2 := by
      unfold Inv at h
      rw [h, Int.add_emod, Int.mul_emod, h3mod]
      simp [Int.add_emod]
    by_cases hb : Even b
    · have hq' : qOf p b = p := by simp [qOf, hb]
      obtain ⟨c, hc⟩ := hb
      rw [hq', ← hpx, hymod]
      omega
    · have hq' : qOf p b = 1 - p := by simp [qOf, hb]
      obtain ⟨c, hc⟩ := Int.not_even_iff_odd.mp hb
      rw [hq', hymod]
      omega
  have hTx : 2 * T x = if p = 1 then 3 * x + 1 else x := by
    by_cases hp1 : p = 1
    · rw [ite_eq_left hp1, T_of_odd (by omega : x % 2 = 1)]; omega
    · have hp0 : p = 0 := by omega
      rw [ite_eq_right hp1, T_of_even (by omega : x % 2 = 0)]; omega
  have hTy : 2 * T y = if qOf p b = 1 then 3 * y + 1 else y := by
    by_cases hq1 : qOf p b = 1
    · rw [ite_eq_left hq1, T_of_odd (by omega : y % 2 = 1)]; omega
    · have hq0 : qOf p b = 0 := by
        have := qOf_le_one hp b; omega
      rw [ite_eq_right hq1, T_of_even (by omega : y % 2 = 0)]; omega
  have h2 := two_mul_interceptNext (m := m) (p := p) hp b
  constructor
  · intro hr
    have hr' := hr
    obtain ⟨hm, hp1, hq0⟩ := hr
    subst hm
    have hg : gradeNext 0 p b = 1 := by simp [gradeNext, hr']
    rw [ite_eq_left hr'] at h2
    unfold Inv
    rw [hg]
    have : 2 * T x = 3 * (2 * T y) + 2 * interceptNext 0 p b := by
      simp [hTx, hTy, hq0]
      unfold Inv at h
      simp at h
      omega
    linarith [this]
  · intro hr
    rw [ite_eq_right hr] at h2
    unfold Inv
    -- case on p, q
    interval_cases p
    · by_cases hb : Even b
      · have hq0 : qOf 0 b = 0 := by simp [qOf, hb]
        have hg : gradeNext m 0 b = m := by simp [gradeNext, hr, hq0]
        rw [hg]
        have : 2 * T y = (3 : ℤ) ^ m * (2 * T x) + 2 * interceptNext m 0 b := by
          simp [hTx, hTy, hq0]
          unfold Inv at h
          simp [hq0] at h2
          nlinarith [h, h2]
        linarith [this]
      · have hq1 : qOf 0 b = 1 := by simp [qOf, hb]
        have hg : gradeNext m 0 b = m + 1 := by simp [gradeNext, hr, hq1]
        rw [hg]
        have : 2 * T y = (3 : ℤ) ^ (m + 1) * (2 * T x) +
            2 * interceptNext m 0 b := by
          simp [hTx, hTy, hq1]
          unfold Inv at h
          simp [hq1] at h2
          rw [pow_succ] at *
          nlinarith [h, h2]
        linarith [this]
    · by_cases hb : Even b
      · have hq1 : qOf 1 b = 1 := by simp [qOf, hb]
        have hg : gradeNext m 1 b = m := by simp [gradeNext, hr, hq1]
        rw [hg]
        have : 2 * T y = (3 : ℤ) ^ m * (2 * T x) + 2 * interceptNext m 1 b := by
          simp [hTx, hTy, hq1]
          unfold Inv at h
          simp [hq1, hg] at h2
          nlinarith [h, h2]
        linarith [this]
      · have hq0 : qOf 1 b = 0 := by simp [qOf, hb]
        have hm : 1 ≤ m := by
          by_contra hcon
          push Not at hcon
          interval_cases m
          exact hr ⟨rfl, rfl, hq0⟩
        have hg : gradeNext m 1 b = m - 1 := by simp [gradeNext, hr, hq0]
        rw [hg]
        have hpow : (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm]
          rw [pow_succ]; ring
        have : 2 * T y = (3 : ℤ) ^ (m - 1) * (2 * T x) +
            2 * interceptNext m 1 b := by
          simp [hTx, hTy, hq0]
          unfold Inv at h
          simp [hq0, hg] at h2
          have hpx := congrArg (fun z : ℤ => z * x) hpow
          nlinarith [h, h2, hpx]
        linarith [this]

/-! ## Fairness: shift formula and letter flip -/

/-- Odd-departure count. -/
def J (t x : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => Odd (shortcutStep^[s] x))).card

theorem J_succ (t x : ℕ) :
    J (t + 1) x = x % 2 + J t (shortcutStep x) := by
  unfold J
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  have hterm : ∀ s : ℕ,
      (if Odd (shortcutStep^[s + 1] x) then 1 else 0)
        = if Odd (shortcutStep^[s] (shortcutStep x)) then 1 else 0 := by
    intro s
    rw [Function.iterate_succ_apply]
  rw [Finset.sum_congr rfl (fun s _ => hterm s)]
  by_cases hx : Odd x
  · have h1 : (if Odd (shortcutStep^[0] x) then 1 else 0) = 1 := by
      simp [hx]
    rw [h1, Nat.odd_iff.mp hx, add_comm]
  · have h0 : (if Odd (shortcutStep^[0] x) then 1 else 0) = 0 := by
      simp [hx]
    have hx0 : x % 2 = 0 := by
      rcases Nat.even_or_odd x with he | ho
      · exact Nat.even_iff.mp he
      · exact absurd ho hx
    rw [h0, hx0, add_zero, zero_add]

/-- Shift formula: adding `d * 2^i` to the start adds
`d * 3^(J i n)` to the `i`-th iterate and preserves `J i`. -/
theorem shift_formula : ∀ (i d n : ℕ),
    shortcutStep^[i] (n + d * 2 ^ i) = shortcutStep^[i] n + d * 3 ^ J i n ∧
    J i (n + d * 2 ^ i) = J i n := by
  intro i
  induction i with
  | zero => intro d n; simp [J]
  | succ i ih =>
    intro d n
    have hstep : shortcutStep (n + d * 2 ^ (i + 1))
        = shortcutStep n + (if Even n then d else 3 * d) * 2 ^ i ∧
        (n + d * 2 ^ (i + 1)) % 2 = n % 2 := by
      rcases Nat.even_or_odd n with he | ho
      · have he' := he
        obtain ⟨a, ha⟩ := he
        constructor
        · have h1 : shortcutStep (n + d * 2 ^ (i + 1))
              = (n + d * 2 ^ (i + 1)) / 2 := by
            simp only [MinimalChainThreshEq.shortcutStep_eq]
            rw [ite_eq_left]
            exact ⟨a + d * 2 ^ i, by rw [ha]; ring⟩
          have h2 : shortcutStep n = n / 2 := by
            simp only [MinimalChainThreshEq.shortcutStep_eq]; rw [ite_eq_left he']
          rw [h1, h2, ite_eq_left he', ha]
          have : (a + a + d * 2 ^ (i + 1)) / 2 = a + d * 2 ^ i := by
            have e : a + a + d * 2 ^ (i + 1) = 2 * (a + d * 2 ^ i) := by
              rw [pow_succ]; ring
            rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
          rw [this]; omega
        · have hmod : d * 2 ^ (i + 1) % 2 = 0 := by
            have hev : Even (d * 2 ^ (i + 1)) :=
              ⟨d * 2 ^ i, by rw [pow_succ]; ring⟩
            exact Nat.even_iff.mp hev
          omega
      · have ho' := ho
        obtain ⟨a, ha⟩ := ho
        constructor
        · have hne : ¬ Even (n + d * 2 ^ (i + 1)) := by
            rw [ha]
            intro hev
            obtain ⟨c, hc⟩ := hev
            have hQ : d * 2 ^ (i + 1) = 2 * (d * 2 ^ i) := by
              rw [pow_succ]; ring
            omega
          have h1 : shortcutStep (n + d * 2 ^ (i + 1))
              = (3 * (n + d * 2 ^ (i + 1)) + 1) / 2 := by
            simp only [MinimalChainThreshEq.shortcutStep_eq]; rw [ite_eq_right hne]
          have h2 : shortcutStep n = (3 * n + 1) / 2 := by
            simp only [MinimalChainThreshEq.shortcutStep_eq]
            rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho')]
          rw [h1, h2, ite_eq_right (Nat.not_even_iff_odd.mpr ho'), ha]
          rw [pow_succ]
          have e1 : (3 * (2 * a + 1 + d * (2 ^ i * 2)) + 1) / 2
              = 3 * a + 2 + 3 * d * 2 ^ i := by
            have e : 3 * (2 * a + 1 + d * (2 ^ i * 2)) + 1
                = 2 * (3 * a + 2 + 3 * d * 2 ^ i) := by ring
            rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
          have e2 : (3 * (2 * a + 1) + 1) / 2 = 3 * a + 2 := by omega
          rw [e1, e2]
        · have hmod : d * 2 ^ (i + 1) % 2 = 0 := by
            have hev : Even (d * 2 ^ (i + 1)) :=
              ⟨d * 2 ^ i, by rw [pow_succ]; ring⟩
            exact Nat.even_iff.mp hev
          omega
    obtain ⟨hstep1, hstep2⟩ := hstep
    set d' := if Even n then d else 3 * d with hd'
    have hih := ih d' (shortcutStep n)
    constructor
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        hstep1, hih.1, J_succ]
      by_cases he : Even n
      · have hd'eq : d' = d := by simp [hd', he]
        have hx : n % 2 = 0 := Nat.even_iff.mp he
        rw [hd'eq, hx]
        simp
      · have ho : Odd n := Nat.not_even_iff_odd.mp he
        have hd'eq : d' = 3 * d := by simp [hd', he]
        have hx : n % 2 = 1 := Nat.odd_iff.mp ho
        rw [hd'eq, hx]
        have hpow : (3 : ℕ) ^ (1 + J i (shortcutStep n))
            = 3 * 3 ^ J i (shortcutStep n) := by
          rw [pow_add]; norm_num
        rw [hpow]; ring
    · rw [J_succ, J_succ, hstep1, hih.2, hstep2]

/-- The `i`-th parity letter flips under `n ↦ n + 2^i`. -/
theorem letter_flip (i n : ℕ) :
    (shortcutStep^[i] (n + 2 ^ i)) % 2 ≠ (shortcutStep^[i] n) % 2 := by
  have h := (shift_formula i 1 n).1
  simp at h
  rw [h]
  have hodd : Odd (3 ^ J i n) := Odd.pow (by norm_num)
  obtain ⟨c, hc⟩ := hodd
  omega


/-! ## Holding and Green (stage 2)

Grade jumps exactly when the intercept is odd; while the intercept
is even the grade holds.  For grade `m ≥ 1`, with
`sOf m = v₂(3^m - 1)`, the holding potential
`holdPot m b = 1 + #{v < sOf m : 2^(v+1) ∣ b}`
(which equals `min (v₂ b) (sOf m) + 1`, with `b = 0` giving
`sOf m + 1`) drops by at least `1/2` in fiber average over the two
letters: `holdPot` after `p = 0` plus after `p = 1` plus `1` is at
most twice `holdPot` before.  The drop is sharp: equality holds
for `b = 0`, `b = 2^(sOf m)`, and `b = 2^(sOf m + 1)` (verify.py).
Grade `0` is excluded: `sOf 0` degenerates and holding at grade 0
is the epoch holding phase, handled separately later.

The Green/occupation bounds are proved in finite telescoping /
geometric form: a potential dropping by at least half the holding
indicator bounds total expected holding by twice the initial
potential, and entry weights with initial weight `≤ 1/m` decaying
by `1 - 1/(2m)` per entry (the finite-cap gambler's-ruin inputs of
n-d0f8d6103e) sum to at most `2`, so occupation per grade is at
most `4 (sOf m + 1)` once the per-entry holding bound is supplied.
Connecting these weights to path counting over bit fibers is the
assembly stage; nothing here claims that connection yet. -/

/-- `sOf m = v₂(3^m - 1)`, the holding scale at grade `m`. -/
noncomputable def sOf (m : ℕ) : ℕ := multiplicity 2 (3 ^ m - 1)

/-- Holding potential at grade `m`: `min (v₂ b) (sOf m) + 1`,
written as a finite count so `b = 0` needs no convention. -/
noncomputable def holdPot (m : ℕ) (b : ℤ) : ℕ :=
  1 + ((Finset.range (sOf m)).filter
    (fun v => (2 : ℤ) ^ (v + 1) ∣ b)).card

theorem gradeNext_of_even {m p : ℕ} (hp : p ≤ 1) {b : ℤ}
    (hb : Even b) : gradeNext m p b = m := by
  have hq : qOf p b = p := by simp [qOf, hb]
  have hnr : ¬ refl m p b := by
    rintro ⟨-, hp1, hq0⟩
    rw [hq] at hq0
    omega
  simp [gradeNext, hnr, hq]

theorem gradeNext_of_odd_p0 {m : ℕ} {b : ℤ} (hb : ¬ Even b) :
    gradeNext m 0 b = m + 1 := by
  have hq : qOf 0 b = 1 := by simp [qOf, hb]
  have hnr : ¬ refl m 0 b := by rintro ⟨-, h, -⟩; omega
  simp [gradeNext, hnr, hq]

theorem gradeNext_of_odd_p1 {m : ℕ} (hm : 1 ≤ m) {b : ℤ}
    (hb : ¬ Even b) : gradeNext m 1 b = m - 1 := by
  have hq : qOf 1 b = 0 := by simp [qOf, hb]
  have hnr : ¬ refl m 1 b := by
    rintro ⟨h, -, -⟩; omega
  simp [gradeNext, hnr, hq]

theorem holdPot_le (m : ℕ) (b : ℤ) : holdPot m b ≤ sOf m + 1 := by
  unfold holdPot
  have := Finset.card_filter_le (Finset.range (sOf m))
    (fun v => (2 : ℤ) ^ (v + 1) ∣ b)
  simp at this ⊢
  omega

/-- Characterize `multiplicity 2 n` by exact divisibility. -/
theorem multiplicity_two_eq_of {n r : ℕ} (hn : 0 < n)
    (h1 : 2 ^ r ∣ n) (h2 : ¬ 2 ^ (r + 1) ∣ n) :
    multiplicity 2 n = r :=
  (Nat.finiteMultiplicity_iff.2 ⟨by norm_num, hn⟩).multiplicity_eq_iff.2
    ⟨h1, h2⟩

theorem two_pow_sOf_dvd {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℤ) ^ sOf m ∣ (3 : ℤ) ^ m - 1 := by
  have h := pow_multiplicity_dvd 2 (3 ^ m - 1)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have h3 : (1 : ℕ) ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
  have hc' : ((3 ^ m - 1 : ℕ) : ℤ) = (3 : ℤ) ^ m - 1 := by
    rw [Nat.cast_sub h3]
    push_cast
    ring
  have := congrArg (fun n : ℕ => (n : ℤ)) hc
  rw [hc'] at this
  push_cast at this
  unfold sOf
  exact this

theorem not_two_pow_succ_sOf_dvd {m : ℕ} (hm : 1 ≤ m) :
    ¬ (2 : ℤ) ^ (sOf m + 1) ∣ (3 : ℤ) ^ m - 1 := by
  intro h
  obtain ⟨c, hc⟩ := h
  have h3 : (1 : ℕ) ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
  have hpos : 0 < 3 ^ m - 1 := by
    have : 3 ≤ 3 ^ m := by
      calc (3 : ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hfin := (Nat.finiteMultiplicity_iff (a := 2)
    (b := 3 ^ m - 1)).2 ⟨by norm_num, hpos⟩
  have hlt : multiplicity 2 (3 ^ m - 1) < sOf m + 1 := by
    unfold sOf; omega
  rw [hfin.multiplicity_lt_iff_not_dvd] at hlt
  apply hlt
  have hc' : ((3 ^ m - 1 : ℕ) : ℤ) = (3 : ℤ) ^ m - 1 := by
    rw [Nat.cast_sub h3]
    push_cast
    ring
  have h' : ((2 ^ (sOf m + 1) : ℕ) : ℤ) ∣ ((3 ^ m - 1 : ℕ) : ℤ) := by
    rw [hc']
    push_cast
    exact ⟨c, hc⟩
  exact Int.natCast_dvd_natCast.mp h'

theorem sOf_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ sOf m := by
  by_contra h
  push Not at h
  interval_cases hs : sOf m
  · have hnot := not_two_pow_succ_sOf_dvd hm
    rw [hs] at hnot
    apply hnot
    have hodd : Odd ((3 : ℤ) ^ m) := Odd.pow (by norm_num)
    obtain ⟨c, hc⟩ := hodd
    exact ⟨c, by norm_num; linarith⟩

theorem three_pow_odd_mod_eight {u : ℕ} (hu : Odd u) :
    3 ^ u % 8 = 3 := by
  obtain ⟨k, hk⟩ := hu
  have h9 : (9 : ℕ) ^ k % 8 = 1 := by
    have : (9 : ℕ) ≡ 1 [MOD 8] := by decide
    have := Nat.ModEq.pow k this
    simpa [Nat.ModEq] using this
  have heq : (3 : ℕ) ^ u = 3 * 9 ^ k := by
    rw [hk, pow_add, pow_mul]
    norm_num
    ring
  rw [heq, Nat.mul_mod, h9]

theorem sOf_odd {m : ℕ} (hm : Odd m) : sOf m = 1 := by
  unfold sOf
  apply multiplicity_two_eq_of
  · have : 3 ≤ 3 ^ m := by
      have hm1 : 1 ≤ m := hm.pos
      calc (3 : ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  · rw [pow_one]
    obtain ⟨k, hk⟩ := Odd.pow (show Odd (3 : ℕ) by norm_num) (n := m)
    exact ⟨k, by omega⟩
  · have h8 := three_pow_odd_mod_eight hm
    intro h
    obtain ⟨c, hc⟩ := h
    norm_num at hc
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (3 : ℕ) ^ m = 8 * q + 3 :=
      ⟨(3 : ℕ) ^ m / 8, by
        have hdm := Nat.div_add_mod ((3 : ℕ) ^ m) 8
        omega⟩
    omega

/-- Doubling formula for `sOf` along `2^t * u`, `u` odd. -/
theorem multiplicity_two_three_pow_sub_one (u : ℕ) (hu : Odd u) :
    ∀ t : ℕ, multiplicity 2 (3 ^ (2 ^ t * u) - 1) =
      if t = 0 then 1 else t + 2 := by
  intro t
  induction t with
  | zero => simpa [sOf] using sOf_odd hu
  | succ t ih =>
    have hz : (1 : ℕ) ≤ 3 ^ (2 ^ t * u) :=
      Nat.one_le_pow _ 3 (by norm_num)
    have hfact : 3 ^ (2 ^ (t + 1) * u) - 1 =
        (3 ^ (2 ^ t * u) - 1) * (3 ^ (2 ^ t * u) + 1) := by
      have hexp : 2 ^ (t + 1) * u = 2 * (2 ^ t * u) := by
        rw [pow_succ]; ring
      rw [hexp, pow_mul']
      obtain ⟨w, hw⟩ : ∃ w, 3 ^ (2 ^ t * u) = w + 1 :=
        ⟨3 ^ (2 ^ t * u) - 1, (Nat.sub_add_cancel hz).symm⟩
      rw [hw, pow_two]
      simp only [Nat.add_sub_cancel]
      have e : (w + 1) * (w + 1) = w * (w + 1 + 1) + 1 := by ring
      omega
    rw [hfact]
    have hne : (3 ^ (2 ^ t * u) - 1) * (3 ^ (2 ^ t * u) + 1) ≠ 0 := by
      apply mul_ne_zero
      · have : 3 ≤ 3 ^ (2 ^ t * u) := by
          have hexp : 1 ≤ 2 ^ t * u := by
            apply Nat.one_le_iff_ne_zero.mpr
            exact mul_ne_zero (pow_ne_zero t (by norm_num))
              (Nat.pos_iff_ne_zero.mp hu.pos)
          calc (3 : ℕ) = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (2 ^ t * u) :=
              Nat.pow_le_pow_right (by norm_num) hexp
        omega
      · omega
    have hmul := multiplicity_mul Nat.prime_two.prime
      (Nat.finiteMultiplicity_iff.2
        ⟨by norm_num, Nat.pos_of_ne_zero hne⟩)
    rw [hmul, ih]
    by_cases ht : t = 0
    · subst ht
      simp only [pow_zero, one_mul, ↓reduceIte]
      have hplus : multiplicity 2 (3 ^ u + 1) = 2 := by
        apply multiplicity_two_eq_of (by positivity)
        · have h8 := three_pow_odd_mod_eight hu
          refine ⟨(2 * ((3 : ℕ) ^ u / 8) + 1 : ℕ), ?_⟩
          have hdiv : (3 : ℕ) ^ u = 8 * ((3 : ℕ) ^ u / 8) + 3 := by
            have hdm := Nat.div_add_mod ((3 : ℕ) ^ u) 8
            omega
          omega
        · have h8 := three_pow_odd_mod_eight hu
          intro h
          obtain ⟨c, hc⟩ := h
          norm_num at hc
          omega
      rw [hplus]
      norm_num
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
      simp only [ht, ↓reduceIte]
      have hplus : multiplicity 2 (3 ^ (2 ^ t * u) + 1) = 1 := by
        apply multiplicity_two_eq_of (by positivity)
        · have hodd : Odd (3 ^ (2 ^ t * u)) := Odd.pow (by norm_num)
          obtain ⟨c, hc⟩ := hodd
          exact ⟨c + 1, by linarith⟩
        · have hexp : Even (2 ^ t * u) :=
            ⟨2 ^ (t - 1) * u, by
              conv_lhs => rw [← Nat.sub_add_cancel ht1]
              rw [pow_succ]; ring⟩
          obtain ⟨k, hk⟩ := hexp
          have hmod : 3 ^ (2 ^ t * u) % 4 = 1 := by
            have h9 : (9 : ℕ) ^ k % 4 = 1 := by
              have h : (9 : ℕ) ≡ 1 [MOD 4] := by decide
              have := Nat.ModEq.pow k h
              simpa [Nat.ModEq] using this
            have heq : (3 : ℕ) ^ (k + k) = 9 ^ k := by
              rw [← two_mul, pow_mul]
              norm_num
            rw [hk, heq, h9]
          intro h
          obtain ⟨c, hc⟩ := h
          norm_num at hc
          omega
      rw [hplus]
      simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]

theorem sOf_even {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    sOf m = 2 + multiplicity 2 m := by
  obtain ⟨t, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd
    (by omega : m ≠ 0)
  have ht : 1 ≤ t := by
    by_contra h
    push Not at h
    interval_cases t
    simp at hm
    exact Nat.not_even_iff_odd.mpr hu hm
  have hmult : multiplicity 2 (2 ^ t * u) = t := by
    apply multiplicity_two_eq_of
    · positivity
    · exact ⟨u, rfl⟩
    · intro h
      obtain ⟨c, hc⟩ := h
      have hpow : (2 : ℕ) ^ (t + 1) = 2 ^ t * 2 := by rw [pow_succ]
      rw [hpow] at hc
      have hcancel : u = 2 * c := by
        have hpos : 0 < 2 ^ t := by positivity
        have : 2 ^ t * u = 2 ^ t * (2 * c) := by
          rw [hc]; ring
        exact Nat.mul_left_cancel hpos this
      obtain ⟨k, hk⟩ := hu
      omega
  unfold sOf
  rw [multiplicity_two_three_pow_sub_one u hu t]
  simp only [show t ≠ 0 by omega, ↓reduceIte]
  omega

/-- Fiber-average holding potential drop, in integer form:
the two next potentials sum to at most twice the current
potential minus one. -/
theorem holdPot_drop {m : ℕ} (hm : 1 ≤ m) {b : ℤ} (hb : Even b) :
    holdPot m (interceptNext m 0 b) +
      holdPot m (interceptNext m 1 b) + 1 ≤ 2 * holdPot m b := by
  have hs : 1 ≤ sOf m := sOf_pos hm
  have h20 : 2 * interceptNext m 0 b = b := by
    have h := two_mul_interceptNext (m := m) (p := 0) (by norm_num) b
    have hnr : ¬ refl m 0 b := by rintro ⟨-, h', -⟩; omega
    have hq : qOf 0 b = 0 := by simp [qOf, hb]
    rw [ite_eq_right hnr] at h
    simp [hq] at h
    linarith [h]
  have h21 : 2 * interceptNext m 1 b = 3 * b + 1 - (3 : ℤ) ^ m := by
    have h := two_mul_interceptNext (m := m) (p := 1) (by norm_num) b
    have hnr : ¬ refl m 1 b := by
      rintro ⟨-, -, hq0⟩
      have hq : qOf 1 b = 1 := by simp [qOf, hb]
      omega
    have hq : qOf 1 b = 1 := by simp [qOf, hb]
    have hg : gradeNext m 1 b = m := gradeNext_of_even (by norm_num) hb
    rw [ite_eq_right hnr] at h
    simp [hq, hg] at h
    linarith [h]
  -- indicators
  set I : ℕ → ℤ → ℕ := fun v x =>
    if (2 : ℤ) ^ (v + 1) ∣ x then 1 else 0 with hI
  have hpot : ∀ x : ℤ, holdPot m x =
      1 + ∑ v ∈ Finset.range (sOf m), I v x := by
    intro x
    unfold holdPot
    rw [Finset.card_filter]
  have hI0 : ∀ v : ℕ, I v (interceptNext m 0 b) =
      if (2 : ℤ) ^ (v + 2) ∣ b then 1 else 0 := by
    intro v
    unfold I
    apply if_congr _ rfl rfl
    constructor
    · intro h
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      have : b = 2 * interceptNext m 0 b := h20.symm
      rw [this, hc]
      ring
    · intro h
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      have : 2 * interceptNext m 0 b = (2 : ℤ) ^ (v + 2) * c := by
        rw [h20, hc]
      have hpow : (2 : ℤ) ^ (v + 2) = 2 * (2 : ℤ) ^ (v + 1) := by
        rw [pow_succ]; ring
      rw [hpow, mul_assoc] at this
      have := mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) this
      linarith [this]
  have hI1 : ∀ v : ℕ, I v (interceptNext m 1 b) =
      if (2 : ℤ) ^ (v + 2) ∣ 3 * b + 1 - (3 : ℤ) ^ m then 1 else 0 := by
    intro v
    unfold I
    apply if_congr _ rfl rfl
    constructor
    · intro h
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      rw [← h21, hc]
      ring
    · intro h
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      have hpow : (2 : ℤ) ^ (v + 2) = 2 * (2 : ℤ) ^ (v + 1) := by
        rw [pow_succ]; ring
      have : 2 * interceptNext m 1 b =
          2 * ((2 : ℤ) ^ (v + 1) * c) := by
        rw [h21, hc, hpow]; ring
      have := mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) this
      linarith [this]
  have hcop : ∀ v : ℕ, IsCoprime ((2 : ℤ) ^ (v + 1)) 3 :=
    fun v => (by norm_num [IsCoprime] : IsCoprime (2 : ℤ) 3).pow_left
  have hdvd_b_of : ∀ v : ℕ, (2 : ℤ) ^ (v + 2) ∣ 3 * b + 1 - (3 : ℤ) ^ m →
      v + 1 ≤ sOf m → (2 : ℤ) ^ (v + 1) ∣ b := by
    intro v h1 hv
    have h2 : (2 : ℤ) ^ (v + 1) ∣ (3 : ℤ) ^ m - 1 :=
      dvd_trans (pow_dvd_pow 2 hv) (two_pow_sOf_dvd hm)
    have h3 : (2 : ℤ) ^ (v + 1) ∣ 3 * b + 1 - (3 : ℤ) ^ m :=
      dvd_trans (pow_dvd_pow 2 (by omega : v + 1 ≤ v + 2)) h1
    have h4 : (2 : ℤ) ^ (v + 1) ∣ 3 * b := by
      have := dvd_add h3 h2
      convert this using 1
      ring
    exact (hcop v).dvd_of_dvd_mul_right (by rwa [mul_comm] at h4)
  have hle : ∀ v ∈ Finset.range (sOf m),
      I v (interceptNext m 0 b) + I v (interceptNext m 1 b) ≤
        2 * I v b := by
    intro v hv
    rw [Finset.mem_range] at hv
    rw [hI0 v, hI1 v]
    by_cases hbv : (2 : ℤ) ^ (v + 1) ∣ b
    · have : I v b = 1 := by simp [I, hbv]
      rw [this]
      split_ifs <;> omega
    · have h0 : ¬ (2 : ℤ) ^ (v + 2) ∣ b := fun h =>
        hbv (dvd_trans (pow_dvd_pow 2 (by omega : v + 1 ≤ v + 2)) h)
      have h1 : ¬ (2 : ℤ) ^ (v + 2) ∣ 3 * b + 1 - (3 : ℤ) ^ m :=
        fun h => hbv (hdvd_b_of v h (by omega))
      have : I v b = 0 := by simp [I, hbv]
      rw [this]
      simp [h0, h1]
  have hstrict : ∃ v ∈ Finset.range (sOf m),
      I v (interceptNext m 0 b) + I v (interceptNext m 1 b) <
        2 * I v b := by
    by_cases htop : (2 : ℤ) ^ sOf m ∣ b
    · refine ⟨sOf m - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hv1 : sOf m - 1 + 1 = sOf m := by omega
      have hv2 : sOf m - 1 + 2 = sOf m + 1 := by omega
      have hIb : I (sOf m - 1) b = 1 := by simp [I, hv1, htop]
      rw [hI0, hI1, hv2, hIb]
      by_cases h0 : (2 : ℤ) ^ (sOf m + 1) ∣ b
      · have h1 : ¬ (2 : ℤ) ^ (sOf m + 1) ∣
            3 * b + 1 - (3 : ℤ) ^ m := by
          intro h1
          apply not_two_pow_succ_sOf_dvd hm
          have h3b : (2 : ℤ) ^ (sOf m + 1) ∣ 3 * b :=
            dvd_mul_of_dvd_right h0 3
          have := dvd_sub h3b h1
          convert this using 1
          ring
        simp [h0, h1]
      · simp only [h0, ↓reduceIte, zero_add]
        split_ifs <;> omega
    · have hb0 : b ≠ 0 := by
        rintro rfl
        exact htop (dvd_zero _)
      set r := multiplicity 2 b.natAbs with hr
      have hr1 : 1 ≤ r := by
        by_contra h
        push Not at h
        interval_cases r
        have hfin := (Nat.finiteMultiplicity_iff (a := 2)
          (b := b.natAbs)).2 ⟨by norm_num, Int.natAbs_pos.mpr hb0⟩
        have : ¬ (2 : ℕ) ^ 1 ∣ b.natAbs := by
          have hlt : multiplicity 2 b.natAbs < 1 := by omega
          rwa [hfin.multiplicity_lt_iff_not_dvd] at hlt
        apply this
        obtain ⟨c, hc⟩ := hb
        refine ⟨c.natAbs, ?_⟩
        rw [hc, ← two_mul]
        simp [Int.natAbs_mul]
      have hrs : r < sOf m := by
        by_contra h
        push Not at h
        apply htop
        have hdvd : 2 ^ sOf m ∣ b.natAbs :=
          dvd_trans (pow_dvd_pow 2 h) (pow_multiplicity_dvd 2 b.natAbs)
        obtain ⟨c, hc⟩ := hdvd
        refine ⟨if 0 ≤ b then c else -c, ?_⟩
        by_cases hbnn : 0 ≤ b
        · simp [hbnn]
          have : b = b.natAbs := (Int.natAbs_of_nonneg hbnn).symm
          rw [this, hc]
          push_cast
          ring
        · simp [hbnn]
          have : b = -(b.natAbs : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_ge hbnn)]; simp
          rw [this, hc]
          push_cast
          ring
      refine ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hv1 : r - 1 + 1 = r := by omega
      have hv2 : r - 1 + 2 = r + 1 := by omega
      have hIb : (2 : ℤ) ^ r ∣ b := by
        have hdvd : 2 ^ r ∣ b.natAbs := pow_multiplicity_dvd 2 b.natAbs
        obtain ⟨c, hc⟩ := hdvd
        refine ⟨if 0 ≤ b then c else -c, ?_⟩
        by_cases hbnn : 0 ≤ b
        · simp [hbnn]
          have : b = b.natAbs := (Int.natAbs_of_nonneg hbnn).symm
          rw [this, hc]
          push_cast
          ring
        · simp [hbnn]
          have : b = -(b.natAbs : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_ge hbnn)]; simp
          rw [this, hc]
          push_cast
          ring
      have hnot : ¬ (2 : ℤ) ^ (r + 1) ∣ b := by
        intro h
        obtain ⟨c, hc⟩ := h
        have hfin := (Nat.finiteMultiplicity_iff (a := 2)
          (b := b.natAbs)).2 ⟨by norm_num, Int.natAbs_pos.mpr hb0⟩
        have hlt : multiplicity 2 b.natAbs < r + 1 := by omega
        rw [hfin.multiplicity_lt_iff_not_dvd] at hlt
        apply hlt
        refine ⟨c.natAbs, ?_⟩
        have : b.natAbs = (2 ^ (r + 1) * c).natAbs := by rw [hc]
        rw [this]
        simp [Int.natAbs_mul]
      have hIb' : I (r - 1) b = 1 := by simp [I, hv1, hIb]
      have h1 : ¬ (2 : ℤ) ^ (r + 1) ∣ 3 * b + 1 - (3 : ℤ) ^ m := by
        intro h1
        apply hnot
        have h2 : (2 : ℤ) ^ (r + 1) ∣ (3 : ℤ) ^ m - 1 :=
          dvd_trans (pow_dvd_pow 2 (by omega : r + 1 ≤ sOf m))
            (two_pow_sOf_dvd hm)
        have h4 : (2 : ℤ) ^ (r + 1) ∣ 3 * b := by
          have := dvd_add h1 h2
          convert this using 1
          ring
        have hcop' : IsCoprime ((2 : ℤ) ^ (r + 1)) 3 :=
          (by norm_num [IsCoprime] : IsCoprime (2 : ℤ) 3).pow_left
        exact hcop'.dvd_of_dvd_mul_right (by rwa [mul_comm] at h4)
      rw [hI0, hI1, hv2, hIb']
      simp [hnot, h1]
  have hsum := Finset.sum_lt_sum hle hstrict
  rw [Finset.sum_add_distrib] at hsum
  have h2sum : ∑ v ∈ Finset.range (sOf m), 2 * I v b =
      2 * ∑ v ∈ Finset.range (sOf m), I v b := by
    rw [Finset.mul_sum]
  rw [h2sum] at hsum
  rw [hpot, hpot, hpot]
  omega

/-- Finite telescoping: potential dropping by at least half the
holding weight bounds total holding weight. -/
theorem holding_sum_le {Φ h : ℕ → ℝ} :
    ∀ N : ℕ, (∀ j < N, Φ (j + 1) ≤ Φ j - h j / 2) →
      ∑ j ∈ Finset.range N, h j ≤ 2 * (Φ 0 - Φ N) := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hstep
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hstep j (by omega))
    have h2 := hstep N (by omega)
    linarith

theorem holding_sum_le_of_pot {Φ h : ℕ → ℝ} {N s : ℕ}
    (hstep : ∀ j < N, Φ (j + 1) ≤ Φ j - h j / 2)
    (h0 : Φ 0 ≤ s + 1) (hN : 0 ≤ Φ N) :
    ∑ j ∈ Finset.range N, h j ≤ 2 * (s + 1) := by
  have := holding_sum_le N hstep
  push_cast at h0 ⊢
  linarith

/-- Finite Green bound: entry weights starting at most `1/m` and
decaying by `1 - 1/(2m)` per entry sum to at most `2`.  Sharp:
equality in the limit for `a j = (1/m) (1 - 1/(2m))^j`. -/
theorem entries_sum_le {a : ℕ → ℝ} {m N : ℕ} (hm : 1 ≤ m)
    (ha0 : a 0 ≤ 1 / m)
    (hstep : ∀ j : ℕ, a (j + 1) ≤ (1 - 1 / (2 * m)) * a j)
    (hnonneg : ∀ j : ℕ, 0 ≤ a j) :
    ∑ j ∈ Finset.range N, a j ≤ 2 := by
  set r : ℝ := 1 - 1 / (2 * m) with hr
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : 0 ≤ r := by
    rw [hr]
    have : (0 : ℝ) < 1 / (2 * m) := by positivity
    have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  have hr1 : r < 1 := by
    rw [hr]
    have : (0 : ℝ) < 1 / (2 * m) := by positivity
    linarith
  have hbound : ∀ j : ℕ, a j ≤ (1 / m) * r ^ j := by
    intro j
    induction j with
    | zero => simpa using ha0
    | succ j ih =>
      calc a (j + 1) ≤ r * a j := hstep j
        _ ≤ r * ((1 / m) * r ^ j) :=
          mul_le_mul_of_nonneg_left ih hr0
        _ = (1 / m) * r ^ (j + 1) := by rw [pow_succ]; ring
  calc ∑ j ∈ Finset.range N, a j
      ≤ ∑ j ∈ Finset.range N, (1 / m) * r ^ j :=
        Finset.sum_le_sum (fun j _ => hbound j)
    _ = (1 / m) * ∑ j ∈ Finset.range N, r ^ j := by
        rw [Finset.mul_sum]
    _ ≤ 2 := by
        have hgeom : (1 - r) * ∑ j ∈ Finset.range N, r ^ j =
            1 - r ^ N := by
          have h := geom_sum_mul r N
          linarith [h]
        have h1r : (1 : ℝ) - r = 1 / (2 * m) := by rw [hr]; ring
        have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, r ^ j :=
          Finset.sum_nonneg (fun j _ => pow_nonneg hr0 j)
        have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
        have hmpos : (0 : ℝ) < m := by linarith
        rw [h1r] at hgeom
        have hle : ∑ j ∈ Finset.range N, r ^ j ≤ 2 * m := by
          have h := hgeom
          field_simp at h
          nlinarith [h, hrN, hmpos, hsum_nonneg]
        have : (1 / (m : ℝ)) * ∑ j ∈ Finset.range N, r ^ j ≤
            (1 / m) * (2 * m) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        have heq : (1 / (m : ℝ)) * (2 * m) = 2 := by
          field_simp
        linarith [this, heq.le]

/-- Occupation bound: per-entry occupation at most `C` times the
entry weight, with entry weights summing to at most `2`, gives
total occupation at most `2C`.  With `C = 2 (sOf m + 1)` from
`holding_sum_le_of_pot` this is `4 (sOf m + 1)`. -/
theorem occupation_sum_le {occ a : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hocc : ∀ j : ℕ, occ j ≤ C * a j)
    (hsum : ∑ j ∈ Finset.range N, a j ≤ 2)
    (hC : 0 ≤ C) (ha : ∀ j : ℕ, 0 ≤ a j) :
    ∑ j ∈ Finset.range N, occ j ≤ 2 * C := by
  calc ∑ j ∈ Finset.range N, occ j
      ≤ ∑ j ∈ Finset.range N, C * a j :=
        Finset.sum_le_sum (fun j _ => hocc j)
    _ = C * ∑ j ∈ Finset.range N, a j := by rw [Finset.mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC
    _ = 2 * C := by ring



/-! ## Stage 3: excursion duration

Finite-cap gambler's ruin by path counting, the holding-scale sum
`∑_{m<B} (sOf m + 1) ≤ 7B/2`, and the excursion assembly
`≤ 29√K` of skeleton n-d0f8d6103e, conditional on the per-grade
occupation bound `4 (sOf m + 1)` (stage 2, once path counting is
connected) and a tail bound `K / B` (from the hit count below).
-/

/-- Split a sum over `range (2B)` into even/odd pairs. -/
theorem sum_range_two_mul' (f : ℕ → ℕ) (B : ℕ) :
    ∑ m ∈ Finset.range (2 * B), f m =
      ∑ u ∈ Finset.range B, (f (2 * u) + f (2 * u + 1)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have h : 2 * (B + 1) = 2 * B + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- Multiplicity of a finite product of nonzero naturals. -/
theorem multiplicity_two_prod {s : Finset ℕ}
    (hs : ∀ m ∈ s, m ≠ 0) :
    multiplicity 2 (∏ m ∈ s, m) = ∑ m ∈ s, multiplicity 2 m := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      Nat.multiplicity_mul (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr
          (fun m hm => hs m (Finset.mem_insert_of_mem hm))),
      ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))]

/-- Sum of 2-adic valuations below `B` is at most `B`
(Legendre: it is the valuation of `(B-1)!`). -/
theorem sum_multiplicity_two_range_le (B : ℕ) :
    ∑ m ∈ Finset.range B, multiplicity 2 m ≤ B := by
  rcases B with _ | B
  · simp
  · have h0 : multiplicity 2 0 = 0 := multiplicity_zero_right 2
    have hsum : ∑ m ∈ Finset.range (B + 1), multiplicity 2 m =
        ∑ m ∈ Finset.Ico 1 (B + 1), multiplicity 2 m := by
      have hsplit : Finset.range (B + 1) =
          insert 0 (Finset.Ico 1 (B + 1)) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert (by simp), h0, zero_add]
    rw [hsum, ← multiplicity_two_prod
      (s := Finset.Ico 1 (B + 1))
      (fun m hm => by
        have := (Finset.mem_Ico.mp hm).1; omega),
      Finset.prod_Ico_id_eq_factorial]
    have h := multiplicity_factorial_le 2 B
    omega

/-- Pointwise holding-scale bound: `sOf m + 1` is at most
`2 + v₂(m)`, plus one extra when `m` is even and at least `2`. -/
theorem sOf_add_one_le (m : ℕ) :
    sOf m + 1 ≤ 2 + multiplicity 2 m +
      (if Even m ∧ 2 ≤ m then 1 else 0) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [sOf, multiplicity_zero_right]
  rcases Nat.even_or_odd m with hev | hodd
  · have hm2 : 2 ≤ m := by
      obtain ⟨u, hu⟩ := hev
      omega
    rw [if_pos ⟨hev, hm2⟩, sOf_even hev hm2]
  · rw [if_neg (by rintro ⟨h, -⟩; exact Nat.not_even_iff_odd.mpr hodd h),
      sOf_odd hodd]
    omega

/-- Count of even `m` with `2 ≤ m < B`, doubled, is at most `B`. -/
theorem two_mul_card_even_ge_two_le (B : ℕ) :
    2 * ((Finset.range B).filter (fun m => Even m ∧ 2 ≤ m)).card ≤ B := by
  induction B using Nat.twoStepInduction with
  | zero => simp
  | one => decide
  | more B ih1 ih2 =>
    have hstep : ((Finset.range (B + 2)).filter
        (fun m => Even m ∧ 2 ≤ m)).card ≤
        ((Finset.range B).filter (fun m => Even m ∧ 2 ≤ m)).card + 1 := by
      rw [show B + 2 = B + 1 + 1 from rfl, Finset.range_add_one,
        Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      split <;> split <;> simp_all [Finset.card_insert_of_notMem]
      · have h1 : ¬ (Even B ∧ 2 ≤ B) ∨ ¬ (Even (B + 1) ∧ 2 ≤ B + 1) := by
          by_cases hB : Even B
          · right
            rintro ⟨h, -⟩
            obtain ⟨u, hu⟩ := hB
            obtain ⟨v, hv⟩ := h
            omega
          · left
            rintro ⟨h, -⟩
            exact hB h
        rcases h1 with h1 | h1 <;> simp_all
    omega

/-- Holding-scale sum: `2 * ∑_{m<B} (sOf m + 1) ≤ 7B`. -/
theorem two_mul_sum_sOf_add_one_le (B : ℕ) :
    2 * ∑ m ∈ Finset.range B, (sOf m + 1) ≤ 7 * B := by
  have h1 : ∑ m ∈ Finset.range B, (sOf m + 1) ≤
      ∑ m ∈ Finset.range B,
        (2 + multiplicity 2 m + (if Even m ∧ 2 ≤ m then 1 else 0)) :=
    Finset.sum_le_sum (fun m _ => sOf_add_one_le m)
  have h2 : ∑ m ∈ Finset.range B,
        (2 + multiplicity 2 m + (if Even m ∧ 2 ≤ m then 1 else 0)) =
      2 * B + ∑ m ∈ Finset.range B, multiplicity 2 m +
        ((Finset.range B).filter (fun m => Even m ∧ 2 ≤ m)).card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_boole]
    push_cast
    ring
  have h3 := sum_multiplicity_two_range_le B
  have h4 := two_mul_card_even_ge_two_le B
  omega

/-- One step of the capped simple walk: absorbing at `0` and `B`,
otherwise up on `true`, down on `false`. -/
def walkStep (B x : ℕ) (up : Bool) : ℕ :=
  if x = 0 ∨ x = B then x else if up then x + 1 else x - 1

/-- Walk position after `N` steps, steps read from the bits of `n`
(least significant first). -/
def walkFrom (B x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | N + 1, n => walkFrom B (walkStep B x (decide (Odd n))) N (n / 2)

theorem walkStep_le {B x : ℕ} (hx : x ≤ B) (up : Bool) :
    walkStep B x up ≤ B := by
  by_cases h : x = 0 ∨ x = B
  · simp [walkStep, h, hx]
  · have hx0 : x ≠ 0 := fun hh => h (Or.inl hh)
    have hxB : x ≠ B := fun hh => h (Or.inr hh)
    unfold walkStep
    rw [if_neg h]
    split <;> omega

theorem walkFrom_le {B x : ℕ} (hx : x ≤ B) (N n : ℕ) :
    walkFrom B x N n ≤ B := by
  induction N generalizing x n with
  | zero => exact hx
  | succ N ih => exact ih (walkStep_le hx _) _

theorem walkStep_add {B x : ℕ} (hx : x ≤ B) :
    walkStep B x false + walkStep B x true = 2 * x := by
  unfold walkStep
  by_cases h : x = 0 ∨ x = B
  · simp [h]
    omega
  · push Not at h
    simp [h.1, h.2]
    omega

/-- Position is a martingale in counting form: the sum of final
positions over all `2^N` step sequences is `2^N * x`. -/
theorem sum_walkFrom (B : ℕ) {x : ℕ} (hx : x ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.range (2 ^ N), walkFrom B x N n = 2 ^ N * x := by
  induction N generalizing x with
  | zero => simp [walkFrom]
  | succ N ih =>
    have hpow : (2 : ℕ) ^ (N + 1) = 2 * 2 ^ N := by ring
    rw [hpow, sum_range_two_mul']
    have hterm : ∀ m : ℕ,
        walkFrom B x (N + 1) (2 * m) + walkFrom B x (N + 1) (2 * m + 1) =
          walkFrom B (walkStep B x false) N m +
            walkFrom B (walkStep B x true) N m := by
      intro m
      simp only [walkFrom]
      have e1 : decide (Odd (2 * m)) = false := by
        simp [Nat.odd_mul]
      have e2 : decide (Odd (2 * m + 1)) = true := by
        simp [Nat.odd_add_one]
      have d1 : 2 * m / 2 = m := by omega
      have d2 : (2 * m + 1) / 2 = m := by omega
      rw [e1, e2, d1, d2]
    rw [Finset.sum_congr rfl (fun m _ => hterm m),
      Finset.sum_add_distrib, ih (walkStep_le hx false),
      ih (walkStep_le hx true), ← mul_add, walkStep_add hx]
    ring

/-- Finite-cap gambler's ruin, counting form: starting from `1`,
the number of step sequences of length `N` ending absorbed at `B`
times `B` is at most `2^N`; i.e. hit probability at most `1 / B`. -/
theorem gambler_hit_count_mul_le {B : ℕ} (hB : 1 ≤ B) (N : ℕ) :
    B * ((Finset.range (2 ^ N)).filter
      (fun n => walkFrom B 1 N n = B)).card ≤ 2 ^ N := by
  have hsum := sum_walkFrom B hB N
  have hle : ∑ n ∈ (Finset.range (2 ^ N)).filter
        (fun n => walkFrom B 1 N n = B), walkFrom B 1 N n ≤
      ∑ n ∈ Finset.range (2 ^ N), walkFrom B 1 N n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => Nat.zero_le _)
  have heq : ∑ n ∈ (Finset.range (2 ^ N)).filter
        (fun n => walkFrom B 1 N n = B), walkFrom B 1 N n =
      B * ((Finset.range (2 ^ N)).filter
        (fun n => walkFrom B 1 N n = B)).card := by
    rw [Finset.sum_congr rfl
      (g := fun _ => B)
      (fun n hn => (Finset.mem_filter.mp hn).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Excursion assembly: per-grade occupation at most
`4 (sOf m + 1)` below grade `B`, tail at most `K / B`, with
`√K ≤ B ≤ √K + 1` and `2 ≤ K`, gives total at most `29√K`.
The constant `29` is the skeleton's; the proof gives
`17√K + 16`, so `29` is sufficient, not sharp. -/
theorem excursion_duration_le {occ : ℕ → ℝ} {K B : ℕ} {tail : ℝ}
    (hK : 2 ≤ K)
    (hocc : ∀ m : ℕ, m < B → occ m ≤ 4 * (sOf m + 1 : ℕ))
    (htail : tail ≤ K / B)
    (hB1 : Real.sqrt K ≤ B) (hB2 : (B : ℝ) ≤ Real.sqrt K + 1) :
    (∑ m ∈ Finset.range B, occ m) + tail ≤ 29 * Real.sqrt K := by
  have hsqrt_pos : 0 < Real.sqrt K := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (by omega : 0 < K)
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le hsqrt_pos hB1
  have hsum_nat := two_mul_sum_sOf_add_one_le B
  have hsum : ∑ m ∈ Finset.range B, occ m ≤ 14 * B := by
    calc ∑ m ∈ Finset.range B, occ m
        ≤ ∑ m ∈ Finset.range B, (4 * (sOf m + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum
            (fun m hm => hocc m (Finset.mem_range.mp hm))
      _ = 4 * ∑ m ∈ Finset.range B, (sOf m + 1 : ℕ) := by
          push_cast
          rw [Finset.mul_sum]
      _ ≤ 14 * B := by
          have h : (2 : ℝ) * ∑ m ∈ Finset.range B, (sOf m + 1 : ℕ) ≤
              7 * B := by exact_mod_cast hsum_nat
          push_cast at h ⊢
          linarith
  have htail' : (K : ℝ) / B ≤ Real.sqrt K := by
    rw [div_le_iff₀ hBpos]
    have hK' : (K : ℝ) = Real.sqrt K * Real.sqrt K :=
      (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ K)).symm
    nth_rewrite 1 [hK']
    exact mul_le_mul_of_nonneg_left hB1 hsqrt_pos.le
  have hsqrt_ge : (16 : ℝ) ≤ 12 * Real.sqrt K := by
    have h : Real.sqrt 2 ≤ Real.sqrt K :=
      Real.sqrt_le_sqrt (by exact_mod_cast hK)
    have h2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  linarith [hsum, htail, htail', hB2, hsqrt_ge]



/-! ## Stage 4: return drift

Weighted potential `V = (31/32)^m * sqrt L` of skeleton
n-d0f8d6103e.  For `m >= 1` its fiber average contracts by
`theta' = theta * 32/31 = 0.99708... < 1` up to an additive
`0.487 * (31/32)^m`; the additive terms are summable against the
occupation bound `4 (sOf m + 1)` because
`sum_{m<B} (31/32)^m (sOf m + 1) <= 125` (true value `106.60`,
so `125` is sufficient, not sharp).  Telescoping over an
excursion plus the grade-0 entry bound gives the return drift
`V* <= sqrt(D/2) + 256`, conditional on the entry bound and the
weighted occupation bound, i.e. on connecting the abstract
weights to path counting over bit fibers (later stage), exactly
as stages 2-3 were conditional on occupation/tail inputs.
-/

/-- Sharper fiber-average square-root drift at grade at least `1`:
additive constant `(sqrt (1/18) + sqrt (1/2)) / 2 = 0.47140...`.
Grid worst excess is `0.3536`, so `0.4715` is not sharp. -/
theorem sqrt_drift_of_pos {m : ℕ} (hm : 1 ≤ m) (b : ℤ) :
    (Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b)) +
      Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))) / 2
      ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) * Real.sqrt (Lval m b)
        + 0.4715 := by
  have hL : 0 ≤ Lval m b := by
    unfold Lval; positivity
  have h0 := Lval_next_p0_of_pos hm b
  have h1 := Lval_next_p1 m b
  have hs0 : Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b))
      ≤ Real.sqrt (Lval m b) / Real.sqrt 2 + Real.sqrt (1 / 18) := by
    calc Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b))
        ≤ Real.sqrt (Lval m b / 2 + 1 / 18) := Real.sqrt_le_sqrt h0
      _ ≤ Real.sqrt (Lval m b / 2) + Real.sqrt (1 / 18) :=
          sqrt_add_le' (by positivity) (by norm_num)
      _ = Real.sqrt (Lval m b) / Real.sqrt 2 + Real.sqrt (1 / 18) := by
          rw [Real.sqrt_div hL]
  have hs1 : Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))
      ≤ Real.sqrt (3 / 2) * Real.sqrt (Lval m b) + Real.sqrt (1 / 2) := by
    calc Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))
        ≤ Real.sqrt (3 * Lval m b / 2 + 1 / 2) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (3 * Lval m b / 2) + Real.sqrt (1 / 2) :=
          sqrt_add_le' (by positivity) (by norm_num)
      _ = Real.sqrt (3 / 2) * Real.sqrt (Lval m b) + Real.sqrt (1 / 2) := by
          have : 3 * Lval m b / 2 = (3 / 2) * Lval m b := by ring
          rw [this, Real.sqrt_mul (by norm_num)]
  have htheta : (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
      = (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  have hconst : (Real.sqrt (1 / 18) + Real.sqrt (1 / 2)) / 2 ≤ 0.4715 := by
    have ha : Real.sqrt (1 / 18 : ℝ) ≤ 0.23571 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hb : Real.sqrt (1 / 2 : ℝ) ≤ 0.70711 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    linarith
  have hsqrt2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [htheta]
  have hcoef : (Real.sqrt (Lval m b) / Real.sqrt 2 +
        Real.sqrt (3 / 2) * Real.sqrt (Lval m b)) / 2
      = (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 * Real.sqrt (Lval m b) := by
    field_simp
  linarith [hs0, hs1, hconst, hcoef.le]

/-- Return-drift weight `(31/32)^m`. -/
noncomputable def wOf (m : ℕ) : ℝ := (31 / 32 : ℝ) ^ m

/-- Weighted potential `V = (31/32)^m * sqrt L`. -/
noncomputable def Vpot (m : ℕ) (b : ℤ) : ℝ :=
  wOf m * Real.sqrt (Lval m b)

theorem wOf_pos (m : ℕ) : 0 < wOf m := by
  unfold wOf; positivity

theorem Vpot_nonneg (m : ℕ) (b : ℤ) : 0 ≤ Vpot m b := by
  unfold Vpot
  exact mul_nonneg (wOf_pos m).le (Real.sqrt_nonneg _)

/-- Grade moves by at most one at grade at least `1`. -/
theorem gradeNext_bounds {m p : ℕ} (hm : 1 ≤ m) (hp : p ≤ 1) (b : ℤ) :
    m ≤ gradeNext m p b + 1 ∧ gradeNext m p b ≤ m + 1 := by
  have hnr : ¬ refl m p b := by
    rintro ⟨h, -, -⟩; omega
  have hq := qOf_le_one hp b
  unfold gradeNext
  rw [ite_eq_right hnr]
  omega

/-- The weight grows by at most `32/31` in one step at grade
at least `1` (grade drops by at most one). -/
theorem wOf_gradeNext_le {m p : ℕ} (hm : 1 ≤ m) (hp : p ≤ 1) (b : ℤ) :
    wOf (gradeNext m p b) ≤ 32 / 31 * wOf m := by
  obtain ⟨hlo, -⟩ := gradeNext_bounds hm hp b
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hle : wOf (gradeNext (m' + 1) p b) ≤ wOf m' := by
    unfold wOf
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    omega
  have heq : wOf m' = 32 / 31 * wOf (m' + 1) := by
    unfold wOf
    rw [pow_succ]
    field_simp
  linarith

/-- Weighted fiber-average drift at grade at least `1`:
contraction `0.9972` (true `theta * 32/31 = 0.99708...`, so
`0.9972` is sufficient, not sharp) plus `0.487 * (31/32)^m`. -/
theorem weighted_drift {m : ℕ} (hm : 1 ≤ m) (b : ℤ) :
    (Vpot (gradeNext m 0 b) (interceptNext m 0 b) +
      Vpot (gradeNext m 1 b) (interceptNext m 1 b)) / 2
      ≤ 0.9972 * Vpot m b + 0.487 * wOf m := by
  have hw0 := wOf_gradeNext_le hm (p := 0) (by norm_num) b
  have hw1 := wOf_gradeNext_le hm (p := 1) (by norm_num) b
  have hsqrt0 : 0 ≤ Real.sqrt (Lval (gradeNext m 0 b)
      (interceptNext m 0 b)) := Real.sqrt_nonneg _
  have hsqrt1 : 0 ≤ Real.sqrt (Lval (gradeNext m 1 b)
      (interceptNext m 1 b)) := Real.sqrt_nonneg _
  have hV0 : Vpot (gradeNext m 0 b) (interceptNext m 0 b)
      ≤ 32 / 31 * wOf m *
        Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b)) := by
    unfold Vpot
    exact mul_le_mul_of_nonneg_right hw0 hsqrt0
  have hV1 : Vpot (gradeNext m 1 b) (interceptNext m 1 b)
      ≤ 32 / 31 * wOf m *
        Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b)) := by
    unfold Vpot
    exact mul_le_mul_of_nonneg_right hw1 hsqrt1
  have hdrift := sqrt_drift_of_pos hm b
  have htheta : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) * (32 / 31)
      ≤ 0.9972 := by
    have h3 : Real.sqrt 3 ≤ 1.7321 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have h2 : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hpos : (0:ℝ) < 2 * Real.sqrt 2 := by positivity
    have hle : (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
        ≤ 2.7321 / (2 * 1.4142) := by
      gcongr <;> linarith [h3, h2]
    have : (2.7321 : ℝ) / (2 * 1.4142) * (32 / 31) ≤ 0.9972 := by
      norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hle (by norm_num)) this
  have hw : 0 < wOf m := wOf_pos m
  have hsqrtL : 0 ≤ Real.sqrt (Lval m b) := Real.sqrt_nonneg _
  unfold Vpot
  have key : 32 / 31 * wOf m *
        ((Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b)) +
          Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))) / 2)
      ≤ 32 / 31 * wOf m *
        ((1 + Real.sqrt 3) / (2 * Real.sqrt 2) *
          Real.sqrt (Lval m b) + 0.4715) :=
    mul_le_mul_of_nonneg_left hdrift (by positivity)
  have hcoef : 32 / 31 * wOf m *
        ((1 + Real.sqrt 3) / (2 * Real.sqrt 2) * Real.sqrt (Lval m b))
      ≤ 0.9972 * (wOf m * Real.sqrt (Lval m b)) := by
    have h := mul_le_mul_of_nonneg_right htheta
      (mul_nonneg hw.le hsqrtL)
    have e1 : ((1 + Real.sqrt 3) / (2 * Real.sqrt 2) * (32 / 31)) *
          (wOf m * Real.sqrt (Lval m b))
        = 32 / 31 * wOf m *
          ((1 + Real.sqrt 3) / (2 * Real.sqrt 2) *
            Real.sqrt (Lval m b)) := by ring
    have e2 : (0.9972 : ℝ) * (wOf m * Real.sqrt (Lval m b))
        = 0.9972 * (wOf m * Real.sqrt (Lval m b)) := rfl
    linarith [h, e1.le, e1.ge]
  have hadd : 32 / 31 * wOf m * 0.4715 ≤ 0.487 * wOf m := by
    have : (32 / 31 : ℝ) * 0.4715 ≤ 0.487 := by norm_num
    calc 32 / 31 * wOf m * 0.4715
        = (32 / 31 * 0.4715) * wOf m := by ring
      _ ≤ 0.487 * wOf m :=
          mul_le_mul_of_nonneg_right this hw.le
  have hdist : 32 / 31 * wOf m *
        ((1 + Real.sqrt 3) / (2 * Real.sqrt 2) *
          Real.sqrt (Lval m b) + 0.4715)
      = 32 / 31 * wOf m *
          ((1 + Real.sqrt 3) / (2 * Real.sqrt 2) *
            Real.sqrt (Lval m b))
        + 32 / 31 * wOf m * 0.4715 := by ring
  have hkey2 : 32 / 31 * wOf m *
        ((Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b)) +
          Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))) / 2)
      = (32 / 31 * wOf m *
          Real.sqrt (Lval (gradeNext m 0 b) (interceptNext m 0 b)) +
        32 / 31 * wOf m *
          Real.sqrt (Lval (gradeNext m 1 b) (interceptNext m 1 b))) / 2 := by
    ring
  unfold Vpot at hV0 hV1
  linarith [hV0, hV1, key, hcoef, hadd, hdist.le, hdist.ge,
    hkey2.le, hkey2.ge]

/-- Geometric weight sum: `sum_{m<B} (31/32)^m <= 32`. -/
theorem sum_wOf_le (B : ℕ) :
    ∑ m ∈ Finset.range B, wOf m ≤ 32 := by
  have hgeom : (1 - 31 / 32 : ℝ) * ∑ m ∈ Finset.range B, wOf m
      = 1 - wOf B := by
    unfold wOf
    have h := geom_sum_mul (31 / 32 : ℝ) B
    linarith [h]
  have hB : 0 < wOf B := wOf_pos B
  have hsum : 0 ≤ ∑ m ∈ Finset.range B, wOf m :=
    Finset.sum_nonneg (fun m _ => (wOf_pos m).le)
  linarith

/-- `(x + 31) * (31/32)^x <= 31` for `x >= 2`: the ratio
`(x+32)/(x+31) * 31/32 <= 1` exactly when `x >= 0`, and the
base case `x = 2` is `33 * 961/1024 = 30.97... <= 31`
(equality at `x = 0, 1`, so `31` is sharp as a constant). -/
theorem add_mul_pow_le (x : ℕ) (hx : 2 ≤ x) :
    (x + 31 : ℝ) * (31 / 32 : ℝ) ^ x ≤ 31 := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have hstep : ((x + 1 : ℕ) + 31 : ℝ) * (31 / 32 : ℝ) ^ (x + 1)
        ≤ (x + 31 : ℝ) * (31 / 32 : ℝ) ^ x := by
      rw [pow_succ]
      have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
      have hpow : (0:ℝ) < (31 / 32 : ℝ) ^ x := by positivity
      have hcoef : ((x : ℝ) + 32) * (31 / 32) ≤ x + 31 := by
        linarith
      push_cast
      calc ((x : ℝ) + 1 + 31) * ((31 / 32 : ℝ) ^ x * (31 / 32))
          = (((x : ℝ) + 32) * (31 / 32)) * (31 / 32 : ℝ) ^ x := by ring
        _ ≤ (x + 31) * (31 / 32 : ℝ) ^ x :=
            mul_le_mul_of_nonneg_right hcoef hpow.le
    exact le_trans hstep ih

/-- Reindex `Icc 1 B` as `range B` shifted by one. -/
theorem sum_Icc_one_eq_range (f : ℕ → ℝ) (B : ℕ) :
    ∑ t ∈ Finset.Icc 1 B, f t = ∑ t ∈ Finset.range B, f (1 + t) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ B + 1), ih,
      Finset.sum_range_succ]
    ring_nf

/-- Inner geometric bound: multiples of `2^j` contribute at most
`31 / 2^j` of weight. -/
theorem geom_wOf_mul_le (j B : ℕ) (hj : 1 ≤ j) :
    ∑ t ∈ Finset.Icc 1 B, wOf (2 ^ j * t) ≤ 31 / 2 ^ j := by
  set r : ℝ := (31 / 32 : ℝ) ^ (2 ^ j) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr]
    apply pow_lt_one₀ (by norm_num) (by norm_num)
    positivity
  have hterm : ∀ t : ℕ, wOf (2 ^ j * t) = r ^ t := by
    intro t
    unfold wOf
    rw [hr, ← pow_mul, mul_comm]
  have hsum : ∑ t ∈ Finset.Icc 1 B, wOf (2 ^ j * t)
      ≤ r / (1 - r) := by
    have hgeom : (1 - r) * ∑ t ∈ Finset.Icc 1 B, r ^ t
        = r - r ^ (B + 1) := by
      rw [sum_Icc_one_eq_range]
      have h := geom_sum_mul r B
      have h1 : ∑ x ∈ Finset.range B, r ^ (1 + x)
          = r * ∑ x ∈ Finset.range B, r ^ x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_add, pow_one]
      rw [h1]
      have hrB : r ^ (B + 1) = r * r ^ B := by rw [pow_succ']
      have heq : (1 - r) * (r * ∑ x ∈ Finset.range B, r ^ x)
          = -(r * ((∑ x ∈ Finset.range B, r ^ x) * (r - 1))) := by ring
      have h2 := congrArg (fun y : ℝ => r * y) h
      have heq2 : r * (r ^ B - 1) = r * r ^ B - r := by ring
      linarith [h2, hrB.le, hrB.ge, heq.le, heq.ge, heq2.le, heq2.ge]
    have hpos : (0:ℝ) < 1 - r := by linarith
    have hrB : 0 ≤ r ^ (B + 1) := pow_nonneg hr0 _
    rw [le_div_iff₀ hpos]
    have hcong : ∑ t ∈ Finset.Icc 1 B, wOf (2 ^ j * t)
        = ∑ t ∈ Finset.Icc 1 B, r ^ t :=
      Finset.sum_congr rfl (fun t _ => hterm t)
    rw [hcong]
    linarith [hgeom.le, hgeom.ge, hrB]
  refine le_trans hsum ?_
  have hx : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hkey := add_mul_pow_le (2 ^ j) hx
  have hpos : (0:ℝ) < 1 - r := by linarith
  have h2j : (0:ℝ) < 2 ^ j := by positivity
  rw [div_le_div_iff₀ hpos h2j]
  rw [← hr] at hkey
  push_cast at hkey ⊢
  nlinarith [hkey, hpos, h2j]

/-- Multiplicity is at most the count of dividing powers of two
(nonzero `n` below `B`). -/
theorem multiplicity_le_indicator {n B : ℕ} (hn : 1 ≤ n) (hnB : n < B) :
    (multiplicity 2 n : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 B,
          (if 2 ^ j ∣ n ∧ n ≠ 0 then (1 : ℝ) else 0) := by
  set k := multiplicity 2 n with hk
  have hkB : k ≤ B := by
    by_cases hk0 : k = 0
    · omega
    · have hdvd : 2 ^ k ∣ n := pow_multiplicity_dvd 2 n
      have hle : 2 ^ k ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hlt : k < 2 ^ k := Nat.lt_two_pow_self
      omega
  have hsub : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 B,
          (if 2 ^ j ∣ n ∧ n ≠ 0 then (1 : ℝ) else 0) := by
    have h1 : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ)
        = ∑ j ∈ Finset.Icc 1 k,
            (if 2 ^ j ∣ n ∧ n ≠ 0 then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hdvd : 2 ^ j ∣ n :=
        dvd_trans (pow_dvd_pow 2 hj.2) (pow_multiplicity_dvd 2 n)
      rw [if_pos ⟨hdvd, by omega⟩]
    rw [h1]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j _ _
      split_ifs <;> norm_num
  have hcard : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) = k := by
    rw [Finset.sum_const, Nat.card_Icc]
    simp
  linarith [hsub, hcard.le, hcard.ge]

/-- Weighted multiplicity sum: `sum_{n<B} (31/32)^n v2(n) <= 31`
by swapping the indicator sum over `2^j ∣ n`.  True value
`28.3...`; `31` is sufficient, not sharp. -/
theorem sum_wOf_multiplicity_le (B : ℕ) :
    ∑ n ∈ Finset.range B, wOf n * multiplicity 2 n ≤ 31 := by
  have hbound : ∀ n ∈ Finset.range B,
      wOf n * multiplicity 2 n
        ≤ wOf n * ∑ j ∈ Finset.Icc 1 B,
            (if 2 ^ j ∣ n ∧ n ≠ 0 then (1 : ℝ) else 0) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [multiplicity_zero_right]
    · exact mul_le_mul_of_nonneg_left
        (multiplicity_le_indicator (by omega) hn) (wOf_pos n).le
  calc ∑ n ∈ Finset.range B, wOf n * multiplicity 2 n
      ≤ ∑ n ∈ Finset.range B, wOf n * ∑ j ∈ Finset.Icc 1 B,
            (if 2 ^ j ∣ n ∧ n ≠ 0 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hbound
    _ = ∑ j ∈ Finset.Icc 1 B, ∑ n ∈ Finset.range B,
            wOf n * (if 2 ^ j ∣ n ∧ n ≠ 0 then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.Icc 1 B, 31 / 2 ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Icc] at hj
        refine le_trans ?_ (geom_wOf_mul_le j B hj.1)
        have hfilter : ∑ n ∈ Finset.range B,
              wOf n * (if 2 ^ j ∣ n ∧ n ≠ 0 then (1 : ℝ) else 0)
            = ∑ n ∈ (Finset.range B).filter
                (fun n => 2 ^ j ∣ n ∧ n ≠ 0), wOf n := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          split_ifs <;> simp
        rw [hfilter]
        have hinj : ∀ n₁ ∈ (Finset.range B).filter
              (fun n => 2 ^ j ∣ n ∧ n ≠ 0),
            ∀ n₂ ∈ (Finset.range B).filter
              (fun n => 2 ^ j ∣ n ∧ n ≠ 0),
            n₁ / 2 ^ j = n₂ / 2 ^ j → n₁ = n₂ := by
          intro n₁ hn₁ n₂ hn₂ h
          rw [Finset.mem_filter] at hn₁ hn₂
          obtain ⟨t₁, ht₁⟩ := hn₁.2.1
          obtain ⟨t₂, ht₂⟩ := hn₂.2.1
          have h2j : 0 < 2 ^ j := by positivity
          rw [ht₁, Nat.mul_div_cancel_left t₁ h2j,
            ht₂, Nat.mul_div_cancel_left t₂ h2j] at h
          rw [ht₁, ht₂, h]
        have himage : ∑ n ∈ (Finset.range B).filter
              (fun n => 2 ^ j ∣ n ∧ n ≠ 0), wOf n
            = ∑ t ∈ ((Finset.range B).filter
                (fun n => 2 ^ j ∣ n ∧ n ≠ 0)).image
                (fun n => n / 2 ^ j), wOf (2 ^ j * t) := by
          rw [Finset.sum_image hinj]
          apply Finset.sum_congr rfl
          intro n hn
          rw [Finset.mem_filter] at hn
          obtain ⟨t, ht⟩ := hn.2.1
          have h2j : 0 < 2 ^ j := by positivity
          rw [ht, Nat.mul_div_cancel_left t h2j]
        rw [himage]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          rw [Finset.mem_image] at ht
          obtain ⟨n, hn, rfl⟩ := ht
          rw [Finset.mem_filter, Finset.mem_range] at hn
          rw [Finset.mem_Icc]
          constructor
          · obtain ⟨u, hu⟩ := hn.2.1
            have h2j : 0 < 2 ^ j := by positivity
            have hu0 : 0 < u := by
              by_contra h
              push Not at h
              interval_cases u
              exact hn.2.2 (by simp at hu; exact hu)
            rw [hu, Nat.mul_div_cancel_left u h2j]
            omega
          · apply Nat.div_le_of_le_mul
            calc n ≤ B := by omega
              _ ≤ 2 ^ j * B :=
                  Nat.le_mul_of_pos_left B (by positivity)
        · intro t _ _
          exact (wOf_pos _).le
    _ ≤ 31 := by
        have hgeom : ∑ j ∈ Finset.Icc 1 B, (31 : ℝ) / 2 ^ j
            = 31 * ∑ j ∈ Finset.Icc 1 B, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [div_pow]
          ring
        rw [hgeom]
        have hle : ∑ j ∈ Finset.Icc 1 B, (1 / 2 : ℝ) ^ j ≤ 1 := by
          rw [sum_Icc_one_eq_range]
          have hgeom : (1 - 1 / 2 : ℝ) *
                ∑ j ∈ Finset.range B, (1 / 2 : ℝ) ^ (1 + j)
              = 1 / 2 - (1 / 2) ^ (B + 1) := by
            have h1 : ∑ j ∈ Finset.range B, (1 / 2 : ℝ) ^ (1 + j)
                = (1 / 2) * ∑ j ∈ Finset.range B, (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [pow_add, pow_one]
            rw [h1]
            have h := geom_sum_mul (1 / 2 : ℝ) B
            have hB : (1 / 2 : ℝ) ^ (B + 1) = (1 / 2) * (1 / 2) ^ B := by
              rw [pow_succ']
            have heq : (1 - 1 / 2 : ℝ) *
                  ((1 / 2) * ∑ j ∈ Finset.range B, (1 / 2 : ℝ) ^ j)
                = -((1 / 2) *
                    ((∑ j ∈ Finset.range B, (1 / 2 : ℝ) ^ j) *
                      (1 / 2 - 1))) := by ring
            have h2 := congrArg (fun y : ℝ => (1 / 2) * y) h
            have heq2 : (1 / 2 : ℝ) * ((1 / 2) ^ B - 1)
                = (1 / 2) * (1 / 2) ^ B - 1 / 2 := by ring
            linarith [h2, hB.le, hB.ge, heq.le, heq.ge,
              heq2.le, heq2.ge]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ (B + 1) := by positivity
          linarith [hgeom.le, hgeom.ge, hnn]
        linarith

/-- Occupation series: `sum_{m<B} (31/32)^m (sOf m + 1) <= 125`.
True value `106.60`; sufficient, not sharp. -/
theorem sum_wOf_sOf_le (B : ℕ) :
    ∑ m ∈ Finset.range B, wOf m * (sOf m + 1 : ℕ) ≤ 125 := by
  cases B with
  | zero => simp
  | succ B =>
    rw [Finset.sum_range_succ']
    have hs0 : sOf 0 = 0 := by
      unfold sOf
      simp [multiplicity_zero_right]
    have hterm0 : wOf 0 * (sOf 0 + 1 : ℕ) = 1 := by
      rw [hs0]
      simp [wOf]
    rw [hterm0]
    have hbound : ∀ m : ℕ, wOf (m + 1) * (sOf (m + 1) + 1 : ℕ)
        ≤ 3 * wOf (m + 1) + wOf (m + 1) * multiplicity 2 (m + 1) := by
      intro m
      have h := sOf_add_one_le (m + 1)
      have hle : sOf (m + 1) + 1 ≤ 3 + multiplicity 2 (m + 1) := by
        split_ifs at h <;> omega
      have hw := (wOf_pos (m + 1)).le
      calc wOf (m + 1) * (sOf (m + 1) + 1 : ℕ)
          ≤ wOf (m + 1) * (3 + multiplicity 2 (m + 1) : ℕ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hw
        _ = 3 * wOf (m + 1)
            + wOf (m + 1) * multiplicity 2 (m + 1) := by
            push_cast
            ring
    have hsum1 : ∑ m ∈ Finset.range B, wOf (m + 1) ≤ 31 := by
      have h := sum_wOf_le (B + 1)
      rw [Finset.sum_range_succ'] at h
      have hw0 : wOf 0 = 1 := by simp [wOf]
      rw [hw0] at h
      linarith
    have hsum2 : ∑ m ∈ Finset.range B,
          wOf (m + 1) * multiplicity 2 (m + 1) ≤ 31 := by
      have h := sum_wOf_multiplicity_le (B + 1)
      rw [Finset.sum_range_succ'] at h
      have h0 : wOf 0 * multiplicity 2 0 = 0 := by
        simp [multiplicity_zero_right]
      rw [h0] at h
      linarith
    calc (∑ m ∈ Finset.range B, wOf (m + 1) * (sOf (m + 1) + 1 : ℕ)) + 1
        ≤ 1 + ∑ m ∈ Finset.range B,
            (3 * wOf (m + 1)
              + wOf (m + 1) * multiplicity 2 (m + 1)) := by
          have hle2 : ∑ m ∈ Finset.range B,
                wOf (m + 1) * (sOf (m + 1) + 1 : ℕ)
              ≤ ∑ m ∈ Finset.range B,
                (3 * wOf (m + 1)
                  + wOf (m + 1) * multiplicity 2 (m + 1)) :=
            Finset.sum_le_sum (fun m _ => hbound m)
          linarith
      _ = 1 + 3 * ∑ m ∈ Finset.range B, wOf (m + 1)
            + ∑ m ∈ Finset.range B,
                wOf (m + 1) * multiplicity 2 (m + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
      _ ≤ 125 := by linarith [hsum1, hsum2]

/-- Weighted occupation: `sum_{m<B} (31/32)^m * 4 (sOf m + 1)
<= 500` (true value `422.4` over `m >= 1`). -/
theorem sum_wOf_occupation_le (B : ℕ) :
    ∑ m ∈ Finset.range B, wOf m * (4 * (sOf m + 1 : ℕ)) ≤ 500 := by
  have h := sum_wOf_sOf_le B
  have hcong : ∑ m ∈ Finset.range B, wOf m * (4 * (sOf m + 1 : ℕ))
      = 4 * ∑ m ∈ Finset.range B, wOf m * (sOf m + 1 : ℕ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring
  rw [hcong]
  linarith

/-- Finite telescoping for a contracting potential with additive
terms: `Phi (j+1) <= theta * Phi j + a j`, `0 <= theta <= 1`,
nonnegative data, gives `Phi N <= Phi 0 + sum a`.  The
contraction hypothesis is load-bearing: for `theta > 1` the
conclusion fails already at `N = 2`, `a = 0`, `Phi 0 = 1`. -/
theorem telescope_le {Φ a : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hΦ0 : 0 ≤ Φ 0) (ha : ∀ j, 0 ≤ a j) :
    ∀ N : ℕ, (∀ j < N, Φ (j + 1) ≤ θ * Φ j + a j) →
      Φ N ≤ Φ 0 + ∑ j ∈ Finset.range N, a j := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hstep
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hstep j (by omega))
    have h2 := hstep N (by omega)
    have hsum : 0 ≤ ∑ j ∈ Finset.range N, a j :=
      Finset.sum_nonneg (fun j _ => ha j)
    have hθΦ : θ * Φ N ≤ Φ 0 + ∑ j ∈ Finset.range N, a j := by
      calc θ * Φ N ≤ θ * (Φ 0 + ∑ j ∈ Finset.range N, a j) :=
            mul_le_mul_of_nonneg_left h1 hθ0
        _ ≤ Φ 0 + ∑ j ∈ Finset.range N, a j := by
            have hnn : 0 ≤ Φ 0 + ∑ j ∈ Finset.range N, a j := by
              linarith
            nlinarith [hθ1, hnn, hθ0]
    linarith

/-- Grade-0 entry jump: odd intercept jumps to grade `1` under
either letter, with `sqrt L' <= sqrt (|b|/2) + sqrt (1/6)`. -/
theorem entry_jump {p : ℕ} (hp : p ≤ 1) {b : ℤ} (hb : ¬ Even b) :
    gradeNext 0 p b = 1 ∧
      Real.sqrt (Lval 1 (interceptNext 0 p b))
        ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6) := by
  interval_cases p
  · have hq : qOf 0 b = 1 := by simp [qOf, hb]
    have hg : gradeNext 0 0 b = 1 := by
      unfold gradeNext
      simp [refl, hq]
    refine ⟨hg, ?_⟩
    have h := Lval_next_p0 0 b
    rw [hg] at h
    have hL : Lval 0 b = |(b : ℝ)| := by simp [Lval]
    rw [hL] at h
    calc Real.sqrt (Lval 1 (interceptNext 0 0 b))
        ≤ Real.sqrt (|(b : ℝ)| / 2 + 1 / 6) := Real.sqrt_le_sqrt h
      _ ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6) :=
          sqrt_add_le' (by positivity) (by norm_num)
  · have hq : qOf 1 b = 0 := by simp [qOf, hb]
    have hrefl : refl 0 1 b := ⟨rfl, rfl, hq⟩
    have hg : gradeNext 0 1 b = 1 := by
      unfold gradeNext
      rw [ite_eq_left hrefl]
    refine ⟨hg, ?_⟩
    have h2 := two_mul_interceptNext (m := 0) (p := 1) (by norm_num) b
    rw [ite_eq_left hrefl] at h2
    have hle : |(interceptNext 0 1 b : ℝ)| ≤ (3 * |(b : ℝ)| + 1) / 2 := by
      have h : (2 : ℝ) * interceptNext 0 1 b = 1 - 3 * b := by
        have hh := congrArg (fun z : ℤ => (z : ℝ)) h2
        push_cast at hh
        linarith
      have hle : |(2 : ℝ) * interceptNext 0 1 b|
          ≤ 3 * |(b : ℝ)| + 1 := by
        rw [h]
        calc |(1 : ℝ) - 3 * b| ≤ |(1 : ℝ)| + |3 * (b : ℝ)| :=
              abs_sub _ _
          _ = 3 * |(b : ℝ)| + 1 := by simp [abs_mul]; ring
      rw [abs_mul] at hle
      norm_num at hle ⊢
      linarith
    have hL : Lval 1 (interceptNext 0 1 b) ≤ |(b : ℝ)| / 2 + 1 / 6 := by
      unfold Lval
      simp only [pow_one]
      calc |(interceptNext 0 1 b : ℝ)| / (3 : ℝ)
          ≤ ((3 * |(b : ℝ)| + 1) / 2) / 3 :=
            div_mono_right hle (by norm_num)
        _ = |(b : ℝ)| / 2 + 1 / 6 := by ring
    calc Real.sqrt (Lval 1 (interceptNext 0 1 b))
        ≤ Real.sqrt (|(b : ℝ)| / 2 + 1 / 6) := Real.sqrt_le_sqrt hL
      _ ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6) :=
          sqrt_add_le' (by positivity) (by norm_num)

/-- Grade-0 holding: even intercept stays at grade `0`, intercept
halves (`p = 0`) or triples-then-halves (`p = 1`), and the
fiber average of `sqrt |b'|` is exactly `theta * sqrt |b|`. -/
theorem holding_grade_zero {b : ℤ} (hb : Even b) :
    gradeNext 0 0 b = 0 ∧ gradeNext 0 1 b = 0 ∧
      2 * interceptNext 0 0 b = b ∧
      2 * interceptNext 0 1 b = 3 * b ∧
      (Real.sqrt |(interceptNext 0 0 b : ℝ)| +
        Real.sqrt |(interceptNext 0 1 b : ℝ)|) / 2
        = (1 + Real.sqrt 3) / (2 * Real.sqrt 2) * Real.sqrt |(b : ℝ)| := by
  have hq0 : qOf 0 b = 0 := by simp [qOf, hb]
  have hq1 : qOf 1 b = 1 := by simp [qOf, hb]
  have hg0 : gradeNext 0 0 b = 0 := by
    unfold gradeNext
    simp [refl, hq0]
  have hg1 : gradeNext 0 1 b = 0 := by
    unfold gradeNext
    simp [refl, hq1]
  have h20 := two_mul_interceptNext (m := 0) (p := 0) (by norm_num) b
  have h21 := two_mul_interceptNext (m := 0) (p := 1) (by norm_num) b
  have hnr0 : ¬ refl 0 0 b := by rintro ⟨-, h, -⟩; omega
  have hnr1 : ¬ refl 0 1 b := by
    rintro ⟨-, -, h⟩
    rw [hq1] at h
    omega
  rw [ite_eq_right hnr0, hq0, hg0] at h20
  rw [ite_eq_right hnr1, hq1, hg1] at h21
  simp at h20 h21
  refine ⟨hg0, hg1, h20, h21, ?_⟩
  have hb0 : |(interceptNext 0 0 b : ℝ)| = |(b : ℝ)| / 2 := by
    have h : (2 : ℝ) * interceptNext 0 0 b = b := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) h20
      push_cast at hh
      linarith
    rw [← h]
    simp
  have hb1 : |(interceptNext 0 1 b : ℝ)| = 3 * |(b : ℝ)| / 2 := by
    have h : (2 : ℝ) * interceptNext 0 1 b = 3 * b := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) h21
      push_cast at hh
      linarith
    have h2 : |(2 : ℝ) * interceptNext 0 1 b| = |3 * (b : ℝ)| := by
      rw [h]
    simp [abs_mul] at h2
    linarith
  rw [hb0, hb1]
  have hnn : 0 ≤ |(b : ℝ)| := abs_nonneg _
  rw [Real.sqrt_div hnn, show (3 * |(b : ℝ)| / 2)
      = (3 / 2) * |(b : ℝ)| by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3 / 2),
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
  field_simp

/-- Return assembly: entry potential at most `sqrt (D/2) + 12`
(skeleton `C_first = 11.86`, rounded up) plus additive drift
terms summing to at most `0.487 * 500` (weighted occupation)
gives terminal potential at most `sqrt (D/2) + 256`.
Conditional on those two inputs; `256` is sufficient, not
sharp (`12 + 0.487 * 500 = 255.5`). -/
theorem return_drift_le {Φ a : ℕ → ℝ} {D : ℝ} {N : ℕ}
    (hΦ0 : 0 ≤ Φ 0) (ha : ∀ j, 0 ≤ a j)
    (hstep : ∀ j < N, Φ (j + 1) ≤ 0.9972 * Φ j + a j)
    (hentry : Φ 0 ≤ Real.sqrt (D / 2) + 12)
    (hadd : ∑ j ∈ Finset.range N, a j ≤ 0.487 * 500) :
    Φ N ≤ Real.sqrt (D / 2) + 256 := by
  have h := telescope_le (θ := 0.9972) (by norm_num) (by norm_num)
    hΦ0 ha N hstep
  linarith

/-- Pointwise log-potential bound: `log (1 + V^2) <= 2 log (1 + V)`
for `V >= 0` (the `Psi^*` step of the skeleton; equality iff
`V = 0`). -/
theorem log_one_add_sq_le {V : ℝ} (hV : 0 ≤ V) :
    Real.log (1 + V ^ 2) ≤ 2 * Real.log (1 + V) := by
  have h : 1 + V ^ 2 ≤ (1 + V) ^ 2 := by nlinarith
  calc Real.log (1 + V ^ 2) ≤ Real.log ((1 + V) ^ 2) :=
        Real.log_le_log (by positivity) h
    _ = 2 * Real.log (1 + V) := by
        rw [Real.log_pow]; norm_num

/-- Two-point Jensen for `log (1 + ·)` (finite fiber average step;
equality iff `x = y`). -/
theorem log_one_add_midpoint {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.log (1 + x) + Real.log (1 + y)) / 2
      ≤ Real.log (1 + (x + y) / 2) := by
  have hprod : (1 + x) * (1 + y) ≤ (1 + (x + y) / 2) ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have hlog : Real.log ((1 + x) * (1 + y))
      ≤ 2 * Real.log (1 + (x + y) / 2) := by
    calc Real.log ((1 + x) * (1 + y))
        ≤ Real.log ((1 + (x + y) / 2) ^ 2) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * Real.log (1 + (x + y) / 2) := by
          rw [Real.log_pow]; norm_num
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  linarith

/-- Log drift at large grade-0 difference: for `D >= 2 * 10^6`,
`2 log (1 + sqrt (D/2) + 256) <= log (1 + D) - 1/10`, i.e. the
return bound `V* <= sqrt (D/2) + 256` of stage 4 gives
`Psi^* <= Psi (D) - 1/10` after Jensen.  The threshold
`2 * 10^6` is sufficient, not sharp (exact root of the
difference `= 1/10` is `D ≈ 1.108 * 10^6`; at `D = 10^6` the
difference is `≈ 0.073 < 1/10`). -/
theorem log_drift_large {D : ℝ} (hD : 2000000 ≤ D) :
    2 * Real.log (1 + Real.sqrt (D / 2) + 256)
      ≤ Real.log (1 + D) - 1 / 10 := by
  set A : ℝ := 1 + Real.sqrt (D / 2) + 256 with hA
  have hApos : 0 < A := by
    rw [hA]; positivity
  have ht : (1414 : ℝ) ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have htsq : Real.sqrt D ^ 2 = D :=
    Real.sq_sqrt (by linarith)
  have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hsqrt : Real.sqrt (D / 2) ≤ 0.72 * Real.sqrt D := by
    rw [Real.sqrt_div (by linarith : (0:ℝ) ≤ D)]
    have h1 : Real.sqrt D / Real.sqrt 2 ≤ Real.sqrt D / 1.4 := by
      apply div_le_div_of_nonneg_left (Real.sqrt_nonneg D)
        (by norm_num) hsqrt2
    have h2 : Real.sqrt D / 1.4 ≤ 0.72 * Real.sqrt D := by
      have hnn := Real.sqrt_nonneg D
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.4)]
      nlinarith
    linarith
  have hA2 : A ^ 2 ≤ 0.9 * (1 + D) := by
    have hAle : A ≤ 257 + 0.72 * Real.sqrt D := by
      rw [hA]; linarith [hsqrt]
    have hsq : A ^ 2 ≤ (257 + 0.72 * Real.sqrt D) ^ 2 := by
      apply pow_le_pow_left₀ hApos.le hAle
    have hpoly : (257 + 0.72 * Real.sqrt D) ^ 2
        ≤ 0.9 * (1 + D) := by
      nlinarith [ht, htsq, sq_nonneg (Real.sqrt D - 1414),
        Real.sqrt_nonneg D]
    linarith
  have hratio : (1:ℝ) / 10 ≤ Real.log ((1 + D) / A ^ 2) := by
    have hpos : 0 < (1 + D) / A ^ 2 := by positivity
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : ((1 + D) / A ^ 2)⁻¹ ≤ 0.9 := by
      rw [inv_div, div_le_iff₀ (by linarith : (0:ℝ) < 1 + D)]
      nlinarith [hA2]
    linarith
  have hdecomp : Real.log ((1 + D) / A ^ 2)
      = Real.log (1 + D) - 2 * Real.log A := by
    rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
    norm_num
  linarith

/-- Small-difference return potential bound: for `0 <= D <=
2 * 10^6`, `2 log (1 + sqrt (D/2) + 256) <= 15` (exact value at
`D = 2 * 10^6` is `≈ 14.273`, so `15` is sufficient, not sharp). -/
theorem log_return_small {D : ℝ} (hD0 : 0 ≤ D)
    (hD : D ≤ 2000000) :
    2 * Real.log (1 + Real.sqrt (D / 2) + 256) ≤ 15 := by
  have hsqrt : Real.sqrt (D / 2) ≤ 1000 := by
    have h1 : Real.sqrt (D / 2) ≤ Real.sqrt 1000000 :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (1000000 : ℝ) = 1000 := by
      rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  have harg : 1 + Real.sqrt (D / 2) + 256 ≤ 1257 := by linarith
  have hlog : Real.log (1 + Real.sqrt (D / 2) + 256) ≤ 7.5 := by
    have hmono : Real.log (1 + Real.sqrt (D / 2) + 256)
        ≤ Real.log 1257 :=
      Real.log_le_log (by positivity) harg
    have h1257 : Real.log (1257 : ℝ) ≤ 7.5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsq : (1257 : ℝ) ^ 2 ≤ (Real.exp 7.5) ^ 2 := by
        have hexp15 : (Real.exp 7.5) ^ 2 = Real.exp 1 ^ 15 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        rw [hexp15]
        have he := Real.exp_one_gt_d9
        have hpow : (2.7182818283 : ℝ) ^ 15 ≤ Real.exp 1 ^ 15 :=
          pow_le_pow_left₀ (by norm_num) he.le 15
        have hnum : (1257 : ℝ) ^ 2 ≤ 2.7182818283 ^ 15 := by
          norm_num
        linarith
      have hnn : (0:ℝ) ≤ Real.exp 7.5 := Real.exp_nonneg _
      nlinarith [hsq, hnn]
    linarith
  linarith

/-- One step of the merger state `(grade, intercept)` under lower
letter `p`. -/
def stepState (s : ℕ × ℤ) (p : ℕ) : ℕ × ℤ :=
  (gradeNext s.1 p s.2, interceptNext s.1 p s.2)

/-- Run a word of lower letters through the merger state. -/
def runWord : List ℕ → ℕ × ℤ → ℕ × ℤ
  | [], s => s
  | p :: w, s => runWord w (stepState s p)

theorem runWord_append (w₁ w₂ : List ℕ) (s : ℕ × ℤ) :
    runWord (w₁ ++ w₂) s = runWord w₂ (runWord w₁ s) := by
  induction w₁ generalizing s with
  | nil => rfl
  | cons p w ih => exact ih (stepState s p)

theorem stepState_zero_even {b : ℤ} (hb : Even b) :
    stepState (0, b) 0 = (0, b / 2) := by
  have hq : qOf 0 b = 0 := by simp [qOf, hb]
  have hg : gradeNext 0 0 b = 0 := by
    unfold gradeNext; simp [refl, hq]
  have h2 := two_mul_interceptNext (m := 0) (p := 0) (by norm_num) b
  have hnr : ¬ refl 0 0 b := by rintro ⟨-, h, -⟩; omega
  rw [ite_eq_right hnr, hq, hg] at h2
  simp at h2
  unfold stepState
  simp only []
  rw [hg]
  congr 1
  omega

theorem stepState_zero_odd {b : ℤ} (hb : ¬ Even b) :
    stepState (0, b) 0 = (1, (3 * b + 1) / 2) := by
  have hq : qOf 0 b = 1 := by simp [qOf, hb]
  have hg : gradeNext 0 0 b = 1 := by
    unfold gradeNext; simp [refl, hq]
  have h2 := two_mul_interceptNext (m := 0) (p := 0) (by norm_num) b
  have hnr : ¬ refl 0 0 b := by rintro ⟨-, h, -⟩; omega
  rw [ite_eq_right hnr, hq, hg] at h2
  simp at h2
  unfold stepState
  simp only []
  rw [hg]
  congr 1
  omega

theorem stepState_one_even {b : ℤ} (hb : Even b) :
    stepState (1, b) 0 = (1, b / 2) := by
  have hq : qOf 0 b = 0 := by simp [qOf, hb]
  have hg : gradeNext 1 0 b = 1 := by
    unfold gradeNext; simp [refl, hq]
  have h2 := two_mul_interceptNext (m := 1) (p := 0) (by norm_num) b
  have hnr : ¬ refl 1 0 b := by rintro ⟨h, -, -⟩; omega
  rw [ite_eq_right hnr, hq, hg] at h2
  simp at h2
  unfold stepState
  simp only []
  rw [hg]
  congr 1
  omega

theorem stepState_one_odd {b : ℤ} (hb : ¬ Even b) :
    stepState (1, b) 1 = (0, (b - 1) / 2) := by
  have hq : qOf 1 b = 0 := by simp [qOf, hb]
  have hg : gradeNext 1 1 b = 0 := by
    unfold gradeNext; simp [refl, hq]
  have h2 := two_mul_interceptNext (m := 1) (p := 1) (by norm_num) b
  have hnr : ¬ refl 1 1 b := by rintro ⟨h, -, -⟩; omega
  rw [ite_eq_right hnr, hq, hg] at h2
  simp at h2
  unfold stepState
  simp only []
  rw [hg]
  congr 1
  omega

theorem runWord_replicate_zero_zero (u : ℕ) (d : ℤ) :
    runWord (List.replicate u 0) (0, (2 : ℤ) ^ u * d) = (0, d) := by
  induction u with
  | zero => simp [runWord]
  | succ u ih =>
    have hstep : stepState (0, (2 : ℤ) ^ (u + 1) * d) 0
        = (0, (2 : ℤ) ^ u * d) := by
      have hev : Even ((2 : ℤ) ^ (u + 1) * d) := by
        rw [pow_succ]
        exact ⟨2 ^ u * d, by ring⟩
      rw [stepState_zero_even hev]
      congr 1
      rw [pow_succ, show (2 : ℤ) ^ u * 2 * d = ((2 : ℤ) ^ u * d) * 2 by ring,
        Int.mul_ediv_cancel _ (by norm_num)]
    show runWord (0 :: List.replicate u 0) _ = _
    rw [runWord, hstep]
    exact ih

theorem runWord_replicate_zero_one (v : ℕ) (c₀ : ℤ) :
    runWord (List.replicate v 0) (1, (2 : ℤ) ^ v * c₀) = (1, c₀) := by
  induction v with
  | zero => simp [runWord]
  | succ v ih =>
    have hstep : stepState (1, (2 : ℤ) ^ (v + 1) * c₀) 0
        = (1, (2 : ℤ) ^ v * c₀) := by
      have hev : Even ((2 : ℤ) ^ (v + 1) * c₀) := by
        rw [pow_succ]
        exact ⟨2 ^ v * c₀, by ring⟩
      rw [stepState_one_even hev]
      congr 1
      rw [pow_succ, show (2 : ℤ) ^ v * 2 * c₀ = ((2 : ℤ) ^ v * c₀) * 2 by ring,
        Int.mul_ediv_cancel _ (by norm_num)]
    show runWord (0 :: List.replicate v 0) _ = _
    rw [runWord, hstep]
    exact ih

/-- Absorption trial: for every nonzero grade-0 intercept `b`
with `|b| <= 2 * 10^6` there is a forced lower-letter word of
length at most `23` returning to grade `0` with strictly smaller
`|intercept|` (absorption `b' = 0` included).  The word is the
skeleton prescription (halve to odd part, jump, halve, return),
except `b = -1`, where the skeleton prescription returns `-1`
(no decrease; exact-checked unique failure for `|b| <= 2 * 10^6`)
and the word `[1, 0, 1]` absorbs instead.  Length `23` is
attained (`b = 2^20`), so the bound is sharp and the trial
success probability input is `2^(-23)`, improving the skeleton's
`2^(-24)`. -/
theorem trial_word_exists {b : ℤ} (hb : b ≠ 0)
    (habs : b.natAbs ≤ 2000000) :
    ∃ w b', w.length ≤ 23 ∧ runWord w (0, b) = (0, b')
      ∧ b'.natAbs < b.natAbs ∧ ∀ p ∈ w, p ≤ 1 := by
  by_cases hsmall : b = 1 ∨ b = 3 ∨ b = -3 ∨ b = -1
  · rcases hsmall with rfl | rfl | rfl | rfl
    · exact ⟨[0, 0, 1], 0, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨[0, 1], 2, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨[0, 0, 0, 1], -1, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨[1, 0, 1], 0, by norm_num, by decide, by decide, by decide⟩
  push_neg at hsmall
  obtain ⟨hb1, hb3, hbm3, hbm1⟩ := hsmall
  obtain ⟨u, dnat, hdodd, hbabs_eq⟩ :=
    Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hb)
  set d : ℤ := if 0 ≤ b then (dnat : ℤ) else -(dnat : ℤ) with hd
  have hdabs : d.natAbs = dnat := by
    rw [hd]; split_ifs <;> simp
  have hdodd' : Odd d := by
    rw [hd]; split_ifs
    · exact ⟨(dnat - 1) / 2, by
        obtain ⟨k, hk⟩ := hdodd; omega⟩
    · obtain ⟨k, hk⟩ := hdodd
      exact ⟨-k - 1, by omega⟩
  have hb_eq : b = (2 : ℤ) ^ u * d := by
    have h1 : b.natAbs = ((2 : ℤ) ^ u * d).natAbs := by
      rw [Int.natAbs_mul, hdabs]
      simp [hbabs_eq]
    by_cases hbnn : 0 ≤ b
    · apply (Int.natAbs_inj_of_nonneg_of_nonneg hbnn ?_).mp h1
      have hdnn : 0 ≤ d := by
        rw [hd, if_pos hbnn]; positivity
      positivity
    · push_neg at hbnn
      apply (Int.natAbs_inj_of_nonpos_of_nonpos hbnn.le ?_).mp h1
      have hdnp : d ≤ 0 := by
        rw [hd, if_neg (not_le.mpr hbnn)]
        simp
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdnp
  have hdpos : 1 ≤ dnat := hdodd.pos
  set c : ℤ := (3 * d + 1) / 2 with hc
  have h2c : 2 * c = 3 * d + 1 := by
    rw [hc]
    obtain ⟨k, hk⟩ := hdodd'
    omega
  have hcne : c ≠ 0 := by
    intro h; rw [h] at h2c; omega
  obtain ⟨v, c0nat, hc0odd, hcabs_eq⟩ :=
    Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hcne)
  set c₀ : ℤ := if 0 ≤ c then (c0nat : ℤ) else -(c0nat : ℤ) with hc0
  have hc0abs : c₀.natAbs = c0nat := by
    rw [hc0]; split_ifs <;> simp
  have hc0odd' : Odd c₀ := by
    rw [hc0]; split_ifs
    · obtain ⟨k, hk⟩ := hc0odd
      exact ⟨k, by omega⟩
    · obtain ⟨k, hk⟩ := hc0odd
      exact ⟨-k - 1, by omega⟩
  have hc_eq : c = (2 : ℤ) ^ v * c₀ := by
    have h1 : c.natAbs = ((2 : ℤ) ^ v * c₀).natAbs := by
      rw [Int.natAbs_mul, hc0abs]
      simp [hcabs_eq]
    by_cases hcnn : 0 ≤ c
    · apply (Int.natAbs_inj_of_nonneg_of_nonneg hcnn ?_).mp h1
      have hdnn : 0 ≤ c₀ := by
        rw [hc0, if_pos hcnn]; positivity
      positivity
    · push_neg at hcnn
      apply (Int.natAbs_inj_of_nonpos_of_nonpos hcnn.le ?_).mp h1
      have hdnp : c₀ ≤ 0 := by
        rw [hc0, if_neg (not_le.mpr hcnn)]
        simp
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdnp
  refine ⟨List.replicate u 0 ++ [0] ++ List.replicate v 0 ++ [1],
    (c₀ - 1) / 2, ?_, ?_, ?_, ?_⟩
  · -- length bound: 2^(u+v+1) <= 8 * 10^6 < 2^23
    have h2u : 2 ^ u ≤ b.natAbs := by
      rw [hbabs_eq]
      exact Nat.le_mul_of_pos_right _ hdpos
    have h2v : 2 ^ v ≤ c.natAbs := by
      rw [hcabs_eq]
      exact Nat.le_mul_of_pos_right _ hc0odd.pos
    have hc2 : 2 * c.natAbs ≤ 3 * dnat + 1 := by
      have h1 : (2 * c).natAbs = 2 * c.natAbs := by
        rw [Int.natAbs_mul]; rfl
      have h2 : (3 * d + 1).natAbs ≤ 3 * dnat + 1 := by
        calc (3 * d + 1).natAbs
            ≤ (3 * d).natAbs + (1 : ℤ).natAbs :=
              Int.natAbs_add_le _ _
          _ = 3 * dnat + 1 := by
              rw [Int.natAbs_mul, hdabs]; rfl
      omega
    have hpow : 2 ^ (u + v + 1) ≤ 8000000 := by
      have h1 : 2 ^ (u + v + 1) = 2 ^ u * (2 * 2 ^ v) := by
        rw [pow_add, pow_succ]; ring
      have h2 : 2 ^ u * (2 * 2 ^ v) ≤ 2 ^ u * (2 * c.natAbs) := by
        apply Nat.mul_le_mul_left
        omega
      have h3 : 2 ^ u * (2 * c.natAbs) ≤ 3 * b.natAbs + 2 ^ u := by
        have h4 : 2 ^ u * (2 * c.natAbs)
            ≤ 2 ^ u * (3 * dnat + 1) :=
          Nat.mul_le_mul_left _ hc2
        have h5 : 2 ^ u * (3 * dnat + 1)
            = 3 * b.natAbs + 2 ^ u := by
          rw [hbabs_eq]; ring
        omega
      omega
    have huv : u + v + 1 ≤ 22 := by
      by_contra h
      push_neg at h
      have hge : 2 ^ 23 ≤ 2 ^ (u + v + 1) :=
        Nat.pow_le_pow_right (by norm_num) h
      norm_num at hge
      omega
    simp [List.length_append]
    omega
  · -- run computation
    have hrun1 : runWord (List.replicate u 0) (0, b) = (0, d) := by
      rw [hb_eq]; exact runWord_replicate_zero_zero u d
    have hrun2 : runWord [0] (0, d) = (1, c) := by
      show runWord (0 :: []) (0, d) = _
      rw [runWord, stepState_zero_odd (Int.not_even_iff_odd.mpr hdodd')]
      simp [runWord, hc]
    have hrun3 : runWord (List.replicate v 0) (1, c) = (1, c₀) := by
      rw [hc_eq]; exact runWord_replicate_zero_one v c₀
    have hrun4 : runWord [1] (1, c₀) = (0, (c₀ - 1) / 2) := by
      show runWord (1 :: []) (1, c₀) = _
      rw [runWord,
        stepState_one_odd (Int.not_even_iff_odd.mpr hc0odd')]
      simp [runWord]
    calc runWord (List.replicate u 0 ++ [0]
          ++ List.replicate v 0 ++ [1]) (0, b)
        = runWord [1] (runWord (List.replicate v 0)
            (runWord [0] (runWord (List.replicate u 0) (0, b)))) := by
          rw [runWord_append, runWord_append, runWord_append]
      _ = (0, (c₀ - 1) / 2) := by
          rw [hrun1, hrun2, hrun3, hrun4]
  · -- magnitude decrease
    have hfin : 4 * ((c₀ - 1) / 2).natAbs ≤ 3 * dnat + 3 := by
      have h1 : 2 * ((c₀ - 1) / 2) = c₀ - 1 := by
        obtain ⟨k, hk⟩ := hc0odd'; omega
      have h2 : 2 * ((c₀ - 1) / 2).natAbs ≤ c0nat + 1 := by
        have ha : (2 * ((c₀ - 1) / 2)).natAbs
            = 2 * ((c₀ - 1) / 2).natAbs := by
          rw [Int.natAbs_mul]; rfl
        have hb' : (c₀ - 1).natAbs ≤ c0nat + 1 := by
          calc (c₀ - 1).natAbs
              ≤ c₀.natAbs + (-1 : ℤ).natAbs := by
                have := Int.natAbs_add_le c₀ (-1)
                simpa [sub_eq_add_neg] using this
            _ = c0nat + 1 := by rw [hc0abs]; rfl
        omega
      have h3 : c0nat ≤ c.natAbs := by
        rw [hcabs_eq]
        exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) v)
      have h4 : 2 * c.natAbs ≤ 3 * dnat + 1 := by
        have ha : (2 * c).natAbs = 2 * c.natAbs := by
          rw [Int.natAbs_mul]; rfl
        have hb' : (3 * d + 1).natAbs ≤ 3 * dnat + 1 := by
          calc (3 * d + 1).natAbs
              ≤ (3 * d).natAbs + (1 : ℤ).natAbs :=
                Int.natAbs_add_le _ _
            _ = 3 * dnat + 1 := by
                rw [Int.natAbs_mul, hdabs]; rfl
        omega
      omega
    by_cases hu : 1 ≤ u
    · have hge : 2 * dnat ≤ b.natAbs := by
        rw [hbabs_eq]
        have h2u : 2 ≤ 2 ^ u := by
          calc (2:ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
        exact Nat.mul_le_mul_right dnat h2u
      omega
    · have hu0 : u = 0 := by omega
      have hbabs_d : b.natAbs = dnat := by
        rw [hbabs_eq, hu0]; simp
      have hdge : 4 ≤ dnat := by
        by_contra h
        push_neg at h
        -- dnat odd, 1 <= dnat <= 3, b = d = ±dnat: excluded cases
        have hbd : b = d := by
          rw [hb_eq, hu0]; simp
        interval_cases dnat
        · rw [hd] at hbd
          split_ifs at hbd <;> simp at hbd <;> omega
        · omega
        · rw [hd] at hbd
          split_ifs at hbd <;> simp at hbd <;> omega
      omega

  · intro p hp
    simp only [List.mem_append, List.mem_replicate, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩) | rfl) <;> norm_num

/-- Geometric block bound: truncated survival sum
`∑_{t<T} (1-q)^t <= 1/q` for `0 < q <= 1` (sharp as
`T → ∞`). -/
theorem geom_sum_le_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - q) ^ t ≤ 1 / q := by
  have hne : (1 - q) ≠ 1 := by
    intro h; linarith
  rw [geom_sum_eq hne]
  have hnn : 0 ≤ (1 - q) ^ T :=
    pow_nonneg (by linarith) T
  have heq : ((1 - q) ^ T - 1) / (1 - q - 1)
      = (1 - (1 - q) ^ T) / q := by
    field_simp
    ring
  rw [heq, div_le_iff₀ hq0]
  have hle : (1 - (1 - q) ^ T) ≤ 1 := by linarith
  calc 1 - (1 - q) ^ T ≤ 1 := hle
    _ = 1 / q * q := by field_simp

/-- Small-epoch count from block survival: if the expected
small-epoch count is at most `D0` times the truncated survival
sum with per-block absorption probability at least `q`, it is at
most `D0 / q`.  (Skeleton stated `D0 * (1 + p0^(-D0))`; this is
the sharper `D0 / q` form.) -/
theorem small_epoch_le {Esmall q D0 : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hD0 : 0 ≤ D0) (T : ℕ)
    (h : Esmall ≤ D0 * ∑ t ∈ Finset.range T, (1 - q) ^ t) :
    Esmall ≤ D0 / q := by
  have hgeom := geom_sum_le_inv hq0 hq1 T
  have hmul : D0 * ∑ t ∈ Finset.range T, (1 - q) ^ t
      ≤ D0 * (1 / q) :=
    mul_le_mul_of_nonneg_left hgeom hD0
  rw [mul_one_div] at hmul
  linarith

/-- Large-epoch telescoping: if the log potential `Ψ >= 0`
drops by `1/10` per large epoch and rises by at most `C2` per
small epoch (step inequality supplied), then
`(1/10) * #large + Ψ N <= Ψ 0 + C2 * #small` over any finite epoch
range.  Indicators `small`, `large` are supplied as real
sequences; disjointness is encoded in the step inequality. -/
theorem large_epoch_count_le {Ψ small large : ℕ → ℝ} {C2 : ℝ}
    (hΨ : ∀ j, 0 ≤ Ψ j) :
    ∀ N : ℕ, (∀ j < N,
        Ψ (j + 1) ≤ Ψ j - (1 / 10) * large j + C2 * small j) →
      (1 / 10) * ∑ j ∈ Finset.range N, large j + Ψ N
        ≤ Ψ 0 + C2 * ∑ j ∈ Finset.range N, small j := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hstep
    have h1 := ih (fun j hj => hstep j (by omega))
    have h2 := hstep N (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdist1 : C2 * (∑ j ∈ Finset.range N, small j + small N)
        = C2 * ∑ j ∈ Finset.range N, small j + C2 * small N := by
      ring
    have hdist2 : (1 / 10 : ℝ)
          * (∑ j ∈ Finset.range N, large j + large N)
        = (1 / 10) * ∑ j ∈ Finset.range N, large j
          + (1 / 10) * large N := by
      ring
    rw [hdist1, hdist2]
    linarith [h1, h2]

/-- Epoch total assembly: small epochs at most `D0 / q` and the
large-epoch inequality with `C2 = 15` give total expected epochs
at most `D0 / q + 10 * Ψ0 + 150 * (D0 / q)`. -/
theorem epoch_total_le {Esmall Elarge Ψ0 q D0 : ℝ}
    (hsmall : Esmall ≤ D0 / q)
    (hlarge : (1 / 10) * Elarge ≤ Ψ0 + 15 * Esmall) :
    Esmall + Elarge ≤ D0 / q + 10 * Ψ0 + 150 * (D0 / q) := by
  have hmul : 150 * Esmall ≤ 150 * (D0 / q) :=
    mul_le_mul_of_nonneg_left hsmall (by norm_num)
  linarith

/-! ## Path counting over bit fibers (stage 6)

Stage 6 connects the abstract drift/occupation/epoch weights of
stages 2-5 to counting over bit fibers: a path of `N` lower letters
is a number `n < 2^N` read least-significant bit first
(`stateAfter`), fiber-average drift becomes an expectation bound
over all `2^N` paths, occupation becomes a sum of per-time path
averages, and the stage-5 trial word occupies an explicit fraction
`2^(-ell) >= 2^(-23)` of the `2^23` length-23 paths (block
survival input `q = 2^(-23)`; loose, since even intercepts halve
under the single letter `0`). -/

/-- State after `N` lower letters read from the bits of `n`,
least significant bit first.  The `2^N` numbers `n < 2^N` are
exactly the length-`N` letter paths (bit fiber). -/
def stateAfter (s : ℕ × ℤ) : ℕ → ℕ → ℕ × ℤ
  | 0, _ => s
  | N + 1, n => stateAfter (stepState s (n % 2)) N (n / 2)

/-- Splitting the length-`N+1` fiber by the first letter. -/
theorem sum_stateAfter_succ (f : ℕ × ℤ → ℝ) (s : ℕ × ℤ) (N : ℕ) :
    ∑ n ∈ Finset.range (2 ^ (N + 1)), f (stateAfter s (N + 1) n)
      = ∑ k ∈ Finset.range (2 ^ N),
          f (stateAfter (stepState s 0) N k)
        + ∑ k ∈ Finset.range (2 ^ N),
          f (stateAfter (stepState s 1) N k) := by
  have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
  have hbij : ∑ n ∈ Finset.range (2 ^ (N + 1)),
        f (stateAfter s (N + 1) n)
      = ∑ pk ∈ Finset.range 2 ×ˢ Finset.range (2 ^ N),
          f (stateAfter (stepState s pk.1) N pk.2) := by
    apply Finset.sum_nbij' (fun n => (n % 2, n / 2))
      (fun pk => 2 * pk.2 + pk.1)
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_product, Finset.mem_range]
      constructor
      · omega
      · omega
    · intro pk hpk
      simp only [Finset.mem_product, Finset.mem_range] at hpk
      simp only [Finset.mem_range]
      omega
    · intro n hn
      omega
    · intro pk hpk
      simp only [Finset.mem_product, Finset.mem_range] at hpk
      obtain ⟨h1, -⟩ := hpk
      apply Prod.ext <;> dsimp only <;> omega
    · intro n hn
      rfl
  rw [hbij, Finset.sum_product]
  norm_num [Finset.sum_range_succ]

/-- Generic tree telescoping: fiber-average drift
`Phi(step 0) + Phi(step 1) <= 2 * theta * Phi + 2 * A` at every
state gives the expectation bound over all `2^N` paths, with the
exact geometric additive term `A * (1 - theta^N) / (1 - theta)`.
The constant potential `Phi = A / (1 - theta)` shows the
`A / (1 - theta)` scale is necessary for a uniform-in-`N` bound;
the bound is average-only, not per-path. -/
theorem sum_stateAfter_le {Φ : ℕ × ℤ → ℝ} {θ A : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdrift : ∀ s, Φ (stepState s 0) + Φ (stepState s 1)
      ≤ 2 * θ * Φ s + 2 * A) :
    ∀ (N : ℕ) (s : ℕ × ℤ),
      ∑ k ∈ Finset.range (2 ^ N), Φ (stateAfter s N k)
        ≤ 2 ^ N * (θ ^ N * Φ s
            + A * (1 - θ ^ N) / (1 - θ)) := by
  intro N
  induction N with
  | zero =>
    intro s
    have h0 : stateAfter s 0 0 = s := rfl
    simp [h0]
  | succ N ih =>
    intro s
    rw [sum_stateAfter_succ]
    have h0 := ih (stepState s 0)
    have h1 := ih (stepState s 1)
    have hd := hdrift s
    have hθN : (0 : ℝ) ≤ θ ^ N := pow_nonneg hθ0 N
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    have hgeom : A * (1 - θ ^ (N + 1)) / (1 - θ)
        = A * (1 - θ ^ N) / (1 - θ) + A * θ ^ N := by
      field_simp
      ring
    have htarget : (2 : ℝ) ^ (N + 1)
          * (θ ^ (N + 1) * Φ s + A * (1 - θ ^ (N + 1)) / (1 - θ))
        = 2 ^ N * (θ ^ N * (2 * θ * Φ s + 2 * A)
            + 2 * (A * (1 - θ ^ N) / (1 - θ))) := by
      rw [hgeom, pow_succ, pow_succ]
      ring
    rw [htarget]
    have hsum : (∑ k ∈ Finset.range (2 ^ N),
          Φ (stateAfter (stepState s 0) N k))
        + ∑ k ∈ Finset.range (2 ^ N),
          Φ (stateAfter (stepState s 1) N k)
        ≤ 2 ^ N * (θ ^ N * (Φ (stepState s 0) + Φ (stepState s 1))
            + 2 * (A * (1 - θ ^ N) / (1 - θ))) := by
      have := add_le_add h0 h1
      have heq : (2 : ℝ) ^ N * (θ ^ N * Φ (stepState s 0)
            + A * (1 - θ ^ N) / (1 - θ))
          + 2 ^ N * (θ ^ N * Φ (stepState s 1)
            + A * (1 - θ ^ N) / (1 - θ))
          = 2 ^ N * (θ ^ N * (Φ (stepState s 0) + Φ (stepState s 1))
            + 2 * (A * (1 - θ ^ N) / (1 - θ))) := by ring
      linarith [this, heq.le]
    refine le_trans hsum ?_
    apply mul_le_mul_of_nonneg_left _ h2N.le
    have hmul : θ ^ N * (Φ (stepState s 0) + Φ (stepState s 1))
        ≤ θ ^ N * (2 * θ * Φ s + 2 * A) :=
      mul_le_mul_of_nonneg_left hd hθN
    linarith

/-- Expected occupation of a reward `I` over `N` steps, defined
by the first-letter recursion. -/
noncomputable def occExpect (I : ℕ × ℤ → ℝ) : ℕ → ℕ × ℤ → ℝ
  | 0, _ => 0
  | N + 1, s => I s + (occExpect I N (stepState s 0)
      + occExpect I N (stepState s 1)) / 2

/-- Occupation is the sum over times of the per-time path average:
the counting form of `occExpect`. -/
theorem occExpect_eq_sum (I : ℕ × ℤ → ℝ) :
    ∀ (N : ℕ) (s : ℕ × ℤ),
      occExpect I N s
        = ∑ t ∈ Finset.range N,
            (∑ k ∈ Finset.range (2 ^ t), I (stateAfter s t k))
              / 2 ^ t := by
  intro N
  induction N with
  | zero =>
    intro s
    simp [occExpect]
  | succ N ih =>
    intro s
    have hsplit : ∀ t : ℕ,
        (∑ k ∈ Finset.range (2 ^ (t + 1)),
            I (stateAfter s (t + 1) k)) / 2 ^ (t + 1)
          = ((∑ k ∈ Finset.range (2 ^ t),
                I (stateAfter (stepState s 0) t k)) / 2 ^ t
              + (∑ k ∈ Finset.range (2 ^ t),
                I (stateAfter (stepState s 1) t k)) / 2 ^ t) / 2 := by
      intro t
      rw [sum_stateAfter_succ, pow_succ]
      field_simp
    calc occExpect I (N + 1) s
        = I s + (occExpect I N (stepState s 0)
            + occExpect I N (stepState s 1)) / 2 := rfl
      _ = I s + ((∑ t ∈ Finset.range N,
              (∑ k ∈ Finset.range (2 ^ t),
                I (stateAfter (stepState s 0) t k)) / 2 ^ t)
            + ∑ t ∈ Finset.range N,
              (∑ k ∈ Finset.range (2 ^ t),
                I (stateAfter (stepState s 1) t k)) / 2 ^ t) / 2 := by
          rw [ih, ih]
      _ = ∑ t ∈ Finset.range (N + 1),
            (∑ k ∈ Finset.range (2 ^ t), I (stateAfter s t k))
              / 2 ^ t := by
          rw [Finset.sum_range_succ']
          have h0 : (∑ k ∈ Finset.range (2 ^ 0),
                I (stateAfter s 0 k)) / (2 : ℝ) ^ 0 = I s := by
            simp [stateAfter]
          rw [h0, add_comm]
          congr 1
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro t ht
          exact (hsplit t).symm

/-- Occupation bound from a reward drift: if
`Phi(step 0) + Phi(step 1) <= 2 * Phi - 2 * c * I + 2 * A` at
every state and `Phi >= 0`, then `c * occExpect I N s <= Phi s +
N * A`.  The `Phi >= 0` (terminal) input is load-bearing:
constant `Phi = -K < 0`, `I = 1`, `c = A = 1` satisfies the drift
but `occExpect = N > -K + N`. -/
theorem occExpect_le {Φ I : ℕ × ℤ → ℝ} {c A : ℝ}
    (hΦ : ∀ s, 0 ≤ Φ s)
    (hdrift : ∀ s, Φ (stepState s 0) + Φ (stepState s 1)
      ≤ 2 * Φ s - 2 * c * I s + 2 * A) :
    ∀ (N : ℕ) (s : ℕ × ℤ),
      c * occExpect I N s ≤ Φ s + N * A := by
  intro N
  induction N with
  | zero =>
    intro s
    simp [occExpect, hΦ s]
  | succ N ih =>
    intro s
    have h0 := ih (stepState s 0)
    have h1 := ih (stepState s 1)
    have hd := hdrift s
    have hocc : occExpect I (N + 1) s
        = I s + (occExpect I N (stepState s 0)
            + occExpect I N (stepState s 1)) / 2 := rfl
    rw [hocc]
    push_cast
    linarith [h0, h1, hd]

/-- Weighted drift at every grade, including grade `0` (even
intercept: exact `theta = (1 + sqrt 3) / (2 * sqrt 2) = 0.9659...`
ratio; odd intercept: entry jump).  Additive constant `0.5577`
is sufficient, not sharp: grid max excess over `0.9972 * V` is
`0.315` at `(m, b) = (3, 0)`. -/
theorem weighted_drift_all (s : ℕ × ℤ) :
    Vpot (stepState s 0).1 (stepState s 0).2
      + Vpot (stepState s 1).1 (stepState s 1).2
      ≤ 2 * 0.9972 * Vpot s.1 s.2 + 2 * 0.5577 := by
  obtain ⟨m, b⟩ := s
  simp only [stepState]
  by_cases hm : 1 ≤ m
  · have h := weighted_drift hm b
    have hw : wOf m ≤ 31 / 32 := by
      unfold wOf
      calc (31 / 32 : ℝ) ^ m ≤ (31 / 32) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        _ = 31 / 32 := by norm_num
    have h487 : 0.487 * wOf m ≤ 0.5577 := by
      have hnn : (0 : ℝ) ≤ wOf m := (wOf_pos m).le
      nlinarith [hw, hnn]
    linarith [h, h487]
  · have hm0 : m = 0 := by omega
    subst hm0
    have hV0 : Vpot 0 b = Real.sqrt |(b : ℝ)| := by
      simp [Vpot, wOf, Lval]
    by_cases hb : Even b
    · obtain ⟨hg0, hg1, -, -, havg⟩ := holding_grade_zero hb
      rw [hg0, hg1]
      have hsucc : ∀ p : ℕ, Vpot 0 (interceptNext 0 p b)
          = Real.sqrt |(interceptNext 0 p b : ℝ)| := by
        intro p
        simp [Vpot, wOf, Lval]
      rw [hsucc 0, hsucc 1, hV0]
      have htheta : (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
          ≤ 0.9972 := by
        have h3 : Real.sqrt 3 ≤ 1.74 := by
          rw [Real.sqrt_le_iff]
          constructor <;> norm_num
        have h2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt] <;> norm_num
        have h2pos : (0 : ℝ) < Real.sqrt 2 :=
          Real.sqrt_pos.mpr (by norm_num)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
        nlinarith [h3, h2, h2pos]
      have hsqrt : (0 : ℝ) ≤ Real.sqrt |(b : ℝ)| :=
        Real.sqrt_nonneg _
      nlinarith [havg.le, htheta, hsqrt,
        mul_le_mul_of_nonneg_right htheta hsqrt]
    · obtain ⟨hg0, hsqrt0⟩ := entry_jump (p := 0) (by norm_num) hb
      obtain ⟨hg1, hsqrt1⟩ := entry_jump (p := 1) (by norm_num) hb
      rw [hg0, hg1, hV0]
      have hsucc : ∀ p : ℕ,
          Real.sqrt (Lval 1 (interceptNext 0 p b))
            ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6) →
          Vpot 1 (interceptNext 0 p b)
            ≤ Real.sqrt |(b : ℝ)| / Real.sqrt 2
              + Real.sqrt (1 / 6) := by
        intro p hsqrtp
        have hw1 : wOf 1 = 31 / 32 := by simp [wOf]
        calc Vpot 1 (interceptNext 0 p b)
            = (31 / 32) * Real.sqrt (Lval 1 (interceptNext 0 p b)) := by
              simp [Vpot, hw1]
          _ ≤ Real.sqrt (Lval 1 (interceptNext 0 p b)) := by
              have hnn := Real.sqrt_nonneg (Lval 1 (interceptNext 0 p b))
              linarith
          _ ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6) := hsqrtp
          _ = Real.sqrt |(b : ℝ)| / Real.sqrt 2
              + Real.sqrt (1 / 6) := by
              rw [Real.sqrt_div (abs_nonneg _)]
      have h16 : Real.sqrt (1 / 6 : ℝ) ≤ 0.5577 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
      have hcoef : Real.sqrt |(b : ℝ)| / Real.sqrt 2
          ≤ 0.9972 * Real.sqrt |(b : ℝ)| := by
        have h2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt] <;> norm_num
        have h2pos : (0 : ℝ) < Real.sqrt 2 :=
          Real.sqrt_pos.mpr (by norm_num)
        have hsqrt : (0 : ℝ) ≤ Real.sqrt |(b : ℝ)| :=
          Real.sqrt_nonneg _
        rw [div_le_iff₀ h2pos]
        nlinarith [h2, hsqrt]
      have h0 := hsucc 0 hsqrt0
      have h1 := hsucc 1 hsqrt1
      linarith [h0, h1, h16, hcoef]

/-- Expectation bound for the weighted potential over all `2^N`
paths: average terminal `V` at most `0.9972^N * V s + 200`,
uniformly in `N` (`0.5577 / (1 - 0.9972) = 199.18... <= 200`;
`theta < 1` is load-bearing for uniformity). -/
theorem sum_stateAfter_Vpot_le (s : ℕ × ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range (2 ^ N),
        Vpot (stateAfter s N k).1 (stateAfter s N k).2)
      / 2 ^ N
      ≤ 0.9972 ^ N * Vpot s.1 s.2 + 200 := by
  have h := sum_stateAfter_le (Φ := fun t => Vpot t.1 t.2)
    (θ := 0.9972) (A := 0.5577) (by norm_num) (by norm_num)
    (fun t => weighted_drift_all t) N s
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hθN : (0.9972 : ℝ) ^ N ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hθN0 : (0 : ℝ) ≤ (0.9972 : ℝ) ^ N := by positivity
  rw [div_le_iff₀ h2N]
  have hgeom : (0.5577 : ℝ) * (1 - (0.9972 : ℝ) ^ N)
        / (1 - 0.9972) ≤ 200 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 0.9972)]
    nlinarith [hθN, hθN0]
  have heq : ((0.9972 : ℝ) ^ N * Vpot s.1 s.2 + 200) * 2 ^ N
      = 2 ^ N * ((0.9972 : ℝ) ^ N * Vpot s.1 s.2 + 200) := by ring
  rw [heq]
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_left _ h2N.le
  linarith [hgeom]

/-- Binary code of a letter word, first letter least significant. -/
def wordCode : List ℕ → ℕ
  | [] => 0
  | p :: w => p + 2 * wordCode w

/-- Code bound for letter words; sharp at the all-ones word
(`code = 2^ell - 1`).  The letters-`<= 1` hypothesis is
load-bearing: `wordCode [2] = 2 = wordCode [0, 1]`. -/
theorem wordCode_add_one_le (w : List ℕ)
    (hw : ∀ p ∈ w, p ≤ 1) :
    wordCode w + 1 ≤ 2 ^ w.length := by
  induction w with
  | nil => simp [wordCode]
  | cons p w ih =>
    have hp : p ≤ 1 := hw p (by simp)
    have ih' := ih (fun q hq => hw q (List.mem_cons_of_mem p hq))
    simp only [wordCode, List.length_cons, pow_succ]
    omega

/-- Prefix paths: numbers whose low bits code the word `w` run
through `w` first, then continue with the remaining bits. -/
theorem stateAfter_wordCode (w : List ℕ)
    (hw : ∀ p ∈ w, p ≤ 1) (s : ℕ × ℤ) (M k : ℕ) :
    stateAfter s (w.length + M)
        (wordCode w + 2 ^ w.length * k)
      = stateAfter (runWord w s) M k := by
  induction w generalizing s with
  | nil =>
    simp [wordCode, runWord]
  | cons p w ih =>
    have hp : p ≤ 1 := hw p (by simp)
    have hw' : ∀ q ∈ w, q ≤ 1 :=
      fun q hq => hw q (List.mem_cons_of_mem p hq)
    have hlen : (p :: w).length + M = (w.length + M) + 1 := by
      simp [List.length_cons]
      omega
    have hcode : wordCode (p :: w)
          + 2 ^ (p :: w).length * k
        = p + 2 * (wordCode w + 2 ^ w.length * k) := by
      simp only [wordCode, List.length_cons, pow_succ]
      ring
    rw [hlen, hcode]
    have hmod : (p + 2 * (wordCode w + 2 ^ w.length * k)) % 2
        = p := by omega
    have hdiv : (p + 2 * (wordCode w + 2 ^ w.length * k)) / 2
        = wordCode w + 2 ^ w.length * k := by omega
    show stateAfter (stepState s
        ((p + 2 * (wordCode w + 2 ^ w.length * k)) % 2))
        (w.length + M)
        ((p + 2 * (wordCode w + 2 ^ w.length * k)) / 2) = _
    rw [hmod, hdiv, ih hw' (stepState s p)]
    rfl

/-- Block survival count: for nonzero grade-0 intercept
`|b| <= 2 * 10^6`, at least `2^(23 - ell)` of the `2^23`
length-23 paths follow the stage-5 trial word (length
`ell <= 23`) to a grade-0 state `(0, b')` with `|b'| < |b|`
and then continue freely; in particular the surviving fraction
is at least `2^(-23)` (`2^23 <= card * 2^ell`), the per-block
absorption input `q = 2^(-23)` for `small_epoch_le`.  Loose:
even `b` already halves under the single letter `0`. -/
theorem trial_block_count {b : ℤ} (hb : b ≠ 0)
    (habs : b.natAbs ≤ 2000000) :
    ∃ b' ℓ, ℓ ≤ 23 ∧ b'.natAbs < b.natAbs ∧
      2 ^ (23 - ℓ) ≤ (Finset.range (2 ^ 23) |>.filter
        (fun n => ∃ k < 2 ^ (23 - ℓ),
          stateAfter (0, b) 23 n
            = stateAfter (0, b') (23 - ℓ) k)).card ∧
      2 ^ 23 ≤ (Finset.range (2 ^ 23) |>.filter
        (fun n => ∃ k < 2 ^ (23 - ℓ),
          stateAfter (0, b) 23 n
            = stateAfter (0, b') (23 - ℓ) k)).card * 2 ^ ℓ := by
  obtain ⟨w, b', hlen, hrun, hlt, hletters⟩ :=
    trial_word_exists hb habs
  have hcode := wordCode_add_one_le w hletters
  have hprod : 2 ^ w.length * 2 ^ (23 - w.length) = 2 ^ 23 := by
    rw [← pow_add, Nat.add_sub_cancel' hlen]
  have h1 : 2 ^ (23 - w.length) ≤ (Finset.range (2 ^ 23)
      |>.filter (fun n => ∃ k < 2 ^ (23 - w.length),
        stateAfter (0, b) 23 n
          = stateAfter (0, b') (23 - w.length) k)).card := by
    have hcard : (Finset.range (2 ^ (23 - w.length))).card
        ≤ (Finset.range (2 ^ 23) |>.filter
          (fun n => ∃ k < 2 ^ (23 - w.length),
            stateAfter (0, b) 23 n
              = stateAfter (0, b') (23 - w.length) k)).card := by
      apply Finset.card_le_card_of_injOn
        (fun k => wordCode w + 2 ^ w.length * k)
      · intro k hk
        have hk' : k < 2 ^ (23 - w.length) :=
          Finset.mem_range.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have hmul : 2 ^ w.length * k
              ≤ 2 ^ w.length * (2 ^ (23 - w.length) - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hsub : 2 ^ w.length * (2 ^ (23 - w.length) - 1)
              = 2 ^ 23 - 2 ^ w.length := by
            rw [Nat.mul_sub, hprod, Nat.mul_one]
          have hc_le : 2 ^ w.length ≤ 2 ^ 23 :=
            Nat.le_of_dvd (by norm_num)
              ⟨2 ^ (23 - w.length), hprod.symm⟩
          show wordCode w + 2 ^ w.length * k < 2 ^ 23
          omega
        · refine ⟨k, hk', ?_⟩
          have h23 : 23 = w.length + (23 - w.length) := by omega
          conv_lhs => rw [h23]
          rw [stateAfter_wordCode w hletters (0, b)
            (23 - w.length) k, hrun]
      · intro k₁ _ k₂ _ heq
        have heq' : wordCode w + 2 ^ w.length * k₁
            = wordCode w + 2 ^ w.length * k₂ := heq
        have h2 : 2 ^ w.length * k₁ = 2 ^ w.length * k₂ := by
          omega
        exact Nat.mul_left_cancel (pow_pos (by norm_num) _) h2
    simpa using hcard
  refine ⟨b', w.length, hlen, hlt, h1, ?_⟩
  have hprod' : 2 ^ (23 - w.length) * 2 ^ w.length = 2 ^ 23 := by
    rw [← pow_add, Nat.sub_add_cancel hlen]
  calc 2 ^ 23 = 2 ^ (23 - w.length) * 2 ^ w.length := hprod'.symm
    _ ≤ (Finset.range (2 ^ 23) |>.filter
          (fun n => ∃ k < 2 ^ (23 - w.length),
            stateAfter (0, b) 23 n
              = stateAfter (0, b') (23 - w.length) k)).card
          * 2 ^ w.length :=
        Nat.mul_le_mul_right _ h1

/-! ## Epoch Psi step over fixed blocks (stage 7)

Stage 7 proves the `Psi` step inequality and identifies the
epoch indicators in expectation, in fixed-block form: a block is
150 consecutive lower letters (not a return-to-grade-0 epoch;
a block can end at grade `> 0`, exact witness in verify.py).
The log potential is `psiOf s = log (1 + Vpot^2)`, which at
grade `0` is exactly the skeleton `Psi (D) = log (1 + D)`,
`D = |b|`.  A block start is *large* if `Vpot^2 >= 2 * 10^6`
(at grade `0`: `|b| >= 2 * 10^6`, the stage-5 threshold) and
*small* otherwise.  Over one block, Jensen (concavity of `log`)
plus the stage-6 average-`V` bound give, for every start state,

  `E[psiOf after block] <= psiOf s - (1/10) largeInd s
                              + 15 smallInd s`,

and telescoping over `J` consecutive blocks identifies the
expected large/small block counts along paths.  Constants are
sufficient, not sharp: block length 150 (124 is the exact
minimum for `0.9972^N <= 1/sqrt 2`), drop `1/10` (exact drop at
the threshold is `0.236`, tending to `log 2`), small bound `15`
(exact `14.273`).  The bound is average-only: a greedy word
maximizing `V` ends with `psi` far above `psiOf s - 1/10`
(verify.py).  No epoch total follows from this alone: the
absorbed state `(0, 0)` is small at every block, so a small-block
count bound still needs the trial/absorption input, and
assembly/transfer to `hmerger` remains. -/

/-- Log potential `Psi = log (1 + V^2)`; at grade `0`,
`V^2 = |b|`, so this is the skeleton `log (1 + D)`. -/
noncomputable def psiOf (s : ℕ × ℤ) : ℝ :=
  Real.log (1 + Vpot s.1 s.2 ^ 2)

/-- Large block-start indicator: `V^2 >= 2 * 10^6`. -/
noncomputable def largeInd (s : ℕ × ℤ) : ℝ :=
  if 2000000 ≤ Vpot s.1 s.2 ^ 2 then 1 else 0

/-- Small block-start indicator. -/
noncomputable def smallInd (s : ℕ × ℤ) : ℝ :=
  1 - largeInd s

/-- Path average of `f` after `N` letters over all `2^N` paths. -/
noncomputable def pathAvg (f : ℕ × ℤ → ℝ) (s : ℕ × ℤ) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (2 ^ N), f (stateAfter s N k)) / 2 ^ N

theorem psiOf_nonneg (s : ℕ × ℤ) : 0 ≤ psiOf s := by
  unfold psiOf
  apply Real.log_nonneg
  have h := sq_nonneg (Vpot s.1 s.2)
  linarith

theorem Vpot_zero_sq (b : ℤ) : Vpot 0 b ^ 2 = |(b : ℝ)| := by
  have h : Vpot 0 b = Real.sqrt |(b : ℝ)| := by
    simp [Vpot, wOf, Lval]
  rw [h, Real.sq_sqrt (abs_nonneg _)]

/-- At grade `0` the log potential is the skeleton `log (1 + D)`,
`D = |b|`, and large means `|b| >= 2 * 10^6`. -/
theorem psiOf_zero (b : ℤ) :
    psiOf (0, b) = Real.log (1 + |(b : ℝ)|) := by
  unfold psiOf
  simp only []
  rw [Vpot_zero_sq]

theorem largeInd_zero (b : ℤ) :
    largeInd (0, b) = if 2000000 ≤ |(b : ℝ)| then 1 else 0 := by
  unfold largeInd
  simp only []
  rw [Vpot_zero_sq]

theorem largeInd_add_smallInd (s : ℕ × ℤ) :
    largeInd s + smallInd s = 1 := by
  unfold smallInd; ring

theorem largeInd_nonneg (s : ℕ × ℤ) : 0 ≤ largeInd s := by
  unfold largeInd; split_ifs <;> norm_num

theorem smallInd_nonneg (s : ℕ × ℤ) : 0 ≤ smallInd s := by
  unfold smallInd largeInd; split_ifs <;> norm_num

/-- Finite Jensen for `log (1 + ·)` over a path fiber:
average of `log (1 + x)` is at most `log (1 + average x)`.
Equality for constant `x`; strict in general (verify.py). -/
theorem avg_log_one_add_le {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (N : ℕ) :
    (∑ i ∈ Finset.range (2 ^ N), Real.log (1 + x i)) / 2 ^ N
      ≤ Real.log (1 + (∑ i ∈ Finset.range (2 ^ N), x i) / 2 ^ N) := by
  have hM : (0 : ℝ) < 2 ^ N := by positivity
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.range (2 ^ N)) (w := fun _ => ((2 : ℝ) ^ N)⁻¹)
    (p := fun i => 1 + x i)
    (fun i _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp)
    (fun i _ => by
      simp only [Set.mem_Ioi]
      have := hx i
      linarith)
  have hL : (∑ i ∈ Finset.range (2 ^ N),
        ((2 : ℝ) ^ N)⁻¹ • Real.log (1 + x i))
      = (∑ i ∈ Finset.range (2 ^ N), Real.log (1 + x i)) / 2 ^ N := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hR : (∑ i ∈ Finset.range (2 ^ N),
        ((2 : ℝ) ^ N)⁻¹ • (1 + x i))
      = 1 + (∑ i ∈ Finset.range (2 ^ N), x i) / 2 ^ N := by
    have hsplit : (∑ i ∈ Finset.range (2 ^ N),
          ((2 : ℝ) ^ N)⁻¹ • (1 + x i))
        = (∑ i ∈ Finset.range (2 ^ N), ((2 : ℝ) ^ N)⁻¹)
          + ∑ i ∈ Finset.range (2 ^ N), ((2 : ℝ) ^ N)⁻¹ • x i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul, smul_eq_mul]
      ring
    rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [Finset.sum_div]
    congr 1
    · field_simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul, div_eq_inv_mul, mul_comm]
  rw [hL, hR] at hJ
  exact hJ

/-- Elementary contraction bound `(1 - x)^n <= 1 / (1 + n x)`
for `0 <= x <= 1` (via `(1-x)^n (1+x)^n = (1-x^2)^n <= 1` and
Bernoulli). -/
theorem pow_one_sub_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + n * x) := by
  have hpos : (0 : ℝ) < 1 + n * x := by
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg hn hx0]
  rw [le_div_iff₀ hpos]
  have hbern : 1 + (n : ℝ) * x ≤ (1 + x) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hprod : ((1 - x) * (1 + x)) ^ n ≤ 1 := by
    apply pow_le_one₀
    · nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  calc (1 - x) ^ n * (1 + n * x)
      ≤ (1 - x) ^ n * (1 + x) ^ n :=
        mul_le_mul_of_nonneg_left hbern
          (pow_nonneg (by linarith) n)
    _ = ((1 - x) * (1 + x)) ^ n := by rw [mul_pow]
    _ ≤ 1 := hprod

/-- Block contraction: `0.9972^150 <= 1 / sqrt 2`.  The exact
minimum block length for this is 124 (verify.py); 150 is chosen
so the elementary bound above suffices. -/
theorem pow9972_150_le : (0.9972 : ℝ) ^ 150 ≤ 1 / Real.sqrt 2 := by
  have h := pow_one_sub_le_inv (x := 0.0028) (by norm_num)
    (by norm_num) 150
  have h1 : (1 : ℝ) - 0.0028 = 0.9972 := by norm_num
  rw [h1] at h
  refine le_trans h ?_
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ≤ Real.sqrt (1.42 ^ 2) :=
    Real.sqrt_le_sqrt (by norm_num)
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.42)] at h2
  exact le_trans h2 (by norm_num)

set_option maxRecDepth 8192 in
/-- Psi step over one fixed 150-letter block, for every start
state: expected `psiOf` after the block drops by `1/10` from a
large start and is at most `psiOf s + 15` from a small start.
Average-only, constants sufficient not sharp (see header). -/
theorem psi_block_step (s : ℕ × ℤ) :
    pathAvg psiOf s 150
      ≤ psiOf s - (1 / 10) * largeInd s + 15 * smallInd s := by
  set V := Vpot s.1 s.2 with hVdef
  have hV : 0 ≤ V := Vpot_nonneg s.1 s.2
  -- average V and average log after the block, abstracted
  generalize hAdef : (∑ k ∈ Finset.range (2 ^ 150),
      Vpot (stateAfter s 150 k).1 (stateAfter s 150 k).2) / 2 ^ 150
    = A
  generalize hBdef : (∑ k ∈ Finset.range (2 ^ 150),
      Real.log (1 + Vpot (stateAfter s 150 k).1
        (stateAfter s 150 k).2)) / 2 ^ 150 = B
  have havgV : A ≤ V / Real.sqrt 2 + 256 := by
    have h : A ≤ (0.9972 : ℝ) ^ 150 * V + 200 := by
      rw [← hAdef]
      exact sum_stateAfter_Vpot_le s 150
    have hcoef : (0.9972 : ℝ) ^ 150 * V ≤ V / Real.sqrt 2 := by
      have hcoef' := mul_le_mul_of_nonneg_right pow9972_150_le hV
      rw [div_eq_mul_one_div, mul_comm V]
      exact hcoef'
    calc A ≤ (0.9972 : ℝ) ^ 150 * V + 200 := h
      _ ≤ V / Real.sqrt 2 + 256 := by linarith [hcoef]
  have hAnn : 0 ≤ A := by
    rw [← hAdef]
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun k _ => Vpot_nonneg _ _)
  -- average psi <= 2 log (1 + average V)
  have havgPsi : pathAvg psiOf s 150
      ≤ 2 * Real.log (1 + V / Real.sqrt 2 + 256) := by
    have hpoint : ∀ k : ℕ, psiOf (stateAfter s 150 k)
        ≤ 2 * Real.log (1 + Vpot (stateAfter s 150 k).1
            (stateAfter s 150 k).2) := by
      intro k
      unfold psiOf
      exact log_one_add_sq_le (Vpot_nonneg _ _)
    have hsum : pathAvg psiOf s 150 ≤ 2 * B := by
      unfold pathAvg
      rw [← hBdef, ← mul_div_assoc, Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun k _ => hpoint k)
    have hJ : B ≤ Real.log (1 + A) := by
      rw [← hBdef, ← hAdef]
      exact avg_log_one_add_le
        (x := fun k => Vpot (stateAfter s 150 k).1
          (stateAfter s 150 k).2)
        (fun k => Vpot_nonneg _ _) 150
    have hpos : (0:ℝ) < 1 + A :=
      zero_lt_one.trans_le (le_add_of_nonneg_right hAnn)
    have hle : 1 + A ≤ 1 + V / Real.sqrt 2 + 256 := by
      linarith [havgV]
    have hlogmono : Real.log (1 + A)
        ≤ Real.log (1 + V / Real.sqrt 2 + 256) :=
      Real.log_le_log hpos hle
    calc pathAvg psiOf s 150 ≤ 2 * B := hsum
      _ ≤ 2 * Real.log (1 + A) :=
          mul_le_mul_of_nonneg_left hJ (by norm_num)
      _ ≤ 2 * Real.log (1 + V / Real.sqrt 2 + 256) :=
          mul_le_mul_of_nonneg_left hlogmono (by norm_num)
  have hsqrt : Real.sqrt (V ^ 2 / 2) = V / Real.sqrt 2 := by
    rw [Real.sqrt_div (sq_nonneg V), Real.sqrt_sq hV]
  by_cases hlarge : 2000000 ≤ V ^ 2
  · have hlog := log_drift_large (D := V ^ 2) hlarge
    rw [hsqrt] at hlog
    have hind : largeInd s = 1 ∧ smallInd s = 0 := by
      have hlarge' : 2000000 ≤ Vpot s.1 s.2 ^ 2 := hlarge
      simp only [largeInd, smallInd, if_pos hlarge']
      norm_num
    rw [hind.1, hind.2]
    have hpsi : psiOf s = Real.log (1 + V ^ 2) := rfl
    rw [hpsi]
    linarith [havgPsi, hlog]
  · have hlog := log_return_small (D := V ^ 2) (sq_nonneg V)
      (le_of_not_ge hlarge)
    rw [hsqrt] at hlog
    have hind : largeInd s = 0 ∧ smallInd s = 1 := by
      have hlarge' : ¬ 2000000 ≤ Vpot s.1 s.2 ^ 2 := hlarge
      simp only [largeInd, smallInd, if_neg hlarge']
      norm_num
    rw [hind.1, hind.2]
    have hpsi := psiOf_nonneg s
    linarith [havgPsi, hlog, hpsi]

/-- Splitting a path at time `M`: the remaining `N` letters are
the high bits. -/
theorem stateAfter_add (M N : ℕ) (s : ℕ × ℤ) (n : ℕ) :
    stateAfter s (M + N) n
      = stateAfter (stateAfter s M (n % 2 ^ M)) N (n / 2 ^ M) := by
  induction M generalizing s n with
  | zero => simp [stateAfter]
  | succ M ih =>
    have hMN : M + 1 + N = (M + N) + 1 := by omega
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ]; ring
    have e1 : (n % 2 ^ (M + 1)) % 2 = n % 2 := by
      rw [hpow]
      exact Nat.mod_mod_of_dvd n ⟨2 ^ M, by ring⟩
    have e2 : (n % 2 ^ (M + 1)) / 2 = (n / 2) % 2 ^ M := by
      rw [hpow]
      exact Nat.mod_mul_right_div_self n 2 (2 ^ M)
    have e3 : n / 2 ^ (M + 1) = (n / 2) / 2 ^ M := by
      rw [hpow]
      exact (Nat.div_div_eq_div_mul n 2 (2 ^ M)).symm
    calc stateAfter s (M + 1 + N) n
        = stateAfter (stepState s (n % 2)) (M + N) (n / 2) := by
          rw [hMN]; rfl
      _ = stateAfter (stateAfter (stepState s (n % 2)) M
            ((n / 2) % 2 ^ M)) N ((n / 2) / 2 ^ M) := ih _ _
      _ = stateAfter (stateAfter s (M + 1) (n % 2 ^ (M + 1))) N
            (n / 2 ^ (M + 1)) := by
          rw [e3]
          congr 1
          show stateAfter (stepState s (n % 2)) M ((n / 2) % 2 ^ M)
            = stateAfter s (M + 1) (n % 2 ^ (M + 1))
          show _ = stateAfter (stepState s ((n % 2 ^ (M + 1)) % 2)) M
            ((n % 2 ^ (M + 1)) / 2)
          rw [e1, e2]

/-- Path average over `M + N` letters is the average over the
first `M` letters of the block average over the last `N`. -/
theorem pathAvg_add (f : ℕ × ℤ → ℝ) (s : ℕ × ℤ) (M N : ℕ) :
    pathAvg f s (M + N)
      = pathAvg (fun t => pathAvg f t N) s M := by
  have hpow : 2 ^ (M + N) = 2 ^ M * 2 ^ N := by rw [pow_add]
  have h2M : 0 < 2 ^ M := pow_pos (by norm_num) M
  have hsum : (∑ n ∈ Finset.range (2 ^ (M + N)),
        f (stateAfter s (M + N) n))
      = ∑ a ∈ Finset.range (2 ^ M), ∑ b ∈ Finset.range (2 ^ N),
          f (stateAfter (stateAfter s M a) N b) := by
    rw [hpow]
    symm
    rw [← Finset.sum_product']
    apply Finset.sum_nbij' (fun ab => ab.1 + 2 ^ M * ab.2)
      (fun n => (n % 2 ^ M, n / 2 ^ M))
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_range] at hab ⊢
      obtain ⟨ha, hb⟩ := hab
      calc ab.1 + 2 ^ M * ab.2 < 2 ^ M + 2 ^ M * ab.2 := by omega
        _ = 2 ^ M * (ab.2 + 1) := by ring
        _ ≤ 2 ^ M * 2 ^ N := Nat.mul_le_mul_left _ hb
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_product, Finset.mem_range]
      constructor
      · exact Nat.mod_lt _ h2M
      · apply Nat.div_lt_of_lt_mul
        exact hn
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      obtain ⟨ha, -⟩ := hab
      apply Prod.ext <;> dsimp only
      · rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt ha
      · rw [Nat.add_mul_div_left _ _ h2M, Nat.div_eq_of_lt ha]
        simp
    · intro n _
      dsimp only
      exact Nat.mod_add_div n (2 ^ M)
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      obtain ⟨ha, -⟩ := hab
      have e1 : (ab.1 + 2 ^ M * ab.2) % 2 ^ M = ab.1 := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt ha
      have e2 : (ab.1 + 2 ^ M * ab.2) / 2 ^ M = ab.2 := by
        rw [Nat.add_mul_div_left _ _ h2M, Nat.div_eq_of_lt ha]
        simp
      symm
      show f (stateAfter s (M + N) (ab.1 + 2 ^ M * ab.2)) = _
      rw [stateAfter_add, e1, e2]
  unfold pathAvg
  rw [hsum, pow_add, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [div_div, mul_comm]

theorem pathAvg_mono {f g : ℕ × ℤ → ℝ} (h : ∀ t, f t ≤ g t)
    (s : ℕ × ℤ) (N : ℕ) : pathAvg f s N ≤ pathAvg g s N := by
  unfold pathAvg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun k _ => h _)

theorem pathAvg_nonneg {f : ℕ × ℤ → ℝ} (h : ∀ t, 0 ≤ f t)
    (s : ℕ × ℤ) (N : ℕ) : 0 ≤ pathAvg f s N := by
  unfold pathAvg
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun k _ => h _)

theorem pathAvg_add_fun (f g : ℕ × ℤ → ℝ) (s : ℕ × ℤ) (N : ℕ) :
    pathAvg (fun t => f t + g t) s N
      = pathAvg f s N + pathAvg g s N := by
  unfold pathAvg
  rw [← add_div, ← Finset.sum_add_distrib]

theorem pathAvg_sub_fun (f g : ℕ × ℤ → ℝ) (s : ℕ × ℤ) (N : ℕ) :
    pathAvg (fun t => f t - g t) s N
      = pathAvg f s N - pathAvg g s N := by
  unfold pathAvg
  rw [← sub_div, ← Finset.sum_sub_distrib]

theorem pathAvg_const_mul (c : ℝ) (f : ℕ × ℤ → ℝ) (s : ℕ × ℤ)
    (N : ℕ) :
    pathAvg (fun t => c * f t) s N = c * pathAvg f s N := by
  unfold pathAvg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Expected large/small block-start indicators sum to `1` at
every block index (indicator identification in expectation). -/
theorem pathAvg_large_add_small (s : ℕ × ℤ) (N : ℕ) :
    pathAvg largeInd s N + pathAvg smallInd s N = 1 := by
  rw [← pathAvg_add_fun]
  have h : (fun t => largeInd t + smallInd t) = fun _ => 1 := by
    funext t
    exact largeInd_add_smallInd t
  rw [h]
  unfold pathAvg
  simp

/-- Epoch telescope over `J` consecutive 150-letter blocks:
`(1/10)` times the expected number of large block starts, plus
the expected terminal `psiOf`, is at most the initial `psiOf`
plus `15` times the expected number of small block starts.
This is the stage-5 `large_epoch_count_le` with the indicators
identified as functions of the block-start state along paths.
No bound on small blocks is claimed (absorbed state `(0,0)` is
small at every block). -/
theorem epoch_block_telescope (s : ℕ × ℤ) : ∀ J : ℕ,
    (1 / 10) * ∑ j ∈ Finset.range J, pathAvg largeInd s (j * 150)
      + pathAvg psiOf s (J * 150)
      ≤ psiOf s
        + 15 * ∑ j ∈ Finset.range J, pathAvg smallInd s (j * 150) := by
  intro J
  induction J with
  | zero =>
    simp [pathAvg, stateAfter]
  | succ J ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hblock : pathAvg psiOf s ((J + 1) * 150)
        ≤ pathAvg psiOf s (J * 150)
          - (1 / 10) * pathAvg largeInd s (J * 150)
          + 15 * pathAvg smallInd s (J * 150) := by
      have hsplit : pathAvg psiOf s ((J + 1) * 150)
          = pathAvg (fun t => pathAvg psiOf t 150) s (J * 150) := by
        have heq : (J + 1) * 150 = J * 150 + 150 := by ring
        rw [heq, pathAvg_add]
      rw [hsplit]
      have hmono := pathAvg_mono
        (f := fun t => pathAvg psiOf t 150)
        (g := fun t => psiOf t - (1 / 10) * largeInd t
          + 15 * smallInd t)
        (fun t => psi_block_step t) s (J * 150)
      refine le_trans hmono ?_
      rw [pathAvg_add_fun, pathAvg_sub_fun, pathAvg_const_mul,
        pathAvg_const_mul]
    linarith [ih, hblock]

/-- Large-block count form: `(1/10) E[#large] <= psiOf s +
15 E[#small]` over any number of blocks (terminal `psiOf >= 0`
dropped).  A total epoch bound still needs a small-block bound
from the trial/absorption input. -/
theorem epoch_large_count_le (s : ℕ × ℤ) (J : ℕ) :
    (1 / 10) * ∑ j ∈ Finset.range J, pathAvg largeInd s (j * 150)
      ≤ psiOf s
        + 15 * ∑ j ∈ Finset.range J, pathAvg smallInd s (j * 150) := by
  have h := epoch_block_telescope s J
  have hnn := pathAvg_nonneg (f := psiOf) psiOf_nonneg s (J * 150)
  linarith

/-! ## Stage 8: O1 occupation (stopped excursion)

Implements the O1 audit n-56d7f9311f.  Occupation is stopped at
return to grade `0` (`occStop`) and started at grade `1`; both are
load-bearing (from grade `m` the per-grade bound is false uniformly
in the horizon, and unstopped occupation of grade `1` grows past
the bound as epochs re-enter).  Entries into grade `m` are counted
by `entryExpect` (an entry on the last step is counted even though
that visit falls outside the occupation times; the overcount is the
direction Lemma B needs) and bounded by the potential `entryPot`
(`2g` below `m`, `2m-1` at `m`, `2m` above; the `-1` is what makes
both neighbours tight).  Lemma B bounds stopped occupation by
holding-per-entry times entries, with no independence assumption.
Consequences: per-grade occupation `<= 4 (sOf m + 1)`, weighted
occupation `<= 500`, and excursion duration `<= 29 sqrt K`, all
uniform in horizon and intercept.  Constants are sufficient, not
sharp.  Still missing for `hmerger`: O2 return-drift identification,
O3 epoch count, O4 assembly; `hP` untouched. -/

/-- Stopped occupation: expected reward sum over `K` steps, stopped
(counting nothing further) once grade `0` is reached. -/
noncomputable def occStop (I : ℕ × ℤ → ℝ) : ℕ → ℕ × ℤ → ℝ
  | 0 => fun _ => 0
  | K + 1 => fun s => if s.1 = 0 then 0
      else I s + (occStop I K (stepState s 0)
        + occStop I K (stepState s 1)) / 2

/-- Indicator of grade `m`. -/
def gradeInd (m : ℕ) (s : ℕ × ℤ) : ℝ := if s.1 = m then 1 else 0

/-- Indicator that the transition `s → t` enters grade `m`. -/
def entryInd (m : ℕ) (s t : ℕ × ℤ) : ℝ :=
  if s.1 ≠ m ∧ t.1 = m then 1 else 0

/-- Expected number of entries into grade `m` over `K` steps,
stopped at grade `0`. -/
noncomputable def entryExpect (m : ℕ) : ℕ → ℕ × ℤ → ℝ
  | 0 => fun _ => 0
  | K + 1 => fun s => if s.1 = 0 then 0
      else ((entryInd m s (stepState s 0)
              + entryExpect m K (stepState s 0))
            + (entryInd m s (stepState s 1)
              + entryExpect m K (stepState s 1))) / 2

/-- Entry potential: `2g` below `m`, `2m-1` at `m` (re-entries
only), `2m` above `m`. -/
def entryPot (m g : ℕ) : ℝ :=
  if g < m then 2 * (g : ℝ)
  else if g = m then 2 * (m : ℝ) - 1
  else 2 * (m : ℝ)

/-- Probability of reaching grade `≥ B` before grade `0` within
`K` steps (first-letter recursion). -/
noncomputable def hitExpect (B : ℕ) : ℕ → ℕ × ℤ → ℝ
  | 0 => fun s => if s.1 = 0 then 0 else if B ≤ s.1 then 1 else 0
  | K + 1 => fun s => if s.1 = 0 then 0 else if B ≤ s.1 then 1
      else (hitExpect B K (stepState s 0)
        + hitExpect B K (stepState s 1)) / 2

/-- Indicator of grade at least `B` (the duration tail). -/
def tailInd (B : ℕ) (s : ℕ × ℤ) : ℝ := if B ≤ s.1 then 1 else 0

theorem holdPot_one_le (m : ℕ) (b : ℤ) : 1 ≤ holdPot m b := by
  unfold holdPot
  omega

theorem entryPot_nonneg {m g : ℕ} (hm : 1 ≤ m) : 0 ≤ entryPot m g := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg' : (0 : ℝ) ≤ g := by positivity
  unfold entryPot
  split_ifs <;> linarith

/-- One odd step of the entry potential: the two successor
potentials plus entry indicators average to at most the current
potential.  Tight at `g = m-1, m, m+1`. -/
theorem entryPot_step {m g : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) :
    ((if g ≠ m ∧ g + 1 = m then (1 : ℝ) else 0) + entryPot m (g + 1)
      + (if g ≠ m ∧ g - 1 = m then (1 : ℝ) else 0)
      + entryPot m (g - 1)) / 2 ≤ entryPot m g := by
  have e : (((g - 1 : ℕ) : ℝ)) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub hg]; norm_num
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rcases lt_trichotomy (g + 1) m with h | h | h
  · simp [entryPot, h, show g < m by omega, show g - 1 < m by omega,
      show ¬ (g ≠ m ∧ g + 1 = m) by omega,
      show ¬ (g ≠ m ∧ g - 1 = m) by omega, e] <;>
      (try split_ifs) <;> push_cast <;> first | omega | linarith
  · have h' : (g : ℝ) + 1 = m := by exact_mod_cast h
    simp [entryPot, h, show g < m by omega, show g - 1 < m by omega,
      show g ≠ m ∧ g + 1 = m from ⟨by omega, h⟩,
      show ¬ (g ≠ m ∧ g - 1 = m) by omega, e] <;>
      (try split_ifs) <;> push_cast <;> first | omega | linarith
  · rcases lt_trichotomy g m with h2 | h2 | h2
    · omega
    · have h' : (g : ℝ) = m := by exact_mod_cast h2
      have em : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm]; norm_num
      simp [entryPot, h2, show ¬ g + 1 < m by omega,
        show g + 1 ≠ m by omega, show g - 1 < m by omega,
        show ¬ (g ≠ m ∧ g + 1 = m) by omega,
        show ¬ (g ≠ m ∧ g - 1 = m) by omega, e] <;>
        (try split_ifs) <;> push_cast <;> first | omega | linarith
    · by_cases h3 : g = m + 1
      · have h' : (g : ℝ) = m + 1 := by exact_mod_cast h3
        simp [entryPot, h3, show ¬ g < m by omega,
          show ¬ g + 1 < m by omega, show g + 1 ≠ m by omega,
          show ¬ g - 1 < m by omega, show g - 1 = m by omega,
          show ¬ (g ≠ m ∧ g + 1 = m) by omega,
          show g ≠ m ∧ g - 1 = m from ⟨by omega, by omega⟩, e] <;>
          (try split_ifs) <;> push_cast <;> first | omega | linarith
      · simp [entryPot, show ¬ g < m by omega,
          show ¬ g + 1 < m by omega, show g + 1 ≠ m by omega,
          show ¬ g - 1 < m by omega, show g - 1 ≠ m by omega,
          show g ≠ m by omega,
          show ¬ (g ≠ m ∧ g + 1 = m) by omega, e] <;>
          (try split_ifs) <;> push_cast <;> first | omega | linarith

/-- Lemma A: expected entries into grade `m` are at most the entry
potential of the starting grade, uniformly in horizon/intercept. -/
theorem entryExpect_le_entryPot {m : ℕ} (hm : 1 ≤ m) :
    ∀ (K : ℕ) (s : ℕ × ℤ), entryExpect m K s ≤ entryPot m s.1 := by
  intro K
  induction K with
  | zero =>
    intro s
    simp [entryExpect, entryPot_nonneg hm]
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · have hpot : entryPot m s.1 = 0 := by
        unfold entryPot
        rw [hg]
        simp [show 0 < m by omega]
      simp only [entryExpect, hg, if_true]
      rw [hg] at hpot
      rw [hpot]
    · have hg1 : 1 ≤ s.1 := Nat.one_le_iff_ne_zero.mpr hg
      by_cases hb : Even s.2
      · have g0 : (stepState s 0).1 = s.1 :=
          gradeNext_of_even (by norm_num) hb
        have g1 : (stepState s 1).1 = s.1 :=
          gradeNext_of_even (by norm_num) hb
        have e0 : entryInd m s (stepState s 0) = 0 := by
          unfold entryInd
          rw [g0]
          simp
        have e1 : entryInd m s (stepState s 1) = 0 := by
          unfold entryInd
          rw [g1]
          simp
        have ih0 := ih (stepState s 0)
        have ih1 := ih (stepState s 1)
        rw [g0] at ih0
        rw [g1] at ih1
        simp only [entryExpect, hg, if_false, e0, e1]
        linarith
      · have g0 : (stepState s 0).1 = s.1 + 1 :=
          gradeNext_of_odd_p0 hb
        have g1 : (stepState s 1).1 = s.1 - 1 :=
          gradeNext_of_odd_p1 hg1 hb
        have ih0 := ih (stepState s 0)
        have ih1 := ih (stepState s 1)
        rw [g0] at ih0
        rw [g1] at ih1
        have hstep := entryPot_step hm hg1 (g := s.1)
        simp only [entryExpect, hg, if_false, entryInd, g0, g1]
        linarith

/-- Lemma B: stopped occupation of grade `m` is at most
holding-per-entry (`2 (sOf m + 1)`) times expected entries, plus
the initial holding term if starting at grade `m`. -/
theorem occStop_grade_le_entryExpect {m : ℕ} (hm : 1 ≤ m) :
    ∀ (K : ℕ) (s : ℕ × ℤ),
      occStop (gradeInd m) K s
        ≤ 2 * ((sOf m + 1 : ℕ) : ℝ) * entryExpect m K s
          + (if s.1 = m then 2 * (holdPot m s.2 : ℝ) else 0) := by
  intro K
  induction K with
  | zero =>
    intro s
    simp only [occStop, entryExpect, mul_zero, zero_add]
    split_ifs <;> positivity
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · have hm0 : (0 : ℕ) ≠ m := by omega
      simp [occStop, entryExpect, hg, hm0]
    · have hg1 : 1 ≤ s.1 := Nat.one_le_iff_ne_zero.mpr hg
      have ih0 := ih (stepState s 0)
      have ih1 := ih (stepState s 1)
      by_cases hgm : s.1 = m
      · have e0 : entryInd m s (stepState s 0) = 0 := by
          unfold entryInd
          simp [hgm]
        have e1 : entryInd m s (stepState s 1) = 0 := by
          unfold entryInd
          simp [hgm]
        by_cases hb : Even s.2
        · have g0 : (stepState s 0).1 = m := by
            show gradeNext s.1 0 s.2 = m
            rw [gradeNext_of_even (by norm_num) hb, hgm]
          have g1 : (stepState s 1).1 = m := by
            show gradeNext s.1 1 s.2 = m
            rw [gradeNext_of_even (by norm_num) hb, hgm]
          have snd0 : (stepState s 0).2 = interceptNext m 0 s.2 := by
            show interceptNext s.1 0 s.2 = interceptNext m 0 s.2
            rw [hgm]
          have snd1 : (stepState s 1).2 = interceptNext m 1 s.2 := by
            show interceptNext s.1 1 s.2 = interceptNext m 1 s.2
            rw [hgm]
          have hdrop := holdPot_drop hm hb (b := s.2)
          have hdropR : (holdPot m (interceptNext m 0 s.2) : ℝ)
              + (holdPot m (interceptNext m 1 s.2) : ℝ) + 1
              ≤ 2 * (holdPot m s.2 : ℝ) := by
            exact_mod_cast hdrop
          rw [if_pos g0, snd0] at ih0
          rw [if_pos g1, snd1] at ih1
          simp only [occStop, entryExpect, hg, if_false, gradeInd, hgm,
            if_true, e0, e1, show m ≠ 0 by omega]
          linarith
        · have g0 : (stepState s 0).1 = m + 1 := by
            show gradeNext s.1 0 s.2 = m + 1
            rw [gradeNext_of_odd_p0 hb, hgm]
          have g1 : (stepState s 1).1 = m - 1 := by
            show gradeNext s.1 1 s.2 = m - 1
            rw [gradeNext_of_odd_p1 hg1 hb, hgm]
          have hne0 : (stepState s 0).1 ≠ m := by omega
          have hne1 : (stepState s 1).1 ≠ m := by omega
          have hhold : (1 : ℝ) ≤ holdPot m s.2 := by
            exact_mod_cast holdPot_one_le m s.2
          rw [if_neg hne0] at ih0
          rw [if_neg hne1] at ih1
          simp only [occStop, entryExpect, hg, if_false, gradeInd, hgm,
            if_true, e0, e1, show m ≠ 0 by omega]
          linarith
      · have hterm : ∀ t : ℕ × ℤ,
            (if t.1 = m then 2 * (holdPot m t.2 : ℝ) else 0)
              ≤ 2 * ((sOf m + 1 : ℕ) : ℝ) * entryInd m s t := by
          intro t
          by_cases ht : t.1 = m
          · have hle : (holdPot m t.2 : ℝ)
                ≤ ((sOf m + 1 : ℕ) : ℝ) := by
              exact_mod_cast holdPot_le m t.2
            have hcond : s.1 ≠ m ∧ t.1 = m := ⟨hgm, ht⟩
            simp only [if_pos ht, entryInd, if_pos hcond, mul_one]
            linarith
          · simp [ht, entryInd]
        have ht0 := hterm (stepState s 0)
        have ht1 := hterm (stepState s 1)
        simp only [occStop, entryExpect, hg, if_false, gradeInd, hgm,
          if_false]
        linarith

/-- O1a: per-grade stopped occupation from grade `1` is at most
`4 (sOf m + 1)`, uniform in horizon and intercept.  The starting
grade `1` is essential; see the adversarial note in the header. -/
theorem excursion_occ_le {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (b : ℤ) :
    occStop (gradeInd m) K (1, b) ≤ 4 * (sOf m + 1 : ℕ) := by
  have hB := occStop_grade_le_entryExpect hm K (1, b)
  have hA := entryExpect_le_entryPot hm K (1, b)
  have hcast : (0 : ℝ) ≤ ((sOf m + 1 : ℕ) : ℝ) := by positivity
  by_cases hm1 : m = 1
  · subst hm1
    have hpot : entryPot 1 1 = 1 := by
      unfold entryPot
      norm_num
    have hhold : (holdPot 1 b : ℝ) ≤ ((sOf 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast holdPot_le 1 b
    simp only [Prod.fst] at hB hA
    rw [hpot] at hA
    have hmul := mul_le_mul_of_nonneg_left hA
      (show (0 : ℝ) ≤ 2 * ((sOf 1 + 1 : ℕ) : ℝ) by positivity)
    simp only [if_true] at hB
    push_cast at hB hmul hhold ⊢
    linarith
  · have hm2 : 1 < m := by omega
    have hpot : entryPot m 1 = 2 := by
      unfold entryPot
      simp [hm2]
    have hne : (1 : ℕ) ≠ m := by omega
    simp only [Prod.fst] at hB hA
    rw [hpot] at hA
    have hmul := mul_le_mul_of_nonneg_left hA
      (show (0 : ℝ) ≤ 2 * ((sOf m + 1 : ℕ) : ℝ) by positivity)
    rw [if_neg hne] at hB
    push_cast at hB hmul ⊢
    linarith

/-- Stopped occupation never counts grade `0`: stopping prevents
the reward from being collected there. -/
theorem occStop_gradeInd_zero : ∀ (K : ℕ) (s : ℕ × ℤ),
    occStop (gradeInd 0) K s = 0 := by
  intro K
  induction K with
  | zero => intro s; rfl
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp [occStop, hg]
    · have hrew : gradeInd 0 s = 0 := by
        unfold gradeInd
        simp [hg]
      simp [occStop, hg, hrew, ih]

theorem wOf_nonneg (m : ℕ) : 0 ≤ wOf m := by
  unfold wOf
  positivity

/-- O1b: weighted stopped occupation from grade `1` is at most
`500`, uniform in horizon, intercept, and truncation `B`. -/
theorem weighted_excursion_occ_le (K : ℕ) (b : ℤ) (B : ℕ) :
    ∑ m ∈ Finset.range B, wOf m * occStop (gradeInd m) K (1, b)
      ≤ 500 := by
  apply le_trans _ (sum_wOf_occupation_le B)
  apply Finset.sum_le_sum
  intro m _
  by_cases hm : m = 0
  · subst hm
    rw [occStop_gradeInd_zero, mul_zero]
    apply mul_nonneg (wOf_nonneg 0)
    positivity
  · exact mul_le_mul_of_nonneg_left
      (excursion_occ_le (Nat.one_le_iff_ne_zero.mpr hm) K b)
      (wOf_nonneg m)

theorem occStop_nonneg {I : ℕ × ℤ → ℝ} (hI : ∀ s, 0 ≤ I s) :
    ∀ (K : ℕ) (s : ℕ × ℤ), 0 ≤ occStop I K s := by
  intro K
  induction K with
  | zero => intro s; simp [occStop]
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp [occStop, hg]
    · simp only [occStop, hg, if_false]
      have h0 := ih (stepState s 0)
      have h1 := ih (stepState s 1)
      have hs := hI s
      linarith

theorem occStop_le_of_le_one {I : ℕ × ℤ → ℝ} (hI : ∀ s, I s ≤ 1) :
    ∀ (K : ℕ) (s : ℕ × ℤ), occStop I K s ≤ K := by
  intro K
  induction K with
  | zero => intro s; simp [occStop]
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp only [occStop, hg, if_true]
      positivity
    · have h0 := ih (stepState s 0)
      have h1 := ih (stepState s 1)
      have hs := hI s
      simp only [occStop, hg, if_false]
      push_cast
      linarith

theorem hitExpect_nonneg (B : ℕ) :
    ∀ (K : ℕ) (s : ℕ × ℤ), 0 ≤ hitExpect B K s := by
  intro K
  induction K with
  | zero =>
    intro s
    simp only [hitExpect]
    split_ifs <;> norm_num
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp [hitExpect, hg]
    · by_cases hB : B ≤ s.1
      · simp [hitExpect, hg, hB]
      · have h0 := ih (stepState s 0)
        have h1 := ih (stepState s 1)
        simp only [hitExpect, hg, if_false, hB]
        linarith

/-- Gambler's-ruin bound: hitting grade `≥ B` before `0` has
probability at most `g / B` from grade `g`, any horizon/intercept. -/
theorem hitExpect_le {B : ℕ} (hB : 1 ≤ B) :
    ∀ (K : ℕ) (s : ℕ × ℤ), hitExpect B K s ≤ s.1 / B := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hone : ∀ g : ℕ, B ≤ g → (1 : ℝ) ≤ g / B := by
    intro g hg
    rw [le_div_iff₀ hBpos]
    simp only [one_mul]
    exact_mod_cast hg
  intro K
  induction K with
  | zero =>
    intro s
    by_cases hg : s.1 = 0
    · simp [hitExpect, hg]
    · by_cases hBle : B ≤ s.1
      · simp only [hitExpect, hg, if_false, hBle, if_true]
        exact hone s.1 hBle
      · simp only [hitExpect, hg, if_false, hBle]
        positivity
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp [hitExpect, hg]
    · by_cases hBle : B ≤ s.1
      · simp only [hitExpect, hg, if_false, hBle, if_true]
        exact hone s.1 hBle
      · have hg1 : 1 ≤ s.1 := Nat.one_le_iff_ne_zero.mpr hg
        have ih0 := ih (stepState s 0)
        have ih1 := ih (stepState s 1)
        by_cases hb : Even s.2
        · have g0 : (stepState s 0).1 = s.1 :=
            gradeNext_of_even (by norm_num) hb
          have g1 : (stepState s 1).1 = s.1 :=
            gradeNext_of_even (by norm_num) hb
          rw [g0] at ih0
          rw [g1] at ih1
          simp only [hitExpect, hg, if_false, hBle]
          linarith
        · have g0 : (stepState s 0).1 = s.1 + 1 :=
            gradeNext_of_odd_p0 hb
          have g1 : (stepState s 1).1 = s.1 - 1 :=
            gradeNext_of_odd_p1 hg1 hb
          rw [g0] at ih0
          rw [g1] at ih1
          have e : (((s.1 - 1 : ℕ) : ℝ)) = (s.1 : ℝ) - 1 := by
            rw [Nat.cast_sub hg1]
            norm_num
          rw [e] at ih1
          have hsum : ((s.1 : ℝ) + 1) / B + ((s.1 : ℝ) - 1) / B
              = 2 * ((s.1 : ℝ) / B) := by
            field_simp
            ring
          push_cast at ih0
          simp only [hitExpect, hg, if_false, hBle]
          linarith

/-- Tail occupation is at most horizon times hitting probability. -/
theorem occStop_tail_le (B : ℕ) :
    ∀ (K : ℕ) (s : ℕ × ℤ),
      occStop (tailInd B) K s ≤ K * hitExpect B K s := by
  intro K
  induction K with
  | zero => intro s; simp [occStop]
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp [occStop, hitExpect, hg]
    · by_cases hBle : B ≤ s.1
      · have hle : ∀ t : ℕ × ℤ, tailInd B t ≤ 1 := by
          intro t
          unfold tailInd
          split_ifs <;> norm_num
        have h0 := occStop_le_of_le_one hle K (stepState s 0)
        have h1 := occStop_le_of_le_one hle K (stepState s 1)
        have hrew : tailInd B s = 1 := by
          unfold tailInd
          simp [hBle]
        simp only [occStop, hitExpect, hg, if_false, hBle, if_true,
          hrew]
        push_cast
        linarith
      · have hrew : tailInd B s = 0 := by
          unfold tailInd
          simp [hBle]
        have ih0 := ih (stepState s 0)
        have ih1 := ih (stepState s 1)
        have hn0 := hitExpect_nonneg B K (stepState s 0)
        have hn1 := hitExpect_nonneg B K (stepState s 1)
        have hK : (K : ℝ) ≤ K + 1 := by
          push_cast
          linarith
        have hm0 := mul_le_mul_of_nonneg_right hK hn0
        have hm1 := mul_le_mul_of_nonneg_right hK hn1
        simp only [occStop, hitExpect, hg, if_false, hBle, hrew]
        push_cast
        linarith

/-- Duration decomposes into per-grade occupation below `B` plus
the tail occupation at grade `≥ B`. -/
theorem occStop_decomp (B : ℕ) :
    ∀ (K : ℕ) (s : ℕ × ℤ),
      occStop (fun _ => 1) K s
        = (∑ m ∈ Finset.range B, occStop (gradeInd m) K s)
          + occStop (tailInd B) K s := by
  intro K
  induction K with
  | zero => intro s; simp [occStop]
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp [occStop, hg]
    · have hsum : (∑ m ∈ Finset.range B,
            occStop (gradeInd m) (K + 1) s)
          = (∑ m ∈ Finset.range B, gradeInd m s)
            + ((∑ m ∈ Finset.range B,
                  occStop (gradeInd m) K (stepState s 0))
              + (∑ m ∈ Finset.range B,
                  occStop (gradeInd m) K (stepState s 1))) / 2 := by
        calc (∑ m ∈ Finset.range B, occStop (gradeInd m) (K + 1) s)
            = ∑ m ∈ Finset.range B, (gradeInd m s
                + (occStop (gradeInd m) K (stepState s 0)
                  + occStop (gradeInd m) K (stepState s 1)) / 2) := by
              apply Finset.sum_congr rfl
              intro m _
              simp [occStop, hg]
          _ = (∑ m ∈ Finset.range B, gradeInd m s)
              + ((∑ m ∈ Finset.range B,
                    occStop (gradeInd m) K (stepState s 0))
                + (∑ m ∈ Finset.range B,
                    occStop (gradeInd m) K (stepState s 1))) / 2 := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div,
                Finset.sum_add_distrib]
      have hrew : (∑ m ∈ Finset.range B, gradeInd m s)
          + tailInd B s = 1 := by
        have h1 : (∑ m ∈ Finset.range B, gradeInd m s)
            = if s.1 < B then 1 else 0 := by
          unfold gradeInd
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_range]
        rw [h1]
        unfold tailInd
        by_cases hlt : s.1 < B
        · simp [hlt, show ¬ B ≤ s.1 by omega]
        · simp [hlt, show B ≤ s.1 by omega]
      have ih0 := ih (stepState s 0)
      have ih1 := ih (stepState s 1)
      rw [hsum]
      simp only [occStop, hg, if_false]
      linarith

/-- O1c: expected excursion duration from grade `1`, stopped at
grade `0`, is at most `29 sqrt K`. -/
theorem excursion_duration_occStop_le {K : ℕ} (hK : 2 ≤ K) (b : ℤ) :
    occStop (fun _ => 1) K (1, b) ≤ 29 * Real.sqrt K := by
  set B := Nat.ceil (Real.sqrt K) with hBdef
  have hsqrt_pos : 0 < Real.sqrt K :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
  have hBpos : 0 < B := Nat.ceil_pos.mpr hsqrt_pos
  have hB1 : Real.sqrt K ≤ B := Nat.le_ceil _
  have hB2 : (B : ℝ) ≤ Real.sqrt K + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
  have hocc : ∀ m : ℕ, m < B →
      occStop (gradeInd m) K (1, b) ≤ 4 * (sOf m + 1 : ℕ) := by
    intro m _
    by_cases hm : m = 0
    · subst hm
      rw [occStop_gradeInd_zero]
      positivity
    · exact excursion_occ_le (Nat.one_le_iff_ne_zero.mpr hm) K b
  have htail : occStop (tailInd B) K (1, b) ≤ K / B := by
    calc occStop (tailInd B) K (1, b)
        ≤ K * hitExpect B K (1, b) := occStop_tail_le B K (1, b)
      _ ≤ K * (1 / B) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hitExpect_le hBpos K (1, b)
          simpa using h
      _ = K / B := by ring
  rw [occStop_decomp]
  exact excursion_duration_le hK hocc htail hB1 hB2

/-!
## Stage 9: O2 return drift

Implements the O2 audit n-b3e37795e4 (following merger transfer
n-373a5ca5f6 and O1 occupation n-56d7f9311f, implemented stage 8):
the stopped terminal potential `potStop` and the epoch terminal
potential `epochPot` discharge stage-4 `return_drift_le`'s entry
and additive inputs directly, with no abstract sequence
identification.  Headline: for `b ≠ 0` and horizon
`K > padicValInt 2 b` (the epoch reaches entry; the condition is
load-bearing, see below),

  `epochPot K b ≤ Real.sqrt (|(b : ℝ)| / 2) + 256`.

Constants `1 / sqrt 2` (as `sqrt (|b| / 2)`) and `256` are
sufficient, not sharp: the entry coefficient is really
`31 / (32 * sqrt 2) = 0.685…`, and the additive budget
`12 + 0.487 * 500 = 255.5` is dominated by the weighted-occupation
bound `500`, whose actual values are far smaller.  Adversarial
checks (verify.py, run before posting): Lemma A and the epoch
bound hold on exact-recursion grids; the horizon condition cannot
be dropped — truncated during holding, `K = 0`, `b = 10^6` gives
terminal `1000 > sqrt (10^6 / 2) + 256 = 963.1…`, and cut after
one holding step, `b = 1999966`, `K = 1 = padicValInt 2 b` gives
`1366.0… > 1256.0…`.  An epoch cut in holding is necessarily the
last one; O3's log-drift step must not be applied to it.  Still
missing for `hmerger`: O3 epoch count, O4 assembly, server
landing of stages 1–9; `hP` untouched.  Neither callback is
discharged and Collatz is not proved.
-/

/-- Stopped terminal potential: `Vpot` at return to grade `0` or
at the horizon, averaged over lower letters. -/
noncomputable def potStop : ℕ → ℕ × ℤ → ℝ
  | 0, s => Vpot s.1 s.2
  | K + 1, s => if s.1 = 0 then Vpot s.1 s.2
      else (potStop K (stepState s 0)
        + potStop K (stepState s 1)) / 2

/-- Epoch terminal potential from grade-`0` intercept `b`:
holding steps while `b` is even (successors `b / 2`, `3 * b / 2`),
then the entry jump, then `potStop` until return or horizon.
At horizon `0` it is the un-truncated `sqrt |b|`. -/
noncomputable def epochPot : ℕ → ℤ → ℝ
  | 0, b => Real.sqrt |(b : ℝ)|
  | K + 1, b => if Even b then
        (epochPot K (b / 2) + epochPot K (3 * b / 2)) / 2
      else (potStop K (stepState (0, b) 0)
        + potStop K (stepState (0, b) 1)) / 2

theorem potStop_nonneg : ∀ (K : ℕ) (s : ℕ × ℤ), 0 ≤ potStop K s := by
  intro K
  induction K with
  | zero => intro s; exact Vpot_nonneg s.1 s.2
  | succ K ih =>
    intro s
    by_cases hg : s.1 = 0
    · simp only [potStop, hg, if_true]
      exact Vpot_nonneg 0 s.2
    · simp only [potStop, hg, if_false]
      have h0 := ih (stepState s 0)
      have h1 := ih (stepState s 1)
      linarith

/-- O2 Lemma A (stopped drift): the stopped terminal potential is
at most the current potential plus `0.487` times the weighted
stopped occupation.  This identifies stage-4 `return_drift_le`'s
additive sum `∑ a j` as `0.487` times weighted occupation; the
contraction `0.9972` of `weighted_drift` is dropped against
`Vpot ≥ 0`, so the bound is sufficient, not sharp. -/
theorem potStop_le (K : ℕ) (s : ℕ × ℤ) :
    potStop K s ≤ Vpot s.1 s.2
      + 0.487 * occStop (fun t => wOf t.1) K s := by
  induction K generalizing s with
  | zero =>
    simp only [potStop, occStop, mul_zero, add_zero]
    exact le_refl _
  | succ K ih =>
    by_cases hg : s.1 = 0
    · simp only [potStop, occStop, hg, if_true, mul_zero, add_zero]
      exact le_refl _
    · have hm : 1 ≤ s.1 := Nat.one_le_iff_ne_zero.mpr hg
      have h0 := ih (stepState s 0)
      have h1 := ih (stepState s 1)
      have hdrift := weighted_drift hm s.2
      have hV := Vpot_nonneg s.1 s.2
      simp only [potStop, occStop, hg, if_false, stepState] at h0 h1 ⊢
      linarith

/-- Weighted stopped occupation from grade `1` is at most `500`:
decompose the weight reward by grade (grades visited within `K`
steps from grade `g` are `< K + g + 1`, since grade rises by at
most one per step) and apply O1b `weighted_excursion_occ_le`. -/
theorem occStop_weight_le_sum (K : ℕ) (s : ℕ × ℤ) :
    occStop (fun t => wOf t.1) K s
      ≤ ∑ m ∈ Finset.range (K + s.1 + 1),
          wOf m * occStop (gradeInd m) K s := by
  induction K generalizing s with
  | zero =>
    simp only [occStop, mul_zero, Finset.sum_const_zero, le_refl]
  | succ K ih =>
    by_cases hg : s.1 = 0
    · have hL : occStop (fun t => wOf t.1) (K + 1) s = 0 := by
        simp only [occStop, hg, if_true]
      rw [hL]
      apply Finset.sum_nonneg
      intro m _
      exact mul_nonneg (wOf_nonneg m)
        (occStop_nonneg (I := gradeInd m) (fun t => by
          unfold gradeInd; split_ifs <;> norm_num) _ s)
    · have hm : 1 ≤ s.1 := Nat.one_le_iff_ne_zero.mpr hg
      have hsucc : ∀ p : ℕ, p ≤ 1 →
          occStop (fun t => wOf t.1) K (stepState s p)
            ≤ ∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                wOf m * occStop (gradeInd m) K (stepState s p) := by
        intro p hp
        refine le_trans (ih (stepState s p)) ?_
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          have hb := (gradeNext_bounds hm hp s.2).2
          have hstep : (stepState s p).1 = gradeNext s.1 p s.2 := rfl
          omega
        · intro m _ _
          exact mul_nonneg (wOf_nonneg m)
            (occStop_nonneg (I := gradeInd m) (fun t => by
              unfold gradeInd; split_ifs <;> norm_num) _ _)
      have h0 := hsucc 0 (by norm_num)
      have h1 := hsucc 1 (by norm_num)
      have hexpand :
          (∑ m ∈ Finset.range (K + 1 + s.1 + 1),
              wOf m * occStop (gradeInd m) (K + 1) s)
            = wOf s.1
              + ((∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                    wOf m * occStop (gradeInd m) K (stepState s 0))
                  + (∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                      wOf m * occStop (gradeInd m) K
                        (stepState s 1))) / 2 := by
        have hterm : ∀ m ∈ Finset.range (K + 1 + s.1 + 1),
            wOf m * occStop (gradeInd m) (K + 1) s
              = wOf m * gradeInd m s
                + (wOf m * occStop (gradeInd m) K (stepState s 0)
                    + wOf m * occStop (gradeInd m) K
                        (stepState s 1)) / 2 := by
          intro m _
          simp only [occStop, hg, if_false]
          ring
        have hsingle :
            (∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                wOf m * gradeInd m s) = wOf s.1 := by
          rw [Finset.sum_eq_single s.1]
          · unfold gradeInd
            rw [if_pos rfl, mul_one]
          · intro m _ hne
            unfold gradeInd
            rw [if_neg (Ne.symm hne), mul_zero]
          · intro hmem
            simp only [Finset.mem_range, not_lt] at hmem
            omega
        calc (∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                wOf m * occStop (gradeInd m) (K + 1) s)
            = (∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                  wOf m * gradeInd m s)
                + ∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                    (wOf m * occStop (gradeInd m) K (stepState s 0)
                      + wOf m * occStop (gradeInd m) K
                          (stepState s 1)) / 2 := by
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          _ = wOf s.1
                + ((∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                      wOf m * occStop (gradeInd m) K (stepState s 0))
                    + (∑ m ∈ Finset.range (K + 1 + s.1 + 1),
                        wOf m * occStop (gradeInd m) K
                          (stepState s 1))) / 2 := by
              rw [hsingle, ← Finset.sum_div, ← Finset.sum_add_distrib]
      have hL : occStop (fun t => wOf t.1) (K + 1) s
          = wOf s.1 + (occStop (fun t => wOf t.1) K (stepState s 0)
              + occStop (fun t => wOf t.1) K (stepState s 1)) / 2 := by
        simp only [occStop, hg, if_false]
      rw [hL]
      linarith [hexpand.le, hexpand.ge]

/-- Weighted stopped occupation from grade `1` is at most `500`,
uniform in horizon and intercept (O1b in reward form). -/
theorem weighted_occStop_le (K : ℕ) (b : ℤ) :
    occStop (fun t => wOf t.1) K (1, b) ≤ 500 := by
  refine le_trans (occStop_weight_le_sum K (1, b)) ?_
  simpa using weighted_excursion_occ_le K b (K + 1 + 1)

/-- O2 Lemma B (entry): from odd grade-`0` intercept `b`, the
successor average of `potStop` is at most
`sqrt (|b| / 2) + 256` — entry potential
`≤ sqrt (|b| / 2) + sqrt (1 / 6)` by `entry_jump`, plus
`0.487 * 500 = 243.5` of weighted occupation by Lemma A and O1b.
Sufficient, not sharp. -/
theorem epochPot_odd_le (K : ℕ) {b : ℤ} (hb : ¬ Even b) :
    epochPot (K + 1) b ≤ Real.sqrt (|(b : ℝ)| / 2) + 256 := by
  have hsucc : ∀ p : ℕ, p ≤ 1 →
      potStop K (stepState (0, b) p)
        ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6)
          + 0.487 * 500 := by
    intro p hp
    obtain ⟨hg, hsqrt⟩ := entry_jump hp hb
    have hA := potStop_le K (stepState (0, b) p)
    have hocc := weighted_occStop_le K (interceptNext 0 p b)
    have hV : Vpot (stepState (0, b) p).1 (stepState (0, b) p).2
        ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6) := by
      simp only [stepState]
      rw [hg]
      calc Vpot 1 (interceptNext 0 p b)
          = (31 / 32) * Real.sqrt (Lval 1 (interceptNext 0 p b)) := by
            simp [Vpot, wOf]
        _ ≤ Real.sqrt (Lval 1 (interceptNext 0 p b)) := by
            have hnn := Real.sqrt_nonneg (Lval 1 (interceptNext 0 p b))
            linarith
        _ ≤ Real.sqrt (|(b : ℝ)| / 2) + Real.sqrt (1 / 6) := hsqrt
    have hocc' : occStop (fun t => wOf t.1) K (stepState (0, b) p)
        ≤ 500 := by
      simpa [stepState, hg] using hocc
    linarith
  have h16 : Real.sqrt (1 / 6 : ℝ) ≤ 0.41 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have h0 := hsucc 0 (by norm_num)
  have h1 := hsucc 1 (by norm_num)
  simp only [epochPot, hb, if_false]
  linarith

/-- Holding superharmonic step: averaging
`sqrt (|b / 2| / 2)` and `sqrt (|3 * b / 2| / 2)` gives
`(1 + sqrt 3) / 4 * sqrt |b| ≤ sqrt (|b| / 2)`, since
`(1 + sqrt 3) / 4 = 0.683… < 1 / sqrt 2 = 0.707…`. -/
theorem holding_sqrt_avg_le {b : ℤ} (hb : Even b) :
    (Real.sqrt (|((b / 2 : ℤ) : ℝ)| / 2)
        + Real.sqrt (|((3 * b / 2 : ℤ) : ℝ)| / 2)) / 2
      ≤ Real.sqrt (|(b : ℝ)| / 2) := by
  obtain ⟨c, rfl⟩ := hb
  have h1 : (((c + c) / 2 : ℤ) : ℝ) = c := by
    have hcc : (c + c) / 2 = c := by omega
    rw [hcc]
  have h2 : ((3 * (c + c) / 2 : ℤ) : ℝ) = 3 * c := by
    have hcc : 3 * (c + c) / 2 = 3 * c := by omega
    rw [hcc]; push_cast; ring
  rw [h1, h2]
  have hcast : ((c + c : ℤ) : ℝ) = 2 * c := by push_cast; ring
  rw [hcast]
  have hc : (0 : ℝ) ≤ |(c : ℝ)| := abs_nonneg _
  have e1 : Real.sqrt (|(c : ℝ)| / 2)
      = Real.sqrt |(c : ℝ)| / Real.sqrt 2 := by
    rw [Real.sqrt_div hc]
  have e2 : Real.sqrt (|(3 * (c : ℝ))| / 2)
      = Real.sqrt 3 * Real.sqrt |(c : ℝ)| / Real.sqrt 2 := by
    have : |(3 * (c : ℝ))| / 2 = 3 * (|(c : ℝ)| / 2) := by
      rw [abs_mul]; norm_num; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_div hc]
    ring
  have e3 : Real.sqrt (|(2 * (c : ℝ))| / 2)
      = Real.sqrt |(c : ℝ)| := by
    have : |(2 * (c : ℝ))| / 2 = |(c : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [this]
  rw [e1, e2, e3]
  have h3 : Real.sqrt 3 ≤ 1.74 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have h2' : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt] <;> norm_num
  have hsqrt : (0 : ℝ) ≤ Real.sqrt |(c : ℝ)| := Real.sqrt_nonneg _
  have hcoef : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    nlinarith [h3, h2']
  have heq : (Real.sqrt |(c : ℝ)| / Real.sqrt 2
        + Real.sqrt 3 * Real.sqrt |(c : ℝ)| / Real.sqrt 2) / 2
      = (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
          * Real.sqrt |(c : ℝ)| := by
    field_simp
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_right hcoef hsqrt]

/-- O2 headline (return drift): for `b ≠ 0` and horizon
`K > padicValInt 2 b` — the epoch reaches entry, since holding
lasts exactly `padicValInt 2 b` steps — the epoch terminal
potential is at most `sqrt (|b| / 2) + 256`.  The horizon
condition is load-bearing (truncation during holding falsifies
the bound for large `|b|`); `256` and the coefficient are
sufficient, not sharp.  This discharges stage-4
`return_drift_le`'s `hentry`/`hadd` in the form O3 consumes. -/
theorem epochPot_le {b : ℤ} (hb : b ≠ 0) :
    ∀ K : ℕ, padicValInt 2 b < K →
      epochPot K b ≤ Real.sqrt (|(b : ℝ)| / 2) + 256 := by
  intro K
  induction K generalizing b with
  | zero => intro hK; omega
  | succ K ih =>
    intro hK
    by_cases heven : Even b
    · haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      have hepoch : epochPot (K + 1) b
          = (epochPot K (b / 2) + epochPot K (3 * b / 2)) / 2 := by
        simp only [epochPot, heven, if_true]
      have havg := holding_sqrt_avg_le heven
      obtain ⟨c, hc⟩ := heven
      have hc0 : c ≠ 0 := by
        rintro rfl; exact hb (by simp [hc])
      have hb2 : b = 2 * c := by omega
      have hpad : padicValInt 2 b = padicValInt 2 c + 1 := by
        rw [hb2, padicValInt.mul (by norm_num) hc0,
          show padicValInt 2 (2 : ℤ) = 1 from
            padicValInt.self (by norm_num)]
        omega
      have hpad3 : padicValInt 2 (3 * c) = padicValInt 2 c := by
        rw [padicValInt.mul (by norm_num) hc0,
          show padicValInt 2 (3 : ℤ) = 0 from
            padicValInt.eq_zero_of_not_dvd (by norm_num)]
        simp
      have hdiv1 : b / 2 = c := by omega
      have hdiv2 : 3 * b / 2 = 3 * c := by omega
      have ih1 := ih (b := c) hc0 (by omega)
      have ih2 := ih (b := 3 * c) (by positivity) (by omega)
      rw [hepoch, hdiv1, hdiv2]
      rw [hdiv1, hdiv2] at havg
      linarith
    · exact epochPot_odd_le K heven

/-- Epoch potential is nonnegative (O3 Jensen step consumes).
Export identified by the O2 refinement prototype n-2999b7886a. -/
theorem epochPot_nonneg : ∀ (K : ℕ) (b : ℤ), 0 ≤ epochPot K b := by
  intro K
  induction K with
  | zero => intro b; exact Real.sqrt_nonneg _
  | succ K ih =>
      intro b
      by_cases hb : Even b
      · simp only [epochPot, if_pos hb]
        have h0 := ih (b / 2)
        have h1 := ih (3 * b / 2)
        linarith
      · simp only [epochPot, if_neg hb]
        have h0 := potStop_nonneg K (stepState (0, b) 0)
        have h1 := potStop_nonneg K (stepState (0, b) 1)
        linarith

theorem padicValInt_two_even {b : ℤ} (hb : b ≠ 0) (he : Even b) :
    padicValInt 2 (b / 2) = padicValInt 2 b - 1 ∧
    padicValInt 2 (3 * b / 2) = padicValInt 2 b - 1 ∧
    1 ≤ padicValInt 2 b := by
  obtain ⟨c, hc⟩ := he
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc; exact hb hc
  have hfact : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h2 : padicValInt 2 b = padicValInt 2 c + 1 := by
    have h : b = 2 * c := by omega
    have hself : padicValInt 2 (2 : ℤ) = 1 :=
      padicValInt.self (show 1 < 2 by norm_num)
    rw [h, padicValInt.mul (by norm_num) hc0, hself]
    omega
  have hhalf : b / 2 = c := by omega
  have h3 : 3 * b / 2 = 3 * c := by omega
  have h3val : padicValInt 2 (3 * c) = padicValInt 2 c := by
    rw [padicValInt.mul (by norm_num) hc0]
    have : padicValInt 2 (3 : ℤ) = 0 :=
      padicValInt.eq_zero_of_not_dvd (by norm_num)
    omega
  refine ⟨by rw [hhalf]; omega, by rw [h3, h3val]; omega, by omega⟩

/-- Holding identity: before entry, `epochPot` is exactly
`theta^K * sqrt |b|`, `theta = (1 + sqrt 3) / (2 * sqrt 2)`.
This is the form O3's holding-cut case consumes; it is false
past entry (export from n-2999b7886a). -/
theorem epochPot_holding_eq :
    ∀ (K : ℕ) {b : ℤ}, b ≠ 0 → K ≤ padicValInt 2 b →
      epochPot K b
        = ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
          * Real.sqrt |(b : ℝ)| := by
  intro K
  induction K with
  | zero => intro b _ _; simp [epochPot]
  | succ K ih =>
      intro b hb hK
      have hpos : 1 ≤ padicValInt 2 b := by omega
      have he : Even b := by
        by_contra hodd
        have : padicValInt 2 b = 0 :=
          padicValInt.eq_zero_of_not_dvd (by
            intro hdvd
            exact hodd (even_iff_two_dvd.mpr hdvd))
        omega
      obtain ⟨hhalf, h3half, -⟩ := padicValInt_two_even hb he
      have hb0 : b / 2 ≠ 0 := by
        obtain ⟨c, hc⟩ := he
        omega
      have h30 : 3 * b / 2 ≠ 0 := by
        obtain ⟨c, hc⟩ := he
        omega
      obtain ⟨-, -, hi0, hi1, havg⟩ := holding_grade_zero he
      have hsqrt : (Real.sqrt |(b / 2 : ℤ)| +
            Real.sqrt |(3 * b / 2 : ℤ)|) / 2
          = (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
            * Real.sqrt |(b : ℝ)| := by
        have e0 : interceptNext 0 0 b = b / 2 := by omega
        have e1 : interceptNext 0 1 b = 3 * b / 2 := by omega
        rw [e0, e1] at havg
        exact havg
      simp only [epochPot, if_pos he,
        ih hb0 (by omega), ih h30 (by omega), pow_succ]
      have hθ : (0:ℝ) ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
        positivity
      nlinarith [hsqrt, hθ, Real.sqrt_nonneg |(b : ℝ)|,
        pow_nonneg hθ K]

/-- Initial-excursion bound O4 consumes at `(1, 2)`
(export from n-2999b7886a; budget actually `244.3`). -/
theorem potStop_one_two_le (K : ℕ) : potStop K (1, 2) ≤ 245 := by
  have hA := potStop_le K (1, 2)
  have hocc := weighted_occStop_le K 2
  have hV : Vpot 1 2 ≤ 1 := by
    have hw : wOf 1 = 31 / 32 := by norm_num [wOf]
    have hL : Lval 1 2 = 2 / 3 := by
      norm_num [Lval]
    simp only [Vpot, hw, hL]
    have hsqrt : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_one]
      norm_num
    nlinarith [hsqrt, Real.sqrt_nonneg (2 / 3 : ℝ)]
  simp only [] at hA
  linarith


/-! ## Arms stage: affine arms with swaps (implementation support)

Stage-10 additions for the arms stage of the merger transfer
(statement audit n-ebef8e90d5, plan n-cfaa893ced; prototype
from deep-armsimpl-20261226, adopted by the Lean slot).  Both arms and both affine coefficient pairs are
tracked in one config recursion, with arm roles swapping exactly at
reflections.  Headlines: `cfgAfter_spec` (invariant bundle),
`cfgAfter_shift` (odd-multiple shift proportionality),
`lowerLetter_prefix_eq` (any `d`) /
`lowerLetter_flip_of_odd` (odd `d`), and `cfgAfter_state_succ` (state evolution is `stepState`
driven by the lower letters, the identification the bijection stage
consumes).  Stage-1 `letter_flip` does not give the lower-arm
letter after a reflection (witness `n = 37`, `i = 8`: lower arm `4`,
letter `0`, while `T^[8] 37 = 13`, letter `1`); this stage is the
missing generalization.  Neither callback is discharged and
Collatz is not proved; `hmerger` and existential `hP` remain open.
-/

/-- Exported from the `inv_step` proof: the affine form of one
shortcut step on integers. -/
theorem two_mul_T (z : ℤ) :
    2 * T z = if z % 2 = 1 then 3 * z + 1 else z := by
  by_cases hz : z % 2 = 1
  · rw [ite_eq_left hz, T_of_odd hz]; omega
  · have hz0 : z % 2 = 0 := by omega
    rw [ite_eq_right hz, T_of_even hz0]; omega

/-- Exported from the `inv_step` proof: the upper-arm letter is
`qOf` of the lower-arm letter and the intercept. -/
theorem upper_letter_eq_qOf {m : ℕ} {b x y : ℤ} (h : Inv m b x y) :
    (y % 2).toNat = qOf (x % 2).toNat b := by
  have hp : (x % 2).toNat ≤ 1 := by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h' | h' <;> simp [h']
  have hpx : (x % 2 : ℤ) = (x % 2).toNat := by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h' | h' <;> simp [h']
  have hq : (y % 2 : ℤ) = qOf (x % 2).toNat b := by
    have h3mod : (3 : ℤ) ^ m % 2 = 1 := by
      have hodd : Odd ((3 : ℤ) ^ m) := Odd.pow (by norm_num)
      obtain ⟨c, hc⟩ := hodd; omega
    have hymod : y % 2 = (x + b) % 2 := by
      unfold Inv at h
      rw [h, Int.add_emod, Int.mul_emod, h3mod]
      simp [Int.add_emod]
    by_cases hb : Even b
    · have hq' : qOf (x % 2).toNat b = (x % 2).toNat := by
        simp [qOf, hb]
      obtain ⟨c, hc⟩ := hb
      rw [hq', ← hpx, hymod]
      omega
    · have hq' : qOf (x % 2).toNat b = 1 - (x % 2).toNat := by
        simp [qOf, hb]
      obtain ⟨c, hc⟩ := Int.not_even_iff_odd.mp hb
      rw [hq', hymod]
      omega
  have hqy : (y % 2 : ℤ) = (y % 2).toNat := by
    have : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases this with h' | h' <;> simp [h']
  have hqle : qOf (x % 2).toNat b ≤ 1 := qOf_le_one hp b
  omega

/-- Affine coefficient update for the slope: multiply by `3` exactly
when the arm's letter is `1`. -/
def nextA (A : ℤ) (p : ℕ) : ℤ := if p = 1 then 3 * A else A

/-- Affine coefficient update for the intercept at time `i`. -/
def nextB (i : ℕ) (B : ℤ) (p : ℕ) : ℤ :=
  if p = 1 then 3 * B + 2 ^ i else B

theorem odd_nextA {A : ℤ} (hA : Odd A) (p : ℕ) : Odd (nextA A p) := by
  unfold nextA
  split_ifs
  · exact Odd.mul (by norm_num) hA
  · exact hA

/-- One affine arm step: from `2^i * z = A * n + B` to the updated
coefficients for `T z`. -/
theorem affine_step {i : ℕ} {z A B n : ℤ}
    (h : 2 ^ i * z = A * n + B) :
    2 ^ (i + 1) * T z
      = nextA A (z % 2).toNat * n + nextB i B (z % 2).toNat := by
  have h2 := two_mul_T z
  by_cases hz : z % 2 = 1
  · have hp : (z % 2).toNat = 1 := by simp [hz]
    rw [hp]
    unfold nextA nextB
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hz] at *
    have hpow : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by
      rw [pow_succ]; ring
    rw [hpow]
    have h3 := congrArg (fun t : ℤ => (2 : ℤ) ^ i * t) h2
    ring_nf at h3 ⊢
    linarith [h, h3]
  · have hz0 : z % 2 = 0 := by omega
    have hp : (z % 2).toNat = 0 := by simp [hz0]
    rw [hp]
    unfold nextA nextB
    rw [ite_eq_right (by norm_num : ¬ (0 : ℕ) = 1),
      ite_eq_right (by norm_num : ¬ (0 : ℕ) = 1),
      ite_eq_right hz] at *
    have hpow : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by
      rw [pow_succ]; ring
    rw [hpow]
    have h3 := congrArg (fun t : ℤ => (2 : ℤ) ^ i * t) h2
    ring_nf at h3 ⊢
    linarith [h, h3]

/-- Arm configuration: state `(m, b)`, lower arm `x`, upper arm
`y` with `Inv m b x y`, and affine coefficients
`2^i * x = Ax * n + Bx`, `2^i * y = Ay * n + By` at time `i`. -/
structure ArmCfg where
  m : ℕ
  b : ℤ
  x : ℤ
  y : ℤ
  Ax : ℤ
  Bx : ℤ
  Ay : ℤ
  By : ℤ

/-- One config step at time `i`: arms evolve by `T`, coefficients by
`nextA`/`nextB`, and arm roles (with their coefficients) swap
exactly at reflections. -/
def stepCfg (i : ℕ) (c : ArmCfg) : ArmCfg :=
  if refl c.m (c.x % 2).toNat c.b then
    ⟨gradeNext c.m (c.x % 2).toNat c.b,
     interceptNext c.m (c.x % 2).toNat c.b,
     T c.y, T c.x,
     nextA c.Ay (c.y % 2).toNat, nextB i c.By (c.y % 2).toNat,
     nextA c.Ax (c.x % 2).toNat, nextB i c.Bx (c.x % 2).toNat⟩
  else
    ⟨gradeNext c.m (c.x % 2).toNat c.b,
     interceptNext c.m (c.x % 2).toNat c.b,
     T c.x, T c.y,
     nextA c.Ax (c.x % 2).toNat, nextB i c.Bx (c.x % 2).toNat,
     nextA c.Ay (c.y % 2).toNat, nextB i c.By (c.y % 2).toNat⟩

/-- Config at time `i` for the pair `n, 3n + 2`. -/
def cfgAfter : ℕ → ℕ → ArmCfg
  | 0, n => ⟨1, 2, n, 3 * n + 2, 1, 0, 3, 2⟩
  | i + 1, n => stepCfg i (cfgAfter i n)

/-- The lower-arm letter at time `i`. -/
def lowerLetter (i n : ℕ) : ℕ := ((cfgAfter i n).x % 2).toNat

theorem lowerLetter_le_one (i n : ℕ) : lowerLetter i n ≤ 1 := by
  unfold lowerLetter
  have : (cfgAfter i n).x % 2 = 0 ∨ (cfgAfter i n).x % 2 = 1 := by
    omega
  rcases this with h' | h' <;> simp [h']

/-- Invariant bundle for `cfgAfter`: arm invariant, affine forms,
odd slopes with `Ay = 3^m * Ax`, and the orbit disjunction (arms
are the two orbits, swapping exactly at reflections). -/
theorem cfgAfter_spec (i n : ℕ) :
    Inv (cfgAfter i n).m (cfgAfter i n).b
        (cfgAfter i n).x (cfgAfter i n).y
    ∧ 2 ^ i * (cfgAfter i n).x
        = (cfgAfter i n).Ax * n + (cfgAfter i n).Bx
    ∧ 2 ^ i * (cfgAfter i n).y
        = (cfgAfter i n).Ay * n + (cfgAfter i n).By
    ∧ Odd (cfgAfter i n).Ax ∧ Odd (cfgAfter i n).Ay
    ∧ (cfgAfter i n).Ay = 3 ^ (cfgAfter i n).m * (cfgAfter i n).Ax
    ∧ (((cfgAfter i n).x = T^[i] (n : ℤ)
          ∧ (cfgAfter i n).y = T^[i] (3 * n + 2))
       ∨ ((cfgAfter i n).x = T^[i] (3 * n + 2)
          ∧ (cfgAfter i n).y = T^[i] (n : ℤ))) := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [cfgAfter, Inv] <;> (first | norm_num | (push_cast; ring))
  | succ i ih =>
    obtain ⟨hinv, hax, hay, hAx, hAy, hAyAx, horb⟩ := ih
    set c := cfgAfter i n with hc
    have hsucc : cfgAfter (i + 1) n = stepCfg i c := rfl
    set p := (c.x % 2).toNat with hp
    set q := (c.y % 2).toNat with hq
    have hp1 : p ≤ 1 := by
      have : c.x % 2 = 0 ∨ c.x % 2 = 1 := by omega
      rcases this with h' | h' <;> simp [hp, h']
    have hq1 : q ≤ 1 := by
      have : c.y % 2 = 0 ∨ c.y % 2 = 1 := by omega
      rcases this with h' | h' <;> simp [hq, h']
    have hqOf : q = qOf p c.b := upper_letter_eq_qOf hinv
    have hinv' := inv_step hinv
    simp only [] at hinv'
    by_cases hr : refl c.m p c.b
    · have hr' := hr
      obtain ⟨hm0, hpv, hqv⟩ := hr
      have hstep : stepCfg i c =
          ⟨gradeNext c.m p c.b, interceptNext c.m p c.b,
           T c.y, T c.x,
           nextA c.Ay q, nextB i c.By q,
           nextA c.Ax p, nextB i c.Bx p⟩ := by
        unfold stepCfg
        rw [ite_eq_left hr']
      rw [hsucc, hstep]
      refine ⟨hinv'.1 hr', affine_step hay, affine_step hax,
        odd_nextA hAy q, odd_nextA hAx p, ?_, ?_⟩
      · -- Ay' = 3 * Ax, Ax' = Ay = Ax (m = 0), gradeNext = 1
        have hq0 : q = 0 := by rw [hqOf]; exact hqv
        rw [hpv] at hqv
        have hg2 : gradeNext 0 1 c.b = 1 := by
          unfold gradeNext
          rw [ite_eq_left ⟨rfl, rfl, hqv⟩]
        simp [nextA, hg2, hq0, hpv, hAyAx, hm0]
      · rcases horb with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · refine Or.inr ⟨?_, ?_⟩ <;>
            rw [Function.iterate_succ_apply'] <;> simp [hx, hy]
        · refine Or.inl ⟨?_, ?_⟩ <;>
            rw [Function.iterate_succ_apply'] <;> simp [hx, hy]
    · have hstep : stepCfg i c =
          ⟨gradeNext c.m p c.b, interceptNext c.m p c.b,
           T c.x, T c.y,
           nextA c.Ax p, nextB i c.Bx p,
           nextA c.Ay q, nextB i c.By q⟩ := by
        unfold stepCfg
        rw [ite_eq_right hr]
      rw [hsucc, hstep]
      refine ⟨hinv'.2 hr, affine_step hax, affine_step hay,
        odd_nextA hAx p, odd_nextA hAy q, ?_, ?_⟩
      · -- gradeNext = m + q - p matches the 3^p / 3^q multipliers
        have hg : gradeNext c.m p c.b = c.m + q - p := by
          simp [gradeNext, hr, ← hqOf]
        rw [hg]
        interval_cases p <;> interval_cases q
        · simp [nextA, hAyAx]
        · simp [nextA, hAyAx, pow_succ]; ring
        · -- p = 1, q = 0, non-reflection forces m ≥ 1
          have hm : 1 ≤ c.m := by
            by_contra hcon
            push Not at hcon
            interval_cases hm' : c.m
            exact hr ⟨rfl, rfl, hqOf.symm⟩
          have hpow : (3 : ℤ) ^ (c.m + 0 - 1) * 3 = (3 : ℤ) ^ c.m := by
            have he : c.m + 0 - 1 + 1 = c.m := by omega
            calc (3 : ℤ) ^ (c.m + 0 - 1) * 3
                = (3 : ℤ) ^ (c.m + 0 - 1 + 1) := (pow_succ _ _).symm
              _ = (3 : ℤ) ^ c.m := by rw [he]
          simp [nextA, hAyAx]
          have h2 := congrArg (fun t : ℤ => t * c.Ax) hpow
          ring_nf at h2 ⊢
          linarith [h2]
        · simp [nextA, hAyAx]; ring
      · rcases horb with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · refine Or.inl ⟨?_, ?_⟩ <;>
            rw [Function.iterate_succ_apply'] <;> simp [hx, hy]
        · refine Or.inr ⟨?_, ?_⟩ <;>
            rw [Function.iterate_succ_apply'] <;> simp [hx, hy]

/-- State evolution is `stepState` driven by the lower letter:
the identification the bijection stage consumes. -/
theorem cfgAfter_state_succ (i n : ℕ) :
    ((cfgAfter (i + 1) n).m, (cfgAfter (i + 1) n).b)
      = stepState ((cfgAfter i n).m, (cfgAfter i n).b)
          (lowerLetter i n) := by
  rw [show cfgAfter (i + 1) n = stepCfg i (cfgAfter i n) from rfl]
  unfold stepCfg stepState lowerLetter
  split_ifs <;> rfl

/-- The state at time `i` is the letter word run from `(1, 2)`. -/
theorem cfgAfter_state_runWord (i n : ℕ) :
    ((cfgAfter i n).m, (cfgAfter i n).b)
      = runWord ((List.range i).map (fun j => lowerLetter j n)) (1, 2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.map_append, runWord_append, ← ih]
    simp [runWord, cfgAfter_state_succ]

/-- Shift proportionality: under `n ↦ n + d * 2^i` the key
`(m, b, Ax, Bx, Ay, By)` at every time `j ≤ i` is unchanged and
the arm shifts stay proportional to the slopes. -/
theorem cfgAfter_shift {d i n : ℕ} :
    ∀ j : ℕ, j ≤ i →
      (cfgAfter j (n + d * 2 ^ i)).m = (cfgAfter j n).m
      ∧ (cfgAfter j (n + d * 2 ^ i)).b = (cfgAfter j n).b
      ∧ (cfgAfter j (n + d * 2 ^ i)).Ax = (cfgAfter j n).Ax
      ∧ (cfgAfter j (n + d * 2 ^ i)).Bx = (cfgAfter j n).Bx
      ∧ (cfgAfter j (n + d * 2 ^ i)).Ay = (cfgAfter j n).Ay
      ∧ (cfgAfter j (n + d * 2 ^ i)).By = (cfgAfter j n).By
      ∧ (cfgAfter j (n + d * 2 ^ i)).x - (cfgAfter j n).x
          = d * (cfgAfter j n).Ax * 2 ^ (i - j)
      ∧ (cfgAfter j (n + d * 2 ^ i)).y - (cfgAfter j n).y
          = d * (cfgAfter j n).Ay * 2 ^ (i - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp [cfgAfter] <;> ring
  | succ j ih =>
    intro hj
    have hji : j < i := by omega
    obtain ⟨hm, hb, hAx, hBx, hAy, hBy, hx, hy⟩ := ih (by omega)
    set c := cfgAfter j n with hc
    set c' := cfgAfter j (n + d * 2 ^ i) with hc'
    have hsucc : cfgAfter (j + 1) n = stepCfg j c := rfl
    have hsucc' : cfgAfter (j + 1) (n + d * 2 ^ i) = stepCfg j c' := rfl
    -- letters agree: shifts are even since j < i
    have hpow : (2 : ℤ) ^ (i - j) = 2 * 2 ^ (i - (j + 1)) := by
      rw [show i - j = (i - (j + 1)) + 1 by omega, pow_succ]; ring
    have hp : (c'.x % 2).toNat = (c.x % 2).toNat := by
      have hev : c'.x = c.x + 2 * (d * c.Ax * 2 ^ (i - (j + 1))) := by
        rw [hpow] at hx; linarith [hx]
      rw [hev]
      have : (c.x + 2 * (d * c.Ax * 2 ^ (i - (j + 1)))) % 2
          = c.x % 2 := by omega
      rw [this]
    have hq : (c'.y % 2).toNat = (c.y % 2).toNat := by
      have hev : c'.y = c.y + 2 * (d * c.Ay * 2 ^ (i - (j + 1))) := by
        rw [hpow] at hy; linarith [hy]
      rw [hev]
      have : (c.y + 2 * (d * c.Ay * 2 ^ (i - (j + 1)))) % 2
          = c.y % 2 := by omega
      rw [this]
    have hr : refl c'.m (c'.x % 2).toNat c'.b
        ↔ refl c.m (c.x % 2).toNat c.b := by
      rw [hm, hb, hp]
    -- one-arm shift update
    have hshift : ∀ (z z' A : ℤ) (p : ℕ),
        z' - z = d * A * 2 ^ (i - j) → (z' % 2).toNat = p →
        (z % 2).toNat = p →
        T z' - T z = d * nextA A p * 2 ^ (i - (j + 1)) := by
      intro z z' A p hz hz' hz0
      have h2 := two_mul_T z
      have h2' := two_mul_T z'
      by_cases hp1 : p = 1
      · have e1 : z % 2 = 1 := by omega
        have e2 : z' % 2 = 1 := by omega
        rw [ite_eq_left e1] at h2
        rw [ite_eq_left e2] at h2'
        unfold nextA
        rw [ite_eq_left hp1, hpow] at *
        linarith [hz, h2, h2']
      · have e1 : z % 2 = 0 := by omega
        have e2 : z' % 2 = 0 := by omega
        rw [ite_eq_right (by omega : ¬ z % 2 = 1)] at h2
        rw [ite_eq_right (by omega : ¬ z' % 2 = 1)] at h2'
        unfold nextA
        rw [ite_eq_right hp1, hpow] at *
        linarith [hz, h2, h2']
    by_cases hrefl : refl c.m (c.x % 2).toNat c.b
    · have hrefl' : refl c'.m (c'.x % 2).toNat c'.b := hr.mpr hrefl
      have hstep : stepCfg j c =
          ⟨gradeNext c.m (c.x % 2).toNat c.b,
           interceptNext c.m (c.x % 2).toNat c.b,
           T c.y, T c.x,
           nextA c.Ay (c.y % 2).toNat, nextB j c.By (c.y % 2).toNat,
           nextA c.Ax (c.x % 2).toNat, nextB j c.Bx (c.x % 2).toNat⟩ := by
        unfold stepCfg; rw [ite_eq_left hrefl]
      have hstep' : stepCfg j c' =
          ⟨gradeNext c'.m (c'.x % 2).toNat c'.b,
           interceptNext c'.m (c'.x % 2).toNat c'.b,
           T c'.y, T c'.x,
           nextA c'.Ay (c'.y % 2).toNat, nextB j c'.By (c'.y % 2).toNat,
           nextA c'.Ax (c'.x % 2).toNat,
           nextB j c'.Bx (c'.x % 2).toNat⟩ := by
        unfold stepCfg; rw [ite_eq_left hrefl']
      rw [hsucc, hsucc', hstep, hstep', hm, hb, hAx, hBx, hAy, hBy,
        hp, hq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        hshift c.y c'.y c.Ay (c.y % 2).toNat hy hq rfl,
        hshift c.x c'.x c.Ax (c.x % 2).toNat hx hp rfl⟩
    · have hrefl' : ¬ refl c'.m (c'.x % 2).toNat c'.b :=
        fun h => hrefl (hr.mp h)
      have hstep : stepCfg j c =
          ⟨gradeNext c.m (c.x % 2).toNat c.b,
           interceptNext c.m (c.x % 2).toNat c.b,
           T c.x, T c.y,
           nextA c.Ax (c.x % 2).toNat, nextB j c.Bx (c.x % 2).toNat,
           nextA c.Ay (c.y % 2).toNat, nextB j c.By (c.y % 2).toNat⟩ := by
        unfold stepCfg; rw [ite_eq_right hrefl]
      have hstep' : stepCfg j c' =
          ⟨gradeNext c'.m (c'.x % 2).toNat c'.b,
           interceptNext c'.m (c'.x % 2).toNat c'.b,
           T c'.x, T c'.y,
           nextA c'.Ax (c'.x % 2).toNat,
           nextB j c'.Bx (c'.x % 2).toNat,
           nextA c'.Ay (c'.y % 2).toNat,
           nextB j c'.By (c'.y % 2).toNat⟩ := by
        unfold stepCfg; rw [ite_eq_right hrefl']
      rw [hsucc, hsucc', hstep, hstep', hm, hb, hAx, hBx, hAy, hBy,
        hp, hq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        hshift c.x c'.x c.Ax (c.x % 2).toNat hx hp rfl,
        hshift c.y c'.y c.Ay (c.y % 2).toNat hy hq rfl⟩

/-- Prefix invariance: letters before time `i` are unchanged under
`n ↦ n + d * 2^i` for any `d` (oddness not needed here). -/
theorem lowerLetter_prefix_eq {d i n : ℕ} {j : ℕ} (hj : j < i) :
    lowerLetter j (n + d * 2 ^ i) = lowerLetter j n := by
  obtain ⟨-, -, -, -, -, -, hx, -⟩ := cfgAfter_shift (d := d) (i := i)
    (n := n) j (by omega)
  unfold lowerLetter
  have hpow : (2 : ℤ) ^ (i - j) = 2 * 2 ^ (i - j - 1) := by
    rw [show i - j = (i - j - 1) + 1 by omega, pow_succ',
      show i - j - 1 + 1 - 1 = i - j - 1 by omega]
  have hev : (cfgAfter j (n + d * 2 ^ i)).x
      = (cfgAfter j n).x + 2 * (d * (cfgAfter j n).Ax * 2 ^ (i - j - 1)) := by
    rw [hpow] at hx; linarith [hx]
  rw [hev]
  have : ((cfgAfter j n).x
      + 2 * (d * (cfgAfter j n).Ax * 2 ^ (i - j - 1))) % 2
      = (cfgAfter j n).x % 2 := by omega
  rw [this]

/-- Letter flip: for odd `d`, the letter at time `i` flips under
`n ↦ n + d * 2^i`.  Oddness of `d` and of the slope `Ax` are both
load-bearing; the shift at time `i` is the odd number `d * Ax`. -/
theorem lowerLetter_flip_of_odd {d i n : ℕ} (hd : Odd d) :
    lowerLetter i (n + d * 2 ^ i) ≠ lowerLetter i n := by
  obtain ⟨-, -, -, -, -, -, hx, -⟩ := cfgAfter_shift (d := d) (i := i)
    (n := n) i le_rfl
  have hAx : Odd (cfgAfter i n).Ax := (cfgAfter_spec i n).2.2.2.1
  simp at hx
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hAx
  intro hcon
  unfold lowerLetter at hcon
  have h1 : (cfgAfter i (n + d * 2 ^ i)).x % 2
      = (cfgAfter i n).x % 2 := by
    have e1 : (cfgAfter i (n + d * 2 ^ i)).x % 2 = 0
        ∨ (cfgAfter i (n + d * 2 ^ i)).x % 2 = 1 := by omega
    have e2 : (cfgAfter i n).x % 2 = 0
        ∨ (cfgAfter i n).x % 2 = 1 := by omega
    rcases e1 with h' | h' <;> rcases e2 with h'' | h'' <;>
      simp [h', h''] at hcon ⊢
  have hcast : ((d : ℤ)) = 2 * a + 1 := by
    rw [ha]; push_cast; ring
  have heq : (cfgAfter i (n + d * 2 ^ i)).x
      = (cfgAfter i n).x + (2 * (2 * (a : ℤ) * b + a + b) + 1) := by
    have h3 : (cfgAfter i (n + d * 2 ^ i)).x
        = (cfgAfter i n).x + (d : ℤ) * (cfgAfter i n).Ax := by
      linarith [hx]
    rw [h3, hcast, hb]; ring
  omega

/-- The `d = 1` flip: letters `≤ i` are not determined by
`n mod 2^i`. -/
theorem lowerLetter_flip (i n : ℕ) :
    lowerLetter i (n + 2 ^ i) ≠ lowerLetter i n := by
  have h := lowerLetter_flip_of_odd (d := 1) (i := i) (n := n)
    (by norm_num)
  simpa using h

/-! ## Stage 11: triangular bijection + Markov counting

Implements the bijection/Markov audit n-f5be0d5ca0 (O4
n-09762c90f5 §3.2--3.3) on top of the stage-10 arms.  The code of
`n` at length `k` is LSB-first (bit `i` = lower letter at time
`i`), matching stage-6 `stateAfter`, which consumes `code % 2`
first; reversed word order would still permute `[0, 2^k)` but
would not identify the state (witness `k = 2, n = 1` in the
audit).  No stopping-time definition of `tau` is used: `hitTime`
is `min (tau, K)` along a code path, `durExpect` its expectation
over the first letter, and `absorbedBy` the predicate that the
config state has reached `(0, 0)`.  Markov naturally counts
`#{tau ≥ k}`, not `#{tau > k}`: `hitTime k = k ↔ ¬ absorbedBy
(k - 1)`, and `(k + 1) * #{tau > k} ≤ Σ min (tau, k)` is false
at `k = 1, 2` (audit script), so it is not claimed.  Still
missing for `hmerger`: inclusion `Cstar ⊆ {¬ absorbedBy (k-1)}`,
O3 epoch count, O4 assembly; existential `hP` untouched. -/

/-- Letters from time `i`, LSB-first: bit `j` is the lower letter
at time `i + j`. -/
def letterCodeFrom : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | i, k + 1, n =>
      lowerLetter i n + 2 * letterCodeFrom (i + 1) k n

/-- The length-`k` letter code of `n` (bit `i` = letter `i`). -/
def letterCode (k n : ℕ) : ℕ := letterCodeFrom 0 k n

/-- `min (tau, K)` along a code path, where `tau` is the first
hitting time of the absorbed state `(0, 0)`. -/
def hitTime : ℕ → ℕ × ℤ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, s, code =>
      if s = (0, 0) then 0
      else 1 + hitTime K (stepState s (code % 2)) (code / 2)

/-- Expected `min (tau, K)` over the first letter (the O4
duration expectation; stops at `(0, 0)`, unlike `occStop`, which
stops at grade `0`). -/
noncomputable def durExpect : ℕ → ℕ × ℤ → ℝ
  | 0, _ => 0
  | K + 1, s =>
      if s = (0, 0) then 0
      else 1 + (durExpect K (stepState s 0)
        + durExpect K (stepState s 1)) / 2

/-- The config state of `n` has reached `(0, 0)` by time `k`. -/
def absorbedBy (k n : ℕ) : Prop :=
  ∃ i ∈ Finset.range (k + 1),
    ((cfgAfter i n).m, (cfgAfter i n).b) = (0, 0)

instance (k n : ℕ) : Decidable (absorbedBy k n) := by
  unfold absorbedBy
  infer_instance

theorem letterCodeFrom_succ (i k n : ℕ) :
    letterCodeFrom i (k + 1) n
      = lowerLetter i n + 2 * letterCodeFrom (i + 1) k n := rfl

/-- Top-bit decomposition of the code. -/
theorem letterCodeFrom_succ_top : ∀ (k i n : ℕ),
    letterCodeFrom i (k + 1) n
      = letterCodeFrom i k n + lowerLetter (i + k) n * 2 ^ k
  | 0, i, n => by simp [letterCodeFrom]
  | k + 1, i, n => by
      rw [letterCodeFrom_succ, letterCodeFrom_succ_top k (i + 1) n,
        letterCodeFrom_succ]
      have hidx : i + (k + 1) = i + 1 + k := by ring
      rw [hidx, pow_succ]
      ring

theorem letterCode_succ_top (k n : ℕ) :
    letterCode (k + 1) n
      = letterCode k n + lowerLetter k n * 2 ^ k := by
  have h := letterCodeFrom_succ_top k 0 n
  simpa [letterCode] using h

theorem letterCodeFrom_lt : ∀ (k i n : ℕ),
    letterCodeFrom i k n < 2 ^ k
  | 0, _, _ => by simp [letterCodeFrom]
  | k + 1, i, n => by
      rw [letterCodeFrom_succ_top]
      have ih := letterCodeFrom_lt k i n
      have hl := lowerLetter_le_one (i + k) n
      have hpow : (0 : ℕ) < 2 ^ k := by positivity
      have hmul : lowerLetter (i + k) n * 2 ^ k ≤ 2 ^ k := by
        calc lowerLetter (i + k) n * 2 ^ k ≤ 1 * 2 ^ k := by
              gcongr
          _ = 2 ^ k := one_mul _
      have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
        rw [pow_succ]; ring
      omega

theorem letterCode_lt (k n : ℕ) : letterCode k n < 2 ^ k :=
  letterCodeFrom_lt k 0 n

/-- Bit `i` of the length-`k` code is the letter at time `i`. -/
theorem letterCode_bit {k i n : ℕ} (hi : i < k) :
    (letterCode k n / 2 ^ i) % 2 = lowerLetter i n := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
      rw [letterCode_succ_top]
      by_cases hik : i = k
      · subst hik
        have hlt := letterCode_lt i n
        have hpow : (0 : ℕ) < 2 ^ i := by positivity
        have hdiv : (letterCode i n + lowerLetter i n * 2 ^ i)
            / 2 ^ i = lowerLetter i n := by
          rw [mul_comm (lowerLetter i n) (2 ^ i),
            Nat.add_mul_div_left _ _ hpow,
            Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv]
        have hl := lowerLetter_le_one i n
        omega
      · have hi' : i < k := by omega
        have ih := ih (i := i) hi'
        have hpow : (0 : ℕ) < 2 ^ i := by positivity
        have hsplit : (2 : ℕ) ^ k = 2 ^ i * 2 ^ (k - i) := by
          rw [← pow_add]
          congr 1
          omega
        have hdiv : (letterCode k n + lowerLetter k n * 2 ^ k)
            / 2 ^ i
            = letterCode k n / 2 ^ i
              + lowerLetter k n * 2 ^ (k - i) := by
          have hterm : lowerLetter k n * 2 ^ k
              = 2 ^ i * (lowerLetter k n * 2 ^ (k - i)) := by
            rw [hsplit]; ring
          rw [hterm, Nat.add_mul_div_left _ _ hpow]
        rw [hdiv]
        have heven : 2 ∣ lowerLetter k n * 2 ^ (k - i) := by
          have h1 : 1 ≤ k - i := by omega
          obtain ⟨t, ht⟩ : ∃ t, k - i = t + 1 := ⟨k - i - 1, by omega⟩
          rw [ht, pow_succ]
          exact ⟨lowerLetter k n * 2 ^ t, by ring⟩
        omega

/-- Prefix invariance of the code: letters `< k` do not see a
shift by a multiple of `2 ^ k` (any multiplier; oddness is only
needed for the flip at bit `k`). -/
theorem letterCode_shift : ∀ (k n d : ℕ),
    letterCode k (n + d * 2 ^ k) = letterCode k n := by
  intro k
  induction k with
  | zero => intro n d; rfl
  | succ k ih =>
      intro n d
      rw [letterCode_succ_top, letterCode_succ_top]
      have hpre : letterCode k (n + d * 2 ^ (k + 1))
          = letterCode k n := by
        have h := ih (n := n) (d := 2 * d)
        have hpow : d * 2 ^ (k + 1) = 2 * d * 2 ^ k := by
          rw [pow_succ]; ring
        rw [hpow]
        exact h
      have hflip : lowerLetter k (n + d * 2 ^ (k + 1))
          = lowerLetter k n :=
        lowerLetter_prefix_eq (d := d) (i := k + 1)
          (n := n) (j := k) (by omega)
      rw [hpre, hflip]

theorem letterCode_mod (k n : ℕ) :
    letterCode k (n % 2 ^ k) = letterCode k n := by
  have h : n = n % 2 ^ k + (n / 2 ^ k) * 2 ^ k := by
    have h1 := Nat.mod_add_div n (2 ^ k)
    rw [mul_comm]
    exact h1.symm
  conv_rhs => rw [h]
  exact (letterCode_shift k (n % 2 ^ k) (n / 2 ^ k)).symm

/-- Triangular injectivity: the length-`k` code separates
residues mod `2 ^ k`.  The flip at bit `k - 1` (arms stage) is
load-bearing: length `k - 1` codes on `[0, 2 ^ k)` have every
fiber of size exactly `2`. -/
theorem letterCode_inj {k n m : ℕ} (hn : n < 2 ^ k)
    (hm : m < 2 ^ k) (h : letterCode k n = letterCode k m) :
    n = m := by
  induction k generalizing n m with
  | zero => simp at hn hm; omega
  | succ k ih =>
      rw [letterCode_succ_top, letterCode_succ_top] at h
      have hpow : (0 : ℕ) < 2 ^ k := by positivity
      have hlt_n := letterCode_lt k n
      have hlt_m := letterCode_lt k m
      have hl_n := lowerLetter_le_one k n
      have hl_m := lowerLetter_le_one k m
      have hmod : letterCode k n = letterCode k m := by
        have h1 : (letterCode k n + lowerLetter k n * 2 ^ k)
            % 2 ^ k = letterCode k n % 2 ^ k := by
          rw [mul_comm (lowerLetter k n) (2 ^ k),
            Nat.add_mul_mod_self_left]
        have h2 : (letterCode k m + lowerLetter k m * 2 ^ k)
            % 2 ^ k = letterCode k m % 2 ^ k := by
          rw [mul_comm (lowerLetter k m) (2 ^ k),
            Nat.add_mul_mod_self_left]
        rw [h] at h1
        rw [h1] at h2
        rwa [Nat.mod_eq_of_lt hlt_n, Nat.mod_eq_of_lt hlt_m] at h2
      have htop : lowerLetter k n = lowerLetter k m := by
        have hmul : lowerLetter k n * 2 ^ k
            = lowerLetter k m * 2 ^ k := by omega
        exact Nat.mul_right_cancel hpow hmul
      have hres : n % 2 ^ k = m % 2 ^ k := by
        have e1 : letterCode k (n % 2 ^ k) = letterCode k n :=
          letterCode_mod k n
        have e2 : letterCode k (m % 2 ^ k) = letterCode k m :=
          letterCode_mod k m
        apply ih (Nat.mod_lt _ hpow) (Nat.mod_lt _ hpow)
        rw [e1, e2, hmod]
      have h2k : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
        rw [pow_succ]; ring
      by_cases hcase : n < 2 ^ k
      · by_cases hcase' : m < 2 ^ k
        · have e1 : n % 2 ^ k = n := Nat.mod_eq_of_lt hcase
          have e2 : m % 2 ^ k = m := Nat.mod_eq_of_lt hcase'
          omega
        · -- m = (m % 2^k) + 2^k, top letters flip: contradiction
          have hm_eq : m = n + 2 ^ k := by
            have e1 : n % 2 ^ k = n := Nat.mod_eq_of_lt hcase
            have hdiv : m / 2 ^ k = 1 :=
              Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ k) (m := m)
                (by omega) (by omega)
            have h3 := Nat.mod_add_div m (2 ^ k)
            rw [hdiv] at h3
            omega
          have hflip := lowerLetter_flip k n
          rw [hm_eq] at htop
          exact absurd htop.symm hflip
      · by_cases hcase' : m < 2 ^ k
        · have hn_eq : n = m + 2 ^ k := by
            have e2 : m % 2 ^ k = m := Nat.mod_eq_of_lt hcase'
            have hdiv : n / 2 ^ k = 1 :=
              Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ k) (m := n)
                (by omega) (by omega)
            have h3 := Nat.mod_add_div n (2 ^ k)
            rw [hdiv] at h3
            omega
          have hflip := lowerLetter_flip k m
          rw [hn_eq] at htop
          exact absurd htop hflip
        · have hdiv_n : n / 2 ^ k = 1 :=
            Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ k) (m := n)
              (by omega) (by omega)
          have hdiv_m : m / 2 ^ k = 1 :=
            Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ k) (m := m)
              (by omega) (by omega)
          have h3 := Nat.mod_add_div n (2 ^ k)
          have h4 := Nat.mod_add_div m (2 ^ k)
          rw [hdiv_n] at h3
          rw [hdiv_m] at h4
          omega

theorem letterCode_injOn (k : ℕ) :
    Set.InjOn (letterCode k) (Set.Ico 0 (2 ^ k)) := by
  intro n hn m hm h
  simp only [Set.mem_Ico] at hn hm
  exact letterCode_inj hn.2 hm.2 h

/-- State identification: running the code through `stateAfter`
lands on the config state.  This is where LSB-first is
load-bearing. -/
theorem stateAfter_letterCodeFrom : ∀ (k i n : ℕ),
    stateAfter ((cfgAfter i n).m, (cfgAfter i n).b) k
        (letterCodeFrom i k n)
      = ((cfgAfter (i + k) n).m, (cfgAfter (i + k) n).b)
  | 0, i, n => by simp [letterCodeFrom, stateAfter]
  | k + 1, i, n => by
      have hcode : letterCodeFrom i (k + 1) n
          = lowerLetter i n + 2 * letterCodeFrom (i + 1) k n := rfl
      have hl := lowerLetter_le_one i n
      have hmod : letterCodeFrom i (k + 1) n % 2
          = lowerLetter i n := by rw [hcode]; omega
      have hdiv : letterCodeFrom i (k + 1) n / 2
          = letterCodeFrom (i + 1) k n := by rw [hcode]; omega
      have hstep : stepState ((cfgAfter i n).m, (cfgAfter i n).b)
            (lowerLetter i n)
          = ((cfgAfter (i + 1) n).m, (cfgAfter (i + 1) n).b) :=
        (cfgAfter_state_succ i n).symm
      show stateAfter _ (k + 1) _ = _
      rw [show stateAfter ((cfgAfter i n).m, (cfgAfter i n).b)
            (k + 1) (letterCodeFrom i (k + 1) n)
          = stateAfter
              (stepState ((cfgAfter i n).m, (cfgAfter i n).b)
                (letterCodeFrom i (k + 1) n % 2)) k
              (letterCodeFrom i (k + 1) n / 2) from rfl,
        hmod, hdiv, hstep,
        stateAfter_letterCodeFrom k (i + 1) n]
      have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx]

theorem stateAfter_letterCode (k n : ℕ) :
    stateAfter (1, 2) k (letterCode k n)
      = ((cfgAfter k n).m, (cfgAfter k n).b) := by
  have h := stateAfter_letterCodeFrom k 0 n
  rw [show ((cfgAfter 0 n).m, (cfgAfter 0 n).b) = (1, 2)
    from rfl] at h
  simpa [letterCode] using h

theorem durExpect_nonneg : ∀ (K : ℕ) (s : ℕ × ℤ),
    0 ≤ durExpect K s
  | 0, _ => by simp [durExpect]
  | K + 1, s => by
      by_cases hs : s = (0, 0)
      · simp [durExpect, hs]
      · have h0 := durExpect_nonneg K (stepState s 0)
        have h1 := durExpect_nonneg K (stepState s 1)
        simp only [durExpect, hs, if_false]
        linarith

theorem durExpect_le : ∀ (K : ℕ) (s : ℕ × ℤ),
    durExpect K s ≤ K
  | 0, _ => by simp [durExpect]
  | K + 1, s => by
      by_cases hs : s = (0, 0)
      · simp [durExpect, hs]
        positivity
      · have h0 := durExpect_le K (stepState s 0)
        have h1 := durExpect_le K (stepState s 1)
        simp only [durExpect, hs, if_false]
        push_cast
        linarith

/-- Splitting a length-`K + 1` code sum by the first letter
(parity), as in stage-6 `sum_stateAfter_succ`. -/
theorem sum_range_two_pow_succ (f : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range (2 ^ (K + 1)), f n
      = ∑ k ∈ Finset.range (2 ^ K), f (2 * k)
        + ∑ k ∈ Finset.range (2 ^ K), f (2 * k + 1) := by
  have hbij : ∑ n ∈ Finset.range (2 ^ (K + 1)), f n
      = ∑ pk ∈ Finset.range 2 ×ˢ Finset.range (2 ^ K),
          f (2 * pk.2 + pk.1) := by
    apply Finset.sum_nbij' (fun n => (n % 2, n / 2))
      (fun pk => 2 * pk.2 + pk.1)
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_product, Finset.mem_range]
      constructor
      · omega
      · have h2 : (2 : ℕ) ^ (K + 1) = 2 * 2 ^ K := by
          rw [pow_succ]; ring
        omega
    · intro pk hpk
      simp only [Finset.mem_product, Finset.mem_range] at hpk
      simp only [Finset.mem_range]
      have h2 : (2 : ℕ) ^ (K + 1) = 2 * 2 ^ K := by
        rw [pow_succ]; ring
      omega
    · intro n hn
      omega
    · intro pk hpk
      simp only [Finset.mem_product, Finset.mem_range] at hpk
      obtain ⟨h1, -⟩ := hpk
      apply Prod.ext <;> dsimp only <;> omega
    · intro n hn
      congr 1
      omega
  rw [hbij, Finset.sum_product]
  norm_num [Finset.sum_range_succ]

/-- The code sum of `hitTime` is `2 ^ K` times the duration
expectation.  This half needs no bijection. -/
theorem sum_hitTime_code : ∀ (K : ℕ) (s : ℕ × ℤ),
    ∑ code ∈ Finset.range (2 ^ K), (hitTime K s code : ℝ)
      = 2 ^ K * durExpect K s
  | 0, s => by simp [hitTime, durExpect]
  | K + 1, s => by
      rw [sum_range_two_pow_succ]
      by_cases hs : s = (0, 0)
      · subst hs
        simp only [hitTime, durExpect, if_true, Nat.cast_zero,
          Finset.sum_const_zero, mul_zero, add_zero]
      · have heven : ∀ k : ℕ,
            hitTime (K + 1) s (2 * k)
              = 1 + hitTime K (stepState s 0) k := by
          intro k
          have h1 : (2 * k) % 2 = 0 := by omega
          have h2 : (2 * k) / 2 = k := by omega
          simp [hitTime, hs, h1, h2]
        have hodd : ∀ k : ℕ,
            hitTime (K + 1) s (2 * k + 1)
              = 1 + hitTime K (stepState s 1) k := by
          intro k
          have h1 : (2 * k + 1) % 2 = 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          simp [hitTime, hs, h1, h2]
        have heven' : ∀ k : ℕ,
            (hitTime (K + 1) s (2 * k) : ℝ)
              = 1 + (hitTime K (stepState s 0) k : ℝ) := by
          intro k
          rw [heven k]
          push_cast
          ring
        have hodd' : ∀ k : ℕ,
            (hitTime (K + 1) s (2 * k + 1) : ℝ)
              = 1 + (hitTime K (stepState s 1) k : ℝ) := by
          intro k
          rw [hodd k]
          push_cast
          ring
        simp only [heven', hodd']
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range,
          sum_hitTime_code K (stepState s 0),
          sum_hitTime_code K (stepState s 1),
          nsmul_eq_mul]
        simp only [durExpect, hs, if_false]
        rw [pow_succ]
        push_cast
        ring

/-- `hitTime` along the actual letter code is the full horizon
iff the config state avoids `(0, 0)` at every earlier time. -/
theorem hitTime_letterCodeFrom_eq_iff : ∀ (K i n : ℕ),
    hitTime K ((cfgAfter i n).m, (cfgAfter i n).b)
        (letterCodeFrom i K n) = K
      ↔ ∀ j < K,
          ((cfgAfter (i + j) n).m, (cfgAfter (i + j) n).b)
            ≠ (0, 0)
  | 0, i, n => by simp [hitTime]
  | K + 1, i, n => by
      by_cases hs : ((cfgAfter i n).m, (cfgAfter i n).b) = (0, 0)
      · have hhit : hitTime (K + 1)
            ((cfgAfter i n).m, (cfgAfter i n).b)
            (letterCodeFrom i (K + 1) n) = 0 := by
          simp [hitTime, hs]
        rw [hhit]
        constructor
        · intro h
          omega
        · intro h
          have h0 := h 0 (by omega)
          exact (h0 (by simpa using hs)).elim
      · have hcode : letterCodeFrom i (K + 1) n
            = lowerLetter i n
              + 2 * letterCodeFrom (i + 1) K n := rfl
        have hl := lowerLetter_le_one i n
        have hmod : letterCodeFrom i (K + 1) n % 2
            = lowerLetter i n := by rw [hcode]; omega
        have hdiv : letterCodeFrom i (K + 1) n / 2
            = letterCodeFrom (i + 1) K n := by rw [hcode]; omega
        have hstep : stepState
              ((cfgAfter i n).m, (cfgAfter i n).b)
              (lowerLetter i n)
            = ((cfgAfter (i + 1) n).m, (cfgAfter (i + 1) n).b) :=
          (cfgAfter_state_succ i n).symm
        have hhit : hitTime (K + 1)
            ((cfgAfter i n).m, (cfgAfter i n).b)
            (letterCodeFrom i (K + 1) n)
            = 1 + hitTime K
                ((cfgAfter (i + 1) n).m, (cfgAfter (i + 1) n).b)
                (letterCodeFrom (i + 1) K n) := by
          simp [hitTime, hs, hmod, hdiv, hstep]
        rw [hhit]
        have hiff := hitTime_letterCodeFrom_eq_iff K (i + 1) n
        constructor
        · intro h j hj
          by_cases hj0 : j = 0
          · subst hj0
            simpa using hs
          · have hK : hitTime K
                ((cfgAfter (i + 1) n).m, (cfgAfter (i + 1) n).b)
                (letterCodeFrom (i + 1) K n) = K := by omega
            have h' := hiff.mp hK (j - 1) (by omega)
            have hidx : i + 1 + (j - 1) = i + j := by omega
            rwa [hidx] at h'
        · intro h
          have hK : hitTime K
              ((cfgAfter (i + 1) n).m, (cfgAfter (i + 1) n).b)
              (letterCodeFrom (i + 1) K n) = K := by
            apply hiff.mpr
            intro j hj
            have h' := h (j + 1) (by omega)
            have hidx : i + (j + 1) = i + 1 + j := by omega
            rwa [hidx] at h'
          omega

theorem hitTime_letterCode_eq_iff {k n : ℕ} (hk : 1 ≤ k) :
    hitTime k (1, 2) (letterCode k n) = k
      ↔ ¬ absorbedBy (k - 1) n := by
  have h := hitTime_letterCodeFrom_eq_iff k 0 n
  simp only [letterCode] at *
  rw [show ((cfgAfter 0 n).m, (cfgAfter 0 n).b) = (1, 2) from rfl]
    at h
  rw [h]
  constructor
  · intro hall habs
    obtain ⟨i, hi, hstate⟩ := habs
    simp only [Finset.mem_range] at hi
    exact hall i (by omega) (by simpa using hstate)
  · intro hnot j hj
    intro hstate
    apply hnot
    exact ⟨j, by simp only [Finset.mem_range]; omega,
      by simpa using hstate⟩

/-- Config states at times `≤ K` do not see a shift by a
multiple of `2 ^ K` (from `cfgAfter_shift`).  Note `tau` itself
is not residue-determined (audit witnesses); only the truncated
predicate `absorbedBy (k - 1)` transfers across the octave. -/
theorem cfgAfter_state_shift {d K n : ℕ} {i : ℕ} (hi : i ≤ K) :
    ((cfgAfter i (n + d * 2 ^ K)).m,
      (cfgAfter i (n + d * 2 ^ K)).b)
      = ((cfgAfter i n).m, (cfgAfter i n).b) := by
  obtain ⟨hm, hb, -, -, -, -, -, -⟩ :=
    cfgAfter_shift (d := d) (i := K) (n := n) i hi
  rw [hm, hb]

theorem absorbedBy_shift {k n d : ℕ} :
    absorbedBy (k - 1) (n + d * 2 ^ k) ↔ absorbedBy (k - 1) n := by
  constructor <;> rintro ⟨i, hi, hstate⟩
  · simp only [Finset.mem_range] at hi
    exact ⟨i, by simp only [Finset.mem_range]; omega, by
      rwa [cfgAfter_state_shift (d := d) (K := k) (n := n)
        (i := i) (by omega)] at hstate⟩
  · simp only [Finset.mem_range] at hi
    exact ⟨i, by simp only [Finset.mem_range]; omega, by
      rw [cfgAfter_state_shift (d := d) (K := k) (n := n)
        (i := i) (by omega)]
      exact hstate⟩

/-- Markov counting: the number of residues mod `2 ^ k` not
absorbed by time `k - 1`, times `k`, is at most `2 ^ k` times
the expected truncated duration.  Sufficient, not necessary:
the slack is exactly the absorbed residues' `tau` sum. -/
theorem card_not_absorbed_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ)
        * (((Finset.range (2 ^ k)).filter
            (fun n => ¬ absorbedBy (k - 1) n)).card : ℝ)
      ≤ 2 ^ k * durExpect k (1, 2) := by
  have himage : (Finset.range (2 ^ k)).image (letterCode k)
      = Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro code hcode
      simp only [Finset.mem_image, Finset.mem_range] at hcode ⊢
      obtain ⟨n, -, rfl⟩ := hcode
      exact letterCode_lt k n
    · have hcard : ((Finset.range (2 ^ k)).image
            (letterCode k)).card = 2 ^ k := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro n hn m hm h
        simp only [Finset.mem_coe, Finset.mem_range] at hn hm
        exact letterCode_inj hn hm h
      rw [hcard, Finset.card_range]
  have hsum_n :
      ∑ n ∈ Finset.range (2 ^ k),
          (hitTime k (1, 2) (letterCode k n) : ℝ)
        = 2 ^ k * durExpect k (1, 2) := by
    calc ∑ n ∈ Finset.range (2 ^ k),
            (hitTime k (1, 2) (letterCode k n) : ℝ)
        = ∑ code ∈ (Finset.range (2 ^ k)).image (letterCode k),
            (hitTime k (1, 2) code : ℝ) := by
          rw [Finset.sum_image]
          intro n hn m hm h
          exact letterCode_inj (Finset.mem_range.mp hn)
            (Finset.mem_range.mp hm) h
      _ = ∑ code ∈ Finset.range (2 ^ k),
            (hitTime k (1, 2) code : ℝ) := by rw [himage]
      _ = 2 ^ k * durExpect k (1, 2) :=
          sum_hitTime_code k (1, 2)
  have hfilter :
      (k : ℝ)
          * (((Finset.range (2 ^ k)).filter
              (fun n => ¬ absorbedBy (k - 1) n)).card : ℝ)
        = ∑ n ∈ (Finset.range (2 ^ k)).filter
              (fun n => ¬ absorbedBy (k - 1) n),
            (hitTime k (1, 2) (letterCode k n) : ℝ) := by
    have hconst :
        ∑ n ∈ (Finset.range (2 ^ k)).filter
              (fun n => ¬ absorbedBy (k - 1) n),
            (hitTime k (1, 2) (letterCode k n) : ℝ)
          = ∑ _n ∈ (Finset.range (2 ^ k)).filter
              (fun n => ¬ absorbedBy (k - 1) n), (k : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      rw [(hitTime_letterCode_eq_iff hk).mpr hn.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hfilter, ← hsum_n]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro n _ _
    positivity

/-- Octave form: the count of non-absorbed rows in the octave
`[2 ^ k, 2 ^ (k + 1))` equals the residue count, so the Markov
bound applies verbatim.  Combined with the inclusion stage
(`Cstar ⊆ {¬ absorbedBy (k - 1)}`, separate) and O4's duration
bound, this is `hmerger`. -/
theorem card_not_absorbed_octave (k : ℕ) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ¬ absorbedBy (k - 1) n)).card
      = ((Finset.range (2 ^ k)).filter
          (fun n => ¬ absorbedBy (k - 1) n)).card := by
  apply Finset.card_nbij' (fun n => n - 2 ^ k) (fun n => n + 2 ^ k)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ico] at hn
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]; ring
    refine ⟨by omega, ?_⟩
    have hshift := absorbedBy_shift (k := k) (n := n - 2 ^ k)
      (d := 1)
    have heq : n - 2 ^ k + 1 * 2 ^ k = n := by omega
    rw [heq] at hshift
    exact fun h => hn.2 (hshift.mpr h)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range] at hn
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ico]
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]; ring
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hshift := absorbedBy_shift (k := k) (n := n) (d := 1)
    have heq : n + 1 * 2 ^ k = n + 2 ^ k := by ring
    rw [heq] at hshift
    exact fun h => hn.2 (hshift.mp h)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ico] at hn
    dsimp only
    omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range] at hn
    dsimp only
    omega

/-! ## Stage 12: `Cstar` inclusion (transfer §3.4)

Implements the inclusion audit n-43db2c7466 (O4 n-09762c90f5
§3.4, transfer n-373a5ca5f6): every candidate row
`n ∈ Cstar c k` is not absorbed at any date `i` with
`i + rad k ≤ c k`, because ClockOK landing dates are
`≥ c k - rad k` and absorption at or before both landing dates
forces equal landing dates and values (minimality both ways; no
`FirstBelow` uniqueness needed).  At the glue centre
`k + rad k ≤ c k` already for `k ≥ 256` (margin 806 at
`k = 256`, not sharp: the bound holds from `k = 3` and fails at
`k = 2` by 1), so `Cstar ⊆ {¬ absorbedBy (k - 1)}` — exactly
the Markov set of stage 11, with `tau = k` excluded.  Combined
with stage 11 this gives `k * |Cstar c k| ≤ 2^k * durExpect k
(1, 2)`; the other half of `hmerger` is the duration bound
`durExpect k (1, 2) ≤ C_m * sqrt k` (O1--O4), and existential
`hP` is untouched.

Module placement: this stage needs both the assembly
`Cstar/ClockOK/FirstBelow` and the merger `cfgAfter`.  The
assembly and glue definitions are reproduced verbatim (bodies
identical to the minimal-chain assembly / merged module
n-e2466580ad) in the fresh namespaces `InclusionAssembly` /
`InclusionGlue`, as `HrestartGlue` did, so a later glue module
can identify them by `rfl` without declaration-name collisions.
Both landing dates are load-bearing (audit witness `n = 157`,
`H = 32`, `tau = 10`, `(tA, u) = (11, 19)`, `(tB, v) = (9, 25)`:
absorption before one date only does not force `u = v`); the
converse is false (clock failure, and value meeting without
balanced meeting at `n = 4`, state `(1, -4)` at date 11); the
stronger horizon `tau > c - rad ≈ 4.8k` is counting-incompatible
(octave `E[min (tau, K)] ≠ durExpect K (1, 2)` for `K > k`), so
the inclusion is consumed at horizon `k` exactly. -/

namespace InclusionAssembly

attribute [local instance] Classical.propDecidable

/-- The octave `[2^k, 2^(k+1))`. -/
def octave (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- `U k = ⌊√⌊√k⌋⌋`, so `H k = 2^(U k)` is about `2^(k^(1/4))`. -/
def U (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Landing height `H k = 2^(U k)`. -/
def H (k : ℕ) : ℕ := 2 ^ (U k)

/-- Clock-window radius. -/
def rad (k : ℕ) : ℕ := (Nat.sqrt k + 1) * (Nat.log2 k + 1)

/-- `t` is the first date at which the orbit of `x` drops below
`H k`: minimality is carried as data, no `Nat.find`. -/
def FirstBelow (k x t : ℕ) : Prop :=
  shortcutStep^[t] x < H k ∧ ∀ s < t, H k ≤ shortcutStep^[s] x

/-- Both arms `n` and `3n+2` first land below `H k` at dates
within `rad k` of the centre `c k`. -/
def ClockOK (c : ℕ → ℕ) (k n : ℕ) : Prop :=
  ∃ tA tB : ℕ,
    |(tA : ℤ) - c k| ≤ rad k ∧ |(tB : ℤ) - c k| ≤ rad k ∧
    FirstBelow k n tA ∧ FirstBelow k (3 * n + 2) tB

/-- Candidate rows: clock-ok octave starts whose two landing
values differ (`u ≠ v`). -/
noncomputable def Cstar (c : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (octave k).filter (fun n => ClockOK c k n ∧
    ∀ tA tB, FirstBelow k n tA → FirstBelow k (3 * n + 2) tB →
      shortcutStep^[tA] n ≠ shortcutStep^[tB] (3 * n + 2))

theorem mem_Cstar {c : ℕ → ℕ} {k n : ℕ} :
    n ∈ Cstar c k ↔ n ∈ octave k ∧ ClockOK c k n ∧
      ∀ tA tB, FirstBelow k n tA → FirstBelow k (3 * n + 2) tB →
        shortcutStep^[tA] n ≠ shortcutStep^[tB] (3 * n + 2) := by
  simp only [Cstar, Finset.mem_filter, and_assoc]

theorem mem_octave {k n : ℕ} :
    n ∈ octave k ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  simp [octave]

end InclusionAssembly

namespace InclusionGlue

/-- Assembly/clock/restart fourth-root scale, one definition. -/
def U (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Centre target `(k - U k) / (1 - log₂3/2)`. -/
noncomputable def centreTarget (k : ℕ) : ℝ :=
  ((k : ℝ) - U k) / (1 - Real.logb 2 3 / 2)

/-- Shared centre: ceiling of the target. -/
noncomputable def c (k : ℕ) : ℕ := ⌈centreTarget k⌉₊

lemma gamma_pos : (0 : ℝ) < 1 - Real.logb 2 3 / 2 := by
  have h : Real.logb 2 3 < 2 := by
    have h1 : Real.logb 2 (3 : ℝ) < Real.logb 2 ((2 : ℝ) ^ 2) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    norm_num at h1
    linarith
  linarith

lemma U_le_self (k : ℕ) : U k ≤ k := by
  unfold U
  exact le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self k)

lemma centreTarget_nonneg (k : ℕ) : 0 ≤ centreTarget k := by
  unfold centreTarget
  apply div_nonneg _ gamma_pos.le
  have h : (U k : ℝ) ≤ k := by exact_mod_cast U_le_self k
  linarith

end InclusionGlue

open InclusionAssembly in
/-- The config state of `n` is absorbed `(0, 0)` at date `i`
exactly (stage 11's `absorbedBy` splits by date). -/
def absorbedAt (i n : ℕ) : Prop :=
  (cfgAfter i n).m = 0 ∧ (cfgAfter i n).b = 0

theorem absorbedBy_iff_exists_absorbedAt (k n : ℕ) :
    absorbedBy k n ↔ ∃ i ≤ k, absorbedAt i n := by
  unfold absorbedBy absorbedAt
  constructor
  · rintro ⟨i, hi, h⟩
    rw [Finset.mem_range] at hi
    have hm := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    exact ⟨i, by omega, by simpa using hm, by simpa using hb⟩
  · rintro ⟨i, hi, hm, hb⟩
    exact ⟨i, Finset.mem_range.mpr (by omega), Prod.ext hm hb⟩

/-- Absorption at date `i` makes the two arms agree at every
later date `t ≥ i`, regardless of swap parity: the invariant
`Inv 0 0 x y` gives `x = y`, and the orbit disjunction identifies
`{x, y}` with the two arm iterates. -/
theorem arms_eq_of_absorbedAt {i n t : ℕ}
    (h : absorbedAt i n) (ht : i ≤ t) :
    shortcutStep^[t] n = shortcutStep^[t] (3 * n + 2) := by
  obtain ⟨hinv, -, -, -, -, -, horb⟩ := cfgAfter_spec i n
  rw [h.1, h.2] at hinv
  have hxy : (cfgAfter i n).x = (cfgAfter i n).y :=
    eq_of_inv_absorbed hinv
  have heq : T^[i] (n : ℤ) = T^[i] (3 * (n : ℤ) + 2) := by
    rcases horb with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [← hx, ← hy]; exact hxy
    · rw [← hx, ← hy]; exact hxy.symm
  have hnat : shortcutStep^[i] n = shortcutStep^[i] (3 * n + 2) := by
    have h1 := T_iter_natCast i n
    have h2 := T_iter_natCast i (3 * n + 2)
    push_cast at h2
    rw [h1, h2] at heq
    exact_mod_cast heq
  obtain ⟨d, rfl⟩ := Nat.le.dest ht
  rw [add_comm i d, Function.iterate_add_apply,
    Function.iterate_add_apply, hnat]

/-- Inclusion, natural horizon: a candidate row is not absorbed
at any date `i` with `i + rad k ≤ c k`.  ClockOK dates are
`≥ c k - rad k ≥ i`; absorption by then forces the arms to agree
at both dates, minimality forces the dates equal, and the
landing values then agree, contradicting `Cstar`. -/
theorem not_absorbedAt_of_mem_Cstar {c : ℕ → ℕ} {k n i : ℕ}
    (hn : n ∈ InclusionAssembly.Cstar c k)
    (hi : i + InclusionAssembly.rad k ≤ c k) :
    ¬ absorbedAt i n := by
  rw [InclusionAssembly.mem_Cstar] at hn
  obtain ⟨-, ⟨tA, tB, hA, hB, hFA, hFB⟩, hne⟩ := hn
  intro habs
  have hrad : (InclusionAssembly.rad k : ℤ) = InclusionAssembly.rad k := rfl
  have hiA : i ≤ tA := by
    have h := (abs_le.mp hA).1
    omega
  have hiB : i ≤ tB := by
    have h := (abs_le.mp hB).1
    omega
  have heqA := arms_eq_of_absorbedAt habs hiA
  have heqB := arms_eq_of_absorbedAt habs hiB
  have hBA : tB ≤ tA := by
    by_contra hlt
    push Not at hlt
    have h1 := hFB.2 tA hlt
    rw [← heqA] at h1
    exact absurd hFA.1 (not_lt.mpr h1)
  have hAB : tA ≤ tB := by
    by_contra hlt
    push Not at hlt
    have h1 := hFA.2 tB hlt
    rw [heqB] at h1
    exact absurd hFB.1 (not_lt.mpr h1)
  have ht : tA = tB := le_antisymm hAB hBA
  exact hne tA tB hFA hFB (by rw [ht]; exact heqB)

/-- Inclusion at horizon `k`: under the date bound
`k + rad k ≤ c k`, candidate rows are not absorbed by `k - 1`,
exactly stage 11's Markov set (`tau ≥ k`, `tau = k` excluded). -/
theorem Cstar_subset_not_absorbedBy {c : ℕ → ℕ} {k : ℕ}
    (hk : 1 ≤ k) (hdate : k + InclusionAssembly.rad k ≤ c k) :
    ∀ n ∈ InclusionAssembly.Cstar c k, ¬ absorbedBy (k - 1) n := by
  intro n hn habs
  rw [absorbedBy_iff_exists_absorbedAt] at habs
  obtain ⟨i, hi, habs⟩ := habs
  exact not_absorbedAt_of_mem_Cstar hn (by omega) habs

/-- Glue centre date bound: `k + rad k ≤ c k` for `k ≥ 256`.
Route: `log₂ 3 > 3/2` (certificate `2^3 < 3^2`), so the centre
target exceeds `4 * (k - U k)`; the integer bound
`rad k + 4 * U k ≤ 3 * k` for `k ≥ 256` finishes.  Threshold
256 is convenience, not sharp (bound holds from `k = 3`, fails
at `k = 2` by 1; margin at `k = 256` is 806). -/
theorem glue_centre_date_bound {k : ℕ} (hk : 256 ≤ k) :
    k + InclusionAssembly.rad k ≤ InclusionGlue.c k := by
  -- integer bound `rad k + 4 * U k ≤ 3 * k`
  set s := Nat.sqrt k with hs
  have hs16 : 16 ≤ s := by
    rw [hs, Nat.le_sqrt]; norm_num at hk ⊢; omega
  have hs2 : s ^ 2 ≤ k := Nat.sqrt_le' k
  have hklt : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  have h16s : 16 * s ≤ k := by nlinarith [hs2, hs16]
  have hU : InclusionAssembly.U k ≤ s :=
    Nat.sqrt_le_self s
  have hpow : ∀ s : ℕ, 16 ≤ s → (s + 1) ^ 2 ≤ 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ s hs ih =>
      have h1 : (s + 1 + 1) ^ 2 ≤ 2 * (s + 1) ^ 2 := by
        nlinarith [hs]
      calc (s + 1 + 1) ^ 2 ≤ 2 * (s + 1) ^ 2 := h1
        _ ≤ 2 * 2 ^ s := by omega
        _ = 2 ^ (s + 1) := by rw [pow_succ]; ring
  have hlog : Nat.log2 k + 1 ≤ s := by
    have hlt : k < 2 ^ s := by
      have h1 := hpow s hs16
      nlinarith [hklt, h1]
    have := (Nat.log2_lt (by omega : k ≠ 0)).mpr hlt
    omega
  have hrad : InclusionAssembly.rad k ≤ k + s := by
    unfold InclusionAssembly.rad
    have h1 : (s + 1) * (Nat.log2 k + 1) ≤ (s + 1) * s :=
      Nat.mul_le_mul_left _ hlog
    nlinarith [h1, hs2]
  have hint : InclusionAssembly.rad k + 4 * InclusionAssembly.U k
      ≤ 3 * k := by omega
  -- real bound: centre target exceeds `4 * (k - U k)`
  have hlogb : (3 : ℝ) / 2 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num)
      (3 / 2 : ℝ), hsq]
  have hden : (0 : ℝ) < 1 - Real.logb 2 3 / 2 :=
    InclusionGlue.gamma_pos
  have hden4 : 1 - Real.logb 2 3 / 2 < 1 / 4 := by linarith
  have hUk : InclusionGlue.U k = InclusionAssembly.U k := rfl
  have htarget : 4 * ((k : ℝ) - InclusionAssembly.U k)
      ≤ InclusionGlue.centreTarget k := by
    unfold InclusionGlue.centreTarget
    rw [hUk]
    rw [le_div_iff₀ hden]
    have hUle : (InclusionAssembly.U k : ℝ) ≤ k := by
      exact_mod_cast le_trans hU (by omega : s ≤ k)
    nlinarith [hden4, hUle, hden]
  have hceil : InclusionGlue.centreTarget k
      ≤ (InclusionGlue.c k : ℝ) := Nat.le_ceil _
  have hreal : ((k + InclusionAssembly.rad k : ℕ) : ℝ)
      ≤ (InclusionGlue.c k : ℝ) := by
    push_cast
    have hint' : (InclusionAssembly.rad k : ℝ)
        + 4 * (InclusionAssembly.U k : ℝ) ≤ 3 * k := by
      exact_mod_cast hint
    linarith [htarget, hceil, hint']
  exact_mod_cast hreal

/-- Inclusion + stage-11 Markov: `k * |Cstar c k|` is at most
`2^k * durExpect k (1, 2)` under the date bound.  The remaining
half of `hmerger` is `durExpect k (1, 2) ≤ C_m * sqrt k`
(O1--O4); existential `hP` is untouched. -/
theorem card_Cstar_mul_le {c : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hdate : k + InclusionAssembly.rad k ≤ c k) :
    (k : ℝ) * ((InclusionAssembly.Cstar c k).card : ℝ)
      ≤ 2 ^ k * durExpect k (1, 2) := by
  have hsub : InclusionAssembly.Cstar c k
      ⊆ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ¬ absorbedBy (k - 1) n) := by
    intro n hn
    rw [Finset.mem_filter]
    have hmem := (InclusionAssembly.mem_Cstar.mp hn).1
    rw [InclusionAssembly.mem_octave] at hmem
    exact ⟨Finset.mem_Ico.mpr hmem,
      Cstar_subset_not_absorbedBy hk hdate n hn⟩
  have hcard : ((InclusionAssembly.Cstar c k).card : ℝ)
      ≤ (((Finset.range (2 ^ k)).filter
          (fun n => ¬ absorbedBy (k - 1) n)).card : ℝ) := by
    rw [← card_not_absorbed_octave k]
    exact_mod_cast Finset.card_le_card hsub
  have hkpos : (0 : ℝ) ≤ k := by positivity
  calc (k : ℝ) * ((InclusionAssembly.Cstar c k).card : ℝ)
      ≤ (k : ℝ) * (((Finset.range (2 ^ k)).filter
          (fun n => ¬ absorbedBy (k - 1) n)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard hkpos
    _ ≤ 2 ^ k * durExpect k (1, 2) := card_not_absorbed_le k hk

/-- Glue-centre form: for `k ≥ 256`, candidate rows at the shared
centre satisfy the Markov bound with no date hypothesis. -/
theorem card_Cstar_glue_mul_le {k : ℕ} (hk : 256 ≤ k) :
    (k : ℝ) * ((InclusionAssembly.Cstar InclusionGlue.c k).card : ℝ)
      ≤ 2 ^ k * durExpect k (1, 2) :=
  card_Cstar_mul_le (by omega) (glue_centre_date_bound hk)


/-!
## Stage 13: O3 epoch count

Phase recursions (start/holding/excursion) on horizon `K`, following
the O3 audit n-0a0558bd61: `smallCount`/`largeCount` count epoch
starts at node times `< K` (small: `0 < |b| ≤ 2 * 10^6`; large:
`|b| > 2 * 10^6`; absorbed `(0, 0)` counts neither), the `Psi`
telescope with large-epoch reward `1/20` (not stage 5's `1/10`:
a holding-truncated large epoch only certifies margin `0.068`
through `epochPot`, so `1/10` is not certified by that route),
and the small-epoch trial value function `f(d)` of n-0a0558bd61
§3.  The polynomial-constant unrolling of n-d35a207fe2 would
improve `G` from astronomical to `~10^36`; it needs the
strengthened trial statement (ratio/quintic) formalized first,
so this stage lands the epoch-count bound with the value-function
constant and leaves the constant improvement as a follow-up.
Total expected epochs from `(1, 2)` is `≤ 301 * G + 240`,
uniform in `K`.  Neither callback is discharged; `hP` remains
open.
-/

/-- Epoch phase: `start` at an epoch start (grade `0`, just
returned or initial), `hold` in the grade-`0` holding phase,
`exc` in excursion (grade `≥ 1`).  Grade `0` alone does not
distinguish start from holding, and a start step to grade `1`
is excursion, not holding. -/
inductive EpochPhase
  | start
  | hold
  | exc
deriving DecidableEq

/-- Phase of a successor state `s'`: grade `≥ 1` is excursion;
return to grade `0` from excursion is a new epoch start;
grade `0` from start/holding stays holding. -/
def nextPhase (ph : EpochPhase) (s : ℕ × ℤ) : EpochPhase :=
  if s.1 = 0 then (if ph = .exc then .start else .hold)
  else .exc

/-- Generic phase expectation: reward `r` at node times `< K`,
terminal `t` at time `K`, averaged over lower letters. -/
noncomputable def phaseExpect (r t : EpochPhase → ℕ × ℤ → ℝ) :
    ℕ → EpochPhase → ℕ × ℤ → ℝ
  | 0, ph, s => t ph s
  | K + 1, ph, s => r ph s
      + (phaseExpect r t K (nextPhase ph (stepState s 0))
            (stepState s 0)
          + phaseExpect r t K (nextPhase ph (stepState s 1))
            (stepState s 1)) / 2

theorem phaseExpect_zero (r t : EpochPhase → ℕ × ℤ → ℝ)
    (ph : EpochPhase) (s : ℕ × ℤ) :
    phaseExpect r t 0 ph s = t ph s := rfl

theorem phaseExpect_succ (r t : EpochPhase → ℕ × ℤ → ℝ)
    (K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ) :
    phaseExpect r t (K + 1) ph s = r ph s
      + (phaseExpect r t K (nextPhase ph (stepState s 0))
            (stepState s 0)
          + phaseExpect r t K (nextPhase ph (stepState s 1))
            (stepState s 1)) / 2 := rfl

/-- Successor phases from `start` and `hold` agree: grade `0`
goes to `hold` from both, grade `≥ 1` to `exc` from both. -/
theorem nextPhase_start_hold (s : ℕ × ℤ) :
    nextPhase .start s = nextPhase .hold s := by
  unfold nextPhase
  split_ifs <;> rfl

theorem phaseExpect_nonneg {r t : EpochPhase → ℕ × ℤ → ℝ}
    (hr : ∀ ph s, 0 ≤ r ph s) (ht : ∀ ph s, 0 ≤ t ph s) :
    ∀ (K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ),
      0 ≤ phaseExpect r t K ph s := by
  intro K
  induction K with
  | zero => intro ph s; exact ht ph s
  | succ K ih =>
      intro ph s
      rw [phaseExpect_succ]
      have h0 := ih (nextPhase ph (stepState s 0)) (stepState s 0)
      have h1 := ih (nextPhase ph (stepState s 1)) (stepState s 1)
      linarith [hr ph s]

theorem phaseExpect_le {r t : EpochPhase → ℕ × ℤ → ℝ}
    {R T : ℝ} (hr : ∀ ph s, r ph s ≤ R)
    (ht : ∀ ph s, t ph s ≤ T) :
    ∀ (K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ),
      phaseExpect r t K ph s ≤ K * R + T := by
  intro K
  induction K with
  | zero =>
      intro ph s
      simp only [phaseExpect_zero, Nat.cast_zero, zero_mul,
        zero_add]
      exact ht ph s
  | succ K ih =>
      intro ph s
      rw [phaseExpect_succ]
      have h0 := ih (nextPhase ph (stepState s 0)) (stepState s 0)
      have h1 := ih (nextPhase ph (stepState s 1)) (stepState s 1)
      have hK : ((K + 1 : ℕ) : ℝ) * R + T
          = R + (K * R + T + (K * R + T)) / 2 := by
        push_cast; ring
      rw [hK]
      linarith [hr ph s]

/-- Horizon decomposition: `l + K` steps is `l` steps with
terminal value the remaining `K`-step expectation. -/
theorem phaseExpect_add (r t : EpochPhase → ℕ × ℤ → ℝ) :
    ∀ (l K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ),
      phaseExpect r t (l + K) ph s
        = phaseExpect r (fun ph s => phaseExpect r t K ph s)
            l ph s := by
  intro l
  induction l with
  | zero => intro K ph s; simp [phaseExpect_zero]
  | succ l ih =>
      intro K ph s
      have h1 : l + 1 + K = (l + K) + 1 := by omega
      rw [h1, phaseExpect_succ, phaseExpect_succ, ih, ih]

/-- Phase after following a word of lower letters. -/
def phaseAfter : List ℕ → EpochPhase → ℕ × ℤ → EpochPhase
  | [], ph, _ => ph
  | p :: w, ph, s =>
      phaseAfter w (nextPhase ph (stepState s p)) (stepState s p)


/-- Phase/state compatibility: excursion iff grade `≥ 1`.
Successor phases are always compatible, and the initial
states `(0, b)` (start/hold) and `(1, 2)` (exc) are. -/
def Compat (ph : EpochPhase) (s : ℕ × ℤ) : Prop :=
  (ph = .exc ↔ s.1 ≠ 0)

theorem nextPhase_compat (ph : EpochPhase) (s : ℕ × ℤ) :
    Compat (nextPhase ph s) s := by
  unfold Compat nextPhase
  by_cases h : s.1 = 0 <;> by_cases hph : ph = .exc <;>
    simp [h, hph]

theorem phaseAfter_compat {w : List ℕ} {ph : EpochPhase}
    {s : ℕ × ℤ} (h : Compat ph s) :
    Compat (phaseAfter w ph s) (runWord w s) := by
  induction w generalizing ph s with
  | nil => exact h
  | cons p w ih =>
      exact ih (nextPhase_compat ph (stepState s p))

/-- Terminal-average bound under compatibility. -/
theorem phaseExpect_zero_le_of_compat
    {t : EpochPhase → ℕ × ℤ → ℝ} {G : ℝ}
    (ht : ∀ ph s, Compat ph s → t ph s ≤ G) :
    ∀ (l : ℕ) (ph : EpochPhase) (s : ℕ × ℤ),
      Compat ph s → phaseExpect (fun _ _ => 0) t l ph s ≤ G := by
  intro l
  induction l with
  | zero => intro ph s h; exact ht ph s h
  | succ l ih =>
      intro ph s _
      rw [phaseExpect_succ]
      simp only [zero_add]
      have h0 := ih (nextPhase ph (stepState s 0))
        (stepState s 0) (nextPhase_compat ph _)
      have h1 := ih (nextPhase ph (stepState s 1))
        (stepState s 1) (nextPhase_compat ph _)
      linarith

/-- Path-average bound: with terminal values `≤ G` everywhere,
the `l`-step average is at most `(1 - 2^-l) * G + 2^-l * t_w`,
where `t_w` is the terminal value along one specified word
`w` of length `l` (the trial word). -/
theorem phaseExpect_word_le {t : EpochPhase → ℕ × ℤ → ℝ}
    {G : ℝ} (ht : ∀ ph s, Compat ph s → t ph s ≤ G) :
    ∀ (w : List ℕ) (ph : EpochPhase) (s : ℕ × ℤ),
      Compat ph s → (∀ p ∈ w, p ≤ 1) →
      phaseExpect (fun _ _ => 0) t w.length ph s
        ≤ (1 - (1 / 2 : ℝ) ^ w.length) * G
          + (1 / 2 : ℝ) ^ w.length
            * t (phaseAfter w ph s) (runWord w s) := by
  intro w
  induction w with
  | nil =>
      intro ph s _ _
      simp [phaseExpect_zero, phaseAfter, runWord]
  | cons p w ih =>
      intro ph s _ hp
      have hp1 : p ≤ 1 := hp p (by simp)
      have hw : ∀ q ∈ w, q ≤ 1 :=
        fun q hq => hp q (List.mem_cons_of_mem p hq)
      have hlen : (p :: w).length = w.length + 1 := rfl
      rw [hlen, phaseExpect_succ]
      simp only [zero_add]
      have hG : phaseExpect (fun _ _ => 0) t w.length
          (nextPhase ph (stepState s (1 - p))) (stepState s (1 - p))
          ≤ G :=
        phaseExpect_zero_le_of_compat ht w.length _ _
          (nextPhase_compat ph _)
      have hbranch := ih (nextPhase ph (stepState s p))
        (stepState s p) (nextPhase_compat ph _) hw
      have hpow : (1 / 2 : ℝ) ^ (w.length + 1)
          = (1 / 2 : ℝ) ^ w.length / 2 := by
        rw [pow_succ]; ring
      interval_cases p
      · simp only [Nat.reduceSub] at hG
        rw [hpow]
        have hpa : phaseAfter (0 :: w) ph s
            = phaseAfter w (nextPhase ph (stepState s 0))
              (stepState s 0) := rfl
        have hrw : runWord (0 :: w) s
            = runWord w (stepState s 0) := rfl
        rw [hpa, hrw]
        linarith
      · simp only [Nat.reduceSub] at hG
        rw [hpow]
        have hpa : phaseAfter (1 :: w) ph s
            = phaseAfter w (nextPhase ph (stepState s 1))
              (stepState s 1) := rfl
        have hrw : runWord (1 :: w) s
            = runWord w (stepState s 1) := rfl
        rw [hpa, hrw]
        linarith

/-- Small-epoch reward: `1` at a start with `0 < |b| ≤ 2*10^6`. -/
noncomputable def smallReward (ph : EpochPhase) (s : ℕ × ℤ) : ℝ :=
  if ph = .start ∧ s.2 ≠ 0 ∧ s.2.natAbs ≤ 2000000 then 1 else 0

/-- Large-epoch reward: `1` at a start with `|b| > 2*10^6`. -/
noncomputable def largeReward (ph : EpochPhase) (s : ℕ × ℤ) : ℝ :=
  if ph = .start ∧ 2000000 < s.2.natAbs then 1 else 0

/-- Expected number of small epoch starts at node times `< K`. -/
noncomputable def smallCount : ℕ → EpochPhase → ℕ × ℤ → ℝ :=
  phaseExpect smallReward (fun _ _ => 0)

/-- Expected number of large epoch starts at node times `< K`. -/
noncomputable def largeCount : ℕ → EpochPhase → ℕ × ℤ → ℝ :=
  phaseExpect largeReward (fun _ _ => 0)

theorem smallReward_nonneg (ph : EpochPhase) (s : ℕ × ℤ) :
    0 ≤ smallReward ph s := by
  unfold smallReward; split_ifs <;> norm_num

theorem smallReward_le_one (ph : EpochPhase) (s : ℕ × ℤ) :
    smallReward ph s ≤ 1 := by
  unfold smallReward; split_ifs <;> norm_num

theorem largeReward_nonneg (ph : EpochPhase) (s : ℕ × ℤ) :
    0 ≤ largeReward ph s := by
  unfold largeReward; split_ifs <;> norm_num

theorem smallCount_nonneg (K : ℕ) (ph : EpochPhase)
    (s : ℕ × ℤ) : 0 ≤ smallCount K ph s :=
  phaseExpect_nonneg smallReward_nonneg (fun _ _ => le_refl 0)
    K ph s

theorem largeCount_nonneg (K : ℕ) (ph : EpochPhase)
    (s : ℕ × ℤ) : 0 ≤ largeCount K ph s :=
  phaseExpect_nonneg largeReward_nonneg (fun _ _ => le_refl 0)
    K ph s

/-- Crude bound: at most one small start per node time. -/
theorem smallCount_le (K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ) :
    smallCount K ph s ≤ K := by
  have h := phaseExpect_le (r := smallReward)
    (t := fun _ _ => (0 : ℝ)) (R := 1) (T := 0)
    smallReward_le_one (fun _ _ => le_refl 0) K ph s
  simpa [smallCount] using h

/-- Start/hold alignment for `smallCount`: the two differ only
by the start reward at the current node. -/
theorem smallCount_start_eq (K : ℕ) (b : ℤ) :
    smallCount (K + 1) .start (0, b)
      = smallReward .start (0, b)
        + smallCount (K + 1) .hold (0, b) := by
  unfold smallCount
  rw [phaseExpect_succ, phaseExpect_succ]
  have hr : smallReward .hold (0, b) = 0 := by
    unfold smallReward; simp
  rw [hr, zero_add, nextPhase_start_hold, nextPhase_start_hold]

/-- Absorbed state counts no small epochs ever. -/
theorem smallCount_zero_state :
    ∀ (K : ℕ) (ph : EpochPhase), smallCount K ph (0, 0) = 0 := by
  intro K
  induction K with
  | zero => intro ph; rfl
  | succ K ih =>
      intro ph
      have hstep : ∀ p : ℕ, stepState (0, 0) p = (0, 0) := by
        intro p
        have hq : qOf p 0 = p := by simp [qOf]
        have hnr : ¬ refl 0 p 0 := by
          rintro ⟨-, hp1, hq0⟩
          rw [hq] at hq0
          omega
        have hg : gradeNext 0 p 0 = 0 := by
          unfold gradeNext
          rw [if_neg hnr, hq]
          simp
        unfold stepState interceptNext
        rw [if_neg hnr, hq, hg]
        simp
      unfold smallCount
      rw [phaseExpect_succ, hstep 0, hstep 1]
      have ih0 := ih (nextPhase ph (0, 0))
      unfold smallCount at ih0
      rw [ih0]
      have hr : smallReward ph (0, 0) = 0 := by
        unfold smallReward; simp
      rw [hr]; norm_num

/-- Trial success probability lower bound `p0 = 2^-23`
(stage-5 `trial_word_exists` word length `≤ 23`). -/
noncomputable def trialP : ℝ := (1 / 2 : ℝ) ^ 23

/-- Small/large threshold `2 * 10^6`, opaque so the exponent
in `trialP ^ epochD0` does not unfold during elaboration. -/
irreducible_def epochD0 : ℕ := 2000000

theorem epochD0_eq : epochD0 = 2000000 := epochD0_def

theorem epochD0_pos : 0 < epochD0 := by
  rw [epochD0_def]; omega

/-- Small-epoch value-function constant `G` of n-0a0558bd61 §3,
defined explicitly by solving `G = f(2*10^6) + 35` with
`f(d) = a (1 - p0^d) / (1 - p0)`, `a = 24 + (1 - p0) G`.
Astronomical (`log10 G ≈ 1.38 * 10^7`); sufficient, far from
sharp.  The polynomial improvement of n-d35a207fe2 is a
follow-up needing the strengthened trial statement. -/
noncomputable irreducible_def epochG : ℝ :=
  (24 * (1 - trialP ^ epochD0) / (1 - trialP) + 35)
    / trialP ^ epochD0

/-- Value function `f(d) = a (1 - p0^d) / (1 - p0)`. -/
noncomputable def epochF (d : ℕ) : ℝ :=
  (24 + (1 - trialP) * epochG) * (1 - trialP ^ d) / (1 - trialP)

theorem trialP_pos : 0 < trialP := by
  unfold trialP; positivity

theorem trialP_lt_one : trialP < 1 := by
  unfold trialP
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  omega

theorem epochG_pos : 0 < epochG := by
  rw [epochG_def]
  apply div_pos _ (pow_pos trialP_pos _)
  have hq : trialP ^ epochD0 < 1 :=
    pow_lt_one₀ trialP_pos.le trialP_lt_one
      (Nat.pos_iff_ne_zero.mp epochD0_pos)
  have h1 : 0 < 24 * (1 - trialP ^ epochD0) / (1 - trialP) := by
    apply div_pos _ (by linarith [trialP_lt_one])
    have hpos : 0 < 1 - trialP ^ epochD0 := by linarith
    exact mul_pos (by norm_num) hpos
  linarith

theorem epochF_nonneg (d : ℕ) : 0 ≤ epochF d := by
  unfold epochF
  apply div_nonneg _ (by linarith [trialP_lt_one])
  apply mul_nonneg
  · have hG := epochG_pos
    have hp := trialP_lt_one
    nlinarith
  · have h : trialP ^ d ≤ 1 :=
      pow_le_one₀ trialP_pos.le trialP_lt_one.le
    linarith

/-- Defining relation `f(2*10^6) = G - 35`. -/
theorem epochF_top : epochF epochD0 = epochG - 35 := by
  have hp0 : (1 : ℝ) - trialP ≠ 0 := by
    have := trialP_lt_one; positivity
  have hq0 : trialP ^ epochD0 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt trialP_pos)
  unfold epochF
  rw [epochG_def]
  set q : ℝ := trialP ^ epochD0 with hqdef
  field_simp
  ring

theorem epochF_mono {d e : ℕ} (h : d ≤ e) :
    epochF d ≤ epochF e := by
  unfold epochF
  apply div_le_div_of_nonneg_right _ (by linarith [trialP_lt_one])
  apply mul_le_mul_of_nonneg_left _ _
  · have hpow : trialP ^ e ≤ trialP ^ d :=
      pow_le_pow_of_le_one trialP_pos.le trialP_lt_one.le h
    linarith
  · have hG := epochG_pos
    have hp := trialP_lt_one
    nlinarith

theorem epochF_le_G {d : ℕ} (hd : d ≤ 2000000) :
    epochF d ≤ epochG := by
  have hd' : d ≤ epochD0 := by rw [epochD0_def]; exact hd
  have h := epochF_mono hd'
  rw [epochF_top] at h
  linarith

/-- Value-function recursion
`f(d+1) = 24 + p0 * f(d) + (1 - p0) * G`. -/
theorem epochF_succ (d : ℕ) :
    epochF (d + 1)
      = 24 + trialP * epochF d + (1 - trialP) * epochG := by
  have hp0 : (1 : ℝ) - trialP ≠ 0 := by
    have := trialP_lt_one; positivity
  unfold epochF
  field_simp
  ring

/-- Small-epoch bound, strong induction on horizon: generic
compatible `≤ G`, start `≤ f(|b|)`, refined holding
`≤ 23 + p0 * f(|b|-1) + (1-p0) * G` for `1 ≤ |b| ≤ 2*10^6`.
The refined holding step decomposes at the trial word
(stage-5 `trial_word_exists`): at most `ℓ ≤ 23` starts in the
first `ℓ` steps, trial paths (fraction `2^-ℓ ≥ p0`) end at a
compatible grade-`0` state with smaller `|b'|`, other paths
are generic `≤ G`. -/
theorem smallCount_bounds :
    ∀ K : ℕ,
      (∀ (ph : EpochPhase) (s : ℕ × ℤ), Compat ph s →
        smallCount K ph s ≤ epochG)
      ∧ (∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount K .start (0, b) ≤ epochF b.natAbs)
      ∧ (∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount K .hold (0, b)
            ≤ 23 + trialP * epochF (b.natAbs - 1)
              + (1 - trialP) * epochG) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ihK =>
    cases K with
    | zero =>
      refine ⟨fun ph s _ => ?_, fun b _ _ => ?_, fun b _ _ => ?_⟩
      · show smallCount 0 ph s ≤ epochG
        unfold smallCount
        rw [phaseExpect_zero]
        exact epochG_pos.le
      · show smallCount 0 .start (0, b) ≤ epochF b.natAbs
        unfold smallCount
        rw [phaseExpect_zero]
        exact epochF_nonneg _
      · show smallCount 0 .hold (0, b) ≤ _
        unfold smallCount
        rw [phaseExpect_zero]
        have h1 : 0 ≤ trialP * epochF (b.natAbs - 1) :=
          mul_nonneg trialP_pos.le (epochF_nonneg _)
        have h2 : 0 ≤ (1 - trialP) * epochG :=
          mul_nonneg (by linarith [trialP_lt_one]) epochG_pos.le
        linarith
    | succ K =>
      -- Refined holding first (uses only smaller horizons).
      have hHold : ∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount (K + 1) .hold (0, b)
            ≤ 23 + trialP * epochF (b.natAbs - 1)
              + (1 - trialP) * epochG := by
        intro b hb hbabs
        obtain ⟨w, b', hwlen, hrun, hdec, hwle⟩ :=
          trial_word_exists hb hbabs
        by_cases hK : K + 1 ≤ w.length
        · have hcrude := smallCount_le (K + 1) .hold (0, b)
          have h1 : 0 ≤ trialP * epochF (b.natAbs - 1) :=
            mul_nonneg trialP_pos.le (epochF_nonneg _)
          have h2 : 0 ≤ (1 - trialP) * epochG :=
            mul_nonneg (by linarith [trialP_lt_one])
              epochG_pos.le
          have h3 : ((K + 1 : ℕ) : ℝ) ≤ 23 := by
            exact_mod_cast (le_trans hK hwlen)
          linarith
        · push_neg at hK
          obtain ⟨K', hKK'⟩ := Nat.exists_eq_add_of_le hK.le
          have hwpos : 0 < w.length := by
            apply Nat.pos_of_ne_zero
            intro hlen
            have hw : w = [] :=
              List.eq_nil_of_length_eq_zero hlen
            subst hw
            simp [runWord] at hrun
            omega
          have hK'lt : K' < K + 1 := by omega
          obtain ⟨ihG, ihStart, ihHold⟩ := ihK K' hK'lt
          have hdecomp : smallCount (K + 1) .hold (0, b)
              = phaseExpect smallReward
                  (fun ph s => smallCount K' ph s)
                  w.length .hold (0, b) := by
            rw [hKK']
            unfold smallCount
            exact phaseExpect_add smallReward (fun _ _ => 0)
              w.length K' .hold (0, b)
          have hsplit : ∀ (l : ℕ) (ph : EpochPhase)
                (s : ℕ × ℤ),
              phaseExpect smallReward
                  (fun ph s => smallCount K' ph s) l ph s
                ≤ l + phaseExpect (fun _ _ => 0)
                    (fun ph s => smallCount K' ph s) l ph s := by
            intro l
            induction l with
            | zero => intro ph s; simp [phaseExpect_zero]
            | succ l ihl =>
                intro ph s
                rw [phaseExpect_succ, phaseExpect_succ]
                have h0 := ihl (nextPhase ph (stepState s 0))
                  (stepState s 0)
                have h1 := ihl (nextPhase ph (stepState s 1))
                  (stepState s 1)
                have hr := smallReward_le_one ph s
                have hcast : ((l + 1 : ℕ) : ℝ) = l + 1 := by
                  push_cast; ring
                rw [hcast]
                simp only [zero_add]
                linarith
          -- Endpoint phase is start or hold (compatible, grade 0).
          have hcompat : Compat (phaseAfter w .hold (0, b))
              (0, b') := by
            have h := phaseAfter_compat (w := w) (ph := .hold)
              (s := (0, b)) (by unfold Compat; simp)
            rwa [hrun] at h
          have hph : phaseAfter w .hold (0, b) = .start
              ∨ phaseAfter w .hold (0, b) = .hold := by
            unfold Compat at hcompat
            cases hphase : phaseAfter w .hold (0, b) with
            | start => exact Or.inl rfl
            | hold => exact Or.inr rfl
            | exc =>
                exfalso
                rw [hphase] at hcompat
                simp at hcompat
          have hend : smallCount K' (phaseAfter w .hold (0, b))
              (0, b') ≤ epochF b'.natAbs := by
            by_cases hb' : b' = 0
            · subst hb'
              rw [smallCount_zero_state]
              exact epochF_nonneg _
            · have hb'abs : b'.natAbs ≤ 2000000 := le_trans hdec.le hbabs
              rcases hph with hph | hph <;> rw [hph]
              · exact ihStart b' hb' hb'abs
              · have h := ihHold b' hb' hb'abs
                have hpos : 1 ≤ b'.natAbs :=
                  Int.natAbs_pos.mpr hb'
                have hrec := epochF_succ (b'.natAbs - 1)
                have hsucc : b'.natAbs - 1 + 1 = b'.natAbs := by
                  omega
                rw [hsucc] at hrec
                linarith
          have hword := phaseExpect_word_le
            (t := fun ph s => smallCount K' ph s)
            (G := epochG) ihG w .hold (0, b)
            (by unfold Compat; simp) hwle
          rw [hrun] at hword
          have hlen23 : ((w.length : ℕ) : ℝ) ≤ 23 := by
            exact_mod_cast hwlen
          have hq : trialP ≤ (1 / 2 : ℝ) ^ w.length := by
            unfold trialP
            apply pow_le_pow_of_le_one (by norm_num)
              (by norm_num) hwlen
          have hFle : epochF b'.natAbs
              ≤ epochF (b.natAbs - 1) :=
            epochF_mono (by omega)
          have hFleG : epochF (b.natAbs - 1) ≤ epochG :=
            epochF_le_G (by omega)
          have hq1 : (1 / 2 : ℝ) ^ w.length ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          rw [hdecomp]
          calc phaseExpect smallReward
                (fun ph s => smallCount K' ph s)
                w.length .hold (0, b)
              ≤ w.length + phaseExpect (fun _ _ => 0)
                  (fun ph s => smallCount K' ph s)
                  w.length .hold (0, b) :=
                hsplit w.length .hold (0, b)
            _ ≤ 23 + ((1 - (1 / 2 : ℝ) ^ w.length) * epochG
                  + (1 / 2 : ℝ) ^ w.length
                    * epochF b'.natAbs) := by
                have hterm : phaseExpect (fun _ _ => 0)
                    (fun ph s => smallCount K' ph s)
                    w.length .hold (0, b)
                    ≤ (1 - (1 / 2 : ℝ) ^ w.length) * epochG
                      + (1 / 2 : ℝ) ^ w.length
                        * epochF b'.natAbs := by
                  refine le_trans hword ?_
                  have hnn : (0:ℝ) ≤ (1 / 2 : ℝ) ^ w.length := by
                    positivity
                  nlinarith [hend, hnn]
                linarith
            _ ≤ 23 + trialP * epochF (b.natAbs - 1)
                  + (1 - trialP) * epochG := by
                nlinarith [hq, hq1, hFle, hFleG,
                  epochF_nonneg b'.natAbs,
                  epochF_nonneg (b.natAbs - 1), epochG_pos.le,
                  trialP_pos.le]
      have hStart : ∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount (K + 1) .start (0, b)
            ≤ epochF b.natAbs := by
        intro b hb hbabs
        rw [smallCount_start_eq]
        have hr : smallReward .start (0, b) = 1 := by
          unfold smallReward
          rw [if_pos ⟨rfl, hb, hbabs⟩]
        rw [hr]
        have h := hHold b hb hbabs
        have hpos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
        have hrec := epochF_succ (b.natAbs - 1)
        have hsucc : b.natAbs - 1 + 1 = b.natAbs := by omega
        rw [hsucc] at hrec
        linarith
      have hGen : ∀ (ph : EpochPhase) (s : ℕ × ℤ),
          Compat ph s → smallCount (K + 1) ph s ≤ epochG := by
        intro ph s hcompat
        by_cases hsmall : ph = .start ∧ s.2 ≠ 0
            ∧ s.2.natAbs ≤ 2000000
        · obtain ⟨rfl, hs2, hsabs⟩ := hsmall
          have hs1 : s.1 = 0 := by
            unfold Compat at hcompat
            by_contra hne
            exact absurd (hcompat.mpr hne) (by decide)
          have hseq : s = (0, s.2) := by
            cases s with
            | mk a b => simp at hs1 ⊢; exact hs1
          rw [hseq]
          exact le_trans (hStart s.2 hs2 hsabs)
            (epochF_le_G hsabs)
        · have hr : smallReward ph s = 0 := by
            unfold smallReward
            rw [if_neg hsmall]
          obtain ⟨ihG, -, -⟩ := ihK K (by omega)
          unfold smallCount
          rw [phaseExpect_succ, hr, zero_add]
          have h0 := ihG (nextPhase ph (stepState s 0))
            (stepState s 0) (nextPhase_compat ph _)
          have h1 := ihG (nextPhase ph (stepState s 1))
            (stepState s 1) (nextPhase_compat ph _)
          unfold smallCount at h0 h1
          linarith
      exact ⟨hGen, hStart, hHold⟩

theorem smallCount_le_G (K : ℕ) (ph : EpochPhase)
    (s : ℕ × ℤ) (h : Compat ph s) :
    smallCount K ph s ≤ epochG :=
  (smallCount_bounds K).1 ph s h

/-- Epoch terminal `Psi` from an excursion state: `log (1 + D')`
on return to grade `0`, `log (1 + V^2)` if cut mid-excursion. -/
noncomputable def potPsiStop : ℕ → ℕ × ℤ → ℝ
  | 0, s => Real.log (1 + Vpot s.1 s.2 ^ 2)
  | K + 1, s => if s.1 = 0 then Real.log (1 + |(s.2 : ℝ)|)
      else (potPsiStop K (stepState s 0)
        + potPsiStop K (stepState s 1)) / 2

/-- Epoch terminal `Psi` from grade-`0` intercept `b`:
holding steps while `b` is even, then `potPsiStop`. -/
noncomputable def epochPsi : ℕ → ℤ → ℝ
  | 0, b => Real.log (1 + |(b : ℝ)|)
  | K + 1, b => if Even b then
        (epochPsi K (b / 2) + epochPsi K (3 * b / 2)) / 2
      else (potPsiStop K (stepState (0, b) 0)
          + potPsiStop K (stepState (0, b) 1)) / 2

theorem log_one_add_abs_le (b : ℤ) :
    Real.log (1 + |(b : ℝ)|)
      ≤ 2 * Real.log (1 + Real.sqrt |(b : ℝ)|) := by
  have h : 1 + |(b : ℝ)| ≤ (1 + Real.sqrt |(b : ℝ)|) ^ 2 := by
    have hsq : Real.sqrt |(b : ℝ)| ^ 2 = |(b : ℝ)| :=
      Real.sq_sqrt (abs_nonneg _)
    nlinarith [Real.sqrt_nonneg |(b : ℝ)|]
  calc Real.log (1 + |(b : ℝ)|)
      ≤ Real.log ((1 + Real.sqrt |(b : ℝ)|) ^ 2) :=
        Real.log_le_log (by positivity) h
    _ = 2 * Real.log (1 + Real.sqrt |(b : ℝ)|) := by
        rw [Real.log_pow]; norm_num

theorem Vpot_zero_eq (b : ℤ) :
    Vpot 0 b = Real.sqrt |(b : ℝ)| := by
  unfold Vpot wOf Lval
  simp

/-- Jensen: `potPsiStop ≤ 2 log (1 + potStop)`. -/
theorem potPsiStop_le : ∀ (K : ℕ) (s : ℕ × ℤ),
    potPsiStop K s ≤ 2 * Real.log (1 + potStop K s) := by
  intro K
  induction K with
  | zero =>
      intro s
      show Real.log (1 + Vpot s.1 s.2 ^ 2)
        ≤ 2 * Real.log (1 + potStop 0 s)
      have hpot : potStop 0 s = Vpot s.1 s.2 := rfl
      rw [hpot]
      exact log_one_add_sq_le (Vpot_nonneg s.1 s.2)
  | succ K ih =>
      intro s
      by_cases hg : s.1 = 0
      · have hpsi : potPsiStop (K + 1) s
            = Real.log (1 + |(s.2 : ℝ)|) := by
          simp only [potPsiStop, hg, if_true]
        have hpot : potStop (K + 1) s = Vpot s.1 s.2 := by
          simp only [potStop, hg, if_true]
        rw [hpsi, hpot, hg, Vpot_zero_eq]
        exact log_one_add_abs_le s.2
      · have hpsi : potPsiStop (K + 1) s
            = (potPsiStop K (stepState s 0)
              + potPsiStop K (stepState s 1)) / 2 := by
          simp only [potPsiStop, hg, if_false]
        have hpot : potStop (K + 1) s
            = (potStop K (stepState s 0)
              + potStop K (stepState s 1)) / 2 := by
          simp only [potStop, hg, if_false]
        rw [hpsi, hpot]
        have h0 := ih (stepState s 0)
        have h1 := ih (stepState s 1)
        have hmid := log_one_add_midpoint
          (potStop_nonneg K (stepState s 0))
          (potStop_nonneg K (stepState s 1))
        linarith

/-- Jensen: `epochPsi ≤ 2 log (1 + epochPot)`. -/
theorem epochPsi_le : ∀ (K : ℕ) (b : ℤ),
    epochPsi K b ≤ 2 * Real.log (1 + epochPot K b) := by
  intro K
  induction K with
  | zero =>
      intro b
      show Real.log (1 + |(b : ℝ)|)
        ≤ 2 * Real.log (1 + epochPot 0 b)
      have hpot : epochPot 0 b = Real.sqrt |(b : ℝ)| := rfl
      rw [hpot]
      exact log_one_add_abs_le b
  | succ K ih =>
      intro b
      by_cases hb : Even b
      · have hpsi : epochPsi (K + 1) b
            = (epochPsi K (b / 2)
              + epochPsi K (3 * b / 2)) / 2 := by
          simp only [epochPsi, hb, if_true]
        have hpot : epochPot (K + 1) b
            = (epochPot K (b / 2)
              + epochPot K (3 * b / 2)) / 2 := by
          simp only [epochPot, hb, if_true]
        rw [hpsi, hpot]
        have h0 := ih (b / 2)
        have h1 := ih (3 * b / 2)
        have hmid := log_one_add_midpoint
          (epochPot_nonneg K (b / 2))
          (epochPot_nonneg K (3 * b / 2))
        linarith
      · have hpsi : epochPsi (K + 1) b
            = (potPsiStop K (stepState (0, b) 0)
              + potPsiStop K (stepState (0, b) 1)) / 2 := by
          simp only [epochPsi, hb, if_false]
        have hpot : epochPot (K + 1) b
            = (potStop K (stepState (0, b) 0)
              + potStop K (stepState (0, b) 1)) / 2 := by
          simp only [epochPot, hb, if_false]
        rw [hpsi, hpot]
        have h0 := potPsiStop_le K (stepState (0, b) 0)
        have h1 := potPsiStop_le K (stepState (0, b) 1)
        have hmid := log_one_add_midpoint
          (potStop_nonneg K (stepState (0, b) 0))
          (potStop_nonneg K (stepState (0, b) 1))
        linarith

theorem epochPsi_zero_state : ∀ K : ℕ, epochPsi K 0 = 0 := by
  intro K
  induction K with
  | zero => simp [epochPsi]
  | succ K ih =>
      have hev : Even (0 : ℤ) := ⟨0, rfl⟩
      simp only [epochPsi, hev, if_true]
      simp [ih]

/-- `log x ≤ 15` for `x ≤ 2*10^6 + 1` (exact value
`log 2000001 ≈ 14.51`; sufficient, not sharp). -/
theorem log_le_fifteen {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ 2000001) : Real.log x ≤ 15 := by
  have hmono : Real.log x ≤ Real.log 2000001 :=
    Real.log_le_log hx0 hx
  have h : Real.log (2000001 : ℝ) ≤ 15 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : (2000001 : ℝ) ^ 2 ≤ (Real.exp 15) ^ 2 := by
      have hexp30 : (Real.exp 15) ^ 2 = Real.exp 1 ^ 30 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [hexp30]
      have he := Real.exp_one_gt_d9
      have hpow : (2.7182818283 : ℝ) ^ 30 ≤ Real.exp 1 ^ 30 :=
        pow_le_pow_left₀ (by norm_num) he.le 30
      have hnum : (2000001 : ℝ) ^ 2
          ≤ 2.7182818283 ^ 30 := by norm_num
      linarith
    have hnn : (0:ℝ) ≤ Real.exp 15 := Real.exp_nonneg _
    nlinarith [hsq, hnn]
  linarith

/-- Holding-cut margin: for `D > 2*10^6`, `K ≥ 1`,
`2 log (1 + θ^K sqrt D) ≤ log (1 + D) - 1/20` with
`θ = (1 + sqrt 3) / (2 sqrt 2) ≤ 0.97`.  The limiting margin
is `-2 log θ ≈ 0.0693 > 1/20`; `1/10` is not certified here. -/
theorem holding_margin {D : ℝ} (hD : 2000000 < D)
    {K : ℕ} (hK : 1 ≤ K) :
    2 * Real.log (1 + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
        * Real.sqrt D)
      ≤ Real.log (1 + D) - 1 / 20 := by
  have hθnn : (0:ℝ) ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
    positivity
  have hθ : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) ≤ 0.97 := by
    have hs3 : Real.sqrt 3 ≤ 1.7321 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hs2 : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt 2)]
    nlinarith [hs3, hs2, Real.sqrt_nonneg 2]
  have hθK : ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
      ≤ 0.97 := by
    calc ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
        ≤ 0.97 ^ K :=
          pow_le_pow_left₀ hθnn hθ K
      _ ≤ 0.97 ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
      _ = 0.97 := by norm_num
  have ht : (1414 : ℝ) ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have htsq : Real.sqrt D ^ 2 = D :=
    Real.sq_sqrt (by linarith)
  have harg : 1 + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
        * Real.sqrt D
      ≤ 1 + 0.97 * Real.sqrt D := by
    have h := mul_le_mul_of_nonneg_right hθK
      (Real.sqrt_nonneg D)
    linarith
  have hlog1 : 2 * Real.log (1
        + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
          * Real.sqrt D)
      ≤ 2 * Real.log (1 + 0.97 * Real.sqrt D) := by
    have h := Real.log_le_log (by positivity) harg
    linarith
  have hratio : (1:ℝ) / 20
      ≤ Real.log ((1 + D) / (1 + 0.97 * Real.sqrt D) ^ 2) := by
    have hpos : 0 < (1 + D) / (1 + 0.97 * Real.sqrt D) ^ 2 := by
      positivity
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : ((1 + D) / (1 + 0.97 * Real.sqrt D) ^ 2)⁻¹
        ≤ 0.95 := by
      rw [inv_div, div_le_iff₀ (by linarith : (0:ℝ) < 1 + D)]
      nlinarith [ht, htsq, Real.sqrt_nonneg D,
        sq_nonneg (Real.sqrt D - 1414)]
    linarith
  have hdecomp : Real.log ((1 + D) / (1 + 0.97 * Real.sqrt D) ^ 2)
      = Real.log (1 + D)
        - 2 * Real.log (1 + 0.97 * Real.sqrt D) := by
    rw [Real.log_div (by linarith) (by positivity),
      Real.log_pow]
    norm_num
  linarith

/-- Large-epoch `Psi` step, reward `1/20` certified in both
the entry-reached case (margin `1/10`, stage-5
`log_drift_large`) and the holding-cut case (margin `0.068`
via `epochPot_holding_eq`). -/
theorem epochPsi_large {K : ℕ} (hK : 1 ≤ K) {b : ℤ}
    (hb : 2000000 < b.natAbs) :
    epochPsi K b ≤ Real.log (1 + |(b : ℝ)|) - 1 / 20 := by
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hb; simp at hb
  have hD : (2000000 : ℝ) < |(b : ℝ)| := by
    have h : ((2000000 : ℕ) : ℝ) < (b.natAbs : ℝ) := by
      exact_mod_cast hb
    have habs : |(b : ℝ)| = (b.natAbs : ℝ) := by
      rw [← Int.cast_abs]
      congr 1
      exact (Int.natCast_natAbs b).symm
    rwa [habs]
  have hJ := epochPsi_le K b
  by_cases hpad : padicValInt 2 b < K
  · have hpot := epochPot_le hb0 K hpad
    have hlog : Real.log (1 + epochPot K b)
        ≤ Real.log (1 + Real.sqrt (|(b : ℝ)| / 2) + 256) :=
      Real.log_le_log (by
        have := epochPot_nonneg K b; linarith) (by linarith)
    have hdrift := log_drift_large (D := |(b : ℝ)|) hD.le
    linarith
  · push_neg at hpad
    have hpot := epochPot_holding_eq K hb0 hpad
    rw [hpot] at hJ
    have hmarg := holding_margin hD hK
    linarith

/-- Small-epoch `Psi` bound `≤ 15`. -/
theorem epochPsi_small {K : ℕ} (hK : 1 ≤ K) {b : ℤ}
    (hb0 : b ≠ 0) (hb : b.natAbs ≤ 2000000) :
    epochPsi K b ≤ 15 := by
  have hD : |(b : ℝ)| ≤ 2000000 := by
    have h : (b.natAbs : ℝ) ≤ ((2000000 : ℕ) : ℝ) := by
      exact_mod_cast hb
    have habs : |(b : ℝ)| = (b.natAbs : ℝ) := by
      rw [← Int.cast_abs]
      congr 1
      exact (Int.natCast_natAbs b).symm
    rwa [habs]
  have hJ := epochPsi_le K b
  by_cases hpad : padicValInt 2 b < K
  · have hpot := epochPot_le hb0 K hpad
    have hlog : Real.log (1 + epochPot K b)
        ≤ Real.log (1 + Real.sqrt (|(b : ℝ)| / 2) + 256) :=
      Real.log_le_log (by
        have := epochPot_nonneg K b; linarith) (by linarith)
    have hsmall := log_return_small (D := |(b : ℝ)|)
      (abs_nonneg _) hD
    linarith
  · push_neg at hpad
    have hpot := epochPot_holding_eq K hb0 hpad
    rw [hpot] at hJ
    have hθnn : (0:ℝ)
        ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by positivity
    have hθ : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) ≤ 1 := by
      have hs3 : Real.sqrt 3 ≤ 1.74 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
      have hs2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
        apply Real.le_sqrt_of_sq_le
        norm_num
      rw [div_le_one (by positivity : (0:ℝ) < 2 * Real.sqrt 2)]
      nlinarith [hs3, hs2, Real.sqrt_nonneg 2]
    have hθK : ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
        ≤ 0.97 := by
      have hθ97 : (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
          ≤ 0.97 := by
        have hs3 : Real.sqrt 3 ≤ 1.7321 := by
          rw [Real.sqrt_le_iff]
          constructor <;> norm_num
        have hs2 : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
          apply Real.le_sqrt_of_sq_le
          norm_num
        rw [div_le_iff₀
          (by positivity : (0:ℝ) < 2 * Real.sqrt 2)]
        nlinarith [hs3, hs2, Real.sqrt_nonneg 2]
      calc ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
          ≤ 0.97 ^ K := pow_le_pow_left₀ hθnn hθ97 K
        _ ≤ 0.97 ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
        _ = 0.97 := by norm_num
    have hsqrt : Real.sqrt |(b : ℝ)| ≤ 1415 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · nlinarith
    have harg : 1 + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
          * Real.sqrt |(b : ℝ)|
        ≤ 1374 := by
      have h := mul_le_mul_of_nonneg_right hθK
        (Real.sqrt_nonneg |(b : ℝ)|)
      nlinarith [h, hsqrt, Real.sqrt_nonneg |(b : ℝ)|]
    have hlog : Real.log (1
          + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
            * Real.sqrt |(b : ℝ)|)
        ≤ 7.5 := by
      have hnn : (0:ℝ) < 1
          + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
            * Real.sqrt |(b : ℝ)| := by positivity
      have hsq : (1 + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
            * Real.sqrt |(b : ℝ)|) ^ 2 ≤ 2000001 := by
        nlinarith [harg, hnn]
      have h1 := log_le_fifteen (x := (1
        + ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ K
          * Real.sqrt |(b : ℝ)|) ^ 2) (by positivity) hsq
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith
    linarith

/-- Telescope reward: `1/20` at large starts, `-15` at small
starts, `0` elsewhere (absorbed starts count `0`). -/
noncomputable def epochReward (ph : EpochPhase) (s : ℕ × ℤ) : ℝ :=
  if ph = .start ∧ 2000000 < s.2.natAbs then 1 / 20
  else if ph = .start ∧ s.2 ≠ 0 ∧ s.2.natAbs ≤ 2000000
    then -15
  else 0

/-- Telescope terminal: `log (1 + V^2)` in excursion,
`log (1 + |b|)` at grade `0`. -/
noncomputable def epochTerminal (ph : EpochPhase)
    (s : ℕ × ℤ) : ℝ :=
  if ph = .exc then Real.log (1 + Vpot s.1 s.2 ^ 2)
  else Real.log (1 + |(s.2 : ℝ)|)

/-- Telescope expectation `(1/20) #large - 15 #small + Psi`. -/
noncomputable def epochH : ℕ → EpochPhase → ℕ × ℤ → ℝ :=
  phaseExpect epochReward epochTerminal

theorem epochTerminal_nonneg (ph : EpochPhase) (s : ℕ × ℤ) :
    0 ≤ epochTerminal ph s := by
  unfold epochTerminal
  split_ifs
  · apply Real.log_nonneg
    have h : (0:ℝ) ≤ Vpot s.1 s.2 ^ 2 := by positivity
    linarith
  · apply Real.log_nonneg
    have h := abs_nonneg (s.2 : ℝ)
    linarith

/-- Linearity: `epochH = (1/20) largeCount - 15 smallCount
+ terminal expectation`. -/
theorem epochH_eq (K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ) :
    epochH K ph s = (1 / 20) * largeCount K ph s
      - 15 * smallCount K ph s
      + phaseExpect (fun _ _ => 0) epochTerminal K ph s := by
  induction K generalizing ph s with
  | zero =>
      unfold epochH largeCount smallCount
      rw [phaseExpect_zero, phaseExpect_zero, phaseExpect_zero,
        phaseExpect_zero]
      ring
  | succ K ih =>
      unfold epochH largeCount smallCount at *
      rw [phaseExpect_succ, phaseExpect_succ, phaseExpect_succ,
        phaseExpect_succ]
      have h0 := ih (nextPhase ph (stepState s 0))
        (stepState s 0)
      have h1 := ih (nextPhase ph (stepState s 1))
        (stepState s 1)
      have hr : epochReward ph s
          = (1 / 20) * largeReward ph s
            - 15 * smallReward ph s := by
        unfold epochReward largeReward smallReward
        split_ifs with h1 h2 h3 h4 h5 h6 <;> norm_num at * <;> omega
      simp only [zero_add] at *
      linarith [h0, h1, hr]

theorem potPsiStop_zero_grade (K : ℕ) (b : ℤ) :
    potPsiStop K (0, b) = Real.log (1 + |(b : ℝ)|) := by
  cases K with
  | zero =>
      show Real.log (1 + Vpot 0 b ^ 2) = _
      rw [Vpot_zero_sq]
  | succ K => simp [potPsiStop]

/-- Telescope bounds, simultaneous induction: start
`≤ log (1 + |b|)`, holding `≤ epochPsi`, excursion (grade
`≥ 1`) `≤ potPsiStop`. -/
theorem epochH_bounds :
    ∀ K : ℕ,
      (∀ b : ℤ, epochH K .start (0, b)
        ≤ Real.log (1 + |(b : ℝ)|))
      ∧ (∀ b : ℤ, epochH K .hold (0, b) ≤ epochPsi K b)
      ∧ (∀ s : ℕ × ℤ, 1 ≤ s.1 →
          epochH K .exc s ≤ potPsiStop K s) := by
  intro K
  induction K with
  | zero =>
      refine ⟨fun b => ?_, fun b => ?_, fun s _ => ?_⟩
      · show epochH 0 .start (0, b) ≤ _
        unfold epochH epochTerminal
        rw [phaseExpect_zero]
        simp
      · show epochH 0 .hold (0, b) ≤ epochPsi 0 b
        unfold epochH epochTerminal epochPsi
        rw [phaseExpect_zero]
        simp
      · show epochH 0 .exc s ≤ potPsiStop 0 s
        unfold epochH epochTerminal potPsiStop
        rw [phaseExpect_zero]
        simp
  | succ K ih =>
      obtain ⟨ihStart, ihHold, ihExc⟩ := ih
      -- Holding first.
      have hHold : ∀ b : ℤ,
          epochH (K + 1) .hold (0, b) ≤ epochPsi (K + 1) b := by
        intro b
        by_cases hb : Even b
        · obtain ⟨hg0, hg1, hi0, hi1, -⟩ := holding_grade_zero hb
          have hs0 : stepState (0, b) 0 = (0, b / 2) := by
            show (gradeNext 0 0 b, interceptNext 0 0 b)
              = (0, b / 2)
            rw [hg0]
            congr 1
            omega
          have hs1 : stepState (0, b) 1 = (0, 3 * b / 2) := by
            show (gradeNext 0 1 b, interceptNext 0 1 b)
              = (0, 3 * b / 2)
            rw [hg1]
            congr 1
            omega
          have hpsi : epochPsi (K + 1) b
              = (epochPsi K (b / 2)
                + epochPsi K (3 * b / 2)) / 2 := by
            simp only [epochPsi, hb, if_true]
          unfold epochH
          rw [phaseExpect_succ, hs0, hs1, hpsi]
          have hr : epochReward .hold (0, b) = 0 := by
            unfold epochReward; simp
          rw [hr, zero_add]
          have hnp0 : nextPhase .hold (0, b / 2) = .hold := rfl
          have hnp1 : nextPhase .hold (0, 3 * b / 2) = .hold :=
            rfl
          rw [hnp0, hnp1]
          have h0 := ihHold (b / 2)
          have h1 := ihHold (3 * b / 2)
          unfold epochH at h0 h1
          linarith
        · have hpsi : epochPsi (K + 1) b
              = (potPsiStop K (stepState (0, b) 0)
                + potPsiStop K (stepState (0, b) 1)) / 2 := by
            simp only [epochPsi, hb, if_false]
          -- Successors have grade 1.
          have hg : ∀ p : ℕ, p ≤ 1 →
              (stepState (0, b) p).1 = 1 := by
            intro p hp
            unfold stepState gradeNext refl qOf
            interval_cases p <;> simp [hb]
          unfold epochH
          rw [phaseExpect_succ, hpsi]
          have hr : epochReward .hold (0, b) = 0 := by
            unfold epochReward; simp
          rw [hr, zero_add]
          have hnp : ∀ p : ℕ, p ≤ 1 →
              nextPhase .hold (stepState (0, b) p) = .exc := by
            intro p hp
            unfold nextPhase
            rw [if_neg (by rw [hg p hp]; norm_num)]
          rw [hnp 0 (by norm_num), hnp 1 (by norm_num)]
          have h0 := ihExc (stepState (0, b) 0)
            (by rw [hg 0 (by norm_num)])
          have h1 := ihExc (stepState (0, b) 1)
            (by rw [hg 1 (by norm_num)])
          unfold epochH at h0 h1
          linarith
      have hStart : ∀ b : ℤ, epochH (K + 1) .start (0, b)
          ≤ Real.log (1 + |(b : ℝ)|) := by
        intro b
        have hEq : epochH (K + 1) .start (0, b)
            = epochReward .start (0, b)
              + epochH (K + 1) .hold (0, b) := by
          unfold epochH
          rw [phaseExpect_succ, phaseExpect_succ]
          have hr : epochReward .hold (0, b) = 0 := by
            unfold epochReward; simp
          rw [hr, zero_add, nextPhase_start_hold,
            nextPhase_start_hold]
        rw [hEq]
        have hh := hHold b
        by_cases hlarge : 2000000 < b.natAbs
        · have hr : epochReward .start (0, b) = 1 / 20 := by
            unfold epochReward
            rw [if_pos ⟨rfl, hlarge⟩]
          rw [hr]
          have hpsi := epochPsi_large (K := K + 1)
            (by omega) hlarge
          linarith
        · push_neg at hlarge
          by_cases hb0 : b = 0
          · subst hb0
            have hr : epochReward .start (0, 0) = 0 := by
              unfold epochReward; simp
            rw [hr, zero_add]
            have hpsi : epochPsi (K + 1) 0 = 0 :=
              epochPsi_zero_state (K + 1)
            simp at hh ⊢
            linarith
          · have hr : epochReward .start (0, b) = -15 := by
              unfold epochReward
              rw [if_neg (by
                rintro ⟨-, h⟩; omega),
                if_pos ⟨rfl, hb0, hlarge⟩]
            rw [hr]
            have hpsi := epochPsi_small (K := K + 1)
              (by omega) hb0 hlarge
            have hlog : (0:ℝ) ≤ Real.log (1 + |(b : ℝ)|) :=
              Real.log_nonneg (by
                have := abs_nonneg (b : ℝ); linarith)
            linarith
      have hExc : ∀ s : ℕ × ℤ, 1 ≤ s.1 →
          epochH (K + 1) .exc s ≤ potPsiStop (K + 1) s := by
        intro s hs
        have hg : s.1 ≠ 0 := by omega
        have hpsi : potPsiStop (K + 1) s
            = (potPsiStop K (stepState s 0)
              + potPsiStop K (stepState s 1)) / 2 := by
          simp only [potPsiStop, hg, if_false]
        unfold epochH
        rw [phaseExpect_succ, hpsi]
        have hr : epochReward .exc s = 0 := by
          unfold epochReward; simp
        rw [hr, zero_add]
        -- Successor bound by phase.
        have hsucc : ∀ p : ℕ,
            phaseExpect epochReward epochTerminal K
                (nextPhase .exc (stepState s p)) (stepState s p)
              ≤ potPsiStop K (stepState s p) := by
          intro p
          by_cases hgp : (stepState s p).1 = 0
          · have hnp : nextPhase .exc (stepState s p)
                = .start := by
              unfold nextPhase
              rw [if_pos hgp, if_pos rfl]
            rw [hnp]
            have hseq : stepState s p
                = (0, (stepState s p).2) :=
              Prod.ext hgp rfl
            rw [hseq]
            have hstart := ihStart (stepState s p).2
            unfold epochH at hstart
            refine le_trans hstart ?_
            rw [potPsiStop_zero_grade]
          · have hnp : nextPhase .exc (stepState s p)
                = .exc := by
              unfold nextPhase
              rw [if_neg hgp]
            rw [hnp]
            have h := ihExc (stepState s p) (by omega)
            unfold epochH at h
            exact h
        have h0 := hsucc 0
        have h1 := hsucc 1
        linarith
      exact ⟨hStart, hHold, hExc⟩

/-- Telescope consequence at the initial excursion `(1, 2)`:
`(1/20) * largeCount ≤ 12 + 15 * smallCount`, uniform in `K`.
(Constant `12` from `2 log 246 ≈ 11.01 ≤ 12`.) -/
theorem largeCount_le (K : ℕ) :
    (1 / 20) * largeCount K .exc (1, 2)
      ≤ 12 + 15 * smallCount K .exc (1, 2) := by
  have hH := (epochH_bounds K).2.2 (1, 2) (by norm_num)
  have hpsi := potPsiStop_le K (1, 2)
  have hpot := potStop_one_two_le K
  have hlog : Real.log (1 + potStop K (1, 2))
      ≤ Real.log 246 :=
    Real.log_le_log (by
      have := potStop_nonneg K (1, 2); linarith) (by linarith)
  have hlog246 : Real.log (246 : ℝ) ≤ 6 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : (246 : ℝ) ^ 2 ≤ (Real.exp 6) ^ 2 := by
      have hexp12 : (Real.exp 6) ^ 2 = Real.exp 1 ^ 12 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [hexp12]
      have he := Real.exp_one_gt_d9
      have hpow : (2.7182818283 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num) he.le 12
      have hnum : (246 : ℝ) ^ 2 ≤ 2.7182818283 ^ 12 := by
        norm_num
      linarith
    have hnn : (0:ℝ) ≤ Real.exp 6 := Real.exp_nonneg _
    nlinarith [hsq, hnn]
  have hEq := epochH_eq K .exc (1, 2)
  have hterm : 0 ≤ phaseExpect (fun _ _ => 0) epochTerminal
      K .exc (1, 2) :=
    phaseExpect_nonneg (fun _ _ => le_refl 0)
      epochTerminal_nonneg K .exc (1, 2)
  linarith

/-- O3 headline: total expected epoch starts from the initial
excursion `(1, 2)` at node times `< K` is `≤ 301 * G + 240`,
uniform in `K`, with `G = epochG` astronomical.  Sufficient,
far from sharp (actual count is `O(1)`-scale numerically);
the polynomial constant of n-d35a207fe2 needs the
strengthened trial statement. -/
theorem epoch_count_le (K : ℕ) :
    smallCount K .exc (1, 2) + largeCount K .exc (1, 2)
      ≤ 301 * epochG + 240 := by
  have hsmall : smallCount K .exc (1, 2) ≤ epochG :=
    smallCount_le_G K .exc (1, 2) (by unfold Compat; simp)
  have hlarge := largeCount_le K
  have hsmallnn := smallCount_nonneg K .exc (1, 2)
  linarith


/-!
## Stage 14: O4 assembly potentials

Following the O4 audit n-09762c90f5: simultaneous induction on horizon
`K` with three potentials (epoch count, `sqrt |b|`, `v2 b`) bounds
`durExpect K (1, 2) ≤ mergerCm * sqrt K`, and stage 12's
`card_Cstar_glue_mul_le` then gives the `hmerger` shape
`|Cstar| ≤ mergerCm * 2^k / sqrt k` for `k ≥ 256` at the glue centre.
`mergerCm` is astronomical (`log10 ≈ 1.38 * 10^7`, inherited from
O3's `epochG`); sufficient for the consumer, no finite-`k` content.
Neither callback is discharged; existential `hP` remains open.
-/

/-- Epoch-start reward: `1` at a start with nonzero intercept
(small + large rewards of stage 13). -/
noncomputable def epochCountReward (ph : EpochPhase) (s : ℕ × ℤ) : ℝ :=
  if ph = .start ∧ s.2 ≠ 0 then 1 else 0

/-- Expected number of epoch starts at node times `< K`. -/
noncomputable def epochCount : ℕ → EpochPhase → ℕ × ℤ → ℝ :=
  phaseExpect epochCountReward (fun _ _ => 0)

theorem epochCountReward_eq (ph : EpochPhase) (s : ℕ × ℤ) :
    epochCountReward ph s = smallReward ph s + largeReward ph s := by
  unfold epochCountReward smallReward largeReward
  by_cases h1 : ph = .start ∧ s.2 ≠ 0
  · by_cases h2 : s.2.natAbs ≤ 2000000
    · rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩,
        if_neg (by omega : ¬ (ph = .start ∧ 2000000 < s.2.natAbs))]
      norm_num
    · rw [if_pos h1,
        if_neg (by omega : ¬ (ph = .start ∧ s.2 ≠ 0
          ∧ s.2.natAbs ≤ 2000000)),
        if_pos ⟨h1.1, by omega⟩]
      norm_num
  · rw [if_neg h1,
      if_neg (fun h => h1 ⟨h.1, h.2.1⟩),
      if_neg (fun h => h1 ⟨h.1, by
        intro hb; rw [hb] at h; simp at h⟩)]
    norm_num

theorem epochCount_eq_add : ∀ (K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ),
    epochCount K ph s = smallCount K ph s + largeCount K ph s := by
  intro K
  induction K with
  | zero => intro ph s; simp [epochCount, smallCount, largeCount, phaseExpect_zero]
  | succ K ih =>
      intro ph s
      unfold epochCount smallCount largeCount
      rw [phaseExpect_succ, phaseExpect_succ, phaseExpect_succ,
        epochCountReward_eq]
      have h0 := ih (nextPhase ph (stepState s 0)) (stepState s 0)
      have h1 := ih (nextPhase ph (stepState s 1)) (stepState s 1)
      unfold epochCount smallCount largeCount at h0 h1
      linarith

theorem epochCount_nonneg (K : ℕ) (ph : EpochPhase) (s : ℕ × ℤ) :
    0 ≤ epochCount K ph s := by
  rw [epochCount_eq_add]
  exact add_nonneg (smallCount_nonneg K ph s)
    (largeCount_nonneg K ph s)

/-- Expected remaining duration at return to grade `0`
(`0` horizon gives `0`; grade `0` gives the full duration). -/
noncomputable def termStop : ℕ → ℕ × ℤ → ℝ
  | 0, _ => 0
  | K + 1, s => if s.1 = 0 then durExpect (K + 1) s
      else (termStop K (stepState s 0)
        + termStop K (stepState s 1)) / 2

theorem termStop_zero_grade {K : ℕ} {b : ℤ} (hK : 1 ≤ K) :
    termStop K (0, b) = durExpect K (0, b) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  simp [termStop]

theorem termStop_nonneg : ∀ (K : ℕ) (s : ℕ × ℤ), 0 ≤ termStop K s := by
  intro K
  induction K with
  | zero => intro s; exact le_refl 0
  | succ K ih =>
      intro s
      by_cases hg : s.1 = 0
      · obtain ⟨m, b⟩ := s
        simp only [] at hg
        subst hg
        rw [termStop_zero_grade (by omega : 1 ≤ K + 1)]
        exact durExpect_nonneg (K + 1) (0, b)
      · simp only [termStop, hg, if_false]
        have h0 := ih (stepState s 0)
        have h1 := ih (stepState s 1)
        linarith

/-- Decomposition: duration = excursion occupation + return term,
at every state (grade `0`: occupation `0`; absorbed: all `0`). -/
theorem durExpect_eq_occ_add_term : ∀ (K : ℕ) (s : ℕ × ℤ),
    durExpect K s = occStop (fun _ => 1) K s + termStop K s := by
  intro K
  induction K with
  | zero => intro s; simp [durExpect, occStop, termStop]
  | succ K ih =>
      intro s
      by_cases hg : s.1 = 0
      · obtain ⟨m, b⟩ := s
        simp only [] at hg
        subst hg
        have hocc : occStop (fun _ => 1) (K + 1) (0, b) = 0 := by
          simp [occStop]
        rw [hocc, termStop_zero_grade (by omega : 1 ≤ K + 1)]
        ring
      · have hs : s ≠ (0, 0) := fun h => hg (by rw [h])
        have hdur : durExpect (K + 1) s
            = 1 + (durExpect K (stepState s 0)
              + durExpect K (stepState s 1)) / 2 := by
          simp [durExpect, hs]
        have hocc : occStop (fun _ => 1) (K + 1) s
            = 1 + (occStop (fun _ => 1) K (stepState s 0)
              + occStop (fun _ => 1) K (stepState s 1)) / 2 := by
          simp [occStop, hg]
        have hterm : termStop (K + 1) s
            = (termStop K (stepState s 0)
              + termStop K (stepState s 1)) / 2 := by
          simp [termStop, hg]
        rw [hdur, hocc, hterm, ih (stepState s 0), ih (stepState s 1)]
        ring

/-- Assembly coefficient `29 * sqrt K + 6000`: the `29 * sqrt K`
pays one excursion (O1c), the spare `6000` pays O2's per-epoch
`1 + 20 * 256 = 5121`. -/
noncomputable def assemblyCoeff (K : ℕ) : ℝ :=
  29 * Real.sqrt K + 6000

theorem assemblyCoeff_nonneg (K : ℕ) : 0 ≤ assemblyCoeff K := by
  unfold assemblyCoeff
  positivity

theorem assemblyCoeff_mono {K L : ℕ} (h : K ≤ L) :
    assemblyCoeff K ≤ assemblyCoeff L := by
  unfold assemblyCoeff
  have hsqrt : Real.sqrt (K : ℝ) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (by exact_mod_cast h)
  linarith

theorem assemblyCoeff_succ_ge (K : ℕ) :
    29 * Real.sqrt K + 6000 ≤ assemblyCoeff (K + 1) := by
  have h := assemblyCoeff_mono (Nat.le_succ K)
  unfold assemblyCoeff at h ⊢
  push_cast at h ⊢
  linarith [h]

/-- `v2 b ≤ 4 * sqrt |b|`: return-to-grade-`0` holding potential
is paid by `20 * potStop = 20 * sqrt |b|` in Claim B. -/
theorem padicValInt_two_le_four_sqrt (b : ℤ) :
    (padicValInt 2 b : ℝ) ≤ 4 * Real.sqrt |(b : ℝ)| := by
  by_cases hb : b = 0
  · subst hb
    simp
  · set v := padicValInt 2 b with hv
    have hdvd : (2 : ℤ) ^ v ∣ b := padicValInt_dvd b
    have hpow : (2 : ℝ) ^ v ≤ |(b : ℝ)| := by
      have h1 : (2 : ℤ) ^ v ≤ |b| :=
        Int.le_of_dvd (abs_pos.mpr hb) (by
          obtain ⟨c, hc⟩ := hdvd
          exact ⟨|c|, by rw [hc, abs_mul]; simp⟩)
      have h2 : ((2 : ℤ) ^ v : ℝ) ≤ (|b| : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact h2
    -- v ≤ 4 * 2^(v/2) ≤ 4 * sqrt |b|
    have hsqrt : (2 : ℝ) ^ (v / 2) ≤ Real.sqrt |(b : ℝ)| := by
      rw [Real.le_sqrt (by positivity : (0:ℝ) ≤ 2 ^ (v / 2)) (abs_nonneg _)]
      calc ((2 : ℝ) ^ (v / 2)) ^ 2 = (2 : ℝ) ^ (2 * (v / 2)) := by
            rw [← pow_mul]; ring_nf
        _ ≤ (2 : ℝ) ^ v := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
        _ ≤ |(b : ℝ)| := hpow
    have hvle : (v : ℝ) ≤ 4 * (2 : ℝ) ^ (v / 2) := by
      have haux : ∀ m : ℕ, (2 * m + 1 : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ihm =>
            have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            rw [pow_succ]
            push_cast at ihm ⊢
            nlinarith [ihm, hpow2]
      have h1 := haux (v / 2)
      have h2 : (v : ℝ) ≤ 2 * ((v / 2 : ℕ) : ℝ) + 1 := by
        have : v ≤ 2 * (v / 2) + 1 := by omega
        exact_mod_cast this
      push_cast at h1
      linarith
    linarith [hvle, hsqrt]

theorem Vpot_zero_eq_sqrt (b : ℤ) :
    Vpot 0 b = Real.sqrt |(b : ℝ)| := by
  simp [Vpot, wOf, Lval]

theorem potStop_zero_grade (K : ℕ) (b : ℤ) :
    potStop K (0, b) = Real.sqrt |(b : ℝ)| := by
  cases K with
  | zero => exact Vpot_zero_eq_sqrt b
  | succ K =>
      simp only [potStop, if_true]
      exact Vpot_zero_eq_sqrt b

/-- Occupation at grade `1` is `≤ 29 * sqrt K` at every horizon
(O1c for `K ≥ 2`; trivial for `K ≤ 1`). -/
theorem occStop_one_le (K : ℕ) (b : ℤ) :
    occStop (fun _ => 1) K (1, b) ≤ 29 * Real.sqrt K := by
  by_cases hK : 2 ≤ K
  · exact excursion_duration_occStop_le hK b
  · interval_cases K
    · simp [occStop]
    · have h1 : occStop (fun _ => 1) 1 (1, b) = 1 := by
        simp [occStop]
      rw [h1]
      norm_num

/-- Claims A/B of n-09762c90f5, simultaneous induction on `K`.
A: grade-`0` duration paid by epoch count + `v2` + `16 sqrt |b|`.
B: excursion return term paid by epoch count + `20 potStop`. -/
theorem assembly_claims : ∀ (K : ℕ),
    (∀ (ph : EpochPhase) (b : ℤ), ph ≠ .exc → b ≠ 0 →
      durExpect K (0, b)
        ≤ assemblyCoeff K
            * (epochCount K ph (0, b)
              + (if ph = .hold then 1 else 0) + 1)
          + (padicValInt 2 b : ℝ) + 16 * Real.sqrt |(b : ℝ)|)
    ∧ (∀ (s : ℕ × ℤ), 1 ≤ s.1 →
      termStop K s
        ≤ assemblyCoeff K * (epochCount K .exc s + 1)
          + 20 * potStop K s) := by
  intro K
  induction K with
  | zero =>
      constructor
      · intro ph b _ _
        simp only [durExpect, epochCount, phaseExpect_zero]
        have h1 : (0 : ℝ) ≤ assemblyCoeff 0
            * (0 + (if ph = .hold then (1 : ℝ) else 0) + 1) := by
          apply mul_nonneg (assemblyCoeff_nonneg 0)
          split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ (padicValInt 2 b : ℝ) := by positivity
        have h3 : (0 : ℝ) ≤ 16 * Real.sqrt |(b : ℝ)| := by positivity
        linarith
      · intro s _
        simp only [termStop, epochCount, phaseExpect_zero]
        have h1 : (0 : ℝ) ≤ assemblyCoeff 0 * (0 + 1) := by
          have := assemblyCoeff_nonneg 0
          linarith
        have h2 := potStop_nonneg 0 s
        linarith
  | succ K ih =>
      obtain ⟨ihA, ihB⟩ := ih
      have hCmono : assemblyCoeff K ≤ assemblyCoeff (K + 1) :=
        assemblyCoeff_mono (Nat.le_succ K)
      constructor
      · -- Claim A at K+1
        intro ph b hph hb
        have hdur : durExpect (K + 1) (0, b)
            = 1 + (durExpect K (stepState (0, b) 0)
              + durExpect K (stepState (0, b) 1)) / 2 := by
          have hs : (0, b) ≠ (0, 0) := by
            intro h; exact hb (congrArg Prod.snd h)
          simp [durExpect, hs]
        by_cases hev : Even b
        · -- holding step
          obtain ⟨hg0, hg1, hi0, hi1, hsqrtavg⟩ := holding_grade_zero hev
          have hs0 : stepState (0, b) 0 = (0, b / 2) := by
            unfold stepState
            simp only [Prod.mk.injEq]
            exact ⟨hg0, by omega⟩
          have hs1 : stepState (0, b) 1 = (0, 3 * b / 2) := by
            unfold stepState
            simp only [Prod.mk.injEq]
            exact ⟨hg1, by omega⟩
          have hb0 : b / 2 ≠ 0 := by
            intro h; apply hb; omega
          have hb1 : 3 * b / 2 ≠ 0 := by
            intro h; apply hb; omega
          obtain ⟨hv0, hv1, hvpos⟩ := padicValInt_two_even hb hev
          have hA0 := ihA .hold (b / 2) (by decide) hb0
          have hA1 := ihA .hold (3 * b / 2) (by decide) hb1
          simp only [if_true] at hA0 hA1
          -- epochCount recursion: cnt_{K+1}(ph) + holdInd + 1
          --   = avg cnt_K(hold, succ) + 2 for ph ∈ {start, hold}
          have hcnt : epochCount (K + 1) ph (0, b)
              + (if ph = .hold then (1 : ℝ) else 0) + 1
              = (epochCount K .hold (0, b / 2)
                  + epochCount K .hold (0, 3 * b / 2)) / 2 + 2 := by
            unfold epochCount
            rw [phaseExpect_succ]
            have hnext : ∀ p : ℕ, p ≤ 1 →
                nextPhase ph (stepState (0, b) p) = .hold := by
              intro p hp
              unfold nextPhase
              have hg : (stepState (0, b) p).1 = 0 := by
                interval_cases p
                · rw [hs0]
                · rw [hs1]
              rw [if_pos hg]
              split_ifs with h
              · exact absurd h hph
              · rfl
            rw [hnext 0 (by norm_num), hnext 1 (by norm_num), hs0, hs1]
            unfold epochCountReward
            cases ph with
            | start => simp [hb]; ring
            | hold => simp; ring
            | exc => exact absurd rfl hph
          have hcntnn : 0 ≤ (epochCount K .hold (0, b / 2)
              + epochCount K .hold (0, 3 * b / 2)) / 2 + 2 := by
            have h0 := epochCount_nonneg K .hold (0, b / 2)
            have h1 := epochCount_nonneg K .hold (0, 3 * b / 2)
            linarith
          have htheta : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) ≤ 1 := by
            have h3 : Real.sqrt 3 ≤ 1.74 := by
              rw [Real.sqrt_le_iff]
              exact ⟨by norm_num, by norm_num⟩
            have h2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]
              norm_num
            rw [div_le_one (by positivity)]
            nlinarith [h3, h2, Real.sqrt_nonneg 2]
          have hsqrtle : (Real.sqrt |((b / 2 : ℤ) : ℝ)|
              + Real.sqrt |((3 * b / 2 : ℤ) : ℝ)|) / 2
              ≤ Real.sqrt |(b : ℝ)| := by
            have e0 : interceptNext 0 0 b = b / 2 := by omega
            have e1 : interceptNext 0 1 b = 3 * b / 2 := by omega
            rw [e0, e1] at hsqrtavg
            rw [hsqrtavg]
            have hnn : (0 : ℝ) ≤ Real.sqrt |(b : ℝ)| :=
              Real.sqrt_nonneg _
            nlinarith [htheta, hnn]
          rw [hdur, hs0, hs1, hcnt]
          have hv0' : (padicValInt 2 (b / 2) : ℝ)
              = (padicValInt 2 b : ℝ) - 1 := by
            rw [hv0]
            push_cast [Nat.cast_sub hvpos]
            norm_num
          have hv1' : (padicValInt 2 (3 * b / 2) : ℝ)
              = (padicValInt 2 b : ℝ) - 1 := by
            rw [hv1]
            push_cast [Nat.cast_sub hvpos]
            norm_num
          nlinarith [hA0, hA1, hCmono, hcntnn, hsqrtle,
            assemblyCoeff_nonneg K,
            mul_le_mul_of_nonneg_right hCmono hcntnn]
        · -- entry step: b odd, successors grade 1
          have hodd : ¬ Even b := hev
          have hg : ∀ p : ℕ, p ≤ 1 → (stepState (0, b) p).1 = 1 := by
            intro p hp
            interval_cases p <;> simp [stepState, gradeNext, refl, qOf, hodd]
          have hcnt : epochCount (K + 1) ph (0, b)
              + (if ph = .hold then (1 : ℝ) else 0) + 1
              = (epochCount K .exc (stepState (0, b) 0)
                  + epochCount K .exc (stepState (0, b) 1)) / 2 + 2 := by
            unfold epochCount
            rw [phaseExpect_succ]
            have hnext : ∀ p : ℕ, p ≤ 1 →
                nextPhase ph (stepState (0, b) p) = .exc := by
              intro p hp
              unfold nextPhase
              rw [if_neg (by rw [hg p hp]; norm_num)]
            rw [hnext 0 (by norm_num), hnext 1 (by norm_num)]
            unfold epochCountReward
            cases ph with
            | start => simp [hb]; ring
            | hold => simp; ring
            | exc => exact absurd rfl hph
          have hdecomp : ∀ p : ℕ, p ≤ 1 →
              durExpect K (stepState (0, b) p)
                ≤ 29 * Real.sqrt K
                  + assemblyCoeff K
                    * (epochCount K .exc (stepState (0, b) p) + 1)
                  + 20 * potStop K (stepState (0, b) p) := by
            intro p hp
            rw [durExpect_eq_occ_add_term]
            have hocc : occStop (fun _ => 1) K (stepState (0, b) p)
                ≤ 29 * Real.sqrt K := by
              obtain ⟨b', hb'⟩ : ∃ b', stepState (0, b) p = (1, b') :=
                ⟨(stepState (0, b) p).2, Prod.ext (hg p hp) rfl⟩
              rw [hb']
              exact occStop_one_le K b'
            have hterm := ihB (stepState (0, b) p) (by rw [hg p hp])
            linarith
          have hpot : (potStop K (stepState (0, b) 0)
              + potStop K (stepState (0, b) 1)) / 2
              ≤ Real.sqrt (|(b : ℝ)| / 2) + 256 := by
            have hepoch : epochPot (K + 1) b
                = (potStop K (stepState (0, b) 0)
                  + potStop K (stepState (0, b) 1)) / 2 := by
              simp [epochPot, hodd]
            rw [← hepoch]
            apply epochPot_le hb
            have hv0 : padicValInt 2 b = 0 :=
              padicValInt.eq_zero_of_not_dvd (by
                intro hdvd
                exact hodd (even_iff_two_dvd.mpr hdvd))
            omega
          have hsqrt2 : Real.sqrt (|(b : ℝ)| / 2)
              ≤ (16 / 20) * Real.sqrt |(b : ℝ)| := by
            rw [Real.sqrt_div (abs_nonneg _)]
            have h2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]
              norm_num
            have hnn : (0 : ℝ) ≤ Real.sqrt |(b : ℝ)| :=
              Real.sqrt_nonneg _
            rw [div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2)]
            nlinarith [h2, hnn]
          have hcntnn : 0 ≤ (epochCount K .exc (stepState (0, b) 0)
              + epochCount K .exc (stepState (0, b) 1)) / 2 + 1 := by
            have h0 := epochCount_nonneg K .exc (stepState (0, b) 0)
            have h1 := epochCount_nonneg K .exc (stepState (0, b) 1)
            linarith
          have hv0 : (padicValInt 2 b : ℝ) = 0 := by
            have : padicValInt 2 b = 0 :=
              padicValInt.eq_zero_of_not_dvd (by
                intro hdvd
                exact hodd (even_iff_two_dvd.mpr hdvd))
            rw [this]; norm_num
          rw [hdur, hcnt, hv0]
          have hd0 := hdecomp 0 (by norm_num)
          have hd1 := hdecomp 1 (by norm_num)
          have hCge := assemblyCoeff_succ_ge K
          nlinarith [hd0, hd1, hpot, hsqrt2, hCmono, hcntnn, hCge,
            assemblyCoeff_nonneg K,
            mul_le_mul_of_nonneg_right hCmono hcntnn,
            Real.sqrt_nonneg (K : ℝ)]
      · -- Claim B at K+1
        intro s hs
        have hg : s.1 ≠ 0 := by omega
        have hterm : termStop (K + 1) s
            = (termStop K (stepState s 0)
              + termStop K (stepState s 1)) / 2 := by
          simp [termStop, hg]
        have hcnt : epochCount (K + 1) .exc s
            = (epochCount K (nextPhase .exc (stepState s 0))
                  (stepState s 0)
                + epochCount K (nextPhase .exc (stepState s 1))
                  (stepState s 1)) / 2 := by
          unfold epochCount epochCountReward
          rw [phaseExpect_succ]
          simp
        have hpot : potStop (K + 1) s
            = (potStop K (stepState s 0)
              + potStop K (stepState s 1)) / 2 := by
          simp [potStop, hg]
        have hsucc : ∀ p : ℕ, p ≤ 1 →
            termStop K (stepState s p)
              ≤ assemblyCoeff (K + 1)
                  * (epochCount K (nextPhase .exc (stepState s p))
                      (stepState s p) + 1)
                + 20 * potStop K (stepState s p) := by
          intro p hp
          by_cases hgrade : (stepState s p).1 = 0
          · obtain ⟨b', hb'⟩ : ∃ b', stepState s p = (0, b') :=
              ⟨(stepState s p).2, Prod.ext hgrade rfl⟩
            rw [hb']
            have hnext : nextPhase .exc (0, b') = .start := by
              simp [nextPhase]
            rw [hnext]
            by_cases hb' : b' = 0
            · subst hb'
              have hdur0 : durExpect K (0, (0 : ℤ)) = 0 := by
                cases K with
                | zero => rfl
                | succ K => simp [durExpect]
              have hterm0 : termStop K (0, (0 : ℤ)) = 0 := by
                cases K with
                | zero => rfl
                | succ K =>
                    rw [termStop_zero_grade (by omega : 1 ≤ K + 1)]
                    simp [durExpect]
              rw [hterm0, potStop_zero_grade]
              simp only [Int.cast_zero, abs_zero, Real.sqrt_zero,
                mul_zero, add_zero]
              have hcnt0 : epochCount K .start (0, (0 : ℤ)) = 0 := by
                rw [epochCount_eq_add]
                have h1 : smallCount K .start (0, (0 : ℤ)) = 0 :=
                  smallCount_zero_state K .start
                have h2 : largeCount K .start (0, (0 : ℤ)) = 0 := by
                  have hgen : ∀ (K : ℕ) (ph : EpochPhase),
                      largeCount K ph (0, (0 : ℤ)) = 0 := by
                    intro K
                    induction K with
                    | zero => intro ph; rfl
                    | succ K ih =>
                        intro ph
                        unfold largeCount
                        rw [phaseExpect_succ]
                        have hstep : ∀ q : ℕ, q ≤ 1 →
                            stepState (0, (0 : ℤ)) q = (0, 0) := by
                          intro q hq
                          interval_cases q <;>
                            simp [stepState, gradeNext, interceptNext,
                              qOf, refl]
                        rw [hstep 0 (by norm_num), hstep 1 (by norm_num)]
                        unfold largeReward
                        simp only [Prod.snd_zero, Int.natAbs_zero,
                          Nat.not_lt_zero, and_false, if_false,
                          zero_add]
                        have hih := ih (nextPhase ph (0, 0))
                        unfold largeCount largeReward at hih
                        linarith [hih]
                  exact hgen K .start
                rw [h1, h2]; norm_num
              rw [hcnt0]
              have := assemblyCoeff_nonneg (K + 1)
              linarith
            · have hA := ihA .start b' (by decide) hb'
              simp only [if_neg (by decide : ¬ EpochPhase.start
                = EpochPhase.hold), add_zero] at hA
              have htermK : termStop K (0, b') = durExpect K (0, b') := by
                cases K with
                | zero => rfl
                | succ K => exact termStop_zero_grade (by omega)
              rw [htermK, potStop_zero_grade]
              have hv := padicValInt_two_le_four_sqrt b'
              have hcntnn : (0 : ℝ) ≤ epochCount K .start (0, b') + 1 := by
                have := epochCount_nonneg K .start (0, b')
                linarith
              nlinarith [hA, hv, hCmono, hcntnn,
                mul_le_mul_of_nonneg_right hCmono hcntnn,
                Real.sqrt_nonneg |(b' : ℝ)|]
          · have hnext : nextPhase .exc (stepState s p) = .exc := by
              unfold nextPhase
              rw [if_neg hgrade]
            rw [hnext]
            have hB := ihB (stepState s p) (by omega)
            have hcntnn : (0 : ℝ)
                ≤ epochCount K .exc (stepState s p) + 1 := by
              have := epochCount_nonneg K .exc (stepState s p)
              linarith
            nlinarith [hB, hCmono, hcntnn,
              mul_le_mul_of_nonneg_right hCmono hcntnn]
        rw [hterm, hcnt, hpot]
        have h0 := hsucc 0 (by norm_num)
        have h1 := hsucc 1 (by norm_num)
        linarith

/-- Merger assembly constant: `log10 mergerCm ≈ 1.38 * 10^7`
(inherited from `epochG`); sufficient, far from sharp
(actual `durExpect K (1,2) / sqrt K ≈ 2.6` at `K = 24`). -/
noncomputable def mergerCm : ℝ :=
  29 + 6029 * (301 * epochG + 241) + 4900

theorem mergerCm_pos : 0 < mergerCm := by
  unfold mergerCm
  have := epochG_pos
  linarith

/-- O4 headline: expected merger duration from `(1, 2)` is
`≤ mergerCm * sqrt K` for `K ≥ 1`. -/
theorem durExpect_one_two_le {K : ℕ} (hK : 1 ≤ K) :
    durExpect K (1, 2) ≤ mergerCm * Real.sqrt K := by
  rw [durExpect_eq_occ_add_term]
  have hocc := occStop_one_le K 2
  have hterm := (assembly_claims K).2 (1, 2) (by norm_num)
  have hcnt : epochCount K .exc (1, 2) ≤ 301 * epochG + 240 := by
    rw [epochCount_eq_add]
    exact epoch_count_le K
  have hpot := potStop_one_two_le K
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt K := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hK
  have hC : assemblyCoeff K = 29 * Real.sqrt K + 6000 := rfl
  have hG := epochG_pos
  have hcntnn : (0 : ℝ) ≤ epochCount K .exc (1, 2) + 1 := by
    have := epochCount_nonneg K .exc (1, 2)
    linarith
  have hprod : assemblyCoeff K * (epochCount K .exc (1, 2) + 1)
      ≤ (29 * Real.sqrt K + 6000) * (301 * epochG + 241) := by
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hcnt]
  have hG1 : (1:ℝ) ≤ 301 * epochG + 241 := by linarith [hG]
  have hsqrtG : Real.sqrt K ≤ Real.sqrt K * (301 * epochG + 241) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) hG1
  unfold mergerCm
  nlinarith [hocc, hterm, hprod, hpot, hsqrt1, hG, hsqrtG,
    Real.sqrt_nonneg (K : ℝ),
    mul_le_mul_of_nonneg_left hsqrt1
      (show (0:ℝ) ≤ 6029 * (301 * epochG + 241) by positivity)]

/-- `hmerger` shape at the glue centre: `|Cstar| ≤ mergerCm *
2^k / sqrt k` for `k ≥ 256` (stage 12 inclusion + O4 duration).
Identification of `InclusionAssembly.Cstar`/`InclusionGlue.c`
with the merged module is final glue, not done here. -/
theorem card_Cstar_glue_le {k : ℕ} (hk : 256 ≤ k) :
    ((InclusionAssembly.Cstar InclusionGlue.c k).card : ℝ)
      ≤ mergerCm * 2 ^ k / Real.sqrt k := by
  have h := card_Cstar_glue_mul_le hk
  have hdur := durExpect_one_two_le (K := k) (by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrtpos : (0 : ℝ) < Real.sqrt k :=
    Real.sqrt_pos.mpr hkpos
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [le_div_iff₀ hsqrtpos]
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt k = k :=
    Real.mul_self_sqrt hkpos.le
  nlinarith [h, hdur, h2k, hsqrtpos, mergerCm_pos, hsq,
    mul_le_mul_of_nonneg_left hdur h2k.le]

end CollatzConjecture.MergerFinite

/-! ## Final glue: `hmerger` discharged (merger stages 1-14)

`MergerAssembly.lean` stage 14 (n-b61a1b91a5) proves
`card_Cstar_glue_le : |InclusionAssembly.Cstar InclusionGlue.c k|
≤ mergerCm * 2^k / √k` for `k ≥ 256`, with the assembly and glue
definitions reproduced verbatim in `InclusionAssembly`/
`InclusionGlue` namespaces.  Each pair is equal by `rfl`, exactly
as for the clock and restart glue, so the bound transports to the
consumer's `Cstar MinimalChainGlue.c` with `Cm = mergerCm`.
Combined with `hrestart_witness` and the discharged clock/witness
inputs, the minimal-chain consumer now needs **existential `hP`
alone**.  Conditional labelling: `mergerCm` is astronomical
(`log10 mergerCm ≈ 1.38 * 10^7`, inherited from the epoch-count
trial constant; the bound is trivial until `k > mergerCm^2` and
has no finite-`k` content), existential `hP` remains open and
Collatz-strength relative to the chain (n-590b72b66a), server
landing of this cumulative file (after `ClockRegime`) is pending,
and neither callback is discharged: Collatz is not proved. -/

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

theorem octave_eq_inclusion :
    CollatzConjecture.MinimalChainAssembly.octave
      = CollatzConjecture.MergerFinite.InclusionAssembly.octave := rfl

theorem U_eq_inclusion :
    CollatzConjecture.MinimalChainAssembly.U
      = CollatzConjecture.MergerFinite.InclusionAssembly.U := rfl

theorem H_eq_inclusion :
    CollatzConjecture.MinimalChainAssembly.H
      = CollatzConjecture.MergerFinite.InclusionAssembly.H := rfl

theorem rad_eq_inclusion :
    CollatzConjecture.MinimalChainAssembly.rad
      = CollatzConjecture.MergerFinite.InclusionAssembly.rad := rfl

theorem FirstBelow_eq_inclusion :
    CollatzConjecture.MinimalChainAssembly.FirstBelow
      = CollatzConjecture.MergerFinite.InclusionAssembly.FirstBelow := rfl

theorem ClockOK_eq_inclusion :
    CollatzConjecture.MinimalChainAssembly.ClockOK
      = CollatzConjecture.MergerFinite.InclusionAssembly.ClockOK := rfl

theorem Cstar_eq_inclusion :
    CollatzConjecture.MinimalChainAssembly.Cstar
      = CollatzConjecture.MergerFinite.InclusionAssembly.Cstar := rfl

theorem glue_U_eq_inclusion :
    MinimalChainGlue.U
      = CollatzConjecture.MergerFinite.InclusionGlue.U := rfl

theorem glue_centreTarget_eq_inclusion :
    MinimalChainGlue.centreTarget
      = CollatzConjecture.MergerFinite.InclusionGlue.centreTarget := rfl

theorem glue_c_eq_inclusion :
    MinimalChainGlue.c
      = CollatzConjecture.MergerFinite.InclusionGlue.c := rfl

/-- **`hmerger` discharged at the shared witnesses**, constant
`mergerCm`, threshold `256` (hence at the consumer's `2^500000`),
from stage-14 `card_Cstar_glue_le` via the `rfl` identifications
above.  This is exactly the `hmerger` hypothesis shape of
`open_steps_of_merger_P_exists`.  The constant is astronomical
and the bound trivial until `k > mergerCm^2`; sufficient
asymptotically, no finite-`k` content, not sharp. -/
theorem hmerger_witness :
    ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ CollatzConjecture.MergerFinite.mergerCm
          * (2 : ℝ) ^ k / Real.sqrt k := by
  intro k hk
  have hk256 : 256 ≤ k :=
    le_trans (by
      calc (256 : ℕ) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ 500000 :=
          Nat.pow_le_pow_right (by norm_num) (by norm_num)) hk
  have h := CollatzConjecture.MergerFinite.card_Cstar_glue_le hk256
  rw [Cstar_eq_inclusion, glue_c_eq_inclusion]
  exact h

/-- **Minimal-chain consumer with every input discharged except
existential `hP`**: both open steps from existential `hP` alone,
at the shared witnesses.  Merger (stages 1-14), restart, clock,
and witnesses are discharged inside.  Conditional: existential
`hP` is open and Collatz-strength relative to the chain;
neither callback is discharged and Collatz is not proved. -/
theorem open_steps_of_P_exists {Cp : ℝ}
    (hP : ∀ k ≥ 2 ^ 500000, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_merger_P_exists hmerger_witness hP

/-- Eventual existential `hP` alone suffices: some threshold
`K₁` (unrelated to `2^500000`) for existential `hP`.  The
`2^500000` in the fixed form comes from clock/witnesses, not
from merger (threshold `256`) or restart (threshold `2^128`). -/
theorem open_steps_of_P_eventual {Cp : ℝ}
    (hP : ∃ K₁, ∀ k ≥ K₁, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_merger_gstar_P_eventual
    ⟨2 ^ 500000, hmerger_gstar_of_cstar hmerger_witness⟩ hP

end MinimalChainMerged


/-! ## Polynomial merger constant (strengthened trial, chain unrolling)

Following the deep audit n-d35a207fe2 (repairing n-868e5c3274):
the stage-5 trial word is multiplicative, so the small-epoch
constant `G` need not be the astronomical value-function constant
`epochG` (`log10 ≈ 1.38 * 10^7`).  This section formalizes a
polynomial constant by a deterministic trial map and chain
unrolling.  Two deliberate deviations from the audit's quintic
route, both recorded for honesty: the exponent is `7`, not `5`
(the septic `2^ℓ * |b'|^7 ≤ |b|^7` holds for *every* `b`, with
exact minimum `p / r^7 ≈ 1.192` at `b = -5`, whereas the quintic
fails exactly at `b ∈ {-5, -9, …, -29}` and needs a finite base
check for the chain product; exponent `6` still fails at
`b = -5`), and the chain-length bound is the crude `≤ 100` from
the ratio `5|b'| ≤ 4|b|` (exact maximum is `23`, enumeration
only).  The resulting `polyG = 19200 * (2*10^6)^7`
(`log10 ≈ 48.4`) and `mergerCmPoly` (`log10 ≈ 54.7`) are
polynomial and sufficient, far from sharp: the bound is
nontrivial only for `k > mergerCmPoly^2 ≈ 10^109`, still far
below the consumer threshold `2^500000`, and implies nothing
about existential `hP`, which remains open.  Neither callback
is discharged; Collatz is not proved. -/

namespace CollatzConjecture.MergerFinite

/-- Fuelled odd-part decomposition: `oddPartFuel f n = (u, d)`
with `n = 2^u * d`, `d` odd, when `0 < n ≤ f`. -/
def oddPartFuel : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | f + 1, n =>
      if Even n ∧ n ≠ 0 then
        ((oddPartFuel f (n / 2)).1 + 1, (oddPartFuel f (n / 2)).2)
      else (0, n)

theorem oddPartFuel_spec : ∀ (f n : ℕ), n ≤ f → n ≠ 0 →
    n = 2 ^ (oddPartFuel f n).1 * (oddPartFuel f n).2
      ∧ Odd (oddPartFuel f n).2 := by
  intro f
  induction f with
  | zero => intro n hn hn0; omega
  | succ f ih =>
      intro n hn hn0
      by_cases hev : Even n
      · have hcond : Even n ∧ n ≠ 0 := ⟨hev, hn0⟩
        have hstep : oddPartFuel (f + 1) n
            = ((oddPartFuel f (n / 2)).1 + 1,
              (oddPartFuel f (n / 2)).2) := by
          rw [oddPartFuel]
          simp [hcond]
        obtain ⟨r, hr⟩ := hev
        have hdiv : n / 2 ≤ f := by omega
        have hdiv0 : n / 2 ≠ 0 := by omega
        obtain ⟨h1, h2⟩ := ih (n / 2) hdiv hdiv0
        rw [hstep]
        refine ⟨?_, h2⟩
        calc n = 2 * (n / 2) := by omega
          _ = 2 ^ ((oddPartFuel f (n / 2)).1 + 1)
              * (oddPartFuel f (n / 2)).2 := by
              nth_rewrite 1 [h1]
              rw [pow_succ]; ring
      · have hcond : ¬ (Even n ∧ n ≠ 0) := fun h => hev h.1
        have hstep : oddPartFuel (f + 1) n = (0, n) := by
          unfold oddPartFuel
          rw [if_neg hcond]
        rw [hstep]
        exact ⟨by simp, Nat.not_even_iff_odd.mp hev⟩

/-- Deterministic trial data: `(ℓ, b')` for the stage-5 trial
word (halve to odd part, jump, halve, return), with the four
special words of `trial_word_exists` for `b ∈ {1, 3, -3, -1}`.
For `b = 0` this returns `(2, 0)` by the general formula. -/
def trialData (b : ℤ) : ℕ × ℤ :=
  if b = 1 then (3, 0)
  else if b = 3 then (2, 2)
  else if b = -3 then (4, -1)
  else if b = -1 then (3, 0)
  else
    let p := oddPartFuel b.natAbs b.natAbs
    let d : ℤ := if 0 ≤ b then (p.2 : ℤ) else -(p.2 : ℤ)
    let c : ℤ := (3 * d + 1) / 2
    let q := oddPartFuel c.natAbs c.natAbs
    let c₀ : ℤ := if 0 ≤ c then (q.2 : ℤ) else -(q.2 : ℤ)
    (p.1 + q.1 + 2, (c₀ - 1) / 2)

/-- Length of the deterministic trial word. -/
def trialLen (b : ℤ) : ℕ := (trialData b).1

/-- Endpoint intercept of the deterministic trial word. -/
def trialNext (b : ℤ) : ℤ := (trialData b).2

/-- Construction package for `|b| > 50` (so no special word):
the `u/v` decomposition data behind `trialData b`. -/
theorem trialData_package {b : ℤ} (hb : b ≠ 0)
    (hne1 : b ≠ 1) (hne3 : b ≠ 3) (hnem3 : b ≠ -3)
    (hnem1 : b ≠ -1) :
    ∃ (u v dnat c0nat : ℕ) (d c c₀ : ℤ),
      b.natAbs = 2 ^ u * dnat ∧ Odd dnat ∧ Odd d
      ∧ b = (2 : ℤ) ^ u * d ∧ d.natAbs = dnat
      ∧ 2 * c = 3 * d + 1 ∧ c ≠ 0
      ∧ c.natAbs = 2 ^ v * c0nat ∧ Odd c0nat ∧ Odd c₀
      ∧ c = (2 : ℤ) ^ v * c₀ ∧ c₀.natAbs = c0nat
      ∧ trialLen b = u + v + 2
      ∧ trialNext b = (c₀ - 1) / 2 := by
  have hspec1 := oddPartFuel_spec b.natAbs b.natAbs le_rfl
    (Int.natAbs_ne_zero.mpr hb)
  set p := oddPartFuel b.natAbs b.natAbs with hp
  set d : ℤ := if 0 ≤ b then (p.2 : ℤ) else -(p.2 : ℤ) with hd
  have hdabs : d.natAbs = p.2 := by
    rw [hd]; split_ifs <;> simp
  have hdodd : Odd d := by
    rw [hd]; split_ifs
    · obtain ⟨k, hk⟩ := hspec1.2
      exact ⟨k, by omega⟩
    · obtain ⟨k, hk⟩ := hspec1.2
      exact ⟨-k - 1, by omega⟩
  have hb_eq : b = (2 : ℤ) ^ p.1 * d := by
    have h1 : b.natAbs = ((2 : ℤ) ^ p.1 * d).natAbs := by
      rw [Int.natAbs_mul, hdabs]
      simp [hspec1.1]
    by_cases hbnn : 0 ≤ b
    · apply (Int.natAbs_inj_of_nonneg_of_nonneg hbnn ?_).mp h1
      have hdnn : 0 ≤ d := by
        rw [hd, if_pos hbnn]; positivity
      positivity
    · push_neg at hbnn
      apply (Int.natAbs_inj_of_nonpos_of_nonpos hbnn.le ?_).mp h1
      have hdnp : d ≤ 0 := by
        rw [hd, if_neg (not_le.mpr hbnn)]
        simp
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdnp
  set c : ℤ := (3 * d + 1) / 2 with hc
  have h2c : 2 * c = 3 * d + 1 := by
    rw [hc]
    obtain ⟨k, hk⟩ := hdodd
    omega
  have hcne : c ≠ 0 := by
    intro h; rw [h] at h2c; omega
  have hspec2 := oddPartFuel_spec c.natAbs c.natAbs le_rfl
    (Int.natAbs_ne_zero.mpr hcne)
  set q := oddPartFuel c.natAbs c.natAbs with hq
  set c₀ : ℤ := if 0 ≤ c then (q.2 : ℤ) else -(q.2 : ℤ) with hc0
  have hc0abs : c₀.natAbs = q.2 := by
    rw [hc0]; split_ifs <;> simp
  have hc0odd : Odd c₀ := by
    rw [hc0]; split_ifs
    · obtain ⟨k, hk⟩ := hspec2.2
      exact ⟨k, by omega⟩
    · obtain ⟨k, hk⟩ := hspec2.2
      exact ⟨-k - 1, by omega⟩
  have hc_eq : c = (2 : ℤ) ^ q.1 * c₀ := by
    have h1 : c.natAbs = ((2 : ℤ) ^ q.1 * c₀).natAbs := by
      rw [Int.natAbs_mul, hc0abs]
      simp [hspec2.1]
    by_cases hcnn : 0 ≤ c
    · apply (Int.natAbs_inj_of_nonneg_of_nonneg hcnn ?_).mp h1
      have hdnn : 0 ≤ c₀ := by
        rw [hc0, if_pos hcnn]; positivity
      positivity
    · push_neg at hcnn
      apply (Int.natAbs_inj_of_nonpos_of_nonpos hcnn.le ?_).mp h1
      have hdnp : c₀ ≤ 0 := by
        rw [hc0, if_neg (not_le.mpr hcnn)]
        simp
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdnp
  have hdata : trialData b = (p.1 + q.1 + 2, (c₀ - 1) / 2) := by
    unfold trialData
    rw [if_neg hne1, if_neg hne3, if_neg hnem3, if_neg hnem1]
  exact ⟨p.1, q.1, p.2, q.2, d, c, c₀, hspec1.1, hspec1.2, hdodd,
    hb_eq, hdabs, h2c, hcne, hspec2.1, hspec2.2, hc0odd, hc_eq,
    hc0abs, by rw [trialLen, hdata], by rw [trialNext, hdata]⟩

/-- Arithmetic bounds from the construction package:
`2|b'| ≤ c0nat + 1`, `2|c| ≤ 3 * dnat + 1`,
`4|b'| ≤ 3 * dnat + 3`. -/
theorem trialData_arith {b : ℤ} (hD : 50 < b.natAbs) :
    ∃ (u v dnat c0nat : ℕ),
      b.natAbs = 2 ^ u * dnat ∧ 1 ≤ dnat ∧ 1 ≤ c0nat
      ∧ trialLen b = u + v + 2
      ∧ 2 * (trialNext b).natAbs ≤ c0nat + 1
      ∧ 2 ^ v * c0nat ≤ (3 * dnat + 1) / 2
      ∧ 4 * (trialNext b).natAbs ≤ 3 * dnat + 3
      ∧ 2 ^ trialLen b ≤ 8 * b.natAbs := by
  obtain ⟨u, v, dnat, c0nat, d, c, c₀, hbabs, hdodd, -, -,
    hdabs, h2c, -, hcabs, hc0odd, hc0odd', -, hc0abs,
    hlen, hnext⟩ := trialData_package (b := b) (by
      intro h; rw [h] at hD; simp at hD)
    (by intro h; rw [h] at hD; simp at hD)
    (by intro h; rw [h] at hD; simp at hD)
    (by intro h; rw [h] at hD; simp at hD)
    (by intro h; rw [h] at hD; simp at hD)
  have hdpos : 1 ≤ dnat := hdodd.pos
  have hc0pos : 1 ≤ c0nat := hc0odd.pos
  have h2next : 2 * (trialNext b).natAbs ≤ c0nat + 1 := by
    rw [hnext]
    have h1 : 2 * ((c₀ - 1) / 2) = c₀ - 1 := by
      obtain ⟨k, hk⟩ := hc0odd'; omega
    have ha : (2 * ((c₀ - 1) / 2)).natAbs
        = 2 * ((c₀ - 1) / 2).natAbs := by
      rw [Int.natAbs_mul]; rfl
    have hb' : (c₀ - 1).natAbs ≤ c0nat + 1 := by
      calc (c₀ - 1).natAbs
          ≤ c₀.natAbs + (-1 : ℤ).natAbs := by
            have h := Int.natAbs_add_le c₀ (-1)
            simpa [sub_eq_add_neg] using h
        _ = c0nat + 1 := by rw [hc0abs]; rfl
    omega
  have h2cabs : 2 * c.natAbs ≤ 3 * dnat + 1 := by
    have ha : (2 * c).natAbs = 2 * c.natAbs := by
      rw [Int.natAbs_mul]; rfl
    have hb' : (3 * d + 1).natAbs ≤ 3 * dnat + 1 := by
      calc (3 * d + 1).natAbs
          ≤ (3 * d).natAbs + (1 : ℤ).natAbs :=
            Int.natAbs_add_le _ _
        _ = 3 * dnat + 1 := by
            rw [Int.natAbs_mul, hdabs]; rfl
    omega
  have hcle : 2 ^ v * c0nat ≤ (3 * dnat + 1) / 2 := by
    rw [← hcabs]
    omega
  have hc0le : c0nat ≤ c.natAbs := by
    rw [hcabs]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) v)
  refine ⟨u, v, dnat, c0nat, hbabs, hdpos, hc0pos, hlen,
    h2next, hcle, by omega, ?_⟩
  -- `2^ℓ = 4 * 2^u * 2^v ≤ 8 * 2^u * dnat = 8|b|`
  have h2v : 2 ^ v ≤ 2 * dnat := by
    have h1 : 2 ^ v * c0nat ≤ 2 * dnat := by
      have := hcle
      omega
    calc 2 ^ v ≤ 2 ^ v * c0nat :=
          Nat.le_mul_of_pos_right _ hc0pos
      _ ≤ 2 * dnat := h1
  rw [hlen, hbabs]
  calc 2 ^ (u + v + 2) = 4 * 2 ^ u * 2 ^ v := by
        rw [pow_add, pow_add]; ring
    _ ≤ 4 * 2 ^ u * (2 * dnat) :=
        Nat.mul_le_mul_left (4 * 2 ^ u) h2v
    _ = 8 * (2 ^ u * dnat) := by ring

/-- Ratio bound for every nonzero `b`: `5|b'| ≤ 4|b|`
(exact maximum ratio `4/5` at `b = -5`). -/
theorem trialNext_ratio {b : ℤ} (hb : b ≠ 0) :
    5 * (trialNext b).natAbs ≤ 4 * b.natAbs := by
  by_cases hD : 50 < b.natAbs
  · obtain ⟨u, v, dnat, c0nat, hbabs, hdpos, -, -,
      -, -, h4, -⟩ := trialData_arith hD
    by_cases hu : 1 ≤ u
    · have hge : 2 * dnat ≤ b.natAbs := by
        rw [hbabs]
        have h2u : 2 ≤ 2 ^ u := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
        exact Nat.mul_le_mul_right dnat h2u
      omega
    · have hu0 : u = 0 := by omega
      rw [hbabs, hu0] at hD ⊢
      simp at hD ⊢
      omega
  · push_neg at hD
    have h1 : -50 ≤ b := by omega
    have h2 : b ≤ 50 := by omega
    interval_cases b <;> revert hb <;> decide

/-- Strict decrease of the trial map at every nonzero `b`. -/
theorem trialNext_natAbs_lt {b : ℤ} (hb : b ≠ 0) :
    (trialNext b).natAbs < b.natAbs := by
  have h := trialNext_ratio hb
  have hpos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  omega

/-- Septic bound for `|b| ≤ 2 * 10^6`:
`2^ℓ * |b'|^7 ≤ |b|^7`, i.e. `p ≥ r^7` for `p = 2^-ℓ`,
`r = |b'| / |b|`.  Exact minimum of `p / r^7` over the range
is `≈ 1.192` at `b = -5`; exponent `6` fails there
(`p / r^6 ≈ 0.954`) and exponent `5` fails at
`b ∈ {-5, -9, …, -29}`.  Small `|b| ≤ 50` is a finite
`decide`; large `|b|` uses `|b'| ≤ (4 / 2^ℓ + 1/102) * |b|`
and `ℓ ∈ [2, 23]`. -/
theorem trialNext_septic {b : ℤ} (hb : b ≠ 0)
    (hbabs : b.natAbs ≤ 2000000) (hlen : trialLen b ≤ 23) :
    2 ^ trialLen b * (trialNext b).natAbs ^ 7 ≤ b.natAbs ^ 7 := by
  by_cases hD : 50 < b.natAbs
  · obtain ⟨u, v, dnat, c0nat, hbabs_eq, hdpos, hc0pos, hlen_eq,
      h2next, hcle, -, -⟩ := trialData_arith hD
    -- Real bound: `|b'| ≤ (4 / 2^ℓ + 1/102) * |b|`.
    have hnextR : ((trialNext b).natAbs : ℝ)
        ≤ (4 / (2 : ℝ) ^ trialLen b + 1 / 102) * b.natAbs := by
      have hA : (1 : ℝ) ≤ dnat := by exact_mod_cast hdpos
      have hD51 : (51 : ℝ) ≤ b.natAbs := by
        exact_mod_cast hD
      have h2nextR : 2 * ((trialNext b).natAbs : ℝ)
          ≤ c0nat + 1 := by exact_mod_cast h2next
      have hcleR : (2 : ℝ) ^ v * c0nat ≤ (3 * dnat + 1) / 2 := by
        have h := hcle
        have hcast : ((2 ^ v * c0nat : ℕ) : ℝ)
            ≤ (((3 * dnat + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at hcast
        refine le_trans hcast ?_
        have hdiv : (((3 * dnat + 1) / 2 : ℕ) : ℝ)
            ≤ (3 * dnat + 1) / 2 := by
          have hle : 2 * ((3 * dnat + 1) / 2) ≤ 3 * dnat + 1 :=
            Nat.mul_div_le _ _
          have hcast2 : ((2 * ((3 * dnat + 1) / 2) : ℕ) : ℝ)
              ≤ ((3 * dnat + 1 : ℕ) : ℝ) := by exact_mod_cast hle
          push_cast at hcast2
          linarith
        exact hdiv
      have hpowv : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
      have hc0R : (c0nat : ℝ) ≤ (3 * dnat + 1) / (2 * (2 : ℝ) ^ v) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ v)]
        have := hcleR
        nlinarith [this, hpowv]
      have hbR : (b.natAbs : ℝ) = (2 : ℝ) ^ u * dnat := by
        rw [hbabs_eq]; push_cast; ring
      rw [hlen_eq]
      have hgoal : (4 / (2 : ℝ) ^ (u + v + 2) + 1 / 102)
            * b.natAbs
          = dnat / (2 : ℝ) ^ v + b.natAbs / 102 := by
        rw [hbR, pow_add, pow_add]
        field_simp
        ring
      rw [hgoal]
      have hmain : ((trialNext b).natAbs : ℝ)
          ≤ dnat / (2 : ℝ) ^ v + 1 / 2 := by
        have h1 : (c0nat : ℝ) + 1
            ≤ 2 * (dnat / (2 : ℝ) ^ v) + 1 := by
          have h2 : (3 * dnat + 1 : ℝ) / (2 * (2 : ℝ) ^ v)
              ≤ 2 * (dnat / (2 : ℝ) ^ v) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ v)]
            have hcancel : 2 * ((dnat : ℝ) / (2 : ℝ) ^ v)
                * (2 * (2 : ℝ) ^ v) = 4 * dnat := by
              field_simp
              ring
            rw [hcancel]
            linarith [hA]
          linarith [hc0R, h2]
        linarith [h2nextR, h1]
      have hhalf : (1 : ℝ) / 2 ≤ b.natAbs / 102 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 102)]
        linarith [hD51]
      linarith [hmain, hhalf]
    -- Finite length cases.
    have hlen2 : 2 ≤ trialLen b := by
      rw [hlen_eq]; omega
    have hDR : (0 : ℝ) ≤ b.natAbs := by positivity
    have hnR : (0 : ℝ) ≤ (trialNext b).natAbs := by positivity
    have hratioR : ((trialNext b).natAbs : ℝ)
        ≤ 4 / 5 * b.natAbs := by
      have h := trialNext_ratio hb
      have hcast : (5 : ℝ) * (trialNext b).natAbs
          ≤ 4 * b.natAbs := by exact_mod_cast h
      linarith
    have hpow := pow_le_pow_left₀ hnR hnextR 7
    have hpowr := pow_le_pow_left₀ hnR hratioR 7
    have hD7 : (0 : ℝ) ≤ (b.natAbs : ℝ) ^ 7 := by positivity
    by_cases hℓ2 : trialLen b = 2
    · have hfact : ((trialNext b).natAbs : ℝ) ^ 7
          ≤ (4 / 5 : ℝ) ^ 7 * (b.natAbs : ℝ) ^ 7 := by
        have h := hpowr
        rwa [mul_pow] at h
      have hgoalR : (2 : ℝ) ^ trialLen b
          * ((trialNext b).natAbs : ℝ) ^ 7
          ≤ (b.natAbs : ℝ) ^ 7 := by
        rw [hℓ2]
        have hcoef : (2 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ 7 ≤ 1 := by
          norm_num
        calc (2 : ℝ) ^ 2 * ((trialNext b).natAbs : ℝ) ^ 7
            ≤ (2 : ℝ) ^ 2
              * ((4 / 5 : ℝ) ^ 7 * (b.natAbs : ℝ) ^ 7) :=
              mul_le_mul_of_nonneg_left hfact (by positivity)
          _ = ((2 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ 7)
              * (b.natAbs : ℝ) ^ 7 := by ring
          _ ≤ 1 * (b.natAbs : ℝ) ^ 7 :=
              mul_le_mul_of_nonneg_right hcoef hD7
          _ = (b.natAbs : ℝ) ^ 7 := one_mul _
      exact_mod_cast hgoalR
    · have hlen3 : 3 ≤ trialLen b := by omega
      have hcoef : (2 : ℝ) ^ trialLen b
          * (4 / (2 : ℝ) ^ trialLen b + 1 / 102) ^ 7 ≤ 1 := by
        interval_cases hℓ : trialLen b <;> norm_num
      have hfact : ((trialNext b).natAbs : ℝ) ^ 7
          ≤ (4 / (2 : ℝ) ^ trialLen b + 1 / 102) ^ 7
            * (b.natAbs : ℝ) ^ 7 := by
        have h := hpow
        rwa [mul_pow] at h
      have hgoalR : (2 : ℝ) ^ trialLen b
          * ((trialNext b).natAbs : ℝ) ^ 7
          ≤ (b.natAbs : ℝ) ^ 7 := by
        calc (2 : ℝ) ^ trialLen b
              * ((trialNext b).natAbs : ℝ) ^ 7
            ≤ (2 : ℝ) ^ trialLen b
              * ((4 / (2 : ℝ) ^ trialLen b + 1 / 102) ^ 7
                * (b.natAbs : ℝ) ^ 7) :=
              mul_le_mul_of_nonneg_left hfact (by positivity)
          _ = ((2 : ℝ) ^ trialLen b
              * (4 / (2 : ℝ) ^ trialLen b + 1 / 102) ^ 7)
              * (b.natAbs : ℝ) ^ 7 := by ring
          _ ≤ 1 * (b.natAbs : ℝ) ^ 7 :=
              mul_le_mul_of_nonneg_right hcoef hD7
          _ = (b.natAbs : ℝ) ^ 7 := one_mul _
      exact_mod_cast hgoalR
  · push_neg at hD
    have h1 : -50 ≤ b := by omega
    have h2 : b ≤ 50 := by omega
    interval_cases b <;> revert hb <;> decide

/-- Strengthened trial statement: a word of length
`trialLen b ≤ 23` realizing `trialNext b`, with ratio, septic,
and `2^ℓ ≤ 8|b|` bounds. -/
theorem trialData_spec {b : ℤ} (hb : b ≠ 0)
    (hbabs : b.natAbs ≤ 2000000) :
    ∃ w, w.length = trialLen b ∧ runWord w (0, b) = (0, trialNext b)
      ∧ (∀ p ∈ w, p ≤ 1) ∧ trialLen b ≤ 23
      ∧ 5 * (trialNext b).natAbs ≤ 4 * b.natAbs
      ∧ 2 ^ trialLen b * (trialNext b).natAbs ^ 7 ≤ b.natAbs ^ 7
      ∧ 2 ^ trialLen b ≤ 8 * b.natAbs := by
  have hratio := trialNext_ratio hb
  by_cases hsmall : b = 1 ∨ b = 3 ∨ b = -3 ∨ b = -1
  · rcases hsmall with rfl | rfl | rfl | rfl
    · exact ⟨[0, 0, 1], by decide, by decide, by decide,
        by decide, hratio, by decide, by decide⟩
    · exact ⟨[0, 1], by decide, by decide, by decide,
        by decide, hratio, by decide, by decide⟩
    · exact ⟨[0, 0, 0, 1], by decide, by decide, by decide,
        by decide, hratio, by decide, by decide⟩
    · exact ⟨[1, 0, 1], by decide, by decide, by decide,
        by decide, hratio, by decide, by decide⟩
  push_neg at hsmall
  obtain ⟨hb1, hb3, hbm3, hbm1⟩ := hsmall
  obtain ⟨u, v, dnat, c0nat, d, c, c₀, hbabs_eq, hdodd, hdodd',
    hb_eq, hdabs, h2c, hcne, hcabs, hc0odd, hc0odd', hc_eq,
    hc0abs, hlen_eq, hnext_eq⟩ :=
    trialData_package hb hb1 hb3 hbm3 hbm1
  have hdpos : 1 ≤ dnat := hdodd.pos
  have hlen23 : trialLen b ≤ 23 := by
    by_cases hD : 50 < b.natAbs
    · rw [hlen_eq]
      have h2u : 2 ^ u ≤ b.natAbs := by
        rw [hbabs_eq]
        exact Nat.le_mul_of_pos_right _ hdpos
      have h2v : 2 ^ v ≤ c.natAbs := by
        rw [hcabs]
        exact Nat.le_mul_of_pos_right _ hc0odd.pos
      have hc2 : 2 * c.natAbs ≤ 3 * dnat + 1 := by
        have ha : (2 * c).natAbs = 2 * c.natAbs := by
          rw [Int.natAbs_mul]; rfl
        have hb' : (3 * d + 1).natAbs ≤ 3 * dnat + 1 := by
          calc (3 * d + 1).natAbs
              ≤ (3 * d).natAbs + (1 : ℤ).natAbs :=
                Int.natAbs_add_le _ _
            _ = 3 * dnat + 1 := by
                rw [Int.natAbs_mul, hdabs]; rfl
        omega
      have hpow : 2 ^ (u + v + 1) ≤ 8000000 := by
        have h1 : 2 ^ (u + v + 1) = 2 ^ u * (2 * 2 ^ v) := by
          rw [pow_add, pow_succ]; ring
        have h2 : 2 ^ u * (2 * 2 ^ v) ≤ 2 ^ u * (2 * c.natAbs) := by
          apply Nat.mul_le_mul_left
          omega
        have h3 : 2 ^ u * (2 * c.natAbs)
            ≤ 3 * b.natAbs + 2 ^ u := by
          have h4 : 2 ^ u * (2 * c.natAbs)
              ≤ 2 ^ u * (3 * dnat + 1) :=
            Nat.mul_le_mul_left _ hc2
          have h5 : 2 ^ u * (3 * dnat + 1)
              = 3 * b.natAbs + 2 ^ u := by
            rw [hbabs_eq]; ring
          omega
        omega
      have huv : u + v + 1 ≤ 22 := by
        by_contra h
        push_neg at h
        have hge : 2 ^ 23 ≤ 2 ^ (u + v + 1) :=
          Nat.pow_le_pow_right (by norm_num) h
        norm_num at hge
        omega
      omega
    · push_neg at hD
      have h1 : -50 ≤ b := by omega
      have h2 : b ≤ 50 := by omega
      interval_cases b <;> revert hb <;> decide
  have h8 : 2 ^ trialLen b ≤ 8 * b.natAbs := by
    by_cases hD : 50 < b.natAbs
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h8⟩ :=
        trialData_arith hD
      exact h8
    · push_neg at hD
      have h1 : -50 ≤ b := by omega
      have h2 : b ≤ 50 := by omega
      interval_cases b <;> revert hb <;> decide
  refine ⟨List.replicate u 0 ++ [0] ++ List.replicate v 0 ++ [1],
    ?_, ?_, ?_, hlen23, hratio,
    trialNext_septic hb hbabs hlen23, h8⟩
  · simp only [List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, hlen_eq]
    omega
  · have hrun1 : runWord (List.replicate u 0) (0, b) = (0, d) := by
      rw [hb_eq]; exact runWord_replicate_zero_zero u d
    have hc_def : c = (3 * d + 1) / 2 := by
      obtain ⟨k, hk⟩ := hdodd'
      omega
    have hrun2 : runWord [0] (0, d) = (1, c) := by
      show runWord (0 :: []) (0, d) = _
      rw [runWord, stepState_zero_odd
        (Int.not_even_iff_odd.mpr hdodd')]
      simp [runWord, hc_def]
    have hrun3 : runWord (List.replicate v 0) (1, c) = (1, c₀) := by
      rw [hc_eq]; exact runWord_replicate_zero_one v c₀
    have hrun4 : runWord [1] (1, c₀) = (0, (c₀ - 1) / 2) := by
      show runWord (1 :: []) (1, c₀) = _
      rw [runWord,
        stepState_one_odd (Int.not_even_iff_odd.mpr hc0odd')]
      simp [runWord]
    calc runWord (List.replicate u 0 ++ [0]
          ++ List.replicate v 0 ++ [1]) (0, b)
        = runWord [1] (runWord (List.replicate v 0)
            (runWord [0] (runWord (List.replicate u 0) (0, b)))) := by
          rw [runWord_append, runWord_append, runWord_append]
      _ = (0, trialNext b) := by
          rw [hrun1, hrun2, hrun3, hrun4, hnext_eq]
  · intro p hp
    simp only [List.mem_append, List.mem_replicate, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩) | rfl) <;>
      norm_num

/-- Chain product `P(b) = ∏ 2^-ℓ_i` along the deterministic
trial chain `b, trialNext b, …` until absorption. -/
noncomputable def trialProd : ℤ → ℝ
  | b => if b = 0 then 1
      else (1 / 2 : ℝ) ^ trialLen b * trialProd (trialNext b)
termination_by b => b.natAbs
decreasing_by exact trialNext_natAbs_lt (by assumption)

/-- Chain length `n(b)` along the deterministic trial chain. -/
def trialSteps : ℤ → ℕ
  | b => if b = 0 then 0 else trialSteps (trialNext b) + 1
termination_by b => b.natAbs
decreasing_by exact trialNext_natAbs_lt (by assumption)

theorem trialProd_zero : trialProd 0 = 1 := by
  rw [trialProd]; simp

theorem trialProd_of_ne {b : ℤ} (hb : b ≠ 0) :
    trialProd b
      = (1 / 2 : ℝ) ^ trialLen b * trialProd (trialNext b) := by
  rw [trialProd]; simp [hb]

theorem trialSteps_zero : trialSteps 0 = 0 := by
  rw [trialSteps]; simp

theorem trialSteps_of_ne {b : ℤ} (hb : b ≠ 0) :
    trialSteps b = trialSteps (trialNext b) + 1 := by
  rw [trialSteps]; simp [hb]

theorem trialProd_pos (b : ℤ) : 0 < trialProd b := by
  induction h : b.natAbs using Nat.strong_induction_on
    generalizing b with
  | _ n ih =>
  by_cases hb : b = 0
  · rw [hb, trialProd_zero]; norm_num
  · rw [trialProd_of_ne hb]
    apply mul_pos (by positivity)
    exact ih (trialNext b).natAbs
      (by rw [← h]; exact trialNext_natAbs_lt hb) (trialNext b) rfl

/-- Chain product lower bound `P(b) ≥ 1 / (8|b|^7)` for
`1 ≤ |b| ≤ 2 * 10^6`, by strong induction on `|b|` using the
septic bound at each step and `2^ℓ ≤ 8|b|` at the absorbing
step.  No finite base check is needed because the septic
bound holds at every `b` (exponent `7`; see
`trialNext_septic`). -/
theorem trialProd_ge {b : ℤ} (hb : b ≠ 0)
    (hbabs : b.natAbs ≤ 2000000) :
    1 / (8 * (b.natAbs : ℝ) ^ 7) ≤ trialProd b := by
  induction h : b.natAbs using Nat.strong_induction_on
    generalizing b with
  | _ n ih =>
  rw [← h]
  obtain ⟨w, hwlen, -, -, hlen23, -, hseptic, h8⟩ :=
    trialData_spec hb hbabs
  rw [trialProd_of_ne hb]
  by_cases hb' : trialNext b = 0
  · rw [hb', trialProd_zero, mul_one]
    have hDpos : (0 : ℝ) < b.natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr hb
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * b.natAbs ^ 7)]
    have h8R : (2 : ℝ) ^ trialLen b ≤ 8 * b.natAbs := by
      exact_mod_cast h8
    have hpow : (1 : ℝ) ≤ (b.natAbs : ℝ) ^ 6 := by
      apply one_le_pow₀
      exact_mod_cast Int.natAbs_pos.mpr hb
    have hhalf : (1 / 2 : ℝ) ^ trialLen b
        = 1 / (2 : ℝ) ^ trialLen b := by
      simp
    rw [hhalf, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have hprod := mul_le_mul h8R hpow (by norm_num)
      (by positivity : (0 : ℝ) ≤ 8 * b.natAbs)
    nlinarith [hprod, h8R, hpow, hDpos,
      pow_pos (show (0 : ℝ) < 2 by norm_num) (trialLen b)]
  · have hlt := trialNext_natAbs_lt hb
    have hb'abs : (trialNext b).natAbs ≤ 2000000 :=
      le_trans hlt.le hbabs
    have ih' := ih (trialNext b).natAbs (by rw [← h]; exact hlt)
      hb' hb'abs rfl
    have hDpos : (0 : ℝ) < b.natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr hb
    have hD'pos : (0 : ℝ) < (trialNext b).natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr hb'
    have hsepticR : (2 : ℝ) ^ trialLen b
        * ((trialNext b).natAbs : ℝ) ^ 7
        ≤ (b.natAbs : ℝ) ^ 7 := by
      have hcast : ((2 ^ trialLen b
          * (trialNext b).natAbs ^ 7 : ℕ) : ℝ)
          ≤ ((b.natAbs ^ 7 : ℕ) : ℝ) := by exact_mod_cast hseptic
      push_cast at hcast
      convert hcast using 2 <;> push_cast <;> ring
    have hhalf : (1 / 2 : ℝ) ^ trialLen b
        = 1 / (2 : ℝ) ^ trialLen b := by
      simp
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * b.natAbs ^ 7),
      hhalf]
    have hstep : (1 : ℝ) / (2 : ℝ) ^ trialLen b
          * (1 / (8 * ((trialNext b).natAbs : ℝ) ^ 7))
        ≤ 1 / (2 : ℝ) ^ trialLen b * trialProd (trialNext b) := by
      apply mul_le_mul_of_nonneg_left ih' (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hstep
      (by positivity : (0 : ℝ) ≤ 8 * (b.natAbs : ℝ) ^ 7)
    refine le_trans ?_ hmul
    have h2ne : (2 : ℝ) ^ trialLen b ≠ 0 := by positivity
    have hD'ne : ((trialNext b).natAbs : ℝ) ≠ 0 :=
      ne_of_gt hD'pos
    have heq : (1 / (2 : ℝ) ^ trialLen b
          * (1 / (8 * ((trialNext b).natAbs : ℝ) ^ 7)))
          * (8 * (b.natAbs : ℝ) ^ 7)
        = (b.natAbs : ℝ) ^ 7
          / ((2 : ℝ) ^ trialLen b
            * ((trialNext b).natAbs : ℝ) ^ 7) := by
      field_simp
    rw [heq, le_div_iff₀ (by positivity)]
    nlinarith [hsepticR]

/-- Chain length bound `n(b) ≤ 100` for `|b| ≤ 2 * 10^6`,
from the ratio `5|b'| ≤ 4|b|` (exact maximum `23`,
enumeration only; `100` is crude and sufficient). -/
theorem trialSteps_le {b : ℤ} (hbabs : b.natAbs ≤ 2000000) :
    trialSteps b ≤ 100 := by
  have key : ∀ (k : ℕ) (b : ℤ),
      (b.natAbs : ℝ) ≤ 2000000 * (4 / 5 : ℝ) ^ (100 - k) →
      trialSteps b ≤ k := by
    intro k
    induction k with
    | zero =>
        intro b hb
        have hb2 : (b.natAbs : ℝ) < 1 :=
          lt_of_le_of_lt hb (by norm_num)
        have hb0 : b = 0 := by
          by_contra hne
          have hpos : (1 : ℝ) ≤ b.natAbs := by
            exact_mod_cast Int.natAbs_pos.mpr hne
          linarith
        rw [hb0, trialSteps_zero]
    | succ k ih =>
        intro b hb
        by_cases hb0 : b = 0
        · rw [hb0, trialSteps_zero]; omega
        · rw [trialSteps_of_ne hb0]
          have hratio := trialNext_ratio hb0
          have hratioR : ((trialNext b).natAbs : ℝ)
              ≤ 4 / 5 * b.natAbs := by
            have hcast : (5 : ℝ) * (trialNext b).natAbs
                ≤ 4 * b.natAbs := by exact_mod_cast hratio
            linarith
          have hb' : ((trialNext b).natAbs : ℝ)
              ≤ 2000000 * (4 / 5 : ℝ) ^ (100 - k) := by
            by_cases hk : k < 100
            · have hexp : (100 - k) = (100 - (k + 1)) + 1 := by
                omega
              calc ((trialNext b).natAbs : ℝ)
                  ≤ 4 / 5 * b.natAbs := hratioR
                _ ≤ 4 / 5
                    * (2000000 * (4 / 5 : ℝ) ^ (100 - (k + 1))) :=
                    mul_le_mul_of_nonneg_left hb (by norm_num)
                _ = 2000000 * (4 / 5 : ℝ) ^ (100 - k) := by
                    rw [hexp, pow_succ]; ring
            · have e1 : 100 - k = 0 := by omega
              have e2 : 100 - (k + 1) = 0 := by omega
              rw [e1]
              simp only [pow_zero, mul_one]
              have hb2 : (b.natAbs : ℝ) ≤ 2000000 := by
                rwa [e2, pow_zero, mul_one] at hb
              have hbnn : (0 : ℝ) ≤ b.natAbs := by positivity
              calc ((trialNext b).natAbs : ℝ)
                  ≤ 4 / 5 * b.natAbs := hratioR
                _ ≤ 2000000 := by linarith
          have := ih (trialNext b) hb'
          omega
  apply key 100 b
  have hcast : (b.natAbs : ℝ) ≤ 2000000 := by
    exact_mod_cast hbabs
  simpa using hcast

/-- Polynomial small-epoch constant
`polyG = 19200 * (2 * 10^6)^7` (`log10 ≈ 48.4`), replacing
the astronomical `epochG` (`log10 ≈ 1.38 * 10^7`). -/
noncomputable def polyG : ℝ := 19200 * (2000000 : ℝ) ^ 7

theorem polyG_pos : 0 < polyG := by
  unfold polyG; positivity

/-- Chain value function `F(b) = 24 * n(b) + (1 - P(b)) * polyG`. -/
noncomputable def polyF (b : ℤ) : ℝ :=
  24 * trialSteps b + (1 - trialProd b) * polyG

theorem polyF_zero : polyF 0 = 0 := by
  unfold polyF
  rw [trialSteps_zero, trialProd_zero]
  norm_num

/-- `F(b) ≤ polyG` for small `b`: `24 * n(b) ≤ 2400 ≤ P(b) * polyG`
since `P(b) ≥ 1 / (8|b|^7) ≥ 1 / (8 * (2*10^6)^7)`. -/
theorem polyF_le_polyG {b : ℤ} (hb : b ≠ 0)
    (hbabs : b.natAbs ≤ 2000000) : polyF b ≤ polyG := by
  have hsteps := trialSteps_le hbabs
  have hprod := trialProd_ge hb hbabs
  have hDpos : (0 : ℝ) < b.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr hb
  have hprodG : 2400 ≤ trialProd b * polyG := by
    have h1 : (1 : ℝ) / (8 * (2000000 : ℝ) ^ 7) ≤ trialProd b := by
      refine le_trans ?_ hprod
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ hDpos.le _ 7
      exact_mod_cast hbabs
    unfold polyG
    have h2 : (1 : ℝ) / (8 * (2000000 : ℝ) ^ 7)
        * (19200 * (2000000 : ℝ) ^ 7) = 2400 := by
      field_simp
      ring
    calc (2400 : ℝ)
        = 1 / (8 * (2000000 : ℝ) ^ 7)
          * (19200 * (2000000 : ℝ) ^ 7) := h2.symm
      _ ≤ trialProd b * (19200 * (2000000 : ℝ) ^ 7) := by
          apply mul_le_mul_of_nonneg_right h1 (by positivity)
  unfold polyF
  have hstepsR : (24 : ℝ) * trialSteps b ≤ 2400 := by
    have : (trialSteps b : ℝ) ≤ 100 := by exact_mod_cast hsteps
    linarith
  linarith [hprodG, hstepsR, polyG_pos]

/-- Recursion inequality for the value function:
`24 + p * F(b') + (1 - p) * polyG ≤ F(b)` with
`p = 2^-trialLen b`, `b' = trialNext b`.  This is the
unrolling step of n-d35a207fe2 §3; it uses only
`n(b) = n(b') + 1`, `P(b) = p * P(b')`, and `p ≤ 1`. -/
theorem polyF_recursion {b : ℤ} (hb : b ≠ 0) :
    24 + (1 / 2 : ℝ) ^ trialLen b * polyF (trialNext b)
        + (1 - (1 / 2 : ℝ) ^ trialLen b) * polyG
      ≤ polyF b := by
  unfold polyF
  rw [trialSteps_of_ne hb, trialProd_of_ne hb]
  have hp : (1 / 2 : ℝ) ^ trialLen b ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ trialLen b := by positivity
  have hsteps : (0 : ℝ) ≤ trialSteps (trialNext b) := by
    exact_mod_cast Nat.zero_le _
  push_cast
  nlinarith [hp, hp0, hsteps, polyG_pos,
    trialProd_pos (trialNext b)]

/-- Trial word length at least `2` at every nonzero `b`
(special words have lengths `3, 2, 4, 3`; general word
`u + v + 2`). -/
theorem trialLen_ge_two {b : ℤ} (hb : b ≠ 0) :
    2 ≤ trialLen b := by
  by_cases hsmall : b = 1 ∨ b = 3 ∨ b = -3 ∨ b = -1
  · rcases hsmall with rfl | rfl | rfl | rfl <;> decide
  · push_neg at hsmall
    obtain ⟨hb1, hb3, hbm3, hbm1⟩ := hsmall
    obtain ⟨u, v, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, hlen_eq, -⟩ :=
      trialData_package hb hb1 hb3 hbm3 hbm1
    rw [hlen_eq]; omega

/-- Chain product at most `1` everywhere. -/
theorem trialProd_le_one (b : ℤ) : trialProd b ≤ 1 := by
  induction h : b.natAbs using Nat.strong_induction_on
    generalizing b with
  | _ n ih =>
  by_cases hb : b = 0
  · rw [hb, trialProd_zero]
  · rw [trialProd_of_ne hb]
    have h1 := ih (trialNext b).natAbs
      (by rw [← h]; exact trialNext_natAbs_lt hb) (trialNext b) rfl
    have hp : (1 / 2 : ℝ) ^ trialLen b ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ trialLen b := by
      positivity
    nlinarith [trialProd_pos (trialNext b), h1, hp, hp0]

theorem polyF_nonneg (b : ℤ) : 0 ≤ polyF b := by
  unfold polyF
  have hsteps : (0 : ℝ) ≤ 24 * trialSteps b := by
    have : (0 : ℝ) ≤ trialSteps b := by
      exact_mod_cast Nat.zero_le _
    linarith
  have hterm : (0 : ℝ) ≤ (1 - trialProd b) * polyG :=
    mul_nonneg (by linarith [trialProd_le_one b]) polyG_pos.le
  linarith

/-- `F(b) ≥ 24` at nonzero `b`: at least one chain step. -/
theorem polyF_ge_24 {b : ℤ} (hb : b ≠ 0) : 24 ≤ polyF b := by
  unfold polyF
  have hsteps : (1 : ℝ) ≤ trialSteps b := by
    rw [trialSteps_of_ne hb]
    have : (0 : ℝ) ≤ trialSteps (trialNext b) := by
      exact_mod_cast Nat.zero_le _
    push_cast
    linarith
  have hterm : (0 : ℝ) ≤ (1 - trialProd b) * polyG :=
    mul_nonneg (by linarith [trialProd_le_one b]) polyG_pos.le
  linarith

/-- Polynomial small-epoch bound, strong induction on horizon:
generic compatible `≤ polyG`, start `≤ polyF b`, holding
`≤ polyF b - 1` for `1 ≤ |b| ≤ 2*10^6`.  The holding step
decomposes at the deterministic trial word
(`trialData_spec`): at most `ℓ ≤ 23` starts in the first `ℓ`
steps, trial paths (fraction `2^-ℓ`) end at a compatible
grade-`0` state with value `≤ polyF (trialNext b)`, other
paths are generic `≤ polyG`; `polyF_recursion` closes.
This replaces the astronomical `epochG` value function of
`smallCount_bounds` by the polynomial `polyG`
(n-d35a207fe2 chain unrolling, exponent `7`). -/
theorem smallCount_poly_bounds :
    ∀ K : ℕ,
      (∀ (ph : EpochPhase) (s : ℕ × ℤ), Compat ph s →
        smallCount K ph s ≤ polyG)
      ∧ (∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount K .start (0, b) ≤ polyF b)
      ∧ (∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount K .hold (0, b) ≤ polyF b - 1) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ihK =>
    cases K with
    | zero =>
      refine ⟨fun ph s _ => ?_, fun b _ _ => ?_, fun b hb _ => ?_⟩
      · show smallCount 0 ph s ≤ polyG
        unfold smallCount
        rw [phaseExpect_zero]
        exact polyG_pos.le
      · show smallCount 0 .start (0, b) ≤ polyF b
        unfold smallCount
        rw [phaseExpect_zero]
        exact polyF_nonneg b
      · show smallCount 0 .hold (0, b) ≤ polyF b - 1
        unfold smallCount
        rw [phaseExpect_zero]
        have := polyF_ge_24 hb
        linarith
    | succ K =>
      -- Holding first (uses only smaller horizons).
      have hHold : ∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount (K + 1) .hold (0, b) ≤ polyF b - 1 := by
        intro b hb hbabs
        obtain ⟨w, hwlen, hrun, hwle, hlen23, -, -, -⟩ :=
          trialData_spec hb hbabs
        by_cases hK : K + 1 ≤ w.length
        · have hcrude := smallCount_le (K + 1) .hold (0, b)
          have h3 : ((K + 1 : ℕ) : ℝ) ≤ 23 := by
            exact_mod_cast (le_trans hK (by rw [hwlen]; exact hlen23))
          have hF := polyF_ge_24 hb
          linarith
        · push_neg at hK
          obtain ⟨K', hKK'⟩ := Nat.exists_eq_add_of_le hK.le
          have hwpos : 0 < w.length := by
            rw [hwlen]
            have := trialLen_ge_two hb
            omega
          have hK'lt : K' < K + 1 := by omega
          obtain ⟨ihG, ihStart, ihHold⟩ := ihK K' hK'lt
          have hdecomp : smallCount (K + 1) .hold (0, b)
              = phaseExpect smallReward
                  (fun ph s => smallCount K' ph s)
                  w.length .hold (0, b) := by
            rw [hKK']
            unfold smallCount
            exact phaseExpect_add smallReward (fun _ _ => 0)
              w.length K' .hold (0, b)
          have hsplit : ∀ (l : ℕ) (ph : EpochPhase)
                (s : ℕ × ℤ),
              phaseExpect smallReward
                  (fun ph s => smallCount K' ph s) l ph s
                ≤ l + phaseExpect (fun _ _ => 0)
                    (fun ph s => smallCount K' ph s) l ph s := by
            intro l
            induction l with
            | zero => intro ph s; simp [phaseExpect_zero]
            | succ l ihl =>
                intro ph s
                rw [phaseExpect_succ, phaseExpect_succ]
                have h0 := ihl (nextPhase ph (stepState s 0))
                  (stepState s 0)
                have h1 := ihl (nextPhase ph (stepState s 1))
                  (stepState s 1)
                have hr := smallReward_le_one ph s
                have hcast : ((l + 1 : ℕ) : ℝ) = l + 1 := by
                  push_cast; ring
                rw [hcast]
                simp only [zero_add]
                linarith
          have hcompat : Compat (phaseAfter w .hold (0, b))
              (0, trialNext b) := by
            have h := phaseAfter_compat (w := w) (ph := .hold)
              (s := (0, b)) (by unfold Compat; simp)
            rwa [hrun] at h
          have hph : phaseAfter w .hold (0, b) = .start
              ∨ phaseAfter w .hold (0, b) = .hold := by
            unfold Compat at hcompat
            cases hphase : phaseAfter w .hold (0, b) with
            | start => exact Or.inl rfl
            | hold => exact Or.inr rfl
            | exc =>
                exfalso
                rw [hphase] at hcompat
                simp at hcompat
          have hend : smallCount K' (phaseAfter w .hold (0, b))
              (0, trialNext b) ≤ polyF (trialNext b) := by
            by_cases hb' : trialNext b = 0
            · rw [hb', smallCount_zero_state, polyF_zero]
            · have hb'abs : (trialNext b).natAbs ≤ 2000000 :=
                le_trans (trialNext_natAbs_lt hb).le hbabs
              rcases hph with hph | hph <;> rw [hph]
              · exact ihStart (trialNext b) hb' hb'abs
              · have h := ihHold (trialNext b) hb' hb'abs
                linarith
          have hword := phaseExpect_word_le
            (t := fun ph s => smallCount K' ph s)
            (G := polyG) ihG w .hold (0, b)
            (by unfold Compat; simp) hwle
          rw [hrun] at hword
          have hlen23R : ((w.length : ℕ) : ℝ) ≤ 23 := by
            rw [hwlen]
            exact_mod_cast hlen23
          rw [hdecomp]
          calc phaseExpect smallReward
                (fun ph s => smallCount K' ph s)
                w.length .hold (0, b)
              ≤ w.length + phaseExpect (fun _ _ => 0)
                  (fun ph s => smallCount K' ph s)
                  w.length .hold (0, b) :=
                hsplit w.length .hold (0, b)
            _ ≤ 23 + ((1 - (1 / 2 : ℝ) ^ trialLen b) * polyG
                  + (1 / 2 : ℝ) ^ trialLen b
                    * polyF (trialNext b)) := by
                have hterm : phaseExpect (fun _ _ => 0)
                    (fun ph s => smallCount K' ph s)
                    w.length .hold (0, b)
                    ≤ (1 - (1 / 2 : ℝ) ^ trialLen b) * polyG
                      + (1 / 2 : ℝ) ^ trialLen b
                        * polyF (trialNext b) := by
                  rw [← hwlen]
                  refine le_trans hword ?_
                  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w.length := by
                    positivity
                  nlinarith [hend, hnn]
                linarith
            _ ≤ polyF b - 1 := by
                have hrec := polyF_recursion hb
                linarith
      have hStart : ∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2000000 →
          smallCount (K + 1) .start (0, b) ≤ polyF b := by
        intro b hb hbabs
        rw [smallCount_start_eq]
        have hr : smallReward .start (0, b) = 1 := by
          unfold smallReward
          rw [if_pos ⟨rfl, hb, hbabs⟩]
        rw [hr]
        have h := hHold b hb hbabs
        linarith
      have hGen : ∀ (ph : EpochPhase) (s : ℕ × ℤ),
          Compat ph s → smallCount (K + 1) ph s ≤ polyG := by
        intro ph s hcompat
        by_cases hsmall : ph = .start ∧ s.2 ≠ 0
            ∧ s.2.natAbs ≤ 2000000
        · obtain ⟨rfl, hs2, hsabs⟩ := hsmall
          have hs1 : s.1 = 0 := by
            unfold Compat at hcompat
            by_contra hne
            exact absurd (hcompat.mpr hne) (by decide)
          have hseq : s = (0, s.2) := by
            cases s with
            | mk a b => simp at hs1 ⊢; exact hs1
          rw [hseq]
          exact le_trans (hStart s.2 hs2 hsabs)
            (polyF_le_polyG hs2 hsabs)
        · have hr : smallReward ph s = 0 := by
            unfold smallReward
            rw [if_neg hsmall]
          obtain ⟨ihG, -, -⟩ := ihK K (by omega)
          unfold smallCount
          rw [phaseExpect_succ, hr, zero_add]
          have h0 := ihG (nextPhase ph (stepState s 0))
            (stepState s 0) (nextPhase_compat ph _)
          have h1 := ihG (nextPhase ph (stepState s 1))
            (stepState s 1) (nextPhase_compat ph _)
          unfold smallCount at h0 h1
          linarith
      exact ⟨hGen, hStart, hHold⟩

theorem smallCount_le_polyG (K : ℕ) (ph : EpochPhase)
    (s : ℕ × ℤ) (h : Compat ph s) :
    smallCount K ph s ≤ polyG :=
  (smallCount_poly_bounds K).1 ph s h

/-- Polynomial O3 headline: total expected epoch starts from
`(1, 2)` at node times `< K` is `≤ 301 * polyG + 240`,
uniform in `K`, with `polyG = 19200 * (2*10^6)^7`
(`log10 ≈ 48.4`) replacing the astronomical `epochG`
(`log10 ≈ 1.38 * 10^7`).  Sufficient, far from sharp
(actual count is `O(1)`-scale numerically). -/
theorem epoch_count_le_poly (K : ℕ) :
    smallCount K .exc (1, 2) + largeCount K .exc (1, 2)
      ≤ 301 * polyG + 240 := by
  have hsmall : smallCount K .exc (1, 2) ≤ polyG :=
    smallCount_le_polyG K .exc (1, 2) (by unfold Compat; simp)
  have hlarge := largeCount_le K
  have hsmallnn := smallCount_nonneg K .exc (1, 2)
  linarith

/-- Polynomial merger assembly constant:
`mergerCmPoly = 29 + 6029 * (301 * polyG + 241) + 4900`
(`log10 ≈ 54.7`), replacing the astronomical `mergerCm`
(`log10 ≈ 1.38 * 10^7`); sufficient, far from sharp.  The
bound `|Cstar| ≤ mergerCmPoly * 2^k / sqrt k` is nontrivial
only for `k > mergerCmPoly^2 ≈ 10^109`, still far below the
consumer threshold `2^500000`. -/
noncomputable def mergerCmPoly : ℝ :=
  29 + 6029 * (301 * polyG + 241) + 4900

theorem mergerCmPoly_pos : 0 < mergerCmPoly := by
  unfold mergerCmPoly
  have := polyG_pos
  linarith

/-- Polynomial O4 headline: expected merger duration from
`(1, 2)` is `≤ mergerCmPoly * sqrt K` for `K ≥ 1`. -/
theorem durExpect_one_two_le_poly {K : ℕ} (hK : 1 ≤ K) :
    durExpect K (1, 2) ≤ mergerCmPoly * Real.sqrt K := by
  rw [durExpect_eq_occ_add_term]
  have hocc := occStop_one_le K 2
  have hterm := (assembly_claims K).2 (1, 2) (by norm_num)
  have hcnt : epochCount K .exc (1, 2) ≤ 301 * polyG + 240 := by
    rw [epochCount_eq_add]
    exact epoch_count_le_poly K
  have hpot := potStop_one_two_le K
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt K := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hK
  have hC : assemblyCoeff K = 29 * Real.sqrt K + 6000 := rfl
  have hG := polyG_pos
  have hcntnn : (0 : ℝ) ≤ epochCount K .exc (1, 2) + 1 := by
    have := epochCount_nonneg K .exc (1, 2)
    linarith
  have hprod : assemblyCoeff K * (epochCount K .exc (1, 2) + 1)
      ≤ (29 * Real.sqrt K + 6000) * (301 * polyG + 241) := by
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hcnt]
  have hG1 : (1 : ℝ) ≤ 301 * polyG + 241 := by linarith [hG]
  have hsqrtG : Real.sqrt K ≤ Real.sqrt K * (301 * polyG + 241) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) hG1
  unfold mergerCmPoly
  nlinarith [hocc, hterm, hprod, hpot, hsqrt1, hG, hsqrtG,
    Real.sqrt_nonneg (K : ℝ),
    mul_le_mul_of_nonneg_left hsqrt1
      (show (0 : ℝ) ≤ 6029 * (301 * polyG + 241) by positivity)]

/-- Polynomial `hmerger` shape at the glue centre:
`|Cstar| ≤ mergerCmPoly * 2^k / sqrt k` for `k ≥ 256`
(stage 12 inclusion + polynomial O4 duration). -/
theorem card_Cstar_glue_le_poly {k : ℕ} (hk : 256 ≤ k) :
    ((InclusionAssembly.Cstar InclusionGlue.c k).card : ℝ)
      ≤ mergerCmPoly * 2 ^ k / Real.sqrt k := by
  have h := card_Cstar_glue_mul_le hk
  have hdur := durExpect_one_two_le_poly (K := k) (by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrtpos : (0 : ℝ) < Real.sqrt k :=
    Real.sqrt_pos.mpr hkpos
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [le_div_iff₀ hsqrtpos]
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt k = k :=
    Real.mul_self_sqrt hkpos.le
  nlinarith [h, hdur, h2k, hsqrtpos, mergerCmPoly_pos, hsq,
    mul_le_mul_of_nonneg_left hdur h2k.le]

end CollatzConjecture.MergerFinite

/-! ## Polynomial-constant consumer

`hmerger` discharged with the polynomial constant
`mergerCmPoly` (`log10 ≈ 54.7`) in place of the astronomical
`mergerCm` (`log10 ≈ 1.38 * 10^7`), via the strengthened
trial / chain unrolling of n-d35a207fe2 (exponent `7`
deviation recorded in the section header above).  The bound
is nontrivial only for `k > mergerCmPoly^2 ≈ 10^109`, still
far below `2^500000`; existential `hP` remains open and
Collatz-strength relative to the chain, server landing of
this cumulative file (after `ClockRegime`) is pending, and
neither callback is discharged: Collatz is not proved. -/

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- **`hmerger` discharged at the shared witnesses with the
polynomial constant** `mergerCmPoly`, threshold `256`
(hence at the consumer's `2^500000`), from
`card_Cstar_glue_le_poly` via the `rfl` identifications of
the final-glue section.  Exactly the `hmerger` hypothesis
shape of `open_steps_of_merger_P_exists`. -/
theorem hmerger_witness_poly :
    ∀ k ≥ 2 ^ 500000,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ CollatzConjecture.MergerFinite.mergerCmPoly
          * (2 : ℝ) ^ k / Real.sqrt k := by
  intro k hk
  have hk256 : 256 ≤ k :=
    le_trans (by
      calc (256 : ℕ) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ 500000 :=
          Nat.pow_le_pow_right (by norm_num) (by norm_num)) hk
  have h := CollatzConjecture.MergerFinite.card_Cstar_glue_le_poly
    hk256
  rw [Cstar_eq_inclusion, glue_c_eq_inclusion]
  exact h

/-- **Minimal-chain consumer, polynomial merger constant**:
both open steps from existential `hP` alone, at the shared
witnesses, with `hmerger` discharged at `mergerCmPoly`.
Conditional: existential `hP` is open and Collatz-strength
relative to the chain; neither callback is discharged and
Collatz is not proved. -/
theorem open_steps_of_P_exists_poly {Cp : ℝ}
    (hP : ∀ k ≥ 2 ^ 500000, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_merger_P_exists hmerger_witness_poly hP

end MinimalChainMerged

#print axioms CollatzConjecture.MergerFinite.trialData_spec
#print axioms CollatzConjecture.MergerFinite.smallCount_le_polyG
#print axioms CollatzConjecture.MergerFinite.epoch_count_le_poly
#print axioms CollatzConjecture.MergerFinite.card_Cstar_glue_le_poly
#print axioms MinimalChainMerged.hmerger_witness_poly
#print axioms MinimalChainMerged.open_steps_of_P_exists_poly


/-! ## Generalized consumer: existential `hP(beta)` for `beta > 1/6`

Following the deep audit n-6e092c0808: the existential open upper
estimate in the form

  `sum <= Cp * 2^k * log k / k^beta`

closes the minimal-chain consumer for every `beta > 1/6`, not only
the `beta = 1/2` form (`Cp * (2^k / sqrt k) * log k`) used above.
The arithmetic is the part-4/5 arithmetic with the exponent kept
symbolic: violation rows are long (`mOf >= M k / 256`,
`M k >= k^(1/3) / 2`), so the `hP` term contributes orient density
`O(log k / k^(beta + 1/3))` and the merger term
`O(log k / k^(5/6))`; absorbing `log k` into any positive power
slack gives `O(2^k / k^(1/2 + delta))` for every
`0 < delta < min (beta - 1/6) (1/3)`, and the landed HartRoute
accepts any `delta > 0`.  The current `beta = 1/2` hypothesis is
therefore overstrong by `k^(1/3)` as a consumer input.  This is a
weakening of the estimate, not of the logic: existential `hP(beta)`
remains open and Collatz-strength relative to the chain
(n-590b72b66a), and neither callback is discharged.

Adversarial calibration (verify.py; paper countermodel in
n-6e092c0808, not formalized here): `beta = 1/6` does not close
this consumer -- the abstract countermodel saturating merger with
violation density exactly `k^(-1/2)` satisfies `hP(1/6)` inside
the log allowance but gives no `delta > 0`.  No converse is
claimed in Lean: nothing here proves `hP(beta)`, and the
`beta <= 1/6` obstruction is the audit's abstract countermodel,
not a Lean theorem.  The `delta` cap `1/3` is the merger term's
slack (`5/6 - 1/2`); for `beta >= 1/2` the merger term, not `hP`,
is the binding one.  `max Cp 0` / `max Cm 0` are load-bearing for
signs exactly as in part 5: `Cp` may be negative (the `hP` sum
can be), and a constant stated without the max could be negative.
The log-absorption constant `eps⁻¹` is not sharp (sharp is
`1 / (e * eps)`); it blows up as `beta -> 1/6`, as it must.
Credits: anton, matthewhart, mali/Pandoro343 (HartRoute),
ryansandford workers (minimal chain, final glue n-c296534dce,
polynomial constant n-7a0347ca89, hP routes n-6e092c0808). -/

namespace CollatzConjecture.MinimalChainAssembly

open CollatzConjecture.AffineCriterion

/-- General log absorption: `log k <= eps⁻¹ * k^eps` for
`eps > 0`, `k >= 1`, via `log y <= y - 1` at `y = k^eps`.
Constant `eps⁻¹` is not sharp (sharp `1 / (e * eps)`). -/
theorem log_le_inv_mul_rpow {k : ℕ} (hk : 1 ≤ k) {eps : ℝ}
    (heps : 0 < eps) :
    Real.log k ≤ eps⁻¹ * (k : ℝ) ^ eps := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hy : (0 : ℝ) < (k : ℝ) ^ eps := Real.rpow_pos_of_pos hk0 _
  have h1 : Real.log ((k : ℝ) ^ eps) ≤ (k : ℝ) ^ eps - 1 :=
    Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hk0] at h1
  have h2 : eps * Real.log k ≤ (k : ℝ) ^ eps := by linarith
  calc Real.log k = eps⁻¹ * (eps * Real.log k) := by
        field_simp
    _ ≤ eps⁻¹ * (k : ℝ) ^ eps :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Arithmetic assembly at general `beta`: from
`rows_lower_bound`, merger and `hP(beta)`,
`28 * sum mOf <= max Cp 0 * 2^k * log k / k^beta
  + 3463 * Cm * (2^k / sqrt k) * log k`.
The merger term is unchanged from `sum_mOf_le_of_bounds`
(`2400 / log 2 <= 3463`, rounding up); only the `hP` term's
exponent is generalized.  `max Cp 0` is load-bearing: `Cp` can
be negative. -/
theorem sum_mOf_le_of_bounds_beta {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cp beta : ℝ}
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ))
      ≤ max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
        + 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : 0 < (2 : ℝ) ^ k / Real.sqrt k := by
    apply div_pos (by positivity)
    exact Real.sqrt_pos.mpr (by positivity)
  have hlognn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkR
  have hGle : ((Gstar c M k).card : ℝ) ≤ Cm * ((2 : ℝ) ^ k / Real.sqrt k) := by
    have h1 : ((Gstar c M k).card : ℝ) ≤ ((Cstar c k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Gstar_subset_Cstar c M k)
    have h2 : Cm * (2 : ℝ) ^ k / Real.sqrt k
        = Cm * ((2 : ℝ) ^ k / Real.sqrt k) := by ring
    linarith [h1, hmerger, h2.ge, h2.le]
  have hCm : 0 ≤ Cm := by
    by_contra h
    push Not at h
    have : Cm * ((2 : ℝ) ^ k / Real.sqrt k) < 0 :=
      mul_neg_of_neg_of_pos h hQ
    have hcard : (0 : ℝ) ≤ ((Gstar c M k).card : ℝ) := by positivity
    linarith
  have hlogb : Real.logb 2 (k : ℝ) = Real.log k / Real.log 2 :=
    Real.log_div_log.symm
  have hlog2 : (0.6931 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hcoef : 2400 * Real.logb 2 (k : ℝ) ≤ 3463 * Real.log k := by
    rw [hlogb, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < Real.log 2)]
    have h1 : (2400 : ℝ) ≤ 3463 * Real.log 2 := by
      have : 3463 * (0.6931 : ℝ) ≤ 3463 * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      norm_num at this ⊢
      linarith
    calc 2400 * Real.log k ≤ (3463 * Real.log 2) * Real.log k :=
          mul_le_mul_of_nonneg_right h1 hlognn
      _ = 3463 * Real.log k * Real.log 2 := by ring
  have hrows := rows_lower_bound hk hrow
  have hterm : 2400 * ((Gstar c M k).card : ℝ) * Real.logb 2 k
      ≤ 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
    have hlogbnn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) hkR
    calc 2400 * ((Gstar c M k).card : ℝ) * Real.logb 2 k
        = ((Gstar c M k).card : ℝ) * (2400 * Real.logb 2 k) := by ring
      _ ≤ (Cm * ((2 : ℝ) ^ k / Real.sqrt k)) * (3463 * Real.log k) := by
          apply mul_le_mul hGle hcoef (by positivity)
            (mul_nonneg hCm hQ.le)
      _ = 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by ring
  have hP' : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta := by
    refine le_trans hP ?_
    have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta := by
      apply div_nonneg _ (Real.rpow_nonneg hk0.le _)
      exact mul_nonneg (by positivity) hlognn
    have heq : ∀ C : ℝ, C * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
        = C * ((2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) := by
      intro C; ring
    rw [heq Cp, heq (max Cp 0)]
    exact mul_le_mul_of_nonneg_right (le_max_left Cp 0) hfac
  calc 28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ))
      ≤ (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
          (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        + 2400 * (Gstar c M k).card * Real.logb 2 k := hrows
    _ ≤ max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
        + 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
        have hcast : (2400 : ℝ) * (Gstar c M k).card * Real.logb 2 k
            = 2400 * ((Gstar c M k).card : ℝ) * Real.logb 2 k := by
          ring
        linarith [hP', hterm, hcast.ge, hcast.le]

/-- Key absorption at general exponent: for `A >= 0` and
`delta < beta - 1/6`,
`A * 2^k * log k / k^beta
  <= (2 * A * (beta - 1/6 - delta)⁻¹) * M * (2^k / k^(1/2+delta))`,
using `log k <= eps⁻¹ k^eps` at `eps = beta - 1/6 - delta > 0`
and `k^(1/3) <= 2 * M` (from `k <= 8 * M^3`, direction checked
in part 5).  The slack `eps > 0` is exactly where
`beta > 1/6 + delta` is consumed; at `eps = 0` the log survives
and no such bound holds (audit countermodel, paper). -/
theorem term_beta_le {k M : ℕ} (hk : 1 ≤ k) (hMk : k ≤ 8 * M ^ 3)
    {A beta delta : ℝ} (hA : 0 ≤ A)
    (hdelta : delta < beta - 1 / 6) :
    A * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
      ≤ (2 * A * (beta - 1 / 6 - delta)⁻¹) * M
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set eps : ℝ := beta - 1 / 6 - delta with heps
  have hepspos : 0 < eps := by rw [heps]; linarith
  have hlog := log_le_inv_mul_rpow hk hepspos
  have hthird : (k : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * M :=
    rpow_third_le hk hMk
  have htargetnn : (0 : ℝ)
      ≤ (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta) := by
    apply div_nonneg (by positivity)
    exact Real.rpow_nonneg hk0.le _
  -- exponent identities
  have hbeta : beta = eps + (1 / 6 + delta) := by rw [heps]; ring
  have hpow_beta : (k : ℝ) ^ beta
      = (k : ℝ) ^ eps * (k : ℝ) ^ (1 / 6 + delta) := by
    rw [hbeta, Real.rpow_add hk0]
  have hpow_half : (k : ℝ) ^ ((1 : ℝ) / 2 + delta)
      = (k : ℝ) ^ (1 / 6 + delta) * (k : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  have hstep1 : A * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
      ≤ (A * eps⁻¹) * ((2 : ℝ) ^ k / (k : ℝ) ^ (1 / 6 + delta)) := by
    rw [hpow_beta]
    have hfac : (0 : ℝ)
        ≤ A * (2 : ℝ) ^ k / ((k : ℝ) ^ eps * (k : ℝ) ^ (1 / 6 + delta)) := by
      apply div_nonneg _ (mul_nonneg (Real.rpow_nonneg hk0.le _)
        (Real.rpow_nonneg hk0.le _))
      exact mul_nonneg hA (by positivity)
    calc A * (2 : ℝ) ^ k * Real.log k
          / ((k : ℝ) ^ eps * (k : ℝ) ^ (1 / 6 + delta))
        = (A * (2 : ℝ) ^ k
            / ((k : ℝ) ^ eps * (k : ℝ) ^ (1 / 6 + delta)))
          * Real.log k := by ring
      _ ≤ (A * (2 : ℝ) ^ k
            / ((k : ℝ) ^ eps * (k : ℝ) ^ (1 / 6 + delta)))
          * (eps⁻¹ * (k : ℝ) ^ eps) :=
          mul_le_mul_of_nonneg_left hlog hfac
      _ = (A * eps⁻¹) * ((2 : ℝ) ^ k / (k : ℝ) ^ (1 / 6 + delta)) := by
          field_simp
  have hstep2 : (A * eps⁻¹) * ((2 : ℝ) ^ k / (k : ℝ) ^ (1 / 6 + delta))
      ≤ (2 * A * eps⁻¹) * M
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
    have heq : (2 : ℝ) ^ k / (k : ℝ) ^ (1 / 6 + delta)
        = ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta))
          * (k : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [hpow_half]
      field_simp
    rw [heq]
    have hcoef : (0 : ℝ) ≤ A * eps⁻¹ := by positivity
    calc (A * eps⁻¹)
          * (((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta))
            * (k : ℝ) ^ ((1 : ℝ) / 3))
        = ((A * eps⁻¹)
            * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)))
          * (k : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ ≤ ((A * eps⁻¹)
            * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)))
          * (2 * M) :=
          mul_le_mul_of_nonneg_left hthird
            (mul_nonneg hcoef htargetnn)
      _ = (2 * A * eps⁻¹) * M
            * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
          ring
  exact le_trans hstep1 hstep2

/-- Violation card in consumer form at general `beta`: for
`delta < beta - 1/6` and `delta < 1/3` (the merger term's slack),
`violInGstar.card <= Cviol * 2^k / k^(1/2+delta)` with `Cviol`
explicit.  `256 <= M k` is load-bearing as in part 5
(`M / 256 = 0` below it). -/
theorem violInGstar_consumer_beta {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hM256 : 256 ≤ M k) (hMk : k ≤ 8 * (M k) ^ 3)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cp beta delta : ℝ}
    (hdelta_beta : delta < beta - 1 / 6)
    (hdelta_merger : delta < 1 / 3)
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    ((violInGstar c M k).card : ℝ)
      ≤ (512 / 28)
        * (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹
          + 2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := sum_mOf_le_of_bounds_beta hk hrow hmerger hP
  have hcard := violInGstar_card_mul_le_sum_mOf hrow
  have hfloor : (M k : ℝ) / 512 ≤ ((M k / 256 : ℕ) : ℝ) := by
    have hnat : M k ≤ 512 * (M k / 256) := by
      have h1 := Nat.div_add_mod (M k) 256
      have h2 := Nat.mod_lt (M k) (show 0 < 256 by norm_num)
      omega
    have hcast : (M k : ℝ) ≤ 512 * ((M k / 256 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- merger term in `term_beta_le` shape at exponent `1/2`
  have hmerger_term : 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k)
        * Real.log k
      ≤ (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹) * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
    have hshape : 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k
        ≤ (3463 * max Cm 0) * (2 : ℝ) ^ k * Real.log k
          / (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsqrt : Real.sqrt (k : ℝ) = (k : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.sqrt_eq_rpow k
      have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ k * Real.log k
          / (k : ℝ) ^ ((1 : ℝ) / 2) := by
        apply div_nonneg _ (Real.rpow_nonneg hk0.le _)
        exact mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast hk))
      have heq : ∀ C : ℝ, C * (2 : ℝ) ^ k * Real.log k
            / (k : ℝ) ^ ((1 : ℝ) / 2)
          = C * ((2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
        intro C; ring
      calc 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k
          = (3463 * Cm) * ((2 : ℝ) ^ k * Real.log k
              / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [hsqrt]; ring
        _ ≤ (3463 * max Cm 0) * ((2 : ℝ) ^ k * Real.log k
              / (k : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [le_max_left Cm 0]) hfac
        _ = (3463 * max Cm 0) * (2 : ℝ) ^ k * Real.log k
              / (k : ℝ) ^ ((1 : ℝ) / 2) := (heq _).symm
    refine le_trans hshape ?_
    have h := term_beta_le hk hMk
      (A := 3463 * max Cm 0) (beta := (1 : ℝ) / 2) (delta := delta)
      (by positivity) (by linarith)
    have heps : (1 : ℝ) / 2 - 1 / 6 - delta = 1 / 3 - delta := by ring
    rwa [heps] at h
  have hP_term : max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
      ≤ (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹) * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) :=
    term_beta_le hk hMk (by positivity) hdelta_beta
  have hstep : 28 * ((violInGstar c M k).card : ℝ) * ((M k : ℝ) / 512)
      ≤ ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
          + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
        * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
    calc 28 * ((violInGstar c M k).card : ℝ) * ((M k : ℝ) / 512)
        ≤ 28 * (((violInGstar c M k).card : ℝ)
            * ((M k / 256 : ℕ) : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_left hfloor
            (show (0 : ℝ) ≤ 28 * ((violInGstar c M k).card : ℝ) by
              positivity)]
      _ ≤ 28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ)) := by
          nlinarith [hcard]
      _ ≤ max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
          + 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := hsum
      _ ≤ ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
            + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
          * (M k)
          * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
          have h := add_le_add hP_term hmerger_term
          have heq : ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹) * (M k)
                * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)))
              + ((2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹) * (M k)
                * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)))
              = ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
                  + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
                * (M k)
                * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
            ring
          linarith [h, heq.ge, heq.le]
  have hMpos : (0 : ℝ) < M k := by exact_mod_cast (by omega : 0 < M k)
  have hfactor : (0 : ℝ) < 28 * ((M k : ℝ) / 512) := by positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  calc (28 * ((M k : ℝ) / 512)) * ((violInGstar c M k).card : ℝ)
      = 28 * ((violInGstar c M k).card : ℝ) * ((M k : ℝ) / 512) := by
        ring
    _ ≤ ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
          + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
        * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := hstep
    _ = (28 * ((M k : ℝ) / 512))
          * ((512 / 28)
            * (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹
              + 2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹)
            * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta))) := by
        field_simp

/-- Clock/restart term absorption at general `delta <= 1/2`:
`C * 2^k / k <= |C| * 2^k / k^(1/2+delta)`.  No sign hypothesis
on `C`. -/
theorem term_absorb_beta {k : ℕ} (hk : 1 ≤ k) (C : ℝ)
    {delta : ℝ} (hdelta : delta ≤ 1 / 2) :
    C * (2 : ℝ) ^ k / k
      ≤ |C| * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k : ℝ) ^ ((1 : ℝ) / 2 + delta) ≤ k := by
    have h := Real.rpow_le_rpow_of_exponent_le hkR
      (show (1 : ℝ) / 2 + delta ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hdiv : (2 : ℝ) ^ k / k
      ≤ (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta) :=
    div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hk0 _) hle
  calc C * (2 : ℝ) ^ k / k = C * ((2 : ℝ) ^ k / k) := by ring
    _ ≤ |C| * ((2 : ℝ) ^ k / k) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) :=
        mul_le_mul_of_nonneg_left hdiv (abs_nonneg C)

/-- Headline consumer arithmetic at general `beta`, pointwise:
replica orientCount bounded by `C' * 2^k / k^(1/2+delta)` from
merger/clock/restart/`hP(beta)` plus explicit row data, for
`delta < beta - 1/6` and `delta < 1/3`. -/
theorem orientCount_consumer_beta {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hM256 : 256 ≤ M k) (hMk : k ≤ 8 * (M k) ^ 3)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cclock Cr Cp beta delta : ℝ}
    (hdelta_beta : delta < beta - 1 / 6)
    (hdelta_merger : delta < 1 / 3)
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ((clockFail c k).card : ℝ)
      ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ((Cstar c k \ Gstar c M k).card : ℝ)
      ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    (orientCount reachesOneBoolA formXA form3x2A true false (2 ^ k) : ℝ)
      ≤ (|Cclock| + |Cr|
          + (512 / 28)
            * (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹
              + 2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
  have hdecomp := violations_card_le_decomposition_real c M k
  rw [orientCount_eq_violations]
  have hviol := violInGstar_consumer_beta hk hM256 hMk hrow
    hdelta_beta hdelta_merger hmerger hP
  have hclock' := le_trans hclock
    (term_absorb_beta (delta := delta) hk Cclock (by linarith))
  have hrestart' := le_trans hrestart
    (term_absorb_beta (delta := delta) hk Cr (by linarith))
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta) := by
    apply div_nonneg (by positivity)
    exact Real.rpow_nonneg (by positivity) _
  nlinarith [hdecomp, hviol, hclock', hrestart',
    mul_nonneg (abs_nonneg Cclock) hnn,
    mul_nonneg (abs_nonneg Cr) hnn]

/-- Eventual consumer bound from existential `hP(beta)`,
`beta > 1/6`: some `delta > 0` and constant `C` with
`orientCount <= C * 2^k / k^(1/2+delta)` eventually.  The
`delta` chosen is `min (beta - 1/6) (1/3) / 2`; any smaller
positive `delta` also works with a larger constant.  This is
exactly the HartRoute hypothesis shape. -/
theorem orientCount_consumer_eventual_of_exists_hP_beta
    {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp beta : ℝ} {k0 : ℕ}
    (hbeta : 1 / 6 < beta)
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ k0, ∃ rOf mOf, RowData c M k rOf mOf ∧
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    ∃ delta C : ℝ, 0 < delta ∧ ∀ k ≥ max k0 1,
      (orientCount reachesOneBoolA formXA form3x2A true false
          (2 ^ k) : ℝ)
        ≤ C * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
  set delta : ℝ := min (beta - 1 / 6) (1 / 3) / 2 with hdelta_def
  have hmin_pos : 0 < min (beta - 1 / 6) (1 / 3) :=
    lt_min (by linarith) (by norm_num)
  have hdelta_pos : 0 < delta := by rw [hdelta_def]; linarith
  have hdelta_beta : delta < beta - 1 / 6 := by
    have h1 : min (beta - 1 / 6) (1 / 3) ≤ beta - 1 / 6 :=
      min_le_left _ _
    rw [hdelta_def]; linarith
  have hdelta_merger : delta < 1 / 3 := by
    have h1 : min (beta - 1 / 6) (1 / 3) ≤ 1 / 3 := min_le_right _ _
    rw [hdelta_def]; linarith
  refine ⟨delta,
    |Cclock| + |Cr|
      + (512 / 28)
        * (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹
          + 2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹),
    hdelta_pos, ?_⟩
  intro k hk
  have hk0 : k ≥ k0 := le_trans (le_max_left k0 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  obtain ⟨rOf, mOf, hrow, hbound⟩ := hP k hk0
  exact orientCount_consumer_beta hk1 (hM k hk0).1 (hM k hk0).2 hrow
    hdelta_beta hdelta_merger (hmerger k hk0) (hclock k hk0)
    (hrestart k hk0) hbound

/-- Both open steps from existential `hP(beta)`, `beta > 1/6`
(generalizing `open_steps_of_minimal_chain_exists_hP`, the
`beta = 1/2` case), via landed HartRoute at the `delta > 0`
supplied by the eventual consumer bound.  Conditional:
`hP(beta)` is the open input; nothing here proves it. -/
theorem open_steps_of_minimal_chain_exists_hP_beta {c M : ℕ → ℕ}
    {Cm Cclock Cr Cp beta : ℝ} {k0 : ℕ}
    (hbeta : 1 / 6 < beta)
    (hM : ∀ k ≥ k0, 256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
    (hmerger : ∀ k ≥ k0,
      ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hclock : ∀ k ≥ k0,
      ((clockFail c k).card : ℝ) ≤ Cclock * (2 : ℝ) ^ k / k)
    (hrestart : ∀ k ≥ k0,
      ((Cstar c k \ Gstar c M k).card : ℝ) ≤ Cr * (2 : ℝ) ^ k / k)
    (hP : ∀ k ≥ k0, ∃ rOf mOf, RowData c M k rOf mOf ∧
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  obtain ⟨delta, C, hdelta, hbound⟩ :=
    orientCount_consumer_eventual_of_exists_hP_beta hbeta hM hmerger
      hclock hrestart hP
  refine CollatzConjecture.AffineCriterion.HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond
    delta hdelta C (max k0 1) ?_
  intro k hk
  rw [← orientCount_replica_eq_landed k, mul_div_assoc]
  exact hbound k hk

end CollatzConjecture.MinimalChainAssembly

/-! ## Generalized consumer at the shared witnesses

With merger (polynomial constant), restart, clock, and witnesses
discharged inside, both open steps follow from existential
`hP(beta)` alone for any `beta > 1/6` -- the weakest form of the
open estimate this consumer accepts (audit n-6e092c0808;
`beta = 1/6` sharpness is the audit's abstract countermodel,
paper only).  Existential `hP(beta)` remains open and
Collatz-strength relative to the chain; neither callback is
discharged and Collatz is not proved. -/

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- **Minimal-chain consumer, generalized exponent**: both open
steps from existential `hP(beta)` alone, any `beta > 1/6`, at
the shared witnesses, merger discharged at `mergerCmPoly`.
Generalizes `open_steps_of_P_exists_poly` (`beta = 1/2`).
Conditional: existential `hP(beta)` is open. -/
theorem open_steps_of_P_exists_beta {Cp beta : ℝ}
    (hbeta : 1 / 6 < beta)
    (hP : ∀ k ≥ 2 ^ 500000, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_minimal_chain_exists_hP_beta hbeta
    (fun k hk => (MinimalChainGlue.witnesses_eventually k hk).1)
    hmerger_witness_poly hclock_witness hrestart_witness hP

/-- Eventual existential `hP(beta)` alone suffices, any
`beta > 1/6`: some threshold `K₁` (unrelated to `2^500000`). -/
theorem open_steps_of_P_eventual_beta {Cp beta : ℝ}
    (hbeta : 1 / 6 < beta)
    (hP : ∃ K₁, ∀ k ≥ K₁, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  obtain ⟨K₁, hP⟩ := hP
  exact open_steps_of_minimal_chain_exists_hP_beta hbeta
    (k0 := max K₁ (2 ^ 500000))
    (fun k hk => (MinimalChainGlue.witnesses_eventually k
      (le_trans (le_max_right K₁ (2 ^ 500000)) hk)).1)
    (fun k hk => hmerger_witness_poly k
      (le_trans (le_max_right K₁ (2 ^ 500000)) hk))
    (fun k hk => hclock_witness k
      (le_trans (le_max_right K₁ (2 ^ 500000)) hk))
    (fun k hk => hrestart_witness k
      (le_trans (le_max_right K₁ (2 ^ 500000)) hk))
    (fun k hk => hP k (le_trans (le_max_left K₁ (2 ^ 500000)) hk))

end MinimalChainMerged

#print axioms CollatzConjecture.MinimalChainAssembly.log_le_inv_mul_rpow
#print axioms CollatzConjecture.MinimalChainAssembly.term_beta_le
#print axioms CollatzConjecture.MinimalChainAssembly.violInGstar_consumer_beta
#print axioms CollatzConjecture.MinimalChainAssembly.orientCount_consumer_eventual_of_exists_hP_beta
#print axioms MinimalChainMerged.open_steps_of_P_exists_beta
#print axioms MinimalChainMerged.open_steps_of_P_eventual_beta

/-! ## Clock threshold section (n-27f9503db5, reproduced)

`ClockRegimeThresh` body reproduced verbatim below (imports
already present above: `ClockRegime` and
`Mathlib.Analysis.Complex.ExponentialBounds`), so this cumulative
file supersedes the separate `ClockRegimeThresh` landing as well
as `MinimalChainBeta`: do not land both. -/

namespace ClockRegimeThresh

open ClockHclock

/-- `4m^2 ≤ 2^(m/4)` for `m ≥ 1000` (four-step induction, as
`ClockRegime.sq_le_two_pow_div_four` with the factor 4 the
`L = m/2` stage inequality `16L^2 ≤ U` needs). -/
lemma four_mul_sq_le_two_pow_div_four {m : ℕ} (hm : 1000 ≤ m) :
    4 * m ^ 2 ≤ 2 ^ (m / 4) := by
  refine ClockRegime.four_step_induction
    (P := fun m => 4 * m ^ 2 ≤ 2 ^ (m / 4))
    (M := 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ m hm
  intro m hm ih
  have hdiv : (m + 4) / 4 = m / 4 + 1 := by omega
  rw [hdiv, pow_succ]
  have hsq : 4 * (m + 4) ^ 2 ≤ 2 * (4 * m ^ 2) := by nlinarith [hm]
  calc 4 * (m + 4) ^ 2 ≤ 2 * (4 * m ^ 2) := hsq
    _ ≤ 2 * 2 ^ (m / 4) := Nat.mul_le_mul_left 2 ih
    _ = 2 ^ (m / 4) * 2 := by ring

set_option maxHeartbeats 800000 in
/-- Eventual regime existence modulo centre approximation.
`L = log2 k / 2`, `T = 4 log2 k + 1`, `Cclock = 1`,
threshold `k ≥ 2^54000` (audit n-5719500fed). -/
theorem regime_exists_54000 {c : ℕ → ℕ}
    (hcentrec : ∀ (k : ℕ), k ≥ 2 ^ 54000 →
      |((k : ℝ) - ((Uk k : ℕ) : ℝ)) / (1 - Real.logb 2 3 / 2)
          - ((c k : ℕ) : ℝ)| ≤ 1) :
    ∀ (k : ℕ), k ≥ 2 ^ 54000 → ∃ L T : ℕ,
      1 ≤ k ∧ 4 ≤ Uk k ∧ Uk k ≤ k + 1
      ∧ (∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
          ClockAssembly.stageAt (Uk k) j T = Uk k)
      ∧ (∀ j, j = k + 1 ∨ j = k + 2 ∨ j = k + 3 →
          ∀ t < T, 393 ≤ ClockAssembly.stageAt (Uk k) j t
            ∧ 16 * L ^ 2 ≤ ClockAssembly.stageAt (Uk k) j t)
      ∧ (T : ℝ) * (k + 3) ≤ 3 * (2 : ℝ) ^ (Uk k - 2)
      ∧ (T : ℝ) * Uk k + 5 * (k + 3) + 4 * T ≤ 6 * k
      ∧ 6 * k < 2 ^ (Uk k - 1)
      ∧ (317 * ((L / 40) * (T * Real.sqrt (Uk k)
            + 20 * Real.sqrt (k + 3))) + 2000) / 83
          + 2 / (1 - Real.logb 2 3 / 2)
          + |((k : ℝ) - Uk k) / (1 - Real.logb 2 3 / 2) - c k|
          ≤ radk k
      ∧ 3 * T * (320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
            * Real.exp (-(L : ℝ) ^ 2 / 3200))
          ≤ 1 * (2 : ℝ) ^ k / k := by
  intro k hk
  set m := Nat.log2 k with hm
  set U := Uk k with hU
  have hkpos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) hk
  have hm54 : 54000 ≤ m := by
    rw [hm, Nat.le_log2 (by omega : k ≠ 0)]
    exact hk
  have hc1 := hcentrec k hk
  rw [← hU] at hc1
  clear hk hcentrec
  have h2m : 2 ^ m ≤ k := by
    rw [hm, Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hklt : k < 2 ^ (m + 1) := by
    rw [hm, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hm2U : m ^ 2 ≤ U :=
    le_trans (ClockRegime.sq_le_two_pow_div_four (by omega))
      (ClockRegime.two_pow_log2_div_four_le_Uk hkpos)
  have hmU : m ≤ U := le_trans (by nlinarith [hm54] : m ≤ m ^ 2) hm2U
  have hU54 : 54000 ≤ U := le_trans hm54 hmU
  have hU4pow : U ^ 4 ≤ k := ClockRegime.Uk_pow_four_le k
  have h2L : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hmL : m ≤ 2 * (m / 2) + 1 := by
    have h1 := Nat.div_add_mod m 2
    have h2 := Nat.mod_lt m (by norm_num : 0 < 2)
    omega
  have h4m2U : 4 * m ^ 2 ≤ U :=
    le_trans (four_mul_sq_le_two_pow_div_four (by omega))
      (ClockRegime.two_pow_log2_div_four_le_Uk hkpos)
  have hUk0 : U ≤ k + 1 :=
    le_trans (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self k))
      (by omega)
  have hm2ge : 54000 * m ≤ m ^ 2 := by
    calc 54000 * m = m * 54000 := by ring
      _ ≤ m * m := Nat.mul_le_mul_left m hm54
      _ = m ^ 2 := by ring
  have hUbig : 2 * m + 7 ≤ U := by omega
  refine ⟨m / 2, 4 * m + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- Uk k ≤ k + 1
    have h1 : U ≤ Nat.sqrt k := Nat.sqrt_le_self _
    have h2 : Nat.sqrt k ≤ k := Nat.sqrt_le_self _
    omega
  · -- hfinal
    intro j hj
    have hjle : j ≤ k + 3 := by rcases hj with h | h | h <;> omega
    have hUj : U ≤ j := by rcases hj with h | h | h <;> omega
    have hstage_le : ClockAssembly.stageAt U j (4 * m) ≤ U + 5 := by
      have hsharp := ClockHclock.stageAt_le_sharp hUj (4 * m)
      have hexcess : (4 / 5 : ℝ) ^ (4 * m) * ((j : ℝ) - U) ≤ 1 := by
        have hjU : (j : ℝ) - U ≤ 2 ^ (m + 2) := by
          have h1 : (k : ℝ) + 3 ≤ 2 ^ (m + 2) := by
            have hk' : (k : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hklt
            have h2 : (2 : ℝ) ^ (m + 1) + 3 ≤ 2 ^ (m + 2) := by
              have h3 : (3 : ℝ) ≤ 2 ^ (m + 1) := by
                calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ (m + 1) :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
              calc (2 : ℝ) ^ (m + 1) + 3
                  ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by linarith
                _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
            linarith
          have hj' : (j : ℝ) ≤ k + 3 := by exact_mod_cast hjle
          have hU0 : (0 : ℝ) ≤ U := by positivity
          linarith
        have hpow : (4 / 5 : ℝ) ^ (4 * m) = (256 / 625) ^ m := by
          rw [pow_mul]
          norm_num
        calc (4 / 5 : ℝ) ^ (4 * m) * ((j : ℝ) - U)
            ≤ (256 / 625) ^ m * 2 ^ (m + 2) := by
              rw [hpow]
              apply mul_le_mul_of_nonneg_left hjU (by positivity)
          _ = 4 * (512 / 625) ^ m := by
              rw [pow_add]
              have : (256 / 625 : ℝ) ^ m * 2 ^ m = (512 / 625) ^ m := by
                rw [← mul_pow]; norm_num
              nlinarith [this]
          _ ≤ 4 * (512 / 625) ^ 7 := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact pow_le_pow_of_le_one (by norm_num)
                (by norm_num) (by omega)
          _ ≤ 1 := by norm_num
      have hreal : (ClockAssembly.stageAt U j (4 * m) : ℝ)
          ≤ U + 5 := by linarith [hsharp, hexcess]
      exact_mod_cast hreal
    have hsucc : ClockAssembly.stageAt U j (4 * m + 1)
        = ClockDescent.nextStage U
            (ClockAssembly.stageAt U j (4 * m)) :=
      ClockAssembly.stageAt_succ U j (4 * m)
    rw [hsucc]
    simp only [MinimalChainThreshEq.nextStage_eq]
    apply max_eq_left
    apply Nat.div_le_of_le_mul
    omega
  · -- hstage
    intro j hj t _
    have hUj : U ≤ j := by rcases hj with h | h | h <;> omega
    have hge : U ≤ ClockAssembly.stageAt U j t :=
      ClockEntrance.le_stageAt hUj t
    constructor
    · omega
    · calc 16 * (m / 2) ^ 2 = 4 * (2 * (m / 2)) ^ 2 := by ring
        _ ≤ 4 * m ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2L 2)
        _ ≤ U := h4m2U
        _ ≤ ClockAssembly.stageAt U j t := hge
  · -- hpT, via Nat version
    have hnat : (4 * m + 1) * (k + 3) ≤ 3 * 2 ^ (U - 2) := by
      have hT : 4 * m + 1 ≤ 5 * m := by omega
      have hk3 : k + 3 ≤ 2 ^ (m + 2) := by
        have h1 : 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 2) := by
          have h3 : 3 ≤ 2 ^ (m + 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right
              (by norm_num) (by omega : 2 ≤ m + 1))
          calc 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
            _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
        omega
      have hprod : (4 * m + 1) * (k + 3) ≤ 20 * m * 2 ^ m := by
        calc (4 * m + 1) * (k + 3) ≤ (5 * m) * 2 ^ (m + 2) :=
              Nat.mul_le_mul hT hk3
          _ = 20 * m * 2 ^ m := by rw [pow_add]; ring
      refine le_trans hprod ?_
      have hexp : U - 2 = m + (U - 2 - m) := by omega
      rw [hexp, pow_add]
      have hd : m + 5 ≤ U - 2 - m := by omega
      have h20 : 20 * m ≤ 3 * 2 ^ (U - 2 - m) := by
        calc 20 * m ≤ 32 * m := by omega
          _ ≤ 32 * 2 ^ m :=
              Nat.mul_le_mul_left 32 (Nat.le_of_lt m.lt_two_pow_self)
          _ = 2 ^ (m + 5) := by rw [pow_add]; ring
          _ ≤ 2 ^ (U - 2 - m) :=
              Nat.pow_le_pow_right (by norm_num) hd
          _ ≤ 3 * 2 ^ (U - 2 - m) := by
              have := Nat.two_pow_pos (U - 2 - m)
              omega
      calc 20 * m * 2 ^ m = 2 ^ m * (20 * m) := by ring
        _ ≤ 2 ^ m * (3 * 2 ^ (U - 2 - m)) :=
            Nat.mul_le_mul_left _ h20
        _ = 3 * (2 ^ m * 2 ^ (U - 2 - m)) := by ring
    have hcast : ((4 * m + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)
        ≤ 3 * (2 : ℝ) ^ (U - 2) := by exact_mod_cast hnat
    push_cast at hcast
    convert hcast using 2 <;> push_cast <;> ring
  · -- hsum, via Nat version
    have hnat : (4 * m + 1) * U + 5 * (k + 3) + 4 * (4 * m + 1)
        ≤ 6 * k := by
      have hTU : (4 * m + 1) * U ≤ 5 * U ^ 2 := by
        have hT : 4 * m + 1 ≤ 5 * U := by omega
        calc (4 * m + 1) * U ≤ (5 * U) * U := Nat.mul_le_mul_right U hT
          _ = 5 * U ^ 2 := by ring
      have hT4 : 4 * (4 * m + 1) + 15 ≤ U ^ 2 := by
        nlinarith [hmU, hU54]
      have h6 : 6 * U ^ 2 ≤ k := by
        calc 6 * U ^ 2 ≤ U ^ 4 := by
              have : 6 ≤ U ^ 2 := by nlinarith [hU54]
              calc 6 * U ^ 2 ≤ U ^ 2 * U ^ 2 :=
                    Nat.mul_le_mul_right _ this
                _ = U ^ 4 := by ring
          _ ≤ k := hU4pow
      omega
    have hcast : ((4 * m + 1 : ℕ) : ℝ) * U
        + 5 * ((k + 3 : ℕ) : ℝ) + 4 * ((4 * m + 1 : ℕ) : ℝ)
        ≤ 6 * k := by exact_mod_cast hnat
    push_cast at hcast
    convert hcast using 2 <;> push_cast <;> ring
  · -- hsy
    have h1 : 6 * k < 2 ^ (m + 4) := by
      calc 6 * k < 6 * 2 ^ (m + 1) := by omega
        _ = 12 * 2 ^ m := by rw [pow_succ']; ring
        _ < 16 * 2 ^ m := by
            have := Nat.two_pow_pos m
            nlinarith [this]
        _ = 2 ^ (m + 4) := by rw [pow_add]; ring
    refine lt_of_lt_of_le h1 ?_
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  · -- hcentre
    have hγ : (83 : ℝ) / 400 < 1 - Real.logb 2 3 / 2 := by
      have h := ClockDescent.logb_two_three_bounds.2
      linarith
    have h2γ : 2 / (1 - Real.logb 2 3 / 2) ≤ 10 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - Real.logb 2 3 / 2)]
      linarith
    -- sqrt bounds
    have hs1 : (1 : ℝ) ≤ Real.sqrt k :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hkpos)
    have hsm : (m : ℝ) ≤ Real.sqrt k := by
      apply Real.le_sqrt_of_sq_le
      have hUk : U ≤ k :=
        le_trans (Nat.le_self_pow (by norm_num) U) hU4pow
      have : m ^ 2 ≤ k := le_trans hm2U hUk
      exact_mod_cast this
    have hmsqrtU : (m : ℝ) ^ 2 * Real.sqrt U ≤ Real.sqrt k := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ U)]
      have h1 : (m ^ 2) ^ 2 * U ≤ U ^ 3 := by
        calc (m ^ 2) ^ 2 * U ≤ (U ^ 2) * U :=
              Nat.mul_le_mul_right U (Nat.pow_le_pow_left hm2U 2)
          _ = U ^ 3 := by ring
      have h2 : U ^ 3 ≤ k := by
        calc U ^ 3 ≤ U ^ 4 := by
              apply Nat.pow_le_pow_right (by omega) (by norm_num)
          _ ≤ k := hU4pow
      have hcast : ((m : ℝ) ^ 2) ^ 2 * U = (((m ^ 2) ^ 2 * U : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      exact_mod_cast le_trans h1 h2
    have hsqrtk3 : Real.sqrt (k + 3) ≤ Real.sqrt k + 1 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [add_pow_two, Real.sq_sqrt (by positivity : (0:ℝ) ≤ k)]
        push_cast
        linarith [hs1]
    have hLr : ((m / 2 : ℕ) : ℝ) ≤ m / 2 := by
      have : (2 : ℝ) * (m / 2 : ℕ) ≤ m := by exact_mod_cast h2L
      linarith
    have hTr : ((4 * m + 1 : ℕ) : ℝ) ≤ 5 * m := by
      push_cast
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hB : (317 * (((m / 2 : ℕ) / 40)
          * ((4 * m + 1 : ℕ) * Real.sqrt U
            + 20 * Real.sqrt (k + 3))) + 2000) / 83
        ≤ (24 / 25) * m * Real.sqrt k + m := by
      have hinner : ((m / 2 : ℕ) / 40 : ℝ)
            * ((4 * m + 1 : ℕ) * Real.sqrt U
              + 20 * Real.sqrt (k + 3))
          ≤ (m / 4) * Real.sqrt k + Real.sqrt k / 16 + m / 4 := by
        have hL40 : ((m / 2 : ℕ) / 40 : ℝ) ≤ m / 80 := by
          have := hLr
          push_cast
          linarith
        have hbracket : ((4 * m + 1 : ℕ) : ℝ) * Real.sqrt U
              + 20 * Real.sqrt (k + 3)
            ≤ 5 * (m * Real.sqrt U) + 20 * Real.sqrt k + 20 := by
          have h1 : ((4 * m + 1 : ℕ) : ℝ) * Real.sqrt U
              ≤ (5 * m) * Real.sqrt U :=
            mul_le_mul_of_nonneg_right hTr (Real.sqrt_nonneg _)
          nlinarith [h1, hsqrtk3]
        calc ((m / 2 : ℕ) / 40 : ℝ)
              * ((4 * m + 1 : ℕ) * Real.sqrt U
                + 20 * Real.sqrt (k + 3))
            ≤ (m / 80) * (5 * (m * Real.sqrt U)
                + 20 * Real.sqrt k + 20) := by
              apply mul_le_mul hL40 hbracket (by positivity)
                (by positivity)
          _ ≤ (m / 4) * Real.sqrt k + Real.sqrt k / 16 + m / 4 := by
              have hkey : (1 / 16 : ℝ) * ((m : ℝ) ^ 2 * Real.sqrt U)
                  ≤ (1 / 16) * Real.sqrt k :=
                mul_le_mul_of_nonneg_left hmsqrtU (by norm_num)
              nlinarith [hkey]
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hs0 : (0 : ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg _
      have hB2 : (317 * (((m / 2 : ℕ) / 40)
            * ((4 * m + 1 : ℕ) * Real.sqrt U
              + 20 * Real.sqrt (k + 3))) + 2000) / 83
          ≤ 317 / 83 * ((m / 4) * Real.sqrt k + Real.sqrt k / 16
              + m / 4) + 2000 / 83 := by linarith [hinner]
      have hm54r : (54000 : ℝ) ≤ m := by exact_mod_cast hm54
      nlinarith [hB2, hm54r, hs1, hsm, mul_nonneg hm0 hs0,
        mul_le_mul_of_nonneg_right hm54r hs0,
        mul_le_mul_of_nonneg_left hsm hm0]
    have hrad : (m : ℝ) * Real.sqrt k + Real.sqrt k ≤ radk k := by
      have hsqrtlt : Real.sqrt k < Nat.sqrt k + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        have h : k < (Nat.sqrt k + 1) ^ 2 := by
          simpa [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt k
        have hcast : (k : ℝ) < ((Nat.sqrt k + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast h
        push_cast at hcast
        convert hcast using 2
      have hrad_eq : (radk k : ℝ)
          = (Nat.sqrt k + 1) * (m + 1) := by
        simp only [MinimalChainThreshEq.radk_eq]
        push_cast
        ring
      rw [hrad_eq]
      have hm1 : (0 : ℝ) ≤ m + 1 := by positivity
      calc (m : ℝ) * Real.sqrt k + Real.sqrt k
          = Real.sqrt k * (m + 1) := by ring
        _ ≤ (Nat.sqrt k + 1) * (m + 1) :=
            mul_le_mul_of_nonneg_right hsqrtlt.le hm1
    have hms : (m : ℝ) * Real.sqrt k ≥ m ^ 2 := by
      calc (m : ℝ) ^ 2 = m * m := by ring
        _ ≤ m * Real.sqrt k :=
            mul_le_mul_of_nonneg_left hsm (by positivity)
    have hm54r : (54000 : ℝ) ≤ m := by exact_mod_cast hm54
    nlinarith [hB, h2γ, hc1, hrad, hms, hs1, hm54r]
  · -- hmarked
    have hexp : Real.exp (-((m / 2 : ℕ) : ℝ) ^ 2 / 3200)
        ≤ 1 / 2 ^ (6 * m) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ (6 * m))]
      have h2exp : (2 : ℝ) ^ (6 * m)
          = Real.exp ((6 * m : ℕ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2exp]
      have hlog2 : Real.log 2 ≤ 0.7 := by
        have h := Real.log_two_lt_d9
        linarith
      have hL2 : (((m : ℝ) - 1) / 2) ^ 2 ≤ ((m / 2 : ℕ) : ℝ) ^ 2 := by
        apply pow_le_pow_left₀ (by
          have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
          linarith)
        have : (m : ℝ) ≤ 2 * (m / 2 : ℕ) + 1 := by exact_mod_cast hmL
        linarith
      have hexp_le : Real.exp (-((m / 2 : ℕ) : ℝ) ^ 2 / 3200)
          * Real.exp ((6 * m : ℕ) * Real.log 2)
          ≤ Real.exp (-((m / 2 : ℕ) : ℝ) ^ 2 / 3200
              + (6 * m) * Real.log 2) := by
        rw [← Real.exp_add]
        apply le_of_eq
        push_cast
        ring
      refine le_trans hexp_le ?_
      rw [show (1 : ℝ) = Real.exp 0 by simp]
      apply Real.exp_le_exp.mpr
      push_cast
      have hm54r : (54000 : ℝ) ≤ m := by exact_mod_cast hm54
      have hlog2m : 6 * (m : ℝ) * Real.log 2 ≤ 6 * m * 0.7 := by
        have h := mul_le_mul_of_nonneg_left (a := 6 * (m : ℝ))
          hlog2 (by positivity)
        linarith [h]
      nlinarith [hL2, hlog2m, hm54r,
        mul_nonneg (show (0:ℝ) ≤ m - 54000 by linarith)
          (show (0:ℝ) ≤ m - 53762 by linarith)]
    have hpref : 3 * (4 * m + 1) * 320 * (k + 2) ^ 2 * (k + 3) * 4
        ≤ 2 ^ (4 * m + 8) := by
      have h1 : 3 * (4 * m + 1) * 320 ≤ 2 ^ m := by
        calc 3 * (4 * m + 1) * 320 ≤ m ^ 2 := by omega
          _ ≤ 2 ^ (m / 4) := ClockRegime.sq_le_two_pow_div_four (by omega)
          _ ≤ 2 ^ m :=
              Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
      have hk2 : k + 2 ≤ 2 ^ (m + 2) := by
        have h : 2 ^ (m + 1) + 2 ≤ 2 ^ (m + 2) := by
          have h2 : 2 ≤ 2 ^ (m + 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right
              (by norm_num) (by omega : 1 ≤ m + 1))
          calc 2 ^ (m + 1) + 2 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
            _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
        omega
      have hk3 : k + 3 ≤ 2 ^ (m + 2) := by
        have h : 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 2) := by
          have h3 : 3 ≤ 2 ^ (m + 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right
              (by norm_num) (by omega : 2 ≤ m + 1))
          calc 2 ^ (m + 1) + 3 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
            _ = 2 ^ (m + 2) := by rw [pow_succ']; ring
        omega
      calc 3 * (4 * m + 1) * 320 * (k + 2) ^ 2 * (k + 3) * 4
          ≤ 2 ^ m * (2 ^ (m + 2)) ^ 2 * 2 ^ (m + 2) * 4 := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul
              (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hk2 2)) hk3
        _ = 2 ^ (4 * m + 8) := by
            rw [← pow_mul, ← pow_add, ← pow_add,
              show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
            congr 1
            ring
    have h256k : 256 * k ≤ 2 ^ (2 * m) := le_of_lt (by
      calc 256 * k < 256 * 2 ^ (m + 1) := by omega
        _ = 2 ^ (m + 9) := by rw [pow_add]; ring
        _ ≤ 2 ^ (2 * m) :=
            Nat.pow_le_pow_right (by norm_num) (by omega))
    have hkposr : (0 : ℝ) < k := by exact_mod_cast hkpos
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    calc 3 * ((4 * m + 1 : ℕ) : ℝ)
          * (320 * (k + 2) ^ 2 * (k + 3) * 2 ^ (k + 2)
            * Real.exp (-((m / 2 : ℕ) : ℝ) ^ 2 / 3200))
        = (3 * (4 * m + 1) * 320 * (k + 2) ^ 2 * (k + 3) * 4 : ℕ)
            * (2 : ℝ) ^ k
            * Real.exp (-((m / 2 : ℕ) : ℝ) ^ 2 / 3200) := by
          push_cast
          rw [pow_add]
          ring
      _ ≤ 2 ^ (4 * m + 8) * (2 : ℝ) ^ k * (1 / 2 ^ (6 * m)) := by
          apply mul_le_mul _ hexp (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ h2k.le
          exact_mod_cast hpref
      _ = (2 : ℝ) ^ k * (256 / 2 ^ (2 * m)) := by
          have h6 : (2 : ℝ) ^ (6 * m) = 2 ^ (4 * m) * 2 ^ (2 * m) := by
            rw [← pow_add]; congr 1; ring
          rw [h6, pow_add]
          field_simp
          ring
      _ ≤ (2 : ℝ) ^ k * (1 / k) := by
          apply mul_le_mul_of_nonneg_left _ h2k.le
          rw [div_le_div_iff₀ (by positivity) hkposr]
          have h : (256 : ℝ) * k ≤ 2 ^ (2 * m) := by
            exact_mod_cast h256k
          nlinarith [h]
      _ = 1 * (2 : ℝ) ^ k / k := by ring

/-- `hclock` with `Cclock = 1` from `k ≥ 2^54000`, modulo centre
approximation.  Stage 7's regime existence is discharged at the
reduced threshold. -/
theorem hclock_of_centre_54000 {c : ℕ → ℕ}
    (hcentrec : ∀ (k : ℕ), k ≥ 2 ^ 54000 →
      |((k : ℝ) - Uk k) / (1 - Real.logb 2 3 / 2) - c k| ≤ 1) :
    ∀ (k : ℕ), k ≥ 2 ^ 54000 →
      ((clockFail c k).card : ℝ) ≤ 1 * (2 : ℝ) ^ k / k :=
  ClockHclock.hclock_of_eventual_regime (regime_exists_54000 hcentrec)

end ClockRegimeThresh


/-! ## Consumer threshold fold: `2^500000 → 2^54000`

Following n-27f9503db5 (clock threshold reduction, `L = m/2`):
the clock was the only binding threshold in the minimal-chain
consumer.  The other discharged inputs sit far below `2^54000`:
shared witnesses need only `255^3 < k` (centre error holds for
every `k`), restart needs `k ≥ 2^128`, and the polynomial merger
bound needs `k ≥ 256`.  Hence every discharged hypothesis, and
therefore the generalized consumer `open_steps_of_P_exists_beta`,
holds at the common threshold `2^54000` with `hP(beta)` assumed
only from `2^54000` on.

Adversarial calibration: `54000` is sufficient, not sharp and not
necessary for the consumer (audit n-5719500fed: regime-route
floor `m ≥ 32356`, exact `L = m/2` crossover `m = 35498` with a
tighter prefactor; the eventual form below makes the fixed
threshold logically irrelevant).  Lowering the threshold buys no
logical strength: the consumer is asymptotic, and `hP(beta)`
assumed from `2^54000` is a *stronger* hypothesis than the same
bound assumed eventually.  Existential `hP(beta)`, `beta > 1/6`,
remains open and Collatz-strength relative to the chain; neither
callback is discharged and Collatz is not proved. -/

namespace MinimalChainGlue

/-- Shared witnesses at the reduced common threshold `2^54000`
(was `2^500000` in `witnesses_eventually`): the only size input
is `255^3 < 2^24 ≤ 2^54000`; centre error holds for every `k`. -/
theorem witnesses_eventually_54000 :
    ∀ k ≥ 2 ^ 54000,
      (256 ≤ M k ∧ k ≤ 8 * (M k) ^ 3)
      ∧ |centreTarget k - (c k : ℝ)| ≤ 1
      ∧ |(c k : ℝ) - centreTarget k| ≤ 1
      ∧ (M k) ^ 3 ≤ 8 * k := by
  intro k hk
  have hk2 : 2 ≤ k := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 54000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ k := hk
  have hk255 : 255 ^ 3 < k := by
    calc 255 ^ 3 < 2 ^ 24 := by norm_num
      _ ≤ 2 ^ 54000 :=
          Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ k := hk
  exact ⟨⟨le_M_of_gt hk255, le_eight_mul_M_cube k⟩,
    centre_error_clock k, centre_error_restart k,
    M_cube_le_eight_mul hk2⟩

end MinimalChainGlue

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- `hclock` discharged at the shared centre witness from the
reduced threshold `2^54000`, via
`ClockRegimeThresh.hclock_of_centre_54000` (n-27f9503db5) fed
the glue centre error (definitionally the `Uk` form, as in
`hclock_witness`) and transported by the `rfl` glue
`clockFail_eq`. -/
theorem hclock_witness_54000 :
    ∀ k ≥ 2 ^ 54000,
      ((CollatzConjecture.MinimalChainAssembly.clockFail
          MinimalChainGlue.c k).card : ℝ)
        ≤ 1 * (2 : ℝ) ^ k / k := by
  intro k hk
  have h := ClockRegimeThresh.hclock_of_centre_54000
    (c := MinimalChainGlue.c) (fun k _ =>
      MinimalChainGlue.centre_error_clock k) k hk
  rwa [clockFail_eq]

/-- `hrestart` discharged at the shared witnesses from
`2^54000`: the underlying `HrestartGlue.hrestart_of_centre`
needs only `k ≥ 2^128 ≤ 2^54000` (same proof as
`hrestart_witness`, threshold lowered). -/
theorem hrestart_witness_54000 :
    ∀ k ≥ 2 ^ 54000,
      ((Cstar MinimalChainGlue.c k
          \ Gstar MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ 1 * (2 : ℝ) ^ k / k := by
  intro k hk
  have hk128 : k ≥ 2 ^ 128 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hk
  have h := HrestartGlue.hrestart_of_centre
    (c := MinimalChainGlue.c) (M := MinimalChainGlue.M)
    hc_witness
    (fun k _ => MinimalChainGlue.le_eight_mul_M_cube k) k hk128
  rw [Cstar_eq_hrestart, Gstar_eq_hrestart, one_mul]
  exact h

/-- `hmerger` discharged at the polynomial constant from
`2^54000`: `card_Cstar_glue_le_poly` needs only `256 ≤ k`
(same proof as `hmerger_witness_poly`, threshold lowered). -/
theorem hmerger_witness_poly_54000 :
    ∀ k ≥ 2 ^ 54000,
      ((Cstar MinimalChainGlue.c k).card : ℝ)
        ≤ CollatzConjecture.MergerFinite.mergerCmPoly
          * (2 : ℝ) ^ k / Real.sqrt k := by
  intro k hk
  have hk256 : 256 ≤ k :=
    le_trans (by
      calc (256 : ℕ) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ 54000 :=
          Nat.pow_le_pow_right (by norm_num) (by norm_num)) hk
  have h := CollatzConjecture.MergerFinite.card_Cstar_glue_le_poly
    hk256
  rw [Cstar_eq_inclusion, glue_c_eq_inclusion]
  exact h

/-- **Minimal-chain consumer at the reduced threshold**:
both open steps from existential `hP(beta)` alone, any
`beta > 1/6`, assumed only for `k ≥ 2^54000` (was `2^500000`
in `open_steps_of_P_exists_beta`), merger (polynomial
constant) / restart / clock / witnesses all discharged inside
at `2^54000`.  Conditional: existential `hP(beta)` is open;
the lower threshold is a stronger hypothesis on `hP(beta)`,
not new logical strength. -/
theorem open_steps_of_P_exists_beta_54000 {Cp beta : ℝ}
    (hbeta : 1 / 6 < beta)
    (hP : ∀ k ≥ 2 ^ 54000, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit :=
  open_steps_of_minimal_chain_exists_hP_beta hbeta
    (fun k hk =>
      (MinimalChainGlue.witnesses_eventually_54000 k hk).1)
    hmerger_witness_poly_54000 hclock_witness_54000
    hrestart_witness_54000 hP

/-- Eventual existential `hP(beta)` alone suffices, any
`beta > 1/6`, with the discharged inputs now raised only to
`max K₁ (2^54000)` (was `max K₁ (2^500000)`). -/
theorem open_steps_of_P_eventual_beta_54000 {Cp beta : ℝ}
    (hbeta : 1 / 6 < beta)
    (hP : ∃ K₁, ∀ k ≥ K₁, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  obtain ⟨K₁, hP⟩ := hP
  exact open_steps_of_minimal_chain_exists_hP_beta hbeta
    (k0 := max K₁ (2 ^ 54000))
    (fun k hk => (MinimalChainGlue.witnesses_eventually_54000 k
      (le_trans (le_max_right K₁ (2 ^ 54000)) hk)).1)
    (fun k hk => hmerger_witness_poly_54000 k
      (le_trans (le_max_right K₁ (2 ^ 54000)) hk))
    (fun k hk => hclock_witness_54000 k
      (le_trans (le_max_right K₁ (2 ^ 54000)) hk))
    (fun k hk => hrestart_witness_54000 k
      (le_trans (le_max_right K₁ (2 ^ 54000)) hk))
    (fun k hk => hP k (le_trans (le_max_left K₁ (2 ^ 54000)) hk))

end MinimalChainMerged


/-! ## Bad-density consumer (audit n-6e092c0808)

A `Gstar` row is **bad** if its `3n+2` arm never reaches `≤ 15`.
Non-bad rows admit `mOf = 0` (restart at the reached value `≤ 15`);
bad rows admit `mOf = M k / 256` with per-block term `≤ 3968`.
Hence a bad-row count bound at density
`O(log k / k^(1/2+delta))`, `delta > 0`, yields existential
`hP(beta)` at `beta = 1/6 + delta > 1/6`, and the generalized
consumer closes both open steps.  Sufficiency only: necessity
(segment bound) is paper, n-590b72b66a / n-6e092c0808, and
`delta = 0` gives `beta = 1/6`, which does not close. -/

namespace CollatzConjecture.MinimalChainAssembly

attribute [local instance] Classical.propDecidable

/-- Bad restart rows: `Gstar` rows whose `3n+2` arm never
reaches `≤ 15`. -/
noncomputable def badRows (c M : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Gstar c M k).filter
    (fun n => ∀ t, 15 < CollatzConjecture.shortcutStep^[t] (3 * n + 2))

theorem mem_badRows {c M : ℕ → ℕ} {k n : ℕ} :
    n ∈ badRows c M k ↔ n ∈ Gstar c M k ∧
      ∀ t, 15 < CollatzConjecture.shortcutStep^[t] (3 * n + 2) := by
  simp only [badRows, Finset.mem_filter]

theorem badRows_subset_Gstar (c M : ℕ → ℕ) (k : ℕ) :
    badRows c M k ⊆ Gstar c M k :=
  Finset.filter_subset _ _

/-- Per-block term bound: `D 64 x ∈ [-64, 64]`, so
`D^2 - 128 ≤ 3968`, with equality at `D = ±64`. -/
theorem D64_sq_sub_le (x : ℕ) :
    (((D 64 x) ^ 2 - 128 : ℤ) : ℝ) ≤ 3968 := by
  have hJ : J 64 x ≤ 64 := by
    unfold J
    calc ((Finset.range 64).filter
          (fun s => Odd (CollatzConjecture.shortcutStep^[s] x))).card
        ≤ (Finset.range 64).card := Finset.card_filter_le _ _
      _ = 64 := Finset.card_range 64
  have hD : -64 ≤ D 64 x ∧ D 64 x ≤ 64 := by
    unfold D
    constructor <;> omega
  have hsq : (D 64 x) ^ 2 ≤ 4096 := by nlinarith [hD.1, hD.2]
  have : (D 64 x) ^ 2 - 128 ≤ 3968 := by omega
  exact_mod_cast this

/-- Row data realizing the bad-row reduction: existential `hP`
sum is at most `3968 * (M k / 256)` per bad row, `0` per
non-bad row.  Needs `15 ≤ k^100` so the reached value `≤ 15`
is an admissible restart value. -/
theorem exists_rowData_sum_le_badRows {c M : ℕ → ℕ} {k : ℕ}
    (hk : 15 ≤ k ^ 100) :
    ∃ rOf mOf, RowData c M k rOf mOf ∧
      (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ 3968 * ((M k / 256 : ℕ) : ℝ) * (badRows c M k).card := by
  classical
  have hper : ∀ n : ℕ, ∃ r m : ℕ,
      (n ∈ Gstar c M k →
        (∃ t, r = CollatzConjecture.shortcutStep^[t] (3 * n + 2) ∧
          r ≤ k ^ 100) ∧
        (∀ j < m, ∀ s < 64,
          15 < CollatzConjecture.shortcutStep^[64 * j + s] r) ∧
        ((∀ t < M k / 2,
          15 < CollatzConjecture.shortcutStep^[t] r) →
          M k / 256 ≤ m)) ∧
      (∑ j ∈ Finset.range m,
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] r))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ if n ∈ badRows c M k
          then 3968 * ((M k / 256 : ℕ) : ℝ) else 0 := by
    intro n
    by_cases hn : n ∈ Gstar c M k
    · by_cases hbad : ∀ t,
          15 < CollatzConjecture.shortcutStep^[t] (3 * n + 2)
      · -- bad row: restart at the Gstar witness, mOf = M k / 256
        have hnG := hn
        rw [Gstar, Finset.mem_filter] at hn
        obtain ⟨-, tB, τ, hFB, hτ, hrle, hmin⟩ := hn
        refine ⟨CollatzConjecture.shortcutStep^[τ]
            (CollatzConjecture.shortcutStep^[tB] (3 * n + 2)),
          M k / 256, fun _ => ⟨⟨τ + tB, ?_, hrle⟩, ?_, fun _ => le_rfl⟩,
          ?_⟩
        · rw [Function.iterate_add_apply]
        · intro j _ s _
          have h := hbad ((64 * j + s) + (τ + tB))
          have heq : CollatzConjecture.shortcutStep^[64 * j + s]
                (CollatzConjecture.shortcutStep^[τ]
                  (CollatzConjecture.shortcutStep^[tB] (3 * n + 2)))
              = CollatzConjecture.shortcutStep^[(64 * j + s) + (τ + tB)]
                  (3 * n + 2) := by
            simp only [Function.iterate_add_apply]
          rw [heq]; exact h
        · rw [if_pos (mem_badRows.mpr ⟨hnG, hbad⟩)]
          calc (∑ j ∈ Finset.range (M k / 256),
                (((D 64 (CollatzConjecture.shortcutStep^[64 * j]
                    (CollatzConjecture.shortcutStep^[τ]
                      (CollatzConjecture.shortcutStep^[tB]
                        (3 * n + 2)))) ) ^ 2 - 128 : ℤ) : ℝ))
              ≤ ∑ _j ∈ Finset.range (M k / 256), (3968 : ℝ) :=
                Finset.sum_le_sum fun j _ => D64_sq_sub_le _
            _ = 3968 * ((M k / 256 : ℕ) : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                ring
      · -- non-bad row: restart at a reached value ≤ 15, mOf = 0
        push_neg at hbad
        obtain ⟨t, ht⟩ := hbad
        refine ⟨CollatzConjecture.shortcutStep^[t] (3 * n + 2), 0,
          fun _ => ⟨⟨t, rfl, le_trans (by omega : _ ≤ 15) hk⟩,
            fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩, ?_⟩
        · intro hall
          by_cases hM : M k / 256 = 0
          · rw [hM]
          · exfalso
            have h1 : 0 < M k / 2 := by omega
            have h0 := hall 0 h1
            simp at h0
            omega
        · rw [if_neg (fun hb => by
              have hgt := (mem_badRows.mp hb).2 t
              omega), Finset.range_zero, Finset.sum_empty]
    · refine ⟨0, 0, fun h => absurd h hn, ?_⟩
      rw [if_neg (fun hb => hn (badRows_subset_Gstar c M k hb)),
        Finset.range_zero, Finset.sum_empty]
  choose rOf mOf h using hper
  refine ⟨rOf, mOf,
    ⟨fun n hn => ((h n).1 hn).1, fun n hn => ((h n).1 hn).2.1,
      fun n hn => ((h n).1 hn).2.2⟩, ?_⟩
  calc (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
      ≤ ∑ n ∈ Gstar c M k,
          (if n ∈ badRows c M k
            then 3968 * ((M k / 256 : ℕ) : ℝ) else 0) :=
        Finset.sum_le_sum fun n _ => (h n).2
    _ = ∑ n ∈ badRows c M k, 3968 * ((M k / 256 : ℕ) : ℝ) := by
        rw [← Finset.sum_subset (badRows_subset_Gstar c M k)
          (fun n _ hnbad => if_neg hnbad)]
        exact Finset.sum_congr rfl fun n hn => if_pos hn
    _ = 3968 * ((M k / 256 : ℕ) : ℝ) * (badRows c M k).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end CollatzConjecture.MinimalChainAssembly

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- **Bad-density consumer**: both open steps from an eventual
bad-row density bound `B_k ≤ Cb * 2^k * log k / k^(1/2+delta)`
for some `delta > 0` alone (merger/restart/clock/witnesses
discharged inside, via existential `hP(beta)` at
`beta = 1/6 + delta`).  This is the weakest sufficient target
through this consumer (audit n-6e092c0808); `delta = 0` does
not close (`beta = 1/6` sharpness is the audit's abstract
countermodel, paper only).  Conditional: the bad-density bound
is open and Collatz-strength modulo the chain; neither
callback is discharged by this statement alone. -/
theorem open_steps_of_bad_density {Cb delta : ℝ} (hdelta : 0 < delta)
    (hbad : ∃ K₁, ∀ k ≥ K₁,
      ((badRows MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cb * (2 : ℝ) ^ k * Real.log k
          / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  obtain ⟨K₁, hbad⟩ := hbad
  refine open_steps_of_P_eventual_beta_54000
    (beta := 1 / 6 + delta) (Cp := 31 * max Cb 0)
    (by linarith) ⟨max K₁ 2, fun k hk => ?_⟩
  have hkK : k ≥ K₁ := le_trans (le_max_left K₁ 2) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right K₁ 2) hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h15 : 15 ≤ k ^ 100 :=
    le_trans (by norm_num : 15 ≤ 2 ^ 100)
      (Nat.pow_le_pow_left hk2 100)
  obtain ⟨rOf, mOf, hrow, hsum⟩ :=
    exists_rowData_sum_le_badRows (c := MinimalChainGlue.c)
      (M := MinimalChainGlue.M) h15
  refine ⟨rOf, mOf, hrow, le_trans hsum ?_⟩
  -- M k ≤ 2 * k^(1/3) from (M k)^3 ≤ 8k
  have hMcube : (MinimalChainGlue.M k) ^ 3 ≤ 8 * k :=
    MinimalChainGlue.M_cube_le_eight_mul hk2
  have hMle : (MinimalChainGlue.M k : ℝ) / 2
      ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := by
    by_contra hcon
    push_neg at hcon
    have h1 : ((k : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = k := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul hkpos.le]
      norm_num
    have h2 : ((k : ℝ) ^ ((1 : ℝ) / 3)) ^ 3
        < ((MinimalChainGlue.M k : ℝ) / 2) ^ 3 :=
      pow_lt_pow_left₀ hcon (Real.rpow_nonneg hkpos.le _) (by norm_num)
    rw [h1] at h2
    have h3 : ((MinimalChainGlue.M k : ℝ)) ^ 3 ≤ 8 * k := by
      exact_mod_cast hMcube
    nlinarith
  have hm0 : ((MinimalChainGlue.M k / 256 : ℕ) : ℝ)
      ≤ (k : ℝ) ^ ((1 : ℝ) / 3) / 128 := by
    have h : ((MinimalChainGlue.M k / 256 : ℕ) : ℝ)
        ≤ (MinimalChainGlue.M k : ℝ) / 256 := by
      exact Nat.cast_div_le
    linarith
  -- bad count with max Cb 0
  have hA : (0 : ℝ) ≤ (2 : ℝ) ^ k * Real.log k :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
  have hden : (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 2 + delta) :=
    Real.rpow_pos_of_pos hkpos _
  have hB : ((badRows MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
      ≤ max Cb 0 * (2 : ℝ) ^ k * Real.log k
        / (k : ℝ) ^ ((1 : ℝ) / 2 + delta) := by
    refine le_trans (hbad k hkK) ?_
    gcongr
    exact le_max_left Cb 0
  -- exponent split k^(1/2+delta) = k^(1/3) * k^(1/6+delta)
  have hsplit : (k : ℝ) ^ ((1 : ℝ) / 2 + delta)
      = (k : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (1 / 6 + delta) := by
    rw [← Real.rpow_add hkpos]
    ring_nf
  set v : ℝ := (k : ℝ) ^ ((1 : ℝ) / 3) with hv
  set u : ℝ := (k : ℝ) ^ (1 / 6 + delta) with hu
  have hvpos : 0 < v := Real.rpow_pos_of_pos hkpos _
  have hupos : 0 < u := Real.rpow_pos_of_pos hkpos _
  have hC : (0 : ℝ) ≤ max Cb 0 := le_max_right Cb 0
  have h3968 : 3968 * ((MinimalChainGlue.M k / 256 : ℕ) : ℝ)
      ≤ 31 * v := by linarith [hm0]
  calc 3968 * ((MinimalChainGlue.M k / 256 : ℕ) : ℝ)
        * (badRows MinimalChainGlue.c MinimalChainGlue.M k).card
      ≤ (31 * v) * (max Cb 0 * (2 : ℝ) ^ k * Real.log k / (v * u)) := by
        rw [hsplit] at hB
        exact mul_le_mul h3968 hB (by positivity)
          (by positivity)
    _ = 31 * max Cb 0 * (2 : ℝ) ^ k * Real.log k / u := by
        field_simp

end MinimalChainMerged


/-! ## Segment necessity (audit n-590b72b66a)

Necessity direction complementing `open_steps_of_bad_density`:
a bad row forces `mOf n ≥ M k / 256` in *every* admissible
`RowData` (its restart orbit never reaches `≤ 15`), and the
already-formalized row segment bound (`rows_lower_bound`:
`28 * ∑ mOf ≤ sum + 2400 * |Gstar| * log₂ k`; slope `28` is
weaker than the paper segment bound's `68m − 50·ln(k^100+1)`
in n-590b72b66a, same exponent content) then forces a bad-row
density bound from existential `hP(beta)` + merger, for any
`delta < beta − 1/6` and `delta < 1/3` (merger cap).  Round
trip with sufficiency (`delta > 0` bad density ⇒ `hP(1/6+delta)`)
loses an arbitrarily small exponent, not zero: `delta` equal
to the cap is not allowed and constants blow up like
`(beta − 1/6 − delta)⁻¹`.  Neither callback is discharged;
`hP(beta)` / bad density remain open. -/

namespace CollatzConjecture.MinimalChainAssembly

attribute [local instance] Classical.propDecidable

/-- Bad rows are long: in any admissible `RowData`, a bad row
has `M k / 256 ≤ mOf n`, since `rOf n` is an iterate of the
`3n+2` arm, which never reaches `≤ 15`.  The bad hypothesis
is load-bearing: non-bad rows admit `mOf = 0`
(`exists_rowData_sum_le_badRows`). -/
theorem bad_row_long {c M : ℕ → ℕ} {k : ℕ}
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {n : ℕ} (hn : n ∈ badRows c M k) :
    M k / 256 ≤ mOf n := by
  obtain ⟨hnG, hbad⟩ := mem_badRows.mp hn
  obtain ⟨t, ht, -⟩ := hrow.r_iterate n hnG
  apply hrow.m_large_of_no_stop n hnG
  intro s _
  rw [ht, ← Function.iterate_add_apply]
  exact hbad (s + t)

/-- Summed form: `badRows.card * (M k / 256) ≤ ∑ mOf` over
`Gstar` (real form, `M k / 256` is Nat division cast). -/
theorem badRows_card_mul_le_sum_mOf {c M : ℕ → ℕ} {k : ℕ}
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf) :
    (badRows c M k).card * ((M k / 256 : ℕ) : ℝ)
      ≤ ∑ n ∈ Gstar c M k, (mOf n : ℝ) := by
  calc (badRows c M k).card * ((M k / 256 : ℕ) : ℝ)
      = ∑ _n ∈ badRows c M k, ((M k / 256 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ badRows c M k, (mOf n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact_mod_cast bad_row_long hrow hn
    _ ≤ ∑ n ∈ Gstar c M k, (mOf n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (badRows_subset_Gstar c M k) (fun n _ _ => by positivity)

/-- Segment necessity, sum form: any admissible sum is at
least `28 * B_k * (M k / 256) − 2400 * |Gstar| * log₂ k`,
where `B_k = badRows.card`.  Non-bad rows can contribute
negative terms, but cancellation is capped by the
`2400 * |Gstar| * log₂ k` term (paper form in n-590b72b66a:
`68 * B_k * m0 − |Gstar| * 50 * ln (k^100+1)`; slope here is
the weaker formalized `28`). -/
theorem badRows_segment_lower {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf) :
    28 * ((badRows c M k).card * ((M k / 256 : ℕ) : ℝ))
        - 2400 * (Gstar c M k).card * Real.logb 2 k
      ≤ ∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
          (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ) := by
  have hrows := rows_lower_bound hk hrow
  have hcard := badRows_card_mul_le_sum_mOf hrow
  have h28 : 28 * ((badRows c M k).card * ((M k / 256 : ℕ) : ℝ))
      ≤ 28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ)) :=
    mul_le_mul_of_nonneg_left hcard (by norm_num)
  linarith

/-- Arithmetic necessity at general `beta`, multiplied form:
`28 * B_k * (M k / 256) ≤ max Cp 0 * 2^k * log k / k^beta
  + 3463 * Cm * (2^k / sqrt k) * log k`
from merger + `hP(beta)`.  `max Cp 0` is load-bearing:
`Cp` can be negative (per-block term is `-128` at `D = 0`). -/
theorem badRows_arithmetic_beta {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cp beta : ℝ}
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    28 * ((badRows c M k).card * ((M k / 256 : ℕ) : ℝ))
      ≤ max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
        + 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := by
  have h1 := badRows_card_mul_le_sum_mOf hrow
  have h2 := sum_mOf_le_of_bounds_beta hk hrow hmerger hP
  have h28 : 28 * ((badRows c M k).card * ((M k / 256 : ℕ) : ℝ))
      ≤ 28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  linarith

/-- Bad-row card in consumer form at general `beta`: for
`delta < beta - 1/6` and `delta < 1/3` (the merger term's
slack; binding for `beta ≥ 1/2`),
`badRows.card ≤ Cbad * 2^k / k^(1/2+delta)` with `Cbad`
explicit.  `256 ≤ M k` is load-bearing (`M / 256 = 0` below
it, multiplied bound vacuous).  Same proof as
`violInGstar_consumer_beta` with `bad_row_long` in place of
`violation_row_long`. -/
theorem badRows_consumer_beta {c M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hM256 : 256 ≤ M k) (hMk : k ≤ 8 * (M k) ^ 3)
    {rOf mOf : ℕ → ℕ} (hrow : RowData c M k rOf mOf)
    {Cm Cp beta delta : ℝ}
    (hdelta_beta : delta < beta - 1 / 6)
    (hdelta_merger : delta < 1 / 3)
    (hmerger : ((Cstar c k).card : ℝ) ≤ Cm * (2 : ℝ) ^ k / Real.sqrt k)
    (hP : (∑ n ∈ Gstar c M k, ∑ j ∈ Finset.range (mOf n),
        (((D 64 (shortcutStep^[64 * j] (rOf n))) ^ 2 - 128 : ℤ) : ℝ))
      ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    ((badRows c M k).card : ℝ)
      ≤ (512 / 28)
        * (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹
          + 2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := sum_mOf_le_of_bounds_beta hk hrow hmerger hP
  have hcard := badRows_card_mul_le_sum_mOf hrow
  have hfloor : (M k : ℝ) / 512 ≤ ((M k / 256 : ℕ) : ℝ) := by
    have hnat : M k ≤ 512 * (M k / 256) := by
      have h1 := Nat.div_add_mod (M k) 256
      have h2 := Nat.mod_lt (M k) (show 0 < 256 by norm_num)
      omega
    have hcast : (M k : ℝ) ≤ 512 * ((M k / 256 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hmerger_term : 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k)
        * Real.log k
      ≤ (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹) * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
    have hshape : 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k
        ≤ (3463 * max Cm 0) * (2 : ℝ) ^ k * Real.log k
          / (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsqrt : Real.sqrt (k : ℝ) = (k : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.sqrt_eq_rpow k
      have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ k * Real.log k
          / (k : ℝ) ^ ((1 : ℝ) / 2) := by
        apply div_nonneg _ (Real.rpow_nonneg hk0.le _)
        exact mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast hk))
      have heq : ∀ C : ℝ, C * (2 : ℝ) ^ k * Real.log k
            / (k : ℝ) ^ ((1 : ℝ) / 2)
          = C * ((2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
        intro C; ring
      calc 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k
          = (3463 * Cm) * ((2 : ℝ) ^ k * Real.log k
              / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [hsqrt]; ring
        _ ≤ (3463 * max Cm 0) * ((2 : ℝ) ^ k * Real.log k
              / (k : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [le_max_left Cm 0]) hfac
        _ = (3463 * max Cm 0) * (2 : ℝ) ^ k * Real.log k
              / (k : ℝ) ^ ((1 : ℝ) / 2) := (heq _).symm
    refine le_trans hshape ?_
    have h := term_beta_le hk hMk
      (A := 3463 * max Cm 0) (beta := (1 : ℝ) / 2) (delta := delta)
      (by positivity) (by linarith)
    have heps : (1 : ℝ) / 2 - 1 / 6 - delta = 1 / 3 - delta := by ring
    rwa [heps] at h
  have hP_term : max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
      ≤ (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹) * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) :=
    term_beta_le hk hMk (by positivity) hdelta_beta
  have hstep : 28 * ((badRows c M k).card : ℝ) * ((M k : ℝ) / 512)
      ≤ ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
          + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
        * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
    calc 28 * ((badRows c M k).card : ℝ) * ((M k : ℝ) / 512)
        ≤ 28 * (((badRows c M k).card : ℝ)
            * ((M k / 256 : ℕ) : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_left hfloor
            (show (0 : ℝ) ≤ 28 * ((badRows c M k).card : ℝ) by
              positivity)]
      _ ≤ 28 * (∑ n ∈ Gstar c M k, (mOf n : ℝ)) := by
          have hcast : ((badRows c M k).card : ℝ)
                * ((M k / 256 : ℕ) : ℝ)
              = (badRows c M k).card * ((M k / 256 : ℕ) : ℝ) := by
            push_cast; ring
          nlinarith [hcard, hcast.ge, hcast.le]
      _ ≤ max Cp 0 * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta
          + 3463 * Cm * ((2 : ℝ) ^ k / Real.sqrt k) * Real.log k := hsum
      _ ≤ ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
            + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
          * (M k)
          * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
          have h := add_le_add hP_term hmerger_term
          have heq : ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹) * (M k)
                * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)))
              + ((2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹) * (M k)
                * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)))
              = ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
                  + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
                * (M k)
                * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
            ring
          linarith [h, heq.ge, heq.le]
  have hMpos : (0 : ℝ) < M k := by exact_mod_cast (by omega : 0 < M k)
  have hfactor : (0 : ℝ) < 28 * ((M k : ℝ) / 512) := by positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  calc (28 * ((M k : ℝ) / 512)) * ((badRows c M k).card : ℝ)
      = 28 * ((badRows c M k).card : ℝ) * ((M k : ℝ) / 512) := by
        ring
    _ ≤ ((2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹)
          + (2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹))
        * (M k)
        * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := hstep
    _ = (28 * ((M k : ℝ) / 512))
          * ((512 / 28)
            * (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹
              + 2 * (3463 * max Cm 0) * (1 / 3 - delta)⁻¹)
            * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta))) := by
        field_simp

end CollatzConjecture.MinimalChainAssembly

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- **Segment necessity, eventual form**: eventual existential
`hP(beta)`, any `beta > 1/6`, forces an eventual bad-row
density bound `B_k ≤ Cb * 2^k / k^(1/2+delta)` for some
`delta > 0` (merger discharged at `mergerCmPoly`, witnesses
at `2^54000`).  Complement of `open_steps_of_bad_density`:
sufficiency takes `delta > 0` to `hP(1/6+delta)`; necessity
returns any `delta < beta − 1/6` (and `< 1/3`, merger cap),
so the two targets agree up to arbitrarily small exponent
loss, not exactly.  Conditional: `hP(beta)` is open;
neither callback is discharged by this statement alone. -/
theorem bad_density_of_P_eventual_beta {Cp beta : ℝ}
    (hbeta : 1 / 6 < beta)
    (hP : ∃ K₁, ∀ k ≥ K₁, ∃ rOf mOf,
      RowData MinimalChainGlue.c MinimalChainGlue.M k rOf mOf ∧
      (∑ n ∈ Gstar MinimalChainGlue.c MinimalChainGlue.M k,
        ∑ j ∈ Finset.range (mOf n),
        (((D 64 (CollatzConjecture.shortcutStep^[64 * j] (rOf n)))
            ^ 2 - 128 : ℤ) : ℝ))
        ≤ Cp * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ beta) :
    ∃ delta Cb : ℝ, 0 < delta ∧ ∃ K₁, ∀ k ≥ K₁,
      ((badRows MinimalChainGlue.c MinimalChainGlue.M k).card : ℝ)
        ≤ Cb * ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + delta)) := by
  obtain ⟨K₁, hP⟩ := hP
  set delta : ℝ := min (beta - 1 / 6) (1 / 3) / 2 with hdelta_def
  have hmin_pos : 0 < min (beta - 1 / 6) (1 / 3) :=
    lt_min (by linarith) (by norm_num)
  have hdelta_pos : 0 < delta := by rw [hdelta_def]; linarith
  have hdelta_beta : delta < beta - 1 / 6 := by
    have h1 : min (beta - 1 / 6) (1 / 3) ≤ beta - 1 / 6 :=
      min_le_left _ _
    rw [hdelta_def]; linarith
  have hdelta_merger : delta < 1 / 3 := by
    have h1 : min (beta - 1 / 6) (1 / 3) ≤ 1 / 3 := min_le_right _ _
    rw [hdelta_def]; linarith
  refine ⟨delta,
    (512 / 28)
      * (2 * max Cp 0 * (beta - 1 / 6 - delta)⁻¹
        + 2 * (3463
            * max CollatzConjecture.MergerFinite.mergerCmPoly 0)
          * (1 / 3 - delta)⁻¹),
    hdelta_pos, max K₁ (2 ^ 54000), fun k hk => ?_⟩
  have hkK : k ≥ K₁ := le_trans (le_max_left K₁ (2 ^ 54000)) hk
  have hk540 : k ≥ 2 ^ 54000 :=
    le_trans (le_max_right K₁ (2 ^ 54000)) hk
  have hk1 : 1 ≤ k := by
    calc (1 : ℕ) ≤ 2 ^ 54000 :=
          Nat.one_le_pow 54000 2 (by norm_num)
      _ ≤ k := hk540
  obtain ⟨rOf, mOf, hrow, hbound⟩ := hP k hkK
  have hwit := (MinimalChainGlue.witnesses_eventually_54000 k hk540).1
  exact badRows_consumer_beta hk1 hwit.1 hwit.2 hrow
    hdelta_beta hdelta_merger
    (hmerger_witness_poly_54000 k hk540) hbound

end MinimalChainMerged
