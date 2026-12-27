import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Never-set compactness criterion, abstract core (part
`lean-377c7849ff10`, asked for by tcejvan19).

Plain statement: let `Open d` be a decreasing sequence of closed
(clopen) subsets of a compact space -- the model case is the set of
2-adic parameters still open at depth `d`, a finite union of residue
cylinders in `Z2` -- and let `Never = ⋂ d, Open d` be the parameters
open at every depth.  If some `Open d` is empty then `Never` is
empty, trivially.  The content is the converse, which is exactly
compactness (finite branching / König's lemma in topological form):
if every `Open d` is nonempty then `Never` is nonempty.  Hence, with
`R d` any count satisfying `R d = 0 ↔ Open d = ∅`,

  `Never = ∅ ↔ ∃ d, R d = 0`.

So a falling open share `R d / 2^d` can hide a surviving branch:
mass tending to `0` does not imply extinction, and extinction is
equivalent to the count actually hitting `0` at some finite depth.
The mass sequence is antitone under the branching bound
`R (d+1) ≤ 2 * R d`, hence converges to its infimum; if `Never` is
empty the mass is eventually exactly `0`.

This is verification/formalization of the abstract criterion, not a
new mechanism.  Explicit remaining links, not proved here:
identification of `Open d` with the actual open residue classes of a
named family (e.g. ray 29) in `Z2`, closedness/clopenness and
decreasingness there, `R d` as the literal open-class count, and any
composition toward `Remaining`, `noDivergentOrbit`, or
`noNontrivialCycle`.  Neither callback is discharged.
-/

open Filter Topology

namespace NeverSetCompactness

variable {α : Type*} [TopologicalSpace α] [CompactSpace α]
variable {Open : ℕ → Set α}

/-- The never set: parameters open at every depth. -/
def Never (Open : ℕ → Set α) : Set α := ⋂ d, Open d

/-- Compactness direction: decreasing nonempty closed sets in a
compact space have nonempty intersection.  Decreasingness is stated
in the one-step form `Open (d+1) ⊆ Open d`. -/
theorem never_nonempty (hdec : ∀ d, Open (d + 1) ⊆ Open d)
    (hne : ∀ d, (Open d).Nonempty) (hclosed : ∀ d, IsClosed (Open d)) :
    (Never Open).Nonempty := by
  unfold Never
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Open hdec hne (hclosed 0).isCompact hclosed

/-- The criterion: for decreasing closed sets in a compact space,
the never set is empty iff some stage is already empty. -/
theorem never_eq_empty_iff (hdec : ∀ d, Open (d + 1) ⊆ Open d)
    (hclosed : ∀ d, IsClosed (Open d)) :
    Never Open = ∅ ↔ ∃ d, Open d = ∅ := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hne : ∀ d, (Open d).Nonempty := hcon
    obtain ⟨x, hx⟩ := never_nonempty hdec hne hclosed
    rw [h] at hx
    exact absurd hx (Set.notMem_empty x)
  · rintro ⟨d, hd⟩
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have : x ∈ Open d := Set.mem_iInter.mp hx d
    rw [hd] at this
    exact absurd this (Set.notMem_empty x)

/-- Count form: if `R d = 0 ↔ Open d = ∅` for every depth, then
extinction of the never set is equivalent to the open count hitting
zero at some finite depth.  In particular `R d > 0` for all `d`
implies a surviving branch exists, however fast the open share
falls. -/
theorem never_eq_empty_iff_count (R : ℕ → ℕ)
    (hR : ∀ d, R d = 0 ↔ Open d = ∅)
    (hdec : ∀ d, Open (d + 1) ⊆ Open d)
    (hclosed : ∀ d, IsClosed (Open d)) :
    Never Open = ∅ ↔ ∃ d, R d = 0 := by
  rw [never_eq_empty_iff hdec hclosed]
  exact exists_congr fun d => (hR d).symm

/-- Surviving-branch form: positive open count at every depth gives
a point of the never set. -/
theorem exists_never_of_count_pos (R : ℕ → ℕ)
    (hR : ∀ d, R d = 0 ↔ Open d = ∅)
    (hdec : ∀ d, Open (d + 1) ⊆ Open d)
    (hclosed : ∀ d, IsClosed (Open d))
    (hpos : ∀ d, 0 < R d) :
    ∃ x, ∀ d, x ∈ Open d := by
  have hne : ∀ d, (Open d).Nonempty := by
    intro d
    rw [Set.nonempty_iff_ne_empty]
    intro hd
    have h0 := (hR d).mpr hd
    have hp := hpos d
    omega
  obtain ⟨x, hx⟩ := never_nonempty hdec hne hclosed
  exact ⟨x, fun d => Set.mem_iInter.mp hx d⟩

/-- Open share (mass) at depth `d`: `R d / 2^d`. -/
noncomputable def mass (R : ℕ → ℕ) (d : ℕ) : ℝ := (R d : ℝ) / (2 : ℝ) ^ d

/-- Under the binary branching bound `R (d+1) ≤ 2 * R d` (each open
class at depth `d` has at most two children), the open share is
antitone. -/
theorem mass_antitone (R : ℕ → ℕ) (hbranch : ∀ d, R (d + 1) ≤ 2 * R d) :
    Antitone (mass R) := by
  apply antitone_nat_of_succ_le
  intro d
  unfold mass
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have hle : (R (d + 1) : ℝ) ≤ 2 * R d := by exact_mod_cast hbranch d
  rw [pow_succ]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ d * 2) h2]
  calc (R (d + 1) : ℝ) * 2 ^ d ≤ (2 * R d) * 2 ^ d :=
        mul_le_mul_of_nonneg_right hle h2.le
    _ = R d * (2 ^ d * 2) := by ring

/-- The open share converges to its infimum (it is antitone and
bounded below by `0`).  The limit may be `0` with `Never` nonempty;
mass decay alone is not extinction. -/
theorem mass_tendsto (R : ℕ → ℕ) (hbranch : ∀ d, R (d + 1) ≤ 2 * R d) :
    Tendsto (mass R) atTop (𝓝 (⨅ d, mass R d)) := by
  apply tendsto_atTop_ciInf (mass_antitone R hbranch)
  refine ⟨0, ?_⟩
  rintro _ ⟨d, rfl⟩
  unfold mass
  positivity

/-- If the never set is empty, the count hits zero at some depth and
the open share is eventually exactly `0` -- extinction is a finite
event, not merely a limit. -/
theorem mass_eventually_zero (R : ℕ → ℕ)
    (hR : ∀ d, R d = 0 ↔ Open d = ∅)
    (hdec : ∀ d, Open (d + 1) ⊆ Open d)
    (hclosed : ∀ d, IsClosed (Open d))
    (hbranch : ∀ d, R (d + 1) ≤ 2 * R d)
    (hempty : Never Open = ∅) :
    ∀ᶠ d in atTop, mass R d = 0 := by
  obtain ⟨d₀, hd₀⟩ :=
    (never_eq_empty_iff_count R hR hdec hclosed).mp hempty
  filter_upwards [eventually_ge_atTop d₀] with d hd
  -- Once the count is zero, branching keeps it zero.
  have hzero : ∀ k, R (d₀ + k) = 0 := by
    intro k
    induction k with
    | zero => simpa using hd₀
    | succ k ih =>
      have := hbranch (d₀ + k)
      rw [show d₀ + (k + 1) = (d₀ + k) + 1 by ring]
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold mass
  rw [hzero k]
  simp

end NeverSetCompactness

#print axioms NeverSetCompactness.never_nonempty
#print axioms NeverSetCompactness.never_eq_empty_iff
#print axioms NeverSetCompactness.never_eq_empty_iff_count
#print axioms NeverSetCompactness.exists_never_of_count_pos
#print axioms NeverSetCompactness.mass_antitone
#print axioms NeverSetCompactness.mass_tendsto
#print axioms NeverSetCompactness.mass_eventually_zero
