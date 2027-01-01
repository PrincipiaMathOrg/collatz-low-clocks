import Collatz.Community.Ledger.SecondaryComparisonForms
import Collatz.Community.Ledger.OriginalSparseR4Components
import Collatz.Community.Ledger.OriginalSparsePhaseZeroResidual

/-!
The tower family of findings n-d0209f2523, restricted to positive endpoints.
Its zero-side instances give an exact reindexing of the entire original
Residual4 problem, with no change to its Below or its sparse parent domain.
`TowerJumpIsCollatz` gives a separate strength proof using the jump side.
-/
namespace CollatzConjecture.OriginalSparseTowerZero

open Function TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseComponentSeparation (BoundedOutsideOne)
open TriplingFullHorizonResidual (Residual4)

abbrev node (g w : ℕ) : ℕ := 3^g*w-1

def comparison (P : ℕ → Prop) (g w z : ℕ) : Prop := P (node g w) ↔ P z

/-- The cross-block jump at a tower coordinate `3^g*w = 4*y+1`. -/
def Jump (P : ℕ → Prop) : Prop :=
  ∀ g w, w%2=1 → (3^g*w)%4=1 → 5≤3^g*w → comparison P g w (node (g+1) w)

/-- The tower-to-dyadic instances with coefficients one and nine. -/
def Dyad (P : ℕ → Prop) : Prop :=
  ∀ g w c k, w%2=1 → 0<node g w → (c=1 ∨ c=9) → comparison P g w (1+c*2^k*w)

/-- The tower-to-base instance. Both points are required to be positive. -/
def Zero (P : ℕ → Prop) : Prop :=
  ∀ g w, w%2=1 → 0<node g w → comparison P g w w

/-- The full positive tower family stated in n-d0209f2523. -/
def Full : Prop := ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Jump P ∧ Dyad P ∧ Zero P

/-- One original gate in its binary normal form. The exponent counts the
actual initial halving depth of `B`. -/
theorem gate_iff_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B a w : ℕ} (odd : w%2=1) (form : B=2^a*w) :
    Q P B ↔ comparison P (a+2) w w := by
  change (P B↔P (9*B-1)) ↔ (P (3^(a+2)*w-1)↔P w)
  exact (SecondaryComparisonForms.Q_of_dyadic hp odd form).trans iff_comm

/-- Every actual parent in original `S` has exactly one initial halving. -/
theorem original_gate_iff_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (sB : Sparse B) : Q P B ↔ comparison P 3 (B/2) (B/2) := by
  have form := TriplingSparsePivotWallet.sparse_index sB
  change B=10+144*(B/144) at form
  have odd : (B/2)%2=1 := by omega
  have dyadic : B=2^1*(B/2) := by norm_num; omega
  exact gate_iff_zero hp odd dyadic

/-- The exact tower subdomain corresponding to the entire historical R4
obligation, with its original local hypothesis unchanged. -/
def ResidualZero : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ B, 0<B → Sparse B → Residual4 B → TriplingAgreementBelowWith V P B →
      comparison P 3 (B/2) (B/2)

theorem residual_step_iff_zero : OneFamilyResidual.StepOn Residual4 ↔ ResidualZero := by
  constructor
  · intro step P hp B pos sB res below
    exact (original_gate_iff_zero hp sB).mp (step P hp B pos sB res below)
  · intro towers P hp B pos sB res below
    exact (original_gate_iff_zero hp sB).mpr (towers P hp B pos sB res below)

/-- The restricted zero-side tower question is exactly the conjecture. -/
theorem collatz_iff_residual_zero :
    (∀ n, 0<n → ReachesOne n) ↔ ResidualZero :=
  TriplingFullHorizonResidual.r4_iff_collatz.trans residual_step_iff_zero

/-- Zero-side tower instances alone imply the actual residual at the same rank. -/
theorem zero_implies_residual (all : ∀ P : ℕ → Prop,
    (∀ n, P n ↔ P (shortcutStep n)) → Zero P) : ResidualZero := by
  intro P hp B _ sB _ _
  have form := TriplingSparsePivotWallet.sparse_index sB
  change B=10+144*(B/144) at form
  have odd : (B/2)%2=1 := by omega
  have pos : 0<node 3 (B/2) := by norm_num [node]; omega
  exact all P hp 3 (B/2) odd pos

private theorem labels_of_collatz (h : ∀ n, 0<n → ReachesOne n)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (px : 0<x) (py : 0<y) : P x ↔ P y := by
  obtain ⟨a, ha⟩ := (reachesOne_iff_shortcut x).mp (h x px)
  obtain ⟨b, hb⟩ := (reachesOne_iff_shortcut y).mp (h y py)
  have left := label_iterate hp a x
  have right := label_iterate hp b y
  rw [ha] at left
  rw [hb] at right
  exact left.trans right.symm

/-- Even the unrestricted positive zero-side family, without any jump or
dyadic premise, is equivalent to the conjecture. -/
theorem collatz_iff_zero : (∀ n, 0<n → ReachesOne n) ↔
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Zero P := by
  constructor
  · intro h P hp g w odd pos
    exact labels_of_collatz h hp pos (by omega)
  · intro all
    exact collatz_iff_residual_zero.mpr (zero_implies_residual all)

/-- The full stated tower family has precisely the same strength as the conjecture. -/
theorem collatz_iff_full : (∀ n, 0<n → ReachesOne n) ↔ Full := by
  constructor
  · intro h P hp
    refine ⟨?_,?_,collatz_iff_zero.mp h P hp⟩
    · intro g w _ _ large
      have grow : 3^(g+1)*w=3*(3^g*w) := by rw [pow_succ]; ring
      exact labels_of_collatz h hp (by dsimp [node]; omega) (by dsimp [node]; rw [grow]; omega)
    · intro g w c k _ pos _
      exact labels_of_collatz h hp pos (by omega)
  · intro all
    exact collatz_iff_zero.mpr (fun P hp => (all P hp).2.2)

/-- For a single invariant label, the historical residual is exactly the
same positive tower-to-base parameter domain. -/
theorem r4_labels_iff_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ B, 0<B → Sparse B → Residual4 B → Q P B) ↔
      ∀ B, 0<B → Sparse B → Residual4 B → comparison P 3 (B/2) (B/2) := by
  constructor
  · intro gates B pos sB r4
    exact (original_gate_iff_zero hp sB).mp (gates B pos sB r4)
  · intro towers B pos sB r4
    exact (original_gate_iff_zero hp sB).mpr (towers B pos sB r4)

private theorem empty_step : OneFamilyResidual.StepOn (fun _ => False) :=
  fun _ _ _ _ _ impossible _ => impossible.elim

private theorem bounded_step (n : ℕ) : HasBoundedOrbit n ↔ HasBoundedOrbit (shortcutStep n) :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0)
    (n := n) (r := shortcutStep n) (by simp)

/-- The original R4 divergence comparison has the same tower-to-base parameters. -/
theorem noDivergentOrbit_iff_zero : NoDivergentOrbit ↔
    ∀ B, 0<B → Sparse B → Residual4 B → comparison HasBoundedOrbit 3 (B/2) (B/2) := by
  have branch : NoDivergentOrbit ↔
      ∀ B, 0<B → Sparse B → Residual4 B → Q HasBoundedOrbit B := by
    simpa using OriginalSparseR4Components.noDivergentOrbit_iff_r4_except empty_step
  exact branch.trans (r4_labels_iff_zero bounded_step)

/-- The cycle comparison has the same tower parameters and uses its own label. -/
theorem noNontrivialCycle_iff_zero : NoNontrivialCycle ↔
    ∀ B, 0<B → Sparse B → Residual4 B → comparison BoundedOutsideOne 3 (B/2) (B/2) := by
  have branch : NoNontrivialCycle ↔
      ∀ B, 0<B → Sparse B → Residual4 B → Q BoundedOutsideOne B := by
    simpa using OriginalSparseR4Components.noNontrivialCycle_iff_r4_except empty_step
  exact branch.trans (r4_labels_iff_zero (fun n =>
    and_congr (bounded_step n) (not_congr (reachesOne_shortcut_invariant n))))

/-- The actual phase-zero comparison is the jump at `g=k-1` of the
same tower family. The preceding paid-side reduction keeps original Below. -/
theorem phase_zero_iff_jump {t k q s : ℕ}
    (h : OriginalSparsePhaseZeroResidual.PhaseZero t k q s)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (OriginalSparsePhaseZeroResidual.parentAt t)) :
    Q P (OriginalSparsePhaseZeroResidual.parentAt t) ↔ comparison P (k-1) q (node k q) := by
  have shape := h.smallerSide
  have hx : (3^(k-1)*q)%4=1 := by omega
  have ends := AdjacentMergeRow18717.split_tail (3^(k-1)*q) hx
  have pow : 3^k*q=3*(3^(k-1)*q) := by
    conv_lhs => rw [show k=(k-1)+1 by have := h.length; omega,pow_succ]
    ring
  have l := label_iterate hp 2 (node (k-1) q)
  have r := label_iterate hp 2 (node k q)
  change P (node (k-1) q) ↔ P (shortcutStep^[2] (3^(k-1)*q-1)) at l
  change P (node k q) ↔ P (shortcutStep^[2] (3^k*q-1)) at r
  rw [ends.1,show (3^(k-1)*q-1)/4=s by omega] at l
  rw [pow,ends.2,show (3^(k-1)*q-1)/4=s by omega] at r
  exact (OriginalSparsePhaseZeroResidual.original_callback h hp below).2.trans
    ⟨fun eq => l.trans (eq.trans r.symm),fun eq => l.symm.trans (eq.trans r)⟩

#print axioms original_gate_iff_zero
#print axioms residual_step_iff_zero
#print axioms collatz_iff_residual_zero
#print axioms collatz_iff_zero
#print axioms collatz_iff_full
#print axioms noDivergentOrbit_iff_zero
#print axioms noNontrivialCycle_iff_zero
#print axioms phase_zero_iff_jump

end CollatzConjecture.OriginalSparseTowerZero
