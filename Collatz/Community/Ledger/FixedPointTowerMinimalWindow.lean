import Collatz.Community.Ledger.PaidTowerFixedPoint

/-!
# The first-edge cutoff at both original ranks

A least failing binary edge cannot have `4^(2*s+12)` dividing its
lower tower endpoint. This removes the deep fixed-point shadows from the
local test at each original rank without altering its budget or Below.
-/

namespace CollatzConjecture.FixedPointTowerMinimalWindow

open PhysicalBinaryRank
open PhysicalBinaryWindow (Edge Window)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)

open private sparse_paid three_paid profile_of_double
  from Collatz.Community.Ledger.PhysicalBinaryRank

/-- Only the odd, ternary-unit, nonfree crests that could be least failures
are required by this window. Its price and covered predicate are unchanged. -/
def MinimalWindow (P : ℕ → Prop) (den cap : ℕ) (covered : ℕ → Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → den*(2^s*w)≤cap →
    ¬covered (2^s*w) → ¬ 4^(2*s+12) ∣ (3^(s+2)*w-1) → Tower P s w

/-- A covered edge can be recovered from the original rank data and all
strictly smaller positive edges. The latter are in the same window. -/
theorem window_of_minimal {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d cap : ℕ} {covered : ℕ → Prop}
    (recover : ∀ u, 0<u → d*u≤cap → covered u →
      SparseBinaryDiagonal.Earlier P u → Edge P u)
    (test : MinimalWindow P d cap covered) : Window P d cap := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro pu fee
    have smaller : SparseBinaryDiagonal.Earlier P u := fun z zp zu =>
      ih z zu zp ((Nat.mul_le_mul_left d zu.le).trans fee)
    by_cases settled : covered u
    · exact recover u pu fee settled smaller
    by_contra fail
    have first : FirstEdge P u := ⟨pu, fail, smaller⟩
    obtain ⟨_,s,w,form,ow,wu,near,bad⟩ := first_edge_canonical hp first
    have first' : FirstEdge P (2^s*w) := form ▸ first
    exact bad (test s w ow wu near (by rwa [←form]) (by rwa [←form])
      (FixedPointTowerShadow.first_edge_shadow_not_dvd hp first'))

/-- Once the original covered recovery is available, the minimal window is
equivalent to the original window, with no change to the physical cutoff. -/
theorem unit_window_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d cap : ℕ} {covered : ℕ → Prop}
    (recover : ∀ u, 0<u → d*u≤cap → covered u →
      SparseBinaryDiagonal.Earlier P u → Edge P u) :
    UnitWindow P d cap covered ↔ MinimalWindow P d cap covered := by
  constructor
  · intro all s w ow wu near fee fresh _
    exact all s w ow wu near fee fresh
  · intro test s w ow _ _ fee _
    have bank := window_of_minimal hp recover test
    have wp : 0<w := by obtain ⟨j,eq⟩ := ow; omega
    exact (edge_iff_tower hp wp rfl).mp (bank _ (Nat.mul_pos (by positivity) wp) fee)

/-- The minimum-edge form of the literal original sparse unit test. -/
def SparseMinimalTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B →
      MinimalWindow P 2 B (fun u => 196609*(8*u-1)≤B ∨ EarlierSparse B u)

/-- The same restriction at all three native bottom rows, using the
original Three rank and its actual row-dependent caps. -/
def ThreeMinimalTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      MinimalWindow P (threeDen B) (threeCap B) (threeCovered B)

private theorem recover_sparse {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B u : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B)
    (pu : 0<u) (known : 196609*(8*u-1)≤B ∨ EarlierSparse B u)
    (smaller : SparseBinaryDiagonal.Earlier P u) : Edge P u := by
  rcases known with cash|⟨earlier,lt⟩
  · exact sparse_paid hp live below pu (Or.inl cash)
  · have rC : V (2*u)=2*u := TriplingOneFamilySparseRequests.rank_at_sparse earlier
    have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse live
    have profile := profile_of_double earlier
    have gate : Q P (2*u) := below _ (by omega) (by omega) (by rwa [rC,rB])
    exact (physical_substitution hp profile smaller).mp gate

theorem sparse_unit_iff_minimal : SparseUnitTest ↔ SparseMinimalTest := by
  constructor
  · intro test P hp B pos live r4 below s w ow wu near fee fresh _
    exact test P hp B pos live r4 below s w ow wu near fee fresh
  · intro test P hp B pos live r4 below
    exact (unit_window_iff hp (fun _ pu _ covered small =>
      recover_sparse hp live below pu covered small)).mpr (test P hp B pos live r4 below)

theorem three_unit_iff_minimal : ThreeUnitTest ↔ ThreeMinimalTest := by
  constructor
  · intro test P hp B bottom below s w ow wu near fee fresh _
    exact test P hp B bottom below s w ow wu near fee fresh
  · intro test P hp B bottom below
    exact (unit_window_iff hp (fun _ pu _ cash _ =>
      three_paid hp bottom below pu cash)).mpr (test P hp B bottom below)

theorem collatz_iff_sparse_minimal : (∀ n, 0<n → ReachesOne n) ↔ SparseMinimalTest :=
  collatz_iff_sparse_units.trans sparse_unit_iff_minimal

theorem collatz_iff_three_minimal : (∀ n, 0<n → ReachesOne n) ↔ ThreeMinimalTest :=
  collatz_iff_three_units.trans three_unit_iff_minimal

#print axioms window_of_minimal
#print axioms unit_window_iff
#print axioms sparse_unit_iff_minimal
#print axioms three_unit_iff_minimal
#print axioms collatz_iff_sparse_minimal
#print axioms collatz_iff_three_minimal

end CollatzConjecture.FixedPointTowerMinimalWindow
