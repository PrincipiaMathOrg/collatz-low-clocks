import Collatz.Community.Ledger.SameCofactorTowerGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Gap-three queries at the original sparse and Three prices

Keep the adjacent tests at grades zero and one. At every later unpaid
grade, replace the adjacent comparison by the same-cofactor gap from
exponent `s` to exponent `s+3`. Its price is the current `2^s*w`.
The adjacent predecessor has one quarter of this price. Strong price
induction pays that predecessor even if its own query was marked.
-/
namespace CollatzConjecture.RankedThreeGapWindow

open PhysicalBinaryRank (Tower UnitWindow EarlierSparse FirstEdge first_edge_canonical edge_iff_tower)
open PhysicalBinaryWindow (Edge Window)
open SameCofactorTowerGap (Gap)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)

open private free from Collatz.Community.Ledger.SameCofactorTowerGap
open private fill_units sparse_paid three_paid profile_of_double from
  Collatz.Community.Ledger.PhysicalBinaryRank

/-- Same domain, cutoff and marked queries as the original unit window. -/
def GapWindow (P : ℕ→Prop) (den cap : ℕ) (covered : ℕ→Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → den*(2^s*w)≤ cap →
    ¬covered (2^s*w) → (if s< 2 then Tower P s w else Gap P s 3 w)

private theorem comparison_logic {A B C D : Prop} (mid : B ↔ C) :
    (A ↔ D) ↔ ((A ↔ B) ↔ (C ↔ D)) := by
  classical
  tauto

/-- The gap-three query is exactly the agreement of the two adjacent
comparisons, with an ordinary middle edge. -/
theorem gap_iff_tower_agreement {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w : ℕ} (grade : 2≤ s) (phase : (3^s*w)%4=1) :
    Gap P s 3 w ↔ (Tower P (s-2) w ↔ Tower P s w) := by
  have next : 3^(s+1)*w=3*(3^s*w) := by rw [pow_succ];ring
  have join := free inv (g:=s+1) (w:=w) (by rw [next];omega)
  unfold Gap at join ⊢
  unfold Tower
  rw [show s-2+2=s by omega,show s-2+3=s+1 by omega]
  exact comparison_logic join

private theorem quarter {s w : ℕ} (grade : 2≤ s) :
    2^s*w=4*(2^(s-2)*w) := by
  calc
    2^s*w = 2^((s-2)+2)*w := by rw [Nat.sub_add_cancel grade]
    _ = 4*(2^(s-2)*w) := by rw [pow_add];ring

private abbrev Recover (P : ℕ→Prop) (d cap : ℕ) (covered : ℕ→Prop) : Prop :=
  ∀ u, 0< u → d*u≤ cap → covered u → SparseBinaryDiagonal.Earlier P u → Edge P u

private theorem of_full_window {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {d cap : ℕ} {covered : ℕ→Prop} (full : Window P d cap) : GapWindow P d cap covered := by
  intro s w odd _ phase fee _
  have wp : 0< w := by obtain ⟨r,e⟩ := odd;omega
  have now := (edge_iff_tower inv wp rfl).mp (full _ (by positivity) fee)
  by_cases seed : s< 2
  · simpa only [ite_eq_left seed] using now
  · have grade : 2≤ s := by omega
    have lower : 2^(s-2)*w≤ 2^s*w := by rw [quarter (w:=w) grade];omega
    have old := (edge_iff_tower inv wp rfl).mp
      (full _ (by positivity) ((Nat.mul_le_mul_left d lower).trans fee))
    rw [ite_eq_right seed]
    exact (gap_iff_tower_agreement inv grade phase).mpr (iff_of_true old now)

private theorem to_full_window {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {d cap : ℕ} {covered : ℕ→Prop} (recover : Recover P d cap covered)
    (test : GapWindow P d cap covered) : Window P d cap := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro up fee
    have smaller : SparseBinaryDiagonal.Earlier P u := fun z zp zu =>
      ih z zu zp ((Nat.mul_le_mul_left d zu.le).trans fee)
    by_cases marked : covered u
    · exact recover u up fee marked smaller
    by_contra fail
    obtain ⟨_,s,w,form,odd,unit,phase,noTower⟩ :=
      first_edge_canonical inv ⟨up,fail,smaller⟩
    have raw := test s w odd unit phase (form ▸ fee) (form ▸ marked)
    by_cases seed : s< 2
    · exact noTower (by simpa only [ite_eq_left seed] using raw)
    · have grade : 2≤ s := by omega
      have wp : 0< w := by obtain ⟨r,e⟩ := odd;omega
      have earlierPos : 0< 2^(s-2)*w := by positivity
      have earlierLt : 2^(s-2)*w< u := by rw [form,quarter (w:=w) grade];omega
      have old := (edge_iff_tower inv wp rfl).mp (smaller _ earlierPos earlierLt)
      rw [ite_eq_right seed] at raw
      exact noTower (((gap_iff_tower_agreement inv grade phase).mp raw).mp old)

/-- Exact local equivalence once marked query recovery has its actual
strictly smaller binary hypotheses. -/
theorem unit_iff_gap {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {d cap : ℕ} {covered : ℕ→Prop} (recover : Recover P d cap covered) :
    UnitWindow P d cap covered ↔ GapWindow P d cap covered := by
  constructor
  · intro unit
    exact of_full_window inv (fill_units inv recover unit)
  · intro gap s w odd _ _ fee _
    have wp : 0< w := by obtain ⟨r,e⟩ := odd;omega
    exact (edge_iff_tower inv wp rfl).mp (to_full_window inv recover gap _ (by positivity) fee)

private abbrev SparseMarked (B u : ℕ) : Prop := 196609*(8*u-1)≤ B ∨ EarlierSparse B u

/-- At a literal sparse parent, recovery uses its genuine earlier-parent
comparison and the existing binary diagonal, or the literal cash bound. -/
theorem sparse_window_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B) :
    UnitWindow P 2 B (SparseMarked B) ↔ GapWindow P 2 B (SparseMarked B) := by
  apply unit_iff_gap inv
  intro u up _ known smaller
  rcases known with cash|⟨earlier,lt⟩
  · exact sparse_paid inv live below up (Or.inl cash)
  · have rC : V (2*u)=2*u := TriplingOneFamilySparseRequests.rank_at_sparse earlier
    have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse live
    have profile := profile_of_double earlier
    have gate : Q P (2*u) := below _ (by omega) (by omega) (by rwa [rC,rB])
    exact (PhysicalBinaryRank.physical_substitution inv profile smaller).mp gate

/-- The native Three rank uses its literal 1024-window payment. -/
theorem three_window_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bot : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) :
    UnitWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) ↔
    GapWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) :=
  unit_iff_gap inv (fun _ up _ cash _ => three_paid inv bot below up cash)

def SparseGapThree : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0< B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B → GapWindow P 2 B (SparseMarked B)

def ThreeGapThree : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      GapWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
        (PhysicalBinaryRank.threeCovered B)

theorem sparse_units_iff : PhysicalBinaryRank.SparseUnitTest ↔ SparseGapThree := by
  constructor <;> intro test P inv B pos live residual below
  · exact (sparse_window_iff inv live below).mp (test P inv B pos live residual below)
  · exact (sparse_window_iff inv live below).mpr (test P inv B pos live residual below)

theorem three_units_iff : PhysicalBinaryRank.ThreeUnitTest ↔ ThreeGapThree := by
  constructor <;> intro test P inv B bottom below
  · exact (three_window_iff inv bottom below).mp (test P inv B bottom below)
  · exact (three_window_iff inv bottom below).mpr (test P inv B bottom below)

theorem collatz_iff_sparse_gap_three : (∀ n, 0< n → ReachesOne n) ↔ SparseGapThree :=
  PhysicalBinaryRank.collatz_iff_sparse_units.trans sparse_units_iff

theorem collatz_iff_three_gap_three : (∀ n, 0< n → ReachesOne n) ↔ ThreeGapThree :=
  PhysicalBinaryRank.collatz_iff_three_units.trans three_units_iff

#print axioms gap_iff_tower_agreement
#print axioms unit_iff_gap
#print axioms sparse_window_iff
#print axioms three_window_iff
#print axioms collatz_iff_sparse_gap_three
#print axioms collatz_iff_three_gap_three
end CollatzConjecture.RankedThreeGapWindow
