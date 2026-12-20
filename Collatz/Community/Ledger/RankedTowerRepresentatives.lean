import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Mathlib
import Mathlib.Tactic.Positivity

/-!
# Select an earlier tower representative at the original price

On an unpaid query of grade `s`, any earlier exponent from 2 through
`s+2` can represent the lower arm. The intermediate grades all have
strictly smaller binary prices. Induction recovers every marked edge
there using the same recovery theorem as the original unit window.
-/
namespace CollatzConjecture.RankedTowerRepresentatives
open Function
open PhysicalBinaryRank (Tower UnitWindow EarlierSparse first_edge_canonical edge_iff_tower)
open PhysicalBinaryWindow (Edge Window)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V label_iterate)

open private fill_units sparse_paid three_paid profile_of_double from
  Collatz.Community.Ledger.PhysicalBinaryRank
private abbrev Recover (P : ℕ→Prop) (den cap : ℕ) (covered : ℕ→Prop) : Prop :=
  ∀ u, 0 < u → den*u ≤ cap → covered u → SparseBinaryDiagonal.Earlier P u → Edge P u

private abbrev SparseMarked (B u : ℕ) : Prop := 196609*(8*u-1) ≤ B ∨ EarlierSparse B u

def Representative (P : ℕ→Prop) (s w : ℕ) : Prop :=
  ∃ g : ℕ, 2≤ g ∧ g≤ s+2 ∧ (P (3^g*w-1) ↔ P (3^(s+3)*w-1))

def RepresentativeWindow (P : ℕ→Prop) (den cap : ℕ) (covered : ℕ→Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → den*(2^s*w)≤ cap →
    ¬covered (2^s*w) → Representative P s w

/-- After the smaller binary indices have been paid, all the named
earlier tower values have the label of the current lower arm. -/
theorem earlier_line {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w g : ℕ} (wp : 0< w) (lower : 2≤ g) (upper : g≤ s+2)
    (smaller : SparseBinaryDiagonal.Earlier P (2^s*w)) :
    P (3^g*w-1) ↔ P (3^(s+2)*w-1) := by
  have chain (k : ℕ) (ks : k≤ s) : P (3^2*w-1) ↔ P (3^(k+2)*w-1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have fee : 2^k*w< 2^s*w := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_right (by decide : 1< 2) (by omega)) wp
      have gate := (edge_iff_tower inv wp (s:=k) rfl).mp (smaller _ (by positivity) fee)
      exact (ih (by omega)).trans gate
  obtain ⟨k,rfl⟩ : ∃ k, g=k+2 := ⟨g-2,by omega⟩
  exact (chain k (by omega)).symm.trans (chain s le_rfl)

/-- The individual adjacent query can use every earlier representative
once its smaller indices have been settled. -/
theorem tower_iff_at_representative {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w g : ℕ} (wp : 0< w) (lower : 2≤ g) (upper : g≤ s+2)
    (smaller : SparseBinaryDiagonal.Earlier P (2^s*w)) :
    Tower P s w ↔ (P (3^g*w-1) ↔ P (3^(s+3)*w-1)) := by
  exact iff_congr (earlier_line inv wp lower upper smaller).symm Iff.rfl

private theorem full_of_representatives {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {den cap : ℕ} {covered : ℕ→Prop} (recover : Recover P den cap covered)
    (use : RepresentativeWindow P den cap covered) : Window P den cap := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro up fee
    have smaller : SparseBinaryDiagonal.Earlier P u := fun z zp zu =>
      ih z zu zp ((Nat.mul_le_mul_left den zu.le).trans fee)
    by_cases marked : covered u
    · exact recover u up fee marked smaller
    by_contra failed
    obtain ⟨_,s,w,form,odd,unit,phase,noTower⟩ :=
      first_edge_canonical inv ⟨up,failed,smaller⟩
    obtain ⟨g,low,high,eq⟩ := use s w odd unit phase (form ▸ fee) (form ▸ marked)
    have wp : 0< w := by obtain ⟨r,hr⟩ := odd;omega
    exact noTower ((tower_iff_at_representative inv wp low high (form ▸ smaller)).mpr eq)

theorem unit_iff_representatives {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {den cap : ℕ} {covered : ℕ→Prop} (recover : Recover P den cap covered) :
    UnitWindow P den cap covered ↔ RepresentativeWindow P den cap covered := by
  constructor
  · intro h s w odd unit phase fee fresh
    exact ⟨s+2,by omega,le_rfl,h s w odd unit phase fee fresh⟩
  · intro h s w odd _ _ fee _
    have wp : 0< w := by obtain ⟨r,hr⟩ := odd;omega
    exact (edge_iff_tower inv wp rfl).mp
      (full_of_representatives inv recover h _ (by positivity) fee)

/-- Ordinary endpoint clocks may be chosen independently on both arms. -/
def OrbitRepresentative (P : ℕ→Prop) (s w : ℕ) : Prop :=
  ∃ g i j : ℕ, 2≤ g ∧ g≤ s+2 ∧
    (P (shortcutStep^[i] (3^g*w-1)) ↔ P (shortcutStep^[j] (3^(s+3)*w-1)))

theorem representative_iff_orbit_representative {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {s w : ℕ} :
    Representative P s w ↔ OrbitRepresentative P s w := by
  constructor
  · rintro ⟨g,low,high,eq⟩
    exact ⟨g,0,0,low,high,eq⟩
  · rintro ⟨g,i,j,low,high,eq⟩
    exact ⟨g,low,high,(label_iterate inv i _).trans (eq.trans (label_iterate inv j _).symm)⟩

/-- A literal common ordinary state certifies the selected representative. -/
theorem representative_of_meeting {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w g i j : ℕ} (low : 2≤ g) (high : g≤ s+2)
    (meet : shortcutStep^[i] (3^g*w-1)=shortcutStep^[j] (3^(s+3)*w-1)) :
    Representative P s w := by
  apply (representative_iff_orbit_representative inv).mpr
  exact ⟨g,i,j,low,high,by rw [meet]⟩

theorem sparse_window_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B) :
    UnitWindow P 2 B (SparseMarked B) ↔ RepresentativeWindow P 2 B (SparseMarked B) := by
  apply unit_iff_representatives inv
  intro u up _ known smaller
  rcases known with cash|⟨earlier,lt⟩
  · exact sparse_paid inv live below up (Or.inl cash)
  · have rC : V (2*u)=2*u := TriplingOneFamilySparseRequests.rank_at_sparse earlier
    have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse live
    have profile := profile_of_double earlier
    have gate : Q P (2*u) := below _ (by omega) (by omega) (by rwa [rC,rB])
    exact (PhysicalBinaryRank.physical_substitution inv profile smaller).mp gate

theorem three_window_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bot : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) :
    UnitWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) ↔
    RepresentativeWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) :=
  unit_iff_representatives inv (fun _ up _ cash _ => three_paid inv bot below up cash)

def SparseRepresentatives : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0< B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B → RepresentativeWindow P 2 B (SparseMarked B)

def ThreeRepresentatives : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      RepresentativeWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
        (PhysicalBinaryRank.threeCovered B)

theorem sparse_units_iff : PhysicalBinaryRank.SparseUnitTest ↔ SparseRepresentatives := by
  constructor <;> intro test P inv B pos live residual below
  · exact (sparse_window_iff inv live below).mp (test P inv B pos live residual below)
  · exact (sparse_window_iff inv live below).mpr (test P inv B pos live residual below)

theorem three_units_iff : PhysicalBinaryRank.ThreeUnitTest ↔ ThreeRepresentatives := by
  constructor <;> intro test P inv B bottom below
  · exact (three_window_iff inv bottom below).mp (test P inv B bottom below)
  · exact (three_window_iff inv bottom below).mpr (test P inv B bottom below)

theorem collatz_iff_sparse_representatives : (∀ n, 0< n → ReachesOne n) ↔ SparseRepresentatives :=
  PhysicalBinaryRank.collatz_iff_sparse_units.trans sparse_units_iff

theorem collatz_iff_three_representatives : (∀ n, 0< n → ReachesOne n) ↔ ThreeRepresentatives :=
  PhysicalBinaryRank.collatz_iff_three_units.trans three_units_iff

#print axioms earlier_line
#print axioms tower_iff_at_representative
#print axioms unit_iff_representatives
#print axioms representative_iff_orbit_representative
#print axioms representative_of_meeting
#print axioms sparse_window_iff
#print axioms three_window_iff
#print axioms collatz_iff_sparse_representatives
#print axioms collatz_iff_three_representatives
end CollatzConjecture.RankedTowerRepresentatives
