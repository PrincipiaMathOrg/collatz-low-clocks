import Collatz.Community.Ledger.RankedTowerRepresentatives
import Collatz.Community.Ledger.UniversalDistinctTowerMerger
import Mathlib.Data.Nat.Size

/-!
# A finite ordinary meeting test at the original binary price

At price `2^s*w`, check the first `Nat.size (2^s*w)` ordinary steps
from each admissible lower representative and from the upper arm. A common
state certifies the representative. The original strict induction supplies
the comparisons that connect it to the adjacent lower arm.
-/

namespace CollatzConjecture.PrefixClockRankedWindow

open Function
open PhysicalBinaryRank (EarlierSparse Tower UnitWindow threeDen threeCap threeCovered)
open RankedTowerRepresentatives (Representative RepresentativeWindow representative_of_meeting)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)

/-- Both ordinary clocks, including zero and the final clock, are tested. -/
def prefixHit (s w : ℕ) : Bool :=
  let clocks := List.range (Nat.size (2^s*w)+1)
  let upper := clocks.map (fun j => shortcutStep^[j] (3^(s+3)*w-1))
  (List.range (s+1)).any fun d =>
    clocks.any fun i => upper.contains (shortcutStep^[i] (3^(d+2)*w-1))

theorem prefixHit_iff (s w : ℕ) : prefixHit s w = true ↔
    ∃ g i j : ℕ, 2 ≤ g ∧ g ≤ s+2 ∧
      i ≤ Nat.size (2^s*w) ∧ j ≤ Nat.size (2^s*w) ∧
      shortcutStep^[i] (3^g*w-1) = shortcutStep^[j] (3^(s+3)*w-1) := by
  simp only [prefixHit, List.any_eq_true, List.mem_range, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨d,hd,i,hi,j,hj,meet⟩
    exact ⟨d+2,i,j,by omega,by omega,by omega,by omega,meet.symm⟩
  · rintro ⟨g,i,j,low,high,hi,hj,meet⟩
    refine ⟨g-2,by omega,i,by omega,j,by omega,?_⟩
    rw [Nat.sub_add_cancel low]
    exact meet.symm

theorem hit_of_meeting {s w g i j : ℕ} (low : 2 ≤ g) (high : g ≤ s+2)
    (left : i ≤ Nat.size (2^s*w)) (right : j ≤ Nat.size (2^s*w))
    (meet : shortcutStep^[i] (3^g*w-1) = shortcutStep^[j] (3^(s+3)*w-1)) :
    prefixHit s w = true :=
  (prefixHit_iff s w).mpr ⟨g,i,j,low,high,left,right,meet⟩

theorem hit_of_adjacent_meeting {s w k : ℕ} (clock : k ≤ Nat.size (2^s*w))
    (meet : shortcutStep^[k] (3^(s+2)*w-1) = shortcutStep^[k] (3^(s+3)*w-1)) :
    prefixHit s w = true :=
  hit_of_meeting (by omega) le_rfl clock clock meet

theorem representative_of_hit {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w : ℕ} (hit : prefixHit s w = true) : Representative P s w := by
  obtain ⟨g,i,j,low,high,_,_,meet⟩ := (prefixHit_iff s w).mp hit
  exact representative_of_meeting inv low high meet

/-- The original domain and price, with a query required only after a miss. -/
def RemainingWindow (claim : ℕ → ℕ → Prop) (den cap : ℕ) (covered : ℕ → Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → den*(2^s*w)≤ cap →
    ¬covered (2^s*w) → prefixHit s w = false → claim s w

theorem representative_window_iff_remaining {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {den cap : ℕ} {covered : ℕ → Prop} :
    RepresentativeWindow P den cap covered ↔ RemainingWindow (Representative P) den cap covered := by
  constructor
  · intro full s w odd unit phase price fresh _
    exact full s w odd unit phase price fresh
  · intro remaining s w odd unit phase price fresh
    cases test : prefixHit s w with
    | false => exact remaining s w odd unit phase price fresh test
    | true => exact representative_of_hit inv test

private theorem unit_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {den cap : ℕ} {covered : ℕ → Prop}
    (original : UnitWindow P den cap covered ↔ RepresentativeWindow P den cap covered) :
    UnitWindow P den cap covered ↔ RemainingWindow (Tower P) den cap covered := by
  constructor
  · intro full s w odd unit phase price fresh _
    exact full s w odd unit phase price fresh
  · intro remaining
    apply original.mpr
    apply (representative_window_iff_remaining inv).mpr
    intro s w odd unit phase price fresh miss
    exact ⟨s+2,by omega,le_rfl,remaining s w odd unit phase price fresh miss⟩

private abbrev SparseMarked (B u : ℕ) : Prop := 196609*(8*u-1) ≤ B ∨ EarlierSparse B u

theorem sparse_window_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B) :
    UnitWindow P 2 B (SparseMarked B) ↔ RemainingWindow (Tower P) 2 B (SparseMarked B) :=
  unit_iff_remaining inv (RankedTowerRepresentatives.sparse_window_iff inv live below)

theorem sparse_window_iff_representatives {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (live : S B) (below : TriplingAgreementBelowWith V P B) :
    UnitWindow P 2 B (SparseMarked B) ↔ RemainingWindow (Representative P) 2 B (SparseMarked B) :=
  (RankedTowerRepresentatives.sparse_window_iff inv live below).trans
    (representative_window_iff_remaining inv)

theorem three_window_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bottom : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) :
    UnitWindow P (threeDen B) (threeCap B) (threeCovered B) ↔
      RemainingWindow (Tower P) (threeDen B) (threeCap B) (threeCovered B) :=
  unit_iff_remaining inv (RankedTowerRepresentatives.three_window_iff inv bottom below)

theorem three_window_iff_representatives {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (bottom : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) :
    UnitWindow P (threeDen B) (threeCap B) (threeCovered B) ↔
      RemainingWindow (Representative P) (threeDen B) (threeCap B) (threeCovered B) :=
  (RankedTowerRepresentatives.three_window_iff inv bottom below).trans
    (representative_window_iff_remaining inv)

def SparsePrefixTest (claim : (ℕ → Prop) → ℕ → ℕ → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B → RemainingWindow (claim P) 2 B (SparseMarked B)

def ThreePrefixTest (claim : (ℕ → Prop) → ℕ → ℕ → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      RemainingWindow (claim P) (threeDen B) (threeCap B) (threeCovered B)

theorem sparse_units_iff_prefix : PhysicalBinaryRank.SparseUnitTest ↔ SparsePrefixTest Tower := by
  constructor <;> intro test P inv B pos live residual below
  · exact (sparse_window_iff inv live below).mp (test P inv B pos live residual below)
  · exact (sparse_window_iff inv live below).mpr (test P inv B pos live residual below)

theorem sparse_units_iff_prefix_representatives :
    PhysicalBinaryRank.SparseUnitTest ↔ SparsePrefixTest Representative := by
  constructor <;> intro test P inv B pos live residual below
  · exact (sparse_window_iff_representatives inv live below).mp (test P inv B pos live residual below)
  · exact (sparse_window_iff_representatives inv live below).mpr (test P inv B pos live residual below)

theorem three_units_iff_prefix : PhysicalBinaryRank.ThreeUnitTest ↔ ThreePrefixTest Tower := by
  constructor <;> intro test P inv B bottom below
  · exact (three_window_iff inv bottom below).mp (test P inv B bottom below)
  · exact (three_window_iff inv bottom below).mpr (test P inv B bottom below)

theorem three_units_iff_prefix_representatives :
    PhysicalBinaryRank.ThreeUnitTest ↔ ThreePrefixTest Representative := by
  constructor <;> intro test P inv B bottom below
  · exact (three_window_iff_representatives inv bottom below).mp (test P inv B bottom below)
  · exact (three_window_iff_representatives inv bottom below).mpr (test P inv B bottom below)

theorem collatz_iff_sparse_prefix : (∀ n, 0 < n → ReachesOne n) ↔ SparsePrefixTest Tower :=
  PhysicalBinaryRank.collatz_iff_sparse_units.trans sparse_units_iff_prefix

theorem collatz_iff_three_prefix : (∀ n, 0 < n → ReachesOne n) ↔ ThreePrefixTest Tower :=
  PhysicalBinaryRank.collatz_iff_three_units.trans three_units_iff_prefix

#print axioms prefixHit_iff
#print axioms hit_of_adjacent_meeting
#print axioms sparse_window_iff
#print axioms sparse_window_iff_representatives
#print axioms three_window_iff
#print axioms three_window_iff_representatives
#print axioms sparse_units_iff_prefix
#print axioms sparse_units_iff_prefix_representatives
#print axioms three_units_iff_prefix
#print axioms three_units_iff_prefix_representatives
#print axioms collatz_iff_sparse_prefix
#print axioms collatz_iff_three_prefix

end CollatzConjecture.PrefixClockRankedWindow

namespace CollatzConjecture.PrefixClockRankedWindow

open Function
open PhysicalBinaryRank (EarlierSparse threeDen threeCap threeCovered)
open TriplingMersenneSupport (S)
open TriplingNineStackedThree (Bottom)

/-- For every fixed odd ternary unit, the executable prefix test deletes
queries at arbitrarily high grades in each original wallet. The selected
adjacent arms still have no common visit at the prescribed earlier clocks. -/
theorem cofinal_literal_hits {w : ℕ} (odd : Odd w) (unit : w%3 ≠ 0) (h H : ℕ) :
    ∃ s > H, prefixHit s w = true ∧ (3^s*w)%4=1 ∧
      (∀ i ≤ 35+10*h, ∀ j ≤ 35+10*h,
        shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
      (∃ B, S B ∧ B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
        ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w))) ∧
      ∃ b224 b303 b314, b224%288=244 ∧ b303%144=91 ∧ b314%288=82 ∧
        b224 < 4*(2^s*w)+288 ∧ b303 < (2^s*w+1)/2+144 ∧ b314 < 2*(2^s*w)+288 ∧
        ∀ B ∈ [b224,b303,b314], Bottom B ∧ threeDen B*(2^s*w) ≤ threeCap B ∧
          ¬threeCovered B (2^s*w) := by
  obtain ⟨s,large,clock,time,phase,apart,meet,_,sparse,native⟩ :=
    UniversalDistinctTowerMerger.fixed_odd_unit_all_original_wallets odd unit h (max H (60+10*h))
  have wp : 0 < w := by omega
  have bits : s < (2^s*w).size := Nat.lt_size.mpr (Nat.le_mul_of_pos_right _ wp)
  have timely : clock ≤ (2^s*w).size := by omega
  exact ⟨s,by omega,hit_of_adjacent_meeting timely meet,phase,apart,sparse,native⟩

#print axioms cofinal_literal_hits
end CollatzConjecture.PrefixClockRankedWindow
