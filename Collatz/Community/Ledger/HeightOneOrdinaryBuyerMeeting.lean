import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.OriginalSparseFirstFailure

namespace CollatzConjecture.HeightOneOrdinaryBuyerMeeting
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The literal two-clock relation from Row314SmallerTransfers.Meets. -/
abbrev Meets (x y : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

/-- An ordinary meeting between the two trajectories at the original buyer. -/
abbrev HasMeeting (b : ℕ) := Meets b (9*b-1)

private theorem labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ n x : ℕ, P x ↔ P (shortcutStep^[n] x)
  | 0, _ => Iff.rfl
  | n+1, x => by
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (labels hp n _)

/-- No price is spent when the original rails themselves meet. The clocks may differ. -/
theorem original_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hit : HasMeeting b) : P b ↔ P (9*b-1) := by
  obtain ⟨i,j,h⟩ := hit
  have l := labels hp i b
  rw [h] at l
  exact l.trans (labels hp j (9*b-1)).symm

private theorem adjacent_steps (b : ℕ) (hb : 0<b) :
    shortcutStep^[2] (4*b-1)=9*b-1 ∧ shortcutStep^[2] (4*b)=b := by
  have l : shortcutStep (4*b-1)=6*b-1 := by simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have ll : shortcutStep (6*b-1)=9*b-1 := by simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have r : shortcutStep (4*b)=2*b := by simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have rr : shortcutStep (2*b)=b := by simp only [shortcutStep, Nat.even_iff]; split <;> omega
  change (shortcutStep (shortcutStep (4*b-1))=9*b-1) ∧ (shortcutStep (shortcutStep (4*b))=b)
  exact ⟨by rw [l,ll], by rw [r,rr]⟩

private theorem commute_steps (m n x : ℕ) :
    shortcutStep^[m] (shortcutStep^[n] x)=shortcutStep^[n] (shortcutStep^[m] x) := by
  rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]

/-- The two original systems have the same adjacent representative at index 4b−1. -/
theorem adjacent_iff (b : ℕ) (hb : 0<b) : HasMeeting b ↔
    Meets (4*b-1) (4*b) := by
  obtain ⟨l,r⟩ := adjacent_steps b hb
  constructor
  · rintro ⟨i,j,h⟩
    refine ⟨j+2,i+2,?_⟩
    simp only [Function.iterate_add_apply,l,r]
    exact h.symm
  · rintro ⟨i,j,h⟩
    refine ⟨j,i,?_⟩
    calc
      shortcutStep^[j] b = shortcutStep^[2] (shortcutStep^[j] (4*b)) :=
        (congrArg (shortcutStep^[j]) r.symm).trans (commute_steps j 2 _)
      _ = shortcutStep^[2] (shortcutStep^[i] (4*b-1)) := congrArg (shortcutStep^[2]) h.symm
      _ = shortcutStep^[i] (9*b-1) :=
        (commute_steps 2 i _).trans (congrArg (shortcutStep^[i]) l)

theorem adjacent_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hb : 0<b) : (P b ↔ P (9*b-1)) ↔ (P (4*b-1) ↔ P (4*b)) := by
  obtain ⟨l,r⟩ := adjacent_steps b hb
  have left := labels hp 2 (4*b-1)
  have right := labels hp 2 (4*b)
  rw [l] at left
  rw [r] at right
  exact ⟨fun h => left.trans (h.symm.trans right.symm),
         fun h => right.symm.trans (h.symm.trans left)⟩

theorem three_adjacent_index (h : ℕ) : 4*Row314CommonRank.parent h-1=327+1152*h := by
  change 4*(82+288*h)-1=327+1152*h
  omega

theorem sparse_adjacent_index {b : ℕ} (live : TriplingMersenneSupport.S b) :
    4*b-1=39+576*(b/144) := by
  have phase := TriplingOneFamilySparseRequests.sparse_profile
    (fuel:=Nat.size) (rays:=TriplingMersenneSupport.paperRequests) live
  omega


/-- A single lattice of adjacent pairs for both named original targets. -/
abbrev Representative (z : ℕ) :=
  Meets (39+288*z) (40+288*z)

theorem three_phase (h : ℕ) : HasMeeting (Row314CommonRank.parent h) ↔
    Representative (1+4*h) := by
  have pos : 0<Row314CommonRank.parent h := by change 0<82+288*h; omega
  rw [adjacent_iff _ pos]
  have l : 4*Row314CommonRank.parent h-1=39+288*(1+4*h) := by
    change 4*(82+288*h)-1=39+288*(1+4*h); omega
  have r : 4*Row314CommonRank.parent h=40+288*(1+4*h) := by
    change 4*(82+288*h)=40+288*(1+4*h); omega
  rw [l,r]

theorem sparse_phase {b : ℕ} (pos : 0<b) (live : TriplingMersenneSupport.S b) :
    HasMeeting b ↔ Representative (2*(b/144)) := by
  rw [adjacent_iff _ pos]
  have v := sparse_adjacent_index live
  have l : 4*b-1=39+288*(2*(b/144)) := by omega
  have r : 4*b=40+288*(2*(b/144)) := by omega
  rw [l,r]


abbrev ThreeOutside (P : ℕ → Prop) : Prop :=
  ∀ h : ℕ, Row314CommonRank.Guard h → Callback h →
    ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h →
    ¬HasMeeting (Row314CommonRank.parent h) →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
    ThreeLowPairRank.Q P (Row314CommonRank.parent h)

theorem three_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ ThreeOutside P := by
  constructor
  · intro all h guard callback unpaid uncovered _ below
    exact all h guard callback unpaid uncovered below
  · intro off h guard callback unpaid uncovered below
    by_cases hit : HasMeeting (Row314CommonRank.parent h)
    · exact original_labels hp hit
    · exact off h guard callback unpaid uncovered hit below

theorem three_reachesOne :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ↔ ThreeOutside ReachesOne := by
  exact three_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

theorem sparse_iff (R : ℕ → Prop) :
    OneFamilyResidual.StepOn R ↔ OneFamilyResidual.StepOn (fun b => R b ∧ ¬HasMeeting b) := by
  constructor
  · intro all P hp b pos live h below
    exact all P hp b pos live h.1 below
  · intro off P hp b pos live inR below
    by_cases hit : HasMeeting b
    · exact original_labels hp hit
    · exact off P hp b pos live ⟨inR,hit⟩ below

theorem sparse_residual4 :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ¬HasMeeting b) :=
  sparse_iff _

theorem original_pair_of_representatives
    (all : ∀ z : ℕ, z%2=0 ∨ z%4=1 → Representative z) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 := by
  constructor
  · apply three_reachesOne.mpr
    intro h _ _ _ _ missed _
    exact False.elim (missed ((three_phase h).mpr (all (1+4*h) (Or.inr (by omega)))))
  · apply sparse_residual4.mpr
    intro _ _ b pos live h _
    exact False.elim (h.2 ((sparse_phase pos live).mpr (all (2*(b/144)) (Or.inl (by omega)))))


#print axioms original_pair_of_representatives
#print axioms adjacent_iff
#print axioms adjacent_labels
#print axioms original_labels
#print axioms three_iff
#print axioms three_reachesOne
#print axioms sparse_residual4
end CollatzConjecture.HeightOneOrdinaryBuyerMeeting
