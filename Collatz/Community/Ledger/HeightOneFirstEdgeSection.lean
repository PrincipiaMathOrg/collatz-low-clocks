import Collatz.Community.Ledger.OriginalSparseComponentSeparation

namespace CollatzConjecture.HeightOneFirstEdgeSection

open TriplingAffineRoute TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyComponentMinimum (joined_label joined_step)

local notation "Meets" => OneFamilyComponentMinimum.Joined

def Invariant (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
def LeastAt (P : ℕ → Prop) (m : ℕ) : Prop :=
  0 < m ∧ ¬ (P m ↔ P 1) ∧ ∀ y, 0 < y → y < m → (P y ↔ P 1)
def FaceCap (m C : ℕ) : Prop :=
  ∀ (P : ℕ → Prop), Invariant P → LeastAt P m →
    ∃ c, 0 < c ∧ Sparse c ∧ c ≤ C ∧ ¬Q P c
def FirstEdge (b : ℕ) : Prop :=
  0 < b ∧ Sparse b ∧ ¬Meets b (upper b) ∧
    ∀ c, 0 < c → Sparse c → c < b → Meets c (upper c)
def InPair (b n : ℕ) : Prop := Meets b n ∨ Meets (upper b) n

private theorem self (x : ℕ) : Meets x x := ⟨0, 0, rfl⟩
private theorem flip {x y : ℕ} (h : Meets x y) : Meets y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

private theorem occupied (b : ℕ) (hb : 0 < b) : ∃ x, 0 < x ∧ InPair b x :=
  ⟨b, hb, Or.inl (self b)⟩
noncomputable def sectionMin (b : ℕ) (hb : 0 < b) : ℕ := by
  classical
  exact Nat.find (occupied b hb)
theorem minimum_mem (b : ℕ) (hb : 0 < b) :
    0 < sectionMin b hb ∧ InPair b (sectionMin b hb) := by
  classical
  exact Nat.find_spec (occupied b hb)
theorem both_bounds {b x : ℕ} (hb : 0 < b) (hx : 0 < x) (h : InPair b x) :
    sectionMin b hb ≤ x := by
  classical
  exact Nat.find_min' (occupied b hb) ⟨hx,h⟩
theorem invariant_pair (b : ℕ) : Invariant (InPair b) := by
  intro n
  exact or_congr (joined_step b n) (joined_step (upper b) n)
theorem union_least {b : ℕ} (hb : 0 < b) (away : ¬InPair b 1) :
    LeastAt (InPair b) (sectionMin b hb) := by
  obtain ⟨pos,mem⟩ := minimum_mem b hb
  refine ⟨pos, fun h => away (h.mp mem), ?_⟩
  intro y py lt
  have no : ¬ InPair b y := fun hit => (Nat.not_le_of_lt lt) (both_bounds hb py hit)
  exact ⟨fun h => (no h).elim, fun h => (away h).elim⟩

private theorem arm_least {b a : ℕ} (hb : 0 < b) (away : ¬InPair b 1)
    (inside : ∀ x, Meets a x → InPair b x) (hit : Meets a (sectionMin b hb)) :
    LeastAt (Meets a) (sectionMin b hb) := by
  have no1 : ¬Meets a 1 := fun h => away (inside _ h)
  refine ⟨(minimum_mem b hb).1, fun h => no1 (h.mp hit), ?_⟩
  intro y py lt
  have no : ¬ Meets a y := fun h => (Nat.not_le_of_lt lt) (both_bounds hb py (inside _ h))
  exact ⟨fun h => (no h).elim, fun h => (no1 h).elim⟩

theorem original_orientation {b : ℕ} (edge : FirstEdge b) (away : ¬InPair b 1) :
    ∃ a, (a = b ∨ a = upper b) ∧ LeastAt (Meets a) (sectionMin b edge.1) ∧
      ¬Q (Meets a) b ∧ TriplingAgreementBelowWith V (Meets a) b := by
  have prior := edge.2.2.2
  rcases (minimum_mem b edge.1).2 with left | right
  · exact ⟨b,Or.inl rfl,arm_least edge.1 away (fun _ h => Or.inl h) left,
      fun q => edge.2.2.1 (q.mp (self b)),
      OriginalSparseFirstFailure.below_of_earlier_meetings edge.2.1 prior (joined_step b)⟩
  · exact ⟨upper b,Or.inr rfl,arm_least edge.1 away (fun _ h => Or.inr h) right,
      fun q => edge.2.2.1 (flip (q.mpr (self (upper b)))),
      OriginalSparseFirstFailure.below_of_earlier_meetings edge.2.1 prior (joined_step (upper b))⟩

theorem original_gap {b C : ℕ} (edge : FirstEdge b) (away : ¬InPair b 1)
    (cap : FaceCap (sectionMin b edge.1) C) :
    ∃ c, b+144 ≤ c ∧ c ≤ C ∧ Sparse c ∧ ¬Q (InPair b) c := by
  obtain ⟨c,pc,sc,le,fail⟩ := cap (InPair b) (invariant_pair b) (union_least edge.1 away)
  have lt : b < c := by
    by_contra goal
    have cb : c ≤ b := Nat.le_of_not_gt goal
    rcases lt_or_eq_of_le cb with h | h
    · exact fail (joined_label (invariant_pair b) (edge.2.2.2 c pc sc h))
    · subst c
      exact fail ⟨fun _ => Or.inr (self (upper b)), fun _ => Or.inl (self b)⟩
  have h1 := sparse_profile (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) edge.2.1
  have h2 := sparse_profile (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) sc
  exact ⟨c,by omega,le,sc,fail⟩

theorem universal_cap (m : ℕ) : FaceCap m (196609*m-1) := by
  intro P hp h
  obtain ⟨c,pc,sc,_,lt,fail,_⟩ :=
    OriginalSparseComponentSeparation.first_separation hp h.1 h.2.1
  exact ⟨c,pc,sc,by omega,fail⟩

#print axioms minimum_mem
#print axioms both_bounds
#print axioms invariant_pair
#print axioms union_least
#print axioms original_orientation
#print axioms original_gap
#print axioms universal_cap
end CollatzConjecture.HeightOneFirstEdgeSection
