import Collatz.Community.Ledger.HeightOneFirstEdgeSection

namespace CollatzConjecture.HeightOneDistinguishedEdge

open TriplingAffineRoute TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyComponentMinimum (joined_label joined_step)
open HeightOneFirstEdgeSection (Invariant LeastAt FaceCap FirstEdge InPair invariant_pair)
local notation "Meets" => OneFamilyComponentMinimum.Joined

def PairColor (b m x : ℕ) : Prop := Meets m x ∨ (InPair b m ∧ InPair b x)

private theorem samePoint (x : ℕ) : Meets x x := ⟨0,0,rfl⟩

private theorem reverseMeeting {x y : ℕ} (w : Meets x y) : Meets y x := by
  obtain ⟨i,j,e⟩ := w
  exact ⟨j,i,e.symm⟩

theorem color_invariant (b m : ℕ) : Invariant (PairColor b m) := by
  intro x
  exact or_congr (joined_step m x) (and_congr Iff.rfl (invariant_pair b x))

theorem equal_at_edge (b m : ℕ) : Q (PairColor b m) b := by
  have hb : InPair b b := Or.inl (samePoint b)
  have hu : InPair b (upper b) := Or.inr (samePoint (upper b))
  constructor
  · rintro (w | ⟨w,_⟩)
    · exact Or.inr ⟨Or.inl (reverseMeeting w),hu⟩
    · exact Or.inr ⟨w,hu⟩
  · rintro (w | ⟨w,_⟩)
    · exact Or.inr ⟨Or.inr (reverseMeeting w),hb⟩
    · exact Or.inr ⟨w,hb⟩

theorem least_color {b m : ℕ} (pos : 0 < m) (apart : ¬Meets m 1)
    (smaller : ∀ y, 0 < y → y < m → Meets y 1)
    (miss : ¬(InPair b m ∧ InPair b 1)) : LeastAt (PairColor b m) m := by
  have hit : PairColor b m m := Or.inl (samePoint m)
  have no : ¬PairColor b m 1 := by
    rintro (h | h)
    · exact apart h
    · exact miss h
  exact ⟨pos,fun h => no (h.mp hit),
    fun y py lt => joined_label (color_invariant b m) (smaller y py lt)⟩

theorem distinguished_or_later {b m C : ℕ} (first : FirstEdge b)
    (pos : 0 < m) (apart : ¬Meets m 1) (smaller : ∀ y, 0 < y → y < m → Meets y 1)
    (cap : FaceCap m C) :
    (InPair b m ∧ InPair b 1) ∨
      ∃ c, b + 144 ≤ c ∧ c ≤ C ∧ Sparse c ∧ ¬Q (PairColor b m) c := by
  by_cases both : InPair b m ∧ InPair b 1
  · exact Or.inl both
  · obtain ⟨c,pc,sc,le,fail⟩ :=
      cap (PairColor b m) (color_invariant b m) (least_color pos apart smaller both)
    have lt : b < c := by
      by_contra contra
      rcases lt_or_eq_of_le (Nat.le_of_not_gt contra) with early | same
      · exact fail (joined_label (color_invariant b m) (first.2.2.2 c pc sc early))
      · subst c
        exact fail (equal_at_edge b m)
    have hb := sparse_profile (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) first.2.1
    have hc := sparse_profile (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) sc
    exact Or.inr ⟨c,by omega,le,sc,fail⟩

theorem small_cap_orientation {b m C : ℕ} (first : FirstEdge b)
    (pos : 0 < m) (apart : ¬Meets m 1) (smaller : ∀ y, 0 < y → y < m → Meets y 1)
    (cap : FaceCap m C) (gap : C < b + 144) :
    (Meets b m ∧ Meets (upper b) 1) ∨ (Meets (upper b) m ∧ Meets b 1) := by
  have incompatible : ∀ a, Meets a m → Meets a 1 → False := by
    intro a am a1
    exact apart ((joined_label (joined_step m) a1).mp (reverseMeeting am))
  rcases distinguished_or_later first pos apart smaller cap with pair | ⟨c,lo,hi,_⟩
  · rcases pair with ⟨hm,h1⟩
    rcases hm with l | r
    · rcases h1 with l1 | r1
      · exact (incompatible b l l1).elim
      · exact Or.inl ⟨l,r1⟩
    · rcases h1 with l1 | r1
      · exact Or.inr ⟨r,l1⟩
      · exact (incompatible (upper b) r r1).elim
  · omega

#print axioms color_invariant
#print axioms equal_at_edge
#print axioms least_color
#print axioms distinguished_or_later
#print axioms small_cap_orientation
end CollatzConjecture.HeightOneDistinguishedEdge
