import Collatz.Community.Ledger.Row314OwnTwoLift
import Collatz.Community.Ledger.Original54CrossedRank

namespace CollatzConjecture.Row314UnmarkedPurchases

open Row314CommonRank (parent Guard Paid)
open Original54CrossedRank (Swapped)
open Row314OwnTwoLift (Admissible subsetWeight subset_weight_le subset_at_protected)

/-- A purchase only uses comparisons with its own caller. -/
theorem paid_of_order {W U : ℕ → ℕ} {h : ℕ}
    (order : ∀ c, W c < W (parent h) → U c < U (parent h))
    (paid : Paid W h) : Paid U h := by
  rcases paid with merged | contracted | single | paths
  · exact Or.inl merged
  · obtain ⟨a,j,k,o,t,idx,lo,hi,lt⟩ := contracted
    exact Or.inr (Or.inl ⟨a,j,k,o,t,idx,lo,hi,order _ lt⟩)
  · obtain ⟨c,pos,row,lt,lo,hi⟩ := single
    exact Or.inr (Or.inr (Or.inl ⟨c,pos,row,order c lt,lo,hi⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨paths.1,fun c live row lt =>
      order c (paths.2 c live row lt)⟩))

theorem swapped_of_order {W U : ℕ → ℕ} {b : ℕ}
    (order : ∀ c, W c < W b → U c < U b) (swap : Swapped W b) : Swapped U b := by
  obtain ⟨c,i,j,k,l,pos,row,lt,hi,lo⟩ := swap
  exact ⟨c,i,j,k,l,pos,row,order c lt,hi,lo⟩

/-- At a source outside the discount set, every affordable old donor remains affordable. -/
theorem strict_at_unmarked {marked : ℕ → Prop} [DecidablePred marked]
    {L D K b : ℕ} {fee : ℕ → ℕ} (admissible : Admissible marked) (kp : 0 < K)
    (positive : ∀ h, Guard h → 0 < fee (parent h)) (outside : ¬marked b)
    (c : ℕ) (lt : ThreeRow314Price.weight L fee D c < ThreeRow314Price.weight L fee D b) :
    subsetWeight marked L fee D K c < subsetWeight marked L fee D K b := by
  calc
    subsetWeight marked L fee D K c ≤ K * ThreeRow314Price.weight L fee D c :=
      subset_weight_le admissible kp positive c
    _ < K * ThreeRow314Price.weight L fee D b := Nat.mul_lt_mul_of_pos_left lt kp
    _ = subsetWeight marked L fee D K b := (subset_at_protected outside).symm

#print axioms paid_of_order
#print axioms swapped_of_order
#print axioms strict_at_unmarked
end CollatzConjecture.Row314UnmarkedPurchases
