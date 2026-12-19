import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314B15ChargeCover

/-- The two edges read the next low binary digit of the natural cofactor. -/
inductive Tree where
  | tip
  | fork (even odd : Tree)

inductive Leaf : Tree → ℕ → ℕ → Prop where
  | tip : Leaf .tip 0 0
  | even {a b h r} : Leaf a h r → Leaf (.fork a b) (h+1) (2*r)
  | odd {a b h r} : Leaf b h r → Leaf (.fork a b) (h+1) (2*r+1)

abbrev buyer (t : ℕ) := 907202884038418 + 3206175906594816*t

abbrev reading (h r b : ℕ) := Row314CofactorCharge.reading 907202884038418 42 6 r h 0 b

theorem decode (h r t : ℕ) : reading h r (buyer t) ↔ ∃ k, t = r + 2^h*k := by
  have base := Row314CofactorCharge.decode 907202884038418 42 6 t r h 0
  simpa [reading, buyer, Row314CofactorCharge.stride] using base

private theorem locate (tree : Tree) (t : ℕ) :
    ∃ h r k, Leaf tree h r ∧ t = r + 2^h*k := by
  induction tree generalizing t with
  | tip => exact ⟨0,0,t,Leaf.tip,by simp⟩
  | fork a b even odd =>
    by_cases e : t % 2 = 0
    · obtain ⟨h,r,k,leaf,found⟩ := even (t/2)
      refine ⟨h+1,2*r,k,Leaf.even leaf,?_⟩
      calc
        t = 2*(t/2) := by omega
        _ = 2*(r+2^h*k) := by rw [found]
        _ = _ := by rw [pow_succ]; ring
    · obtain ⟨h,r,k,leaf,found⟩ := odd (t/2)
      refine ⟨h+1,2*r+1,k,Leaf.odd leaf,?_⟩
      calc
        t = 2*(t/2)+1 := by omega
        _ = 2*(r+2^h*k)+1 := by rw [found]
        _ = _ := by rw [pow_succ]; ring

theorem total (tree : Tree) (t : ℕ) :
    ∃ h r, Leaf tree h r ∧ reading h r (buyer t) := by
  obtain ⟨h,r,k,leaf,found⟩ := locate tree t
  exact ⟨h,r,leaf,(decode h r t).mpr ⟨k,found⟩⟩

#print axioms decode
#print axioms total
end CollatzConjecture.Row314B15ChargeCover
