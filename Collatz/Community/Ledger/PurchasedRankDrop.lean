namespace CollatzConjecture
namespace PurchasedRankDrop

/-- Abstract comparison statement at a buyer `B` (concretely
`P B ↔ P (9 * B - 1)`; kept abstract here). -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- An eligible transfer from buyer `B` to helper `c`: eligibility
(concretely admissibility / contact / receipt conditions) plus the
transfer relation `QTrans` itself.  Both are explicit inputs; this
file proves only the generic rank-drop layer of tcejvan19's
n-5cc9d08c0d. -/
def Transfer (Eligible QTrans : Nat → Nat → Prop) (B c : Nat) : Prop :=
  Eligible B c ∧ QTrans B c

/-- `Purchased` at the new rank: some eligible transfer drops
strictly in the new rank.  This is the form in which a Unified
`V(J)` or Guarded purchase blocks a new rank-drop transfer at a
genuine remaining buyer. -/
def PurchasedNew (newRank : Nat → Nat) (Eligible QTrans : Nat → Nat → Prop)
    (B : Nat) : Prop :=
  ∃ c : Nat, Transfer Eligible QTrans B c ∧ newRank c < newRank B

/-- An old-rank drop along an eligible transfer. -/
def OldDrop (oldRank : Nat → Nat) (Eligible QTrans : Nat → Nat → Prop)
    (B c : Nat) : Prop :=
  Transfer Eligible QTrans B c ∧ oldRank c < oldRank B

/-- The Below hypothesis at the old rank: every old-rank drop along
an eligible transfer already closes the comparison at `B`.  This is
the explicit input supplied by a Below induction hypothesis; it is
not proved here. -/
def BelowCloses (oldRank : Nat → Nat) (Eligible QTrans : Nat → Nat → Prop)
    (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, OldDrop oldRank Eligible QTrans B c → Q P B

/-- An eligible transfer that drops in the new rank is exactly a
new-rank purchase. -/
theorem purchasedNew_of_transfer_newDrop
    {newRank : Nat → Nat} {Eligible QTrans : Nat → Nat → Prop}
    {B c : Nat}
    (ht : Transfer Eligible QTrans B c)
    (hdrop : newRank c < newRank B) :
    PurchasedNew newRank Eligible QTrans B :=
  ⟨c, ht, hdrop⟩

/-- Purchased blocks new rank-drop transfers: if `B` is not
purchased at the new rank, no eligible transfer from `B` drops in
the new rank. -/
theorem not_newDrop_of_not_purchasedNew
    {newRank : Nat → Nat} {Eligible QTrans : Nat → Nat → Prop}
    {B c : Nat}
    (hnot : ¬ PurchasedNew newRank Eligible QTrans B)
    (ht : Transfer Eligible QTrans B c) :
    ¬ newRank c < newRank B :=
  fun hdrop => hnot ⟨c, ht, hdrop⟩

/-- Equivalent form: under `¬ PurchasedNew B`, every eligible
transfer target has new rank at least that of `B`.  A non-rank-drop
transfer therefore cannot invoke a Below hypothesis at the new
rank; any closing transfer must drop in some other (old) rank. -/
theorem newRank_le_of_not_purchasedNew
    {newRank : Nat → Nat} {Eligible QTrans : Nat → Nat → Prop}
    {B c : Nat}
    (hnot : ¬ PurchasedNew newRank Eligible QTrans B)
    (ht : Transfer Eligible QTrans B c) :
    newRank B ≤ newRank c :=
  Nat.le_of_not_lt (not_newDrop_of_not_purchasedNew hnot ht)

/-- Old rank-drop closes via Below, regardless of purchase status
at the new rank. -/
theorem q_of_oldDrop_below
    {oldRank : Nat → Nat} {Eligible QTrans : Nat → Nat → Prop}
    {P : Nat → Prop} {B c : Nat}
    (hbelow : BelowCloses oldRank Eligible QTrans P B)
    (hold : OldDrop oldRank Eligible QTrans B c) :
    Q P B :=
  hbelow c hold

/-- The dichotomy (goal statement): if `B` is not purchased at the
new rank, then every eligible `QTrans` transfer from `B` either
does not drop in the new rank (the new drop is excluded), and if it
does drop in the old rank then it closes `Q P B` via Below.  Both
ranks are explicit. -/
theorem dichotomy_of_not_purchasedNew
    {oldRank newRank : Nat → Nat} {Eligible QTrans : Nat → Nat → Prop}
    {P : Nat → Prop} {B c : Nat}
    (hnot : ¬ PurchasedNew newRank Eligible QTrans B)
    (hbelow : BelowCloses oldRank Eligible QTrans P B)
    (ht : Transfer Eligible QTrans B c) :
    (¬ newRank c < newRank B) ∧ (oldRank c < oldRank B → Q P B) :=
  ⟨not_newDrop_of_not_purchasedNew hnot ht,
   fun hold => hbelow c ⟨ht, hold⟩⟩

/-- Assembly form: an eligible transfer that drops in the old rank
closes `Q P B` via Below even when a new-rank purchase also exists;
purchase status at the new rank is irrelevant to the old drop. -/
theorem q_of_exists_oldDrop_below
    {oldRank : Nat → Nat} {Eligible QTrans : Nat → Nat → Prop}
    {P : Nat → Prop} {B : Nat}
    (hbelow : BelowCloses oldRank Eligible QTrans P B)
    (hex : ∃ c : Nat, OldDrop oldRank Eligible QTrans B c) :
    Q P B := by
  obtain ⟨c, hold⟩ := hex
  exact hbelow c hold

/-- Conversely, if some eligible transfer drops in the new rank and
no eligible transfer drops in the old rank, then `B` is purchased
at the new rank and Below at the old rank has no transfer to apply
to: the only closing route left is genuinely new content, not a
Below invocation. -/
theorem purchased_and_no_oldDrop
    {oldRank newRank : Nat → Nat} {Eligible QTrans : Nat → Nat → Prop}
    {B c : Nat}
    (ht : Transfer Eligible QTrans B c)
    (hnew : newRank c < newRank B)
    (hnoold : ∀ d : Nat, ¬ OldDrop oldRank Eligible QTrans B d) :
    PurchasedNew newRank Eligible QTrans B ∧
      ∀ d : Nat, ¬ OldDrop oldRank Eligible QTrans B d :=
  ⟨⟨c, ht, hnew⟩, hnoold⟩

end PurchasedRankDrop
end CollatzConjecture
