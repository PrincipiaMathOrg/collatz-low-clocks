import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.SparseReversePaid
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! Merger double-contact criterion in the original-wallet graph `G_B`.
A helper `c` (any natural number, not necessarily a vertex) with a straight double contact
(`B ~ c`, `9B-1 ~ 9c-1`) or a crossed one (`B ~ 9c-1`, `9B-1 ~ c`) pays `B` exactly when `c` and
`9c-1` are joined in `G_B`: each attaches to a vertex by meeting it or, through `1`, by being
funded, and those vertices are connected. -/
namespace CollatzConjecture.MergerDoubleContact
open OriginalWalletGraph

/-- `x` attaches to the vertex `a`: it meets `a`, or `a = 1` and `x` is funded. -/
def Near (B x : ℕ) (a : Vtx B) : Prop := Meet x a.1 ∨ (a.1 = 1 ∧ Funded B x)

/-- `x` and `y` are joined in `G_B`. -/
def Joined (B x y : ℕ) : Prop := ∃ a b : Vtx B, Near B x a ∧ Near B y b ∧ Reach B a b

/-- A vertex near `x` is adjacent to every vertex `v` that `x` meets. -/
theorem edge_of_near {B x : ℕ} {a v : Vtx B} (m : Meet v.1 x) (n : Near B x a) : Edge B v a := by
  rcases n with h | ⟨e, f⟩
  · exact Or.inl (meet_trans m h)
  · exact Or.inr (Or.inr (Or.inr ⟨e, funded_of_meet m f⟩))

theorem paid_iff_callback (B : ℕ) : SparseReversePaid.Paid B ↔ Callback B := Iff.rfl

/-- Straight double contact: the callback holds iff `c` and `9c-1` are joined. -/
theorem straight_iff {B c : ℕ} (pB : 0 < B) (hB : TriplingMersenneSupport.S B)
    (low : Meet B c) (high : Meet (9*B-1) (9*c-1)) :
    Callback B ↔ Joined B c (9*c-1) := by
  constructor
  · intro cb
    exact ⟨vB B, vU B, Or.inl (meet_symm low), Or.inl (meet_symm high), reach_of_callback pB hB cb⟩
  · rintro ⟨a, b, na, nb, r⟩
    apply callback_of_reach hB OneFamilyPaperSourceRule.sourceRule_paperRequests
    have e1 : Edge B (vB B) a := edge_of_near low na
    have e2 : Edge B (vU B) b := edge_of_near high nb
    exact (Relation.ReflTransGen.head e1 r).tail (edge_symm e2)

/-- Crossed double contact: the callback holds iff `c` and `9c-1` are joined. -/
theorem crossed_iff {B c : ℕ} (pB : 0 < B) (hB : TriplingMersenneSupport.S B)
    (low : Meet B (9*c-1)) (high : Meet (9*B-1) c) :
    Callback B ↔ Joined B c (9*c-1) := by
  constructor
  · intro cb
    exact ⟨vU B, vB B, Or.inl (meet_symm high), Or.inl (meet_symm low),
      reach_symm (reach_of_callback pB hB cb)⟩
  · rintro ⟨a, b, na, nb, r⟩
    apply callback_of_reach hB OneFamilyPaperSourceRule.sourceRule_paperRequests
    have e1 : Edge B (vB B) b := edge_of_near low nb
    have e2 : Edge B (vU B) a := edge_of_near high na
    exact (Relation.ReflTransGen.head e1 (reach_symm r)).tail (edge_symm e2)

/-- An earlier sparse gate `c` (`0 < c < B`, `c ∈ S`) is always joined to `9c-1`. -/
theorem joined_of_gate {B c : ℕ} (ec : E B c) : Joined B c (9*c-1) :=
  ⟨vLow B c ec, vHigh B c ec, Or.inl (meet_refl c), Or.inl (meet_refl _),
    Relation.ReflTransGen.single (Or.inr (Or.inl ⟨c, ec, Or.inl ⟨rfl, rfl⟩⟩))⟩

/-- Both arms of a tiny helper funded: joined through `1`. -/
theorem joined_of_funded {B c : ℕ} (f1 : Funded B c) (f2 : Funded B (9*c-1)) :
    Joined B c (9*c-1) :=
  ⟨vOne B, vOne B, Or.inr ⟨rfl, f1⟩, Or.inr ⟨rfl, f2⟩, Relation.ReflTransGen.refl⟩

/-- The merger payment: a double contact (either orientation) with `c`, `9c-1` joined pays `B`. -/
theorem paid_of_double_contact {B c : ℕ} (pB : 0 < B) (hB : TriplingMersenneSupport.S B)
    (contact : (Meet B c ∧ Meet (9*B-1) (9*c-1)) ∨ (Meet B (9*c-1) ∧ Meet (9*B-1) c))
    (joined : Joined B c (9*c-1)) : SparseReversePaid.Paid B := by
  rcases contact with ⟨l, h⟩ | ⟨l, h⟩
  · exact (straight_iff pB hB l h).mpr joined
  · exact (crossed_iff pB hB l h).mpr joined

/-- The classical helper: a double contact with an earlier sparse gate pays `B`. -/
theorem paid_of_gate_contact {B c : ℕ} (pB : 0 < B) (hB : TriplingMersenneSupport.S B)
    (contact : (Meet B c ∧ Meet (9*B-1) (9*c-1)) ∨ (Meet B (9*c-1) ∧ Meet (9*B-1) c))
    (ec : E B c) : SparseReversePaid.Paid B :=
  paid_of_double_contact pB hB contact (joined_of_gate ec)

#print axioms straight_iff
#print axioms crossed_iff
#print axioms paid_of_double_contact
#print axioms paid_of_gate_contact
#print axioms joined_of_funded
end CollatzConjecture.MergerDoubleContact
