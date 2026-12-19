import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! # The callback when every earlier gate is dead (n-266366593e, Lemma 1)

Fix a sparse parent `B`. An earlier sparse gate `c < B` is *dead* at `B` when it cannot connect
anything new: either `c` meets `9c - 1`, or both ends are funded at `B`
(`OriginalWalletGraph.Funded`: the point meets some `y > 0` with `196609 * y ≤ B`).

* `callback_of_funded`: if both arms `B`, `9B - 1` are funded at `B`, the callback holds
  (the size lever, no hypothesis on the gates).
* `callback_iff_meet_or_funded`: if every earlier sparse gate is dead at `B`, then
  `Callback B ↔ Meet B (9B - 1) ∨ (Funded B B ∧ Funded B (9B - 1))`.

So a gate edge can matter at `B` only if some earlier sparse `c` neither meets `9c - 1` nor has both
ends funded at `B`. This generalizes `SparseMeetLocalization.callback_iff_meet`, where every earlier
gate meets. A strength statement; no link is proved. -/

namespace CollatzConjecture.DeadGatesCallback

open TriplingOneFamilySparseRequests OriginalWalletGraph

/-- The earlier gate `c` is dead at `B`. -/
def Dead (B c : ℕ) : Prop := Meet c (9*c-1) ∨ (Funded B c ∧ Funded B (9*c-1))

def AllDead (B : ℕ) : Prop :=
  ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B → Dead B c

/-- The label: `n` meets `B`, or `B` is funded and `n` is funded. -/
def Lab (B n : ℕ) : Prop := Meet B n ∨ (Funded B B ∧ Funded B n)

theorem funded_step (B n : ℕ) : Funded B n ↔ Funded B (shortcutStep n) :=
  ⟨fun f => funded_of_meet (meet_symm (meet_step n)) f,
    fun f => funded_of_meet (meet_step n) f⟩

theorem lab_step (B n : ℕ) : Lab B n ↔ Lab B (shortcutStep n) := by
  constructor
  · rintro (m | ⟨a, f⟩)
    · exact Or.inl (meet_trans m (meet_step n))
    · exact Or.inr ⟨a, (funded_step B n).mp f⟩
  · rintro (m | ⟨a, f⟩)
    · exact Or.inl (meet_trans m (meet_symm (meet_step n)))
    · exact Or.inr ⟨a, (funded_step B n).mpr f⟩

theorem lab_of_meet {B x y : ℕ} (mt : Meet x y) : Lab B x ↔ Lab B y := by
  constructor
  · rintro (m | ⟨a, f⟩)
    · exact Or.inl (meet_trans m mt)
    · exact Or.inr ⟨a, funded_of_meet (meet_symm mt) f⟩
  · rintro (m | ⟨a, f⟩)
    · exact Or.inl (meet_trans m (meet_symm mt))
    · exact Or.inr ⟨a, funded_of_meet mt f⟩

theorem lab_of_funded {B x y : ℕ} (fx : Funded B x) (fy : Funded B y) : Lab B x ↔ Lab B y := by
  constructor
  · rintro (m | ⟨a, _⟩)
    · exact Or.inr ⟨funded_of_meet m fx, fy⟩
    · exact Or.inr ⟨a, fy⟩
  · rintro (m | ⟨a, _⟩)
    · exact Or.inr ⟨funded_of_meet m fy, fx⟩
    · exact Or.inr ⟨a, fx⟩

theorem lab_below {B : ℕ} (hB : TriplingMersenneSupport.S B) (hd : AllDead B) :
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V (Lab B) B := by
  have VB := V_sparse hB
  intro c pc _ lt
  by_cases sc : TriplingMersenneSupport.S c
  · have Vc := V_sparse sc
    rcases hd c pc sc (by omega) with mt | ⟨f1, f2⟩
    · exact lab_of_meet mt
    · exact lab_of_funded f1 f2
  · have Vc := V_not sc
    have f1 : Funded B c := ⟨c, pc, by omega, meet_refl c⟩
    have f2 : Funded B (9*c-1) := ⟨9*c-1, by omega, by omega, meet_refl _⟩
    exact lab_of_funded f1 f2

/-- The size lever: two funded arms give the callback. -/
theorem callback_of_funded {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (f1 : Funded B B) (f2 : Funded B (9*B-1)) : Callback B := by
  intro P hp below
  have VB := V_sparse hB
  have paid : ∀ y, 0 < y → 196609*y ≤ B → (P y ↔ P 1) := fun y py cy =>
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below py (le_of_le_of_eq cy VB.symm)
  obtain ⟨y1, p1, c1, m1⟩ := f1
  obtain ⟨y2, p2, c2, m2⟩ := f2
  exact ((meet_label hp m1).trans (paid y1 p1 c1)).trans
    ((meet_label hp m2).trans (paid y2 p2 c2)).symm

/-- With every earlier gate dead, the callback is: the arms meet, or both are funded. -/
theorem callback_iff_meet_or_funded {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (hd : AllDead B) :
    Callback B ↔ Meet B (9*B-1) ∨ (Funded B B ∧ Funded B (9*B-1)) := by
  constructor
  · intro cb
    have q : Q (Lab B) B := cb (Lab B) (lab_step B) (lab_below hB hd)
    exact q.mp (Or.inl (meet_refl B))
  · rintro (m | ⟨f1, f2⟩)
    · exact fun _ hp _ => meet_label hp m
    · exact callback_of_funded hB f1 f2

#print axioms callback_of_funded
#print axioms callback_iff_meet_or_funded

end CollatzConjecture.DeadGatesCallback
