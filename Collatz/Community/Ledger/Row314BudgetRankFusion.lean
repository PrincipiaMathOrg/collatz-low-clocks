-- Community port of Collatz/Ledger/Row314BudgetRankFusion.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314CertifiedBudgetRank

namespace CollatzConjecture.Row314BudgetRankFusion
open Row314CertifiedBudgetRank (weight Supports)

/-- A protected caller keeps every originally affordable helper. It gains
    precisely the helpers selected for repricing that fit its certified budget. -/
theorem edge {W : ℕ → ℕ} {M : ℕ → Prop} {c b : ℕ} (protectedBuyer : ¬M b) :
    weight W M c<weight W M b ↔ W c<W b ∨ M c ∧ Supports W c (W b) := by
  by_cases smaller : W c<W b
  · have room := Row314CertifiedBudgetRank.ceiling W M c
    rw [Row314CertifiedBudgetRank.at_protected protectedBuyer]
    exact ⟨fun _ => .inl smaller,fun _ => by omega⟩
  by_cases selected : M c
  · rw [Row314CertifiedBudgetRank.purchase_iff protectedBuyer selected smaller]
    exact ⟨fun h => .inr ⟨selected,h⟩,fun h => (h.resolve_left smaller).2⟩
  rw [Row314CertifiedBudgetRank.at_protected protectedBuyer,Row314CertifiedBudgetRank.at_protected selected]
  exact ⟨fun h => .inl (by omega),fun h => (selected (h.resolve_left smaller).1).elim⟩

/-- All comparison proofs within the original buyer's budget remain valid
    in either direction. A discounted helper can always be expanded in place. -/
theorem budget_iff {W : ℕ → ℕ} {M : ℕ → Prop} {b x : ℕ} (protectedBuyer : ¬M b) :
    Supports (weight W M) x (weight W M b) ↔ Supports W x (W b) := by
  constructor
  · intro newProof P inv below
    apply newProof P inv
    intro y yp yu fee
    rcases (edge protectedBuyer).mp fee with old | ⟨_,cert⟩
    · exact below y yp yu old
    exact cert P inv below
  · intro oldProof P inv below
    exact oldProof P inv (fun y yp yu fee => below y yp yu ((edge protectedBuyer).mpr (.inl fee)))

/-- Agent-designed repricings on a common base compose into a single rank.
    Running the two passes in sequence gives exactly the same affordable edges
    into every caller protected by both as taking the union in one pass. -/
theorem sequential_iff_union {W : ℕ → ℕ} {M N : ℕ → Prop} {b c : ℕ}
    (pm : ¬M b) (pn : ¬N b) :
    weight (weight W M) N c<weight (weight W M) N b ↔
      weight W (fun x => M x ∨ N x) c<weight W (fun x => M x ∨ N x) b := by
  have protect : ¬(M b ∨ N b) := fun h => h.elim pm pn
  rw [edge pn,edge pm,budget_iff pm,edge protect]
  tauto

theorem repeat_iff {W : ℕ → ℕ} {M : ℕ → Prop} {b c : ℕ} (pm : ¬M b) :
    weight (weight W M) M c<weight (weight W M) M b ↔ weight W M c<weight W M b := by
  rw [edge pm,edge pm,budget_iff pm]
  tauto

/-- An arbitrary nonempty collection of partial promotions at the same
    base can share all of their affordable edges at each protected caller. -/
theorem family_iff {ι : Type*} [Nonempty ι] {W : ℕ → ℕ} (marks : ι → ℕ → Prop) {b c : ℕ}
    (protect : ∀ i, ¬marks i b) :
    weight W (fun x => ∃ i, marks i x) c < weight W (fun x => ∃ i, marks i x) b ↔
      ∃ i, weight W (marks i) c<weight W (marks i) b := by
  classical
  have pb : ¬∃ i, marks i b := fun ⟨i,h⟩ => protect i h
  rw [edge pb]
  constructor
  · rintro (paid | ⟨⟨i,marked⟩,cert⟩)
    · let i : ι := Classical.choice inferInstance
      exact ⟨i,(edge (protect i)).mpr (.inl paid)⟩
    exact ⟨i,(edge (protect i)).mpr (.inr ⟨marked,cert⟩)⟩
  · rintro ⟨i,purchase⟩
    rcases (edge (protect i)).mp purchase with paid | ⟨marked,cert⟩
    · exact .inl paid
    exact .inr ⟨⟨i,marked⟩,cert⟩

#print axioms edge
#print axioms budget_iff
#print axioms sequential_iff_union
#print axioms repeat_iff
#print axioms family_iff
end CollatzConjecture.Row314BudgetRankFusion
