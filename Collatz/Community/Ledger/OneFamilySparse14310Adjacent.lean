import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

namespace CollatzConjecture.OneFamilySparse14310Adjacent
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

def buyer (k : ℕ) := 534757258 + 509607936*k
def sender (u : ℕ) := 183387 + 524288*u
def head (u : ℕ) := 5019011 + 14348907*u

theorem true_source (u : ℕ) :
    buyer (3*u)=2916*sender u+766 ∧
    shortcutStep^[19] (sender u)=557675+1594323*u := by
  constructor
  · dsimp [buyer,sender]; omega
  · exact row 183387 524288 19 557675 1594323 u (by decide) (by decide +kernel)

theorem adjacent_iff (u : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (buyer (3*u)) ↔ (P (head u) ↔ P (2*head u+1)) := by
  have lo : shortcutStep^[21] (buyer (3*u))=shortcutStep^[1] (2*head u+1) := by
    rw [show buyer (3*u)=534757258+1528823808*u by dsimp [buyer];omega,
        show 2*head u+1=10038023+28697814*u by dsimp [head];omega]
    exact (row 534757258 1528823808 21 15057035 43046721 u (by decide) (by decide +kernel)).trans
      (row 10038023 28697814 1 15057035 43046721 u (by decide) (by decide +kernel)).symm
  have hi : shortcutStep^[21] (9*buyer (3*u)-1)=head u := by
    rw [show 9*buyer (3*u)-1=4812815321+13759414272*u by dsimp [buyer];omega]
    exact row 4812815321 13759414272 21 5019011 14348907 u (by decide) (by decide +kernel)
  have lower := (label_iterate inv 21 (buyer (3*u))).trans
    ((Iff.of_eq (congrArg P lo)).trans (label_iterate inv 1 (2*head u+1)).symm)
  have upper := (label_iterate inv 21 (9*buyer (3*u)-1)).trans (Iff.of_eq (congrArg P hi))
  change (P (buyer (3*u)) ↔ P (9*buyer (3*u)-1)) ↔ _
  exact ⟨fun h => (lower.symm.trans (h.trans upper)).symm,
        fun h => lower.trans (h.symm.trans upper.symm)⟩

#print axioms true_source
#print axioms adjacent_iff
end CollatzConjecture.OneFamilySparse14310Adjacent
