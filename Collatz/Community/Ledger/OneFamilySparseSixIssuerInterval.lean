import Collatz.Community.Ledger.OneFamilySparseTenBandCatalogue
import Collatz.Community.Ledger.OneFamilyResidual

namespace CollatzConjecture.OneFamilySparseSixIssuerInterval
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseTenBand (exceptional cheap_or_six catalogue)

/-- A remaining expensive paper request at the least positive opposite label.
All prices refer to the original caller B. -/
def Six (P : ℕ → Prop) (B x : ℕ) : Prop := ∀ r ∈ exceptional, ∀ j,
    source r j ≤ x → (∀ y, 0 < y → y < source r j → (P y ↔ P 1)) →
    (∀ f, drops (source r j) f (source r j)=false) →
    S (parent r j) → V B ≤ parent r j → Q P (parent r j)

theorem label {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {B x : ℕ}
    (below : TriplingAgreementBelowWith V P B) (px : 0 < x) (band : 8388608*x < 81*V B)
    (six : Six P B x) : P x ↔ P 1 := by
  classical
  by_contra different
  have ex : ∃ n, 0 < n ∧ ¬ (P n ↔ P 1) := ⟨x,px,different⟩
  let m := Nat.find ex
  have spec : 0 < m ∧ ¬ (P m ↔ P 1) := Nat.find_spec ex
  have mx : m ≤ x := Nat.find_min' ex ⟨px,different⟩
  have earlier (y : ℕ) (pos : 0 < y) (lt : y < m) : P y ↔ P 1 := by
    by_contra diff
    exact (Nat.find_min ex lt) ⟨pos,diff⟩
  have large : 1 < m := by
    by_contra! small
    have eq : m=1 := by omega
    exact spec.2 (by rw [eq])
  have retained (f : ℕ) : drops m f m=false := by
    cases e : drops m f m with
    | false => rfl
    | true =>
      obtain ⟨y,py,lt,eq⟩ := drops_sound inv m _ _ e
      exact False.elim (spec.2 (eq.trans (earlier y py lt)))
  apply spec.2
  obtain ⟨y,py,lt,eq⟩ := OneFamilyPaperSourceRule.sourceRule_paperRequests P inv m large (by
    intro r mem j src
    obtain ⟨stride,rule⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    obtain ⟨pos,profile,_⟩ := rule j
    have issued : S (parent r j) := sparse_of_request mem stride profile (by
      rw [src]
      exact retained _)
    by_cases cheap : parent r j < V B
    · apply below _ pos (by omega)
      change rank Nat.size paperRequests 196609 (parent r j) < V B
      rwa [rank_at_sparse issued]
    · rcases cheap_or_six r (List.all_eq_true.mp catalogue r mem) j with low | selected
      · rw [src] at low
        omega
      · apply six r selected j (src.symm ▸ mx)
        · simpa only [src] using earlier
        · simpa only [src] using retained
        · exact issued
        · omega)
  exact eq.trans (earlier y py lt)

#print axioms label
end CollatzConjecture.OneFamilySparseSixIssuerInterval
