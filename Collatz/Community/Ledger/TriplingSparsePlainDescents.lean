import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

namespace CollatzConjecture.TriplingOneFamilySparseRequests
open Function TriplingAffineRoute

private theorem label_iterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n m : ℕ) : P n ↔ P (shortcutStep^[m] n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hp _)

theorem Q_of_plain_descents {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B) (m₁ m₂ : ℕ)
    (p₁ : 0 < shortcutStep^[m₁] B) (c₁ : K * shortcutStep^[m₁] B ≤ rank fuel rays K B)
    (p₂ : 0 < shortcutStep^[m₂] (9*B-1))
    (c₂ : K * shortcutStep^[m₂] (9*B-1) ≤ rank fuel rays K B) : Q P B := by
  have lo := (label_iterate hp B m₁).trans (interval raw bounds hp below p₁ c₁)
  have hi := (label_iterate hp (9*B-1) m₂).trans (interval raw bounds hp below p₂ c₂)
  exact lo.trans hi.symm

theorem Q_of_plain_descents_le {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B) (hK : 0 < K) (m₁ m₂ : ℕ)
    (p₁ : 0 < shortcutStep^[m₁] B) (c₁ : K * shortcutStep^[m₁] B ≤ B)
    (p₂ : 0 < shortcutStep^[m₂] (9*B-1)) (c₂ : K * shortcutStep^[m₂] (9*B-1) ≤ B) :
    Q P B := by
  have floorB : B ≤ rank fuel rays K B := by
    unfold rank
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left B (by omega)
  exact Q_of_plain_descents raw bounds hp below m₁ m₂ p₁ (c₁.trans floorB) p₂ (c₂.trans floorB)

#print axioms Q_of_plain_descents
#print axioms Q_of_plain_descents_le
end CollatzConjecture.TriplingOneFamilySparseRequests
