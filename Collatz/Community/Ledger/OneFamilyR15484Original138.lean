import Collatz.Community.Ledger.OneFamilyR15484Radius138
import Collatz.Community.Ledger.OneFamilyR15484Original243

namespace CollatzConjecture.OneFamilyR15484Original138
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyR15484Guard243 (face first_price)
open OneFamilyR15484Radius138 (target donor original_of_price)

private theorem ratio_price (k : ℕ) : V (donor k) < V (target k) := by
  let v : ℕ := 5093359737583067930097017076130208063572987407863163359129887152 * (k + 1)
  have hv : 0 < v := by dsimp [v]; omega
  have eq0 : face (2187 * (1024 * v)) = target k := by
    dsimp [v, face, target]
    omega
  have eq1 : face (2048 * (1024 * v)) = donor k := by
    dsimp [v, face, donor]
    omega
  rw [← eq0, ← eq1]
  exact first_price OneFamilyR15484Original243.original_owners v hv

theorem original {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith V P (target k)) : Q P (target k) :=
  original_of_price hp k (ratio_price k) below

theorem original_sparse {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (pos : 0 < j) (phase : 2^14 * 3^138 ∣ j)
    (below : TriplingAgreementBelowWith V P (face j)) : Q P (face j) := by
  obtain ⟨u, rfl⟩ := phase
  cases u with
  | zero => simp at pos
  | succ k =>
    have width : 2^14 * 3^138 = 11406518012000429632637108577788687395874942424060659984811072718258176 := by decide +kernel
    have eq : face ((2^14 * 3^138) * (k+1)) = target k := by
      rw [width]
      unfold face target
      omega
    rw [eq] at below ⊢
    exact original hp k below

#print axioms ratio_price
#print axioms original
#print axioms original_sparse
end CollatzConjecture.OneFamilyR15484Original138
