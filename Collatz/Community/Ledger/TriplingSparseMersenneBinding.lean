import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.TriplingSparseMersenneProgressions

/-!
# The two height-3 merger progressions are sparse parents with positive Q

Part lean-c46861098114. Binds @adriendeliege's landed common endpoint
(`TriplingSparseMersenneProgressions.published_progressions`) to @edwinhou's landed
membership `TriplingMersenneSupport.in_sparse`. For `J = 253+4374j` with
`j % 2048 ∈ {210, 419}`, the parent `B = 10+144·(2^(J+1)−4)/27`:
* is in the actual sparse request set `S` of the one-family certificate,
* has `3^(J−3) % 16384 = 9945` or `10417` respectively,
* satisfies the original comparison `Q P B` for every shortcut-invariant `P`, with no Below
  hypothesis, because `T^[J+19] B = T^[J+19] (9B−1)`.
So the sparse callback of `TriplingOneFamilySparseRequests.agreement` holds on these parents.
-/

namespace CollatzConjecture.TriplingSparseMersenneBinding

open TriplingAffineRoute TriplingMersenneArithmetic TriplingOneFamilySparseRequests

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x)
  | 0, _ => Iff.rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (iter_label hp n _)

private theorem arm (j r : ℕ) (hr : j % 2048 = r) :
    Nat.ModEq 16384 (3^(250+4374*j)) (12649*3097^r) := by
  have b : Nat.ModEq 16384 (3^4374) 3097 := by decide +kernel
  have g : Nat.ModEq 16384 (3^250) 12649 := by decide +kernel
  have per : Nat.ModEq 16384 (3097^2048) 1 := by decide +kernel
  rw [pow_add, pow_mul]
  apply g.mul
  apply (b.pow j).trans
  have e : j = r + 2048 * (j / 2048) := by omega
  conv_lhs => rw [e, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (Nat.ModEq.refl (3097^r)).mul (per.pow (j / 2048))

/-- The residues of `x = 3^(J−3)` on the two arms, `J = exponent j`. -/
theorem residue_arms (j : ℕ) :
    (j % 2048 = 210 → 3 ^ (exponent j - 3) % 16384 = 9945) ∧
      (j % 2048 = 419 → 3 ^ (exponent j - 3) % 16384 = 10417) := by
  have e : exponent j - 3 = 250 + 4374 * j := by unfold exponent; omega
  rw [e]
  have v1 : Nat.ModEq 16384 (12649*3097^210) 9945 := by decide +kernel
  have v2 : Nat.ModEq 16384 (12649*3097^419) 10417 := by decide +kernel
  exact ⟨fun h => (arm j 210 h).trans v1, fun h => (arm j 419 h).trans v2⟩

/-- The common endpoint, stated on the certificate's `parentIndex`. -/
theorem endpoint (j : ℕ) (hj : j % 2048 = 210 ∨ j % 2048 = 419) :
    shortcutStep^[exponent j + 19] (10 + 144 * parentIndex j) =
      shortcutStep^[exponent j + 19] (9 * (10 + 144 * parentIndex j) - 1) :=
  TriplingSparseMersenneProgressions.published_progressions j hj

/-- **Binding.** On both progressions the parent is in the actual sparse set `S`, and the
original comparison `Q P B` holds for every shortcut-invariant `P`. -/
theorem sparse_and_Q (j : ℕ) (hj : j % 2048 = 210 ∨ j % 2048 = 419) :
    TriplingMersenneSupport.S (10 + 144 * parentIndex j) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P (10 + 144 * parentIndex j) := by
  refine ⟨TriplingMersenneSupport.in_sparse j, fun P hp => ?_⟩
  have a := iter_label hp (exponent j + 19) (10 + 144 * parentIndex j)
  have b := iter_label hp (exponent j + 19) (9 * (10 + 144 * parentIndex j) - 1)
  rw [endpoint j hj] at a
  exact a.trans b.symm

/-- The sparse callback of `TriplingOneFamilySparseRequests.agreement` holds on these
parents, for any fuel, ray table and constant, under any Below (it is not used). -/
theorem callback_on_progressions {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (hj : j % 2048 = 210 ∨ j % 2048 = 419)
    (_below : TriplingAgreementBelowWith (rank fuel rays K) P (10 + 144 * parentIndex j)) :
    Q P (10 + 144 * parentIndex j) :=
  (sparse_and_Q j hj).2 P hp

#print axioms residue_arms
#print axioms endpoint
#print axioms sparse_and_Q
#print axioms callback_on_progressions
end CollatzConjecture.TriplingSparseMersenneBinding
