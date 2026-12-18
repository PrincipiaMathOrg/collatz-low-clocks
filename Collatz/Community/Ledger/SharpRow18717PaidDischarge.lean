import Collatz.Community.Ledger.SharpRow18717UnmergedPaid
import Collatz.Community.Ledger.AdjacentMergeRow18717

/-!
# Discharging `PaidSourceRefinement` on `t = 960+6561u` (part lean-d5eb44869e02)

* `orient` (every `t`): each odd exit `g = T^[14+2i] n` is either `Unmerged` or merges with
  `g-1`. Write `g+1 = 2^k q`, `q` odd, `k ≥ 1`. If `3^(k-1) q ≡ 1 (mod 4)` it is unmerged;
  otherwise `q ≡ 3^k (mod 4)` and `AdjacentMergeRow18717.adjacent_merge` gives
  `T^[k+2] (g-1) = T^[k+2] g`.
* `refinement`: on `t = 960+6561u` with a live source, `PaidSourceRefinement (rowParent t)`. The
  wallet point is `y = 80528665599+2^39 u` with `T^[25] y = n` (`predecessor_twentyfive`) and
  `196609 y ≤ rowParent t`, so `sourceWallet_of_fee` applies.
* `stepOn_liveRefinement`: literal original `StepOn` on every live parent of the refinement.
-/

namespace CollatzConjecture.SharpRow18717PaidDischarge

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open SharpRow18717OddExits SharpRow18717UnmergedPaid

/-- Every odd exit is unmerged or merges ordinarily with its upper companion, for every `t`. -/
theorem orient (t : ℕ) : ∀ i ≤ 3, OddExit t i → Unmerged t i ∨
    ∃ a b, shortcutStep^[a] (shortcutStep^[14+2*i] (rowSource t)) =
      shortcutStep^[b] (shortcutStep^[14+2*i] (rowSource t) - 1) := by
  intro i _ ex
  obtain ⟨odd, -⟩ := ex
  unfold Unmerged
  generalize shortcutStep^[14+2*i] (rowSource t) = g at odd ⊢
  obtain ⟨k, q, hq, hg⟩ := Nat.exists_eq_two_pow_mul_odd (show g + 1 ≠ 0 by omega)
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq
  obtain ⟨r, hr⟩ := odd
  have hk : 1 ≤ k := by
    by_contra h0
    obtain rfl : k = 0 := by omega
    rw [pow_zero, one_mul] at hg
    omega
  have h3 := AdjacentMergeRow18717.three_pow_mod_four (k - 1)
  have hmod : (3^(k-1)*q) % 4 = 1 ∨ (3^(k-1)*q) % 4 = 3 := by
    rw [Nat.mul_mod]
    rcases h3 with h | h <;> rw [h] <;> omega
  rcases hmod with h1 | h3'
  · exact Or.inl ⟨k, q, hq2, hg, h1⟩
  · right
    have hqk : q % 4 = 3^k % 4 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show j + 1 - 1 = j by omega] at h3' h3
      rw [pow_succ, Nat.mul_mod]
      rw [Nat.mul_mod] at h3'
      rcases h3 with h | h <;> rw [h] at h3' ⊢ <;> omega
    have m := AdjacentMergeRow18717.adjacent_merge k q hk hqk
    refine ⟨k + 2, k + 2, ?_⟩
    rw [show g = 2^k*q - 1 by omega, show 2^k*q - 1 - 1 = 2^k*q - 2 by omega]
    exact m.symm

/-- **Both clauses of `PaidSourceRefinement`** on `t = 960+6561u` with a live source. -/
theorem refinement (u : ℕ)
    (live : drops (rowSource (960+6561*u)) (rowSource (960+6561*u)).size
      (rowSource (960+6561*u)) = false) :
    PaidSourceRefinement (rowParent (960+6561*u)) := by
  refine ⟨960+6561*u, rfl, live, orient _, 80528665599+549755813888*u, 0, 25, by omega, ?_, ?_⟩
  · apply OriginalSparseSourceWallet.sourceWallet_of_fee
    unfold rowParent
    omega
  · rw [Function.iterate_zero_apply, AdjacentMergeRow18717.predecessor_twentyfive]
    rfl

/-- The live parents of the refinement `t = 960+6561u` of sharp row 18717. -/
def LiveRefinement (B : ℕ) : Prop :=
  ∃ u, B = rowParent (960+6561*u) ∧
    drops (rowSource (960+6561*u)) (rowSource (960+6561*u)).size (rowSource (960+6561*u)) = false

/-- **Literal original `StepOn`** on every live parent of the refinement. -/
theorem stepOn_liveRefinement : OneFamilyResidual.StepOn LiveRefinement := by
  intro P hp B pB sB mem below
  obtain ⟨u, hB, live⟩ := mem
  subst hB
  exact stepOn_paidSourceRefinement P hp _ pB sB (refinement u live) below

#print axioms orient
#print axioms refinement
#print axioms stepOn_liveRefinement

end CollatzConjecture.SharpRow18717PaidDischarge
