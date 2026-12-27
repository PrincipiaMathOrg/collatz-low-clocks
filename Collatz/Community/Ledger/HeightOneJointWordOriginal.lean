import Collatz.Community.Ledger.HeightOneJointWordPrice
import Collatz.Community.Ledger.Row314OriginalPeriodicAnchors

/-!
# Original payment of priced words on the two buyer grids

`HeightOneJointWordPrice` computes the exact affine map of a word of return blocks and shows that
both returned heads are affordable at every lift under a base and a stride inequality.  Here the
original intervals pay them: `Row314OriginalPeriodicAnchors.three` under the Three Rows `Below`
with fee `2 ^ 1029`, and `Row314OriginalPeriodicAnchors.sparse` under the Sparse `Below` with fee
`196609`.  `three_explicit_original` and `sparse_explicit_original` are literal progressions.
-/

namespace CollatzConjecture.HeightOneJointWordOriginal

open HeightOneJointReturn (Block returns)
open HeightOneJointWordPrice
open Row314OriginalPeriodicAnchors (At)

set_option exponentiation.threshold 4096

theorem at_of_reached {F B X : ℕ} (reached : Reached F B X) : At F B X := by
  obtain ⟨z, i, pos, cost, hit⟩ := reached
  exact ⟨z, i, 0, pos, cost, hit⟩

/-- Three Rows: a word whose base and stride inequalities hold is paid by the original interval at
every lift, under the original `Below` at that buyer. -/
theorem three_word (L : List (Block × ℕ)) (inside : ∀ x ∈ L, x.1 ∈ returns) {s : State}
    (run : compose ⟨0, 1, 176, 2187, 12⟩ L = some s) (pos : 0 < s.c)
    (base : 2 ^ 1029 * (27 * s.c - 7) ≤ 82 + 576 * (5 + 64 * s.K))
    (stride : 2 ^ 1029 * (27 * s.A) ≤ 36864 * s.M) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82 + 576 * (5 + 64 * (s.K + s.M * j)))) :
    ThreeLowPairRank.Q P (82 + 576 * (5 + 64 * (s.K + s.M * j))) := by
  obtain ⟨low, high⟩ := three_reached L inside run pos base stride j
  exact Row314OriginalPeriodicAnchors.three inv _ below (at_of_reached low) (at_of_reached high)

/-- Sparse: the same with fee `196609` and the Sparse `Below`. -/
theorem sparse_word (L : List (Block × ℕ)) (inside : ∀ x ∈ L, x.1 ∈ returns) {s : State}
    (run : compose ⟨0, 1, 2111, 2187, 12⟩ L = some s) (pos : 0 < s.c)
    (base : 196609 * (27 * s.c - 7) ≤ 10 + 144 * (247 + 256 * s.K))
    (stride : 196609 * (27 * s.A) ≤ 36864 * s.M) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P
      (10 + 144 * (247 + 256 * (s.K + s.M * j)))) :
    TriplingOneFamilySparseRequests.Q P (10 + 144 * (247 + 256 * (s.K + s.M * j))) := by
  obtain ⟨low, high⟩ := sparse_reached L inside run pos base stride j
  exact Row314OriginalPeriodicAnchors.sparse inv below (at_of_reached low) (at_of_reached high)

/-- The explicit Three Rows word of 151 blocks, at every lift of its progression. -/
theorem three_explicit_original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82 + 576 * (5 + 64 * (threeState.K + threeState.M * j)))) :
    ThreeLowPairRank.Q P (82 + 576 * (5 + 64 * (threeState.K + threeState.M * j))) :=
  three_word threeWord three_inside three_state three_positive three_word_base three_word_stride
    j inv below

/-- The explicit Sparse word of three blocks: `v = 247 + 256 * (173776194 + 268435456 * j)`. -/
theorem sparse_explicit_original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P
      (10 + 144 * (247 + 256 * (173776194 + 268435456 * j)))) :
    TriplingOneFamilySparseRequests.Q P (10 + 144 * (247 + 256 * (173776194 + 268435456 * j))) :=
  sparse_word sparseWord sparse_inside sparse_state sparse_positive sparse_word_base
    sparse_word_stride j inv below

#print axioms three_word
#print axioms sparse_word
#print axioms three_explicit_original
#print axioms sparse_explicit_original

end CollatzConjecture.HeightOneJointWordOriginal
