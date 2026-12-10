import Collatz.Community.Ledger.TriplingSparsePlainDescents

namespace CollatzConjecture.TriplingSparseMergeDescents
open Function TriplingAffineRoute TriplingOneFamilySparseRequests

/-! Merge descents for the sparse one-family callback.

`TriplingSparsePlainDescents.Q_of_plain_descents` pays an arm of `Q` only when
the small point is itself a forward iterate of that arm. An inverse-word exit
produces instead an ordinary MERGE: the arm and a small point `y` have a common
forward iterate, at possibly different clocks. This file shows a merge pays the
same arm, so the sparse callback accepts merge certificates.

Nothing here adds a cylinder, a cofactor subclass or a fixed word: every
statement is universally quantified over the parent `B` and over the clocks.
-/

/-- A shortcut-invariant label is constant along forward iterates. -/
theorem label_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n m : ℕ) : P n ↔ P (shortcutStep^[m] n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hp _)

/-- A shortcut-invariant label cannot separate two points whose orbits merge,
whatever the two clocks are. -/
theorem label_merge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y a b : ℕ} (h : shortcutStep^[a] x = shortcutStep^[b] y) : P x ↔ P y := by
  have hx := label_iter hp x a
  have hy := label_iter hp y b
  rw [h] at hx
  exact hx.trans hy.symm

/-- Own restatement of the sparse one-family rank, so no foreign definition is
unfolded inside a tactic. -/
private theorem rank_eq (fuel : ℕ → ℕ) (rays : List RequestRay) (K n : ℕ) :
    rank fuel rays K n = if sparse fuel rays n = true then n else 9*K*n := rfl

/-- The rank is never below its own argument once the certificate constant is
positive: it is the argument on the sparse set and `9*K` times it outside. -/
private theorem rank_floor {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (hK : 0 < K) (B : ℕ) : B ≤ rank fuel rays K B := by
  rw [rank_eq]
  split
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left B (by omega)

/-- Merge form of the callback with the budget stated at the rank of `B`. -/
theorem Q_of_merges_rank {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B)
    {y₁ y₂ a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : shortcutStep^[a₁] B = shortcutStep^[b₁] y₁)
    (p₁ : 0 < y₁) (c₁ : K * y₁ ≤ rank fuel rays K B)
    (h₂ : shortcutStep^[a₂] (9*B-1) = shortcutStep^[b₂] y₂)
    (p₂ : 0 < y₂) (c₂ : K * y₂ ≤ rank fuel rays K B) : Q P B := by
  have lo := (label_merge hp h₁).trans (interval raw bounds hp below p₁ c₁)
  have hi := (label_merge hp h₂).trans (interval raw bounds hp below p₂ c₂)
  exact lo.trans hi.symm

/-- The requested merge callback. Both arms of `Q P B` merge with a point that
the certificate constant prices at or below `B` itself. -/
theorem Q_of_merges {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B) (hK : 0 < K)
    {y₁ y₂ a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : shortcutStep^[a₁] B = shortcutStep^[b₁] y₁)
    (p₁ : 0 < y₁) (c₁ : K * y₁ ≤ B)
    (h₂ : shortcutStep^[a₂] (9*B-1) = shortcutStep^[b₂] y₂)
    (p₂ : 0 < y₂) (c₂ : K * y₂ ≤ B) : Q P B :=
  Q_of_merges_rank raw bounds hp below h₁ p₁ (c₁.trans (rank_floor hK B))
    h₂ p₂ (c₂.trans (rank_floor hK B))

/-- If the two arms of the comparison merge with each other, the comparison is
free: no certificate constant, no budget and no agreement below are used. -/
theorem Q_of_arm_merge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B a b : ℕ} (h : shortcutStep^[a] B = shortcutStep^[b] (9*B-1)) : Q P B :=
  label_merge hp h

/-- `x` merges with a point priced at or below `B`. Label free. -/
def LowMerge (K B x : ℕ) : Prop :=
  ∃ a b y, shortcutStep^[a] x = shortcutStep^[b] y ∧ 0 < y ∧ K * y ≤ B

/-- A label-free merge certificate at the parent `B`: either both arms descend
by a merge, or the two arms merge with each other. -/
def MergeCert (K B : ℕ) : Prop :=
  (LowMerge K B B ∧ LowMerge K B (9*B-1)) ∨
    ∃ a b, shortcutStep^[a] B = shortcutStep^[b] (9*B-1)

/-- On the sparse set the rank of `B` is `B`, so a merge certificate needs no
positivity of `K` to pay the callback. -/
theorem callback_of_mergeCert {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hit : sparse fuel rays B = true)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B)
    (cert : MergeCert K B) : Q P B := by
  rcases cert with ⟨⟨a₁, b₁, y₁, h₁, p₁, c₁⟩, ⟨a₂, b₂, y₂, h₂, p₂, c₂⟩⟩ | ⟨a, b, h⟩
  · have floor : B ≤ rank fuel rays K B := (rank_at_sparse hit).ge
    exact Q_of_merges_rank raw bounds hp below h₁ p₁ (c₁.trans floor)
      h₂ p₂ (c₂.trans floor)
  · exact Q_of_arm_merge hp h

/-- A merge certificate at every sparse parent closes the whole one-family
comparison, for every admitted parent and not just the sparse ones. -/
theorem agreement_of_mergeCerts {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (certs : ∀ B, 0 < B → sparse fuel rays B = true → MergeCert K B)
    {B : ℕ} (pB : 0 < B) (adm : B % 9 = 1) : Q P B :=
  agreement raw bounds hp
    (fun c pc hitc belowc =>
      callback_of_mergeCert raw bounds hp hitc belowc (certs c pc hitc))
    pB adm

#print axioms label_iter
#print axioms label_merge
#print axioms Q_of_merges_rank
#print axioms Q_of_merges
#print axioms Q_of_arm_merge
#print axioms callback_of_mergeCert
#print axioms agreement_of_mergeCerts
end CollatzConjecture.TriplingSparseMergeDescents
