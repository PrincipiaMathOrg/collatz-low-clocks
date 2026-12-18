import Collatz.Community.Ledger.SparseMeetLocalization

/-! # A split sparse parent above every component minimum (n-efd126d9f4, Theorem 1)

Let `C` be a saturated set (`C x ↔ C (T x)`) with a least positive member `m > 1`, for example the
set of positive integers that do not reach `1`, or one nontrivial component.

* `split_parent`: there is a parent `B` in the sparse set `S` with `0 < B < 196609 * m` and exactly
  one of `B`, `9B - 1` in `C` (stated as `¬ (C B ↔ C (9B - 1))`).
* `split_parent_no_meet`: that `B` does not meet `9B - 1`.
* `counterexample_gives_split_parent`: if some positive integer does not reach `1`, the least such
  `m` has a sparse parent `B < 196609 * m` with `¬ Meet B (9B - 1)`.
* `meet_of_funded` (n-266366593e, Lemma 1 direction): under earlier sparse meets, if both `B` and
  `9B - 1` meet paid points (`196609 * y ≤ B`), then `B` meets `9B - 1`.

The proof of `split_parent` is the landed source rule read at the label `C` and the source `m`: the
orbit of `m` never goes below `m`, so the source-prefix test fails and every request of `m` is
sparse; if all of them agreed, the source rule would give a smaller positive member of `C`.

This is the contrapositive of the one-family reduction localized at a component minimum. It proves
no link. -/

namespace CollatzConjecture.ComponentMinimumSplitParent

open TriplingOneFamilySparseRequests OriginalWalletGraph

theorem split_parent {C : ℕ → Prop} (hC : ∀ x, C x ↔ C (shortcutStep x)) {m : ℕ}
    (hm : C m) (one : 1 < m) (least : ∀ y, 0 < y → C y → m ≤ y) :
    ∃ B, 0 < B ∧ TriplingMersenneSupport.S B ∧ B < 196609 * m ∧ ¬ (C B ↔ C (9*B-1)) := by
  by_contra hno
  have test : drops m (Nat.size m) m = false := by
    cases ht : drops m (Nat.size m) m with
    | false => rfl
    | true =>
      obtain ⟨y, py, lt, lab⟩ := drops_sound hC m _ _ ht
      exact absurd (least y py (lab.mp hm)) (by omega)
  obtain ⟨y, py, lt, lab⟩ :=
    OneFamilyPaperSourceRule.sourceRule_paperRequests C hC m one (by
      intro r mem t src
      obtain ⟨stride, h⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
      obtain ⟨pos, profile, bound⟩ := h t
      have hit : sparse Nat.size TriplingMersenneSupport.paperRequests (parent r t) = true :=
        sparse_of_request mem stride profile (by simpa only [src] using test)
      rw [src] at bound
      by_contra hq
      exact hno ⟨parent r t, pos, hit, bound, hq⟩)
  exact absurd (least y py (lab.mp hm)) (by omega)

theorem split_parent_no_meet {C : ℕ → Prop} (hC : ∀ x, C x ↔ C (shortcutStep x)) {m : ℕ}
    (hm : C m) (one : 1 < m) (least : ∀ y, 0 < y → C y → m ≤ y) :
    ∃ B, 0 < B ∧ TriplingMersenneSupport.S B ∧ B < 196609 * m ∧ ¬ Meet B (9*B-1) := by
  obtain ⟨B, pB, hB, lt, hq⟩ := split_parent hC hm one least
  exact ⟨B, pB, hB, lt, fun mt => hq (meet_label hC mt)⟩

theorem reachesOne_one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

/-- A failure of the conjecture puts a non-meeting sparse parent within the factor `196609` above
the least integer that does not reach `1`. -/
theorem counterexample_gives_split_parent (h : ∃ n, 0 < n ∧ ¬ ReachesOne n) :
    ∃ m B, 1 < m ∧ ¬ ReachesOne m ∧ (∀ y, 0 < y → y < m → ReachesOne y) ∧
      0 < B ∧ TriplingMersenneSupport.S B ∧ B < 196609 * m ∧ ¬ Meet B (9*B-1) := by
  classical
  have spec := Nat.find_spec h
  have least : ∀ y, 0 < y → ¬ ReachesOne y → Nat.find h ≤ y :=
    fun y py hy => Nat.find_min' h ⟨py, hy⟩
  have one : 1 < Nat.find h := by
    have ne : Nat.find h ≠ 1 := fun e => spec.2 (e ▸ reachesOne_one)
    have := spec.1
    omega
  have hC : ∀ x, ¬ ReachesOne x ↔ ¬ ReachesOne (shortcutStep x) :=
    fun x => not_congr (SparseMeetLocalization.reachesOne_step x)
  obtain ⟨B, pB, hB, lt, nm⟩ :=
    split_parent_no_meet (C := fun x => ¬ ReachesOne x) hC spec.2 one least
  refine ⟨Nat.find h, B, one, spec.2, ?_, pB, hB, lt, nm⟩
  intro y py ly
  by_contra hy
  exact absurd (least y py hy) (by omega)

/-- A point that meets a paid point reaches `1`, under earlier sparse meets. -/
theorem funded_meets_one {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (h : SparseMeetLocalization.EarlierMeets B) {x : ℕ} (f : Funded B x) : Meet x 1 := by
  obtain ⟨y, py, cy, m⟩ := f
  obtain ⟨i, hi⟩ :=
    (reachesOne_iff_shortcut y).mp (SparseMeetLocalization.reach_below hB h y py cy)
  exact meet_trans m ⟨i, 0, hi⟩

/-- Under earlier sparse meets, two funded arms meet. -/
theorem meet_of_funded {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (h : SparseMeetLocalization.EarlierMeets B)
    (f1 : Funded B B) (f2 : Funded B (9*B-1)) : Meet B (9*B-1) :=
  meet_trans (funded_meets_one hB h f1) (meet_symm (funded_meets_one hB h f2))

#print axioms split_parent
#print axioms counterexample_gives_split_parent
#print axioms meet_of_funded

end CollatzConjecture.ComponentMinimumSplitParent
