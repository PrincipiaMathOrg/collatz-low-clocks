import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! # Localization of the callback under earlier sparse meets (n-9cea713079, Theorem 2, Corollary 3)

Fix `B > 0` in the sparse set `S` and assume every earlier sparse parent `c < B` meets `9c-1`
(`OriginalWalletGraph.Meet`, ordinary meeting of the two shortcut orbits). Then, at the original
one-family rank `OneFamilyChainEndToEnd.V`:

* `below_of_meets`: every shortcut-invariant `P` satisfies the sparse Below at `B`;
* `reach_below`: every `y > 0` with `196609 * y ≤ B` reaches `1`;
* `callback_iff_meet`: the literal callback at `B` holds iff `B` meets `9B-1`;
* `least_failure`: the least sparse `B` without a meeting is the least sparse `B` where the callback
  fails;
* `stepOnS_iff_meets`: Step on `S` is the statement that every sparse parent meets `9B-1`.

So at the first open parent the sparse Below contributes exactly reach-1 below `B/K`, and the open
statement there is the plain meeting of `B` and `9B-1`. This is a strength statement; it proves no
link. -/

namespace CollatzConjecture.SparseMeetLocalization

open TriplingOneFamilySparseRequests OriginalWalletGraph

/-- Every earlier sparse parent meets its `9c-1`. -/
def EarlierMeets (B : ℕ) : Prop :=
  ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B → Meet c (9*c-1)

theorem below_aux {B : ℕ} (h : EarlierMeets B)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ n, ∀ c, OneFamilyChainEndToEnd.V c = n → 0 < c → n < B → Q P c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc pc lt
    by_cases sc : TriplingMersenneSupport.S c
    · have Vc := V_sparse sc
      exact meet_label hp (h c pc sc (by omega))
    · have below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P c := by
        intro c' pc' _ lt'
        exact ih (OneFamilyChainEndToEnd.V c') (by omega) c' rfl pc' (by omega)
      exact outside OneFamilyPaperSourceRule.sourceRule_paperRequests
        OneFamilyPaperRequestBounds.paper_ray_bounds hp pc (Bool.eq_false_iff.mpr sc) below

/-- Under earlier sparse meets, every invariant label satisfies the sparse Below at `B`. -/
theorem below_of_meets {B : ℕ} (hB : TriplingMersenneSupport.S B) (h : EarlierMeets B)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B := by
  have VB := V_sparse hB
  intro c pc _ lt
  exact below_aux h hp (OneFamilyChainEndToEnd.V c) c rfl pc (by omega)

theorem reachesOne_step (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- (i) Reach-1 below `B/K`. -/
theorem reach_below {B : ℕ} (hB : TriplingMersenneSupport.S B) (h : EarlierMeets B)
    (y : ℕ) (py : 0 < y) (cy : 196609*y ≤ B) : ReachesOne y := by
  have VB := V_sparse hB
  have e : ReachesOne y ↔ ReachesOne 1 :=
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds reachesOne_step
      (below_of_meets hB h reachesOne_step) py (le_of_le_of_eq cy VB.symm)
  exact e.mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

theorem callback_of_meet {B : ℕ} (m : Meet B (9*B-1)) : Callback B :=
  fun _ hp _ => meet_label hp m

/-- (ii) Under earlier sparse meets, the callback at `B` is the meeting of `B` and `9B-1`. -/
theorem callback_iff_meet {B : ℕ} (hB : TriplingMersenneSupport.S B) (h : EarlierMeets B) :
    Callback B ↔ Meet B (9*B-1) := by
  constructor
  · intro cb
    have hp : ∀ n, Meet B n ↔ Meet B (shortcutStep n) := fun n =>
      ⟨fun m => meet_trans m (meet_step n), fun m => meet_trans m (meet_symm (meet_step n))⟩
    have q : Q (Meet B) B := cb (Meet B) hp (below_of_meets hB h hp)
    exact q.mp (meet_refl B)
  · exact callback_of_meet

/-- Corollary: at the least sparse parent without a meeting the callback fails, and it holds at
every earlier sparse parent. -/
theorem least_failure {B : ℕ} (hB : TriplingMersenneSupport.S B) (h : EarlierMeets B)
    (hm : ¬ Meet B (9*B-1)) :
    ¬ Callback B ∧ ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B → Callback c :=
  ⟨fun cb => hm ((callback_iff_meet hB h).mp cb), fun c pc sc lt => callback_of_meet (h c pc sc lt)⟩

/-- Step on `S` is exactly: every sparse parent meets `9B-1`. -/
theorem stepOnS_iff_meets :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (9*B-1) := by
  rw [stepOnS_iff_callback]
  constructor
  · intro st B
    induction B using Nat.strong_induction_on with
    | _ B ih =>
      intro pB hB
      exact (callback_iff_meet hB (fun c pc sc lt => ih c lt pc sc)).mp (st B pB hB)
  · intro hm B pB hB
    exact callback_of_meet (hm B pB hB)

#print axioms below_of_meets
#print axioms reach_below
#print axioms callback_iff_meet
#print axioms least_failure
#print axioms stepOnS_iff_meets

end CollatzConjecture.SparseMeetLocalization
