import Collatz.Community.Ledger.RankCriterion

/-!
# Rank criteria: lists of payments over a base set, and the exact condition for a change of rank

Additions to `RankCriterion`, found by testing it on the row-314 head
`Row314CommonRank.open_steps_iff` (findings note `n-bdb2f687d1`, section 7, items 3 and 4).
Nothing here mentions the Collatz map, and the only import is `RankCriterion`.

* `stepOn_iff_of_paid_list`: a list of payments at one rank leaves a criterion on a base set `R`.
  `all_iff_stepOn_list` is the case `R = D`.  The relative form is what a criterion needs when the
  ledger publishes its base as an equivalence and not as a payment (`ThreeRow224Price.criterion`).
* `transfer_singleton_iff`: at one caller the hypothesis `keep` of `StepOn.transfer` is necessary
  and sufficient for moving a payment from a rank `W` to a rank `V`, when the goal is left free.
* `transfer_iff_reach`: the exact condition for a set of callers, by the closure `Reach`.
  `reach_of_keep` shows that `StepOn.transfer` is its one-step case.
* `circular_pair`, `no_common_rank`: two callers ordered one way by `W` and the other way by `V`
  are paid at their own ranks for a goal that fails at both, and no third rank receives both
  payments.

The statements about transfer quantify over all goals `Q`.  A certificate with named helpers
needs less: only its own helpers have to stay below the caller at the new rank.  In the ledger
instance, where the goal is `P b ↔ P (9 * b - 1)` for a shortcut-invariant label `P`, `keep` is
sufficient and not necessary; the exact condition there is the path criterion
`Row314FundedBasin.supports_iff_path`.

Search keywords: rank change, rank transfer, keep, necessary and sufficient, common rank, mixed
ranks, two ranks, cycle, list of payments, remaining criterion, relative refinement.
-/

namespace CollatzConjecture.RankCriterion

variable {α : Type*}

/-- Criteria on pointwise equivalent sets are equivalent. -/
theorem stepOn_congr {D : α → Prop} {W : α → ℕ} {Q : α → Prop} {S T : α → Prop}
    (same : ∀ b, S b ↔ T b) : StepOn D W Q S ↔ StepOn D W Q T :=
  ⟨StepOn.mono (fun b hb => (same b).mpr hb), StepOn.mono (fun b hb => (same b).mp hb)⟩

/-- List form of `stepOn_iff_of_paid`, relative to a base set `R`: the points of `R` that lie in
none of the paid sets carry the criterion.  `all_iff_stepOn_list` is the case `R = D`. -/
theorem stepOn_iff_of_paid_list {D : α → Prop} {W : α → ℕ} {Q : α → Prop} {R : α → Prop}
    {L : List (α → Prop)} (paid : ∀ C ∈ L, StepOn D W Q C) :
    StepOn D W Q R ↔ StepOn D W Q (fun b => R b ∧ ∀ C ∈ L, ¬ C b) := by
  have union : StepOn D W Q (fun b => ∃ C, C ∈ L ∧ C b) := by
    intro b h below
    obtain ⟨C, hC, hc⟩ := h
    exact paid C hC b hc below
  refine (stepOn_iff_of_paid (R := R) union).trans ⟨?_, ?_⟩
  · intro step b h below
    exact step b ⟨h.1, fun h' => h'.elim (fun C hC => h.2 C hC.1 hC.2)⟩ below
  · intro step b h below
    exact step b ⟨h.1, fun C hC hc => h.2 ⟨C, hC, hc⟩⟩ below

/-- A caller whose rank-induction hypothesis contains a helper where the goal fails is paid
vacuously. -/
theorem stepOn_singleton_of_failed_helper {D : α → Prop} {W : α → ℕ} {Q : α → Prop} {b c : α}
    (hc : D c) (lt : W c < W b) (fail : ¬ Q c) : StepOn D W Q (fun x => x = b) := by
  intro x hx below
  have hx' : x = b := hx
  subst hx'
  exact absurd (below c hc lt) fail

/-- At a single caller the hypothesis `keep` of `StepOn.transfer` is necessary and sufficient for
moving the payment from rank `W` to rank `V` with the goal left free. -/
theorem transfer_singleton_iff {D : α → Prop} {W V : α → ℕ} {b : α} :
    (∀ Q : α → Prop, StepOn D W Q (fun x => x = b) → StepOn D V Q (fun x => x = b)) ↔
      ∀ c, D c → W c < W b → V c < V b := by
  constructor
  · intro h c hc lt
    refine Decidable.byContradiction fun bad => ?_
    have paid : StepOn D W (fun x => V x < V b) (fun x => x = b) :=
      stepOn_singleton_of_failed_helper hc lt bad
    have self : V b < V b := h _ paid b rfl (fun x _ ltx => ltx)
    exact Nat.lt_irrefl _ self
  · intro keep Q paid
    refine StepOn.transfer (fun x hx => ?_) paid
    have hx' : x = b := hx
    subst hx'
    exact keep

/-- `Reach D W S A x`: the goal at `x` follows from the goal on `A` by payments of the set `S` at
rank `W`. -/
inductive Reach (D : α → Prop) (W : α → ℕ) (S A : α → Prop) : α → Prop
  | base {x : α} : A x → Reach D W S A x
  | step {x : α} : S x → (∀ c, D c → W c < W x → Reach D W S A c) → Reach D W S A x

/-- Reachability is sound: a goal paid on `S` at rank `W` and known on `A` holds at every
reachable point. -/
theorem reach_sound {D : α → Prop} {W : α → ℕ} {S A : α → Prop} {Q : α → Prop}
    (paid : StepOn D W Q S) (known : ∀ x, A x → Q x) {x : α} (r : Reach D W S A x) : Q x := by
  induction r with
  | base a => exact known _ a
  | step hs _ ih => exact paid _ hs (fun c hc lt => ih c hc lt)

/-- Exact condition for moving a payment of `S` from rank `W` to rank `V` with the goal left free:
every caller is reachable, by payments at `W`, from its helpers at `V`. -/
theorem transfer_iff_reach {D : α → Prop} {W V : α → ℕ} {S : α → Prop} :
    (∀ Q : α → Prop, StepOn D W Q S → StepOn D V Q S) ↔
      ∀ b, S b → Reach D W S (fun c => D c ∧ V c < V b) b := by
  constructor
  · intro h b hs
    exact h (Reach D W S (fun c => D c ∧ V c < V b)) (fun x hx below => Reach.step hx below) b hs
      (fun c hc lt => Reach.base ⟨hc, lt⟩)
  · intro reach Q paid b hs below
    exact reach_sound paid (fun x a => below x a.1 a.2) (reach b hs)

/-- `StepOn.transfer` is the one-step case of `transfer_iff_reach`. -/
theorem reach_of_keep {D : α → Prop} {W V : α → ℕ} {S : α → Prop}
    (keep : ∀ b, S b → ∀ c, D c → W c < W b → V c < V b) (b : α) (hs : S b) :
    Reach D W S (fun c => D c ∧ V c < V b) b :=
  Reach.step hs (fun c hc lt => Reach.base ⟨hc, keep b hs c hc lt⟩)

/-- Two points ordered one way by `W` and the other way by `V`: each is paid at its own rank for
a goal that fails at both.  This is `no_mixed_rank_union` for an arbitrary pair. -/
theorem circular_pair {D : α → Prop} {W V : α → ℕ} {b c : α} (hb : D b) (hc : D c)
    (wlt : W c < W b) (vlt : V b < V c) :
    ∃ Q : α → Prop, StepOn D W Q (fun x => x = b) ∧ StepOn D V Q (fun x => x = c) ∧
      (∀ x, x ≠ b → x ≠ c → Q x) ∧ ¬ Q b ∧ ¬ Q c :=
  ⟨fun x => x ≠ b ∧ x ≠ c,
    stepOn_singleton_of_failed_helper hc wlt (fun h => h.2 rfl),
    stepOn_singleton_of_failed_helper hb vlt (fun h => h.1 rfl),
    fun _ hb' hc' => ⟨hb', hc'⟩, fun h => h.1 rfl, fun h => h.2 rfl⟩

/-- Such a pair has no common rank: no `U` receives both payments with the goal left free. -/
theorem no_common_rank {D : α → Prop} {W V : α → ℕ} {b c : α} (hb : D b) (hc : D c)
    (wlt : W c < W b) (vlt : V b < V c) (U : α → ℕ) :
    ¬ ((∀ Q : α → Prop, StepOn D W Q (fun x => x = b) → StepOn D U Q (fun x => x = b)) ∧
       (∀ Q : α → Prop, StepOn D V Q (fun x => x = c) → StepOn D U Q (fun x => x = c))) := by
  rintro ⟨first, second⟩
  have one : U c < U b := transfer_singleton_iff.mp first c hc wlt
  have two : U b < U c := transfer_singleton_iff.mp second b hb vlt
  exact Nat.lt_asymm one two

end CollatzConjecture.RankCriterion

#print axioms CollatzConjecture.RankCriterion.stepOn_congr
#print axioms CollatzConjecture.RankCriterion.stepOn_iff_of_paid_list
#print axioms CollatzConjecture.RankCriterion.stepOn_singleton_of_failed_helper
#print axioms CollatzConjecture.RankCriterion.transfer_singleton_iff
#print axioms CollatzConjecture.RankCriterion.reach_sound
#print axioms CollatzConjecture.RankCriterion.transfer_iff_reach
#print axioms CollatzConjecture.RankCriterion.reach_of_keep
#print axioms CollatzConjecture.RankCriterion.circular_pair
#print axioms CollatzConjecture.RankCriterion.no_common_rank
