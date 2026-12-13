import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! First passage is the only clock escape on actual sparse parents (part think-21c87446bb51,
worker w21c8 for @erichou, Fable 5.2). This module proves no Step and no descent. It shows
that at a sparse parent with a cheap lower arm the comparison under the original Below is,
for the label ReachesOne, exactly a first passage of the upper arm below `B/K`, that such a
first passage is sound for every invariant label, and that an arm which is never affordable
is itself a counterexample. It complements `TriplingUnpaidSparseResidual` (two-clock Meet)
with a one-arm statement and an explicit threshold. -/
namespace CollatzConjecture.TriplingResidualFirstPassage

open Function TriplingOneFamilySparseRequests

/-- The arm starting at `x` is affordable at the parent `B`: some positive ordinary
shortcut iterate `y` of `x` has `K*y ≤ B`. The clock is unbounded and depends on the input. -/
def Cheap (K B x : ℕ) : Prop :=
  ∃ i : ℕ, 0<shortcutStep^[i] x ∧ K*shortcutStep^[i] x≤B

theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => exact (hp n).trans (ih (shortcutStep n))

/-- A cheap arm carries the label of one under the ORIGINAL Below of a sparse parent,
for every shortcut-invariant label. -/
theorem cheap_label {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B x : ℕ}
    (hit : sparse fuel rays B=true)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B)
    (cheap : Cheap K B x) : P x ↔ P 1 := by
  obtain ⟨i,pos,le⟩ := cheap
  have cash : K*shortcutStep^[i] x≤rank fuel rays K B := by
    rw [rank_at_sparse hit]
    exact le
  exact (label hp i x).trans (interval raw bounds hp below pos cash)

/-- First passage of both physical arms is a sound certificate at the original sparse
rank, with no bound on either clock. -/
theorem first_passage_sound {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hit : sparse fuel rays B=true)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B)
    (lower : Cheap K B B) (upper : Cheap K B (9*B-1)) : Q P B :=
  (cheap_label raw bounds hp hit below lower).trans
    (cheap_label raw bounds hp hit below upper).symm

/-- An arm that reaches one is cheap at every parent `B ≥ K`. -/
theorem cheap_of_reachesOne {K B x : ℕ} (big : K≤B) (h : ReachesOne x) : Cheap K B x := by
  obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut x).mp h
  refine ⟨i,?_,?_⟩
  · rw [hi]; exact Nat.one_pos
  · rw [hi,Nat.mul_one]; exact big

/-- A truly unpaid integer. If an arm is never affordable at a parent `B ≥ K`, that arm
does not reach one. No Below, rank or sparse hypothesis is used. -/
theorem counterexample_of_never_cheap {K B x : ℕ} (big : K≤B) (never : ¬Cheap K B x) :
    ¬ReachesOne x :=
  fun h => never (cheap_of_reachesOne big h)

/-- Converse of soundness on actual integers. At a sparse parent `B ≥ K` whose lower arm is
cheap, every proof of the comparison under a true original Below is a first passage of the
upper arm. Gates, meetings and input-dependent words pay no integer that first passage misses. -/
theorem first_passage_of_agreement {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) {B : ℕ} (big : K≤B)
    (hit : sparse fuel rays B=true) (lower : Cheap K B B)
    (below : TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B)
    (q : Q ReachesOne B) : Cheap K B (9*B-1) := by
  have one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩
  have hB : ReachesOne B := (cheap_label raw bounds invariant hit below lower).mpr one
  exact cheap_of_reachesOne big (q.mp hB)

/-- Pointwise normal form of Step for the label ReachesOne. -/
theorem step_iff_first_passage {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) {B : ℕ} (big : K≤B)
    (hit : sparse fuel rays B=true) (lower : Cheap K B B) :
    (TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B) ↔
      (TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Cheap K B (9*B-1)) := by
  constructor
  · intro step below
    exact first_passage_of_agreement raw bounds big hit lower below (step below)
  · intro passage below
    exact first_passage_sound raw bounds invariant hit below lower (passage below)

/-- Relative equivalence, conditional form. Let `R` be any set of sparse parents `B ≥ K`
with a cheap lower arm, and suppose the comparison is proved at every sparse parent outside
`R` under its original Below. Then global convergence is equivalent to the statement that
at every parent of `R` the original Below forces a first passage of the upper arm. By
`step_iff_first_passage` the right side is exactly Step on `R` for the label ReachesOne.
SourceRule and RayBounds are the two finite-certificate inputs. -/
theorem collatz_iff_conditional_first_passage {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) (R : ℕ → Prop)
    (lower : ∀ B, 0<B → sparse fuel rays B=true → R B → K≤B ∧ Cheap K B B)
    (rest : ∀ B, 0<B → sparse fuel rays B=true → ¬R B →
      TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B) :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ B, 0<B → sparse fuel rays B=true → R B →
        TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Cheap K B (9*B-1) := by
  constructor
  · intro all B pos hit r _
    exact cheap_of_reachesOne (lower B pos hit r).1 (all _ (by omega))
  · intro passage n pn
    have step : ∀ B, 0<B → sparse fuel rays B=true →
        TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B := by
      intro B pos hit below
      by_cases r : R B
      · exact first_passage_sound raw bounds invariant hit below (lower B pos hit r).2
          (passage B pos hit r below)
      · exact rest B pos hit r below
    have gates : ∀ B, 0<B → sparse fuel rays B=true → Q ReachesOne B := by
      intro B pos hit
      obtain ⟨_,_,_,_,_,pr,_⟩ := sparse_iff.mp hit
      exact agreement raw bounds invariant step pos (by omega)
    exact (constant_of_sparse raw bounds invariant gates n pn).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)

/-- Relative equivalence, unconditional form: under the same hypotheses global convergence
is equivalent to first passage of the upper arm at every parent of `R`. -/
theorem collatz_iff_first_passage {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) (R : ℕ → Prop)
    (lower : ∀ B, 0<B → sparse fuel rays B=true → R B → K≤B ∧ Cheap K B B)
    (rest : ∀ B, 0<B → sparse fuel rays B=true → ¬R B →
      TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B) :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ B, 0<B → sparse fuel rays B=true → R B → Cheap K B (9*B-1) := by
  constructor
  · intro all B pos hit r
    exact cheap_of_reachesOne (lower B pos hit r).1 (all _ (by omega))
  · intro passage
    exact (collatz_iff_conditional_first_passage raw bounds R lower rest).mpr
      (fun B pos hit r _ => passage B pos hit r)

/-- Failure form. Under the same hypotheses, global convergence fails exactly when some
parent of `R` has an upper arm that is never affordable, and that arm does not reach one. -/
theorem failure_iff_never_cheap {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) (R : ℕ → Prop)
    (lower : ∀ B, 0<B → sparse fuel rays B=true → R B → K≤B ∧ Cheap K B B)
    (rest : ∀ B, 0<B → sparse fuel rays B=true → ¬R B →
      TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B) :
    (¬ ∀ n, 0<n → ReachesOne n) ↔
      ∃ B, 0<B ∧ sparse fuel rays B=true ∧ R B ∧ ¬Cheap K B (9*B-1) ∧
        ¬ReachesOne (9*B-1) := by
  constructor
  · intro failure
    by_contra none
    apply failure
    apply (collatz_iff_first_passage raw bounds R lower rest).mpr
    intro B pos hit r
    by_contra bad
    exact none ⟨B,pos,hit,r,bad,
      counterexample_of_never_cheap (lower B pos hit r).1 bad⟩
  · rintro ⟨B,pos,_,_,_,bad⟩ all
    exact bad (all _ (by omega))

#print axioms first_passage_sound
#print axioms counterexample_of_never_cheap
#print axioms first_passage_of_agreement
#print axioms step_iff_first_passage
#print axioms collatz_iff_conditional_first_passage
#print axioms collatz_iff_first_passage
#print axioms failure_iff_never_cheap
end CollatzConjecture.TriplingResidualFirstPassage
