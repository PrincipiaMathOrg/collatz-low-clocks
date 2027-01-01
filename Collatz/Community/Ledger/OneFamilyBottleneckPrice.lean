import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilyBottleneckPrice

open Relation
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyPaperRequestBounds (paper_ray_bounds)

abbrev Edge (k x y : ℕ) : Prop :=
  y = shortcutStep x ∨ (0 < x ∧ x % 9 = 1 ∧ V x ≤ k ∧ y = 9*x-1)

/-- Ordinary moves, in either direction, and all valid comparisons affordable at k. -/
abbrev Path (k : ℕ) := EqvGen (Edge k)

private theorem append {k z x y : ℕ} (walk : Path k x y) : Path k z x ↔ Path k z y :=
  ⟨fun a => EqvGen.trans _ _ _ a walk,
   fun a => EqvGen.trans _ _ _ a (EqvGen.symm _ _ walk)⟩

private theorem invariant (k z x : ℕ) : Path k z x ↔ Path k z (shortcutStep x) :=
  append (EqvGen.rel _ _ (.inl rfl))

private theorem gate {k z x : ℕ} (px : 0 < x) (adm : x % 9 = 1) (cost : V x ≤ k) :
    Q (Path k z) x := append (EqvGen.rel _ _ (.inr ⟨px, adm, cost, rfl⟩))

private theorem labels {k x y : ℕ} (walk : Path k x y) {P : ℕ → Prop}
    (inv : ∀ z, P z ↔ P (shortcutStep z))
    (buy : ∀ d, 0 < d → d % 9 = 1 → V d ≤ k → Q P d) : P x ↔ P y := by
  induction walk with
  | rel x y edge =>
    rcases edge with rfl | ⟨p, u, cheap, rfl⟩
    · exact inv x
    · exact buy x p u cheap
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The actual source sheets give a funded interval at an absolute cutoff. -/
theorem envelope {k N : ℕ}
    (cap : ∀ q ∈ paperRequests, ∀ t, TriplingOneFamilySparseRequests.source q t ≤ N →
      TriplingOneFamilySparseRequests.parent q t ≤ k) :
    ∀ y, 0 < y → y ≤ N → Path k 1 y := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro py small
    by_cases one : y = 1
    · subst y
      exact EqvGen.refl _
    let P := Path k 1
    have inv := invariant k 1
    have desc : ∃ z, 0 < z ∧ z < y ∧ (P y ↔ P z) := by
      cases flag : TriplingOneFamilySparseRequests.drops y (Nat.size y) y with
      | true =>
        exact TriplingOneFamilySparseRequests.drops_sound inv y _ _ flag
      | false =>
        apply OneFamilyPaperSourceRule.sourceRule_paperRequests P inv y (by omega)
        intro q mem t src
        obtain ⟨stride, bounds⟩ := paper_ray_bounds q mem
        obtain ⟨pos, profile, _⟩ := bounds t
        have hit : S (TriplingOneFamilySparseRequests.parent q t) :=
          TriplingOneFamilySparseRequests.sparse_of_request mem stride profile (src ▸ flag)
        have price := rank_at_sparse (K := 196609) hit
        apply gate pos (by omega)
        exact price.trans_le (cap q mem t (src.trans_le small))
    obtain ⟨z, pz, lt, eq⟩ := desc
    exact eq.mpr (ih z lt pz (lt.le.trans small))

/-- The last natural cofactor on each source sheet determines its entire cost
    over the positive interval through N. Empty sheets impose no price test. -/
def envelopeCheck (k N : ℕ) : Bool := paperRequests.all fun q =>
  decide (N < q.sourceBase ∨
    TriplingOneFamilySparseRequests.parent q ((N-q.sourceBase)/q.sourceStride) ≤ k)

theorem envelopeCheck_iff {k N : ℕ} : envelopeCheck k N = true ↔
    ∀ q ∈ paperRequests, ∀ t, TriplingOneFamilySparseRequests.source q t ≤ N →
      TriplingOneFamilySparseRequests.parent q t ≤ k := by
  unfold envelopeCheck
  rw [List.all_eq_true]
  constructor
  · intro pass q mem t le
    have test := of_decide_eq_true (pass q mem)
    change q.sourceBase + q.sourceStride*t ≤ N at le
    rcases test with empty | cash
    · omega
    obtain ⟨pos, bounds⟩ := paper_ray_bounds q mem
    have stride : 0 < q.sourceStride := by
      by_contra! bad
      have zero : q.sourceStride = 0 := by omega
      let a := 196609*q.sourceBase
      have lim := (bounds a).2.2
      change q.parentBase + q.parentStride*a < 196609*(q.sourceBase + q.sourceStride*a) at lim
      rw [zero, Nat.zero_mul, Nat.add_zero] at lim
      have large := Nat.le_mul_of_pos_left a pos
      dsimp [a] at large lim
      omega
    have bound : t ≤ (N-q.sourceBase)/q.sourceStride := by
      apply (Nat.le_div_iff_mul_le stride).mpr
      rw [Nat.mul_comm]
      omega
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q.parentStride bound) _) cash
  · intro caps q mem
    apply decide_eq_true
    by_cases e : N < q.sourceBase
    · exact Or.inl e
    apply Or.inr
    apply caps q mem
    change q.sourceBase + q.sourceStride * ((N-q.sourceBase)/q.sourceStride) ≤ N
    rw [Nat.mul_comm q.sourceStride]
    have := Nat.div_mul_le_self (N-q.sourceBase) q.sourceStride
    omega

theorem checked_interval {k N : ℕ} (ok : envelopeCheck k N = true) :
    ∀ y, 0 < y → y ≤ N → Path k 1 y := envelope (envelopeCheck_iff.mp ok)

private theorem physical_cap {x : ℕ} (px : 0 < x) : Path (196609*x-1) 1 x := by
  apply envelope (N := x) _ x px le_rfl
  intro q mem t le
  have bound := ((paper_ray_bounds q mem).2 t).2.2
  omega

/-- Minimum inclusive original Sparse budget connecting a positive start to 1. -/
noncomputable def R (x : ℕ) : ℕ := by
  classical
  exact if px : 0 < x then Nat.find (show ∃ k, Path k 1 x from ⟨_,physical_cap px⟩) else 0

theorem attained {x : ℕ} (px : 0 < x) : Path (R x) 1 x := by
  classical
  unfold R
  rw [dite_eq_left px]
  exact Nat.find_spec (show ∃ k, Path k 1 x from ⟨_,physical_cap px⟩)

theorem threshold {x k : ℕ} (px : 0 < x) : R x ≤ k ↔ Path k 1 x := by
  classical
  constructor
  · intro le
    exact (labels (attained px) (invariant k 1)
      (fun _ p u h => gate p u (h.trans le))).mp (EqvGen.refl 1)
  · intro route
    unfold R
    rw [dite_eq_left px]
    exact Nat.find_min' _ route

theorem price_bound {x : ℕ} (px : 0 < x) : R x < 196609*x := by
  have lim := (threshold px).mpr (physical_cap px)
  omega

theorem zero_iff {x : ℕ} (px : 0 < x) : R x = 0 ↔ ReachesOne x := by
  constructor
  · intro h
    have route : Path 0 1 x := (threshold px).mp h.le
    apply (labels route OneFamilyChainEndToEnd.reachesOne_shortcut_invariant _).mp
      (show ReachesOne 1 from ⟨0,rfl⟩)
    intro d pd _ cost
    have hp : 0 < V d := by
      unfold V TriplingOneFamilySparseRequests.rank
      split
      · exact pd
      · exact Nat.mul_pos (by decide) pd
    exact False.elim ((not_lt_of_ge cost) hp)
  · intro reaches
    obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut x).mp reaches
    have eq := OneFamilyChainEndToEnd.label_iterate (invariant 0 1) i x
    rw [hi] at eq
    exact Nat.eq_zero_of_le_zero ((threshold px).mpr (eq.mpr (EqvGen.refl 1)))

/-- The price bound also applies at every positive ordinary representative. -/
theorem same_price {x y i j : ℕ} (px : 0 < x) (py : 0 < y)
    (meet : shortcutStep^[i] x = shortcutStep^[j] y) : R x = R y := by
  have eq (k : ℕ) : Path k 1 x ↔ Path k 1 y := by
    have a := OneFamilyChainEndToEnd.label_iterate (invariant k 1) i x
    have b := OneFamilyChainEndToEnd.label_iterate (invariant k 1) j y
    rw [meet] at a
    exact a.trans b.symm
  exact le_antisymm ((threshold px).mpr ((eq _).mpr (attained py)))
    ((threshold py).mpr ((eq _).mp (attained px)))

/-- Every positive attained price is the retained buyer itself. Its two ports
    are distinguished by the actual strict-budget component of 1. -/
theorem critical {x : ℕ} (px : 0 < x) (positive : 0 < R x) :
    S (R x) ∧ V (R x) = R x ∧ R x % 144 = 10 ∧
      ¬ Q (Path (R x-1) 1) (R x) := by
  classical
  let k := R x-1
  have no : ¬ Path k 1 x := fun route => by
    have := (threshold px).mpr route
    dsimp [k] at this
    omega
  have needed : ∃ d, 0 < d ∧ d % 9 = 1 ∧ V d = R x ∧ ¬ Q (Path k 1) d := by
    by_contra none
    apply no
    apply (labels (attained px) (invariant k 1) _).mp (EqvGen.refl 1)
    intro d pd u cost
    rcases cost.eq_or_lt with eq | lt
    · exact Classical.byContradiction (fun miss => none ⟨d,pd,u,eq,miss⟩)
    · exact gate pd u (by dsimp [k]; omega)
  obtain ⟨d, pd, _, eq, miss⟩ := needed
  have hit : S d := by
    by_contra outside
    have dear : V d = 9*196609*d := by
      unfold V TriplingOneFamilySparseRequests.rank
      exact ite_eq_right outside
    have lo := price_bound pd
    have up : 0 < 9*d-1 := by omega
    have hi := price_bound up
    apply miss
    exact iff_of_true ((threshold pd).mp (by dsimp [k]; omega))
      ((threshold up).mp (by dsimp [k]; omega))
  have price : V d = d := rank_at_sparse hit
  have same : d = R x := price.symm.trans eq
  subst d
  exact ⟨hit,price,TriplingOneFamilySparseRequests.sparse_profile hit,miss⟩

theorem mod_three {x : ℕ} (px : 0 < x) (pr : 0 < R x) : R x % 3 = 1 := by
  have := (critical px pr).2.2.1
  omega

/-- The strict component indicator is a concrete separating predicate at the
    original physical buyer, with its original Below hypothesis discharged. -/
theorem original_cut {x : ℕ} (px : 0 < x) (pos : 0 < R x) :
    let r := R x
    TriplingAgreementBelowWith V (Path (r-1) 1) r ∧ ¬ Q (Path (r-1) 1) r := by
  obtain ⟨_,price,_,miss⟩ := critical px pos
  refine ⟨?_,miss⟩
  intro d pd adm lt
  apply gate pd adm
  change V d < V (R x) at lt
  rw [price] at lt
  omega

/-- Just before the attained price, the two ports belong to the two original
    components, in one of the two orientations. -/
theorem oriented {x : ℕ} (px : 0 < x) (pos : 0 < R x) :
    let r := R x
    (Path (r-1) 1 r ∧ Path (r-1) (9*r-1) x) ∨
      (Path (r-1) 1 (9*r-1) ∧ Path (r-1) r x) := by
  classical
  let r := R x
  let k := r-1
  have no : ¬ Path k 1 x := by
    intro h
    have le := (threshold px).mpr h
    dsimp [k,r] at le
    omega
  have single {d : ℕ} (hd : V d = r) : d = r := by
    have u : r % 3 = 1 := mod_three px pos
    unfold V TriplingOneFamilySparseRequests.rank at hd
    split at hd
    · exact hd
    · omega
  have join (z : ℕ) (lo : Path k 1 r ∨ Path k z r)
      (hi : Path k 1 (9*r-1) ∨ Path k z (9*r-1)) : Path k z x := by
    let P := fun y => Path k 1 y ∨ Path k z y
    have inv (y : ℕ) : P y ↔ P (shortcutStep y) :=
      or_congr (invariant k 1 y) (invariant k z y)
    have pay (d : ℕ) (pd : 0 < d) (u : d % 9 = 1) (cash : V d ≤ r) : Q P d := by
      rcases cash.eq_or_lt with eq | lt
      · rw [single eq]
        exact iff_of_true lo hi
      · have cheap : V d ≤ k := by dsimp [k]; omega
        exact or_congr (gate (z := 1) pd u cheap) (gate (z := z) pd u cheap)
    exact ((labels (attained px) inv pay).mp (Or.inl (EqvGen.refl 1))).resolve_left no
  have different : ¬ (Path k 1 r ↔ Path k 1 (9*r-1)) := (critical px pos).2.2.2
  by_cases lo : Path k 1 r
  · exact Or.inl ⟨lo,join _ (Or.inl lo) (Or.inr (EqvGen.refl _))⟩
  · have hi : Path k 1 (9*r-1) := Classical.byContradiction
          (fun missing => different (iff_of_false lo missing))
    exact Or.inr ⟨hi,join _ (Or.inr (EqvGen.refl _)) (Or.inl hi)⟩

end CollatzConjecture.OneFamilyBottleneckPrice
