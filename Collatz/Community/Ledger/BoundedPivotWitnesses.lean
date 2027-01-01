import Collatz.Community.Ledger.ActualSparseIncidence

/-! A finite reverse selection with height bounds for prescribed true pivots.
A row ignores requests with no qualifying small issuer. This only changes
entries strictly above the diagonal of the initial matrix of path sums. -/

namespace CollatzConjecture.BoundedPivotWitnesses

open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open Relation Matrix

open TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- Some positive representative of this component lies strictly below m. -/
def Low (m x : ℕ) := ∃ y, 0 < y ∧ y < m ∧ OneFamilyComponentMinimum.Joined y x

private theorem low_step (m x : ℕ) : Low m x ↔ Low m (shortcutStep x) := by
  unfold Low
  exact exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => joined_step y x

private theorem low_self {x m : ℕ} (pos : 0 < x) (lt : x < m) : Low m x :=
  ⟨x, pos, lt, 0, 0, rfl⟩

private theorem low_up {m x : ℕ} (h : Low m x) : Low (m + 1) x := by
  obtain ⟨y, py, lt, meet⟩ := h
  exact ⟨y, py, by omega, meet⟩

/-- Every issued c = 10 + 144k meets 1 + 18k in four versus one steps. -/
theorem lower_rep (k : ℕ) : shortcutStep^[4] (B k) = shortcutStep (1 + 18 * k) := by
  have a : shortcutStep (B k) = 5 + 72*k := by
    unfold B
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  have b : shortcutStep (5 + 72*k) = 8 + 108*k := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  have c : shortcutStep (8 + 108*k) = 4 + 54*k := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (B k)))) = _
  rw [a, b, c, shortcutStep_of_mod_two_eq_zero (by omega),
    shortcutStep_of_mod_two_eq_one (by omega)]
  omega

/-- The smaller issuer must have a large request and a distinct second
request in the retained price range. -/
def TwoRequests (m : ℕ) : Prop :=
  ∃ a b, Request m a ∧ Request m b ∧ a ≠ b ∧ 8 * m + 2 ≤ a ∧ m < 4 * b

def Usable (m c : ℕ) : Prop :=
  Request m c ∧ m < 4 * c ∧ ¬(Low m c ∧ Low m (9*c-1)) ∧
    ((Low (m+1) c ∧ Low (m+1) (9*c-1)) ∨ TwoRequests m)

private theorem high_price {m c : ℕ} (rq : Request m c)
    (high : ¬(Low m c ∧ Low m (9*c-1))) : m < 4 * c := by
  obtain ⟨r, mem, t, _, rfl⟩ := rq
  have pc := ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 t).1
  by_contra sm
  refine high ⟨low_self pc (by omega), ?_⟩
  exact ⟨4 * parent r t - 1, by omega, by omega, 2, 0, upper_rep pc⟩

private theorem two_of_internal {m a : ℕ} (gt : 1 < m) (live : ¬Low m m)
    (rq : Request m a) (l : ¬Low m a) (u : ¬Low m (9*a-1)) : TwoRequests m := by
  have big : 8*m + 2 ≤ a := by
    obtain ⟨r, mem, t, _, he⟩ := rq
    have mod := ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 t).2.1
    rw [he] at mod
    obtain ⟨k, rfl⟩ : ∃ k, a = B k := ⟨_, TriplingSparsePivotWallet.family_index mod⟩
    by_contra h
    unfold B at h
    exact l ⟨1+18*k, by omega, by omega, 1, 4, (lower_rep k).symm⟩
  by_contra no
  have gates : ∀ r ∈ paperRequests, ∀ t, source r t = m → Q (Low m) (parent r t) := by
    intro r mem t src
    let b := parent r t
    have rb : Request m b := ⟨r, mem, t, src, rfl⟩
    by_cases eq : a = b
    · change Low m b ↔ Low m (9*b-1)
      rw [← eq]
      exact iff_of_false l u
    by_cases h : Low m b ∧ Low m (9*b-1)
    · exact iff_of_true h.1 h.2
    exact False.elim (no ⟨a, b, rq, rb, eq, big, high_price rb h⟩)
  obtain ⟨y, py, lt, eq⟩ :=
    OneFamilyPaperSourceRule.sourceRule_paperRequests (Low m) (low_step m) m gt gates
  exact live (eq.mpr (low_self py lt))

/-- If there is no large internal edge and separate exit, the admissible
path stays inside components represented at or below its own start. -/
theorem usable_path {m : ℕ} (hm : 1 < m) :
    ∃ y, 0 < y ∧ y < m ∧ ∃ s : Finset ℕ,
      (∀ c ∈ s, Usable m c) ∧ Boundary id s m y := by
  classical
  let R := Move id (Usable m)
  let P := EqvGen R m
  have eqv := EqvGen.is_equivalence R
  have start : P m := eqv.refl _
  have carry {a b : ℕ} (h : R a b) : P a ↔ P b := by
    have e : EqvGen R a b := .rel _ _ h
    exact ⟨fun ha => eqv.trans ha e, fun hb => eqv.trans hb (eqv.symm e)⟩
  have inv : ∀ n, P n ↔ P (shortcutStep n) := fun _ => carry (Or.inl rfl)
  suffices ∃ y, 0 < y ∧ y < m ∧ P y by
    obtain ⟨y, py, lt, path⟩ := this
    exact ⟨y, py, lt, support path⟩
  by_contra no
  have outside {x} (px : P x) : ¬Low m x := by
    rintro ⟨y, py, lt, meet⟩
    exact no ⟨y, py, lt, (joined_label inv meet).mpr px⟩
  have ceiling (poor : ¬TwoRequests m) {x} (px : P x) : Low (m+1) x := by
    have prop {a b} (h : EqvGen R a b) : Low (m+1) a ↔ Low (m+1) b := by
      induction h with
      | rel a b e =>
        rcases e with rfl | ⟨c, ok, rfl, rfl⟩
        · exact low_step _ _
        · obtain ⟨l, r⟩ := ok.2.2.2.resolve_right poor
          exact iff_of_true l r
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    exact (prop px).mp (low_self (by omega) (by omega))
  have gates : ∀ r ∈ paperRequests, ∀ t, source r t = m → Q P (parent r t) := by
    intro r mem t src
    let c := parent r t
    have rq : Request m c := ⟨r, mem, t, src, rfl⟩
    by_cases h : P c ∨ P (9*c-1)
    · have high : ¬(Low m c ∧ Low m (9*c-1)) :=
        fun a => h.elim (fun b => outside b a.1) (fun b => outside b a.2)
      refine carry (Or.inr ⟨c, ⟨rq, high_price rq high, high, ?_⟩, rfl, rfl⟩)
      by_cases rich : TwoRequests m
      · exact Or.inr rich
      left
      rcases h with l | u
      · refine ⟨ceiling rich l, ?_⟩
        by_cases sm : Low m (9*c-1)
        · exact low_up sm
        exact (rich (two_of_internal hm (outside start) rq (outside l) sm)).elim
      · refine ⟨?_, ceiling rich u⟩
        by_cases sm : Low m c
        · exact low_up sm
        exact (rich (two_of_internal hm (outside start) rq sm (outside u))).elim
    · exact iff_of_false (fun a => h (Or.inl a)) (fun a => h (Or.inr a))
  obtain ⟨y, py, lt, lab⟩ :=
    OneFamilyPaperSourceRule.sourceRule_paperRequests P inv m hm gates
  exact no ⟨y, py, lt, lab.mp start⟩

private def Side (p : ℕ) := EqvGen (Move B (fun j => SparsePivot j ∧ j ≠ p)) (B p)

private noncomputable def lab (p x : ℕ) : ZMod 2 := by
  classical
  exact if Side p x then 1 else 0

private theorem same {p x y : ℕ}
    (e : Move B (fun j => SparsePivot j ∧ j ≠ p) x y) :
    lab p x = lab p y := by
  classical
  have ev := EqvGen.is_equivalence (Move B (fun j => SparsePivot j ∧ j ≠ p))
  have h : Side p x ↔ Side p y :=
    ⟨fun a => ev.trans a (.rel _ _ e), fun a => ev.trans a (ev.symm (.rel _ _ e))⟩
  unfold lab
  exact if_congr h rfl rfl

private theorem invariant (p x : ℕ) : lab p x = lab p (shortcutStep x) :=
  same (Or.inl rfl)

private theorem separates {p : ℕ} (hp : SparsePivot p) :
    lab p (B p) + lab p (9 * B p - 1) = 1 := by
  have self : Side p (B p) := .refl _
  have no : ¬Side p (9 * B p - 1) := by
    intro h
    obtain ⟨s, hs, hb⟩ := support h
    have e : ({p} : Finset ℕ) = s :=
      unique_support (by simpa using hp) (fun i hi => (hs i hi).1)
        (fun _ _ => by rw [Finset.sum_singleton]) hb
    exact (hs p (e ▸ Finset.mem_singleton_self p)).2 rfl
  simp [lab, self, no]

/-- A nonzero test on a sparse comparison detects a forced pivot. -/
private theorem detects {p c : ℕ} (sp : TriplingMersenneSupport.S c)
    (ne : lab p c + lab p (9 * c - 1) ≠ 0) : OnPath c p := by
  obtain ⟨s, hs, hb⟩ := forced_expansion sp
  rw [hb _ (invariant p)] at ne
  obtain ⟨j, hj, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  by_cases e : j = p
  · exact e ▸ hs j hj
  · have he : lab p (B j) = lab p (9 * B j - 1) :=
      same (Or.inr ⟨j, ⟨(hs j hj).1, e⟩, rfl, rfl⟩)
    exact False.elim (nz (by rw [he, CharTwo.add_self_eq_zero]))

/-- A literal issuer within the individual pivot's height budget.
Different pivots may share this extra witness. -/
def LocalIssuer (p c : ℕ) : Prop :=
  ∃ t, 1 < t ∧ ComponentMin t ∧ t < 4 * B p ∧ Usable t c

private noncomputable def entry (p c : ℕ) : ZMod 2 := by
  classical
  exact if LocalIssuer p c then lab p c + lab p (9 * c - 1) else 0

private def Descent (y : ℕ → ℕ) (s : ℕ → Finset ℕ) : Prop :=
  ∀ m, 1 < m → 0 < y m ∧ y m < m ∧
    (∀ c ∈ s m, Usable m c) ∧ Boundary id (s m) m (y m)

private theorem exists_descent : ∃ y s, Descent y s := by
  have h (m : ℕ) : ∃ z : ℕ, ∃ t : Finset ℕ, 1 < m → 0 < z ∧ z < m ∧
      (∀ c ∈ t, Usable m c) ∧ Boundary id t m z := by
    by_cases gt : 1 < m
    · obtain ⟨z, pz, lt, t, ht⟩ := usable_path gt
      exact ⟨z, t, fun _ => ⟨pz, lt, ht⟩⟩
    · exact ⟨0, ∅, fun h => (gt h).elim⟩
  choose y s hs using h
  exact ⟨y, s, hs⟩

private noncomputable def column (s : ℕ → Finset ℕ) (p m : ℕ) :=
  ∑ c ∈ s m, entry p c

private theorem exact_column {y s} (d : Descent y s) {p m : ℕ} (gt : 1 < m)
    (mn : ComponentMin m) (small : m < 4 * B p) :
    column s p m = lab p m + lab p (y m) := by
  classical
  obtain ⟨_, _, ok, hb⟩ := d m gt
  rw [hb _ (invariant p)]
  apply Finset.sum_congr rfl
  intro c hc
  have h : LocalIssuer p c := ⟨m, gt, mn, small, ok c hc⟩
  simp [entry, h]

private theorem along (p x k : ℕ) : lab p x = lab p (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (invariant p x).trans (ih _)

/-- Descent to the root uses only component minima at most the start.
Truncating rows at their own budgets leaves the stated identity intact. -/
private theorem descend {y s} (d : Descent y s) (x : ℕ) (px : 0 < x) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
      ∀ p, x < 4 * B p → (L.map (column s p)).sum = lab p x + lab p 1 := by
  classical
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases gt : 1 < x
    · by_cases mn : ComponentMin x
      · obtain ⟨py, lt, _⟩ := d x gt
        obtain ⟨L, ok, eq⟩ := ih _ lt py
        refine ⟨x :: L, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | h
          · exact ⟨gt, mn, le_rfl⟩
          · obtain ⟨a, b, c⟩ := ok m h
            exact ⟨a, b, c.trans lt.le⟩
        · intro p budget
          rw [List.map_cons, List.sum_cons, exact_column d gt mn budget,
            eq p (lt.trans budget), add_assoc, ← add_assoc (lab p (y x)),
            CharTwo.add_self_eq_zero, zero_add]
      · unfold ComponentMin at mn
        push Not at mn
        obtain ⟨z, pz, ⟨i, j, meet⟩, lt⟩ := mn
        obtain ⟨L, ok, eq⟩ := ih z lt pz
        refine ⟨L, ?_, ?_⟩
        · intro m hm
          obtain ⟨a, b, c⟩ := ok m hm
          exact ⟨a, b, c.trans lt.le⟩
        · intro p budget
          rw [eq p (lt.trans budget), along p x i, meet, ← along p z j]
    · have one : x = 1 := by omega
      subst x
      exact ⟨[], by simp, fun p _ => by simp [CharTwo.add_self_eq_zero]⟩

private theorem expand_unit {y s} (d : Descent y s) (q : ℕ) (hq : SparsePivot q) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m < 4 * B q) ∧
      ∀ p, q ≤ p → (L.map (column s p)).sum = if p = q then 1 else 0 := by
  have bq : 0 < B q := by unfold B; omega
  obtain ⟨L, hl, el⟩ := descend d _ bq
  obtain ⟨R, hr, er⟩ := descend d (4 * B q - 1) (by omega)
  refine ⟨L ++ R, ?_, ?_⟩
  · intro m h
    rcases List.mem_append.mp h with a | a
    · obtain ⟨gt, mn, le⟩ := hl _ a
      exact ⟨gt, mn, by omega⟩
    · obtain ⟨gt, mn, le⟩ := hr _ a
      exact ⟨gt, mn, by omega⟩
  · intro p le
    have cmp : B q ≤ B p := by unfold B; omega
    rw [List.map_append, List.sum_append, el p (by omega), er p (by omega),
      along p (4 * B q - 1) 2, upper_rep bq, add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]
    by_cases e : p = q
    · subst p
      simpa using separates hq
    · have eq : lab p (B q) = lab p (9 * B q - 1) :=
        same (Or.inr ⟨q, ⟨hq, Ne.symm e⟩, rfl, rfl⟩)
      simp [eq, e, CharTwo.add_self_eq_zero]

variable {n : ℕ}

private theorem select_minima {y s} (d : Descent y s)
    (p : Fin n → ℕ) (ord : StrictMono p) (hp : ∀ j, SparsePivot (p j)) :
    ∃ m : Fin n → ℕ, Function.Injective m ∧
      (∀ j, 1 < m j ∧ ComponentMin (m j) ∧ m j < 4 * B (p j)) ∧
      (Matrix.of fun i j => column s (p i) (m j)).det ≠ 0 := by
  classical
  choose L ok h using fun j => expand_unit d _ (hp j)
  let v := fun (j : Fin n) (a : Fin (L j).length) (i : Fin n) =>
    column s (p i) ((L j).get a)
  let A := Matrix.of (fun i j => ∑ a, v j a i)
  have tri (i j : Fin n) (le : j ≤ i) : A i j = if i = j then 1 else 0 := by
    have he := h j (p i) (ord.monotone le)
    have sum : ((L j).map (column s (p i))).sum = A i j := by
      change _ = ∑ a, column s (p i) ((L j).get a)
      rw [← List.sum_ofFn]
      change _ = (List.ofFn (column s (p i) ∘ (L j).get)).sum
      rw [← List.map_ofFn, List.ofFn_get]
    rw [← sum, he]
    exact if_congr ord.injective.eq_iff rfl rfl
  have up : A.IsUpperTriangular := by
    intro i j lt
    have ne : i ≠ j := ne_of_gt lt
    simpa [ne] using tri i j lt.le
  have hd : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular up]
    simp [fun i => tri i i le_rfl]
  obtain ⟨a, ha⟩ := DependentIncidence.choose_column v hd
  let m := fun j => (L j).get (a j)
  exact ⟨m, DistinctIncidenceSelection.labels_injective (fun x i => column s (p i) x) m ha,
    fun j => ok j _ (List.get_mem (L j) (a j)), ha⟩

private theorem select_requests {y s} (d : Descent y s)
    (p m : Fin n → ℕ) (gt : ∀ j, 1 < m j)
    (hd : (Matrix.of fun i j => column s (p i) (m j)).det ≠ 0) :
    ∃ c : Fin n → ℕ, Function.Injective c ∧
      (∀ j, Usable (m j) (c j)) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ j, entry (p (σ j)) (c j) ≠ 0 := by
  classical
  let v := fun (j : Fin n) (a : ↥(s (m j))) (i : Fin n) => entry (p i) a.val
  have eq : (Matrix.of fun i j => ∑ a, v j a i) =
      Matrix.of (fun i j => column s (p i) (m j)) := by
    ext i j
    exact Finset.sum_coe_sort (s (m j)) (entry (p i))
  obtain ⟨a, ha⟩ := DependentIncidence.choose_column v (by rw [eq]; exact hd)
  let c := fun j => (a j).val
  refine ⟨c, DistinctIncidenceSelection.labels_injective (fun x i => entry (p i) x) c ha,
    fun j => (d (m j) (gt j)).2.2.1 _ (a j).property, ?_⟩
  exact DistinctIncidenceSelection.selected_incident (A := c)
    (fun x i => entry (p i) x) (fun i x => entry (p i) x ≠ 0) (fun _ _ h => h) ha

/-- The input is a prescribed finite list of true pivots in increasing
order. The distinct sources m respect the original height budgets.
The permutation assigns the requests to pivots. Each assigned request
also has a small issuer for that specific pivot, possibly shared. -/
structure Witnesses (p m c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Prop where
  distinct_minima : Function.Injective m
  distinct_requests : Function.Injective c
  heights : ∀ j, 1 < m j ∧ ComponentMin (m j) ∧ m j < 4 * B (p j)
  usable : ∀ j, Usable (m j) (c j)
  forced : ∀ j, OnPath (c j) (p (σ j))
  local_issuer : ∀ j, LocalIssuer (p (σ j)) (c j)
  prices : ∀ j, m j < 4 * c j ∧ c j < 196609 * m j ∧
    B (p (σ j)) ≤ c j ∧ c j < 196609 * (4 * B (p (σ j)) - 1)
  cross : ∀ i j, c i = B (p j) → σ i = j

theorem prescribed_pivots (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ := by
  classical
  obtain ⟨y, s, d⟩ := exists_descent
  obtain ⟨m, im, hm, hd⟩ := select_minima d p ord hp
  obtain ⟨c, ic, hc, σ, he⟩ := select_requests d p m (fun j => (hm j).1) hd
  have bd (j : Fin n) := request_bounds (hm j).2.1 (hc j).1
  have cond (j : Fin n) : LocalIssuer (p (σ j)) (c j) ∧ OnPath (c j) (p (σ j)) := by
    have nz := he j
    by_cases h : LocalIssuer (p (σ j)) (c j)
    · exact ⟨h, detects (bd j).1 (by simpa [entry, h] using nz)⟩
    · simp [entry, h] at nz
  refine ⟨m, c, σ, im, ic, hm, hc, fun j => (cond j).2,
    fun j => (cond j).1, ?_, ?_⟩
  · intro j
    obtain ⟨t, _, mn, small, req, _⟩ := (cond j).1
    have hi := (request_bounds mn req).2
    exact ⟨(hc j).2.1, (bd j).2, (cond j).2.2.1, by omega⟩
  · intro i j e
    have path := (cond i).2
    rw [e] at path
    exact ord.injective (self_only (hp j) path).symm

/-- In particular any violation of the individual height bound after
permutation requires two different component minima issuing this very
same request. Moreover the smaller issuer needs two different requests,
including one of price at least eight times its source plus two. -/
theorem Witnesses.collision {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : Witnesses p m c σ) {j : Fin n} (bad : 4 * B (p (σ j)) ≤ m j) :
    ∃ t, 1 < t ∧ ComponentMin t ∧ t < 4 * B (p (σ j)) ∧ t < m j ∧
      Request t (c j) ∧ Request (m j) (c j) ∧ TwoRequests t := by
  obtain ⟨t, gt, mn, lt, ht⟩ := w.local_issuer j
  refine ⟨t, gt, mn, lt, lt.trans_le bad, ht.1, (w.usable j).1, ?_⟩
  rcases ht.2.2.2 with pair | rich
  · have up {x : ℕ} (h : Low (t+1) x) : Low (m j) x := by
      obtain ⟨y, py, l, meet⟩ := h
      exact ⟨y, py, by omega, meet⟩
    exact ((w.usable j).2.2.1 ⟨up pair.1, up pair.2⟩).elim
  · exact rich

/-- An exceptional assigned request is strictly more expensive than its
assigned pivot and cannot itself be a true pivot. -/
theorem Witnesses.nonpivot {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : Witnesses p m c σ) {j : Fin n} (bad : 4 * B (p (σ j)) ≤ m j) :
    B (p (σ j)) < c j ∧ ∀ k, c j = B k → ¬SparsePivot k := by
  have bound := (w.prices j).1
  have lt : B (p (σ j)) < c j := by omega
  refine ⟨lt, ?_⟩
  intro k eq pk
  have path := w.forced j
  rw [eq] at path
  exact lt.ne (by rw [eq, self_only pk path])

#print axioms prescribed_pivots
#print axioms Witnesses.collision

end CollatzConjecture.BoundedPivotWitnesses
