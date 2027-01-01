import Collatz.Community.Ledger.PeelingPivotSelection
import Collatz.Community.Ledger.Row17504Dichotomy

/-! Pivots versus component minima (close-count §2–3, critic-423).

* Sorted interlacing (Theorem C), stated on paper in n-fdde05b8ae
  (matthewhart) and, for ordinary pivots, in n-3fe44c3dab (edwinhou):
  `minima_of_pivots` (glue on `PeelingPivotSelection.peeling_selection`),
  `pivots_of_minima` (glue on `ActualSparseIncidence.finite_selection`),
  their counting forms `card_minima`, `card_pivots`, and
  `no_pivot_iff_no_min`, with no Raw/Bounds hypotheses.
* The far-endpoint bijection (Theorem C′; the map σ of n-7783abfdc4):
  `phi : {p // SparsePivot p} ≃ {m // 1 < m ∧ ComponentMin m}` with
  `phi p < 4 B p` and `B p < 196609 phi p` (`phi_window`). Here `phi p` is
  the least positive member of the endpoint component of `p` that is cut
  off from 1 by deleting `p` (`Parent`, `parent_iff`). Spanning and the
  lower bound come from `Row17504Dichotomy.charge` with `c := 1`;
  separation is re-proved from `unique_support` (`del_separates`). -/

namespace CollatzConjecture.PivotMinimaBijection

open Relation
open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open Row17504Dichotomy (Del lab lab_edge lab_step lab_joined charge)

/-! ### Sorted interlacing (Theorem C of close-count; on paper in n-fdde05b8ae) -/

section Interlacing

variable {n : ℕ}

/-- C1: distinct minima for prescribed pivots (glue on `peeling_selection`). -/
theorem minima_of_pivots (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m : Fin n → ℕ, Function.Injective m ∧
      ∀ j, 1 < m j ∧ ComponentMin (m j) ∧ m j < 4 * B (p j) := by
  obtain ⟨m, c, inj, h⟩ := PeelingPivotSelection.peeling_selection p ord hp
  exact ⟨m, inj, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.2.2⟩⟩

/-- C2: distinct pivots for prescribed minima (glue on `finite_selection`). -/
theorem pivots_of_minima (I : Finset ℕ) (hI : ∀ m ∈ I, 1 < m ∧ ComponentMin m) :
    ∃ p : Fin I.card → ℕ, Function.Injective p ∧
      ∀ j, SparsePivot (p j) ∧ B (p j) < 196609 * I.orderEmbOfFin rfl j := by
  obtain ⟨c, p, σ, sel⟩ := ActualSparseIncidence.finite_selection I hI
  refine ⟨p, sel.pivots_distinct.of_comp, fun j => ⟨(sel.forced j).1, ?_⟩⟩
  have h1 := (sel.forced j).2.1
  have h2 := (sel.prices j).2.1
  omega

/-- Counting form of C1: at least as many minima below `4 B t` as pivots `≤ t`. -/
theorem card_minima (P : Finset ℕ) (hP : ∀ k ∈ P, SparsePivot k) {t : ℕ}
    (ht : ∀ k ∈ P, k ≤ t) :
    ∃ M : Finset ℕ, M.card = P.card ∧ ∀ m ∈ M, 1 < m ∧ ComponentMin m ∧ m < 4 * B t := by
  classical
  obtain ⟨m, inj, h⟩ := minima_of_pivots (P.orderEmbOfFin rfl)
    (P.orderEmbOfFin rfl).strictMono (fun j => hP _ (P.orderEmbOfFin_mem rfl j))
  refine ⟨Finset.univ.image m, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    have le := ht _ (P.orderEmbOfFin_mem rfl j)
    obtain ⟨a, b, c⟩ := h j
    refine ⟨a, b, ?_⟩
    have : B (P.orderEmbOfFin rfl j) ≤ B t := by unfold B; omega
    omega

/-- Counting form of C2: at least as many pivots with `B k < 196609 x` as minima `≤ x`. -/
theorem card_pivots (I : Finset ℕ) (hI : ∀ m ∈ I, 1 < m ∧ ComponentMin m) {x : ℕ}
    (hx : ∀ m ∈ I, m ≤ x) :
    ∃ Q : Finset ℕ, Q.card = I.card ∧ ∀ k ∈ Q, SparsePivot k ∧ B k < 196609 * x := by
  classical
  obtain ⟨p, inj, h⟩ := pivots_of_minima I hI
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  · intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    have le := hx _ (I.orderEmbOfFin_mem rfl j)
    refine ⟨(h j).1, ?_⟩
    have := (h j).2
    have : 196609 * I.orderEmbOfFin rfl j ≤ 196609 * x := Nat.mul_le_mul_left _ le
    omega

end Interlacing

/-- No true sparse pivot iff no component minimum above 1; no Raw/Bounds hypotheses. -/
theorem no_pivot_iff_no_min :
    (∀ k, ¬ SparsePivot k) ↔ ∀ m, 1 < m → ¬ ComponentMin m := by
  constructor
  · intro none m gt mn
    obtain ⟨p, -, h⟩ := pivots_of_minima {m}
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨gt, mn⟩)
    exact none _ (h ⟨0, by simp⟩).1
  · intro none k hk
    obtain ⟨m, -, h⟩ := minima_of_pivots (n := 1) (fun _ => k)
      (fun a b hab => absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl b))
      (fun _ => hk)
    exact none _ (h 0).1 (h 0).2.1

/-! ### Helpers on the graphs -/

theorem zo : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem z2 : ∀ {a b : ZMod 2}, a + b = 0 → a = b := by decide

theorem joined_symm {x y : ℕ} (h : OneFamilyComponentMinimum.Joined x y) : OneFamilyComponentMinimum.Joined y x := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨j, i, e.symm⟩

theorem joined_trans {x y z : ℕ} (a : OneFamilyComponentMinimum.Joined x y) (b : OneFamilyComponentMinimum.Joined y z) : OneFamilyComponentMinimum.Joined x z :=
  (joined_label (joined_step x) b).mp a

theorem move_iter (ok : ℕ → Prop) : ∀ (i x : ℕ), EqvGen (Move B ok) x (shortcutStep^[i] x)
  | 0, x => EqvGen.refl x
  | i+1, x => EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl)) (move_iter ok i (shortcutStep x))

theorem move_joined (ok : ℕ → Prop) {x y : ℕ} (h : OneFamilyComponentMinimum.Joined x y) : EqvGen (Move B ok) x y := by
  obtain ⟨i, j, e⟩ := h
  have a := move_iter ok i x
  have b := move_iter ok j y
  rw [e] at a
  exact EqvGen.trans _ _ _ a (EqvGen.symm _ _ b)

theorem move_mono {ok ok' : ℕ → Prop} (h : ∀ i, ok i → ok' i) {x y : ℕ}
    (e : EqvGen (Move B ok) x y) : EqvGen (Move B ok') x y := by
  induction e with
  | rel a b r =>
    rcases r with s | ⟨i, hi, rfl, rfl⟩
    · exact .rel _ _ (Or.inl s)
    · exact .rel _ _ (Or.inr ⟨i, h i hi, rfl, rfl⟩)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem lab_eq_one {p c z : ℕ} : lab p c z = 1 ↔ EqvGen (Del p) c z := by
  classical
  unfold lab
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

theorem lab_path {p c x y : ℕ} (h : EqvGen (Del p) x y) : lab p c x = lab p c y := by
  induction h with
  | rel _ _ e => exact lab_edge e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem lab_pivot {p c j : ℕ} (hj : SparsePivot j) (ne : j ≠ p) :
    lab p c (B j) + lab p c (9 * B j - 1) = 0 := by
  rw [lab_edge (Or.inr ⟨j, ⟨hj, ne⟩, rfl, rfl⟩), CharTwo.add_self_eq_zero]

/-- The class indicator of `c` in the graph of ordinary steps and the comparisons `ok`. -/
noncomputable def ind (ok : ℕ → Prop) (c z : ℕ) : ZMod 2 := by
  classical
  exact if EqvGen (Move B ok) c z then 1 else 0

theorem ind_eq_one {ok : ℕ → Prop} {c z : ℕ} : ind ok c z = 1 ↔ EqvGen (Move B ok) c z := by
  classical
  unfold ind
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

theorem ind_zero {ok : ℕ → Prop} {c z : ℕ} (h : ¬ EqvGen (Move B ok) c z) : ind ok c z = 0 := by
  rcases zo (ind ok c z) with a | a
  · exact a
  · exact absurd (ind_eq_one.mp a) h

theorem ind_edge {ok : ℕ → Prop} {c x y : ℕ} (e : Move B ok x y) : ind ok c x = ind ok c y := by
  classical
  have ev := EqvGen.is_equivalence (Move B ok)
  have h : EqvGen (Move B ok) c x ↔ EqvGen (Move B ok) c y :=
    ⟨fun a => ev.trans a (.rel _ _ e), fun a => ev.trans a (ev.symm (.rel _ _ e))⟩
  unfold ind
  exact if_congr h rfl rfl

theorem ind_step (ok : ℕ → Prop) (c x : ℕ) : ind ok c x = ind ok c (shortcutStep x) :=
  ind_edge (Or.inl rfl)

/-! ### Spanning and separation (from `Row17504Dichotomy.charge`) -/

/-- Every positive `x` is joined to 1 avoiding one (large) pivot. -/
theorem spans {x : ℕ} (px : 0 < x) : ∃ q, EqvGen (Del q) x 1 := by
  refine ⟨196609 * x, ?_⟩
  have h := charge (p := 196609 * x) (c := 1) px (by unfold B; omega)
  have one : lab (196609 * x) 1 1 = 1 := lab_eq_one.mpr (EqvGen.refl _)
  exact EqvGen.symm _ _ (lab_eq_one.mp (h.trans one))

/-- A path from any positive `x` to 1 through true pivots, by its support. -/
theorem tree_support {x : ℕ} (px : 0 < x) :
    ∃ s : Finset ℕ, (∀ j ∈ s, SparsePivot j) ∧ Boundary B s x 1 := by
  obtain ⟨q, h⟩ := spans px
  obtain ⟨s, hs, bd⟩ := support (show EqvGen (Move B (fun j => SparsePivot j ∧ j ≠ q)) x 1 from h)
  exact ⟨s, fun j hj => (hs j hj).1, bd⟩

/-- Deleting a true pivot cuts its two endpoints apart. -/
theorem del_separates {p : ℕ} (hp : SparsePivot p) : ¬ EqvGen (Del p) (B p) (9 * B p - 1) := by
  intro h
  obtain ⟨s, hs, hb⟩ :=
    support (show EqvGen (Move B (fun j => SparsePivot j ∧ j ≠ p)) (B p) (9 * B p - 1) from h)
  have e : ({p} : Finset ℕ) = s :=
    unique_support (by simpa using hp) (fun i hi => (hs i hi).1)
      (fun _ _ => by rw [Finset.sum_singleton]) hb
  exact (hs p (e ▸ Finset.mem_singleton_self p)).2 rfl

/-- Exactly one endpoint of a true pivot stays with 1 after deleting it. -/
theorem lab_sep {p : ℕ} (hp : SparsePivot p) : lab p 1 (B p) + lab p 1 (9 * B p - 1) = 1 := by
  obtain ⟨s, hs, bd⟩ := tree_support (x := B p) (by unfold B; omega)
  have h := bd (lab p 1) (lab_step p 1)
  have one : lab p 1 1 = 1 := lab_eq_one.mpr (EqvGen.refl _)
  have sep : ¬ (lab p 1 (B p) = 1 ∧ lab p 1 (9 * B p - 1) = 1) := by
    rintro ⟨a, b⟩
    exact del_separates hp
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ (lab_eq_one.mp a)) (lab_eq_one.mp b))
  rcases zo (lab p 1 (B p)) with a | a <;> rcases zo (lab p 1 (9 * B p - 1)) with b | b
  · exfalso
    have zero : ∑ j ∈ s, (lab p 1 (B j) + lab p 1 (9 * B j - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      by_cases e : j = p
      · rw [e, a, b, add_zero]
      · exact lab_pivot (hs j hj) e
    rw [zero, a, one] at h
    exact absurd h (by decide)
  · rw [a, b, zero_add]
  · rw [a, b, add_zero]
  · exact absurd ⟨a, b⟩ sep

/-- A pivot separating `x` from 1 lies in the support of every path from `x` to 1. -/
theorem mem_tree {s : Finset ℕ} {x p : ℕ} (hs : ∀ j ∈ s, SparsePivot j)
    (bd : Boundary B s x 1) (far : ¬ EqvGen (Del p) x 1) : p ∈ s := by
  by_contra no
  have h := bd (lab p 1) (lab_step p 1)
  have zero : ∑ j ∈ s, (lab p 1 (B j) + lab p 1 (9 * B j - 1)) = 0 :=
    Finset.sum_eq_zero (fun j hj => lab_pivot (hs j hj) (fun e => no (e ▸ hj)))
  rw [zero] at h
  have : lab p 1 x = 1 := (z2 h).trans (lab_eq_one.mpr (EqvGen.refl _))
  exact far (EqvGen.symm _ _ (lab_eq_one.mp this))

/-! ### The far-endpoint bijection (Theorem C′; the map of n-7783abfdc4) -/

/-- `m` is the minimum of the endpoint class of `p` farther from 1. -/
def Parent (p m : ℕ) : Prop :=
  SparsePivot p ∧ 1 < m ∧ ComponentMin m ∧ Incident m (B p) ∧ ¬ EqvGen (Del p) m 1

/-- The two-sided window for any far minimum. -/
theorem window {p m : ℕ} (pm : 0 < m) (mn : ComponentMin m) (hit : Incident m (B p))
    (far : ¬ EqvGen (Del p) m 1) : m < 4 * B p ∧ B p < 196609 * m := by
  refine ⟨pivot_price mn hit, ?_⟩
  by_contra big
  have c := charge (p := p) (c := 1) (z := m) pm (by omega)
  have : lab p 1 m = 1 := c.trans (lab_eq_one.mpr (EqvGen.refl _))
  exact far (EqvGen.symm _ _ (lab_eq_one.mp this))

theorem far_min {p : ℕ} (hp : SparsePivot p) :
    ∃ m, 1 < m ∧ ComponentMin m ∧ Incident m (B p) ∧ ¬ EqvGen (Del p) m 1 ∧
      m < 4 * B p ∧ B p < 196609 * m := by
  classical
  have one : lab p 1 1 = 1 := lab_eq_one.mpr (EqvGen.refl _)
  obtain ⟨e, he, e0, epos⟩ : ∃ e, (e = B p ∨ e = 9 * B p - 1) ∧ lab p 1 e = 0 ∧ 0 < e := by
    have s := lab_sep hp
    rcases zo (lab p 1 (B p)) with a | a
    · exact ⟨B p, Or.inl rfl, a, by unfold B; omega⟩
    · refine ⟨9 * B p - 1, Or.inr rfl, ?_, by unfold B; omega⟩
      rw [a] at s
      rcases zo (lab p 1 (9 * B p - 1)) with b | b
      · exact b
      · rw [b] at s; exact absurd s (by decide)
  have ex : ∃ z, 0 < z ∧ OneFamilyComponentMinimum.Joined e z := ⟨e, epos, 0, 0, rfl⟩
  obtain ⟨m, ⟨mpos, hm⟩, mmin⟩ : ∃ m, (0 < m ∧ OneFamilyComponentMinimum.Joined e m) ∧
      ∀ y, 0 < y ∧ OneFamilyComponentMinimum.Joined e y → m ≤ y :=
    ⟨Nat.find ex, Nat.find_spec ex, fun y hy => Nat.find_min' ex hy⟩
  have mn : ComponentMin m := fun y py hy => mmin y ⟨py, joined_trans hm hy⟩
  have m0 : lab p 1 m = 0 := (lab_joined hm).symm.trans e0
  have far : ¬ EqvGen (Del p) m 1 := by
    intro h
    have := lab_eq_one.mpr (EqvGen.symm _ _ h)
    rw [m0] at this
    exact absurd this (by decide)
  have gt : 1 < m := by
    by_contra le
    have e1 : m = 1 := by omega
    rw [e1, one] at m0
    exact absurd m0 (by decide)
  have hit : Incident m (B p) := by
    rcases he with rfl | rfl
    · exact Or.inl (joined_symm hm)
    · exact Or.inr (joined_symm hm)
  exact ⟨m, gt, mn, hit, far, window mpos mn hit far⟩

theorem parent_pivot {m : ℕ} (gt : 1 < m) (mn : ComponentMin m) :
    ∃ p, SparsePivot p ∧ Incident m (B p) ∧ ¬ EqvGen (Del p) m 1 ∧
      m < 4 * B p ∧ B p < 196609 * m := by
  classical
  obtain ⟨s, hs, bd⟩ := tree_support (x := m) (by omega)
  have h := bd (ind (fun _ => False) m) (ind_step _ m)
  have m1 : ind (fun _ => False) m m = 1 := ind_eq_one.mpr (EqvGen.refl _)
  -- with no comparisons allowed, the class of m is its ordinary component
  have cls1 : ∀ z, ind (fun _ => False) m z = 1 → OneFamilyComponentMinimum.Joined m z := by
    intro z hz
    have path := ind_eq_one.mp hz
    have key : ∀ {a b}, EqvGen (Move B (fun _ => False)) a b → (OneFamilyComponentMinimum.Joined m a ↔ OneFamilyComponentMinimum.Joined m b) := by
      intro a b e
      induction e with
      | rel a b r =>
        rcases r with rfl | ⟨i, hi, -, -⟩
        · exact joined_step m a
        · exact hi.elim
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    exact (key path).mp ⟨0, 0, rfl⟩
  have o0 : ind (fun _ => False) m 1 = 0 := by
    rcases zo (ind (fun _ => False) m 1) with a | a
    · exact a
    · have := mn 1 one_pos (cls1 1 a); omega
  rw [m1, o0, add_zero] at h
  have nz : ∑ j ∈ s, (ind (fun _ => False) m (B j) + ind (fun _ => False) m (9 * B j - 1)) ≠ 0 := by
    rw [← h]; decide
  obtain ⟨j, hj, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have hit : Incident m (B j) := by
    rcases zo (ind (fun _ => False) m (B j)) with a | a
    · rcases zo (ind (fun _ => False) m (9 * B j - 1)) with b | b
      · exact absurd (by rw [a, b, add_zero]) t
      · exact Or.inr (cls1 _ b)
    · exact Or.inl (cls1 _ a)
  have sep : ¬ EqvGen (Del j) m 1 := by
    intro path
    obtain ⟨t, ht, bt⟩ :=
      support (show EqvGen (Move B (fun i => SparsePivot i ∧ i ≠ j)) m 1 from path)
    have e := unique_support hs (fun i hi => (ht i hi).1) bd bt
    exact (ht j (e ▸ hj)).2 rfl
  exact ⟨j, hs j hj, hit, sep, window (by omega) mn hit sep⟩

/-! ### Uniqueness -/

theorem far_min_unique {p m m' : ℕ} (hp : SparsePivot p)
    (pm : 0 < m) (mn : ComponentMin m) (hit : Incident m (B p)) (far : ¬ EqvGen (Del p) m 1)
    (pm' : 0 < m') (mn' : ComponentMin m') (hit' : Incident m' (B p))
    (far' : ¬ EqvGen (Del p) m' 1) : m = m' := by
  have zero {x} (f : ¬ EqvGen (Del p) x 1) : lab p 1 x = 0 := by
    rcases zo (lab p 1 x) with a | a
    · exact a
    · exact absurd (EqvGen.symm _ _ (lab_eq_one.mp a)) f
  have sep := lab_sep hp
  have same {e} (h : OneFamilyComponentMinimum.Joined m e) (h' : OneFamilyComponentMinimum.Joined m' e) : m = m' := by
    have J := joined_trans h (joined_symm h')
    exact le_antisymm (mn m' pm' J) (mn' m pm (joined_symm J))
  rcases hit with h | h <;> rcases hit' with h' | h'
  · exact same h h'
  · rw [← lab_joined h, ← lab_joined h', zero far, zero far'] at sep
    exact absurd sep (by decide)
  · rw [← lab_joined h, ← lab_joined h', zero far, zero far'] at sep
    exact absurd sep (by decide)
  · exact same h h'

/-- Comparisons other than `p` and `q`. -/
abbrev Two (p q i : ℕ) : Prop := SparsePivot i ∧ i ≠ p ∧ i ≠ q

/-- A pivot incident to the class of `m` and not allowed in `ok` crosses its class. -/
theorem term_one {m q : ℕ} {ok : ℕ → Prop} (hq : SparsePivot q)
    (sub : ∀ i, ok i → SparsePivot i ∧ i ≠ q) (hit : Incident m (B q)) :
    ind ok m (B q) + ind ok m (9 * B q - 1) = 1 := by
  have sepq := lab_sep hq
  have notboth : ¬ (ind ok m (B q) = 1 ∧ ind ok m (9 * B q - 1) = 1) := by
    rintro ⟨a, b⟩
    have ea := lab_path (p := q) (c := 1)
      (move_mono (ok' := fun i => SparsePivot i ∧ i ≠ q) sub (ind_eq_one.mp a))
    have eb := lab_path (p := q) (c := 1)
      (move_mono (ok' := fun i => SparsePivot i ∧ i ≠ q) sub (ind_eq_one.mp b))
    rw [← ea, ← eb, CharTwo.add_self_eq_zero] at sepq
    exact absurd sepq (by decide)
  have someone : ind ok m (B q) = 1 ∨ ind ok m (9 * B q - 1) = 1 := by
    rcases hit with h | h
    · exact Or.inl (ind_eq_one.mpr (move_joined ok h))
    · exact Or.inr (ind_eq_one.mpr (move_joined ok h))
  rcases zo (ind ok m (B q)) with a | a <;> rcases zo (ind ok m (9 * B q - 1)) with b | b
  · rw [a, b] at someone; exact absurd someone (by decide)
  · rw [a, b]; decide
  · rw [a, b]; decide
  · exact absurd ⟨a, b⟩ notboth

theorem parent_pivot_unique {m p q : ℕ} (gt : 1 < m)
    (hp : SparsePivot p) (hitp : Incident m (B p)) (farp : ¬ EqvGen (Del p) m 1)
    (hq : SparsePivot q) (hitq : Incident m (B q)) (farq : ¬ EqvGen (Del q) m 1) : p = q := by
  by_contra ne
  obtain ⟨s, hs, bd⟩ := tree_support (x := m) (by omega)
  have ps := mem_tree hs bd farp
  have qs := mem_tree hs bd farq
  have h := bd (ind (Two p q) m) (ind_step _ m)
  have tp := term_one (ok := Two p q) hp (fun i h => ⟨h.1, h.2.1⟩) hitp
  have tq := term_one (ok := Two p q) hq (fun i h => ⟨h.1, h.2.2⟩) hitq
  have rest : ∀ j ∈ s, j ≠ p ∧ j ≠ q →
      ind (Two p q) m (B j) + ind (Two p q) m (9 * B j - 1) = 0 := by
    rintro j hj ⟨n1, n2⟩
    rw [ind_edge (ok := Two p q) (c := m) (Or.inr ⟨j, ⟨hs j hj, n1, n2⟩, rfl, rfl⟩),
      CharTwo.add_self_eq_zero]
  rw [Finset.sum_eq_add p q ne rest (fun h => absurd ps h) (fun h => absurd qs h), tp, tq] at h
  have m1 : ind (Two p q) m m = 1 := ind_eq_one.mpr (EqvGen.refl _)
  have o0 : ind (Two p q) m 1 = 0 :=
    ind_zero (fun e => farp (move_mono (ok' := fun i => SparsePivot i ∧ i ≠ p)
      (fun i h => ⟨h.1, h.2.1⟩) e))
  rw [m1, o0] at h
  exact absurd h (by decide)

/-! ### The bijection -/

/-- The far-endpoint minimum: a bijection from true sparse pivots onto the
component minima above 1, with `B p / 196609 < φ p < 4 B p`. -/
noncomputable def phi : {p // SparsePivot p} ≃ {m // 1 < m ∧ ComponentMin m} where
  toFun p := ⟨(far_min p.2).choose, (far_min p.2).choose_spec.1, (far_min p.2).choose_spec.2.1⟩
  invFun m := ⟨(parent_pivot m.2.1 m.2.2).choose, (parent_pivot m.2.1 m.2.2).choose_spec.1⟩
  left_inv p := by
    obtain ⟨gt, mn, hit, far, -⟩ := (far_min p.2).choose_spec
    obtain ⟨hq, hitq, farq, -⟩ := (parent_pivot gt mn).choose_spec
    exact Subtype.ext (parent_pivot_unique gt hq hitq farq p.2 hit far)
  right_inv m := by
    obtain ⟨hq, hitq, farq, -⟩ := (parent_pivot m.2.1 m.2.2).choose_spec
    obtain ⟨gt, mn, hit, far, -⟩ := (far_min hq).choose_spec
    exact Subtype.ext (far_min_unique hq (Nat.zero_lt_of_lt gt) mn hit far (Nat.zero_lt_of_lt m.2.1)
      m.2.2 hitq farq)

theorem phi_parent (p : {p // SparsePivot p}) : Parent p.1 (phi p).1 := by
  obtain ⟨gt, mn, hit, far, -⟩ := (far_min p.2).choose_spec
  exact ⟨p.2, gt, mn, hit, far⟩

theorem phi_window (p : {p // SparsePivot p}) :
    (phi p).1 < 4 * B p.1 ∧ B p.1 < 196609 * (phi p).1 :=
  (far_min p.2).choose_spec.2.2.2.2

/-- `Parent` is the graph of `phi`. -/
theorem parent_iff (p : {p // SparsePivot p}) (m : ℕ) : Parent p.1 m ↔ (phi p).1 = m := by
  constructor
  · rintro ⟨-, gt, mn, hit, far⟩
    obtain ⟨gt', mn', hit', far', -⟩ := (far_min p.2).choose_spec
    exact far_min_unique p.2 (Nat.zero_lt_of_lt gt') mn' hit' far' (Nat.zero_lt_of_lt gt) mn hit far
  · rintro rfl
    exact phi_parent p

end CollatzConjecture.PivotMinimaBijection

#print axioms CollatzConjecture.PivotMinimaBijection.no_pivot_iff_no_min
#print axioms CollatzConjecture.PivotMinimaBijection.phi
#print axioms CollatzConjecture.PivotMinimaBijection.phi_window
#print axioms CollatzConjecture.PivotMinimaBijection.parent_iff
