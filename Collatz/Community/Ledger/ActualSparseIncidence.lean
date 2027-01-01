import Collatz.Community.Ledger.ForcedSparsePivotPath
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.DependentIncidence
import Mathlib.LinearAlgebra.Matrix.Block

/-! Distinct actual paper requests and unavoidable true sparse pivots for
an arbitrary finite set of positive component minima greater than one.
The matrices use physical parents and independent-clock shortcut meeting. -/

namespace CollatzConjecture.ActualSparseIncidence

open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open Relation Matrix

/-- A literal occurrence with this exact source and parent. -/
def Request (m c : ℕ) : Prop :=
  ∃ r ∈ paperRequests, ∃ t, source r t = m ∧ parent r t = c

theorem request_bounds {m c : ℕ} (hm : ComponentMin m) (h : Request m c) :
    S c ∧ c < 196609 * m := by
  obtain ⟨r, mem, t, src, rfl⟩ := h
  obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  obtain ⟨_, prof, hi⟩ := hb t
  rw [src] at hi
  refine ⟨sparse_of_request (fuel := Nat.size) mem stride prof ?_, hi⟩
  rw [src]
  cases hd : drops m m.size m with
  | false => rfl
  | true =>
    obtain ⟨y, py, lt, eq⟩ := drops_sound (joined_step m) m _ _ hd
    exact False.elim ((hm y py (eq.mp ⟨0, 0, rfl⟩)).not_gt lt)

/-- A smaller representative of the upper endpoint for every positive parent. -/
theorem upper_rep {c : ℕ} (hc : 0 < c) :
    shortcutStep^[2] (4 * c - 1) = 9 * c - 1 := by
  change shortcutStep (shortcutStep (4 * c - 1)) = _
  have step : shortcutStep (4 * c - 1) = 6 * c - 1 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  rw [step, shortcutStep_of_mod_two_eq_one (by omega)]
  omega

/-- Discard all requests of price at most m/4 *before* building the path.
If the remaining class of m misses every smaller positive input, both
ends of each discarded request lie outside it. SourceRule then contradicts
that same absence of smaller inputs. -/
theorem request_path {m : ℕ} (hm : 1 < m) :
    ∃ y, 0 < y ∧ y < m ∧ ∃ s : Finset ℕ,
      (∀ c ∈ s, Request m c ∧ m < 4 * c) ∧ Boundary id s m y := by
  let R := Move id (fun c => Request m c ∧ m < 4 * c)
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
  have out (y : ℕ) (py : 0 < y) (lt : y < m) : ¬P y :=
    fun h => no ⟨y, py, lt, h⟩
  have gates : ∀ r ∈ paperRequests, ∀ t, source r t = m → Q P (parent r t) := by
    intro r mem t src
    let c := parent r t
    have pc : 0 < c := ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 t).1
    by_cases big : m < 4 * c
    · exact carry (Or.inr ⟨c, ⟨⟨r, mem, t, src, rfl⟩, big⟩, rfl, rfl⟩)
    · have lab := label_iterate inv 2 (4 * c - 1)
      rw [upper_rep pc] at lab
      exact iff_of_false (out c pc (by omega))
        (fun h => out (4 * c - 1) (by omega) (by omega) (lab.mpr h))
  obtain ⟨y, py, lt, lab⟩ :=
    OneFamilyPaperSourceRule.sourceRule_paperRequests P inv m hm gates
  exact out y py lt (lab.mp start)

variable {n : ℕ}

/-- One coordinate for each retained ordinary component. Everything else
maps to zero (ground), including endpoints in any other component. -/
noncomputable def bit (m x : ℕ) : ZMod 2 := by
  classical
  exact if OneFamilyComponentMinimum.Joined m x then 1 else 0

theorem bit_step (m x : ℕ) : bit m x = bit m (shortcutStep x) := by
  classical
  unfold bit
  exact if_congr (joined_step m x) rfl rfl

noncomputable def col (m : Fin n → ℕ) (c : ℕ) (i : Fin n) : ZMod 2 :=
  bit (m i) c + bit (m i) (9 * c - 1)

noncomputable def incidence (m c : Fin n → ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => col m (c j) i

/-- Select a physical edge from each finite boundary expansion.
Different sources may use supports of entirely different sizes. -/
private theorem select_edges (m x y : Fin n → ℕ) (cost : ℕ → ℕ)
    (ok : Fin n → ℕ → Prop)
    (expansions : ∀ j, ∃ s : Finset ℕ,
      (∀ k ∈ s, ok j k) ∧ Boundary cost s (x j) (y j))
    (hd : (Matrix.of fun i j => bit (m i) (x j) + bit (m i) (y j)).det ≠ 0) :
    ∃ k : Fin n → ℕ, (∀ j, ok j (k j)) ∧
      Function.Injective (cost ∘ k) ∧ (incidence m (cost ∘ k)).det ≠ 0 := by
  classical
  choose s hs hb using expansions
  let v := fun (j : Fin n) (a : ↥(s j)) (i : Fin n) => col m (cost a.val) i
  have eq : (Matrix.of fun i j => ∑ a, v j a i) =
      Matrix.of (fun i j => bit (m i) (x j) + bit (m i) (y j)) := by
    ext i j
    simp only [Matrix.of_apply, hb j (bit (m i)) (bit_step (m i))]
    exact Finset.sum_coe_sort (s j) (fun a => col m (cost a) i)
  obtain ⟨a, ha⟩ := DependentIncidence.choose_column v (by rw [eq]; exact hd)
  let k := fun j => (a j).val
  exact ⟨k, fun j => hs j _ (a j).property,
    DistinctIncidenceSelection.labels_injective (col m) (cost ∘ k) ha, ha⟩

private theorem triangular (m y : Fin n → ℕ) (ord : StrictMono m)
    (gt : ∀ i, 1 < m i) (mn : ∀ i, ComponentMin (m i))
    (pos : ∀ j, 0 < y j) (lt : ∀ j, y j < m j) :
    (Matrix.of fun i j => bit (m i) (m j) + bit (m i) (y j)).det ≠ 0 := by
  let A := Matrix.of fun i j => bit (m i) (m j) + bit (m i) (y j)
  have vanish (i : Fin n) {z : ℕ} (p : 0 < z) (l : z < m i) : bit (m i) z = 0 := by
    have no : ¬OneFamilyComponentMinimum.Joined (m i) z := fun h => (mn i z p h).not_gt l
    simp [bit, no]
  have up : A.IsUpperTriangular := by
    intro i j hij
    have l := ord hij
    exact show bit (m i) (m j) + bit (m i) (y j) = 0 by
      rw [vanish i (Nat.zero_lt_of_lt (gt j)) l, vanish i (pos j) ((lt j).trans l), add_zero]
  have diag (i : Fin n) : A i i = 1 := by
    have h : OneFamilyComponentMinimum.Joined (m i) (m i) := ⟨0, 0, rfl⟩
    change bit (m i) (m i) + bit (m i) (y i) = 1
    rw [vanish i (pos i) (lt i), add_zero]
    simp [bit, h]
  change A.det ≠ 0
  rw [Matrix.det_of_isUpperTriangular up]
  simp [diag]

def Incident (m c : ℕ) : Prop := OneFamilyComponentMinimum.Joined m c ∨ OneFamilyComponentMinimum.Joined m (9 * c - 1)

private theorem perm_of_det (m c : Fin n → ℕ) (hd : (incidence m c).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j,
      Incident (m (σ j)) (c j) ∧ ¬OneFamilyComponentMinimum.Joined (c j) (9 * c j - 1) := by
  apply DistinctIncidenceSelection.selected_incident (A := c) (col m)
    (fun i a => Incident (m i) a ∧ ¬OneFamilyComponentMinimum.Joined a (9 * a - 1)) _ hd
  intro a i ne
  constructor
  · by_contra h
    have hl : ¬OneFamilyComponentMinimum.Joined (m i) a := fun hi => h (Or.inl hi)
    have hr : ¬OneFamilyComponentMinimum.Joined (m i) (9 * a - 1) := fun hi => h (Or.inr hi)
    exact ne (by simp [col, bit, hl, hr])
  · intro meet
    have eq : bit (m i) a = bit (m i) (9 * a - 1) := by
      classical
      unfold bit
      exact if_congr (joined_label (joined_step (m i)) meet) rfl rfl
    exact ne (by unfold col; rw [eq, CharTwo.add_self_eq_zero])

theorem pivot_price {m j : ℕ} (mn : ComponentMin m) (hit : Incident m (B j)) :
    m < 4 * B j := by
  have pos : 0 < B j := by unfold B; omega
  rcases hit with h | h
  · have le := mn _ pos h
    omega
  · have lab := label_iterate (joined_step m) 2 (4 * B j - 1)
    rw [upper_rep pos] at lab
    have le := mn _ (by omega) (lab.mpr h)
    omega

/-- Both nonsingular matrices and the physical witnesses, with their
source, path, cross-layer uniqueness, incident target and price bounds.
The j-th pivot's physical name is B (p j). -/
structure Selection (m c p : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Prop where
  issued : ∀ j, Request (m j) (c j)
  sparse : ∀ j, S (c j)
  nonmeeting : ∀ j, ¬OneFamilyComponentMinimum.Joined (c j) (9 * c j - 1)
  forced : ∀ j, OnPath (c j) (p j)
  requests_distinct : Function.Injective c
  pivots_distinct : Function.Injective (B ∘ p)
  cross : ∀ i j, c i = B (p j) → i = j
  requests_det : (incidence m c).det ≠ 0
  pivots_det : (incidence m (B ∘ p)).det ≠ 0
  incident : ∀ j, Incident (m (σ j)) (B (p j))
  prices : ∀ j, m j < 4 * c j ∧ c j < 196609 * m j ∧
    m (σ j) < 4 * B (p j) ∧ B (p j) ≤ c j

theorem ordered_selection (m : Fin n → ℕ) (ord : StrictMono m)
    (gt : ∀ i, 1 < m i) (mn : ∀ i, ComponentMin (m i)) :
    ∃ c p : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Selection m c p σ := by
  choose y pos lt paths using fun i => request_path (gt i)
  obtain ⟨c, hc, ic, dc⟩ := select_edges m m y id (fun j a => Request (m j) a ∧ m j < 4 * a)
    paths (triangular m y ord gt mn pos lt)
  change Function.Injective c at ic
  change (incidence m c).det ≠ 0 at dc
  have bd (i : Fin n) := request_bounds (mn i) (hc i).1
  obtain ⟨p, hp, ip, dp⟩ := select_edges m c (fun j => 9 * c j - 1) B
    (fun j => OnPath (c j)) (fun j => forced_expansion (bd j).1) dc
  obtain ⟨_, nc⟩ := perm_of_det m c dc
  obtain ⟨σ, hit⟩ := perm_of_det m (B ∘ p) dp
  refine ⟨c, p, σ, fun j => (hc j).1, fun j => (bd j).1, fun j => (nc j).2, hp, ic, ip,
    ?_, dc, dp, fun j => (hit j).1, ?_⟩
  · intro i j eq
    have forced := hp i
    rw [eq] at forced
    have e : p j = p i := self_only (hp j).1 forced
    exact ip (congrArg B e.symm)
  · intro j
    exact ⟨(hc j).2, (bd j).2, pivot_price (mn (σ j)) (hit j).1, (hp j).2.1⟩

/-- The finite theorem for any set I, in its increasing enumeration,
including I empty. No extra descent, pivot or matrix hypothesis. -/
theorem finite_selection (I : Finset ℕ)
    (hI : ∀ m ∈ I, 1 < m ∧ ComponentMin m) :
    ∃ c p : Fin I.card → ℕ, ∃ σ : Equiv.Perm (Fin I.card),
      Selection (I.orderEmbOfFin rfl) c p σ :=
  ordered_selection _ (I.orderEmbOfFin rfl).strictMono
    (fun i => (hI _ (I.orderEmbOfFin_mem rfl i)).1)
    (fun i => (hI _ (I.orderEmbOfFin_mem rfl i)).2)

/-- A cut may delete sources L, requests A, pivots D, and targets H.
A comparison deleted at both physical layers costs one, as does a minimum
deleted on both sides. Only paths between retained minima are needed. -/
theorem mixed_cut (I L A D H : Finset ℕ)
    (hI : ∀ m ∈ I, 1 < m ∧ ComponentMin m)
    (cut : ∀ m ∈ I, m ∉ L → ∀ c, Request m c → c ∉ A →
      ∀ p, OnPath c p → B p ∉ D → ∀ z ∈ I, Incident z (B p) → z ∈ H) :
    I.card ≤ (I ∩ (L ∪ H)).card + (A ∪ D).card := by
  let J := I \ (L ∪ H)
  have hj (x : ℕ) (h : x ∈ J) : x ∈ I ∧ x ∉ L ∧ x ∉ H := by
    simpa only [J, Finset.mem_sdiff, Finset.mem_union, not_or] using h
  obtain ⟨c, p, σ, sel⟩ := finite_selection J (fun x h => hI _ (hj x h).1)
  let m : Fin J.card → ℕ := J.orderEmbOfFin rfl
  have hm (j : Fin J.card) : m j ∈ I ∧ m j ∉ L ∧ m j ∉ H :=
    hj _ (J.orderEmbOfFin_mem rfl j)
  let f (j : Fin J.card) := if c j ∈ A then c j else B (p j)
  have inj : Function.Injective f := by
    intro i j eq
    unfold f at eq
    split_ifs at eq
    · exact sel.requests_distinct eq
    · exact sel.cross i j eq
    · exact (sel.cross j i eq.symm).symm
    · exact sel.pivots_distinct eq
  have mem (j : Fin J.card) : f j ∈ A ∪ D := by
    apply Finset.mem_union.mpr
    unfold f
    split
    · exact Or.inl (by assumption)
    · rename_i h
      right
      by_contra no
      exact (hm (σ j)).2.2 (cut _ (hm j).1 (hm j).2.1 _ (sel.issued j) h _
        (sel.forced j) no _ (hm (σ j)).1 (sel.incident j))
  have bound : J.card ≤ (A ∪ D).card := by
    have sub : Finset.univ.image f ⊆ A ∪ D := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact mem j
    have le := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at le
  have count : J.card + (I ∩ (L ∪ H)).card = I.card :=
    Finset.card_sdiff_add_card_inter I (L ∪ H)
  omega

#print axioms finite_selection
#print axioms mixed_cut

end CollatzConjecture.ActualSparseIncidence
