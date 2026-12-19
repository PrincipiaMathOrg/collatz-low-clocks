import Mathlib

/-!
Disjoint deletion certificates for shared check words (n-5d8c5ac1e3).

Reusable packing rule: a vertex coloring separating a test's buyer
endpoints while identifying both sides of every edge whose helper lies
outside a deletion set `D` forces every accepted word for that test to
use a helper in `D`. Pairwise disjoint deletion sets then give
`card S ≥ number of deletion sets` for every feasible helper stock `S`,
regardless of word length, orientations, repeated codes, or loops.
Codes are `2i + b`; code `j` is paid for by helper `j / 2`.

Concrete inputs (n-5d8c5ac1e3): 33 mandatory singletons plus the seven
larger cuts `{5,25} {7,27} {42,54} {15,21} {51,60,62} {19,30} {20,50}`
for the 108 slot-208 tests, and 44 mandatory singletons for the 41
parent tests. Separation for those concrete tests is a census input,
stated as hypotheses below, not proved here.

Connection to Collatz: conditional helper-stock lower bounds toward
Q(B) / Row314 Remaining; callbacks and ChartAsk remain open. The
conjecture is not proved or claimed close.
-/

namespace DisjointDeletionCertificates

variable {V : Type*}

/-- A word of codes chaining `x` to `y`: each code may be traversed in
either orientation; repetitions and loops are allowed. -/
inductive Chain (a b : ℕ → V) : List ℕ → V → V → Prop
  | nil (x : V) : Chain a b [] x x
  | consF {j : ℕ} {rest : List ℕ} {y : V}
      (h : Chain a b rest (b j) y) : Chain a b (j :: rest) (a j) y
  | consB {j : ℕ} {rest : List ℕ} {y : V}
      (h : Chain a b rest (a j) y) : Chain a b (j :: rest) (b j) y

/-- Color preservation: a word avoiding `D` (every helper outside `D`)
cannot change color when `col` identifies both sides of every such
edge. -/
theorem color_eq_of_chain_avoiding (a b : ℕ → V) (col : V → Bool)
    (D : Finset ℕ)
    (hident : ∀ j : ℕ, j / 2 ∉ D → col (a j) = col (b j)) :
    ∀ (word : List ℕ) (x y : V), Chain a b word x y →
      (∀ j ∈ word, j / 2 ∉ D) → col x = col y := by
  intro word
  induction word with
  | nil =>
      intro x y h _
      cases h
      rfl
  | cons j rest ih =>
      intro x y h havoid
      have hj : j / 2 ∉ D := havoid j (by simp)
      have hrest : ∀ k ∈ rest, k / 2 ∉ D :=
        fun k hk => havoid k (List.mem_cons_of_mem j hk)
      cases h with
      | consF hchain =>
          exact (hident j hj).trans (ih (b j) y hchain hrest)
      | consB hchain =>
          exact (hident j hj).symm.trans (ih (a j) y hchain hrest)

/-- Separation forces a hit in `D`: any accepted word for a separated
test uses some code whose helper lies in `D`. -/
theorem exists_mem_of_separated (a b : ℕ → V) (col : V → Bool)
    (D : Finset ℕ)
    (hident : ∀ j : ℕ, j / 2 ∉ D → col (a j) = col (b j))
    {x y : V} (hsep : col x ≠ col y)
    {word : List ℕ} (hchain : Chain a b word x y) :
    ∃ j ∈ word, j / 2 ∈ D := by
  by_contra hcon
  push_neg at hcon
  exact hsep (color_eq_of_chain_avoiding a b col D hident word x y
    hchain hcon)

/-- Packing bound: pairwise disjoint deletion sets each met by `S`
number at most `S.card`. Many sets may share a test label; only
disjointness and being met matter. -/
theorem packing_bound {m : ℕ} (D : Fin m → Finset ℕ) (S : Finset ℕ)
    (hdisj : ∀ i k : Fin m, i ≠ k → Disjoint (D i) (D k))
    (hmeet : ∀ i : Fin m, ∃ s ∈ S, s ∈ D i) :
    m ≤ S.card := by
  choose f hfS hfD using hmeet
  have hinj : Function.Injective f := by
    intro i k hik
    by_contra hne
    have hd := hdisj i k hne
    rw [Finset.disjoint_left] at hd
    exact hd (hfD i) (hik ▸ hfD k)
  have h := Finset.card_le_card_of_injOn (s := Finset.univ) f
    (fun i _ => hfS i) (fun i _ k _ hik => hinj hik)
  simpa [Finset.card_univ] using h

/-- The full rule: `m` tests, each with a separating coloring for its
deletion set `D i`, the `D i` pairwise disjoint, and an accepted word
per test using only helpers in `S`, force `m ≤ S.card`. -/
theorem card_ge_of_separated_tests {m : ℕ} (a b : ℕ → V)
    (D : Fin m → Finset ℕ) (S : Finset ℕ)
    (col : Fin m → V → Bool) (x y : Fin m → V)
    (word : Fin m → List ℕ)
    (hdisj : ∀ i k : Fin m, i ≠ k → Disjoint (D i) (D k))
    (hsep : ∀ i, col i (x i) ≠ col i (y i))
    (hident : ∀ i, ∀ j : ℕ, j / 2 ∉ D i →
      col i (a j) = col i (b j))
    (hchain : ∀ i, Chain a b (word i) (x i) (y i))
    (hstock : ∀ i, ∀ j ∈ word i, j / 2 ∈ S) :
    m ≤ S.card := by
  apply packing_bound D S hdisj
  intro i
  obtain ⟨j, hjword, hjD⟩ :=
    exists_mem_of_separated a b (col i) (D i) (hident i) (hsep i)
      (hchain i)
  exact ⟨j / 2, hstock i j hjword, hjD⟩

/-- The 33 mandatory singleton helpers for the 108 slot-208 tests
(n-5d8c5ac1e3). -/
def shortSingletons : List ℕ :=
  [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22, 24, 26, 28, 29, 33,
   34, 35, 41, 45, 46, 47, 49, 52, 56, 57, 58, 59, 61, 63, 64]

/-- The seven larger deletion cuts for the 108 slot-208 tests. -/
def shortCuts : List (Finset ℕ) :=
  [{5, 25}, {7, 27}, {42, 54}, {15, 21}, {51, 60, 62}, {19, 30},
   {20, 50}]

/-- The 44 mandatory singleton helpers for the 41 parent tests. -/
def parentSingletons : List ℕ :=
  [0, 1, 2, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22,
   24, 26, 28, 29, 33, 34, 35, 40, 41, 42, 45, 46, 47, 48, 49, 51, 52,
   55, 56, 57, 58, 59, 61, 62, 63, 64]

/-- All 40 short deletion sets: 33 singletons plus 7 larger cuts. -/
def shortDeletionSets : List (Finset ℕ) :=
  shortSingletons.map (fun i => {i}) ++ shortCuts

theorem shortSingletons_length : shortSingletons.length = 33 := rfl

theorem parentSingletons_length : parentSingletons.length = 44 := rfl

theorem shortDeletionSets_length : shortDeletionSets.length = 40 := rfl

/-- The 40 short deletion sets are pairwise disjoint (finite check). -/
theorem shortDeletionSets_pairwise_disjoint :
    shortDeletionSets.Pairwise Disjoint := by decide

/-- The 44 parent singletons are pairwise distinct. -/
theorem parentSingletons_nodup : parentSingletons.Nodup := by decide

/-- Conditional 40-bound: if every one of the 40 short deletion sets
is met by the stock `S` (the separation census input), then
`40 ≤ S.card`. -/
theorem forty_le_card_of_meets_short (S : Finset ℕ)
    (hmeet : ∀ D ∈ shortDeletionSets, ∃ s ∈ S, s ∈ D) :
    40 ≤ S.card := by
  have h := packing_bound
    (fun i : Fin 40 => shortDeletionSets.get ⟨i, by
      rw [shortDeletionSets_length]; exact i.isLt⟩) S
    (by
      intro i k hik
      have hpair := shortDeletionSets_pairwise_disjoint
      rw [List.pairwise_iff_get] at hpair
      rcases lt_trichotomy i.val k.val with h | h | h
      · exact hpair ⟨i, by rw [shortDeletionSets_length]; exact i.isLt⟩
          ⟨k, by rw [shortDeletionSets_length]; exact k.isLt⟩ h
      · exact absurd (Fin.ext h) hik
      · exact (hpair ⟨k, by rw [shortDeletionSets_length]; exact k.isLt⟩
          ⟨i, by rw [shortDeletionSets_length]; exact i.isLt⟩ h).symm)
    (by
      intro i
      apply hmeet
      exact List.get_mem shortDeletionSets
        ⟨i, by rw [shortDeletionSets_length]; exact i.isLt⟩)
  exact h

/-- Conditional 44-bound for the parent tests: if every mandatory
parent singleton lies in `S`, then `44 ≤ S.card`. -/
theorem fortyfour_le_card_of_parent_subset (S : Finset ℕ)
    (hsub : ∀ i ∈ parentSingletons, i ∈ S) :
    44 ≤ S.card := by
  have h1 : parentSingletons.toFinset ⊆ S := by
    intro i hi
    exact hsub i (by simpa using hi)
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup parentSingletons_nodup,
    parentSingletons_length] at h2
  exact h2

end DisjointDeletionCertificates
