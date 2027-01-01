import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Fixed-wallet shared-helper certificate criterion

Formalization of `lean-be18dea1925a`, specified by kelvinleung in
n-ac189eeec4 / n-5d2b810afb.

Abstract soundness only.  A compulsory edge `Z` crosses a side `U` in each
selected row.  Any successful walk, repetitions allowed, has a first
crossing (lower leg avoiding `Z`) and a last crossing (upper leg avoiding
`Z`).  External enumeration may then supply: (i) forced indices forced by
bounded upper legs, and (ii) the possible lower-leg index sets after deleting
forced indices (the contraction step).  If no choice of one lower set per
row joins within budget `k - 1 - |forced|`, no selection of at most `k`
indices connects all prescribed pairs.

The four-row `k = 14` enumeration in n-ac189eeec4 (forced `{25133, 50574}`,
join budget `11`, feasible unions `45861, 5072, 45, 0`) is an explicit
external hypothesis here, not reproved.  Prior general cut certificates are
RaySharedCut (n-9c6a0f5f39); this is the compulsory/forced/join criterion.
-/

namespace FixedWalletCertificateCriterion

variable {I V J : Type*} [DecidableEq I] [DecidableEq J]

/-- Endpoints of edge `i` in graph `j`. -/
abbrev Edge (I V J : Type*) := J → I → V × V

/-- A walk using indices from `S`, either orientation, repetitions allowed. -/
inductive Walk (g : Edge I V J) (j : J) (S : Finset I) : V → V → Type _
  | nil (x : V) : Walk g j S x x
  | cons {x y z : V} (i : I) (hi : i ∈ S) (b : Bool)
      (hx : (if b then (g j i).1 else (g j i).2) = x)
      (hy : (if b then (g j i).2 else (g j i).1) = y)
      (w : Walk g j S y z) : Walk g j S x z

/-- Indices used by a walk. -/
def Walk.indices {g : Edge I V J} {j : J} {S : Finset I} {x y : V} :
    Walk g j S x y → Finset I
  | .nil _ => ∅
  | .cons i _ _ _ _ w => insert i w.indices

/-- Number of edge traversals, counting repetitions. -/
def Walk.length {g : Edge I V J} {j : J} {S : Finset I} {x y : V} :
    Walk g j S x y → Nat
  | .nil _ => 0
  | .cons _ _ _ _ _ w => w.length + 1

theorem Walk.indices_subset {g : Edge I V J} {j : J} {S : Finset I} {x y : V}
    (w : Walk g j S x y) : w.indices ⊆ S := by
  induction w with
  | nil => simp [Walk.indices]
  | cons i hi _ _ _ _ ih =>
      simp only [Walk.indices, Finset.insert_subset_iff]
      exact ⟨hi, ih⟩

theorem Walk.card_indices_le_length {g : Edge I V J} {j : J} {S : Finset I}
    {x y : V} (w : Walk g j S x y) : w.indices.card ≤ w.length := by
  induction w with
  | nil => simp [Walk.indices, Walk.length]
  | cons i _ _ _ _ w ih =>
      simp only [Walk.indices, Walk.length]
      calc (insert i w.indices).card ≤ w.indices.card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ w.length + 1 := Nat.add_le_add_right ih 1

/-- Append walks. -/
def Walk.append {g : Edge I V J} {j : J} {S : Finset I} {x y z : V} :
    Walk g j S x y → Walk g j S y z → Walk g j S x z
  | .nil _, w => w
  | .cons i hi b hx hy w, w' => .cons i hi b hx hy (w.append w')

theorem Walk.indices_append {g : Edge I V J} {j : J} {S : Finset I} {x y z : V}
    (w : Walk g j S x y) (w' : Walk g j S y z) :
    (w.append w').indices = w.indices ∪ w'.indices := by
  induction w with
  | nil => simp [Walk.append, Walk.indices]
  | cons i _ _ _ _ _ ih =>
      simp [Walk.append, Walk.indices, ih, Finset.insert_union]

/-- Reverse a walk, flipping every orientation. -/
def Walk.reverse {g : Edge I V J} {j : J} {S : Finset I} {x y : V} :
    Walk g j S x y → Walk g j S y x
  | .nil x => .nil x
  | .cons i hi b hx hy w =>
      w.reverse.append (.cons i hi (!b) (by cases b <;> simpa using hy)
        (by cases b <;> simpa using hx) (.nil _))

theorem Walk.indices_reverse {g : Edge I V J} {j : J} {S : Finset I} {x y : V}
    (w : Walk g j S x y) : w.reverse.indices = w.indices := by
  induction w with
  | nil => rfl
  | cons i _ _ _ _ _ ih =>
      simp only [Walk.reverse, Walk.indices_append, Walk.indices, ih,
        Finset.insert_eq, Finset.union_comm, Finset.empty_union]

theorem Walk.length_append {g : Edge I V J} {j : J} {S : Finset I} {x y z : V}
    (w : Walk g j S x y) (w' : Walk g j S y z) :
    (w.append w').length = w.length + w'.length := by
  induction w with
  | nil => simp [Walk.append, Walk.length]
  | cons _ _ _ _ _ _ ih => simp only [Walk.append, Walk.length, ih]; omega

theorem Walk.length_reverse {g : Edge I V J} {j : J} {S : Finset I} {x y : V}
    (w : Walk g j S x y) : w.reverse.length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ _ _ ih =>
      simp [Walk.reverse, Walk.length_append, Walk.length, ih, Nat.add_comm]

/-- Enlarge the allowed index set. -/
def Walk.mono {g : Edge I V J} {j : J} {S T : Finset I} (h : S ⊆ T)
    {x y : V} : Walk g j S x y → Walk g j T x y
  | .nil x => .nil x
  | .cons i hi b hx hy w => .cons i (h hi) b hx hy (w.mono h)

theorem Walk.indices_mono {g : Edge I V J} {j : J} {S T : Finset I} (h : S ⊆ T)
    {x y : V} (w : Walk g j S x y) : (w.mono h).indices = w.indices := by
  induction w with
  | nil => rfl
  | cons i _ _ _ _ _ ih => simp [Walk.mono, Walk.indices, ih]

theorem Walk.length_mono {g : Edge I V J} {j : J} {S T : Finset I} (h : S ⊆ T)
    {x y : V} (w : Walk g j S x y) : (w.mono h).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp [Walk.mono, Walk.length, ih]

/-- `U` is a side separated by every allowed edge except possibly `Z`. -/
def SideClosed (g : Edge I V J) (j : J) (S : Finset I) (Z : I) (U : V → Prop) : Prop :=
  ∀ i ∈ S, i ≠ Z → (U (g j i).1 ↔ U (g j i).2)

/-- First crossing of a separated side must use the compulsory edge `Z`.
The lower leg avoids `Z`; the remaining upper leg is strictly shorter. -/
theorem first_crossing {g : Edge I V J} {j : J} {S : Finset I} {Z : I}
    {U : V → Prop} {p q x y : V}
    (hclosed : SideClosed g j S Z U)
    (hp : U p) (hq : ¬ U q)
    (hZ : g j Z = (p, q) ∨ g j Z = (q, p))
    (w : Walk g j S x y) (hx : U x) (hy : ¬ U y) :
    Z ∈ w.indices ∧
    ∃ lower : Walk g j (S \ {Z}) x p,
    ∃ upper : Walk g j S q y,
      lower.length + 1 + upper.length ≤ w.length := by
  induction w with
  | nil => exact absurd hx hy
  | @cons x y0 z i hi b hx0 hy0 w ih =>
      by_cases hy0U : U y0
      · have hiZ : i ≠ Z := by
          rintro rfl
          cases b <;> rcases hZ with hZ | hZ <;> simp [hZ] at hx0 hy0 <;>
            subst hx0 <;> subst hy0 <;> first | exact hq hx | exact hq hy0U
        obtain ⟨hZmem, lower, upper, hlen⟩ := ih hy0U hy
        refine ⟨by simp [Walk.indices, hZmem], ?_, upper, ?_⟩
        · exact .cons i (Finset.mem_sdiff.mpr ⟨hi, by simp [hiZ]⟩) b hx0 hy0 lower
        · simp only [Walk.length] at hlen ⊢; omega
      · have hiZ : i = Z := by
          by_contra hne
          have hiff := hclosed i hi hne
          cases b <;> simp at hx0 hy0 <;> subst hx0 <;> subst hy0
          · exact hy0U (hiff.mpr hx)
          · exact hy0U (hiff.mp hx)
        subst hiZ
        have hxp : x = p := by
          cases b <;> rcases hZ with hZ | hZ <;> simp [hZ] at hx0 hy0 <;>
            first
              | exact hx0.symm
              | exact absurd (hx0.symm ▸ hx) hq
              | exact absurd (hy0.symm ▸ hp) hy0U
        have hyq : y0 = q := by
          cases b <;> rcases hZ with hZ | hZ <;> simp [hZ] at hx0 hy0 <;>
            first
              | exact hy0.symm
              | exact absurd (hx0.symm ▸ hx) hq
              | exact absurd (hy0.symm ▸ hp) hy0U
        subst hxp; subst hyq
        exact ⟨by simp [Walk.indices], .nil x, w, by simp only [Walk.length]; omega⟩

/-- Last crossing: the upper leg after the final compulsory crossing
avoids `Z` (obtained by reversing and taking the first crossing back). -/
theorem last_crossing {g : Edge I V J} {j : J} {S : Finset I} {Z : I}
    {U : V → Prop} {p q x y : V}
    (hclosed : SideClosed g j S Z U)
    (hp : U p) (hq : ¬ U q)
    (hZ : g j Z = (p, q))
    (w : Walk g j S x y) (hx : U x) (hy : ¬ U y) :
    Z ∈ w.indices ∧
    ∃ lower : Walk g j S x p,
    ∃ upper : Walk g j (S \ {Z}) q y,
      lower.length + 1 + upper.length ≤ w.length := by
  have hclosed' : SideClosed g j S Z (fun v => ¬ U v) := by
    intro i hi hne
    exact not_congr (hclosed i hi hne)
  obtain ⟨hZmem, lowerRev, upperRev, hlen⟩ :=
    first_crossing (U := fun v => ¬ U v) hclosed' hq (fun h => h hp) (Or.inr hZ) w.reverse hy (fun h => h hx)
  refine ⟨?_, upperRev.reverse, lowerRev.reverse, ?_⟩
  · rwa [Walk.indices_reverse] at hZmem
  · simp only [Walk.length_reverse] at hlen ⊢
    omega

/-- Budget arithmetic for the four-row example: `k = 14`, two forced
indices, join budget `11`; upper-leg bounds `13 - d`. -/
theorem four_row_budget : 14 - 1 - 2 = 11 ∧
    13 - 6 = 7 ∧ 13 - 4 = 9 ∧ 13 - 3 = 10 := by decide

/-- **Certificate criterion.**  External enumeration supplies forced indices
from bounded upper legs and lower-leg choices after deleting forced indices
(contraction).  Join emptiness then excludes every selection of at most `k`
indices connecting all rows, including walks with repetitions.  The
`decompose` hypothesis is the simple-path extraction interface: a connecting
walk in a `≤ k` selection yields lower/upper legs avoiding `Z` with
`lower.length + 1 + upper.length ≤ k` (first/last crossing lemmas above give
the two legs separately; a simple path makes them one decomposition). -/
theorem no_selection_of_join_empty
    {g : Edge I V J} {rows : Finset J} {Z : I} {F : Finset I} {k : Nat}
    {a b p q : J → V} {d : J → Nat}
    {Choices : J → Set (Finset I)}
    (hrows : rows.Nonempty)
    (hZF : Z ∉ F)
    (decompose : ∀ (R : Finset I) (j : J), j ∈ rows → R.card ≤ k →
      (∃ w : Walk g j R (a j) (b j), True) →
      Z ∈ R ∧ ∃ lower : Walk g j (R \ {Z}) (a j) (p j),
        ∃ upper : Walk g j (R \ {Z}) (q j) (b j),
          lower.length + 1 + upper.length ≤ k)
    (lower_dist : ∀ (R : Finset I) (j : J), j ∈ rows →
      ∀ lower : Walk g j (R \ {Z}) (a j) (p j), d j ≤ lower.length)
    (upper_forced : ∀ (R : Finset I) (j : J), j ∈ rows →
      ∀ upper : Walk g j (R \ {Z}) (q j) (b j),
        upper.length ≤ k - 1 - d j → F ⊆ R)
    (lower_choice : ∀ (R : Finset I) (j : J), j ∈ rows →
      ∀ lower : Walk g j (R \ {Z}) (a j) (p j),
        lower.indices \ F ∈ Choices j)
    (join_empty : ¬ ∃ choice : J → Finset I,
      (∀ j ∈ rows, choice j ∈ Choices j) ∧
      (rows.biUnion choice).card ≤ k - 1 - F.card) :
    ¬ ∃ R : Finset I, R.card ≤ k ∧
      ∀ j ∈ rows, ∃ w : Walk g j R (a j) (b j), True := by
  rintro ⟨R, hRcard, hconn⟩
  have key : ∀ j ∈ rows, Z ∈ R ∧ F ⊆ R ∧
      ∃ choice ∈ Choices j, choice ⊆ R \ insert Z F := by
    intro j hj
    obtain ⟨hZR, lower, upper, hlen⟩ := decompose R j hj hRcard (hconn j hj)
    have hd := lower_dist R j hj lower
    have hupper : upper.length ≤ k - 1 - d j := by omega
    have hFR : F ⊆ R := upper_forced R j hj upper hupper
    refine ⟨hZR, hFR, lower.indices \ F, lower_choice R j hj lower, ?_⟩
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
    have hxR : x ∈ R \ {Z} := lower.indices_subset hx.1
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hxR
    exact ⟨hxR.1, hxR.2, hx.2⟩
  obtain ⟨j0, hj0⟩ := hrows
  obtain ⟨hZR, hFR, -⟩ := key j0 hj0
  choose choice hchoice using (fun j hj => (key j hj).2.2)
  let choice' : J → Finset I := fun j => if hj : j ∈ rows then choice j hj else ∅
  have hchoice' : ∀ j (hj : j ∈ rows), choice' j = choice j hj := by
    intro j hj; simp [choice', hj]
  apply join_empty
  refine ⟨choice', fun j hj => by rw [hchoice' j hj]; exact (hchoice j hj).1, ?_⟩
  have hunion : rows.biUnion choice' ⊆ R \ insert Z F := by
    intro x hx
    simp only [Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    rw [hchoice' j hj] at hxj
    exact (hchoice j hj).2 hxj
  have hinsert : insert Z F ⊆ R := Finset.insert_subset hZR hFR
  calc (rows.biUnion choice').card
      ≤ (R \ insert Z F).card := Finset.card_le_card hunion
    _ = R.card - (insert Z F).card := Finset.card_sdiff_of_subset hinsert
    _ = R.card - (F.card + 1) := by rw [Finset.card_insert_of_notMem hZF]
    _ ≤ k - 1 - F.card := by omega

end FixedWalletCertificateCriterion
