import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace CollatzConjecture.SampleCone
open Finset

noncomputable def mass (w : ℕ → ℝ) (A : Finset ℕ) : ℝ := ∑ n ∈ A, w n

variable {w : ℕ → ℝ} {S F U P : Finset ℕ} {v : ℕ} {a p d : ℝ}

/-- A true cone missed by the sample must fit into the unaccounted mass. -/
theorem missed_cone (hw : ∀ n, 0 ≤ w n) (hs : S ⊆ F)
    (hf : ∀ n ∈ U, ReachesOne n → n ∈ F)
    (upper : mass w F ≤ p+d) (lower : a-2*d < mass w S)
    (hu : P ⊆ U) (meet : ∀ n ∈ P, ShortcutMeets n v)
    (dis : Disjoint P S) (true_v : ReachesOne v) :
    a + mass w P - 3*d < p := by
  have sub : P ∪ S ⊆ F := union_subset
    (fun n h => hf n (hu h) ((meet n h).reachesOne.mpr true_v)) hs
  have total : mass w P + mass w S ≤ mass w F := by
    unfold mass
    rw [← sum_union dis]
    exact sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => hw n)
  linarith

/-- At the mass threshold a certified sample decides the label of the cone. -/
theorem cone_iff (hw : ∀ n, 0 ≤ w n) (hs : S ⊆ F)
    (cert : ∀ n ∈ S, ReachesOne n) (hf : ∀ n ∈ U, ReachesOne n → n ∈ F)
    (upper : mass w F ≤ p+d) (lower : a-2*d < mass w S)
    (hu : P ⊆ U) (meet : ∀ n ∈ P, ShortcutMeets n v)
    (price : p-a+3*d ≤ mass w P) :
    ReachesOne v ↔ (P ∩ S).Nonempty := by
  constructor
  · intro hv
    by_contra miss
    have dis : Disjoint P S :=
      disjoint_left.mpr (fun n hp h => miss ⟨n,mem_inter.mpr ⟨hp,h⟩⟩)
    have lost := missed_cone hw hs hf upper lower hu meet dis hv
    linarith
  · rintro ⟨n,hn⟩
    obtain ⟨hp,h⟩ := mem_inter.mp hn
    exact (meet n hp).reachesOne.mp (cert n h)

#print axioms missed_cone
#print axioms cone_iff
end CollatzConjecture.SampleCone

namespace CollatzConjecture.PairDeadline
open Finset Classical

def early (k n : ℕ) : Prop := ∃ i ≤ k, shortcutStep^[i] n = 1

def unmatched (P Q : ℕ → ℕ) (r n : ℕ) : Prop :=
  shortcutStep^[r] (P n) ≠ shortcutStep^[r] (Q n)

def late (k n : ℕ) : Prop := ReachesOne n ∧ ¬early k n

private theorem early_reaches {k n : ℕ} (h : early k n) : ReachesOne n := by
  obtain ⟨i,_,hi⟩ := h
  exact (reachesOne_iff_shortcut n).mpr ⟨i,hi⟩

private theorem early_of_meet {x y r k : ℕ} (hk : r+1 ≤ k)
    (eq : shortcutStep^[r] x = shortcutStep^[r] y) (h : early k x) : early k y := by
  obtain ⟨i,hi,hit⟩ := h
  rcases le_total r i with hri | hir
  · refine ⟨i,hi,?_⟩
    rw [← Nat.sub_add_cancel hri,Function.iterate_add_apply,←eq,←Function.iterate_add_apply,
      Nat.sub_add_cancel hri,hit]
  have at_r : shortcutStep^[r] y = shortcutStep^[r-i] 1 := by
    rw [←eq,←hit,←Function.iterate_add_apply,Nat.sub_add_cancel hir]
  rcases shortcutIterate_one_eq_one_or_two (r-i) with h1 | h2
  · exact ⟨r,by omega,at_r.trans h1⟩
  exact ⟨r+1,hk,by rw [Function.iterate_succ_apply',at_r,h2,shortcutStep_two]⟩

/-- Only unmatched rows with a late hit can affect the orientation count. -/
theorem deletion (I : Finset ℕ) (P Q : ℕ → ℕ) (r k : ℕ) (hk : r+1 ≤ k) :
    |(((I.filter fun n => ReachesOne (P n) ∧ ¬ReachesOne (Q n)).card : ℕ) : ℤ) -
      ((I.filter fun n => early k (P n) ∧ ¬early k (Q n)).card : ℤ)| ≤
      ((I.filter fun n => unmatched P Q r n ∧ (late k (P n) ∨ late k (Q n))).card : ℤ) := by
  let A := I.filter fun n => ReachesOne (P n) ∧ ¬ReachesOne (Q n)
  let B := I.filter fun n => early k (P n) ∧ ¬early k (Q n)
  let C := I.filter fun n => unmatched P Q r n ∧ (late k (P n) ∨ late k (Q n))
  have ab : A ⊆ B ∪ C := by
    intro n hn
    obtain ⟨m,hp,hq⟩ := mem_filter.mp hn
    by_cases e : early k (P n)
    · exact mem_union_left _ (mem_filter.mpr ⟨m,e,fun z => hq (early_reaches z)⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨m,?_,Or.inl ⟨hp,e⟩⟩
    intro eq
    apply hq
    rw [reachesOne_shortcutIterate r,←eq]
    exact (reachesOne_shortcutIterate r _).mp hp
  have ba : B ⊆ A ∪ C := by
    intro n hn
    obtain ⟨m,hp,hq⟩ := mem_filter.mp hn
    by_cases e : ReachesOne (Q n)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨m,fun eq => hq (early_of_meet hk eq hp),Or.inr ⟨e,hq⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨m,early_reaches hp,e⟩)
  have h₁ := (card_le_card ab).trans (card_union_le B C)
  have h₂ := (card_le_card ba).trans (card_union_le A C)
  change |(A.card : ℤ) - B.card| ≤ (C.card : ℤ)
  rw [abs_le]
  omega

#print axioms deletion
end CollatzConjecture.PairDeadline

/-!
# Exact finite meeting tables from a single class count

The finite projection is executable. True roots are defined separately.
Equality of image sizes certifies every answer simultaneously even if
the truncated meeting test is not a transitive relation.
-/
namespace CollatzConjecture.MeetingDecoder
open Finset

def touched (k a b : ℕ) : Prop :=
  ∃ i ∈ range (k+1), ∃ j ∈ range (k+1), shortcutStep^[i] a = shortcutStep^[j] b

instance (k a b : ℕ) : Decidable (touched k a b) := by unfold touched; infer_instance

def choices (k a : ℕ) : Finset ℕ :=
  (range (a+1)).filter fun b => (0 < b ∨ a = 0) ∧ touched k a b

theorem self_choice (k a : ℕ) : a ∈ choices k a := by
  simp only [choices,mem_filter,mem_range,touched]
  exact ⟨by omega, by omega, 0, by omega, 0, by omega, rfl⟩

def pick (k a : ℕ) := (choices k a).min' ⟨a,self_choice k a⟩

def table (M k : ℕ) := (Icc 1 M).image (pick k)

def Root (a : ℕ) := ∀ b, 0 < b → ShortcutMeets a b → a ≤ b

open Classical
noncomputable def roots (M : ℕ) := (Icc 1 M).filter Root

theorem pick_spec (k a : ℕ) (ha : 0 < a) :
    0 < pick k a ∧ pick k a ≤ a ∧ ShortcutMeets a (pick k a) := by
  have h : pick k a ∈ choices k a := min'_mem _ _
  rw [choices, mem_filter,mem_range] at h
  obtain ⟨l,hp,i,_,j,_,e⟩ := h
  exact ⟨by omega,by omega,i,j,e⟩

theorem roots_subset (M k : ℕ) : roots M ⊆ table M k := by
  intro a ha
  obtain ⟨mem,root⟩ := mem_filter.mp ha
  have h := pick_spec k a (mem_Icc.mp mem).1
  exact mem_image.mpr ⟨a,mem,le_antisymm h.2.1 (root _ h.1 h.2.2)⟩

theorem reaches_root (a : ℕ) (ha : 0 < a) :
    ∃ b, 0 < b ∧ b ≤ a ∧ ShortcutMeets a b ∧ Root b := by
  classical
  let D := {b ∈ range (a+1) | 0 < b ∧ ShortcutMeets a b}
  have mem : a ∈ D := mem_filter.mpr ⟨mem_range.mpr (by omega),ha,.refl _⟩
  let b := D.min' ⟨a,mem⟩
  have hb : b ∈ D := min'_mem _ _
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hb
  have le : b ≤ a := Nat.le_of_lt_succ (mem_range.mp h1)
  refine ⟨b,h2,le,h3,fun c hc he => ?_⟩
  by_cases h : c ≤ a
  · exact min'_le D c (mem_filter.mpr ⟨mem_range.mpr (by omega),hc,h3.trans he⟩)
  · omega

theorem stabilizes (a : ℕ) (ha : 0 < a) : ∃ N, ∀ k ≥ N, Root (pick k a) := by
  obtain ⟨b,hb,le,rel,root⟩ := reaches_root a ha
  obtain ⟨i,j,eq⟩ := rel
  refine ⟨i+j,fun k hk => ?_⟩
  have mem : b ∈ choices k a := by
    simp only [choices,mem_filter,mem_range,touched]
    exact ⟨by omega,Or.inl hb,i,by omega,j,by omega,eq⟩
  have h := pick_spec k a ha
  have r : ShortcutMeets a b := ⟨i,j,eq⟩
  have pe : pick k a = b :=
    le_antisymm (min'_le _ _ mem) (root _ h.1 (r.symm.trans h.2.2))
  exact pe.symm ▸ root

private theorem simultaneous (s : Finset ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ a ∈ s, 0 < a → Root (pick k a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases ha : 0 < a
    · obtain ⟨B,hB⟩ := stabilizes a ha
      refine ⟨B+N,fun k hk b hb hp => ?_⟩
      rcases mem_insert.mp hb with rfl | hold
      · exact hB k (by omega)
      · exact hN k (by omega) b hold hp
    · refine ⟨N,fun k hk b hb hp => ?_⟩
      rcases mem_insert.mp hb with rfl | hold
      · omega
      · exact hN k hk b hold hp

theorem termination (M : ℕ) : ∃ N, ∀ k ≥ N, table M k = roots M := by
  obtain ⟨N,hN⟩ := simultaneous (Icc 1 M)
  refine ⟨N,fun k hk => Subset.antisymm ?_ (roots_subset M k)⟩
  intro x hx
  obtain ⟨a,mem,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  have h := pick_spec k a lo
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,h.2.1.trans hi⟩,hN k hk a mem lo⟩

theorem decode {M k : ℕ} (stop : (table M k).card = (roots M).card)
    {a b : ℕ} (ha : a ∈ Icc 1 M) (hb : b ∈ Icc 1 M) :
    ShortcutMeets a b ↔ pick k a = pick k b := by
  have eq : roots M = table M k := eq_of_subset_of_card_le (roots_subset M k) stop.le
  have r (x : ℕ) (hx : x ∈ Icc 1 M) : Root (pick k x) := by
    have h : pick k x ∈ roots M := eq.symm ▸ (show pick k x ∈ table M k from mem_image_of_mem _ hx)
    exact (mem_filter.mp h).2
  have p := pick_spec k a (mem_Icc.mp ha).1
  have q := pick_spec k b (mem_Icc.mp hb).1
  constructor
  · intro h
    have rel := p.2.2.symm.trans (h.trans q.2.2)
    exact le_antisymm (r a ha _ q.1 rel) (r b hb _ p.1 rel.symm)
  · intro h
    exact p.2.2.trans (h.symm ▸ q.2.2.symm)

#print axioms termination
#print axioms decode
end CollatzConjecture.MeetingDecoder

namespace CollatzConjecture.MeetingDecoder
open Finset

def passes (horizon : ℕ → ℕ) (a : ℕ) :=
  ∀ i ∈ range (horizon a+1), a ≤ shortcutStep^[i] a
instance (horizon : ℕ → ℕ) (a : ℕ) : Decidable (passes horizon a) := by
  unfold passes
  infer_instance

/-- Computable envelope. Any finite list of forward tests per start works. -/
def candidates (horizon : ℕ → ℕ) (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (passes horizon)

theorem advice_bound (horizon : ℕ → ℕ) (M : ℕ) :
    (roots M).card ≤ (candidates horizon M).card := by
  classical
  apply card_le_card
  intro a h
  obtain ⟨ma,r⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ma,fun i _ => r _ (shortcutIterate_pos (mem_Icc.mp ma).1 i)
    (shortcutMeets_iterate i a)⟩

theorem basin {M k : ℕ} (stop : (table M k).card = (roots M).card)
    {a : ℕ} (ha : a ∈ Icc 1 M) :
    ReachesOne a ↔ pick k a = pick k 1 := by
  have h1 : 1 ∈ Icc 1 M := mem_Icc.mpr ⟨le_rfl,(mem_Icc.mp ha).1.trans (mem_Icc.mp ha).2⟩
  rw [← decode stop ha h1]
  exact ⟨fun e => shortcutMeets_of_reachesOne e reachesOne_one,
    fun e => e.reachesOne.mpr reachesOne_one⟩

#print axioms advice_bound
#print axioms basin
end CollatzConjecture.MeetingDecoder
