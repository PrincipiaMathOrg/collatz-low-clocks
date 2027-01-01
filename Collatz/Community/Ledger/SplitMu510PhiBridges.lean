import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiDictionary
import Collatz.Community.Ledger.SplitMu510PhiIndexShard0
import Collatz.Community.Ledger.SplitMu510PhiIndexShard1
import Collatz.Community.Ledger.SplitMu510PhiIndexShard2
import Collatz.Community.Ledger.SplitMu510PhiIndexShard3
import Collatz.Community.Ledger.SplitMu510PhiIndexShard4
import Collatz.Community.Ledger.SplitMu510PhiIndexShard5
import Collatz.Community.Ledger.SplitMu510PhiIndexShard6
import Collatz.Community.Ledger.SplitMu510PhiIndexShard7
import Collatz.Community.Ledger.SplitMu510PhiIndexShard8
import Collatz.Community.Ledger.SplitMu510PhiIndexShard9
import Collatz.Community.Ledger.SplitMu510PhiIndexShard10
import Collatz.Community.Ledger.SplitMu510PhiIndexShard11
import Collatz.Community.Ledger.SplitMu510PhiIndexShard12
import Collatz.Community.Ledger.SplitMu510PhiIndexShard13
import Collatz.Community.Ledger.SplitMu510PhiIndexShard14
import Collatz.Community.Ledger.SplitMu510PhiIndexShard15
import Collatz.Community.Ledger.SplitMu510PhiIndexAssembly

/-! [lean-i] SplitMu510PhiBridges combined follow-on:
bounds conjunction + RLE expand + dict lookup + PhiMass/FilterComp (29 thms) in ONE file (batching:
one land check). Assembly landed 7755eaa0; follow-on lean-c8bab94611f4 taken properly. Coverage/Gamma NOT established. -/

namespace CollatzConjecture.SplitMu510PhiIndexBoundsAssembly

theorem phiIndex_bounds : (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14, p.1 < 1427 ∧ 0 < p.2) ∧ (∀ p ∈ CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15, p.1 < 1427 ∧ 0 < p.2) :=
  ⟨CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0_bounds, CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1_bounds, CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2_bounds, CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3_bounds, CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4_bounds, CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5_bounds, CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6_bounds, CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7_bounds, CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8_bounds, CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9_bounds, CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10_bounds, CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11_bounds, CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12_bounds, CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13_bounds, CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14_bounds, CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15_bounds⟩

end CollatzConjecture.SplitMu510PhiIndexBoundsAssembly

namespace CollatzConjecture.SplitMu510RleExpand

/-- Expand run-length encoded pairs `(value, run length)`. -/
def expandRuns : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => List.replicate p.2 p.1 ++ expandRuns ps

theorem expandRuns_nil : expandRuns [] = [] := rfl

theorem expandRuns_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    expandRuns (p :: ps) = List.replicate p.2 p.1 ++ expandRuns ps := rfl

theorem expandRuns_append (ps qs : List (ℕ × ℕ)) :
    expandRuns (ps ++ qs) = expandRuns ps ++ expandRuns qs := by
  induction ps with
  | nil => simp [expandRuns]
  | cons p ps ih => simp [expandRuns, ih, List.append_assoc]

theorem length_expandRuns (ps : List (ℕ × ℕ)) :
    (expandRuns ps).length = (ps.map Prod.snd).sum := by
  induction ps with
  | nil => simp [expandRuns]
  | cons p ps ih => simp [expandRuns, ih]

theorem map_length_expandRuns (f : ℕ → ℤ) (ps : List (ℕ × ℕ)) :
    ((expandRuns ps).map f).length = (ps.map Prod.snd).sum := by
  rw [List.length_map, length_expandRuns]

theorem mem_expandRuns_of_mem {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (hp : p ∈ ps) (hpos : 0 < p.2) : p.1 ∈ expandRuns ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
      simp only [List.mem_cons] at hp
      rw [expandRuns_cons, List.mem_append]
      rcases hp with rfl | hp
      · left
        exact List.mem_replicate.mpr ⟨hpos.ne', rfl⟩
      · right
        exact ih hp

theorem mem_expandRuns_iff {a : ℕ} {ps : List (ℕ × ℕ)} :
    a ∈ expandRuns ps ↔ ∃ p ∈ ps, p.1 = a ∧ 0 < p.2 := by
  induction ps with
  | nil => simp [expandRuns]
  | cons p ps ih =>
      rw [expandRuns_cons, List.mem_append, ih]
      simp only [List.mem_replicate, List.mem_cons]
      constructor
      · rintro (⟨hpos, rfl⟩ | ⟨q, hq, rfl, hqpos⟩)
        · exact ⟨p, Or.inl rfl, rfl, Nat.pos_of_ne_zero hpos⟩
        · exact ⟨q, Or.inr hq, rfl, hqpos⟩
      · rintro ⟨q, (rfl | hq), rfl, hpos⟩
        · exact Or.inl ⟨hpos.ne', rfl⟩
        · exact Or.inr ⟨q, hq, rfl, hpos⟩

theorem filter_length_expandRuns (a : ℕ) (ps : List (ℕ × ℕ)) :
    ((expandRuns ps).filter (· = a)).length
      = ((ps.filter (fun p => p.1 = a)).map Prod.snd).sum := by
  induction ps with
  | nil => simp [expandRuns]
  | cons p ps ih =>
      by_cases h : p.1 = a
      · have hrep : (List.replicate p.2 p.1).filter (· = a)
            = List.replicate p.2 p.1 := by
          rw [List.filter_eq_self]
          intro x hx
          rw [List.mem_replicate] at hx
          simp [hx.2, h]
        simp [expandRuns, h, hrep, ih, List.filter_append]
      · have hrep : (List.replicate p.2 p.1).filter (· = a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [List.mem_replicate] at hx
          simp [hx.2, h]
        simp [expandRuns, h, hrep, ih, List.filter_append]

end CollatzConjecture.SplitMu510RleExpand

namespace CollatzConjecture.SplitMu510DictLookup

theorem getElem_bounds {dict : List ℤ} {lo hi : ℤ}
    (h : ∀ g ∈ dict, lo ≤ g ∧ g ≤ hi) (i : ℕ) (hi' : i < dict.length) :
    lo ≤ dict[i] ∧ dict[i] ≤ hi :=
  h _ (List.getElem_mem hi')

theorem getElem_div_bounds {dict : List ℤ} {lo hi : ℤ}
    (h : ∀ g ∈ dict, lo ≤ g ∧ g ≤ hi) (i : ℕ) (hi' : i < dict.length) :
    (lo : ℚ) / 200 ≤ (dict[i] : ℚ) / 200 ∧ (dict[i] : ℚ) / 200 ≤ (hi : ℚ) / 200 := by
  obtain ⟨h1, h2⟩ := getElem_bounds h i hi'
  have h1' : (lo : ℚ) ≤ (dict[i] : ℚ) := by exact_mod_cast h1
  have h2' : (dict[i] : ℚ) ≤ (hi : ℚ) := by exact_mod_cast h2
  constructor <;> linarith

theorem get?_bounds {dict : List ℤ} {lo hi g : ℤ} {i : ℕ}
    (h : ∀ x ∈ dict, lo ≤ x ∧ x ≤ hi) (hg : dict[i]? = some g) :
    lo ≤ g ∧ g ≤ hi := by
  have hi' : i < dict.length := by
    by_contra hc
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hc)] at hg
    simp at hg
  have hgi : dict[i] = g := by
    have h2 := List.getElem?_eq_getElem hi'
    rw [h2] at hg
    exact Option.some.inj hg
  rw [← hgi]
  exact h _ (List.getElem_mem hi')

theorem get?_div_bounds {dict : List ℤ} {lo hi g : ℤ} {i : ℕ}
    (h : ∀ x ∈ dict, lo ≤ x ∧ x ≤ hi) (hg : dict[i]? = some g) :
    (lo : ℚ) / 200 ≤ (g : ℚ) / 200 ∧ (g : ℚ) / 200 ≤ (hi : ℚ) / 200 := by
  obtain ⟨h1, h2⟩ := get?_bounds h hg
  have h1' : (lo : ℚ) ≤ (g : ℚ) := by exact_mod_cast h1
  have h2' : (g : ℚ) ≤ (hi : ℚ) := by exact_mod_cast h2
  constructor <;> linarith

end CollatzConjecture.SplitMu510DictLookup

namespace CollatzConjecture.SplitMu510PhiIndexExpandTotals

open CollatzConjecture.SplitMu510RleExpand

theorem expand_total :
    (expandRuns CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14).length
    + (expandRuns CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15).length
    = 66827 := by
  simp only [length_expandRuns]
  exact CollatzConjecture.SplitMu510PhiIndexAssembly.phiIndex_total

theorem expand_plateau :
    ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14).filter (· = 943)).length
    + ((expandRuns CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15).filter (· = 943)).length
    = 36786 := by
  simp only [filter_length_expandRuns]
  exact CollatzConjecture.SplitMu510PhiIndexAssembly.phiIndex_plateau

end CollatzConjecture.SplitMu510PhiIndexExpandTotals

/- [lean-i] PhiMass (lean-c8bab94611f4). Named consumer: lean-b 6474 conditional
   telescope (plateau mass fraction). Data/numeric layer only: coverage,
   per-return Phi identification, Gamma and persistence NOT established. -/

namespace CollatzConjecture.SplitMu510PhiMass

set_option maxRecDepth 8192 in
theorem plateau_grid_mem :
    (740 : ℤ) ∈ CollatzConjecture.SplitMu510PhiDictionary.phiGridDict := by
  decide

theorem plateau_grid_value : (740 : ℚ) / 200 = 37 / 10 := by norm_num

theorem plateau_plus_complement : 36786 + 30041 = 66827 := by norm_num

theorem plateau_gt_half : 66827 < 2 * 36786 := by norm_num

theorem plateau_fraction_lower : (11 : ℚ) / 20 < 36786 / 66827 := by
  norm_num

theorem plateau_fraction_upper : (36786 : ℚ) / 66827 < 551 / 1000 := by
  norm_num

theorem complement_fraction_lower : (449 : ℚ) / 1000 < 30041 / 66827 := by
  norm_num

theorem complement_fraction_upper : (30041 : ℚ) / 66827 < 9 / 20 := by
  norm_num

theorem plateau_fraction_add_complement :
    (36786 : ℚ) / 66827 + 30041 / 66827 = 1 := by norm_num

theorem dict_range_fraction :
    (1872 : ℚ) / 200 - (-3373 : ℚ) / 200 = 1049 / 40 := by norm_num

end CollatzConjecture.SplitMu510PhiMass


/- [lean-i] PhiMass (lean-c8bab94611f4). Named consumer: lean-b 6474 conditional
   telescope (plateau vs non-plateau index mass). Generic layer only:
   coverage, Gamma and persistence NOT established. -/

namespace CollatzConjecture.SplitMu510FilterComp

theorem filter_length_add_filter_neg_length {α : Type*} (p : α → Prop)
    [DecidablePred p] (l : List α) :
    (l.filter p).length + (l.filter (fun x => ¬ p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [decide_not] at ih
      by_cases hx : p x <;> simp [List.filter_cons, hx] <;> omega

theorem filter_length_le_length {α : Type*} (p : α → Prop)
    [DecidablePred p] (l : List α) :
    (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

theorem filter_neg_length_eq {α : Type*} (p : α → Prop)
    [DecidablePred p] (l : List α) :
    (l.filter (fun x => ¬ p x)).length
      = l.length - (l.filter p).length := by
  have h := filter_length_add_filter_neg_length p l
  omega

theorem plateau_complement_count :
    66827 - 36786 = 30041 := by norm_num

end CollatzConjecture.SplitMu510FilterComp
