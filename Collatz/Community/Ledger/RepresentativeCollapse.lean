import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Representative collapse loses buyers: exact criterion (abstract core)

Formalization of tcejvan19's stated criterion (part
`lean-d122881392aa`, triage classification `n-0b16f3c3b0`).  This is
verification/formalization of a known finite-set argument, not a new
mechanism.  Neither row-314 callback is discharged; Collatz is not
proved.

Setup: a finite family of lines `line i` (subsets of a buyer type),
grouped by a class key `key i` (in the application, `(owner, price)`),
with one chosen representative `rep k` per class.  The collapse keeps
only the representative lines.  Results:

* Classwise, collapse preserves a class union iff every line of the
  class is contained in the representative line
  (`class_union_eq_rep_iff`).
* Globally, that containment condition is always sufficient
  (`collapse_eq_union_of_subset`), and it is also necessary under an
  explicit separation hypothesis between classes
  (`collapse_eq_union_iff_of_separated`).  Without separation the
  necessity is false: another class's representative can cover a
  non-representative line (`counterexample_no_separation`).
* Gcd-modulus coarsening of affine lines `x ≡ aᵢ [ZMOD mᵢ]` to the
  full class `x ≡ r [ZMOD g]` (with `g ∣ mᵢ`, e.g. `g` a gcd of the
  moduli, and `aᵢ ≡ r [ZMOD g]`) preserves the union iff the union
  already fills the full class (`coarsen_eq_iff`).  Otherwise buyers
  are added: `0 mod 6` and `0 mod 10` coarsen to the evens and gain
  `2` (`counterexample_coarsen`), while `0 mod 4` and `2 mod 4`
  already fill the evens (`coarsen_fills_example`).

Remaining explicit links: identification of `line`, `key`, `rep` with
the actual exact finite lines and `(owner, price)` classes on rows
`(2,1)`, `(2,2)`, `(2,4)`, separation there, and any
RemainingOffRay payment composition.
-/

namespace RepresentativeCollapse

/-- Finite union of a family of lines. -/
def UnionOf {ι α : Type*} (s : Finset ι) (line : ι → Set α) : Set α :=
  ⋃ i ∈ s, line i

/-- Representative collapse: keep only `line (rep (key i))`. -/
def Collapse {ι κ α : Type*} (s : Finset ι) (line : ι → Set α)
    (key : ι → κ) (rep : κ → ι) : Set α :=
  ⋃ i ∈ s, line (rep (key i))

theorem mem_unionOf {ι α : Type*} {s : Finset ι} {line : ι → Set α}
    {x : α} : x ∈ UnionOf s line ↔ ∃ i ∈ s, x ∈ line i := by
  simp [UnionOf]

theorem mem_collapse {ι κ α : Type*} {s : Finset ι} {line : ι → Set α}
    {key : ι → κ} {rep : κ → ι} {x : α} :
    x ∈ Collapse s line key rep ↔ ∃ i ∈ s, x ∈ line (rep (key i)) := by
  simp [Collapse]

/-- Classwise criterion: the union of one class equals its
representative line iff every line of the class is contained in the
representative line. -/
theorem class_union_eq_rep_iff {ι κ α : Type*} [DecidableEq κ] {s : Finset ι}
    {line : ι → Set α} {key : ι → κ} {rep : κ → ι} {k : κ}
    (hrep : rep k ∈ s) (hkey : key (rep k) = k) :
    UnionOf (s.filter (fun i => key i = k)) line = line (rep k) ↔
      ∀ i ∈ s, key i = k → line i ⊆ line (rep k) := by
  constructor
  · intro h i hi hik x hx
    rw [← h]
    exact mem_unionOf.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hik⟩, hx⟩
  · intro h
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_unionOf.mp hx
      rw [Finset.mem_filter] at hi
      exact h i hi.1 hi.2 hxi
    · intro x hx
      exact mem_unionOf.mpr
        ⟨rep k, Finset.mem_filter.mpr ⟨hrep, hkey⟩, hx⟩

/-- Collapse never adds buyers, provided representatives are chosen
from the family. -/
theorem collapse_subset_union {ι κ α : Type*} {s : Finset ι}
    {line : ι → Set α} {key : ι → κ} {rep : κ → ι}
    (hrep : ∀ i ∈ s, rep (key i) ∈ s) :
    Collapse s line key rep ⊆ UnionOf s line := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_collapse.mp hx
  exact mem_unionOf.mpr ⟨rep (key i), hrep i hi, hxi⟩

/-- Sufficiency, no separation needed: if every line is contained in
its class representative line, collapse preserves the union. -/
theorem collapse_eq_union_of_subset {ι κ α : Type*} {s : Finset ι}
    {line : ι → Set α} {key : ι → κ} {rep : κ → ι}
    (hrep : ∀ i ∈ s, rep (key i) ∈ s)
    (hsub : ∀ i ∈ s, line i ⊆ line (rep (key i))) :
    Collapse s line key rep = UnionOf s line := by
  apply Set.Subset.antisymm (collapse_subset_union hrep)
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_unionOf.mp hx
  exact mem_collapse.mpr ⟨i, hi, hsub i hi hxi⟩

/-- Exact global criterion under class separation: no line meets a
representative line of a different class.  Then collapse preserves
the union iff every line is contained in its own representative. -/
theorem collapse_eq_union_iff_of_separated {ι κ α : Type*}
    {s : Finset ι} {line : ι → Set α} {key : ι → κ} {rep : κ → ι}
    (hrep : ∀ i ∈ s, rep (key i) ∈ s)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, key j ≠ key i →
      Disjoint (line i) (line (rep (key j)))) :
    Collapse s line key rep = UnionOf s line ↔
      ∀ i ∈ s, line i ⊆ line (rep (key i)) := by
  constructor
  · intro h i hi x hx
    have hxU : x ∈ UnionOf s line := mem_unionOf.mpr ⟨i, hi, hx⟩
    rw [← h] at hxU
    obtain ⟨j, hj, hxj⟩ := mem_collapse.mp hxU
    by_cases hkj : key j = key i
    · rwa [hkj] at hxj
    · exact absurd hxj (Set.disjoint_left.mp (hsep i hi j hj hkj) hx)
  · intro hsub
    exact collapse_eq_union_of_subset hrep hsub

/-- Separation is essential: without it, collapse can preserve the
union even though a non-representative line is not contained in its
own representative (the other class's representative covers it). -/
theorem counterexample_no_separation :
    Collapse (Finset.range 4)
        (fun i => if i = 0 then ({0} : Set ℕ)
          else if i = 2 then {1} else {0, 1})
        (fun i => i / 2) (fun k => 2 * k) =
      UnionOf (Finset.range 4)
        (fun i => if i = 0 then ({0} : Set ℕ)
          else if i = 2 then {1} else {0, 1}) ∧
    ¬ (fun i => if i = 0 then ({0} : Set ℕ)
        else if i = 2 then {1} else {0, 1}) 1 ⊆
      (fun i => if i = 0 then ({0} : Set ℕ)
        else if i = 2 then {1} else {0, 1}) ((fun k => 2 * k) ((fun i => i / 2) 1)) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_collapse, mem_unionOf, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hx⟩
      interval_cases i <;> simp at hx ⊢
      · exact ⟨0, by norm_num, by simpa using hx⟩
      · exact ⟨0, by norm_num, by simpa using hx⟩
      · exact ⟨2, by norm_num, by simpa using hx⟩
      · exact ⟨2, by norm_num, by simpa using hx⟩
    · rintro ⟨i, hi, hx⟩
      interval_cases i <;> simp at hx ⊢
      · exact ⟨0, by norm_num, by simpa using hx⟩
      · rcases hx with rfl | rfl
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, by simpa using hx⟩
      · rcases hx with rfl | rfl
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, by simp⟩
  · intro h
    have h1 : (1 : ℕ) ∈ ({0, 1} : Set ℕ) := by simp
    have h2 := h h1
    simp at h2

/-- An affine line over the integers: a residue class. -/
def AffineLine (a m : ℤ) : Set ℤ := {x | x ≡ a [ZMOD m]}

theorem mem_affineLine {a m x : ℤ} :
    x ∈ AffineLine a m ↔ x ≡ a [ZMOD m] := Iff.rfl

/-- A line whose modulus is a multiple of `g` and whose residue
agrees with `r` modulo `g` lies in the full class `r mod g`.  In
particular this applies with `g` the gcd of the family moduli. -/
theorem affineLine_subset_class {a r m g : ℤ} (hgm : g ∣ m)
    (har : a ≡ r [ZMOD g]) : AffineLine a m ⊆ AffineLine r g := by
  intro x hx
  exact (hx.of_dvd hgm).trans har

/-- Gcd-modulus coarsening criterion: replacing the union by the
full class preserves it iff the union already fills the full class,
point by point. -/
theorem coarsen_eq_iff {ι : Type*} {s : Finset ι} {a m : ι → ℤ}
    {r g : ℤ}
    (hsub : ∀ i ∈ s, AffineLine (a i) (m i) ⊆ AffineLine r g) :
    UnionOf s (fun i => AffineLine (a i) (m i)) = AffineLine r g ↔
      ∀ x ∈ AffineLine r g, ∃ i ∈ s, x ∈ AffineLine (a i) (m i) := by
  constructor
  · intro h x hx
    rw [← h] at hx
    exact mem_unionOf.mp hx
  · intro h
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_unionOf.mp hx
      exact hsub i hi hxi
    · intro x hx
      exact mem_unionOf.mpr (h x hx)

/-- Coarsening can add buyers: `0 mod 6` and `0 mod 10` lie in the
evens (`gcd 6 10 = 2`), but their union is not all evens; `2` is
gained. -/
theorem counterexample_coarsen :
    Nat.gcd 6 10 = 2 ∧
    UnionOf ({0, 1} : Finset ℕ)
        (fun i => AffineLine 0 (if i = 0 then 6 else 10)) ≠
      AffineLine 0 2 ∧
    (2 : ℤ) ∈ AffineLine 0 2 ∧
    (2 : ℤ) ∉ UnionOf ({0, 1} : Finset ℕ)
        (fun i => AffineLine 0 (if i = 0 then 6 else 10)) := by
  refine ⟨by decide, ?_, by rfl, ?_⟩
  · intro h
    have h2 : (2 : ℤ) ∈ AffineLine 0 2 := rfl
    rw [← h] at h2
    obtain ⟨i, hi, hxi⟩ := mem_unionOf.mp h2
    fin_cases hi <;> simp [AffineLine, Int.ModEq] at hxi
  · intro h2
    obtain ⟨i, hi, hxi⟩ := mem_unionOf.mp h2
    fin_cases hi <;> simp [AffineLine, Int.ModEq] at hxi

/-- The criterion is attainable: `0 mod 4` and `2 mod 4` already
fill the evens, so coarsening to the full class `0 mod 2` (a common
divisor of the moduli) preserves the union. -/
theorem coarsen_fills_example :
    UnionOf ({0, 1} : Finset ℕ)
        (fun i => AffineLine (if i = 0 then 0 else 2) 4) =
      AffineLine 0 2 := by
  ext x
  simp only [mem_unionOf]
  constructor
  · rintro ⟨i, hi, hx⟩
    fin_cases hi <;> simp [AffineLine, Int.ModEq] at hx ⊢ <;> omega
  · intro hx
    simp [AffineLine, Int.ModEq] at hx
    by_cases h4 : x % 4 = 0
    · exact ⟨0, by simp, by simp [AffineLine, Int.ModEq, h4]⟩
    · refine ⟨1, by simp, ?_⟩
      simp [AffineLine, Int.ModEq]
      omega

#print axioms class_union_eq_rep_iff
#print axioms collapse_subset_union
#print axioms collapse_eq_union_of_subset
#print axioms collapse_eq_union_iff_of_separated
#print axioms counterexample_no_separation
#print axioms affineLine_subset_class
#print axioms coarsen_eq_iff
#print axioms counterexample_coarsen
#print axioms coarsen_fills_example

end RepresentativeCollapse
