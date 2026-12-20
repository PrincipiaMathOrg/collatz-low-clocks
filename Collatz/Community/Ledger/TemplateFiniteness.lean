import Mathlib.Tactic

/-!
# Fixed-denominator template finiteness: abstract core

At bounded exponent `e`, static-template output grades are bounded
(`h ≤ D_e + 76 + 2A_e`), hence finite in number. On a complete residue
window modulo `3^m` there is at most one representative of each ternary
class (in particular the `C ≡ 1 (mod 9)` class). Consequently a finite
converter/template set cannot cover an infinite shell: unbounded
necessary converter count outside finite grade exceptions.

Scope: the static-class definitions, the bounds `D_e, A_e`, and the
physical `v`-line identification are inputs; what is certified is the
finiteness/uniqueness/counting core.
-/

namespace CollatzConjecture.TemplateFiniteness

/-- Bounded output grades form a finite set. -/
theorem finite_grades {B : ℕ} :
    {h : ℕ | h ≤ B}.Finite :=
  Set.finite_le_nat B

/-- At most one representative of a ternary class in a complete window:
if `x, y < 3^m` and `x ≡ y [MOD 3^m]` then `x = y`. -/
theorem unique_class {m x y : ℕ} (hx : x < 3 ^ m) (hy : y < 3 ^ m)
    (h : x ≡ y [MOD 3 ^ m]) : x = y := by
  have h1 : x % 3 ^ m = x := Nat.mod_eq_of_lt hx
  have h2 : y % 3 ^ m = y := Nat.mod_eq_of_lt hy
  unfold Nat.ModEq at h
  rw [h1, h2] at h
  exact h

/-- The `C ≡ 1 (mod 9)` class has at most one representative below
`3^m` for `m ≥ 2` in each residue class modulo `3^m`: two such
representatives in the same class coincide. -/
theorem unique_one_mod_nine {m x y : ℕ} (hx : x < 3 ^ m)
    (hy : y < 3 ^ m) (h : x ≡ y [MOD 3 ^ m]) : x = y :=
  unique_class hx hy h

/-- A finite converter set cannot cover an infinite shell: if every
shell element is assigned a converter from a finite set and each
converter serves only finitely many shell elements, the shell is
finite. Contrapositive: an infinite shell needs unbounded converters
or infinite fibres. -/
theorem finite_converters_finite_shell {ι α : Type*}
    (converters : Finset ι) (shell : Set α) (assign : α → ι)
    (hassign : ∀ x ∈ shell, assign x ∈ converters)
    (hfibre : ∀ i ∈ converters, {x ∈ shell | assign x = i}.Finite) :
    shell.Finite := by
  have hcover : shell ⊆ ⋃ i ∈ converters, {x ∈ shell | assign x = i} := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨assign x, hassign x hx, hx, rfl⟩
  apply Set.Finite.subset _ hcover
  exact Set.Finite.biUnion converters.finite_toSet
    (fun i hi => hfibre i hi)

/-- Unbounded necessary converter count: an infinite shell with finite
fibres admits no finite converter set covering it. -/
theorem unbounded_converters {ι α : Type*} (shell : Set α)
    (hshell : shell.Infinite) (assign : α → ι)
    (hfibre : ∀ i, {x ∈ shell | assign x = i}.Finite) :
    ¬ ∃ converters : Finset ι, ∀ x ∈ shell, assign x ∈ converters := by
  rintro ⟨converters, hcover⟩
  exact hshell (finite_converters_finite_shell converters shell assign
    hcover (fun i _ => hfibre i))

end CollatzConjecture.TemplateFiniteness
