/-!
# Necessary-condition filter soundness

Formalization of `lean-fa65731fd4c4`, specified by tcejvan19:
the intersection of necessary conditions for an exact property `P`
has no false negatives.  Equivalently, failing any one necessary
condition excludes `P`.  This is the abstract soundness core only:
it does not assert that any concrete Collatz filter's conditions are
necessary, nor that passing the filter implies `P` (false positives
are not excluded).
-/

namespace NecessaryConditionFilter

/-- `x` passes the filter given by the family of conditions `C`. -/
def Pass {α ι : Type _} (C : ι → α → Prop) (x : α) : Prop :=
  ∀ i, C i x

/-- Every condition in `C` is necessary for the exact property `P`. -/
def Necessary {α ι : Type _} (C : ι → α → Prop) (P : α → Prop) : Prop :=
  ∀ i x, P x → C i x

/-- No false negatives: anything with the exact property passes
    the whole intersection filter. -/
theorem no_false_negatives {α ι : Type _} {C : ι → α → Prop} {P : α → Prop}
    (hC : Necessary C P) {x : α} (hx : P x) : Pass C x :=
  fun i => hC i x hx

/-- Exclusion form: failing the filter (some necessary condition
    fails) excludes the exact property. -/
theorem not_property_of_not_pass {α ι : Type _} {C : ι → α → Prop}
    {P : α → Prop} (hC : Necessary C P) {x : α}
    (hx : ¬ Pass C x) : ¬ P x :=
  fun hPx => hx (no_false_negatives hC hPx)

/-- Single-condition exclusion: failing one necessary condition
    already excludes the exact property. -/
theorem not_property_of_fails_one {α ι : Type _} {C : ι → α → Prop}
    {P : α → Prop} (hC : Necessary C P) {x : α} (i : ι)
    (hx : ¬ C i x) : ¬ P x :=
  fun hPx => hx (hC i x hPx)

/-- Containment form: every exact-property point lies in the filter. -/
theorem property_subset_pass {α ι : Type _} {C : ι → α → Prop}
    {P : α → Prop} (hC : Necessary C P) :
    ∀ x, P x → Pass C x :=
  fun _ hx => no_false_negatives hC hx

/-- Adding conditions only shrinks the filter: passing a larger
    family implies passing any subfamily (via an index map). -/
theorem pass_of_pass_comp {α ι κ : Type _} {C : ι → α → Prop}
    (f : κ → ι) {x : α} (hx : Pass C x) : Pass (C ∘ f) x :=
  fun k => hx (f k)

/-- Refining conditions only shrinks the filter: if every `D`
    condition implies the corresponding `C` condition, passing `D`
    implies passing `C`. -/
theorem pass_of_pass_refined {α ι : Type _} {C D : ι → α → Prop}
    (h : ∀ i x, D i x → C i x) {x : α} (hx : Pass D x) : Pass C x :=
  fun i => h i x (hx i)

/-- Finite-list form: if every condition in a list is necessary
    for `P`, then `P x` satisfies every condition in the list. -/
theorem mem_all_of_property {α : Type _} {P : α → Prop}
    {l : List (α → Prop)}
    (hl : ∀ c ∈ l, ∀ x, P x → c x) {x : α} (hx : P x) :
    ∀ c ∈ l, c x :=
  fun c hc => hl c hc x hx

/-- Finite-list exclusion: failing one listed necessary condition
    excludes the exact property. -/
theorem not_property_of_fails_mem {α : Type _} {P : α → Prop}
    {l : List (α → Prop)}
    (hl : ∀ c ∈ l, ∀ x, P x → c x) {x : α}
    {c : α → Prop} (hc : c ∈ l) (hx : ¬ c x) : ¬ P x :=
  fun hPx => hx (hl c hc x hPx)

end NecessaryConditionFilter
