import Mathlib

/-!
# Sparse Discounted finite-envelope lift: abstract core

Part `lean-0a4a557b322e`.  Abstract finite-envelope core for
lifting a universal sparse Discounted result through a finite
Used DAG: a finite list of positive-slope affine forms has a
sparse preimage envelope whenever every positive-slope affine
preimage of the bad set is sparse (the compatible affine
nonmerger input); anything contained in the envelope is sparse;
in particular a union over ALL tariffs `s, fee, F, Keep, Extra`
is sparse as soon as every tariff's discount set is contained
in one fixed finite envelope, with no finiteness assumption on
the tariff family.  A density-zero conclusion follows from an
explicit sparse-to-density interface hypothesis.

Explicit remaining, not proved here: the literal 4865-node
Used DAG and its decreasing-dependency envelope, `pick_spec`
and the `h % 8 = 7` physical-parent identification, the
compatible affine nonmerger density / probability theorem,
and the canonical original-rank wrapper, toward
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace SparseEnvelopeCore

/-- The finite affine envelope of a bad set `S` under a list of
affine forms `(a, b)`, evaluated as `a + b * u`. -/
def Envelope (forms : List (ℕ × ℕ)) (S : ℕ → Prop) (u : ℕ) : Prop :=
  ∃ f ∈ forms, S (f.1 + f.2 * u)

/-- A finite list of positive-slope affine forms has a sparse
envelope, given sparse closure under unions and sparse
positive-slope affine preimages of `S`. -/
theorem envelope_sparse {Sparse : (ℕ → Prop) → Prop}
    (hUnion : ∀ {A B : ℕ → Prop}, Sparse A → Sparse B →
      Sparse (fun u => A u ∨ B u))
    (hEmpty : Sparse (fun _ => False))
    {S : ℕ → Prop}
    (hPre : ∀ a b : ℕ, 0 < b → Sparse (fun u => S (a + b * u)))
    (forms : List (ℕ × ℕ))
    (hSlope : ∀ f ∈ forms, 0 < f.2) :
    Sparse (Envelope forms S) := by
  induction forms with
  | nil =>
      have : Envelope [] S = fun _ => False := by
        funext u
        simp [Envelope]
      rw [this]
      exact hEmpty
  | cons f rest ih =>
      have hf : 0 < f.2 := hSlope f (by simp)
      have hrest : ∀ g ∈ rest, 0 < g.2 :=
        fun g hg => hSlope g (by simp [hg])
      have hEq : Envelope (f :: rest) S =
          fun u => S (f.1 + f.2 * u) ∨ Envelope rest S u := by
        funext u
        apply propext
        constructor
        · rintro ⟨g, hg, hS⟩
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact Or.inl hS
          · exact Or.inr ⟨g, hg, hS⟩
        · rintro (hS | ⟨g, hg, hS⟩)
          · exact ⟨f, by simp, hS⟩
          · exact ⟨g, by simp [hg], hS⟩
      rw [hEq]
      exact hUnion (hPre f.1 f.2 hf) (ih hrest)

/-- Anything contained in a sparse envelope is sparse. -/
theorem sparse_of_subset_envelope {Sparse : (ℕ → Prop) → Prop}
    (hSubset : ∀ {A B : ℕ → Prop}, (∀ u, A u → B u) →
      Sparse B → Sparse A)
    {forms : List (ℕ × ℕ)} {S A : ℕ → Prop}
    (hSub : ∀ u, A u → Envelope forms S u)
    (hEnv : Sparse (Envelope forms S)) :
    Sparse A :=
  hSubset hSub hEnv

/-- The union over an arbitrary tariff family is sparse as soon
as every tariff's discount set is contained in one fixed sparse
envelope.  No finiteness of the tariff family is needed; this
is the step that exports the conclusion over ALL
`s, fee, F, Keep, Extra` at once. -/
theorem tariff_union_sparse {Sparse : (ℕ → Prop) → Prop}
    (hSubset : ∀ {A B : ℕ → Prop}, (∀ u, A u → B u) →
      Sparse B → Sparse A)
    {Tariff : Type} {D : Tariff → ℕ → Prop}
    {forms : List (ℕ × ℕ)} {S : ℕ → Prop}
    (hContain : ∀ t u, D t u → Envelope forms S u)
    (hEnv : Sparse (Envelope forms S)) :
    Sparse (fun u => ∃ t, D t u) := by
  apply hSubset _ hEnv
  rintro u ⟨t, ht⟩
  exact hContain t u ht

/-- Density-zero export through an explicit sparse-to-density
interface: if sparse sets have upper Banach density zero (the
probability input, left as a hypothesis), so does the
all-tariff discount union contained in a sparse envelope. -/
theorem tariff_union_density_zero {Sparse : (ℕ → Prop) → Prop}
    {density : (ℕ → Prop) → ℝ}
    (hDensity : ∀ A, Sparse A → density A = 0)
    (hSubset : ∀ {A B : ℕ → Prop}, (∀ u, A u → B u) →
      Sparse B → Sparse A)
    {Tariff : Type} {D : Tariff → ℕ → Prop}
    {forms : List (ℕ × ℕ)} {S : ℕ → Prop}
    (hContain : ∀ t u, D t u → Envelope forms S u)
    (hEnv : Sparse (Envelope forms S)) :
    density (fun u => ∃ t, D t u) = 0 :=
  hDensity _ (tariff_union_sparse hSubset hContain hEnv)

/-- The `h % 8 = 7` row form: such an `h` is `8 * q + 7`.
Physical-parent identification via `pick_spec` remains an
explicit caller hypothesis. -/
theorem row_form {h : ℕ} (hh : h % 8 = 7) :
    ∃ q, h = 8 * q + 7 := by
  refine ⟨h / 8, ?_⟩
  omega

/-- Parent identification interface: a selector specification
plus the row form identifies the physical parent value. -/
theorem parent_identified {h parent q : ℕ}
    (hRow : h = 8 * q + 7)
    (hPick : parent = 8 * q + 7) :
    parent = h := by
  rw [hPick, hRow]

/-- Finite-envelope size bookkeeping for the 4865-node book:
an envelope with at most one form per node has length at most
4865, and a sub-envelope is no larger. -/
theorem envelope_length_le {forms sub : List (ℕ × ℕ)}
    (hBook : forms.length ≤ 4865)
    (hSub : sub.length ≤ forms.length) :
    sub.length ≤ 4865 :=
  le_trans hSub hBook

end SparseEnvelopeCore
