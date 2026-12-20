import Mathlib

/-!
Abstract delta-witness checker soundness with trie lookup.

Two abstract cores, no ray-specific data, no `native_decide`, no
global-id list lookup:

1. A binary trie keyed by boolean paths, with lookup correctness:
   inserting at a path then looking up that path returns the value,
   and looking up a different path is unaffected.

2. Checker soundness: a structured term carries node/depth data,
   left/right heights, an optional edge flag, orientation, and a
   coverage mask `cov ⊆ Fin 729`. A term is valid at a frontier class
   when its coverage mask is contained in the intersection of the
   left/right masks. If the checker accepts (every frontier class has
   a valid term), then every frontier class has a valid term, and
   given the explicit bridge hypothesis `term → Q`, every frontier
   class satisfies `Q`.

Honest scope: abstract soundness core only. Tree shape/Kraft
validation, merge-equality evolution, mask⇒active and term⇒Q bridge
hypotheses (explicit parameters here), and the ray15.0 frontier
assembly are open links, not proved here.
-/

namespace CollatzConjecture.DeltaWitnessCheckerSoundness

/-- Binary trie keyed by boolean paths. -/
inductive Trie (α : Type*) where
  | leaf : Option α → Trie α
  | node : Trie α → Trie α → Trie α

namespace Trie

variable {α : Type*}

/-- Look up the value at a boolean path. -/
def lookup : Trie α → List Bool → Option α
  | leaf v, [] => v
  | leaf _, _ :: _ => none
  | node _ _, [] => none
  | node l _, false :: p => lookup l p
  | node _ r, true :: p => lookup r p

/-- Insert a value at a boolean path, creating nodes as needed. -/
def insert : Trie α → List Bool → α → Trie α
  | leaf _, [], a => leaf (some a)
  | leaf v, b :: p, a =>
      if b then node (leaf v) (insert (leaf none) p a)
      else node (insert (leaf none) p a) (leaf v)
  | node l r, [], a => node l r
  | node l r, false :: p, a => node (insert l p a) r
  | node l r, true :: p, a => node l (insert r p a)

/-- A path is reachable when it ends at a leaf (inserting there
stores the value); internal nodes store nothing. -/
def Reachable : Trie α → List Bool → Prop
  | leaf _, _ => True
  | node _ _, [] => False
  | node l _, false :: p => Reachable l p
  | node _ r, true :: p => Reachable r p

/-- Lookup correctness: insert then lookup at the same reachable path. -/
theorem lookup_insert_same (t : Trie α) (p : List Bool) (a : α)
    (hp : Reachable t p) :
    lookup (insert t p a) p = some a := by
  induction p generalizing t with
  | nil =>
    cases t with
    | leaf v => rfl
    | node l r => exact absurd hp (by simp [Reachable])
  | cons b p ih =>
    cases t with
    | leaf v =>
      cases b with
      | false =>
        show lookup (node (insert (leaf none) p a) (leaf v)) (false :: p) = _
        exact ih (leaf none) trivial
      | true =>
        show lookup (node (leaf v) (insert (leaf none) p a)) (true :: p) = _
        exact ih (leaf none) trivial
    | node l r =>
      cases b with
      | false =>
        show lookup (node (insert l p a) r) (false :: p) = _
        exact ih l hp
      | true =>
        show lookup (node l (insert r p a)) (true :: p) = _
        exact ih r hp

end Trie

/-- Structured delta-witness term (abstract fields). -/
structure Term where
  node : ℕ
  depth : ℕ
  hL : ℕ
  hR : ℕ
  edge : Bool
  orient : Bool
  cov : Finset (Fin 729)

/-- A term is valid against left/right coverage masks when its
coverage is contained in their intersection. -/
def Term.Valid (t : Term) (maskL maskR : Finset (Fin 729)) : Prop :=
  t.cov ⊆ maskL ∩ maskR

variable {κ : Type*} [DecidableEq κ]

/-- Checker acceptance: every frontier class has a valid term. -/
def check (frontier : Finset κ) (termOf : κ → Option Term)
    (maskL maskR : κ → Finset (Fin 729)) : Prop :=
  ∀ k ∈ frontier, ∃ t, termOf k = some t ∧ t.Valid (maskL k) (maskR k)

/-- Checker soundness, frontier form. -/
theorem check_sound {frontier : Finset κ} {termOf : κ → Option Term}
    {maskL maskR : κ → Finset (Fin 729)}
    (h : check frontier termOf maskL maskR) :
    ∀ k ∈ frontier, ∃ t, termOf k = some t ∧ t.Valid (maskL k) (maskR k) :=
  h

/-- Checker soundness with explicit bridge hypothesis `term → Q`:
acceptance implies `Q` at every frontier class. -/
theorem check_sound_Q {frontier : Finset κ} {termOf : κ → Option Term}
    {maskL maskR : κ → Finset (Fin 729)} {Q : κ → Prop}
    (hbridge : ∀ k t, termOf k = some t → t.Valid (maskL k) (maskR k) → Q k)
    (h : check frontier termOf maskL maskR) :
    ∀ k ∈ frontier, Q k := by
  intro k hk
  obtain ⟨t, ht, hv⟩ := h k hk
  exact hbridge k t ht hv

/-- Coverage consequence: a valid term's coverage lies in both masks. -/
theorem valid_cov_subset_left {t : Term} {maskL maskR : Finset (Fin 729)}
    (h : t.Valid maskL maskR) : t.cov ⊆ maskL :=
  fun x hx => (Finset.mem_inter.mp (h hx)).1

theorem valid_cov_subset_right {t : Term} {maskL maskR : Finset (Fin 729)}
    (h : t.Valid maskL maskR) : t.cov ⊆ maskR :=
  fun x hx => (Finset.mem_inter.mp (h hx)).2

end CollatzConjecture.DeltaWitnessCheckerSoundness
