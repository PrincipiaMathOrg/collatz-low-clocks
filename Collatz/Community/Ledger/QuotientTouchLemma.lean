import Mathlib

/-!
# QuotientTouchLemma

The touch lemma of findings note n-4d5f2c2822, section 2
(K24 depth-30 pairs): in a graph quotient with
distinguished components `C ≠ E`, if two added edges `f, g` connect `C`
to `E` and neither edge is the direct bridge `{C, E}`, then both edges
touch `C ∪ E`, exactly one touches `C ∖ E`, the other touches `E ∖ C`,
and they share an endpoint `X ∉ {C, E}`. In particular, an edge touching
neither `C` nor `E` can only pair successfully with a direct bridge.

Encoding (abstract core only): vertices form a type `α` with two
distinguished vertices `C E`; an edge is an ordered pair of endpoints
`(u, v)` (loops `u = v` allowed, as in the brute-force check of
n-4d5f2c2822 §2), and `HasEndpoints e a b` says the unordered endpoint
pair of `e` is `{a, b}`. `Connects C E f g` says `C` reaches `E` using
the two edges: one of them is the direct bridge, or there is a two-edge
path `C - f - X - g - E` or `C - g - X - f - E`.

Remainder, stated exactly: identification of `C, E` and the edges with
actual K24 quotient components and wallet candidates (n-4d5f2c2822 §3
prefilter, n-fed626f42c) is not included; this file proves only the
abstract touch lemma. Both row-314 callbacks and ChartAsk remain open.
-/

namespace CollatzConjecture.QuotientTouchLemma

/-- The unordered endpoint pair of `e` is `{a, b}`. -/
def HasEndpoints {α : Type*} (e : α × α) (a b : α) : Prop :=
  (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)

/-- Edge `e` touches vertex `a`. -/
def Touches {α : Type*} (e : α × α) (a : α) : Prop :=
  e.1 = a ∨ e.2 = a

/-- `e` is the direct bridge `{C, E}`. -/
def IsBridge {α : Type*} (C E : α) (e : α × α) : Prop :=
  HasEndpoints e C E

/-- Adding edges `f` and `g` connects `C` to `E`: one edge is the direct
bridge, or the two edges form a path `C - f - X - g - E` or
`C - g - X - f - E` for some shared endpoint `X`. -/
def Connects {α : Type*} (C E : α) (f g : α × α) : Prop :=
  IsBridge C E f ∨ IsBridge C E g ∨
    (∃ X, HasEndpoints f C X ∧ HasEndpoints g X E) ∨
    (∃ X, HasEndpoints g C X ∧ HasEndpoints f X E)

theorem touches_left {α : Type*} {e : α × α} {a b : α}
    (h : HasEndpoints e a b) : Touches e a := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

theorem touches_right {α : Type*} {e : α × α} {a b : α}
    (h : HasEndpoints e a b) : Touches e b := by
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr h2
  · exact Or.inl h1

theorem not_touches_of_hasEndpoints {α : Type*} {e : α × α} {a b c : α}
    (h : HasEndpoints e a b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Touches e c := by
  rintro (h' | h') <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hac (h1.symm.trans h')
  · exact hbc (h1.symm.trans h')
  · exact hbc (h2.symm.trans h')
  · exact hac (h2.symm.trans h')

/-- The touch lemma (n-4d5f2c2822 §2): if `f, g` connect `C ≠ E` and
neither is the direct bridge, both touch `C ∪ E`, exactly one touches
`C ∖ E` and the other `E ∖ C`, and they share an endpoint outside
`{C, E}`. -/
theorem touch_lemma {α : Type*} {C E : α} (hCE : C ≠ E) {f g : α × α}
    (hconn : Connects C E f g) (hf : ¬ IsBridge C E f)
    (hg : ¬ IsBridge C E g) :
    ∃ X : α, X ≠ C ∧ X ≠ E ∧
      (Touches f C ∨ Touches f E) ∧ (Touches g C ∨ Touches g E) ∧
      ((Touches f C ∧ ¬ Touches f E ∧ Touches g E ∧ ¬ Touches g C) ∨
        (Touches g C ∧ ¬ Touches g E ∧ Touches f E ∧ ¬ Touches f C)) ∧
      Touches f X ∧ Touches g X := by
  rcases hconn with h | h | ⟨X, hfX, hgX⟩ | ⟨X, hgX, hfX⟩
  · exact absurd h hf
  · exact absurd h hg
  · have hXC : X ≠ C := by
      intro hx
      apply hg
      show HasEndpoints g C E
      rw [← hx]
      exact hgX
    have hXE : X ≠ E := by
      intro hx
      apply hf
      show HasEndpoints f C E
      rw [← hx]
      exact hfX
    have hfE : ¬ Touches f E := not_touches_of_hasEndpoints hfX hCE hXE
    have hgC : ¬ Touches g C :=
      not_touches_of_hasEndpoints hgX hXC (fun h => hCE h.symm)
    exact ⟨X, hXC, hXE, Or.inl (touches_left hfX), Or.inr (touches_right hgX),
      Or.inl ⟨touches_left hfX, hfE, touches_right hgX, hgC⟩,
      touches_right hfX, touches_left hgX⟩
  · have hXC : X ≠ C := by
      intro hx
      apply hf
      show HasEndpoints f C E
      rw [← hx]
      exact hfX
    have hXE : X ≠ E := by
      intro hx
      apply hg
      show HasEndpoints g C E
      rw [← hx]
      exact hgX
    have hgE : ¬ Touches g E := not_touches_of_hasEndpoints hgX hCE hXE
    have hfC : ¬ Touches f C :=
      not_touches_of_hasEndpoints hfX hXC (fun h => hCE h.symm)
    exact ⟨X, hXC, hXE, Or.inr (touches_right hfX), Or.inl (touches_left hgX),
      Or.inr ⟨touches_left hgX, hgE, touches_right hfX, hfC⟩,
      touches_left hfX, touches_right hgX⟩

/-- An edge touching neither `C` nor `E` forces its partner to be the
direct bridge `{C, E}` (n-4d5f2c2822 §2, final sentence). -/
theorem bridge_of_not_touches_left {α : Type*} {C E : α} {f g : α × α}
    (hconn : Connects C E f g) (hf : ¬ Touches f C ∧ ¬ Touches f E) :
    IsBridge C E g := by
  rcases hconn with h | h | ⟨X, hfX, -⟩ | ⟨X, -, hfX⟩
  · exact absurd (touches_right h) hf.2
  · exact h
  · exact absurd (touches_left hfX) hf.1
  · exact absurd (touches_right hfX) hf.2

/-- Symmetric form: if `g` touches neither `C` nor `E`, then `f` is the
direct bridge. -/
theorem bridge_of_not_touches_right {α : Type*} {C E : α} {f g : α × α}
    (hconn : Connects C E f g) (hg : ¬ Touches g C ∧ ¬ Touches g E) :
    IsBridge C E f := by
  rcases hconn with h | h | ⟨X, -, hgX⟩ | ⟨X, hgX, -⟩
  · exact h
  · exact absurd (touches_left h) hg.1
  · exact absurd (touches_right hgX) hg.2
  · exact absurd (touches_left hgX) hg.1

end CollatzConjecture.QuotientTouchLemma
