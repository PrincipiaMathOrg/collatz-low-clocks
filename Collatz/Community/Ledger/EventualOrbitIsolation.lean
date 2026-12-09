import Collatz.Community.Ledger.TriplingLongEvenReset

/-! # Theorem K: eventual-orbit isolation of the upper arm

`Meets f x y` says the `f`-orbits of `x` and `y` meet (`f^[i] x = f^[j] y`); it is an
equivalence relation. Add any extra edge relation `E` (the certificate edges). If no
endpoint of an `E`-edge meets the orbit of `U`, then a chain of orbit meetings and
`E`-edges joins `b` to `U` exactly when the orbits of `b` and `U` already meet.

Specialized to the tripling induction: `E_b` has the helper pairs `(c, 9c-1)` with
`0 < c`, `c % 9 = 1`, `W c < W b`, and the interval edges `(n, 1)` with `0 < n`,
`64 n < W b`, in both orientations. Each such edge is sound under
`TriplingAgreementBelowWith W P b` (`tripEdge_sound`), and so is every chain
(`label_of_chain`). So if the class of `U = 9b - 1` contains no edge endpoint, no
certificate built from smaller helpers, interval edges, backward sources and
cofactor-dependent clocks can join `b` to `9b - 1` unless their orbits already meet. -/

namespace CollatzConjecture.EventualOrbitIsolation
open Function Relation

/-- The eventual-orbit relation of a map. -/
def Meets {α : Type*} (f : α → α) (x y : α) : Prop := ∃ i j : ℕ, f^[i] x = f^[j] y

theorem meets_refl {α : Type*} (f : α → α) (x : α) : Meets f x x := ⟨0, 0, rfl⟩

theorem meets_symm {α : Type*} {f : α → α} {x y : α} (h : Meets f x y) : Meets f y x := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨j, i, e.symm⟩

theorem meets_trans {α : Type*} {f : α → α} {x y z : α}
    (h₁ : Meets f x y) (h₂ : Meets f y z) : Meets f x z := by
  obtain ⟨i, j, e₁⟩ := h₁
  obtain ⟨k, l, e₂⟩ := h₂
  refine ⟨k + i, j + l, ?_⟩
  calc f^[k + i] x = f^[k] (f^[i] x) := iterate_add_apply _ _ _ _
    _ = f^[k] (f^[j] y) := by rw [e₁]
    _ = f^[j] (f^[k] y) := by rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
    _ = f^[j] (f^[l] z) := by rw [e₂]
    _ = f^[j + l] z := (iterate_add_apply _ _ _ _).symm

/-- The abstract isolation lemma (Theorem K). -/
theorem chain_iff {α : Type*} (f : α → α) (E : α → α → Prop) (U b : α)
    (iso : ∀ x y, E x y → ¬ Meets f x U ∧ ¬ Meets f y U) :
    ReflTransGen (fun x y => Meets f x y ∨ E x y) b U ↔ Meets f b U := by
  constructor
  · intro h
    have key : ∀ x, ReflTransGen (fun x y => Meets f x y ∨ E x y) b x →
        (Meets f b U ↔ Meets f x U) := by
      intro x hx
      induction hx with
      | refl => exact Iff.rfl
      | tail _ hyz ih =>
        rcases hyz with hm | he
        · exact ih.trans ⟨fun h => meets_trans (meets_symm hm) h, fun h => meets_trans hm h⟩
        · have hn := iso _ _ he
          exact ih.trans ⟨fun h => absurd h hn.1, fun h => absurd h hn.2⟩
    exact (key U h).mpr (meets_refl f U)
  · intro h
    exact ReflTransGen.single (Or.inl h)

/-- Any orbit-invariant label respecting the extra edges is constant along chains. -/
theorem label_of_chain {α : Type*} {f : α → α} {E : α → α → Prop} {P : α → Prop}
    (hp : ∀ x, P x ↔ P (f x)) (hE : ∀ x y, E x y → (P x ↔ P y)) {a b : α}
    (h : ReflTransGen (fun x y => Meets f x y ∨ E x y) a b) : P a ↔ P b := by
  have it : ∀ (n : ℕ) (x : α), P x ↔ P (f^[n] x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [iterate_succ_apply]; exact (hp x).trans (ih _)
  induction h with
  | refl => exact Iff.rfl
  | tail _ hyz ih =>
    rcases hyz with ⟨i, j, e⟩ | he
    · exact ih.trans ((it i _).trans (by rw [e]; exact (it j _).symm))
    · exact ih.trans (hE _ _ he)

/-- The certificate edges available at base `b` of the tripling induction. -/
def tripEdge (W : ℕ → ℕ) (b x y : ℕ) : Prop :=
  (∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W b ∧ ((x = c ∧ y = 9*c-1) ∨ (x = 9*c-1 ∧ y = c))) ∨
  (∃ n, 0 < n ∧ 64*n < W b ∧ ((x = n ∧ y = 1) ∨ (x = 1 ∧ y = n)))

/-- Every certificate edge is sound under the ranked induction hypothesis. -/
theorem tripEdge_sound {P : ℕ → Prop} {W : ℕ → ℕ} {b : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (below : TriplingAgreementBelowWith W P b) :
    ∀ x y, tripEdge W b x y → (P x ↔ P y) := by
  rintro x y (⟨c, hc, h9, hlt, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨n, hn, hsmall, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
  · exact below _ hc h9 hlt
  · exact (below _ hc h9 hlt).symm
  · exact TriplingInitialInterval38.initial_interval hp hw below hn (by omega)
  · exact (TriplingInitialInterval38.initial_interval hp hw below hn (by omega)).symm

/-- Theorem K for the tripling induction: under isolation of the class of `9b - 1`,
certificate chains join `b` to `9b - 1` exactly when the two orbits meet. -/
theorem tripling_isolation (W : ℕ → ℕ) (b : ℕ)
    (iso : ∀ x y, tripEdge W b x y →
      ¬ Meets shortcutStep x (9*b-1) ∧ ¬ Meets shortcutStep y (9*b-1)) :
    ReflTransGen (fun x y => Meets shortcutStep x y ∨ tripEdge W b x y) b (9*b-1) ↔
      Meets shortcutStep b (9*b-1) :=
  chain_iff shortcutStep (tripEdge W b) (9*b-1) b iso

/-- Soundness of certificate chains: a chain from `b` to `9b - 1` gives the
induction step at `b`. -/
theorem step_of_chain {P : ℕ → Prop} {W : ℕ → ℕ} {b : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (below : TriplingAgreementBelowWith W P b)
    (h : ReflTransGen (fun x y => Meets shortcutStep x y ∨ tripEdge W b x y) b (9*b-1)) :
    P b ↔ P (9*b-1) :=
  label_of_chain hp (tripEdge_sound hp hw below) h

end CollatzConjecture.EventualOrbitIsolation

#print axioms CollatzConjecture.EventualOrbitIsolation.chain_iff
#print axioms CollatzConjecture.EventualOrbitIsolation.tripling_isolation
#print axioms CollatzConjecture.EventualOrbitIsolation.step_of_chain
