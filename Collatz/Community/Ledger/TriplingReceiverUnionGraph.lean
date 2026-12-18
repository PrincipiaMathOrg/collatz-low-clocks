import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# The receiver union at a parent is connectivity in one graph

For a rank `V`, a parent `B` and an admissible helper set `A`, `Uniform V B A`
says that every shortcut-invariant predicate agreeing on all admissible helpers
below `B` satisfies the comparison at `B`. `uniform_iff_connected`: this holds
exactly when `B` and `9 B - 1` are connected in the graph whose edges are the
shortcut steps and the admissible helper comparisons. With no helpers this is a
meeting of the two orbits (`stepOnly_iff_meet`); a mandatory helper pool forces
the two arms to have disjoint orbits (`mandatory_no_meet`) and one arm not to
reach 1 (`mandatory_counterexample`). No comparison is proved here.
-/
namespace CollatzConjecture.TriplingReceiverUnionGraph
open Function Relation

def Edge (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) (x y : ℕ) : Prop :=
  y = shortcutStep x ∨ (A x ∧ 0 < x ∧ x % 9 = 1 ∧ V x < V B ∧ y = 9 * x - 1)

def BelowOn (V : ℕ → ℕ) (P : ℕ → Prop) (B : ℕ) (A : ℕ → Prop) : Prop :=
  ∀ c, A c → 0 < c → c % 9 = 1 → V c < V B → (P c ↔ P (9 * c - 1))

def Uniform (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → BelowOn V P B A →
    (P B ↔ P (9 * B - 1))

/-- `F` is mandatory at `B` when no certificate avoiding every helper in `F`
proves the comparison. -/
def Mandatory (V : ℕ → ℕ) (B : ℕ) (F : ℕ → Prop) : Prop :=
  ¬ Uniform V B (fun c => ¬ F c)

theorem label_of_eqvGen {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : BelowOn V P B A) {x y : ℕ}
    (h : EqvGen (Edge V B A) x y) : P x ↔ P y := by
  induction h with
  | rel x y e =>
    rcases e with e | ⟨a, pc, m, lt, e⟩
    · rw [e]; exact hp x
    · rw [e]; exact hb x a pc m lt
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem uniform_iff_connected (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) :
    Uniform V B A ↔ EqvGen (Edge V B A) B (9 * B - 1) := by
  constructor
  · intro h
    refine (h (fun n => EqvGen (Edge V B A) B n) ?_ ?_).mp (EqvGen.refl B)
    · intro n
      have e : EqvGen (Edge V B A) n (shortcutStep n) := EqvGen.rel _ _ (Or.inl rfl)
      exact ⟨fun g => EqvGen.trans _ _ _ g e, fun g => EqvGen.trans _ _ _ g (EqvGen.symm _ _ e)⟩
    · intro c a pc m lt
      have e : EqvGen (Edge V B A) c (9 * c - 1) :=
        EqvGen.rel _ _ (Or.inr ⟨a, pc, m, lt, rfl⟩)
      exact ⟨fun g => EqvGen.trans _ _ _ g e, fun g => EqvGen.trans _ _ _ g (EqvGen.symm _ _ e)⟩
  · intro h P hp hb
    exact label_of_eqvGen hp hb h

theorem eqvGen_iterate {α : Type} (f : α → α) (i : ℕ) (x : α) :
    EqvGen (fun x y => y = f x) x (f^[i] x) := by
  induction i generalizing x with
  | zero => exact EqvGen.refl x
  | succ i ih =>
    rw [iterate_succ_apply]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ rfl) (ih (f x))

theorem eqvGen_iff_meet {α : Type} (f : α → α) (a b : α) :
    EqvGen (fun x y => y = f x) a b ↔ ∃ i j, f^[i] a = f^[j] b := by
  constructor
  · intro h
    induction h with
    | rel x y e => exact ⟨1, 0, e.symm⟩
    | refl x => exact ⟨0, 0, rfl⟩
    | symm x y _ ih =>
      obtain ⟨i, j, h⟩ := ih
      exact ⟨j, i, h.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨i, j, h1⟩ := ih1
      obtain ⟨k, l, h2⟩ := ih2
      refine ⟨k + i, j + l, ?_⟩
      rw [iterate_add_apply f k i x, h1, ← iterate_add_apply f k j y, Nat.add_comm k j,
        iterate_add_apply f j k y, h2, ← iterate_add_apply f j l z]
  · rintro ⟨i, j, h⟩
    have h1 := eqvGen_iterate f i a
    have h2 := eqvGen_iterate f j b
    rw [h] at h1
    exact EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ h2)

theorem edge_false (V : ℕ → ℕ) (B : ℕ) :
    Edge V B (fun _ => False) = fun x y => y = shortcutStep x := by
  funext x y
  apply propext
  constructor
  · rintro (e | ⟨a, -⟩)
    · exact e
    · exact a.elim
  · intro e
    exact Or.inl e

theorem stepOnly_iff_meet (V : ℕ → ℕ) (B : ℕ) :
    Uniform V B (fun _ => False) ↔
      ∃ i j, shortcutStep^[i] B = shortcutStep^[j] (9 * B - 1) := by
  rw [uniform_iff_connected, edge_false]
  exact eqvGen_iff_meet shortcutStep B (9 * B - 1)

theorem uniform_of_meet (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop)
    (h : ∃ i j, shortcutStep^[i] B = shortcutStep^[j] (9 * B - 1)) : Uniform V B A := by
  intro P hp _
  exact (stepOnly_iff_meet V B).mpr h P hp (fun c a => a.elim)

theorem mandatory_no_meet {V : ℕ → ℕ} {B : ℕ} {F : ℕ → Prop} (h : Mandatory V B F) :
    ¬ ∃ i j, shortcutStep^[i] B = shortcutStep^[j] (9 * B - 1) :=
  fun hm => h (uniform_of_meet V B _ hm)

theorem mandatory_counterexample {V : ℕ → ℕ} {B : ℕ} {F : ℕ → Prop}
    (h : Mandatory V B F) : ¬ ReachesOne B ∨ ¬ ReachesOne (9 * B - 1) := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut B).mp hc.1
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut (9 * B - 1)).mp hc.2
  exact mandatory_no_meet h ⟨i, j, hi.trans hj.symm⟩

theorem step_iff_connected (V : ℕ → ℕ) (B : ℕ) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → (P B ↔ P (9 * B - 1))) ↔
      EqvGen (Edge V B (fun _ => True)) B (9 * B - 1) := by
  rw [← uniform_iff_connected]
  constructor
  · intro h P hp hb
    refine h P hp ?_
    intro c pc m lt
    exact hb c trivial pc m lt
  · intro h P hp below
    refine h P hp ?_
    intro c _ pc m lt
    exact below c pc m lt

end CollatzConjecture.TriplingReceiverUnionGraph
