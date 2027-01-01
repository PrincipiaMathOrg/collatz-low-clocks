import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! A finite separator for the actual requests of component minima needs at
least one binary comparison per minimum. The labels used in the proof are
supported on the specified components only. -/
namespace CollatzConjecture.SparseRequestCut
open TriplingOneFamilySparseRequests
set_option maxHeartbeats 3000000

def Supported (rep : ℕ → ℕ) (I : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x, P x → rep x ∈ I

def Controls (rays : List RequestRay) (rep : ℕ → ℕ) (I C : Finset ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → Supported rep I P →
    (∀ c ∈ C, Q P c) → ∀ m ∈ I, ∀ r ∈ rays, ∀ t, source r t = m → Q P (parent r t)

theorem vanish {rays : List RequestRay} (raw : SourceRule rays)
    {rep : ℕ → ℕ} (le : ∀ x, 0 < x → rep x ≤ x)
    {I C : Finset ℕ} (pos : ∀ m ∈ I, 1 < m) (ctrl : Controls rays rep I C)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (supp : Supported rep I P) (sat : ∀ x, P x → P (rep x))
    (ok : ∀ c ∈ C, Q P c) : ∀ m ∈ I, ¬ P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm pm
    obtain ⟨y,py,lt,e⟩ := raw P inv m (pos m hm) (ctrl P inv supp ok m hm)
    exact ih (rep y) ((le y py).trans_lt lt) (supp y (e.mp pm)) (sat y (e.mp pm))

def color {I : Finset ℕ} (rep : ℕ → ℕ) (f : ↥I → Bool) (x : ℕ) : Bool :=
  if h : rep x ∈ I then f ⟨rep x,h⟩ else false

def bits {I : Finset ℕ} (rep : ℕ → ℕ) (C : Finset ℕ) (f : ↥I → Bool) (c : ↥C) : Bool :=
  decide (color rep f c.val = color rep f (9*c.val-1))

private theorem bool_cut (a b c d : Bool) (h : decide (a=b) = decide (c=d)) :
    (a ≠ c ↔ b ≠ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem inject {rays : List RequestRay} (raw : SourceRule rays)
    {rep : ℕ → ℕ} (le : ∀ x, 0 < x → rep x ≤ x)
    (step : ∀ x, rep (shortcutStep x) = rep x)
    {I C : Finset ℕ} (pos : ∀ m ∈ I, 1 < m) (fix : ∀ m ∈ I, rep m = m)
    (ctrl : Controls rays rep I C) : Function.Injective (bits (I:=I) rep C) := by
  intro f g same
  let P := fun x => color rep f x ≠ color rep g x
  have inv : ∀ x, P x ↔ P (shortcutStep x) := by
    intro x
    simp only [P,color,step]
  have supp : Supported rep I P := by
    intro x h
    by_contra hn
    simp [P,color,hn] at h
  have sat : ∀ x, P x → P (rep x) := by
    intro x hx
    simpa only [P,color,fix _ (supp x hx)] using hx
  have ok : ∀ c ∈ C, Q P c := by
    intro c hc
    have eq := congrFun same ⟨c,hc⟩
    change decide (color rep f c = color rep f (9*c-1)) =
      decide (color rep g c = color rep g (9*c-1)) at eq
    exact bool_cut _ _ _ _ eq
  funext m
  have e := vanish raw le pos ctrl inv supp sat ok m.val m.property
  simpa [P,color,fix _ m.property,m.property] using e

theorem lower_bound {rays : List RequestRay} (raw : SourceRule rays)
    {rep : ℕ → ℕ} (le : ∀ x, 0 < x → rep x ≤ x)
    (step : ∀ x, rep (shortcutStep x) = rep x)
    {I C : Finset ℕ} (pos : ∀ m ∈ I, 1 < m) (fix : ∀ m ∈ I, rep m = m)
    (ctrl : Controls rays rep I C) : I.card ≤ C.card := by
  have h := Fintype.card_le_of_injective _ (inject raw le step pos fix ctrl)
  have e : (2:ℕ)^I.card ≤ 2^C.card := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using h
  exact le_of_not_gt fun lt => (not_lt_of_ge e) (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)

/-- A request may be measured directly or reduced to helper comparisons.
Helpers unmeasured by B must miss the selected components on both arms.
A physical comparison used at both layers costs only one bit. -/
theorem mixed {rays : List RequestRay} (raw : SourceRule rays)
    {rep : ℕ → ℕ} (le : ∀ x, 0 < x → rep x ≤ x)
    (step : ∀ x, rep (shortcutStep x) = rep x)
    {I A B : Finset ℕ} (pos : ∀ m ∈ I, 1 < m) (fix : ∀ m ∈ I, rep m = m)
    (uses : ℕ → ℕ → Prop)
    (expand : ∀ m ∈ I, ∀ r ∈ rays, ∀ t, source r t = m → parent r t ∉ A →
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → Supported rep I P →
        (∀ p, uses (parent r t) p → Q P p) → Q P (parent r t))
    (cut : ∀ m ∈ I, ∀ r ∈ rays, ∀ t, source r t = m → parent r t ∉ A →
      ∀ p, uses (parent r t) p → p ∉ B → rep p ∉ I ∧ rep (9*p-1) ∉ I) :
    I.card ≤ (A ∪ B).card := by
  refine lower_bound raw le step pos fix ?_
  intro P inv supp ok m hm r hr t ht
  by_cases ha : parent r t ∈ A
  · exact ok _ (Finset.mem_union.mpr (Or.inl ha))
  apply expand m hm r hr t ht ha P inv supp
  intro p hp
  by_cases hb : p ∈ B
  · exact ok _ (Finset.mem_union.mpr (Or.inr hb))
  obtain ⟨hl,hu⟩ := cut m hm r hr t ht ha p hp hb
  exact ⟨fun h => (hl (supp _ h)).elim,fun h => (hu (supp _ h)).elim⟩

#print axioms mixed
#print axioms lower_bound
end CollatzConjecture.SparseRequestCut
