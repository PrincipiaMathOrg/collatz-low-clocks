/-
Bad-descent equivalence and transfer induction.

Source: tcejvan19, findings n-aafbffb7d1 ("Descent+density cannot close
residual: minimal bad obstruction"), delegated as lean-92ab87871be7.

Abstract core only: `Bad` and `P` are arbitrary predicates on natural
numbers.  No concrete residual family, density statement, or Close /
Purchased definition is asserted here; those remain explicit inputs for
any application.
-/

namespace BadDescentEquivalence

/-- Strict bad-to-bad descent at every bad index. -/
def Descent (Bad : Nat → Prop) : Prop :=
  ∀ h, Bad h → ∃ h', h' < h ∧ Bad h'

/--
Bad-to-bad strict descent is equivalent to there being no bad index at
all.  In particular descent alone is pointwise closure, not a weaker
density-style statement: a minimal bad index would have nowhere to
descend to.
-/
theorem descent_iff_empty (Bad : Nat → Prop) :
    Descent Bad ↔ ∀ h, ¬ Bad h := by
  constructor
  · intro hdes h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro hbad
      obtain ⟨h', hlt, hbad'⟩ := hdes h hbad
      exact ih h' hlt hbad'
  · intro hempty h hbad
    exact absurd hbad (hempty h)

/-- Transfer (strong) induction on natural-number indices. -/
theorem transfer_induction (P : Nat → Prop)
    (step : ∀ h, (∀ h', h' < h → P h') → P h) :
    ∀ h, P h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih => exact step h ih

/--
Transfer form combining the two: if `P` holds at every non-bad index,
and at a bad index `P` follows from `P` at all smaller indices, then
`P` holds everywhere.  No descent hypothesis is needed for this form;
the smaller-index hypothesis is what does the work.
-/
theorem transfer_of_nonbad (Bad P : Nat → Prop)
    (hnonbad : ∀ h, ¬ Bad h → P h)
    (hbad : ∀ h, Bad h → (∀ h', h' < h → P h') → P h) :
    ∀ h, P h := by
  apply transfer_induction
  intro h ih
  by_cases hb : Bad h
  · exact hbad h hb ih
  · exact hnonbad h hb

/--
If bad-to-bad descent holds, then `P` at non-bad indices already gives
`P` everywhere, because descent forces the bad set to be empty.  This
is the sense in which an h-descent with transfer is already closure:
there is no residual bad index left for a density argument to remove.
-/
theorem all_of_descent_of_nonbad (Bad P : Nat → Prop)
    (hdes : Descent Bad)
    (hnonbad : ∀ h, ¬ Bad h → P h) :
    ∀ h, P h :=
  fun h => hnonbad h ((descent_iff_empty Bad).mp hdes h)

/-- A singleton bad set admits no bad-to-bad descent. -/
theorem not_descent_singleton (a : Nat) :
    ¬ Descent (fun h => h = a) := by
  intro hdes
  have hempty := (descent_iff_empty _).mp hdes a
  exact hempty rfl

/--
Descent at a bad index forces a bad index below every bound reached by
iterating it; equivalently, the least bad index (if one exists) is a
counterexample to descent.  Stated contrapositively: if some index is
bad, descent fails.
-/
theorem not_descent_of_bad (Bad : Nat → Prop) {h : Nat} (hbad : Bad h) :
    ¬ Descent Bad := by
  intro hdes
  exact (descent_iff_empty Bad).mp hdes h hbad

end BadDescentEquivalence
