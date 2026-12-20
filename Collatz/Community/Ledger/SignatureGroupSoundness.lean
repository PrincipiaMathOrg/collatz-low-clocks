import Mathlib
import Collatz.Community.Ledger.QuotientTouchLemma

/-!
# Signature group incompatibility soundness (conditional formalization)

Group-level soundness for the K24 depth-30 signature filter of
n-fed626f42c sections 2-3 and n-18349db9af, built on the landed
two-edge quotient touch lemma
(`Collatz.Community.Ledger.QuotientTouchLemma`).

At each critical address `r` the buyer components are distinguished
vertices `C r ≠ E r` of a quotient vertex type `V`; a candidate `f`
has signature `σ f r : V × V`, its ordered pair of quotient
endpoints. A pair joins at `r` when its two quotient edges connect
`C r` to `E r` in the touch lemma's `Connects` sense (direct bridge
or third-component join). The theorems here say: incompatibility at
one critical address kills the pair at every address; if two
signature groups are incompatible at one address, every cross pair
fails to join there, and hence no cross pair joins at every critical
address. When a joining pair has no direct bridge, the landed touch
lemma supplies the shared third component, and an edge touching
neither buyer component forces its partner to be the direct bridge.

No wallet, component computation, or signature table is reconstructed
here: identification of `C, E, σ` with the actual K24 quotient
components and candidate signatures of n-18349db9af remains outside
Lean, and no depth-30 exclusion is proved. Neither row-314 callback
is discharged.
-/

namespace CollatzConjecture.SignatureGroupSoundness

open CollatzConjecture.QuotientTouchLemma

/-- A pair of candidates joins at critical address `r` when their
quotient signature edges connect `C r` to `E r`. -/
def JoinsAt {Addr V Cand : Type*} (σ : Cand → Addr → V × V)
    (C E : Addr → V) (r : Addr) (f g : Cand) : Prop :=
  Connects (C r) (E r) (σ f r) (σ g r)

/-- Signature incompatibility at `r`: the pair's quotient edges do
not connect `C r` to `E r`. -/
def IncompatibleAt {Addr V Cand : Type*} (σ : Cand → Addr → V × V)
    (C E : Addr → V) (r : Addr) (f g : Cand) : Prop :=
  ¬ JoinsAt σ C E r f g

/-- A pair joins everywhere when it joins at every critical address. -/
def PairJoinsEverywhere {Addr V Cand : Type*} (σ : Cand → Addr → V × V)
    (C E : Addr → V) (f g : Cand) : Prop :=
  ∀ r, JoinsAt σ C E r f g

/-- One incompatible address kills the pair everywhere: a pair
incompatible at some critical address does not join everywhere. -/
theorem not_pairJoinsEverywhere_of_incompatibleAt
    {Addr V Cand : Type*} {σ : Cand → Addr → V × V} {C E : Addr → V}
    {r : Addr} {f g : Cand} (h : IncompatibleAt σ C E r f g) :
    ¬ PairJoinsEverywhere σ C E f g :=
  fun hall => h (hall r)

/-- Group incompatibility at one address: every cross pair fails
to join at that address. -/
theorem cross_pair_fails_at_of_group_incompatible
    {Addr V Cand : Type*} {σ : Cand → Addr → V × V} {C E : Addr → V}
    {A B : Set Cand} {r : Addr}
    (h : ∀ a ∈ A, ∀ b ∈ B, IncompatibleAt σ C E r a b) :
    ∀ a ∈ A, ∀ b ∈ B, ¬ JoinsAt σ C E r a b :=
  fun a ha b hb => h a ha b hb

/-- Group incompatibility at one address: every cross pair fails
to join at every critical address (fails to reach depth everywhere). -/
theorem cross_pair_fails_everywhere_of_group_incompatible
    {Addr V Cand : Type*} {σ : Cand → Addr → V × V} {C E : Addr → V}
    {A B : Set Cand} {r : Addr}
    (h : ∀ a ∈ A, ∀ b ∈ B, IncompatibleAt σ C E r a b) :
    ∀ a ∈ A, ∀ b ∈ B, ¬ PairJoinsEverywhere σ C E a b :=
  fun a ha b hb =>
    not_pairJoinsEverywhere_of_incompatibleAt (h a ha b hb)

/-- A joining pair with no direct bridge joins through a shared
third component (landed touch lemma, signature form). -/
theorem exists_shared_third_of_joinsAt
    {Addr V Cand : Type*} {σ : Cand → Addr → V × V} {C E : Addr → V}
    {r : Addr} (hCE : C r ≠ E r) {f g : Cand}
    (h : JoinsAt σ C E r f g)
    (hf : ¬ IsBridge (C r) (E r) (σ f r))
    (hg : ¬ IsBridge (C r) (E r) (σ g r)) :
    ∃ X : V, X ≠ C r ∧ X ≠ E r ∧
      Touches (σ f r) X ∧ Touches (σ g r) X := by
  obtain ⟨X, hXC, hXE, -, -, -, hfX, hgX⟩ := touch_lemma hCE h hf hg
  exact ⟨X, hXC, hXE, hfX, hgX⟩

/-- An edge touching neither buyer component forces its partner to
be the direct bridge (landed touch lemma, signature form). -/
theorem bridge_partner_of_not_touches
    {Addr V Cand : Type*} {σ : Cand → Addr → V × V} {C E : Addr → V}
    {r : Addr} {f g : Cand} (h : JoinsAt σ C E r f g)
    (hf : ¬ Touches (σ f r) (C r) ∧ ¬ Touches (σ f r) (E r)) :
    IsBridge (C r) (E r) (σ g r) :=
  bridge_of_not_touches_left h hf

/-- Signature groups: if every member of `A` has signature `σA` and
every member of `B` has signature `σB` at `r`, and those group
signatures are incompatible at `r`, then every cross pair fails to
join at `r`. -/
theorem cross_pair_fails_at_of_signature_groups
    {Addr V Cand : Type*} {σ : Cand → Addr → V × V} {C E : Addr → V}
    {A B : Set Cand} {σA σB : Addr → V × V} {r : Addr}
    (hA : ∀ a ∈ A, σ a r = σA r) (hB : ∀ b ∈ B, σ b r = σB r)
    (hinc : ¬ Connects (C r) (E r) (σA r) (σB r)) :
    ∀ a ∈ A, ∀ b ∈ B, ¬ JoinsAt σ C E r a b := by
  intro a ha b hb hab
  have hab' : Connects (C r) (E r) (σ a r) (σ b r) := hab
  rw [hA a ha, hB b hb] at hab'
  exact hinc hab'

/-- Signature groups, everywhere form: if the group signatures are
incompatible at some critical address, every cross pair fails to
join at every critical address. -/
theorem cross_pair_fails_everywhere_of_signature_groups
    {Addr V Cand : Type*} {σ : Cand → Addr → V × V} {C E : Addr → V}
    {A B : Set Cand} {σA σB : Addr → V × V}
    (hA : ∀ a ∈ A, ∀ r, σ a r = σA r) (hB : ∀ b ∈ B, ∀ r, σ b r = σB r)
    (hinc : ∃ r, ¬ Connects (C r) (E r) (σA r) (σB r)) :
    ∀ a ∈ A, ∀ b ∈ B, ¬ PairJoinsEverywhere σ C E a b := by
  obtain ⟨r, hr⟩ := hinc
  intro a ha b hb hall
  have hab' : Connects (C r) (E r) (σ a r) (σ b r) := hall r
  rw [hA a ha r, hB b hb r] at hab'
  exact hr hab'

end CollatzConjecture.SignatureGroupSoundness
