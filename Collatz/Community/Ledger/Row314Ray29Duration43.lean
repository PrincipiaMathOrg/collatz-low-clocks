import Collatz.Community.Ledger.CollatzRay29ClockWitness
import Collatz.Community.Ledger.Row314CompletionExponentCriterion
import Mathlib.Data.Finset.Card

namespace CollatzConjecture.Row314Ray29Duration43
open Function CollatzSequentialRay CollatzRay29ClockWitness CollatzCompletionExponent
open CoefficientForms (shortcut)
open Row314RayFirstFailureCriteria (Goals)
private def firstAt : Nat → Nat → Bool
  | 0, x => shortcut x == 1
  | h+1, x => if shortcut x = 1 then false else firstAt h (shortcut x)

private theorem clock_sound (B : Nat → Nat) (h n : Nat)
    (ok : firstAt h (state B n).2 = true) :
    (∀ j < h, ¬event B (n+j)) ∧ event B (n+h) ∧ (state B (n+h)).1 = (state B n).1 := by
  induction h generalizing n with
  | zero =>
    exact ⟨by omega, by simpa [firstAt, event] using ok, rfl⟩
  | succ h ih =>
    by_cases hit : shortcut (state B n).2 = 1
    · simp [firstAt, hit] at ok
    · have ns : state B (n+1) = ((state B n).1, shortcut (state B n).2) := by
        simp only [state, ite_eq_right hit]
      have rest : firstAt h (state B (n+1)).2 = true := by
        simpa only [firstAt, ite_eq_right hit, ns] using ok
      obtain ⟨none, yes, same⟩ := ih (n+1) rest
      have idx : n+(h+1) = n+1+h := by omega
      refine ⟨?_, idx ▸ yes, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hit
        | succ j =>
          have ix : n+(j+1) = n+1+j := by omega
          rw [ix]
          exact none j (by omega)
      · rw [idx, same, ns]

private def check (B : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | t, h :: hs => firstAt h (B t) && check B (t+1) hs

private theorem schedule_sound (B : Nat → Nat) (hs : List Nat) (n t : Nat)
    (init : state B n = (t, B t)) (ok : check B t hs = true) : Schedule B n hs := by
  induction hs generalizing n t with
  | nil => trivial
  | cons h hs ih =>
    obtain ⟨one, tail⟩ := Bool.and_eq_true_iff.mp ok
    have current : firstAt h (state B n).2 = true := by simpa only [init] using one
    obtain ⟨none, yes, same⟩ := clock_sound B h n current
    have next : state B (n+h+1) = (t+1, B (t+1)) := by
      simp only [state, ite_eq_left (show shortcut (state B (n+h)).2 = 1 from yes), same, init]
    exact ⟨none, yes, ih (n+h+1) (t+1) next tail⟩



set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-- Entries count steps strictly before the step that first reaches one. -/
def before : List Nat := beforeEach ++ [238, 168, 249]

private theorem verified : check ray29 0 before = true := by decide +kernel

theorem size_table : before.length = 46 := by decide +kernel

private theorem row_of_check (hs : List Nat) (t : Nat) (ok : check ray29 t hs = true)
    (i : Nat) (lt : i < hs.length) : firstAt hs[i] (ray29 (t+i)) = true := by
  induction hs generalizing t i with
  | nil => simp at lt
  | cons h hs ih =>
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa using one
    | succ i =>
      have inside : i < hs.length := by simpa using lt
      have result := ih (t+1) rest i inside
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result

private theorem first_sound (h x : Nat) (ok : firstAt h x = true) :
    shortcut^[h+1] x = 1 ∧ ∀ i < h, shortcut^[i+1] x ≠ 1 := by
  induction h generalizing x with
  | zero => exact ⟨by simpa [firstAt] using ok, by omega⟩
  | succ h ih =>
    by_cases eq : shortcut x = 1
    · simp [firstAt, eq] at ok
    · have tail : firstAt h (shortcut x) = true := by simpa [firstAt, eq] using ok
      obtain ⟨yes, early⟩ := ih (shortcut x) tail
      refine ⟨?_, ?_⟩
      · exact (Function.iterate_succ_apply _ _ _).trans yes
      · intro i lt
        cases i with
        | zero => simpa using eq
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact early i (by omega)

/-- The listed duration is the actual first shortcut hit, including exclusion at time zero. -/
theorem physical (i : Nat) (small : i < 46) :
    let h := before[i]'(by simpa only [size_table] using small) + 1
    shortcut^[h] (ray29 i) = 1 ∧ ∀ j < h, shortcut^[j] (ray29 i) ≠ 1 := by
  have inside : i < before.length := by simpa only [size_table] using small
  have ok := row_of_check before 0 verified i inside
  simp only [Nat.zero_add] at ok
  obtain ⟨yes, early⟩ := first_sound before[i] (ray29 i) ok
  refine ⟨yes, ?_⟩
  intro j lt
  cases j with
  | zero =>
    change 5004055690642 + 2972033482752 * i ≠ 1
    omega
  | succ j => exact early j (by omega)

/-- A gap starts at zero or an occupied bit and ends at the next occupied bit. -/
def Gap (E d : Nat) : Prop := ∃ t h : Nat, d=h+1 ∧
  (t=0 ∨ E.testBit t=true) ∧ E.testBit (t+h+1)=true ∧
  ∀ j<h, E.testBit (t+j+1)=false

private theorem gap_of_schedule {E : Nat} (model : Model ray29 E) (hs : List Nat)
    (t : Nat) (start : t=0 ∨ E.testBit t=true) (sched : Schedule ray29 t hs) :
    ∀ h ∈ hs, Gap E (h+1) := by
  induction hs generalizing t with
  | nil => simp
  | cons h hs ih =>
    obtain ⟨no, yes, tail⟩ := sched
    have last : E.testBit (t+h+1)=true := (model.2 (t+h)).mpr yes
    intro u mem
    rcases List.mem_cons.mp mem with same | later
    · subst u
      exact ⟨t,h,rfl,start,last,fun j lt => Bool.eq_false_iff.mpr
        (fun hit => no j lt ((model.2 (t+j)).mp hit))⟩
    · exact ih (t+h+1) (Or.inr last) tail u later

/-- Every finite palette containing the occupied-bit gaps has at least 43 members. -/
theorem palette_bound {E : Nat} (model : Model ray29 E) (palette : Finset Nat)
    (covers : ∀ d, Gap E d → d ∈ palette) : 43 ≤ palette.card := by
  let observed := (before.map (fun h => h+1)).toFinset
  have number : observed.card=43 := by decide +kernel
  have sched := schedule_sound ray29 before 0 0 rfl verified
  have allGaps := gap_of_schedule model before 0 (Or.inl rfl) sched
  have sub : observed ⊆ palette := by
    intro d mem
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact covers _ (allGaps h hh)
  exact number ▸ Finset.card_le_card sub

theorem no_small_palette {E : Nat} (model : Model ray29 E) (palette : Finset Nat)
    (small : palette.card ≤ 42) : ¬ (∀ d, Gap E d → d ∈ palette) := by
  intro covers
  have bound := palette_bound model palette covers
  omega

/-- A global palette supply for hypothetical finite completion exponents gives both original goals. -/
theorem goals_of_duration_cap
    (supply : ∀ E, Model ray29 E → ∃ palette : Finset Nat, palette.card ≤ 42 ∧
      ∀ d, Gap E d → d ∈ palette) : Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E, model⟩
  obtain ⟨palette, small, covers⟩ := supply E model
  exact no_small_palette model palette small covers

#print axioms physical
#print axioms palette_bound
#print axioms no_small_palette
#print axioms goals_of_duration_cap
end CollatzConjecture.Row314Ray29Duration43
