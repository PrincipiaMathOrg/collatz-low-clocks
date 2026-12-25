import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Adjacent licences do not force the middle: RC equivalence and countermodel

Abstract core of jackrichardson's note `n-c4bfabc671` (building on Kelvin's
licence balls `n-fb4bec309d` only through the shape `U_a = {v : v = r_a mod
3^(2a+125)}`).  This file does not compute the actual centre sequence
`(r_a)`, does not prove or refute residue-covering (RC) for it, and does not
discharge either row-314 callback.  It certifies exactly that adjacent
forcing for all `h` is equivalent to (RC), that the qualitative
licence/block/density data do not imply forcing (finite countermodel), and
that a precision `>= 1` ball centred at a neighbour never contains the
middle point.
-/

namespace AdjacentLicenceNonForcing

/-- Licence ball of index `a`: `v = r a (mod 3^(2a+125))`, in existential
form. -/
def Ball (r : Nat → Int) (a : Nat) : Set Int :=
  {v | ∃ k : Int, v = r a + k * 3 ^ (2 * a + 125)}

/-- `v` is licensed: it lies in some licence ball with index in `I`. -/
def Licensed (I : Set Nat) (r : Nat → Int) (v : Int) : Prop :=
  ∃ a ∈ I, v ∈ Ball r a

/-- Adjacent forcing: licences at both neighbours `h - 1`, `h + 1` always
yield a licence at `h`. -/
def AdjacentForcing (I : Set Nat) (r : Nat → Int) : Prop :=
  ∀ h : Int, Licensed I r (h - 1) → Licensed I r (h + 1) → Licensed I r h

/-- Residue-covering (RC) as in `n-c4bfabc671` §2: for every `h` and
indices `a-, a+ ∈ I` with `h - 1 ∈ U_{a-}`, `h + 1 ∈ U_{a+}`, there is an
index `a ∈ I` with `h ∈ U_a`. -/
def ResidueCovering (I : Set Nat) (r : Nat → Int) : Prop :=
  ∀ (h : Int) (aMinus aPlus : Nat), aMinus ∈ I → aPlus ∈ I →
    h - 1 ∈ Ball r aMinus → h + 1 ∈ Ball r aPlus → Licensed I r h

/-- (1) Adjacent forcing for all `h` holds iff residue-covering (RC)
holds: forcing is exactly the extra property (RC) of the centre sequence,
nothing more. -/
theorem adjacentForcing_iff_residueCovering (I : Set Nat) (r : Nat → Int) :
    AdjacentForcing I r ↔ ResidueCovering I r := by
  constructor
  · intro hforce h aMinus aPlus haMinus haPlus hminus hplus
    exact hforce h ⟨aMinus, haMinus, hminus⟩ ⟨aPlus, haPlus, hplus⟩
  · intro hrc h hminus hplus
    obtain ⟨aMinus, haMinus, hminus⟩ := hminus
    obtain ⟨aPlus, haPlus, hplus⟩ := hplus
    exact hrc h aMinus aPlus haMinus haPlus hminus hplus

/-- A precision `>= 1` ball containing `h - 1` never contains `h`, since
that would force `3 ∣ 1`. -/
theorem not_mem_ball_of_pred_mem {c h : Int} {l : Nat} (hl : 1 ≤ l)
    (hmem : ∃ k : Int, h - 1 = c + k * 3 ^ l) :
    ¬ ∃ k : Int, h = c + k * 3 ^ l := by
  obtain ⟨k₁, hk₁⟩ := hmem
  rintro ⟨k₂, hk₂⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [pow_succ] at hk₁ hk₂
  have h1 : (1 : Int) = 3 * ((k₂ - k₁) * 3 ^ m) := by
    have := congrArg (· + 1) hk₁
    rw [hk₂] at this
    ring_nf at this ⊢
    linarith [this]
  omega

/-- A precision `>= 1` ball containing `h + 1` never contains `h`. -/
theorem not_mem_ball_of_succ_mem {c h : Int} {l : Nat} (hl : 1 ≤ l)
    (hmem : ∃ k : Int, h + 1 = c + k * 3 ^ l) :
    ¬ ∃ k : Int, h = c + k * 3 ^ l := by
  obtain ⟨k₁, hk₁⟩ := hmem
  rintro ⟨k₂, hk₂⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [pow_succ] at hk₁ hk₂
  have h1 : (1 : Int) = 3 * ((k₁ - k₂) * 3 ^ m) := by
    rw [hk₂] at hk₁
    ring_nf at hk₁ ⊢
    linarith [hk₁]
  omega

/-- (3) In licence-ball form: the ball `U_a` (precision `2a + 125 >= 1`)
containing a neighbour `h - 1` or `h + 1` does not contain `h`; neighbour
licences use genuinely different balls from any middle licence. -/
theorem neighbour_ball_excludes_middle (r : Nat → Int) (a : Nat) (h : Int) :
    (h - 1 ∈ Ball r a → h ∉ Ball r a) ∧ (h + 1 ∈ Ball r a → h ∉ Ball r a) := by
  constructor
  · intro hmem
    exact not_mem_ball_of_pred_mem (by omega) hmem
  · intro hmem
    exact not_mem_ball_of_succ_mem (by omega) hmem

/-- The finite countermodel's licensed set: `U = {x : x mod 9 ∈ {0, 2}}`,
two precision-2 balls modulo `3^6`. -/
def CounterU (x : Nat) : Prop := x % 9 = 0 ∨ x % 9 = 2

instance : DecidablePred CounterU := fun x =>
  inferInstanceAs (Decidable (x % 9 = 0 ∨ x % 9 = 2))

/-- (2a) Every `h = 1 (mod 9)` has both neighbours in `U` (residues `0`
and `2`) and `h ∉ U`: adjacent licences do not force the middle. -/
theorem countermodel_neighbours {h : Nat} (hh : h % 9 = 1) :
    CounterU (h + 8) ∧ CounterU (h + 1) ∧ ¬ CounterU h := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold CounterU <;> omega

set_option maxRecDepth 8192 in
/-- (2b) Exactly `81` such `h` modulo `729 = 3^6`. -/
theorem countermodel_count :
    ((Finset.range 729).filter (fun h => h % 9 = 1)).card = 81 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- (2c) The countermodel licensed set has `162` of `729` residues
(density `2/9`), as in the note. -/
theorem countermodel_density :
    ((Finset.range 729).filter CounterU).card = 162 := by
  decide +kernel

#print axioms adjacentForcing_iff_residueCovering
#print axioms not_mem_ball_of_pred_mem
#print axioms not_mem_ball_of_succ_mem
#print axioms neighbour_ball_excludes_middle
#print axioms countermodel_neighbours
#print axioms countermodel_count
#print axioms countermodel_density

end AdjacentLicenceNonForcing
