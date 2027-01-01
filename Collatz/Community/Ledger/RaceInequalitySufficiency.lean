import Mathlib.Tactic.Ring

/-!
Race inequality sufficiency (lean-f24ab7f62363), from n-08bdba628b.

Abstract conditional layer.  For even `h`, `B = 82 + 288h`; a Shield
donor is `C ≡ 424 (mod 576)` with key `K C = target B`.  Let
`radius h = max (|A(B)-4|, |A(9B-1)-4|)` (doubled-alpha box radius) and
`Mtar r` = maximal minimal donor over box keys of radius `r`.  The
finite-box completeness input is the explicit hypothesis
`box_complete`: some donor with the target key exists at
`C ≤ Mtar (radius h)`.  Then the race inequality
`Mtar (radius h) < B` implies a donor below `B`, for every large even
`h` satisfying it.  Unproved inputs (box completeness for all radii,
the race inequality itself / pointwise alpha control, reaching-1 so
alpha is defined) are explicit hypotheses, not proved here.
-/

namespace RaceInequalitySufficiency

def B (h : Nat) : Nat := 82 + 288 * h

def IsDonor {Key : Type*} (K : Nat → Key) (target : Nat → Key)
    (h C : Nat) : Prop :=
  C % 576 = 424 ∧ K C = target (B h)

/-- Race sufficiency: box completeness plus `Mtar (radius h) < B h`
gives a Shield donor below `B h`. -/
theorem donor_below_of_race {Key : Type*} (K : Nat → Key)
    (target : Nat → Key) (radius Mtar : Nat → Nat) (h : Nat)
    (box_complete : ∃ C, IsDonor K target h C ∧ C ≤ Mtar (radius h))
    (race : Mtar (radius h) < B h) :
    ∃ C, IsDonor K target h C ∧ C < B h := by
  obtain ⟨C, hdonor, hC⟩ := box_complete
  exact ⟨C, hdonor, lt_of_le_of_lt hC race⟩

/-- All large even `h`: if box completeness and the race inequality
hold for every even `h ≥ H0`, every such `h` has a donor below `B h`. -/
theorem donor_below_all_large_even {Key : Type*} (K : Nat → Key)
    (target : Nat → Key) (radius Mtar : Nat → Nat) (H0 : Nat)
    (box_complete : ∀ h, H0 ≤ h → h % 2 = 0 →
      ∃ C, IsDonor K target h C ∧ C ≤ Mtar (radius h))
    (race : ∀ h, H0 ≤ h → h % 2 = 0 → Mtar (radius h) < B h) :
    ∀ h, H0 ≤ h → h % 2 = 0 →
      ∃ C, IsDonor K target h C ∧ C < B h :=
  fun h hh heven =>
    donor_below_of_race K target radius Mtar h
      (box_complete h hh heven) (race h hh heven)

/-- Contrapositive / alpha-escape form: if no donor below `B h` exists
(and box completeness holds), the race is lost at `h`:
`B h ≤ Mtar (radius h)`. -/
theorem race_lost_of_no_donor {Key : Type*} (K : Nat → Key)
    (target : Nat → Key) (radius Mtar : Nat → Nat) (h : Nat)
    (box_complete : ∃ C, IsDonor K target h C ∧ C ≤ Mtar (radius h))
    (no_donor : ¬ ∃ C, IsDonor K target h C ∧ C < B h) :
    B h ≤ Mtar (radius h) := by
  by_contra hlt
  push_neg at hlt
  exact no_donor (donor_below_of_race K target radius Mtar h
    box_complete hlt)

/-- Finite-box corollary form: with `Mtar` monotone, a verified box
bound `Mtar r0 ≤ bound`, radius `radius h ≤ r0`, and `bound < B h`,
a donor below `B h` exists.  (E.g. the table values `r0 = 12`,
`bound = 67311208` from n-08bdba628b would be supplied as the explicit
hypothesis `hbox`.) -/
theorem donor_below_of_finite_box {Key : Type*} (K : Nat → Key)
    (target : Nat → Key) (radius Mtar : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → Mtar a ≤ Mtar b)
    (h r0 bound : Nat)
    (box_complete : ∃ C, IsDonor K target h C ∧ C ≤ Mtar (radius h))
    (hradius : radius h ≤ r0)
    (hbox : Mtar r0 ≤ bound)
    (hB : bound < B h) :
    ∃ C, IsDonor K target h C ∧ C < B h :=
  donor_below_of_race K target radius Mtar h box_complete
    (lt_of_le_of_lt (le_trans (hmono _ _ hradius) hbox) hB)

/-- `B h` exceeds the box-12 threshold `67311208` once `h > 233719`,
matching the finite-box corollary range in n-08bdba628b. -/
theorem B_gt_box12 (h : Nat) (hh : 233719 < h) : 67311208 < B h := by
  unfold B; omega

#print axioms donor_below_all_large_even
#print axioms race_lost_of_no_donor
#print axioms donor_below_of_finite_box

end RaceInequalitySufficiency
