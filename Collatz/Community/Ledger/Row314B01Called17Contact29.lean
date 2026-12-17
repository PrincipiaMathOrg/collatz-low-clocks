import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314B01Called17Contact29

open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Ticket cheap line)
open ThreeLowPairRank (Q)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

/-- Each accepted step has even stride, so all parameters follow the same branch. -/
private def run : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, s => some (a,s)
  | h+1, a, s =>
    if s % 2 = 0 then
      if a % 2 = 0 then run h (a / 2) (s / 2)
      else run h ((3*a+1) / 2) (3*(s / 2))
    else none

private theorem sound (h a s b e : ℕ) (ok : run h a s = some (b,e)) (n : ℕ) :
    shortcutStep^[h] (a+s*n) = b+e*n := by
  induction h generalizing a s with
  | zero =>
    simp [run] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  | succ h ih =>
    simp only [run] at ok
    split at ok
    · rename_i hs
      have stride : 2^1*(s/2)=s := by omega
      have one := shortcutIterate_add_pow 1 a ((s/2)*n)
      simp only [Function.iterate_one, ←Nat.mul_assoc, stride] at one
      rw [Function.iterate_succ_apply,one]
      split at ok
      · rename_i ha
        have evenA : Even a := Nat.even_iff.mpr ha
        simpa only [shortcutStep,shortcutSlope,ite_eq_left evenA,one_mul] using
          ih (a/2) (s/2) ok
      · rename_i ha
        have oddA : ¬Even a := fun h => ha (Nat.even_iff.mp h)
        simpa only [shortcutStep,shortcutSlope,ite_eq_right oddA,mul_one] using
          ih ((3*a+1)/2) (3*(s/2)) ok
    · contradiction

abbrev buyer (j : ℕ) := 127132253902162+507227047723008*j
abbrev firstDonor (j : ℕ) := 10652598036183380693554+42501298345826806923264*j
abbrev secondDonor (j : ℕ) := 71905036744238700466738+286883763834330946732032*j
abbrev r (j : ℕ) := 154814715416882+617673396283947*j
abbrev phase (v : ℕ) := 1+8388608*v

private theorem firstDonor_floor (j : ℕ) : Ticket (firstDonor j) := by
  refine ⟨by dsimp [firstDonor]; omega, by unfold Row314OwnThreeFourFive.Raised; dsimp [firstDonor]; omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772, .b41472_12772Path,
    Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change firstDonor j % 1207959552 = 1579979314 % 1207959552
  dsimp [firstDonor]; omega

private theorem secondDonor_floor (j : ℕ) : Ticket (secondDonor j) := by
  refine ⟨by dsimp [secondDonor]; omega, by unfold Row314OwnThreeFourFive.Raised; dsimp [secondDonor]; omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772, .b41472_12772Path,
    Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change secondDonor j % 1207959552 = 1579979314 % 1207959552
  dsimp [secondDonor]; omega

private theorem buyer_lower (j : ℕ) :
    shortcutStep^[33] (buyer j) = 243*r j+398 := by
  rw [sound 33 127132253902162 507227047723008 37619975846302724 150094635296999121 (by decide +kernel) j]
  dsimp [r]; omega

private theorem buyer_upper (j : ℕ) :
    shortcutStep^[33] (9*buyer j-1) = 9*r j-17 := by
  rw [show 9*buyer j-1 = 1144190285119457+4565043429507072*j by dsimp [buyer]; omega]
  rw [sound 33 1144190285119457 4565043429507072 1393332438751921 5559060566555523 (by decide +kernel) j]
  dsimp [r]; omega

private theorem firstDonor_lower (j : ℕ) :
    shortcutStep^[72] (firstDonor j) = r j := by
  exact sound 72 10652598036183380693554 42501298345826806923264 154814715416882 617673396283947 (by decide +kernel) j

private theorem firstDonor_upper (j : ℕ) :
    shortcutStep^[72] (9*firstDonor j-1) = 9*r j-17 := by
  rw [show 9*firstDonor j-1 = 95873382325650426241985+382511685112441262309376*j by dsimp [firstDonor]; omega]
  rw [sound 72 95873382325650426241985 382511685112441262309376 1393332438751921 5559060566555523 (by decide +kernel) j]
  dsimp [r]; omega

private theorem secondDonor_lower (j : ℕ) :
    shortcutStep^[70] (secondDonor j) = r j := by
  exact sound 70 71905036744238700466738 286883763834330946732032 154814715416882 617673396283947 (by decide +kernel) j

private theorem secondDonor_upper (j : ℕ) :
    shortcutStep^[70] (9*secondDonor j-1) = 243*r j-7 := by
  rw [show 9*secondDonor j-1 = 647145330698148304200641+2581953874508978520588288*j by dsimp [secondDonor]; omega]
  rw [sound 70 647145330698148304200641 2581953874508978520588288 37619975846302319 150094635296999121 (by decide +kernel) j]
  dsimp [r]; omega

/-- The first common clock, on the entire 23-bit subprogression. -/
theorem contact (v : ℕ) :
    shortcutStep^[23] (243*r (phase v)+398) = shortcutStep^[23] (243*r (phase v)-7) := by
  let b := 243*(154814715416882+617673396283947)
  let step := 243*617673396283947*8388608
  have left := sound 23 (b+398) step 146817632163908 984770902183611232881 (by decide +kernel) v
  have right := sound 23 (b-7) step 146817632163908 984770902183611232881 (by decide +kernel) v
  rw [show 243*r (phase v)+398 = (b+398)+step*v by dsimp [b,step,r,phase]; omega,
      show 243*r (phase v)-7 = (b-7)+step*v by dsimp [b,step,r,phase]; omega]
  exact left.trans right.symm

/-- Each registered ticket is available from the same original buyer's Below. -/
theorem tickets {P : ℕ → Prop} (j : ℕ) (below : Below old P (buyer j))
    (budget : L*buyer j ≤ old (buyer j)) : Q P (firstDonor j) ∧ Q P (secondDonor j) := by
  constructor
  · exact cheap below (firstDonor_floor j) (by dsimp [firstDonor,buyer]; omega) budget
  · exact cheap below (secondDonor_floor j) (by dsimp [secondDonor,buyer]; omega) budget

/-- On this complete binary subprogression the two Floor purchases connect the original ports. -/
theorem paid {P : ℕ → Prop} (inv : Inv P) (v : ℕ) (below : Below old P (buyer (phase v)))
    (budget : L*buyer (phase v) ≤ old (buyer (phase v))) : Q P (buyer (phase v)) := by
  let j := phase v
  obtain ⟨d,e⟩ := tickets j below budget
  have l := line inv 33 (buyer j)
  have u := line inv 33 (9*buyer j-1)
  have dl := line inv 72 (firstDonor j)
  have du := line inv 72 (9*firstDonor j-1)
  have el := line inv 70 (secondDonor j)
  have eu := line inv 70 (9*secondDonor j-1)
  rw [buyer_lower] at l
  rw [buyer_upper] at u
  rw [firstDonor_lower] at dl
  rw [firstDonor_upper] at du
  rw [secondDonor_lower] at el
  rw [secondDonor_upper] at eu
  have moved : P (shortcutStep^[23] (243*r j+398)) ↔ P (shortcutStep^[23] (243*r j-7)) :=
    Iff.of_eq (congrArg P (contact v))
  have merge := (line inv 23 (243*r j+398)).trans (moved.trans (line inv 23 (243*r j-7)).symm)
  exact l.trans (merge.trans (eu.symm.trans (e.symm.trans
    (el.trans (dl.symm.trans (d.trans (du.trans u.symm)))))))

end CollatzConjecture.Row314B01Called17Contact29
