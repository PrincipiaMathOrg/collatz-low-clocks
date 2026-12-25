import Collatz.Community.Ledger.B09TritTransport

namespace CollatzConjecture.B09TritFiftySeven
open AdjacentSmoothTransport B09BottomDescent B09TritTransport
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-! Remove the binary condition on the comparison [x]=[9x+1].
The common image is u=(x+2)/3, with 2048*u<H. -/
theorem left (t : ℕ) (paid : Paid P (b9 (57+243*t))) :
    P (w (57+243*t)-1) ↔ P (u (57+243*t)) := by
  have a := switch inv paid t 8981812 22 2 126451 12 3414133 15
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := switch inv paid t 2841931 14 6 126451 12 3414170 15
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := switch inv paid t 631540 15 4 126454 12 3414170 15
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have d := switch inv paid t 842059 17 3 126454 12 126452 12
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have e := switch inv paid t 8981938 22 2 126452 12 4684 9
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  rw [show w (57+243*t)-1=3414133+3^15*t by unfold w;omega,
      show u (57+243*t)=4684+3^9*t by unfold u;omega]
  exact a.symm.trans (b.trans (c.symm.trans (d.trans e)))

theorem right (t : ℕ) (paid : Paid P (b9 (57+243*t))) :
    P (w (57+243*t)) ↔ P (u (57+243*t)) := by
  have a := switch inv paid t 35083 14 2 4684 9 14050 10
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := switch inv paid t 15156811 18 5 14050 10 3414134 15
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  rw [show w (57+243*t)=3414134+3^15*t by unfold w;omega,
      show u (57+243*t)=4684+3^9*t by unfold u;omega]
  exact (a.trans b).symm

theorem both {j : ℕ} (r : j%243=57) (paid : Paid P (b9 j)) :
    (P (w j-1) ↔ P 1) ∧ (P (w j) ↔ P 1) := by
  have e := B09BottomDescent.interval inv paid (by unfold u;omega : 0<u j) (center j).2.2.2
  obtain ⟨t,rfl⟩ : ∃ t, j=57+243*t := ⟨j/243,by omega⟩
  exact ⟨(left inv t paid).trans e,(right inv t paid).trans e⟩

theorem full {j : ℕ} (r : j%243=57) (paid : Paid P (b9 j)) : Q P (b9 j) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=57+243*t := ⟨j/243,by omega⟩
  exact (atW inv _).mpr ((left inv t paid).trans (right inv t paid).symm)

#print axioms left
#print axioms right
#print axioms both
#print axioms full
end CollatzConjecture.B09TritFiftySeven
