import Collatz.Community.Ledger.B09TritTransport

namespace CollatzConjecture.B09TritNine
open AdjacentSmoothTransport B09BottomDescent B09TritTransport
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-! A narrow chain through [W+15] and another across two pairs
of small translates. The parameter has no binary condition. -/
theorem past224 {j : ℕ} (r : j%729=224) (paid : Paid P (b9 j)) : Q P (b9 j) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=224+729*t := ⟨j/729,by omega⟩
  have a := switch inv paid t 46565812 24 2 13275332 16 13275316 16
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := switch inv paid t 8731090 20 3 13275332 16 13275317 16
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  rw [atW inv,show w (224+729*t)=13275317+3^16*t by unfold w;omega,
      show 13275317+3^16*t-1=13275316+3^16*t by omega]
  exact a.symm.trans b

theorem past179 {j : ℕ} (r : j%729=179) (paid : Paid P (b9 j)) : Q P (b9 j) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=179+729*t := ⟨j/729,by omega⟩
  have a := switch inv paid t 9311284 22 2 393268 13 10618111 16
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := switch inv paid t 163675 13 4 393268 13 393265 13
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := switch inv paid t 37245106 24 2 393265 13 3539369 15
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have d := switch inv paid t 15712786 18 5 3539371 15 3539369 15
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have e := switch inv paid t 41900779 21 4 10618112 16 3539371 15
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  rw [atW inv,show w (179+729*t)=10618112+3^16*t by unfold w;omega,
      show 10618112+3^16*t-1=10618111+3^16*t by omega]
  exact a.symm.trans (b.trans (c.trans (d.symm.trans e.symm)))

/-- The second x versus 9x+1 comparison. Both sides now have the
same representative 27x+1. -/
theorem past655 {j : ℕ} (r : j%729=655) (paid : Paid P (b9 j)) : Q P (b9 j) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=655+729*t := ⟨j/729,by omega⟩
  have a := switch inv paid t 50938939 21 3 159364 11 38725435 16
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := switch inv paid t 55963 8 5 159367 11 159364 11
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := switch inv paid t 2387764 15 4 159367 11 4302829 14
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have d := switch inv paid t 128939275 16 7 38725462 16 4302829 14
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have e := switch inv paid t 9066043 9 9 4302830 14 38725462 16
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have f := switch inv paid t 42979762 16 6 1434277 13 4302830 14
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  have g := switch inv paid t 135837172 24 2 1434277 13 38725436 16
    (by unfold Bottom;decide) (by unfold b9;norm_num;omega) (by decide +kernel) (by decide +kernel)
  rw [atW inv,show w (655+729*t)=38725436+3^16*t by unfold w;omega,
      show 38725436+3^16*t-1=38725435+3^16*t by omega]
  exact a.symm.trans (b.symm.trans (c.trans (d.symm.trans (e.symm.trans (f.symm.trans g)))))

#print axioms past224
#print axioms past179
#print axioms past655
end CollatzConjecture.B09TritNine
