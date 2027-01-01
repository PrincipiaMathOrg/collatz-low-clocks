import Collatz.Community.Ledger.PurePackedSteps

namespace CollatzConjecture.PureAffineNormalContactPackets
open Function

private def packets (clock x : ℕ) : ℕ :=
  shortcutStep^[clock % 8] (PurePackedSteps.steps (clock / 8) x)

private theorem packets_eq (clock x : ℕ) : packets clock x = shortcutStep^[clock] x := by
  simp only [packets, PurePackedSteps.steps_eq]
  rw [← iterate_add_apply, Nat.mod_add_div]

private theorem lift (clock x y slope : ℕ)
    (base : packets clock x = y)
    (shift : packets clock (x+2^clock) = y+slope) (q : ℕ) :
    shortcutStep^[clock] (x+2^clock*q) = y+slope*q := by
  have probe := shortcutIterate_add_pow clock x 1
  rw [Nat.mul_one, ← packets_eq, ← packets_eq, base, shift] at probe
  have h : slope = shortcutSlope clock x := by
    simpa only [Nat.mul_one] using Nat.add_left_cancel probe
  rw [shortcutIterate_add_pow, ← h, ← packets_eq, base]

theorem contacts (q : ℕ) :
    shortcutStep^[36] (9*(11121023476+68719476736*q)-1) =
      shortcutStep^[5] (54170300128+334731302496*q-12) ∧
    shortcutStep^[35] (11121023476+68719476736*q) =
      shortcutStep^[4] (9*(54170300128+334731302496*q-12)-1) := by
  have leftHigh : 9*(11121023476+68719476736*q)-1 =
      100089211283+(2:ℕ)^36*(9*q) := by norm_num <;> omega
  have rightLow : 54170300128+334731302496*q-12 =
      54170300116+(2:ℕ)^5*(10460353203*q) := by norm_num <;> omega
  have leftLow : 11121023476+68719476736*q =
      11121023476+(2:ℕ)^35*(2*q) := by norm_num <;> omega
  have rightHigh : 9*(54170300128+334731302496*q-12)-1 =
      487532701043+(2:ℕ)^4*(18*10460353203*q) := by norm_num <;> omega
  have a := lift 36 100089211283 5078465636 3486784401
    (by decide +kernel) (by decide +kernel) (9*q)
  have b := lift 5 54170300116 5078465636 3
    (by decide +kernel) (by decide +kernel) (10460353203*q)
  have c := lift 35 11121023476 274237144337 847288609443
    (by decide +kernel) (by decide +kernel) (2*q)
  have d := lift 4 487532701043 274237144337 9
    (by decide +kernel) (by decide +kernel) (18*10460353203*q)
  exact ⟨by rw [leftHigh,rightLow,a,b]; ring, by rw [leftLow,rightHigh,c,d]; ring⟩

#print axioms contacts
end CollatzConjecture.PureAffineNormalContactPackets
