import Collatz.Community.Ledger.PairedWalkDensity

/-! B14 4683 clock-64 contact core (notes n-b8c772b881, correction
n-5f1db13071). The contact identities are exact; the Shield/stock/Paid
step of n-b8c772b881 was withdrawn in n-5f1db13071 (tickets729_169 is
not a Used book), so no Shield or Paid claim is made here. -/
namespace CollatzConjecture.B14_4683Contact

def ownerS (w : ℕ) : ℕ :=
  283712890106108673586 + 404341874203444641792 * w

def donorD (w : ℕ) : ℕ :=
  61908122972076346233445330 + 88230205055486500383227904 * w

set_option maxRecDepth 100000 in
theorem contact (w : ℕ) :
    shortcutStep^[64] (donorD w) = shortcutStep^[32] (ownerS w) := by
  have eD : donorD w =
      61908122972076346233445330 + 2 ^ 64 * (4782969 * w) := by
    unfold donorD; ring
  have eS : ownerS w =
      283712890106108673586 + 2 ^ 32 * (94143178827 * w) := by
    unfold ownerS; ring
  have baseD : shortcutStep^[64] 61908122972076346233445330 =
      230326708309493716318 := by decide
  have ocD : shortcutOddCount 64 61908122972076346233445330 = 29 := by decide
  have baseS : shortcutStep^[32] 283712890106108673586 =
      230326708309493716318 := by decide
  have ocS : shortcutOddCount 32 283712890106108673586 = 20 := by decide
  rw [eD, eS, shortcutIterate_add_pow, shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow, baseD, baseS, ocD, ocS]
  ring

set_option maxRecDepth 100000 in
theorem contact_crossed (w : ℕ) :
    shortcutStep^[64] (9 * donorD w - 1) =
      shortcutStep^[32] (9 * ownerS w - 1) := by
  have eD : 9 * donorD w - 1 =
      (9 * 61908122972076346233445330 - 1) + 2 ^ 64 * ((9 * 4782969) * w) := by
    unfold donorD; omega
  have eS : 9 * ownerS w - 1 =
      (9 * 283712890106108673586 - 1) + 2 ^ 32 * ((9 * 94143178827) * w) := by
    unfold ownerS; omega
  have baseD : shortcutStep^[64] (9 * 61908122972076346233445330 - 1) =
      105316281805895618 := by decide
  have ocD : shortcutOddCount 64 (9 * 61908122972076346233445330 - 1) = 20 := by
    decide
  have baseS : shortcutStep^[32] (9 * 283712890106108673586 - 1) =
      105316281805895618 := by decide
  have ocS : shortcutOddCount 32 (9 * 283712890106108673586 - 1) = 11 := by decide
  rw [eD, eS, shortcutIterate_add_pow, shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow, baseD, baseS, ocD, ocS]
  ring

theorem donor_mod (w : ℕ) : donorD w % 576 = 82 := by
  unfold donorD; omega

theorem owner_mod (w : ℕ) : ownerS w % 576 = 370 := by
  unfold ownerS; omega

end CollatzConjecture.B14_4683Contact
