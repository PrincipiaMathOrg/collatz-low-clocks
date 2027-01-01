import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.Row314AffineWordReplay

/-! Concrete ordinary descents for five source rays in the original paperRequests
table. The row numbers refer to the zero-based request indices. Every natural
cofactor is allowed on the specified pure ternary progression. -/

namespace CollatzConjecture.HeightOneFiveFirstGateDescents

open Function

/-- The specified positive witness has at most 19/20 of the source size and
meets it at the two displayed clocks. -/
def Descent (m y i j : ℕ) : Prop :=
  0 < y ∧ 20 * y ≤ 19 * m ∧
    shortcutStep^[i] m = shortcutStep^[j] y ∧ OneFamilyComponentMinimum.HasSmaller m

private theorem certify (m dm y dy z dz i j : ℕ)
    (pos : 0 < y) (base : 20*y ≤ 19*m) (stride : 20*dy ≤ 19*dm)
    (sourceWord : Row314AffineWordReplay.run i m dm = some (z, dz))
    (donorWord : Row314AffineWordReplay.run j y dy = some (z, dz))
    (k : ℕ) : Descent (m+dm*k) (y+dy*k) i j := by
  have hp : 0 < y+dy*k := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  have hr : 20*(y+dy*k) ≤ 19*(m+dm*k) := by
    simpa only [Nat.mul_add, ←Nat.mul_assoc] using
      Nat.add_le_add base (Nat.mul_le_mul_right k stride)
  have lt : y+dy*k < m+dm*k := by omega
  have meet := (Row314AffineWordReplay.sound i m dm z dz sourceWord k).trans
    (Row314AffineWordReplay.sound j y dy z dz donorWord k).symm
  exact ⟨hp, hr, meet, y+dy*k, hp, lt, i, j, meet⟩

set_option maxRecDepth 4096 in
theorem row12394 (k : ℕ) :
    Descent (882687 + 497664 * (126819 + 177147 * k))
      (49196753007 + 68719476736 * k) 1 26 := by
  have coord : 882687 + 497664 * (126819 + 177147 * k) = 63114133503 + 88159684608*k := by ring
  rw [coord]
  exact certify 63114133503 88159684608 49196753007 68719476736
    94671200255 132239526912 1 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

set_option maxRecDepth 4096 in
theorem row14979 (k : ℕ) :
    Descent (1765359 + 995328 * (126819 + 177147 * k))
      (110692694255 + 154618822656 * k) 6 28 := by
  have coord : 1765359 + 995328 * (126819 + 177147 * k) = 126228266991 + 176319369216*k := by ring
  rw [coord]
  exact certify 126228266991 176319369216 110692694255 154618822656
    479272951235 669462604992 6 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

set_option maxRecDepth 4096 in
theorem row16876 (k : ℕ) :
    Descent (5296111 + 2985984 * (126819 + 177147 * k))
      (315214742655 + 440301256704 * k) 0 14 := by
  have coord : 5296111 + 2985984 * (126819 + 177147 * k) = 378684801007 + 528958107648*k := by ring
  rw [coord]
  exact certify 378684801007 528958107648 315214742655 440301256704
    378684801007 528958107648 0 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

set_option maxRecDepth 4096 in
theorem row75 (k : ℕ) :
    Descent (134299 + 82944 * (947 + 59049 * k))
      (68998427 + 4294967296 * k) 0 22 := by
  have coord : 134299 + 82944 * (947 + 59049 * k) = 78682267 + 4897760256*k := by ring
  rw [coord]
  exact certify 78682267 4897760256 68998427 4294967296
    78682267 4897760256 0 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

set_option maxRecDepth 4096 in
theorem row11356 (k : ℕ) :
    Descent (805887 + 497664 * (947 + 59049 * k))
      (413990655 + 25769803776 * k) 1 23 := by
  have coord : 805887 + 497664 * (947 + 59049 * k) = 472093695 + 29386561536*k := by ring
  rw [coord]
  exact certify 472093695 29386561536 413990655 25769803776
    708140543 44079842304 1 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

#print axioms row12394
#print axioms row14979
#print axioms row16876
#print axioms row75
#print axioms row11356

end CollatzConjecture.HeightOneFiveFirstGateDescents
