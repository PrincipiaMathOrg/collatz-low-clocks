import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.HeightOneRow12TernaryDescent

open Function

abbrev cofactor (n : ℕ) := 8741 + 59049*n
abbrev buyer (k : ℕ) := 2986426 + 11555266180939776*k
abbrev candidate (k : ℕ) := 11945703 + 46221064723759104*k
abbrev earlier (n : ℕ) := 349525016738342641663 + 2361183241434822606848*n
abbrev head (n : ℕ) := 1725757969927936579553 + 11658194985273048170496*n

theorem row_coordinate (n : ℕ) :
    candidate (cofactor n) = 404018326750390273767 + 2729307650873251332096*n ∧
    candidate (cofactor n) + 1 = 4*buyer (cofactor n) := by
  dsimp [candidate, cofactor, buyer]
  constructor <;> ring

set_option maxRecDepth 4096 in
theorem paths (n : ℕ) :
    shortcutStep^[50] (earlier n) = head n ∧
    shortcutStep^[9] (candidate (cofactor n)) = head n := by
  constructor
  · exact Row314AffineWordReplay.sound 50
      349525016738342641663 2361183241434822606848
      1725757969927936579553 11658194985273048170496 (by decide +kernel) n
  · rw [(row_coordinate n).1]
    exact Row314AffineWordReplay.sound 9
      404018326750390273767 2729307650873251332096
      1725757969927936579553 11658194985273048170496 (by decide +kernel) n

theorem sizes (n : ℕ) : 0 < earlier n ∧ earlier n < candidate (cofactor n) := by
  rw [(row_coordinate n).1]
  unfold earlier
  omega

theorem has_smaller (n : ℕ) : OneFamilyComponentMinimum.HasSmaller (candidate (cofactor n)) :=
  ⟨earlier n, (sizes n).1, (sizes n).2, 9, 50, (paths n).2.trans (paths n).1.symm⟩

theorem no_least_opposite (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (minimum : ∀ y, 0 < y → y < candidate (cofactor n) → (P y ↔ P 1)) :
    P (candidate (cofactor n)) ↔ P 1 := by
  have hm := OneFamilyComponentMinimum.label_iterate inv 9 (candidate (cofactor n))
  have hy := OneFamilyComponentMinimum.label_iterate inv 50 (earlier n)
  rw [(paths n).2] at hm
  rw [(paths n).1] at hy
  exact hm.trans (hy.symm.trans (minimum _ (sizes n).1 (sizes n).2))

#print axioms row_coordinate
#print axioms paths
#print axioms sizes
#print axioms has_smaller
#print axioms no_least_opposite

end CollatzConjecture.HeightOneRow12TernaryDescent
