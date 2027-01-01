import Mathlib
import Collatz.Community.Ledger.LastAffordableCertificate
import Collatz.Community.Ledger.WidePaidClockCover

/-! Exclude every affordable upper path through the original size clock on the counted parents. -/
namespace CollatzConjecture.WidePaidAffordableMisses
open Function Finset WidePaidProgression WidePaidEnumeration WidePaidClockCover WidePaidDiophantine
open private last_point envelope from Collatz.Community.Ledger.LastAffordableCertificate
def HasUpperPath (B : ℕ) : Prop := ∃ y j : ℕ,
  0 < y ∧ 196609*y ≤ B ∧ j ≤ B.log2+1 ∧ shortcutStep^[j] y = 9*B-1

/-- A remaining parent admits no affordable upper path through the full original clock. -/
theorem path_free {m t : ℕ} (hm : 33 ≤ m) (good : t ∈ remaining m) :
    ¬ HasUpperPath (parent m (term m t)) := by
  let B := parent m (term m t)
  rintro ⟨y,j,yp,paid,clock,hit⟩
  have path : ∃ y j : ℕ, 0 < y ∧ y ≤ B/196609 ∧ j ≤ B.log2+1 ∧ shortcutStep^[j] y = 9*B-1 := ⟨y,j,yp,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm y] using paid),clock,hit⟩
  have far : B/196609 < 9*B-1 := by dsimp [B,parent]; omega
  obtain ⟨a,i,ap,fee,time,arrive,band,high⟩ := last_point far path
  exact no_last hm good ap fee time arrive band high (fun iy safe => envelope ap i iy safe)

#print axioms path_free
end CollatzConjecture.WidePaidAffordableMisses
