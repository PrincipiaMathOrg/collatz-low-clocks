import Collatz.Community.Ledger.Row314CrossedWordTransport
import Collatz.Community.Ledger.Row314OriginalPriceWindow

namespace CollatzConjecture.Row314CrossedSignBudget
open Row314CrossedWordTransport (Chain cumulative transport)
open Row314CriticalOriginal (old L)
open private price_floor upper_label from Collatz.Community.Ledger.Row314OriginalPriceWindow
set_option exponentiation.threshold 8192

/-- The earlier input 4x-1 reaches the upper port of the contracted pair in two odd steps. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {n B x s : ℕ} (pos : 0<B) (path : Chain n B x)
    (enough : 2^1029*4*10^n ≤ s*519^n) (price : s*B ≤ old B)
    (below : Row314CommonRank.Below old P B) : ThreeLowPairRank.Q P B := by
  obtain ⟨px,bound⟩ := cumulative path pos
  have cash : 2^1029*(4*x) ≤ old B := by
    have scaled : 10^n*(2^1029*(4*x)) ≤ 10^n*(old B) := calc
      _ = (2^1029*4*10^n)*x := by ring
      _ ≤ (s*519^n)*x := Nat.mul_le_mul_right _ enough
      _ = s*(519^n*x) := by ring
      _ ≤ s*(10^n*B) := Nat.mul_le_mul_left _ bound
      _ = 10^n*(s*B) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ price
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  have lo := Row314SignBudget.small inv below px
    ((Nat.mul_le_mul_left (2^1029) (by omega : x≤4*x)).trans cash)
  have hi := Row314SignBudget.small inv below (by omega : 0<4*x-1)
    ((Nat.mul_le_mul_left (2^1029) (Nat.sub_le (4*x) 1)).trans cash)
  exact transport inv path (lo.trans (hi.symm.trans (upper_label inv px)))

/-- Every guarded input for which the standard physical price floor is known. -/
theorem original_at {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {B x : ℕ} (pos : 0<B) (floor : B≤old B) (path : Chain 181 B x)
    (below : Row314CommonRank.Below old P B) : ThreeLowPairRank.Q P B :=
  pay inv pos path (s:=1) (by decide +kernel) (by simpa using floor) below

/-- The positive original price floor on the literal buyers of the even height-one criterion. -/
theorem original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {t x : ℕ} (path : Chain 181 (82+576*t) x)
    (below : Row314CommonRank.Below old P (82+576*t)) : ThreeLowPairRank.Q P (82+576*t) :=
  original_at inv (by omega) (price_floor t) path below

theorem at_full_rate {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {B x : ℕ} (pos : 0<B) (rate : L*B ≤ old B) (path : Chain 118 B x)
    (below : Row314CommonRank.Below old P B) : ThreeLowPairRank.Q P B :=
  pay inv pos path (s:=L) (by decide +kernel) rate below

#print axioms original
#print axioms at_full_rate
end CollatzConjecture.Row314CrossedSignBudget
