import Collatz.Community.Ledger.Row314Shared54AllCoupons
import Collatz.Community.Ledger.Row314Shared54OriginalClient

namespace CollatzConjecture.Row314Shared54CompleteClient

/-- The original common buyer, using all 6,009 earlier-price issuer grants. -/
theorem raw (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82 + 576 * (24711109066504779 + 2^55*n))) :
    ThreeLowPairRank.Q P (82 + 576 * (24711109066504779 + 2^55*n))  :=
  Row314Shared54OriginalClient.consume
    (fun {_ t} addr => Row314Shared54Coupons.original_issuer (t := t) addr) inv n prior

/-- Each subprogression keeps the original buyer's price and original Below hypothesis. -/
def Family (a s : ℕ) : Prop := ∀ (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ n, Row314CommonRank.Below Row314CriticalOriginal.old P (82 + 576 * (a+s*n)) →
    ThreeLowPairRank.Q P (82 + 576 * (a+s*n))

theorem subray (a s i j : ℕ) (ha : 24711109066504779 + 2^55*i = a) (hs : 2^55*j = s) :
    Family a s := by
  intro P inv n prior
  have addr : 24711109066504779 + 2^55*(i+j*n) = a+s*n := by
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ha, hs]
  rw [← addr] at prior ⊢
  exact raw P inv _ prior

theorem run_54 : Family 60739906085468747 72057594037927936 := subray _ _ 1 2 rfl rfl
theorem run_55 : Family 96768703104432715 144115188075855872 := subray _ _ 2 4 rfl rfl
theorem run_56 : Family 24711109066504779 288230376151711744 := subray _ _ 0 8 rfl rfl
theorem run_57 : Family 168826297142360651 576460752303423488 := subray _ _ 4 16 rfl rfl
theorem run_58 : Family 1033517425597495883 1152921504606846976 := subray _ _ 28 32 rfl rfl
theorem run_59 : Family 457056673294072395 2305843009213693952 := subray _ _ 12 64 rfl rfl
theorem run_60 : Family 1609978177900919371 4611686018427387904 := subray _ _ 44 128 rfl rfl
theorem run_61 : Family 3915821187114613323 9223372036854775808 := subray _ _ 108 256 rfl rfl
theorem run_62 : Family 17750879242396777035 18446744073709551616 := subray _ _ 492 512 rfl rfl
theorem run_63 : Family 8527507205542001227 36893488147419103232 := subray _ _ 236 1024 rfl rfl
theorem run_64 : Family 26974251279251552843 73786976294838206464 := subray _ _ 748 2048 rfl rfl
theorem run_65 : Family 63867739426670656075 147573952589676412928 := subray _ _ 1772 4096 rfl rfl

#check raw
#check run_54
#check run_55
#check run_56
#check run_57
#check run_58
#check run_59
#check run_60
#check run_61
#check run_62
#check run_63
#check run_64
#check run_65
end CollatzConjecture.Row314Shared54CompleteClient
