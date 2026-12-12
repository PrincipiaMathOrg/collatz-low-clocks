import Collatz.Community.Ledger.MeetWord314Fifty

/-!
# The seven `t ≡ 50 (mod 64)` cylinders as one class statement

`MeetWord314Fifty.pay7 … pay13` cover the row-314 callers `B = 82 + 576 t` with
`t ≡ 50 (mod 64)` except the single class `t ≡ 4978 (mod 2^13)` (127/128 of the class).
`pay_class` states this directly, at the rank `W` of `ExactGateMeetWord314`.
-/

namespace CollatzConjecture.MeetWord314FiftyClass
open TriplingNineStackedThree
open EvenCoverActualParent (W)

theorem pay_class {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (h50 : t % 64 = 50) (hne : t % 8192 ≠ 4978)
    (below : TriplingAgreementBelowWith W P (82 + 576 * t)) :
    P (82 + 576 * t) ↔ P (9 * (82 + 576 * t) - 1) := by
  by_cases c7 : t % 128 = 50
  · have e : t = 50 + 2^7*(t/128) := by rw [show (2:ℕ)^7 = 128 by norm_num]; omega
    rw [e] at below ⊢
    exact MeetWord314Fifty.pay7 inv _ below
  by_cases c8 : t % 256 = 242
  · have e : t = 242 + 2^8*(t/256) := by rw [show (2:ℕ)^8 = 256 by norm_num]; omega
    rw [e] at below ⊢
    exact MeetWord314Fifty.pay8 inv _ below
  by_cases c9 : t % 512 = 114
  · have e : t = 114 + 2^9*(t/512) := by rw [show (2:ℕ)^9 = 512 by norm_num]; omega
    rw [e] at below ⊢
    exact MeetWord314Fifty.pay9 inv _ below
  by_cases c10 : t % 1024 = 370
  · have e : t = 370 + 2^10*(t/1024) := by rw [show (2:ℕ)^10 = 1024 by norm_num]; omega
    rw [e] at below ⊢
    exact MeetWord314Fifty.pay10 inv _ below
  by_cases c11 : t % 2048 = 1906
  · have e : t = 1906 + 2^11*(t/2048) := by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega
    rw [e] at below ⊢
    exact MeetWord314Fifty.pay11 inv _ below
  by_cases c12 : t % 4096 = 2930
  · have e : t = 2930 + 2^12*(t/4096) := by rw [show (2:ℕ)^12 = 4096 by norm_num]; omega
    rw [e] at below ⊢
    exact MeetWord314Fifty.pay12 inv _ below
  by_cases c13 : t % 8192 = 882
  · have e : t = 882 + 2^13*(t/8192) := by rw [show (2:ℕ)^13 = 8192 by norm_num]; omega
    rw [e] at below ⊢
    exact MeetWord314Fifty.pay13 inv _ below
  omega

/-- In `h`-form: every even `h = 2t` with `t ≡ 50 (mod 64)`, `t ≢ 4978 (mod 2^13)`. -/
theorem pay_h {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (h : ℕ)
    (hh : h % 128 = 100) (hne : h % 16384 ≠ 9956)
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  have e : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rw [e] at below ⊢
  exact pay_class inv (h / 2) (by omega) (by omega) below

#print axioms pay_class
#print axioms pay_h
end CollatzConjecture.MeetWord314FiftyClass
