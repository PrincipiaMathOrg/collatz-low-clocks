import Collatz.Community.Ledger.WalletBottomFork
import Collatz.Community.Ledger.AdjacentMergeRow18717

/-! # The valuation clock at u = −104/729

For B = 82 + 576u set Y = 729u + 104, so 81B + 14 = 64Y.
The upper arm runs through the odd branch, the lower through the cycle at 1.
The odd and even formulas accept any positive cofactor, in particular the odd
cofactor for the exact valuation. A single cheaper contact on the lower arm
does not supply the missing upper connection in WalletBottomFork.collatz_iff.
-/

namespace CollatzConjecture.UStarValuationClock

open Function
open WalletFiveEqualRank (Q)
open TriplingNineStackedThree (Bottom)
open WalletUnifiedResidual (V)
open AdjacentMergeRow18717 (odd_run)
open private lift label from Collatz.Community.Ledger.WalletReciprocalReplacement

theorem six_lower (u : ℕ) :
    shortcutStep^[6] (82 + 576*u) = (729*u + 104) + 3 := by
  rw [lift 82 576 6 107 9 u (by decide) (by decide +kernel),
    show shortcutSlope 6 82 = 81 by decide +kernel]
  omega

theorem six_upper (u : ℕ) :
    shortcutStep^[6] (9*(82 + 576*u)-1) = 9*(729*u + 104)-1 := by
  rw [show 9*(82 + 576*u)-1 = 737 + 5184*u by omega,
    lift 737 5184 6 935 81 u (by decide) (by decide +kernel),
    show shortcutSlope 6 737 = 81 by decide +kernel]
  omega

theorem upper_clock (u N y : ℕ) (h : 729*u + 104 = 2^N*y) :
    shortcutStep^[N+6] (9*(82 + 576*u)-1) = 3^(N+2)*y-1 := by
  have hy : 0 < y := by
    by_contra! hz
    rw [show y = 0 by omega, mul_zero] at h
    omega
  rw [iterate_add_apply, six_upper, h, show 9*(2^N*y) = 2^N*(9*y) by ring,
    odd_run N (9*y) (by omega), show 3^N*(9*y) = 3^(N+2)*y by ring]

private theorem laps (k z : ℕ) :
    shortcutStep^[2*k] (1 + 2^(2*k)*z) = 1 + 3^k*z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, iterate_add_apply,
      show 1 + 2^(2*k+2)*z = 1 + 4*(2^(2*k)*z) by ring,
      lift 1 4 2 1 1 (2^(2*k)*z) (by decide) (by decide +kernel),
      show shortcutSlope 2 1 = 3 by decide +kernel,
      show 3*1*(2^(2*k)*z) = 2^(2*k)*(3*z) by ring, ih]
    ring

theorem lower_clock (u k z : ℕ) (h : 729*u + 104 = 2^(2*k+5)*z) :
    shortcutStep^[2*k+5+6] (82 + 576*u) = 3^(k+2)*z + 1 := by
  rw [iterate_add_apply, six_lower, h, iterate_add_apply,
    show 2^(2*k+5)*z + 3 = 3 + 32*(2^(2*k)*z) by ring,
    lift 3 32 5 1 1 (2^(2*k)*z) (by decide) (by decide +kernel),
    show shortcutSlope 5 3 = 9 by decide +kernel,
    show 9*1*(2^(2*k)*z) = 2^(2*k)*(9*z) by ring, laps]
  ring

theorem lower_even (u k y : ℕ) (h : 729*u + 104 = 2^(2*k+6)*y) :
    shortcutStep^[2*k+5+6] (82 + 576*u) = 2*3^(k+2)*y + 1 := by
  have he : 729*u + 104 = 2^(2*k+5)*(2*y) := h.trans (by ring)
  rw [lower_clock u k (2*y) he]
  ring

variable {P : ℕ → Prop}

theorem odd_iff (inv : ∀ x, P x ↔ P (shortcutStep x)) (u k y : ℕ)
    (h : 729*u + 104 = 2^(2*k+5)*y) :
    Q P (82 + 576*u) ↔ (P (3^(k+2)*y + 1) ↔ P (3^(k+5)*(3^(k+2)*y)-1)) := by
  have lo := label inv (2*k+5+6) (82 + 576*u)
  have hi := label inv (2*k+5+6) (9*(82 + 576*u)-1)
  rw [lower_clock u k y h] at lo
  rw [upper_clock u (2*k+5) y h,
    show 3^(2*k+5+2)*y = 3^(k+5)*(3^(k+2)*y) by ring] at hi
  exact iff_congr lo hi

theorem even_iff (inv : ∀ x, P x ↔ P (shortcutStep x)) (u k y : ℕ)
    (h : 729*u + 104 = 2^(2*k+6)*y) :
    Q P (82 + 576*u) ↔ (P (2*3^(k+2)*y + 1) ↔ P (3^(2*k+8)*y-1)) := by
  have lo := label inv (2*k+5+6) (82 + 576*u)
  have hi := label inv (2*k+6+6) (9*(82 + 576*u)-1)
  rw [lower_even u k y h] at lo
  rw [upper_clock u (2*k+6) y h] at hi
  exact iff_congr lo hi

/-- The lower value at this fixed clock lies in the interval used by the
factor-324 argument. This lemma has no interval theorem as a premise. -/
theorem lower_small (u t : ℕ) (h : 729*u + 104 = 2^39*t) :
    ∃ x, 0 < x ∧ 324*x ≤ 82 + 576*u ∧ shortcutStep^[45] (82 + 576*u) = x := by
  refine ⟨3^19*t+1, by omega, ?_, lower_clock u 17 t h⟩
  norm_num at h ⊢
  omega

/-- A cheaper Bottom caller touches the lower arm throughout this neighbourhood.
This contradicts a literal exclusion of contacts on both arms, for every J. -/
theorem cheaper_contact (J : ℕ → ℕ) (u t : ℕ) (h : 729*u + 104 = 2^37*t) :
    ∃ c, 0 < c ∧ c % 9 = 1 ∧ c % 288 = 244 ∧ c < 82 + 576*u ∧
      V J c < V J (82 + 576*u) ∧
      shortcutStep^[43] (82 + 576*u) = shortcutStep^[16] c := by
  let c := 244 + 65536*(1594323*t)
  have hc : c % 288 = 244 := by unfold c; omega
  have lt : c < 82 + 576*u := by
    norm_num at h
    unfold c
    omega
  refine ⟨c, by omega, by omega, hc, lt, ?_, ?_⟩
  · have bot : Bottom (82 + 576*u) := Or.inr (Or.inr (by omega))
    rw [WalletBottomFork.face J c (Or.inl hc), WalletBottomFork.face J _ bot]
    exact lt
  · have lo : shortcutStep^[43] (82 + 576*u) = 3^18*t + 1 := lower_clock u 16 t h
    unfold c
    rw [lo, lift 244 65536 16 1 1 (1594323*t) (by decide) (by decide +kernel),
      show shortcutSlope 16 244 = 243 by decide +kernel]
    ring

#print axioms upper_clock
#print axioms lower_clock
#print axioms lower_even
#print axioms odd_iff
#print axioms even_iff
#print axioms lower_small
#print axioms cheaper_contact
end CollatzConjecture.UStarValuationClock
