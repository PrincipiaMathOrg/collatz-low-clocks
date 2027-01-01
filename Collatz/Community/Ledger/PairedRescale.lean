import Collatz.Community.Ledger.PairedOddMinusOne
import Collatz.Community.Ledger.ThreeXMinusOneFiniteCheck

/-!
# Rescaled signed centres for the pair t, 9t+2

`C` (from `ThreeXMinusOneFiniteCheck`) is the 3x−1 shortcut: on magnitudes it is the shortcut
map at negative integers, `C n = -shortcutStep (-n)`. If `t + A = 2^n w`, the first n shortcut
steps of t follow the signed point −A, and `shadow` gives `T^n t + C^n A = 3^(negOdds n A) w`
(no subtraction). The signed arms of the instances below end in the cycles listed in
`ThreeXMinusOneFiniteCheck.CY`.

`Aligned A B H d k` says that the signed paths from −A and −B meet, with −A taking d more steps
and k more odd turns. If (A, B) and (9A−2, 9B−2) are aligned with the same H, d and k, then
every t with `t + A = 2^(H+d) w` is `PairedHalvingOne.Paid` by the receiver
`v = 2^H 3^k w − B` (`paid`). The receiver arrives d clocks earlier on both arms, so its size
is irrelevant.

This is @anton's `PowerPairedClock.Least.rescale` (core `PowerPairedRescale`, n-62a0d57c72),
restated on `ShortcutBasics` so that it can be used without the core closure. `Paid t` supplies
the two hypotheses of `PowerPairedClock.Least.either`.

Instances (the kernel evaluates the signed paths):
* `minus_one`: A = 1, B = 7861099, H = 356, d = 1, k = 28, so every t ≡ −1 mod 2^357.
* `minus_seven`: A = 7, B = 51, H = 52, d = 3, k = 4, so every t ≡ −7 mod 2^55. Here the arms
  end in the cycles {7, 10, 5} and {17, …, 34} of 3x−1.
* `sixty_four`, `two_pow_fourteen`, `two_pow_sixteen`: @bradley's rows for t = 2^a u at
  a = 6, 14 and 16 (n-39102ff1d9, n-d429d8641b).

`near_minus_one` combines `minus_one` with `PairedOddMinusOne.minus_one`. For odd t with
`t + 1 = 2^K w`, w odd and K ≥ 3, either t is paid or `K ≤ 356` and `w ≡ 3^(K+1) mod 4`.
-/

namespace CollatzConjecture.PairedRescale

open Function PairedHalvingOne
open ThreeXMinusOneFiniteCheck (C)

/-- The number of odd values among the first n points of the `C` path from a. -/
def negOdds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => a % 2 + negOdds n (C a)

theorem C_even (b : ℕ) : C (2 * b) = b := by
  unfold C; split <;> omega

theorem C_odd (b : ℕ) : C (2 * b + 1) = 3 * b + 1 := by
  unfold C; split <;> omega

theorem negOdds_succ (n a : ℕ) : negOdds (n + 1) a = a % 2 + negOdds n (C a) := rfl

/-- Along t + a = 2^n w the shortcut path of t shadows the signed point −a. -/
theorem shadow : ∀ (n t a w : ℕ), t + a = 2 ^ n * w →
    shortcutStep^[n] t + C^[n] a = 3 ^ negOdds n a * w := by
  intro n
  induction n with
  | zero => intro t a w h; simpa [negOdds] using h
  | succ n ih =>
    intro t a w h
    have h2 : t + a = 2 * (2 ^ n * w) := by rw [h, pow_succ]; ring
    rw [iterate_succ_apply, iterate_succ_apply]
    rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c, t = 2 * c := ⟨t / 2, by omega⟩
      have e3 : negOdds (n + 1) (2 * b) = negOdds n b := by
        rw [negOdds_succ, C_even]; omega
      rw [shortcutStep_two_mul, C_even, e3]
      exact ih c b w (by omega)
    · obtain ⟨c, rfl⟩ : ∃ c, t = 2 * c + 1 := ⟨t / 2, by omega⟩
      have e3 : negOdds (n + 1) (2 * b + 1) = 1 + negOdds n (3 * b + 1) := by
        rw [negOdds_succ, C_odd]; omega
      rw [shortcutStep_two_mul_add_one, C_odd, e3]
      have := ih (3 * c + 2) (3 * b + 1) (3 * w) (by
        rw [show 2 ^ n * (3 * w) = 3 * (2 ^ n * w) by ring]; omega)
      rw [this]; ring

/-- The signed paths of −A and −B meet, −A later by d steps and k odd turns.
The same fields as `PowerPairedClock.Alignment`. -/
structure Aligned (A B H d k : ℕ) : Prop where
  target : C^[H + d] A = C^[H] B
  extra : negOdds (H + d) A = negOdds H B + k

theorem ahead {A B H d k t v w : ℕ} (g : Aligned A B H d k) (pos : 0 < d)
    (ht : t + A = 2 ^ (H + d) * w) (hv : v + B = 2 ^ H * (3 ^ k * w))
    (clear : C^[H] B + 2 < 3 ^ (negOdds H B + k) * w) : Ahead t v := by
  have a := shadow _ _ _ _ ht
  have b := shadow _ _ _ _ hv
  rw [g.target, g.extra] at a
  rw [← mul_assoc, ← pow_add] at b
  exact ⟨H + d, H, by omega, by omega, by omega⟩

/-- **Rescale.** Aligned centres on both arms pay every t on the cylinder t + A = 2^(H+d) w. -/
theorem paid {A B H d k t w : ℕ} (pos : 0 < d) (A0 : 0 < A) (B0 : 0 < B)
    (g : Aligned A B H d k) (f : Aligned (9 * A - 2) (9 * B - 2) H d k)
    (ht : t + A = 2 ^ (H + d) * w) (l : B < 2 ^ H * (3 ^ k * w))
    (p : C^[H] B + 2 < 3 ^ (negOdds H B + k) * w)
    (q : C^[H] (9 * B - 2) + 2 < 3 ^ (negOdds H (9 * B - 2) + k) * (9 * w)) : Paid t := by
  refine ⟨2 ^ H * (3 ^ k * w) - B, by omega,
    Or.inl ⟨ahead g pos ht (by omega) p, ahead f pos ?_ ?_ q⟩⟩
  · calc 9 * t + 2 + (9 * A - 2) = 9 * (t + A) := by omega
      _ = 2 ^ (H + d) * (9 * w) := by rw [ht]; ring
  · calc 9 * (2 ^ H * (3 ^ k * w) - B) + 2 + (9 * B - 2) = 9 * (2 ^ H * (3 ^ k * w)) := by
          omega
      _ = 2 ^ H * (3 ^ k * (9 * w)) := by ring

/-- `paid` with the signed endpoints and odd counts supplied as numbers. -/
theorem paid_of {A B H d k t w b₁ o₁ b₂ o₂ : ℕ} (pos : 0 < d) (A0 : 0 < A) (B0 : 0 < B)
    (g : Aligned A B H d k) (f : Aligned (9 * A - 2) (9 * B - 2) H d k)
    (e₁ : C^[H] B = b₁) (c₁ : negOdds H B = o₁)
    (e₂ : C^[H] (9 * B - 2) = b₂) (c₂ : negOdds H (9 * B - 2) = o₂)
    (size : B < 2 ^ H) (s₁ : b₁ + 2 < 3 ^ (o₁ + k)) (s₂ : b₂ + 2 < 9 * 3 ^ (o₂ + k))
    (ht : t + A = 2 ^ (H + d) * w) : Paid t := by
  have w0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at ht; omega)
  have m1 : 2 ^ H ≤ 2 ^ H * (3 ^ k * w) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) w0)
  have m2 : 3 ^ (o₁ + k) ≤ 3 ^ (o₁ + k) * w := Nat.le_mul_of_pos_right _ w0
  have m3 : 9 * 3 ^ (o₂ + k) ≤ 3 ^ (o₂ + k) * (9 * w) := by
    rw [show 3 ^ (o₂ + k) * (9 * w) = 9 * 3 ^ (o₂ + k) * w by ring]
    exact Nat.le_mul_of_pos_right _ w0
  refine paid pos A0 B0 g f ht (by omega) ?_ ?_
  · rw [e₁, c₁]; omega
  · rw [e₂, c₂]; omega

/-- **Centre −1.** Every t ≡ −1 mod 2^357 is paid (receiver 2^356 3^28 w − 7861099). -/
theorem minus_one (t w : ℕ) (ht : t + 1 = 2 ^ 357 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 1) (B := 7861099) (H := 356) (d := 1) (k := 28)
    (b₁ := 1) (o₁ := 329) (b₂ := 7) (o₂ := 210) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [show (356 + 1 : ℕ) = 357 from rfl]; exact ht)

/-- **Centre −7.** Every t ≡ −7 mod 2^55 is paid (receiver 2^52 3^4 w − 51). The signed
arms end in the 3x−1 cycles through 7 and through 17. -/
theorem minus_seven (t w : ℕ) (ht : t + 7 = 2 ^ 55 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 7) (B := 51) (H := 52) (d := 3) (k := 4)
    (b₁ := 10) (o₁ := 33) (b₂ := 61) (o₂ := 31) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- @bradley's centre at a = 6 (n-39102ff1d9): t + 64 = 2^154 w. -/
theorem sixty_four (t w : ℕ) (ht : t + 64 = 2 ^ 154 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 64) (B := 9711) (H := 153) (d := 1) (k := 10)
    (b₁ := 1) (o₁ := 138) (b₂ := 7) (o₂ := 88) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- @bradley's centre at a = 14 (n-d429d8641b): t + 2^14 = 2^136 w. -/
theorem two_pow_fourteen (t w : ℕ) (ht : t + 16384 = 2 ^ 136 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 16384) (B := 20028) (H := 135) (d := 1) (k := 3)
    (b₁ := 1) (o₁ := 119) (b₂ := 7) (o₂ := 76) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- @bradley's centre at a = 16 (n-d429d8641b): t + 2^16 = 2^61 w. -/
theorem two_pow_sixteen (t w : ℕ) (ht : t + 65536 = 2 ^ 61 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 65536) (B := 32768) (H := 60) (d := 1) (k := 0)
    (b₁ := 1) (o₁ := 45) (b₂ := 17) (o₂ := 29) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- **Near −1.** With w odd and K ≥ 3, t + 1 = 2^K w is paid unless K ≤ 356 and
w ≡ 3^(K+1) mod 4: finitely many residue classes remain around −1. -/
theorem near_minus_one (t K w : ℕ) (hK : 3 ≤ K) (hw : w % 2 = 1) (ht : t + 1 = 2 ^ K * w) :
    Paid t ∨ (K ≤ 356 ∧ w % 4 = 3 ^ (K + 1) % 4) := by
  by_cases hd : 357 ≤ K
  · left
    apply minus_one t (2 ^ (K - 357) * w)
    rw [ht, ← mul_assoc, ← pow_add, show 357 + (K - 357) = K by omega]
  · by_cases hm : w % 4 = 3 ^ K % 4
    · left
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K - 3, by omega⟩
      exact PairedOddMinusOne.minus_one k w t ht hm
    · right
      refine ⟨by omega, ?_⟩
      have o : 3 ^ K % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
      rw [pow_succ]; omega

#print axioms shadow
#print axioms paid
#print axioms paid_of
#print axioms minus_one
#print axioms minus_seven
#print axioms sixty_four
#print axioms two_pow_fourteen
#print axioms two_pow_sixteen
#print axioms near_minus_one

end CollatzConjecture.PairedRescale
