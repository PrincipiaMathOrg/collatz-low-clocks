import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-! # Permanent exclusion from the k = 21 (mod 32) affine meeting cylinders (n-54b0251cf6)

Part lean-b65950d4b0c1. For arms `x = B` and `y = U = 9B − 1` under `T = shortcutStep`, let
`odd n x` count the odd values among `x, T x, …, T^(n−1) x` and `d n = odd n x − odd n y`.

* `frozen`: once the arms meet at the same clock `a`, they agree at every later clock and the
  odd-count difference never changes again.
* `opposite_phase`: if `T^a x = 1` and `T^a y = 2` (or the reverse), the arms never meet at any
  later clock (and with no earlier meet, never at all).
* `excluded`: if the first same-clock meet has difference `≠ 2`, there is no clock with a meet and
  difference `2`. An affine meeting cylinder meets with difference exactly 2 (slope argument,
  n-ab26b37c67; not restated here), so such `B` lie in no cylinder.
* Examples (exact replay by `decide +kernel`): `B = 3034` (k = 21) first meets at clock 155 with
  difference `76 − 89 = −13`; `B = 16858` (k = 117) reaches `(1, 2)` at clock 121 with no earlier
  meet, so never meets; `B = 39898` (k = 277) first meets at clock 103 with difference `58 − 56 = 2`.

Membership in the sparse set S (the three examples are in S by the decoded paperRequests table)
and the cylinder slope link are not stated here.
-/

namespace CollatzConjecture.K21PermanentExclusion

/-- Odd values among the first `n` iterates `x, T x, …, T^(n−1) x`. -/
def odd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + odd n (shortcutStep x)

theorem odd_add (a : ℕ) : ∀ b x, odd (a + b) x = odd a x + odd b (shortcutStep^[a] x) := by
  induction a with
  | zero => intro b x; simp [odd]
  | succ a ih =>
    intro b x
    rw [show a + 1 + b = (a + b) + 1 by omega, odd, ih, odd, Function.iterate_succ_apply]
    omega

/-- The odd-count difference `odd n x − odd n y` as an integer. -/
def diff (n x y : ℕ) : ℤ := (odd n x : ℤ) - odd n y

/-- **Frozen after a meet.** -/
theorem frozen {a x y : ℕ} (h : shortcutStep^[a] x = shortcutStep^[a] y) (b : ℕ) :
    shortcutStep^[a + b] x = shortcutStep^[a + b] y ∧ diff (a + b) x y = diff a x y := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply, h]
  · unfold diff; rw [odd_add, odd_add, h]; push_cast; ring

theorem step_one : shortcutStep 1 = 2 := by decide
theorem step_two : shortcutStep 2 = 1 := by decide

theorem iterate_one : ∀ b, shortcutStep^[b] 1 = (if b % 2 = 0 then 1 else 2) ∧
    shortcutStep^[b] 2 = (if b % 2 = 0 then 2 else 1)
  | 0 => by simp
  | b + 1 => by
    obtain ⟨h1, h2⟩ := iterate_one b
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_one, step_two]
    refine ⟨h2.trans ?_, h1.trans ?_⟩ <;> split_ifs <;> omega

/-- **Opposite phase never meets.** -/
theorem opposite_phase {a x y : ℕ} (hx : shortcutStep^[a] x = 1) (hy : shortcutStep^[a] y = 2)
    (b : ℕ) : shortcutStep^[a + b] x ≠ shortcutStep^[a + b] y := by
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply, hx, hy]
  obtain ⟨h1, h2⟩ := iterate_one b
  rw [h1, h2]; split_ifs <;> omega

/-- **Permanent exclusion**: a first same-clock meet with difference `≠ 2` rules out every meet
with difference `2`. -/
theorem excluded {a x y : ℕ} (first : ∀ i < a, shortcutStep^[i] x ≠ shortcutStep^[i] y)
    (h : shortcutStep^[a] x = shortcutStep^[a] y) (d : diff a x y ≠ 2) :
    ¬∃ c, shortcutStep^[c] x = shortcutStep^[c] y ∧ diff c x y = 2 := by
  rintro ⟨c, hc, dc⟩
  rcases Nat.lt_or_ge c a with lt | ge
  · exact first c lt hc
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ge
    exact d ((frozen h b).2 ▸ dc)

/-- Opposite phase with no earlier meet: no same-clock meet at all. -/
theorem never {a x y : ℕ} (first : ∀ i < a, shortcutStep^[i] x ≠ shortcutStep^[i] y)
    (hx : shortcutStep^[a] x = 1) (hy : shortcutStep^[a] y = 2) :
    ∀ c, shortcutStep^[c] x ≠ shortcutStep^[c] y := by
  intro c hc
  rcases Nat.lt_or_ge c a with lt | ge
  · exact first c lt hc
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ge
    exact opposite_phase hx hy b hc

/-! ## The three examples -/

theorem k21_first : ∀ i < 155, shortcutStep^[i] 3034 ≠ shortcutStep^[i] (9 * 3034 - 1) := by
  decide +kernel
theorem k21_meet : shortcutStep^[155] 3034 = shortcutStep^[155] (9 * 3034 - 1) := by decide +kernel
theorem k21_odd : odd 155 3034 = 76 ∧ odd 155 (9 * 3034 - 1) = 89 := by decide +kernel

/-- k = 21: first meet at clock 155, difference −13, hence in no meeting cylinder. -/
theorem k21_excluded :
    ¬∃ c, shortcutStep^[c] 3034 = shortcutStep^[c] (9 * 3034 - 1) ∧ diff c 3034 (9 * 3034 - 1) = 2 :=
  excluded k21_first k21_meet (by unfold diff; rw [k21_odd.1, k21_odd.2]; norm_num)

theorem k117_first : ∀ i < 121, shortcutStep^[i] 16858 ≠ shortcutStep^[i] (9 * 16858 - 1) := by
  decide +kernel
theorem k117_phase : shortcutStep^[121] 16858 = 1 ∧ shortcutStep^[121] (9 * 16858 - 1) = 2 := by
  decide +kernel

/-- k = 117: opposite phase at clock 121, never meets at the same clock. -/
theorem k117_never : ∀ c, shortcutStep^[c] 16858 ≠ shortcutStep^[c] (9 * 16858 - 1) :=
  never k117_first k117_phase.1 k117_phase.2

theorem k277_first : ∀ i < 103, shortcutStep^[i] 39898 ≠ shortcutStep^[i] (9 * 39898 - 1) := by
  decide +kernel
theorem k277_meet : shortcutStep^[103] 39898 = shortcutStep^[103] (9 * 39898 - 1) := by decide +kernel

/-- k = 277: first meet at clock 103 with difference `58 − 56 = 2`. -/
theorem k277_diff : odd 103 39898 = 58 ∧ odd 103 (9 * 39898 - 1) = 56 ∧
    diff 103 39898 (9 * 39898 - 1) = 2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold diff; rw [show odd 103 39898 = 58 by decide +kernel,
    show odd 103 (9 * 39898 - 1) = 56 by decide +kernel]; norm_num

end CollatzConjecture.K21PermanentExclusion
