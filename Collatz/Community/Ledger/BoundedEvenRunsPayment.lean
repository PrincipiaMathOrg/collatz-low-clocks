import Collatz.Community.Ledger.ShortcutBasics

/-!
# Bounded even runs on S: the direct payment at clock `n = 3 (a + b)` (n-0aa4d8554e)

Part lean-11fb2192e4e6, payment half. Write `X = 3 ^ (h + 2) * w - 1`, `a = h / 3`,
`b = 2 * h / 15`, `N = a + b`, and `y_j = T^(3 j) X`. Each triple of steps with exactly one odd
step sends `y` to `(3 y + c) / 8` with `c ∈ {1, 2, 4}`; the prescribed prefix `(001)^a` is the
congruence `2 ^ (3 a) ∣ 5 X - 4` and gives `c = 4` on its own. Hence
`5 * 8 ^ j * y_j ≤ 5 * 3 ^ j * X + 4 * 8 ^ j`, and the exponent budget
`27 * 196609 * 3 ^ (N + h + 2) ≤ 2 ^ (3 N + 3 + h)` (induction on `h` in steps of 15:
`N` grows by 7 and `3 ^ 22 < 2 ^ 36`) gives `196609 * T^(3N) X ≤ 10 + 144 k`.

Not here: survival of the third source and the shifted-arm synchronization.
-/

namespace CollatzConjecture.BoundedEvenRunsPayment

open Function

/-- One triple with exactly one odd step, at position 3, 2 or 1: `8 T^3 y = 3 y + c`. -/
def OneOddTriple (y : ℕ) : Prop :=
  8 * shortcutStep^[3] y = 3 * y + 4 ∨ 8 * shortcutStep^[3] y = 3 * y + 2 ∨
    8 * shortcutStep^[3] y = 3 * y + 1

/-- The prescribed prefix: `5 y_j = 4 + 3 ^ j 8 ^ (a - j) y` for `j ≤ a`. -/
theorem prefix_form {X a y : ℕ} (hX : 5 * X = 4 + 8 ^ a * y) :
    ∀ j, j ≤ a → 5 * shortcutStep^[3 * j] X = 4 + 3 ^ j * 8 ^ (a - j) * y := by
  intro j
  induction j with
  | zero => intro _; simpa using hX
  | succ j ih =>
    intro hj
    have p := ih (by omega)
    set D := 3 ^ j * 8 ^ (a - j - 1) * y
    have e8 : 3 ^ j * 8 ^ (a - j) * y = 8 * D := by
      rw [show a - j = (a - j - 1) + 1 by omega, pow_succ]; ring
    rw [e8] at p
    set Y := shortcutStep^[3 * j] X
    have hY : Y = 8 * (Y / 8) + 4 := by omega
    set e := Y / 8
    have t3 : shortcutStep^[3] Y = 3 * e + 2 := by
      rw [hY, show 8 * e + 4 = 2 * (2 * (2 * e + 1)) by ring]
      simp only [iterate_succ_apply, iterate_zero_apply, shortcutStep_two_mul,
        shortcutStep_two_mul_add_one]
    rw [show 3 * (j + 1) = 3 + 3 * j by ring, iterate_add_apply, t3,
      show a - (j + 1) = a - j - 1 by omega, pow_succ]
    have : 5 * e + 2 = D := by omega
    have e3 : 3 ^ j * 3 * 8 ^ (a - j - 1) * y = 3 * D := by simp only [D]; ring
    rw [e3]; omega

/-- The prefix triples have `c = 4`. -/
theorem prefix_triple {X a y : ℕ} (hX : 5 * X = 4 + 8 ^ a * y) {j : ℕ} (hj : j < a) :
    8 * shortcutStep^[3] (shortcutStep^[3 * j] X) = 3 * shortcutStep^[3 * j] X + 4 := by
  have p := prefix_form hX j hj.le
  set D := 3 ^ j * 8 ^ (a - j - 1) * y
  have e8 : 3 ^ j * 8 ^ (a - j) * y = 8 * D := by
    rw [show a - j = (a - j - 1) + 1 by omega, pow_succ]; ring
  rw [e8] at p
  set Y := shortcutStep^[3 * j] X
  have hY : Y = 8 * (Y / 8) + 4 := by omega
  set e := Y / 8
  have t3 : shortcutStep^[3] Y = 3 * e + 2 := by
    rw [hY, show 8 * e + 4 = 2 * (2 * (2 * e + 1)) by ring]
    simp only [iterate_succ_apply, iterate_zero_apply, shortcutStep_two_mul,
      shortcutStep_two_mul_add_one]
  rw [t3]; omega

/-- Growth along triples with `8 T^3 y ≤ 3 y + 4`. -/
theorem growth {X N : ℕ}
    (tr : ∀ j < N, 8 * shortcutStep^[3] (shortcutStep^[3 * j] X)
      ≤ 3 * shortcutStep^[3 * j] X + 4) :
    ∀ j, j ≤ N → 5 * 8 ^ j * shortcutStep^[3 * j] X ≤ 5 * 3 ^ j * X + 4 * 8 ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have p := ih (by omega)
    have t := tr j (by omega)
    rw [show 3 * (j + 1) = 3 + 3 * j by ring, iterate_add_apply]
    set Y := shortcutStep^[3 * j] X
    set Y' := shortcutStep^[3] Y
    have q : 5 * 8 ^ j * (8 * Y') ≤ 5 * 8 ^ j * (3 * Y + 4) := Nat.mul_le_mul_left _ t
    calc 5 * 8 ^ (j + 1) * Y' = 5 * 8 ^ j * (8 * Y') := by ring
      _ ≤ 5 * 8 ^ j * (3 * Y + 4) := q
      _ = 3 * (5 * 8 ^ j * Y) + 20 * 8 ^ j := by ring
      _ ≤ 3 * (5 * 3 ^ j * X + 4 * 8 ^ j) + 20 * 8 ^ j := by omega
      _ = 5 * 3 ^ (j + 1) * X + 4 * 8 ^ (j + 1) := by ring

/-- One step of the budget induction: `h ↦ h + 15` multiplies the left side by `3 ^ 22` and the
right side by `2 ^ 36`. -/
theorem budget_step (H : ℕ)
    (p : 27 * 196609 * 3 ^ (H / 3 + 2 * H / 15 + H + 2)
      ≤ 2 ^ (3 * (H / 3 + 2 * H / 15) + 3 + H)) :
    27 * 196609 * 3 ^ ((H + 15) / 3 + 2 * (H + 15) / 15 + (H + 15) + 2)
      ≤ 2 ^ (3 * ((H + 15) / 3 + 2 * (H + 15) / 15) + 3 + (H + 15)) := by
  have i5 : (H + 15) / 3 = H / 3 + 5 := by omega
  have j2 : 2 * (H + 15) / 15 = 2 * H / 15 + 2 := by omega
  have e1 : (H + 15) / 3 + 2 * (H + 15) / 15 + (H + 15) + 2
      = (H / 3 + 2 * H / 15 + H + 2) + 22 := by rw [i5, j2]; ring
  have e2 : 3 * ((H + 15) / 3 + 2 * (H + 15) / 15) + 3 + (H + 15)
      = (3 * (H / 3 + 2 * H / 15) + 3 + H) + 36 := by rw [i5, j2]; ring
  rw [e1, e2]
  generalize H / 3 + 2 * H / 15 + H + 2 = A at p ⊢
  generalize 3 * (H / 3 + 2 * H / 15) + 3 + H = B at p ⊢
  have c : (3 : ℕ) ^ 22 ≤ 2 ^ 36 := by norm_num
  calc 27 * 196609 * 3 ^ (A + 22) = (27 * 196609 * 3 ^ A) * 3 ^ 22 := by rw [pow_add]; ring
    _ ≤ 2 ^ B * 2 ^ 36 := Nat.mul_le_mul p c
    _ = 2 ^ (B + 36) := by rw [pow_add]

set_option exponentiation.threshold 1100 in
/-- The budget at the fifteen base heights `400 ≤ h < 415`. -/
theorem budget_base {h : ℕ} (h1 : 400 ≤ h) (h2 : h < 415) :
    27 * 196609 * 3 ^ (h / 3 + 2 * h / 15 + h + 2) ≤ 2 ^ (3 * (h / 3 + 2 * h / 15) + 3 + h) := by
  interval_cases h <;> norm_num

/-- The exponent budget, for every `h ≥ 400`. -/
theorem budget {h : ℕ} (hh : 400 ≤ h) :
    27 * 196609 * 3 ^ (h / 3 + 2 * h / 15 + h + 2) ≤ 2 ^ (3 * (h / 3 + 2 * h / 15) + 3 + h) := by
  have step : ∀ q, ∀ h0, 400 ≤ h0 → h0 < 415 →
      27 * 196609 * 3 ^ ((h0 + 15 * q) / 3 + 2 * (h0 + 15 * q) / 15 + (h0 + 15 * q) + 2)
        ≤ 2 ^ (3 * ((h0 + 15 * q) / 3 + 2 * (h0 + 15 * q) / 15) + 3 + (h0 + 15 * q)) := by
    intro q
    induction q with
    | zero => intro h0 h1 h2; simpa using budget_base h1 h2
    | succ q ih =>
      intro h0 h1 h2
      have := budget_step (h0 + 15 * q) (ih h0 h1 h2)
      rwa [show h0 + 15 * q + 15 = h0 + 15 * (q + 1) by ring] at this
  have := step ((h - 400) / 15) (400 + (h - 400) % 15) (by omega) (by omega)
  rwa [show 400 + (h - 400) % 15 + 15 * ((h - 400) / 15) = h by omega] at this

/-- **Payment** at clock `3 N`, under any triple bound `8 T^3 y ≤ 3 y + 4`. -/
theorem payment_of_le {h w k : ℕ} (hh : 400 ≤ h) (hv : 2 ^ h * w = 17 + 243 * k)
    (tr : ∀ j < h / 3 + 2 * h / 15,
      8 * shortcutStep^[3] (shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1))
        ≤ 3 * shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1) + 4) :
    196609 * shortcutStep^[3 * (h / 3 + 2 * h / 15)] (3 ^ (h + 2) * w - 1) ≤ 10 + 144 * k := by
  set N := h / 3 + 2 * h / 15
  set X := 3 ^ (h + 2) * w - 1
  have g := growth tr N le_rfl
  set Y := shortcutStep^[3 * N] X
  have bud := budget hh
  have wpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp at hv; omega
    · exact hw
  have hXle : X ≤ 3 ^ (h + 2) * w := Nat.sub_le _ _
  have big : 2 ^ 25 ≤ 2 ^ h * w :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ wpos)
  have C1 : 27 * 196609 * (5 * 3 ^ N * X) ≤ 5 * (8 * 8 ^ N * 2 ^ h) * w := by
    have : 27 * 196609 * 3 ^ (N + h + 2) ≤ 8 * 8 ^ N * 2 ^ h := by
      calc _ ≤ 2 ^ (3 * N + 3 + h) := bud
        _ = 8 * 8 ^ N * 2 ^ h := by
          rw [pow_add, pow_add, pow_mul]; norm_num; ring
    calc 27 * 196609 * (5 * 3 ^ N * X) ≤ 27 * 196609 * (5 * 3 ^ N * (3 ^ (h + 2) * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXle)
      _ = 5 * (27 * 196609 * 3 ^ (N + h + 2)) * w := by rw [pow_add, pow_add]; ring
      _ ≤ 5 * (8 * 8 ^ N * 2 ^ h) * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  have C2 : (27 * 196609 * 4 + 10) * 8 ^ N ≤ 40 * 8 ^ N * (2 ^ h * w) := by
    have : 27 * 196609 * 4 + 10 ≤ 40 * (2 ^ h * w) := by
      have : (27 * 196609 * 4 + 10 : ℕ) ≤ 40 * 2 ^ 25 := by norm_num
      omega
    nlinarith [(by positivity : 0 < 8 ^ N)]
  have key : 135 * 8 ^ N * (196609 * Y) ≤ 135 * 8 ^ N * (10 + 144 * k) := by
    have g' : 27 * 196609 * (5 * 8 ^ N * Y) ≤ 27 * 196609 * (5 * 3 ^ N * X + 4 * 8 ^ N) :=
      Nat.mul_le_mul_left _ g
    have e27 : 27 * (10 + 144 * k) + 2 = 16 * (2 ^ h * w) := by omega
    have r1 : 135 * 8 ^ N * (10 + 144 * k) + 10 * 8 ^ N = 80 * 8 ^ N * (2 ^ h * w) := by
      calc 135 * 8 ^ N * (10 + 144 * k) + 10 * 8 ^ N
          = 5 * 8 ^ N * (27 * (10 + 144 * k) + 2) := by ring
        _ = 5 * 8 ^ N * (16 * (2 ^ h * w)) := by rw [e27]
        _ = _ := by ring
    nlinarith [C1, C2, g', r1]
  exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- **Payment** for the note's family: prefix `(001)^a` as `5 X = 4 + 8 ^ a y`, then `b`
free triples, each with exactly one odd step. -/
theorem payment {h w k y : ℕ} (hh : 400 ≤ h) (hv : 2 ^ h * w = 17 + 243 * k)
    (pre : 5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y)
    (free : ∀ j, h / 3 ≤ j → j < h / 3 + 2 * h / 15 →
      OneOddTriple (shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1))) :
    196609 * shortcutStep^[3 * (h / 3 + 2 * h / 15)] (3 ^ (h + 2) * w - 1) ≤ 10 + 144 * k := by
  apply payment_of_le hh hv
  intro j hj
  rcases lt_or_ge j (h / 3) with hja | hja
  · exact (prefix_triple pre hja).le
  · rcases free j hja hj with e | e | e <;> omega

#print axioms payment

end CollatzConjecture.BoundedEvenRunsPayment
