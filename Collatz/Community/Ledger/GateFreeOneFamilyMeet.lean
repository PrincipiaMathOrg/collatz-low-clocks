import Collatz.Ledger.MixedResiduesMore

/-!
# Gate-free meetings on the one family `B = 10 + 144 k`

For `Q P b := P b ↔ P (9b - 1)` and any `shortcutStep`-invariant `P`:

* `meet_progression` (general): if `T^m c = T^m (9c - 1)` and the odd counts satisfy
  `o_m(c) = o_m(9c - 1) + 2`, then `Q P (c + 2^m · a · t)` for every multiplier `a` and every `t`.
  (The two arms gain `3^{o+2}·a·t` and `3^{o}·9a·t`, which agree.)
* `cell_1239`: for every `t`, with `k = 1239 + 2048 t`, `Q P (10 + 144 k)`.
  Here `B = 178426 + 2^15·9 t`; both arms meet after 15 shortcut steps at `11909 + 19683 t`,
  with odd counts 7 and 5 (`run_1239`).  The parity words of the two arms are
  `HOHHOOOOHOHHOHH` and `OHOOOHHHHHHHHHO`.
* `endpoint_1239`: the staged form `(19683 k + 2395)/512 = 47636 + 78732 t` of
  `GateFreeCellCore` is exactly `4·(11909 + 19683 t)`, i.e. four inverse halvings above the
  common endpoint.

No helper, no price, no rank hypothesis: the statement is unconditional for every invariant `P`.
-/

namespace CollatzConjecture.GateFreeOneFamilyMeet

/-- Number of odd letters in the first `m` shortcut steps from `c`. -/
def oddc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, c => (if c % 2 = 1 then 1 else 0) + oddc m (shortcutStep c)

theorem step_even_add (c s : ℕ) (hc : c % 2 = 0) :
    shortcutStep (c + 2*s) = shortcutStep c + s := by
  unfold shortcutStep; split <;> split <;> first | omega | (simp_all [Nat.even_iff])

theorem step_odd_add (c s : ℕ) (hc : c % 2 = 1) :
    shortcutStep (c + 2*s) = shortcutStep c + 3*s := by
  unfold shortcutStep; split <;> split <;> first | omega | (simp_all [Nat.even_iff])

/-- Affine run: `m` shortcut steps on `c + 2^m t` follow the steps of `c`. -/
theorem iterate_affine (m : ℕ) : ∀ c t : ℕ,
    shortcutStep^[m] (c + 2^m*t) = shortcutStep^[m] c + 3^(oddc m c)*t := by
  induction m with
  | zero => intro c t; simp [oddc]
  | succ m ih =>
    intro c t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : c + 2^(m+1)*t = c + 2*(2^m*t) := by ring
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · rw [step_even_add c _ hc, ih]
      simp [oddc, hc]
    · rw [step_odd_add c _ hc, show 3*(2^m*t) = 2^m*(3*t) by ring, ih]
      simp only [oddc, hc, ↓reduceIte]
      rw [pow_add, pow_one]; ring

variable {P : ℕ → Prop}

theorem invariant_iterate (hp : ∀ n, P n ↔ P (shortcutStep n)) (m n : ℕ) :
    P n ↔ P (shortcutStep^[m] n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ← ih]; exact hp n

/-- General gate-free meeting on a progression with arbitrary multiplier `a`. -/
theorem meet_progression (hp : ∀ n, P n ↔ P (shortcutStep n)) {m c : ℕ} (hc : 1 ≤ c)
    (h1 : shortcutStep^[m] c = shortcutStep^[m] (9*c-1))
    (h2 : oddc m c = oddc m (9*c-1) + 2) (a t : ℕ) :
    P (c + 2^m*(a*t)) ↔ P (9*(c + 2^m*(a*t)) - 1) := by
  have e : 9*(c + 2^m*(a*t)) - 1 = (9*c-1) + 2^m*(9*a*t) := by
    have : 2^m*(9*a*t) = 9*(2^m*(a*t)) := by ring
    rw [this]
    generalize 2^m*(a*t) = X
    omega
  rw [e, invariant_iterate hp m, invariant_iterate hp m ((9*c-1) + 2^m*(9*a*t)),
    iterate_affine, iterate_affine, h1, h2,
    show (3:ℕ)^(oddc m (9*c-1) + 2)*(a*t) = 3^(oddc m (9*c-1))*(9*a*t) by ring]

/-- The 15-step run of the cell `k ≡ 1239 (mod 2048)`. -/
theorem run_1239 : shortcutStep^[15] 178426 = 11909 ∧ shortcutStep^[15] 1605833 = 11909 ∧
    oddc 15 178426 = 7 ∧ oddc 15 1605833 = 5 := by decide

/-- Gate-free cell `k ≡ 1239 (mod 2048)`: `Q P (B k)` for every invariant `P`. -/
theorem cell_1239 (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (10 + 144*(1239 + 2048*t)) ↔ P (9*(10 + 144*(1239 + 2048*t)) - 1) := by
  obtain ⟨a1, a2, o1, o2⟩ := run_1239
  have e : 10 + 144*(1239 + 2048*t) = 178426 + 2^15*(9*t) := by ring
  rw [e]
  exact meet_progression hp (by norm_num) (by rw [a1, a2]) (by rw [o1, o2]) 9 t

/-- The common endpoint on the cell: both arms reach `11909 + 19683 t` after 15 steps. -/
theorem meet_1239 (t : ℕ) :
    shortcutStep^[15] (10 + 144*(1239 + 2048*t)) = 11909 + 19683*t ∧
    shortcutStep^[15] (9*(10 + 144*(1239 + 2048*t)) - 1) = 11909 + 19683*t := by
  obtain ⟨a1, a2, o1, o2⟩ := run_1239
  have e1 : 10 + 144*(1239 + 2048*t) = 178426 + 2^15*(9*t) := by ring
  have e2 : 9*(10 + 144*(1239 + 2048*t)) - 1 = 1605833 + 2^15*(81*t) := by omega
  rw [e2, e1, iterate_affine, iterate_affine, a1, a2, o1, o2]
  constructor <;> ring

/-- The staged endpoint `(19683 k + 2395)/512` is four halvings above the common endpoint. -/
theorem endpoint_1239 (t : ℕ) :
    (19683*(1239 + 2048*t) + 2395)/512 = 4*(11909 + 19683*t) := by omega

end CollatzConjecture.GateFreeOneFamilyMeet
#print axioms CollatzConjecture.GateFreeOneFamilyMeet.cell_1239
#print axioms CollatzConjecture.GateFreeOneFamilyMeet.meet_1239
