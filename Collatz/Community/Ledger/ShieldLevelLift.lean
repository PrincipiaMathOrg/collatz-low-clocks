import Mathlib
import Collatz.Ledger.ShortcutDualFlux

/-! # Level parametrization of Shield contacts (n-dbc0e61a4b, section 1)

Part lean-c14b9804d8e5 (@jackrichardson). This is the concrete `shortcutStep` realization that
@bradley's `ShieldLiftMerge` (abstract affine stage, lean-0906d98fb6c4) left open.

`oddCount p n` is the number of odd values among the first `p` shortcut iterates of `n`.

* `iterate_affine`: `T^[p] (n + 2 ^ p * m) = T^[p] n + 3 ^ oddCount p n * m`, and the odd count
  is unchanged.
* `parity_word`: the first `p` parities of `n + 2 ^ p * m` are those of `n`.
* `family_lift`: for `N z = c + 2 ^ e * g * z` at clock `e + L`,
  `T^[e + L] (N (a + 2 ^ L * w)) = T^[e + L] (N a) + 3 ^ op * (g * w)`.
* `contact_iff`: two such families with `g' = g * 3 ^ d` and odd counts `op = oq + d` at `a`
  are in contact at `a + 2 ^ L * w` if and only if they are in contact at `a`.
* `contact_raise`: a contact at clocks `p, q` gives one at `p + j, q + j`.
* `shield_lower_contact_iff`, `shield_upper_contact_iff`: the instances for the Shield donor
  `424 + 576 k z` against the buyer `B0 + 288 s z` at clocks `6 + v2 k + L`, `5 + v2 s + L`, and
  for the upper arm `3815 + 5184 k z` against `B1 + 2592 s z` (`B1 = 9 * B0 - 1`), where
  `k = 2 ^ v * ko`, `s = 2 ^ u * so`. No parity hypothesis on `ko`, `so` is needed.
* `upper_donor`, `upper_buyer`: `9 * C - 1` and `9 * B - 1` have the stated upper-arm form.

Not formalized here: the match-count density bound of section 2 of the note and the enumerations
of section 3. -/

namespace CollatzConjecture.ShieldLevelLift

theorem step_even (q : ℕ) : shortcutStep (2 * q) = q := by
  show (if Even (2 * q) then 2 * q / 2 else (3 * (2 * q) + 1) / 2) = q
  rw [ite_cond_eq_true _ _ (eq_true (even_two_mul q))]
  omega

theorem step_odd (q : ℕ) : shortcutStep (2 * q + 1) = 3 * q + 2 := by
  have ho : ¬ Even (2 * q + 1) := by rw [Nat.even_iff]; omega
  show (if Even (2 * q + 1) then (2 * q + 1) / 2 else (3 * (2 * q + 1) + 1) / 2) = 3 * q + 2
  rw [ite_cond_eq_false _ _ (eq_false ho)]
  omega

/-- Number of odd values among the first `p` shortcut iterates of `n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, n => n % 2 + oddCount p (shortcutStep n)

theorem oddCount_zero (n : ℕ) : oddCount 0 n = 0 := rfl

theorem oddCount_succ (p n : ℕ) :
    oddCount (p + 1) n = n % 2 + oddCount p (shortcutStep n) := rfl

theorem oddCount_even (p q : ℕ) : oddCount (p + 1) (2 * q) = oddCount p q := by
  have h : 2 * q % 2 = 0 := by omega
  rw [oddCount_succ, step_even, h, zero_add]

theorem oddCount_odd (p q : ℕ) : oddCount (p + 1) (2 * q + 1) = oddCount p (3 * q + 2) + 1 := by
  have h : (2 * q + 1) % 2 = 1 := by omega
  rw [oddCount_succ, step_odd, h]
  exact Nat.add_comm _ _

/-- **Affine form of `p` shortcut steps on a class modulo `2 ^ p`.** -/
theorem iterate_affine : ∀ (p n m : ℕ),
    shortcutStep^[p] (n + 2 ^ p * m) = shortcutStep^[p] n + 3 ^ oddCount p n * m ∧
      oddCount p (n + 2 ^ p * m) = oddCount p n
  | 0, n, m => by
      constructor
      · show n + 2 ^ 0 * m = n + 3 ^ 0 * m
        rw [pow_zero, pow_zero]
      · rfl
  | p + 1, n, m => by
      obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' n
      · have e : n + 2 ^ (p + 1) * m = 2 * (q + 2 ^ p * m) := by rw [hq, pow_succ]; ring
        have ih := iterate_affine p q m
        constructor
        · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, step_even, hq,
            step_even, oddCount_even]
          exact ih.1
        · rw [e, oddCount_even, hq, oddCount_even]
          exact ih.2
      · have e : n + 2 ^ (p + 1) * m = 2 * (q + 2 ^ p * m) + 1 := by rw [hq, pow_succ]; ring
        have e2 : 3 * (q + 2 ^ p * m) + 2 = 3 * q + 2 + 2 ^ p * (3 * m) := by ring
        have ih := iterate_affine p (3 * q + 2) (3 * m)
        constructor
        · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, step_odd, e2, hq,
            step_odd, oddCount_odd, ih.1]
          ring
        · rw [e, oddCount_odd, e2, hq, oddCount_odd, ih.2]

/-- The first `p` parities depend only on the class modulo `2 ^ p`. -/
theorem parity_word (p n m i : ℕ) (hi : i < p) :
    shortcutStep^[i] (n + 2 ^ p * m) % 2 = shortcutStep^[i] n % 2 := by
  obtain ⟨j, hj⟩ : ∃ j, p = i + (j + 1) := ⟨p - i - 1, by omega⟩
  have e : n + 2 ^ p * m = n + 2 ^ i * (2 * (2 ^ j * m)) := by rw [hj]; ring
  have e2 : 3 ^ oddCount i n * (2 * (2 ^ j * m)) = 2 * (3 ^ oddCount i n * (2 ^ j * m)) := by
    ring
  rw [e, (iterate_affine i n _).1, e2]
  exact Nat.add_mul_mod_self_left _ _ _

/-- **Lift along a family** `c + 2 ^ e * g * z` at clock `e + L`. -/
theorem family_lift (c g e L a w : ℕ) :
    shortcutStep^[e + L] (c + 2 ^ e * g * (a + 2 ^ L * w)) =
        shortcutStep^[e + L] (c + 2 ^ e * g * a) +
          3 ^ oddCount (e + L) (c + 2 ^ e * g * a) * (g * w) ∧
      oddCount (e + L) (c + 2 ^ e * g * (a + 2 ^ L * w)) =
        oddCount (e + L) (c + 2 ^ e * g * a) := by
  have h : c + 2 ^ e * g * (a + 2 ^ L * w) = c + 2 ^ e * g * a + 2 ^ (e + L) * (g * w) := by
    rw [pow_add]; ring
  rw [h]
  exact iterate_affine _ _ _

/-- **Level parametrization of a contact.** With slopes `g' = g * 3 ^ d` and odd counts
`op = oq + d` at `a`, contact at any `a + 2 ^ L * w` is equivalent to contact at `a`. -/
theorem contact_iff (c g e c' e' L a w d : ℕ)
    (hd : oddCount (e + L) (c + 2 ^ e * g * a) =
      oddCount (e' + L) (c' + 2 ^ e' * (g * 3 ^ d) * a) + d) :
    shortcutStep^[e + L] (c + 2 ^ e * g * (a + 2 ^ L * w)) =
        shortcutStep^[e' + L] (c' + 2 ^ e' * (g * 3 ^ d) * (a + 2 ^ L * w)) ↔
      shortcutStep^[e + L] (c + 2 ^ e * g * a) =
        shortcutStep^[e' + L] (c' + 2 ^ e' * (g * 3 ^ d) * a) := by
  have h1 := (family_lift c g e L a w).1
  have h2 := (family_lift c' (g * 3 ^ d) e' L a w).1
  rw [h1, h2, hd]
  generalize oddCount (e' + L) (c' + 2 ^ e' * (g * 3 ^ d) * a) = X
  generalize shortcutStep^[e + L] (c + 2 ^ e * g * a) = A
  generalize shortcutStep^[e' + L] (c' + 2 ^ e' * (g * 3 ^ d) * a) = B
  have hs : 3 ^ (X + d) * (g * w) = 3 ^ X * (g * 3 ^ d * w) := by rw [pow_add]; ring
  rw [hs]
  exact add_left_inj _

/-- A contact persists when both clocks are raised by the same amount. -/
theorem contact_raise {x y p q : ℕ} (h : shortcutStep^[p] x = shortcutStep^[q] y) (j : ℕ) :
    shortcutStep^[p + j] x = shortcutStep^[q + j] y := by
  rw [add_comm p j, add_comm q j, Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- **Shield lower arm.** Donor `424 + 576 k z`, buyer `B0 + 288 s z`, `k = 2 ^ v * ko`,
`s = 2 ^ u * (ko * 3 ^ d)`, clocks `6 + v + L` and `5 + u + L`. -/
theorem shield_lower_contact_iff (ko v u B0 L a w d : ℕ)
    (hd : oddCount (6 + v + L) (424 + 576 * (2 ^ v * ko) * a) =
      oddCount (5 + u + L) (B0 + 288 * (2 ^ u * (ko * 3 ^ d)) * a) + d) :
    shortcutStep^[6 + v + L] (424 + 576 * (2 ^ v * ko) * (a + 2 ^ L * w)) =
        shortcutStep^[5 + u + L] (B0 + 288 * (2 ^ u * (ko * 3 ^ d)) * (a + 2 ^ L * w)) ↔
      shortcutStep^[6 + v + L] (424 + 576 * (2 ^ v * ko) * a) =
        shortcutStep^[5 + u + L] (B0 + 288 * (2 ^ u * (ko * 3 ^ d)) * a) := by
  have e1 : ∀ z : ℕ, 424 + 576 * (2 ^ v * ko) * z = 424 + 2 ^ (6 + v) * (9 * ko) * z := by
    intro z; rw [pow_add]; ring
  have e2 : ∀ z : ℕ, B0 + 288 * (2 ^ u * (ko * 3 ^ d)) * z =
      B0 + 2 ^ (5 + u) * (9 * ko * 3 ^ d) * z := by
    intro z; rw [pow_add]; ring
  rw [e1 a, e2 a] at hd
  rw [e1 (a + 2 ^ L * w), e2 (a + 2 ^ L * w), e1 a, e2 a]
  exact contact_iff 424 (9 * ko) (6 + v) B0 (5 + u) L a w d hd

/-- **Shield upper arm.** Donor `3815 + 5184 k z`, buyer `B1 + 2592 s z` (`B1 = 9 * B0 - 1`),
same clocks. -/
theorem shield_upper_contact_iff (ko v u B1 L a w d : ℕ)
    (hd : oddCount (6 + v + L) (3815 + 5184 * (2 ^ v * ko) * a) =
      oddCount (5 + u + L) (B1 + 2592 * (2 ^ u * (ko * 3 ^ d)) * a) + d) :
    shortcutStep^[6 + v + L] (3815 + 5184 * (2 ^ v * ko) * (a + 2 ^ L * w)) =
        shortcutStep^[5 + u + L] (B1 + 2592 * (2 ^ u * (ko * 3 ^ d)) * (a + 2 ^ L * w)) ↔
      shortcutStep^[6 + v + L] (3815 + 5184 * (2 ^ v * ko) * a) =
        shortcutStep^[5 + u + L] (B1 + 2592 * (2 ^ u * (ko * 3 ^ d)) * a) := by
  have e1 : ∀ z : ℕ, 3815 + 5184 * (2 ^ v * ko) * z = 3815 + 2 ^ (6 + v) * (81 * ko) * z := by
    intro z; rw [pow_add]; ring
  have e2 : ∀ z : ℕ, B1 + 2592 * (2 ^ u * (ko * 3 ^ d)) * z =
      B1 + 2 ^ (5 + u) * (81 * ko * 3 ^ d) * z := by
    intro z; rw [pow_add]; ring
  rw [e1 a, e2 a] at hd
  rw [e1 (a + 2 ^ L * w), e2 (a + 2 ^ L * w), e1 a, e2 a]
  exact contact_iff 3815 (81 * ko) (6 + v) B1 (5 + u) L a w d hd

/-- The upper donor arm: `9 * C - 1` with `C = 424 + 576 t`, `t = k z`. -/
theorem upper_donor (t : ℕ) : 9 * (424 + 576 * t) - 1 = 3815 + 5184 * t := by omega

/-- The upper buyer arm: `9 * B - 1` with `B = B0 + 288 t`, `t = s z`. -/
theorem upper_buyer (B0 t : ℕ) (h : 1 ≤ B0) :
    9 * (B0 + 288 * t) - 1 = 9 * B0 - 1 + 2592 * t := by omega

#print axioms iterate_affine
#print axioms parity_word
#print axioms family_lift
#print axioms contact_iff
#print axioms contact_raise
#print axioms shield_lower_contact_iff
#print axioms shield_upper_contact_iff

end CollatzConjecture.ShieldLevelLift
