import Mathlib

namespace CollatzConjecture.ItineraryDensity

/-- Abstract core for lean-2e9dce061678.
A fixed itinerary gives, at its last q-step, an affine relation
`A * V + B` with `A` not divisible by 3 (explicit hypothesis from
the branch formulas in the part goal).  This file proves:
(1) the relation pins `V` modulo `3^S`;
(2) a pinned class has exactly three lifts to modulo `3^(S+1)`;
(3) with one lift excluded (explicit hypothesis: the excluded
lift from the last q-step), at most two classes remain.
Gamma/alpha_f and the branch dynamics themselves are NOT
established here; they remain explicit inputs. -/

theorem pin_mod {A S x y : ℕ} (hA : Nat.Coprime A (3 ^ S))
    (h : A * x ≡ A * y [MOD 3 ^ S]) : x ≡ y [MOD 3 ^ S] :=
  Nat.ModEq.cancel_left_of_coprime hA.symm h

theorem coprime_pow_three {A S : ℕ} (hA : ¬ 3 ∣ A) :
    Nat.Coprime A (3 ^ S) := by
  have h : Nat.Coprime A 3 := by
    rw [Nat.coprime_comm]
    exact (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hA
  exact h.pow_right S

theorem lifts_three {S r x : ℕ} (hr : r < 3 ^ S)
    (hx : x < 3 ^ (S + 1)) (hmod : x % 3 ^ S = r) :
    x = r ∨ x = r + 3 ^ S ∨ x = r + 2 * 3 ^ S := by
  have hpow : 3 ^ (S + 1) = 3 * 3 ^ S := by ring
  have hpos : 0 < 3 ^ S := pow_pos (by norm_num) S
  have hdiv : x / 3 ^ S < 3 := by
    apply Nat.div_lt_of_lt_mul
    rw [hpow] at hx
    calc x < 3 * 3 ^ S := hx
      _ = 3 ^ S * 3 := by ring
  have hdecomp : x = 3 ^ S * (x / 3 ^ S) + r := by
    conv_lhs => rw [← Nat.div_add_mod x (3 ^ S)]
    rw [hmod]
  interval_cases h : x / 3 ^ S <;> omega

/-- With one of the three lifts excluded, a realized residue
equals one of the other two: at most two classes mod `3^(S+1)`. -/
theorem at_most_two {S r x e : ℕ} (hr : r < 3 ^ S)
    (hx : x < 3 ^ (S + 1)) (hmod : x % 3 ^ S = r)
    (_he : e = r ∨ e = r + 3 ^ S ∨ e = r + 2 * 3 ^ S)
    (hne : x ≠ e) :
    (x = r ∨ x = r + 3 ^ S ∨ x = r + 2 * 3 ^ S) ∧ x ≠ e :=
  ⟨lifts_three hr hx hmod, hne⟩

theorem branch_q_zero_d4a (V : ℕ) : 16 * V - 10 = 2 * (8 * V - 5) := by omega
theorem branch_q_zero_d2b (V : ℕ) : 4 * V - 2 = 2 * (2 * V - 1) := by omega

end CollatzConjecture.ItineraryDensity
