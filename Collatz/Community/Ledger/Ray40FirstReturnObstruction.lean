import Collatz.Community.Ledger.SameParityTwoAdicDescent

/-!
# Ray-40 bounded first-return obstruction on `x ≡ 1 (mod 2^H)` (part lean-609345ef3f03)

Let `x = 1 + 2^H w` with `w ≥ 71` and `U y = 9y - 1`. Within the first `H` shortcut steps (`T`) the orbits
of `x`, `U x` and their `U`-images never coincide:

* `first_ne`: `T^i x ≠ T^j (U x)` for all `i, j ≤ H`;
* `second_ne`: `T^j (U x) ≠ U (T^i x)` for all `i, j ≤ H` except `i = j = 0`;
* `third_ne`: `T^i x ≠ U (T^j (U x))` for all `i, j ≤ H`.

**Proof.** `one_iter`: `T^i (1 + 2^i m) = (1 + i%2) + 3^⌈i/2⌉ m` (the orbit `1 → 2 → 1`), and
`eight_iter`: `T^j (8 + 2^j m) = d8 j + 3^((j-2)/2) m` (the orbit `8 → 4 → 2 → 1 → 2 …`). So every
point in question is `c + 3^a 2^b w` with an intercept `1 ≤ c ≤ 71`. Two such points with different
slopes differ by at least `w - 70 > 0` (`sep`); equal slopes force equal exponents (`inj23`), hence equal
clocks, and the intercepts then differ in every case except `i = j = 0` of the second comparison.
`w ≥ 71` is sharp for this argument: the largest intercept gap is `71 - 1 = 70` (`U` of `T^j(U x) = 8 + …`).
-/

namespace CollatzConjecture.Ray40FirstReturnObstruction
open Function SameParityTwoAdicDescent

/-- The orbit of `1` plus a multiple of `2^i`. -/
theorem one_iter : ∀ i m : ℕ, shortcutStep^[i] (1 + 2^i*m) = (1 + i%2) + 3^((i+1)/2) * m := by
  intro i
  induction i with
  | zero => intro m; simp
  | succ i ih =>
    intro m
    rw [show 1 + 2^(i+1)*m = 1 + 2^i*(2*m) by ring, iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [show (i+1+1)/2 = (i+1)/2+1 by omega, pow_succ]
      generalize 3^((i+1)/2) = P
      rw [show 1 + i%2 + P*(2*m) = 1 + 2*(P*m) by rw [h]; ring]
      rw [step_odd (by omega), show P*3*m = 3*(P*m) by ring]
      omega
    · rw [show (i+1+1)/2 = (i+1)/2 by omega]
      generalize 3^((i+1)/2) = P
      rw [show 1 + i%2 + P*(2*m) = 2*(1 + P*m) by rw [h]; ring]
      rw [step_even (by omega)]
      omega

/-- Intercepts of the orbit of `8`. -/
def d8 (j : ℕ) : ℕ := if j < 3 then 2^(3-j) else 1 + (j+1)%2

theorem d8_bounds (j : ℕ) : 1 ≤ d8 j ∧ d8 j ≤ 8 := by
  unfold d8
  split_ifs with h
  · interval_cases j <;> norm_num
  · omega

theorem three_steps (M : ℕ) : shortcutStep^[3] (8 + 8*M) = 1 + M := by
  have h1 : shortcutStep (8 + 8*M) = 4 + 4*M := by rw [step_even (by omega)]; omega
  have h2 : shortcutStep (4 + 4*M) = 2 + 2*M := by rw [step_even (by omega)]; omega
  have h3 : shortcutStep (2 + 2*M) = 1 + M := by rw [step_even (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (8 + 8*M))) = 1 + M
  rw [h1, h2, h3]

/-- The orbit of `8` plus a multiple of `2^j`. -/
theorem eight_iter (j m : ℕ) : shortcutStep^[j] (8 + 2^j*m) = d8 j + 3^((j-2)/2) * m := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj
  · simp [d8]
  · show shortcutStep (8 + 2^1*m) = _
    rw [pow_one, step_even (by omega)]
    norm_num [d8] <;> omega
  · have h1 : shortcutStep (8 + 4*m) = 4 + 2*m := by rw [step_even (by omega)]; omega
    have h2 : shortcutStep (4 + 2*m) = 2 + m := by rw [step_even (by omega)]; omega
    show shortcutStep (shortcutStep (8 + 2^2*m)) = _
    rw [show (2:ℕ)^2 = 4 by norm_num, h1, h2]
    norm_num [d8] <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [show 8 + 2^(k+3)*m = 8 + 8*(2^k*m) by ring, iterate_add_apply, three_steps, one_iter]
    unfold d8
    rw [if_neg (by omega), show (k+3-2)/2 = (k+1)/2 by omega, show (k+3+1)%2 = k%2 by omega]

/-- Two affine values with intercepts in `[1, 71]` and different slopes differ once `w ≥ 71`. -/
theorem sep {c d A B w : ℕ} (hw : 71 ≤ w) (hc : 1 ≤ c ∧ c ≤ 71) (hd : 1 ≤ d ∧ d ≤ 71)
    (h : c + A*w = d + B*w) : A = B := by
  rcases lt_trichotomy A B with hab | hab | hab
  · have := Nat.mul_le_mul_right w (show A+1 ≤ B from hab)
    rw [add_one_mul] at this
    generalize A*w = P at h this
    generalize B*w = Q at h this
    omega
  · exact hab
  · have := Nat.mul_le_mul_right w (show B+1 ≤ A from hab)
    rw [add_one_mul] at this
    generalize A*w = P at h this
    generalize B*w = Q at h this
    omega

theorem odd3 (a : ℕ) : 3^a % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

private theorem inj23_lt {a b c d : ℕ} (hbd : b < d) (h : 3^a * 2^b = 3^c * 2^d) : False := by
  obtain ⟨e, rfl⟩ : ∃ e, d = b + (e+1) := ⟨d-b-1, by omega⟩
  have h' : 3^a = 3^c * 2^e * 2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^b by positivity)
    rw [h, pow_add, pow_succ]
    ring
  have := odd3 a
  generalize 3^c * 2^e = M at h'
  omega

/-- `3^a 2^b` determines `a` and `b`. -/
theorem inj23 {a b c d : ℕ} (h : 3^a * 2^b = 3^c * 2^d) : a = c ∧ b = d := by
  rcases lt_trichotomy b d with hbd | rfl | hbd
  · exact (inj23_lt hbd h).elim
  · refine ⟨?_, rfl⟩
    have := Nat.eq_of_mul_eq_mul_right (show 0 < 2^b by positivity) h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) this
  · exact (inj23_lt hbd h.symm).elim

theorem x_iter {H w i : ℕ} (hi : i ≤ H) :
    shortcutStep^[i] (1 + 2^H*w) = (1 + i%2) + (3^((i+1)/2) * 2^(H-i)) * w := by
  rw [show 1 + 2^H*w = 1 + 2^i*(2^(H-i)*w) by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi], one_iter]
  ring

theorem u_iter {H w j : ℕ} (hj : j ≤ H) :
    shortcutStep^[j] (9*(1 + 2^H*w) - 1) = d8 j + (3^((j-2)/2 + 2) * 2^(H-j)) * w := by
  have e : 2^j*(2^(H-j)*(9*w)) = 9*(2^H*w) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]; ring
  rw [show 9*(1 + 2^H*w) - 1 = 8 + 2^j*(2^(H-j)*(9*w)) by
    rw [e]; generalize 2^H*w = Z; omega, eight_iter, pow_add]
  ring

variable {H w : ℕ}

/-- `T^i x ≠ T^j (U x)` for all `i, j ≤ H`. -/
theorem first_ne (hw : 71 ≤ w) {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
    shortcutStep^[i] (1 + 2^H*w) ≠ shortcutStep^[j] (9*(1 + 2^H*w) - 1) := by
  rw [x_iter hi, u_iter hj]
  intro h
  have db := d8_bounds j
  have hAB := sep hw ⟨by omega, by omega⟩ ⟨db.1, by omega⟩ h
  obtain ⟨he, hh⟩ := inj23 hAB
  have hij : i = j := by omega
  subst j
  rw [hAB] at h
  have hc : 1 + i%2 = d8 i := by
    generalize (3^((i-2)/2+2) * 2^(H-i)) * w = P at h
    omega
  unfold d8 at hc
  split_ifs at hc <;> omega

/-- `T^j (U x) ≠ U (T^i x)` for all `i, j ≤ H` except `i = j = 0`. -/
theorem second_ne (hw : 71 ≤ w) {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) (hne : ¬(i = 0 ∧ j = 0)) :
    shortcutStep^[j] (9*(1 + 2^H*w) - 1) ≠ 9*(shortcutStep^[i] (1 + 2^H*w)) - 1 := by
  rw [x_iter hi, u_iter hj]
  intro h
  have key : (3^((i+1)/2+2) * 2^(H-i)) * w = 9*((3^((i+1)/2) * 2^(H-i)) * w) := by
    rw [pow_add]; ring
  have h' : d8 j + (3^((j-2)/2+2) * 2^(H-j)) * w =
      (8 + 9*(i%2)) + (3^((i+1)/2+2) * 2^(H-i)) * w := by
    rw [h, key]
    generalize (3^((i+1)/2) * 2^(H-i)) * w = X
    omega
  have db := d8_bounds j
  have hAB := sep hw ⟨db.1, by omega⟩ ⟨by omega, by omega⟩ h'
  obtain ⟨he, hh⟩ := inj23 hAB
  omega

/-- `T^i x ≠ U (T^j (U x))` for all `i, j ≤ H`. -/
theorem third_ne (hw : 71 ≤ w) {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
    shortcutStep^[i] (1 + 2^H*w) ≠ 9*(shortcutStep^[j] (9*(1 + 2^H*w) - 1)) - 1 := by
  rw [x_iter hi, u_iter hj]
  intro h
  have key : (3^((j-2)/2+2+2) * 2^(H-j)) * w = 9*((3^((j-2)/2+2) * 2^(H-j)) * w) := by
    rw [pow_add 3 ((j-2)/2+2) 2]; ring
  have db := d8_bounds j
  have h' : (1 + i%2) + (3^((i+1)/2) * 2^(H-i)) * w =
      (9*d8 j - 1) + (3^((j-2)/2+2+2) * 2^(H-j)) * w := by
    rw [h, key]
    generalize (3^((j-2)/2+2) * 2^(H-j)) * w = X
    omega
  have hAB := sep hw ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h'
  obtain ⟨he, hh⟩ := inj23 hAB
  omega

#print axioms first_ne
#print axioms second_ne
#print axioms third_ne

end CollatzConjecture.Ray40FirstReturnObstruction
