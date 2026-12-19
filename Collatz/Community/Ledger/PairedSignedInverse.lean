import Collatz.Community.Ledger.PairedSignedReturns

/-!
# Signed returns backwards: the inverse of the return map and two lift formulas

`PairedSignedReturns.Data r h z a v` says that the odd index `r` returns to `v`
(`3r + 1 = 2^(h+1) z`, `3^(h+a) z = 4v + 1`, `a ≤ 1`). This file inverts that map.

* Every `v` prime to 3 is reached from exactly one odd `r` (`inverse`, `inverse_unique`), and no
  odd `r` reaches a multiple of 3 (`not_three`). Multiples of 3 are reached from multiples of
  4 by `F (4u) = 3u` (compare `PairedSignedReturns.fold_step`). So the return map is a
  bijection onto the positive integers, as in anton's note n-6dc2866827.
* `3r ≤ 8v + 1` (`size`). Hence a nonzero `X v` either gives `X r = X v` at the inverse,
  or an odd discrepancy at `j` with `3j ≤ r`, so `9j ≤ 8v + 1` (`backward`).
* Two lift formulas for odd `u` and `v = 4^ℓ u`:
  - if `v ≡ 1 (mod 3)` then `X r = X (3^ℓ u)` (`lift_one`);
  - if `v ≡ 5 (mod 9)` and `ℓ ≥ 1` then `X r = X (3^ℓ u) + X (2·3^(ℓ-1) u) - X (3^(ℓ-1) u)`
    (`lift_five`).

  They rest on the folds `fold_half` and `fold_quarter`.

Everything holds for an arbitrary orbit-invariant integer label, as in
`PairedSignedReturns`. This formalizes the backward direction of n-6dc2866827 (S46 returns,
round 1). The inverse is the odd `r` that the coordinator construction of the S46 propagation
thread starts from.
-/

namespace CollatzConjecture.PairedSignedInverse

open PairedSignedReturns

variable {f : ℕ → ℤ}

/-- In the return data, `z` is prime to 3. -/
theorem z_mod (c : Data r h z a v) : z % 3 ≠ 0 := by
  intro hz
  have d := c.down
  obtain ⟨w, rfl⟩ : ∃ w, z = 3 * w := ⟨z / 3, by omega⟩
  rw [show 2 ^ (h + 1) * (3 * w) = 3 * (2 ^ (h + 1) * w) by ring] at d
  omega

/-- No odd index returns to a multiple of 3. -/
theorem not_three (c : Data r h z a v) : v % 3 ≠ 0 := by
  intro hv
  have o := c.out
  have d := c.down
  have hz := z_mod c
  rcases Nat.eq_zero_or_pos (h + a) with e | e
  · rw [e, pow_zero, one_mul] at o
    have : h = 0 := by omega
    subst this
    simp only [zero_add, pow_one] at d
    omega
  · obtain ⟨k, hk⟩ : ∃ k, h + a = k + 1 := ⟨h + a - 1, by omega⟩
    rw [hk, pow_succ, mul_comm (3 ^ k) 3, mul_assoc] at o
    omega

/-- Every `v` prime to 3 is reached from an odd index. -/
theorem inverse {v : ℕ} (hv : v % 3 ≠ 0) : ∃ r h z a, Data r h z a v := by
  -- write 4v + 1 = 3^H z with 3 ∤ z
  obtain ⟨H, z, hz3, e⟩ : ∃ H z, z % 3 ≠ 0 ∧ 4 * v + 1 = 3 ^ H * z := by
    have key : ∀ n, 0 < n → ∃ H z, z % 3 ≠ 0 ∧ n = 3 ^ H * z := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases h3 : n % 3 = 0
        · obtain ⟨H, z, hz, e⟩ := ih (n / 3) (by omega) (by omega)
          exact ⟨H + 1, z, hz, by rw [pow_succ, mul_comm (3 ^ H) 3, mul_assoc]; omega⟩
        · exact ⟨0, n, h3, by simp⟩
    exact key (4 * v + 1) (by omega)
  have hzo : z % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z with p | p
    · obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
      rw [show 3 ^ H * (2 * w) = 2 * (3 ^ H * w) by ring] at e
      omega
    · exact p
  -- choose h ∈ {H, H-1} with 2^(h+1) z ≡ 1 (mod 3)
  have two_mod : ∀ k, 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  by_cases g : 2 ^ (H + 1) * z % 3 = 1
  · refine ⟨(2 ^ (H + 1) * z - 1) / 3, H, z, 0, ?_⟩
    have hp : 0 < 2 ^ (H + 1) * z := Nat.mul_pos (by positivity) (by omega)
    have ev : 2 ^ (H + 1) * z % 2 = 0 := by
      rw [pow_succ, mul_comm (2 ^ H) 2, mul_assoc]
      exact Nat.mul_mod_right 2 _
    exact ⟨by omega, by omega, by simpa using e.symm, by omega⟩
  · -- then H ≥ 1 and h = H - 1 works
    obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 := by
      rcases H with _ | h
      · exfalso
        simp only [zero_add, pow_one, pow_zero, one_mul] at g e
        omega
      · exact ⟨h, rfl⟩
    have hW : 2 ^ (h + 1) * z % 3 ≠ 0 := by
      rw [Nat.mul_mod]
      rcases two_mod (h + 1) with p | p <;>
        rcases (by omega : z % 3 = 1 ∨ z % 3 = 2) with q | q <;> simp [p, q]
    have g' : 2 ^ (h + 1) * z % 3 = 1 := by
      rw [show 2 ^ (h + 1 + 1) * z = 2 * (2 ^ (h + 1) * z) by ring] at g
      omega
    refine ⟨(2 ^ (h + 1) * z - 1) / 3, h, z, 1, ?_⟩
    have hp : 0 < 2 ^ (h + 1) * z := Nat.mul_pos (by positivity) (by omega)
    have ev : 2 ^ (h + 1) * z % 2 = 0 := by
      rw [pow_succ, mul_comm (2 ^ h) 2, mul_assoc]
      exact Nat.mul_mod_right 2 _
    exact ⟨by omega, by omega, e.symm, le_rfl⟩

/-- Equal numbers `3^i z = 3^j z'` with `z, z'` prime to 3 have equal parts. -/
theorem pow_three_eq : ∀ {i j z z' : ℕ}, z % 3 ≠ 0 → z' % 3 ≠ 0 →
    3 ^ i * z = 3 ^ j * z' → i = j ∧ z = z'
  | 0, 0, z, z', _, _, e => by simpa using e
  | 0, j + 1, z, z', hz, _, e => by
    rw [pow_zero, one_mul, show 3 ^ (j + 1) * z' = 3 * (3 ^ j * z') by ring] at e
    omega
  | i + 1, 0, z, z', _, hz', e => by
    rw [pow_zero, one_mul, show 3 ^ (i + 1) * z = 3 * (3 ^ i * z) by ring] at e
    omega
  | i + 1, j + 1, z, z', hz, hz', e => by
    rw [show 3 ^ (i + 1) * z = 3 * (3 ^ i * z) by ring,
      show 3 ^ (j + 1) * z' = 3 * (3 ^ j * z') by ring] at e
    obtain ⟨p, q⟩ := pow_three_eq (i := i) (j := j) hz hz' (by omega)
    exact ⟨by omega, q⟩

/-- The odd index returning to `v` is unique. -/
theorem inverse_unique (c : Data r h z a v) (c' : Data r' h' z' a' v) : r = r' := by
  obtain ⟨e1, e2⟩ := pow_three_eq (z_mod c) (z_mod c') (c.out.trans c'.out.symm)
  subst e2
  have d := c.down
  have d' := c'.down
  have sa := c.small
  have sa' := c'.small
  by_cases ha : a = a'
  · subst ha
    have : h = h' := by omega
    subst this
    omega
  · -- one of h, h' is the other plus one
    have two_mod : ∀ k, 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    rcases (by omega : (a = 0 ∧ a' = 1 ∧ h = h' + 1) ∨ (a = 1 ∧ a' = 0 ∧ h' = h + 1)) with
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · rw [show 2 ^ (h' + 1 + 1) * z = 2 * (2 ^ (h' + 1) * z) by ring] at d
      generalize 2 ^ (h' + 1) * z = W at d d'
      omega
    · rw [show 2 ^ (h + 1 + 1) * z = 2 * (2 ^ (h + 1) * z) by ring] at d'
      generalize 2 ^ (h + 1) * z = W at d d'
      omega

/-- The inverse is at most `(8v + 1)/3`. -/
theorem size (c : Data r h z a v) : 3 * r ≤ 8 * v + 1 := by
  have d := c.down
  have o := c.out
  have p1 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by decide) h
  have p2 : 3 ^ h ≤ 3 ^ (h + a) := Nat.pow_le_pow_right (by decide) (by omega)
  have q : 2 ^ (h + 1) * z ≤ 2 * (3 ^ (h + a) * z) := by
    rw [pow_succ, mul_comm (2 ^ h) 2, mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right z (p1.trans p2))
  omega

/-- Backwards: a nonzero `X v` is shared by the inverse, or a smaller odd discrepancy exists. -/
theorem backward (i : Inv f) (c : Data r h z a v) :
    X f r = X f v ∨ ∃ j, j % 2 = 1 ∧ 9 * j ≤ 8 * v + 1 ∧ X f j ≠ 0 := by
  have s := size c
  rcases return_or_smaller i c with e | ⟨j, hj, h3, -, hx⟩
  · exact Or.inl e.symm
  · exact Or.inr ⟨j, hj, by omega, hx⟩

/-! ## Folds and lifts -/

theorem fold_half (i : Inv f) (l : ℕ) : ∀ u, u % 2 = 1 →
    X f (4 ^ (l + 1) * u) - X f (2 * 4 ^ l * u) = X f (3 ^ (l + 1) * u) := by
  induction l with
  | zero =>
    intro u hu
    have a := fold_step i u
    have b := two_odd i hu
    norm_num
    linarith
  | succ l ih =>
    intro u hu
    have e1 : 4 ^ (l + 1 + 1) * u = 4 * (4 ^ l * (4 * u)) := by ring
    have e2 : 2 * 4 ^ (l + 1) * u = 4 * (2 * 4 ^ l * u) := by ring
    rw [e1, e2, fold_step i, fold_step i,
      show 3 * (4 ^ l * (4 * u)) = 4 ^ (l + 1) * (3 * u) by ring,
      show 3 * (2 * 4 ^ l * u) = 2 * 4 ^ l * (3 * u) by ring,
      show 4 ^ l * (4 * u) = 2 ^ 0 * 4 ^ (l + 1) * u by ring,
      show 4 ^ (l + 1) * (3 * u) = 2 ^ 0 * 4 ^ (l + 1) * (3 * u) by ring,
      show 2 * 4 ^ l * u = 2 ^ 1 * 4 ^ l * u by ring,
      show 2 * 4 ^ l * (3 * u) = 2 ^ 1 * 4 ^ l * (3 * u) by ring,
      halve_four i, halve_four i, halve_four i, halve_four i]
    have := ih (3 * u) (by omega)
    rw [show (2 : ℕ) ^ 0 * 4 ^ (l + 1) * (3 * u) = 4 ^ (l + 1) * (3 * u) by ring,
      show (2 : ℕ) ^ 1 * 4 ^ l * (3 * u) = 2 * 4 ^ l * (3 * u) by ring]
    rw [show 3 ^ (l + 1 + 1) * u = 3 ^ (l + 1) * (3 * u) by ring]
    linarith

theorem fold_quarter (i : Inv f) (l : ℕ) : ∀ u, u % 2 = 1 →
    X f (4 ^ (l + 1) * u) - X f (4 ^ l * u) =
      X f (3 ^ (l + 1) * u) + X f (2 * (3 ^ l * u)) - X f (3 ^ l * u) := by
  induction l with
  | zero =>
    intro u hu
    have a := fold_step i u
    have b := two_odd i hu
    norm_num
    linarith
  | succ l ih =>
    intro u hu
    have e1 : 4 ^ (l + 1 + 1) * u = 4 * (4 ^ l * (4 * u)) := by ring
    have e2 : 4 ^ (l + 1) * u = 4 * (4 ^ l * u) := by ring
    rw [e1, e2, fold_step i, fold_step i,
      show 3 * (4 ^ l * (4 * u)) = 4 ^ (l + 1) * (3 * u) by ring,
      show 3 * (4 ^ l * u) = 4 ^ l * (3 * u) by ring,
      show 4 ^ l * (4 * u) = 2 ^ 0 * 4 ^ (l + 1) * u by ring,
      show 4 ^ (l + 1) * (3 * u) = 2 ^ 0 * 4 ^ (l + 1) * (3 * u) by ring,
      show 4 ^ l * u = 2 ^ 0 * 4 ^ l * u by ring,
      show 4 ^ l * (3 * u) = 2 ^ 0 * 4 ^ l * (3 * u) by ring,
      halve_four i, halve_four i, halve_four i, halve_four i]
    have := ih (3 * u) (by omega)
    rw [show (2 : ℕ) ^ 0 * 4 ^ (l + 1) * (3 * u) = 4 ^ (l + 1) * (3 * u) by ring,
      show (2 : ℕ) ^ 0 * 4 ^ l * (3 * u) = 4 ^ l * (3 * u) by ring]
    rw [show 3 ^ (l + 1 + 1) * u = 3 ^ (l + 1) * (3 * u) by ring,
      show 3 ^ (l + 1) * u = 3 ^ l * (3 * u) by ring]
    linarith

/-- Lift at `v = 4^ℓ u ≡ 1 (mod 3)`: the inverse carries the discrepancy of `3^ℓ u`. -/
theorem lift_one (i : Inv f) {l u r h z a : ℕ} (hu : u % 2 = 1) (hv : 4 ^ l * u % 3 = 1)
    (c : Data r h z a (4 ^ l * u)) : X f r = X f (3 ^ l * u) := by
  have o := c.out
  have d := c.down
  have sa := c.small
  -- h + a = 0, since 4v + 1 ≡ 2 (mod 3)
  have h0 : h + a = 0 := by
    by_contra p
    obtain ⟨k, hk⟩ : ∃ k, h + a = k + 1 := ⟨h + a - 1, by omega⟩
    rw [hk, pow_succ, mul_comm (3 ^ k) 3, mul_assoc] at o
    omega
  obtain ⟨rfl, rfl⟩ : h = 0 ∧ a = 0 := ⟨by omega, by omega⟩
  simp only [zero_add, pow_one, pow_zero, one_mul] at d o
  rw [transfer i c]
  rcases l with _ | l
  · -- v = u is odd: r = 16s + 3 with K r = 0
    simp only [pow_zero, one_mul] at hv o ⊢
    obtain ⟨s, hs⟩ : ∃ s, r = 8 * (2 * s) + 3 := ⟨(r - 3) / 16, by omega⟩
    rw [hs, k_three_even i (by omega), zero_add]
  · -- v even: r = 8k + 3 with k = (v - 1)/3 odd and (3k + 1)/2 = v/2
    have v4 : 4 ^ (l + 1) * u = 4 * (4 ^ l * u) := by ring
    obtain ⟨k, hk⟩ : ∃ k, r = 8 * k + 3 := ⟨(r - 3) / 8, by omega⟩
    have hk2 : k % 2 = 1 := by omega
    have e : (3 * k + 1) / 2 = 2 * (4 ^ l * u) := by omega
    rw [hk, k_three_odd i hk2, e, show 2 * (4 ^ l * u) = 2 * 4 ^ l * u by ring]
    have := fold_half i l u hu
    linarith

/-- Lift at `v = 4^ℓ u ≡ 5 (mod 9)`, `ℓ ≥ 1`. -/
theorem lift_five (i : Inv f) {l u r h z a : ℕ} (hu : u % 2 = 1)
    (hv : 4 ^ (l + 1) * u % 9 = 5) (c : Data r h z a (4 ^ (l + 1) * u)) :
    X f r = X f (3 ^ (l + 1) * u) + X f (2 * (3 ^ l * u)) - X f (3 ^ l * u) := by
  have o := c.out
  have d := c.down
  have sa := c.small
  have hz := z_mod c
  have v4 : 4 ^ (l + 1) * u = 4 * (4 ^ l * u) := by ring
  -- h + a = 1, since 4v + 1 ≡ 3 (mod 9)
  have h1 : h + a = 1 := by
    rcases Nat.lt_trichotomy (h + a) 1 with p | p | p
    · have : h + a = 0 := by omega
      rw [this, pow_zero, one_mul] at o
      omega
    · exact p
    · obtain ⟨k, hk⟩ : ∃ k, h + a = k + 2 := ⟨h + a - 2, by omega⟩
      rw [hk, pow_add, show (3 : ℕ) ^ 2 = 9 by norm_num, mul_comm (3 ^ k) 9, mul_assoc] at o
      omega
  -- (h, a) = (0, 1) contradicts 3r + 1 ≡ 1 (mod 3)
  have hh : h = 1 ∧ a = 0 := by
    rcases (by omega : (h = 1 ∧ a = 0) ∨ (h = 0 ∧ a = 1)) with p | ⟨rfl, rfl⟩
    · exact p
    · norm_num at d o
      omega
  obtain ⟨rfl, rfl⟩ := hh
  norm_num at d o
  -- r = 8k + 1 with k ≡ 7 (mod 8), and k returns to v/4 with h = 0, a = 1
  obtain ⟨k, hk⟩ : ∃ k, r = 8 * k + 1 := ⟨(r - 1) / 8, by omega⟩
  have k7 : k % 8 = 7 := by omega
  have ck : Data k 0 ((3 * k + 1) / 2) 1 (4 ^ l * u) := by
    refine ⟨by omega, by norm_num; omega, ?_, le_rfl⟩
    norm_num
    omega
  rw [transfer i c, hk, k_one i, double_one i ck rfl, transfer i ck]
  have := fold_quarter i l u hu
  linarith

#print axioms z_mod
#print axioms not_three
#print axioms inverse
#print axioms pow_three_eq
#print axioms inverse_unique
#print axioms size
#print axioms backward
#print axioms fold_half
#print axioms fold_quarter
#print axioms lift_one
#print axioms lift_five

end CollatzConjecture.PairedSignedInverse
