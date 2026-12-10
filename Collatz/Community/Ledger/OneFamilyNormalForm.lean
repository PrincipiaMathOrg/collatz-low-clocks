import Collatz.Community.Ledger.TriplingChargedClassRank

/-!
# Normal form and self-map of the last family (2;1,4)

Part lean-8762c7aadfeb. The identities of findings n-08a73c954d §0 and §1c (@erichou), for the
only open hypothesis of the one-family reduction, `Q(B) : P(B) ↔ P(9B−1)` at `B = 10+144k`.

* `normal_form`: with `ξ = 15+216k`, `Q(10+144k) ↔ (P(1+ξ) ↔ P(1+256ξ))`.
* `self_map`, `adjacent`: on `k = 22+32j`, `Q` is `P(149+216j) ↔ P(4525+6561j)`, and given `Q`
  at the smaller parent `k₀ = 2+3j` it is the adjacent comparison `P(4525+6561j) ↔ P(4526+6561j)`.

All identities are fixed-length shortcut words on affine forms.
-/

namespace CollatzConjecture.OneFamilyNormalForm

private theorem st {x y : ℕ} (h : (x % 2 = 0 ∧ 2 * y = x) ∨ (x % 2 = 1 ∧ 2 * y = 3 * x + 1)) :
    shortcutStep x = y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e : Even x := Nat.even_iff.mpr h0
    simp only [shortcutStep, e, ite_true]; omega
  · have e : ¬Even x := by rw [Nat.even_iff]; omega
    simp only [shortcutStep, e, ite_false]; omega

private theorem iter_step {n x y z : ℕ} (h1 : shortcutStep x = y) (h2 : shortcutStep^[n] y = z) :
    shortcutStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h1, h2]

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (hp x).trans ih

theorem norm_left (k : ℕ) :
    shortcutStep^[4] (10 + 144 * k) = 2 + 27 * k :=
  iter_step (st (y := 5 + 72 * k) (by omega))
    (iter_step (st (y := 8 + 108 * k) (by omega))
    (iter_step (st (y := 4 + 54 * k) (by omega))
    (iter_step (st (y := 2 + 27 * k) (by omega))
    (rfl))))

theorem norm_right (k : ℕ) :
    shortcutStep^[4] (89 + 1296 * k) = 152 + 2187 * k :=
  iter_step (st (y := 134 + 1944 * k) (by omega))
    (iter_step (st (y := 67 + 972 * k) (by omega))
    (iter_step (st (y := 101 + 1458 * k) (by omega))
    (iter_step (st (y := 152 + 2187 * k) (by omega))
    (rfl))))

theorem xi_left (k : ℕ) :
    shortcutStep^[3] (16 + 216 * k) = 2 + 27 * k :=
  iter_step (st (y := 8 + 108 * k) (by omega))
    (iter_step (st (y := 4 + 54 * k) (by omega))
    (iter_step (st (y := 2 + 27 * k) (by omega))
    (rfl)))

theorem xi_ladder (k : ℕ) :
    shortcutStep^[8] (3841 + 55296 * k) = 1216 + 17496 * k :=
  iter_step (st (y := 5762 + 82944 * k) (by omega))
    (iter_step (st (y := 2881 + 41472 * k) (by omega))
    (iter_step (st (y := 4322 + 62208 * k) (by omega))
    (iter_step (st (y := 2161 + 31104 * k) (by omega))
    (iter_step (st (y := 3242 + 46656 * k) (by omega))
    (iter_step (st (y := 1621 + 23328 * k) (by omega))
    (iter_step (st (y := 2432 + 34992 * k) (by omega))
    (iter_step (st (y := 1216 + 17496 * k) (by omega))
    (rfl))))))))

theorem xi_right (k : ℕ) :
    shortcutStep^[3] (1216 + 17496 * k) = 152 + 2187 * k :=
  iter_step (st (y := 608 + 8748 * k) (by omega))
    (iter_step (st (y := 304 + 4374 * k) (by omega))
    (iter_step (st (y := 152 + 2187 * k) (by omega))
    (rfl)))

theorem self_left1 (j : ℕ) :
    shortcutStep^[1] (3178 + 4608 * j) = 1589 + 2304 * j :=
  iter_step (st (y := 1589 + 2304 * j) (by omega))
    (rfl)

theorem self_left2 (j : ℕ) :
    shortcutStep^[5] (1589 + 2304 * j) = 149 + 216 * j :=
  iter_step (st (y := 2384 + 3456 * j) (by omega))
    (iter_step (st (y := 1192 + 1728 * j) (by omega))
    (iter_step (st (y := 596 + 864 * j) (by omega))
    (iter_step (st (y := 298 + 432 * j) (by omega))
    (iter_step (st (y := 149 + 216 * j) (by omega))
    (rfl)))))

theorem self_right1 (j : ℕ) :
    shortcutStep^[3] (28601 + 41472 * j) = 32177 + 46656 * j :=
  iter_step (st (y := 42902 + 62208 * j) (by omega))
    (iter_step (st (y := 21451 + 31104 * j) (by omega))
    (iter_step (st (y := 32177 + 46656 * j) (by omega))
    (rfl)))

theorem self_right2 (j : ℕ) :
    shortcutStep^[6] (32177 + 46656 * j) = 4525 + 6561 * j :=
  iter_step (st (y := 48266 + 69984 * j) (by omega))
    (iter_step (st (y := 24133 + 34992 * j) (by omega))
    (iter_step (st (y := 36200 + 52488 * j) (by omega))
    (iter_step (st (y := 18100 + 26244 * j) (by omega))
    (iter_step (st (y := 9050 + 13122 * j) (by omega))
    (iter_step (st (y := 4525 + 6561 * j) (by omega))
    (rfl))))))

theorem self_small (j : ℕ) :
    shortcutStep^[3] (149 + 216 * j) = 56 + 81 * j :=
  iter_step (st (y := 224 + 324 * j) (by omega))
    (iter_step (st (y := 112 + 162 * j) (by omega))
    (iter_step (st (y := 56 + 81 * j) (by omega))
    (rfl)))

theorem self_step (j : ℕ) : shortcutStep (10 + 144 * (22 + 32 * j)) = 1589 + 2304 * j :=
  st (by omega)

theorem self_right_step (j : ℕ) :
    shortcutStep^[3] (9 * (10 + 144 * (22 + 32 * j)) - 1) = 32177 + 46656 * j := by
  rw [show 9 * (10 + 144 * (22 + 32 * j)) - 1 = 28601 + 41472 * j by omega]
  exact self_right1 j

/-- **(a) Normal form.** With `ξ = 15+216k`, the comparison at the family parent `10+144k` is
the comparison `P(1+ξ) ↔ P(1+256ξ)` on the line through the trivial cycle. -/
theorem normal_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (16 + 216 * k) ↔ P (3841 + 55296 * k)) := by
  rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega]
  have l := (iter_label hp (norm_left k)).trans (iter_label hp (xi_left k)).symm
  have r := ((iter_label hp (norm_right k)).trans (iter_label hp (xi_right k)).symm).trans
    (iter_label hp (xi_ladder k)).symm
  exact iff_congr l r

/-- **(b) Self-map on `k ≡ 22 (mod 32)`.** With `K = 22+32j`, the comparison at `10+144K` is
`P(149+216j) ↔ P(4525+6561j)`. -/
theorem self_map {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    (P (10 + 144 * (22 + 32 * j)) ↔ P (9 * (10 + 144 * (22 + 32 * j)) - 1)) ↔
      (P (149 + 216 * j) ↔ P (4525 + 6561 * j)) := by
  rw [show 9 * (10 + 144 * (22 + 32 * j)) - 1 = 28601 + 41472 * j by omega,
    show 10 + 144 * (22 + 32 * j) = 3178 + 4608 * j by omega]
  exact iff_congr ((iter_label hp (self_left1 j)).trans (iter_label hp (self_left2 j)))
    ((iter_label hp (self_right1 j)).trans (iter_label hp (self_right2 j)))

/-- **(b) Adjacent comparison.** Given the comparison at the smaller parent `10+144(2+3j)`,
the comparison at `10+144(22+32j)` is exactly `P(4525+6561j) ↔ P(4526+6561j)`. -/
theorem adjacent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (small : P (10 + 144 * (2 + 3 * j)) ↔ P (9 * (10 + 144 * (2 + 3 * j)) - 1)) :
    (P (10 + 144 * (22 + 32 * j)) ↔ P (9 * (10 + 144 * (22 + 32 * j)) - 1)) ↔
      (P (4525 + 6561 * j) ↔ P (4526 + 6561 * j)) := by
  have s : P (149 + 216 * j) ↔ P (4526 + 6561 * j) := by
    rw [show 9 * (10 + 144 * (2 + 3 * j)) - 1 = 89 + 1296 * (2 + 3 * j) by omega] at small
    have l := iter_label hp (norm_left (2 + 3 * j))
    have r := iter_label hp (norm_right (2 + 3 * j))
    rw [show 2 + 27 * (2 + 3 * j) = 56 + 81 * j by omega] at l
    rw [show 152 + 2187 * (2 + 3 * j) = 4526 + 6561 * j by omega] at r
    exact (iter_label hp (self_small j)).trans (l.symm.trans (small.trans r))
  rw [self_map hp j]
  constructor
  · intro h; exact h.symm.trans s
  · intro h; exact s.trans h.symm
#print axioms norm_left
#print axioms norm_right
#print axioms xi_left
#print axioms xi_ladder
#print axioms xi_right
#print axioms self_step
#print axioms self_left2
#print axioms self_right_step
#print axioms self_right2
#print axioms normal_form
#print axioms self_map
#print axioms adjacent
end CollatzConjecture.OneFamilyNormalForm
