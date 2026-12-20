import Collatz.Community.Ledger.PairedHalfMerge

/-!
# Signed returns: the same sign one return later, or a smaller odd discrepancy

Let `f : ℕ → ℤ` be any label that is constant along shortcut orbits (`Inv f`). For
`Y t = 9t + 2` put `X t = f t - f (Y t)`, and for odd `r` put `K r = f r - f ((3r - 1)/2)`.

**Transfer.** For odd `r`, write `3r + 1 = 2^(h+1) z` and `3^(h+a) z = 4F + 1` with
`a ∈ {0, 1}` (`Data`). Then `(3r - 1)/2` and `F` share a label, and so do `Y r` and `Y F`.
Hence `X r = K r + X F` (`transfer`). Also `X (2r) = K r` when `a = 1`, and `X (2r) = X r`
when `a = 0` (`double_one`, `double_zero`).

**Reduction.** `K r ≠ 0` gives an odd `j` with `X j ≠ 0`, `3j ≤ r`, and `4j < r` unless
`r ≡ 15 (mod 24)` (`smaller`). For `3 ∤ r` this is always `4j < r` (`smaller_unit`). The four residues of `r` modulo 8 are handled by
`k_one`, `k_three_odd`, `k_three_even` and `k_five`. For `r ≡ 7 (mod 8)` the index
`n = (r - 1)/2` is peeled by `n ↦ (2n - 1)/3` while `n ≡ 2 (mod 3)` (`peel_step`), and the two
end cases are `end_three` and `end_seven`. `X t ≠ 0` with `t = 2^d 4^ℓ u` (`d ≤ 1`, `u` odd)
gives an odd `j ≤ 3^ℓ u` with `X j ≠ 0` (`reduce`), by the fold `fold_step`.

Consequently a nonzero odd `X r` either passes to `X F = X r` in the same sign, or yields a
strictly smaller odd discrepancy (`return_or_smaller`). Below the least odd discrepancy `T`,
every odd `r < 3T`, and every odd `r ≤ 4T` with `r ≢ 15 (mod 24)`, passes its exact sign to
`F` (`propagate`). The `label_*` theorems restate these for a predicate `P` with
`P n ↔ P (shortcutStep n)`.

This formalizes the reduction theorem of anton's note n-6dc2866827 (S46 returns, round 1).
The orbit identities behind `Data.lower`, `Data.upper` and `Data.double` are the landed
`PowerPairedPropagation.Block.lower`, `Block.normal` and `Block.double`
(Collatz.Ledger.PowerPairedReturnMap, n-fcf38db67e) at `ℓ = 0`. They are restated here so the
file depends only on `PairedHalfMerge`.
-/

namespace CollatzConjecture.PairedSignedReturns

open Function

/-- An integer label that is constant along shortcut orbits. -/
def Inv (f : ℕ → ℤ) : Prop := ∀ n, f n = f (shortcutStep n)

/-- The discrepancy between `t` and `Y t = 9t + 2`. -/
def X (f : ℕ → ℤ) (t : ℕ) : ℤ := f t - f (9 * t + 2)

/-- The discrepancy between an odd `r` and `(3r - 1)/2`. -/
def K (f : ℕ → ℤ) (r : ℕ) : ℤ := f r - f ((3 * r - 1) / 2)

variable {f : ℕ → ℤ}

theorem iter (i : Inv f) (k n : ℕ) : f (shortcutStep^[k] n) = f n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, ih, ← i]

theorem odd_to (i : Inv f) {n m : ℕ} (h : n % 2 = 1) (e : 3 * n + 1 = 2 * m) :
    f n = f m := by
  rw [i n, PairedHalfMerge.step_odd h]
  congr 1
  omega

theorem even_to (i : Inv f) {n m : ℕ} (e : n = 2 * m) : f n = f m := by
  rw [i n, PairedHalfMerge.step_even (by omega)]
  congr 1
  omega

theorem halve (i : Inv f) (k u : ℕ) : f (2 ^ k * u) = f u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    exact even_to i (by rw [pow_succ]; ring)

theorem halve_four (i : Inv f) (d l u : ℕ) : f (2 ^ d * 4 ^ l * u) = f u := by
  rw [← halve i (d + 2 * l) u, pow_add, pow_mul]
  norm_num

/-- `4v + 1` and `v` share a label for odd `v`. -/
theorem four_add_one (i : Inv f) {v : ℕ} (hv : v % 2 = 1) : f (4 * v + 1) = f v := by
  calc f (4 * v + 1) = f (6 * v + 2) := odd_to i (by omega) (by omega)
    _ = f (3 * v + 1) := even_to i (by omega)
    _ = f ((3 * v + 1) / 2) := even_to i (by omega)
    _ = f v := (odd_to i hv (by omega)).symm

/-! ## The transfer through one return -/

/-- The return data at an odd `r`. -/
structure Data (r h z a F : ℕ) : Prop where
  odd : r % 2 = 1
  down : 3 * r + 1 = 2 ^ (h + 1) * z
  out : 3 ^ (h + a) * z = 4 * F + 1
  small : a ≤ 1

theorem data {r : ℕ} (hr : r % 2 = 1) : ∃ h z a F, Data r h z a F := by
  obtain ⟨k, z, hz, e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3 * r + 1 ≠ 0)
  have hz' := Nat.odd_iff.mp hz
  obtain ⟨h, rfl⟩ : ∃ h, k = h + 1 := by
    rcases k with _ | k
    · simp at e
      omega
    · exact ⟨k, rfl⟩
  have ho : 3 ^ h * z % 2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul hz)
  have e3 : 3 ^ (h + 1) * z = 3 * (3 ^ h * z) := by ring
  by_cases m : 3 ^ h * z % 4 = 1
  · refine ⟨h, z, 0, 3 ^ h * z / 4, hr, e, ?_, by omega⟩
    simp only [add_zero]
    omega
  · refine ⟨h, z, 1, 3 ^ (h + 1) * z / 4, hr, e, ?_, by omega⟩
    rw [e3]
    generalize 3 ^ h * z = M at *
    omega

theorem Data.pos (c : Data r h z a F) : 0 < z := by
  rcases Nat.eq_zero_or_pos z with e | e
  · have d := c.down
    rw [e, mul_zero] at d
    omega
  · exact e

/-- `(3r - 1)/2` reaches `F` (compare `Block.lower`). -/
theorem Data.lower (i : Inv f) (c : Data r h z a F) : f ((3 * r - 1) / 2) = f F := by
  have hz := c.pos
  have d : 3 * r + 1 = 2 * (2 ^ h * z) := by rw [c.down, pow_succ]; ring
  have e1 : (3 * r - 1) / 2 = 2 ^ h * z - 1 := by
    generalize 2 ^ h * z = Q at d ⊢
    omega
  rw [e1, ← iter i h (2 ^ h * z - 1), PairedHalfMerge.odd_run h z hz]
  have o := c.out
  have sa := c.small
  have e3 : 3 ^ (h + 1) * z = 3 * (3 ^ h * z) := by ring
  interval_cases a
  · simp only [add_zero] at o
    generalize 3 ^ h * z = M at o ⊢
    exact (even_to i (by omega : M - 1 = 2 * (2 * F))).trans (even_to i (by omega))
  · rw [e3] at o
    generalize 3 ^ h * z = M at o ⊢
    exact (even_to i (by omega : M - 1 = 2 * ((M - 1) / 2))).trans
      (odd_to i (by omega) (by omega))

/-- `Y r` reaches `Y F` (compare `Block.normal`). -/
theorem Data.upper (i : Inv f) (c : Data r h z a F) : f (9 * r + 2) = f (9 * F + 2) := by
  have hz := c.pos
  have d : 9 * r + 2 = 2 ^ (h + 1) * (3 * z) - 1 := by
    have := c.down
    generalize 2 ^ (h + 1) = Q at this ⊢
    rw [show Q * (3 * z) = 3 * (Q * z) by ring, ← this]
    omega
  rw [d, ← iter i (h + 1) (2 ^ (h + 1) * (3 * z) - 1),
    PairedHalfMerge.odd_run (h + 1) (3 * z) (by omega)]
  have o := c.out
  have sa := c.small
  have e3 : 3 ^ (h + 1) * (3 * z) = 9 * (3 ^ h * z) := by ring
  have e4 : 3 ^ (h + 1) * (3 * z) = 3 * (3 ^ (h + 1) * z) := by ring
  interval_cases a
  · simp only [add_zero] at o
    rw [e3]
    generalize 3 ^ h * z = M at o ⊢
    exact (even_to i (by omega : 9 * M - 1 = 2 * (2 * (9 * F + 2)))).trans
      (even_to i (by omega))
  · rw [e4]
    generalize 3 ^ (h + 1) * z = M at o ⊢
    exact (even_to i (by omega : 3 * M - 1 = 2 * (6 * F + 1))).trans
      (odd_to i (by omega) (by omega))

theorem Data.double_base (i : Inv f) (c : Data r h z a F) :
    f (18 * r + 2) = f (3 ^ (h + 1) * z - 1) := by
  have hz := c.pos
  have d : 18 * r + 2 = 2 * (2 * (2 ^ h * (3 * z) - 1)) := by
    have := c.down
    rw [pow_succ] at this
    generalize 2 ^ h = Q at this ⊢
    rw [show Q * (3 * z) = 3 * (Q * z) by ring]
    have : 3 * r + 1 = 2 * (Q * z) := by rw [this]; ring
    generalize Q * z = W at this ⊢
    omega
  rw [even_to i d, even_to i rfl, ← iter i h (2 ^ h * (3 * z) - 1),
    PairedHalfMerge.odd_run h (3 * z) (by omega),
    show 3 ^ h * (3 * z) = 3 ^ (h + 1) * z by ring]

/-- `Y (2r) = 18r + 2` reaches `F` when `a = 1` (compare `Block.double`). -/
theorem Data.double_one (i : Inv f) (c : Data r h z a F) (ha : a = 1) :
    f (18 * r + 2) = f F := by
  rw [c.double_base i]
  have o := c.out
  rw [ha] at o
  generalize 3 ^ (h + 1) * z = M at o ⊢
  exact (even_to i (by omega : M - 1 = 2 * (2 * F))).trans (even_to i (by omega))

/-- `Y (2r) = 18r + 2` reaches `Y F` when `a = 0`. -/
theorem Data.double_zero (i : Inv f) (c : Data r h z a F) (ha : a = 0) :
    f (18 * r + 2) = f (9 * F + 2) := by
  rw [c.double_base i]
  have o := c.out
  rw [ha, add_zero] at o
  rw [show 3 ^ (h + 1) * z = 3 * (3 ^ h * z) by ring]
  generalize 3 ^ h * z = M at o ⊢
  exact (even_to i (by omega : 3 * M - 1 = 2 * (6 * F + 1))).trans
    (odd_to i (by omega) (by omega))

theorem transfer (i : Inv f) (c : Data r h z a F) : X f r = K f r + X f F := by
  unfold X K
  rw [c.lower i, c.upper i]
  ring

theorem double_one (i : Inv f) (c : Data r h z a F) (ha : a = 1) : X f (2 * r) = K f r := by
  have e := c.double_one i ha
  unfold X K
  rw [show 9 * (2 * r) + 2 = 18 * r + 2 by ring, e, c.lower i, even_to i rfl]

theorem double_zero (i : Inv f) (c : Data r h z a F) (ha : a = 0) : X f (2 * r) = X f r := by
  have e := c.double_zero i ha
  unfold X
  rw [show 9 * (2 * r) + 2 = 18 * r + 2 by ring, e, c.upper i, even_to i rfl]

/-! ## `K` by residue modulo 8 -/

theorem k_one (i : Inv f) (k : ℕ) : K f (8 * k + 1) = X f (2 * k) - X f k := by
  unfold K X
  rw [show (3 * (8 * k + 1) - 1) / 2 = 12 * k + 1 by omega,
    show 9 * (2 * k) + 2 = 18 * k + 2 by ring]
  have a : f (8 * k + 1) = f (9 * k + 2) :=
    calc f (8 * k + 1) = f (12 * k + 2) := odd_to i (by omega) (by omega)
      _ = f (6 * k + 1) := even_to i (by omega)
      _ = f (9 * k + 2) := odd_to i (by omega) (by omega)
  have b : f (12 * k + 1) = f (18 * k + 2) := odd_to i (by omega) (by omega)
  have c : f (2 * k) = f k := even_to i rfl
  rw [a, b, c]
  ring

theorem eight_three (i : Inv f) (k : ℕ) : f (8 * k + 3) = f (9 * k + 4) :=
  calc f (8 * k + 3) = f (12 * k + 5) := odd_to i (by omega) (by omega)
    _ = f (18 * k + 8) := odd_to i (by omega) (by omega)
    _ = f (9 * k + 4) := even_to i (by omega)

theorem k_three_odd (i : Inv f) {k : ℕ} (hk : k % 2 = 1) :
    K f (8 * k + 3) = -X f ((3 * k + 1) / 2) := by
  unfold K X
  rw [show (3 * (8 * k + 3) - 1) / 2 = 12 * k + 4 by omega, eight_three i]
  have a : f (9 * k + 4) = f (9 * ((3 * k + 1) / 2) + 2) := odd_to i (by omega) (by omega)
  have b : f (12 * k + 4) = f ((3 * k + 1) / 2) :=
    calc f (12 * k + 4) = f (6 * k + 2) := even_to i (by omega)
      _ = f (3 * k + 1) := even_to i (by omega)
      _ = f ((3 * k + 1) / 2) := even_to i (by omega)
  rw [a, b]
  ring

theorem k_three_even (i : Inv f) {k : ℕ} (hk : k % 2 = 0) : K f (8 * k + 3) = 0 := by
  unfold K
  rw [show (3 * (8 * k + 3) - 1) / 2 = 12 * k + 4 by omega, eight_three i]
  have a : f (9 * k + 4) = f ((9 * k + 4) / 2) := even_to i (by omega)
  have b : f (12 * k + 4) = f ((9 * k + 4) / 2) :=
    calc f (12 * k + 4) = f (6 * k + 2) := even_to i (by omega)
      _ = f (3 * k + 1) := even_to i (by omega)
      _ = f ((9 * k + 4) / 2) := odd_to i (by omega) (by omega)
  rw [a, b]
  ring

theorem k_five (i : Inv f) (k : ℕ) : K f (8 * k + 5) = X f (2 * k + 1) := by
  unfold K X
  rw [show (3 * (8 * k + 5) - 1) / 2 = 12 * k + 7 by omega,
    show 8 * k + 5 = 4 * (2 * k + 1) + 1 by ring, four_add_one i (by omega)]
  rw [odd_to i (n := 12 * k + 7) (m := 9 * (2 * k + 1) + 2) (by omega) (by omega)]

theorem k_seven (i : Inv f) {n : ℕ} (hn : n % 4 = 3) : K f (2 * n + 1) = f (2 * n + 1) - f n := by
  unfold K
  rw [show (3 * (2 * n + 1) - 1) / 2 = 3 * n + 1 by omega,
    even_to i (n := 3 * n + 1) (m := (3 * n + 1) / 2) (by omega),
    ← odd_to i (n := n) (m := (3 * n + 1) / 2) (by omega) (by omega)]

theorem peel_step (i : Inv f) {n : ℕ} (hn : n % 12 = 11) :
    f (2 * n + 1) - f n = f (2 * ((2 * n - 1) / 3) + 1) - f ((2 * n - 1) / 3) := by
  rw [odd_to i (n := (2 * n - 1) / 3) (m := n) (by omega) (by omega),
    odd_to i (n := 2 * ((2 * n - 1) / 3) + 1) (m := 2 * n + 1) (by omega) (by omega)]

theorem end_three (i : Inv f) {u : ℕ} (hu : u % 2 = 1) :
    f (6 * u + 1) - f (3 * u) = X f (2 * u) - X f u := by
  unfold X
  rw [show 9 * (2 * u) + 2 = 18 * u + 2 by ring]
  have a : f (6 * u + 1) = f (9 * u + 2) := odd_to i (by omega) (by omega)
  have b : f (3 * u) = f (9 * u + 1) :=
    (odd_to i (by omega) (by omega : 3 * (3 * u) + 1 = 2 * ((9 * u + 1) / 2))).trans
      (even_to i (by omega)).symm
  have c : f (18 * u + 2) = f (9 * u + 1) := even_to i (by omega)
  have d : f (2 * u) = f u := even_to i rfl
  rw [a, b, c, d]
  ring

theorem end_seven (i : Inv f) {u : ℕ} (hu : u % 2 = 1) :
    f (12 * u + 3) - f (6 * u + 1) = X f u - X f (2 * (4 * u + 1)) := by
  unfold X
  rw [show 9 * (2 * (4 * u + 1)) + 2 = 72 * u + 20 by ring]
  have a : f (12 * u + 3) = f (18 * u + 5) := odd_to i (by omega) (by omega)
  have b : f (6 * u + 1) = f (9 * u + 2) := odd_to i (by omega) (by omega)
  have c : f (72 * u + 20) = f (18 * u + 5) :=
    (even_to i (by omega : 72 * u + 20 = 2 * (36 * u + 10))).trans (even_to i (by omega))
  have d : f (2 * (4 * u + 1)) = f u := (even_to i rfl).trans (four_add_one i hu)
  rw [a, b, c, d]
  ring

/-! ## The fold -/

theorem fold_step (i : Inv f) (w : ℕ) : X f (4 * w) = X f (3 * w) + (f w - f (3 * w)) := by
  unfold X
  have a : f (4 * w) = f w := (even_to i (by omega : 4 * w = 2 * (2 * w))).trans (even_to i rfl)
  have b : f (9 * (4 * w) + 2) = f (9 * (3 * w) + 2) :=
    (even_to i (by omega : 9 * (4 * w) + 2 = 2 * (18 * w + 1))).trans
      (odd_to i (by omega) (by omega))
  rw [a, b]
  ring

theorem two_odd (i : Inv f) {u : ℕ} (hu : u % 2 = 1) : X f (2 * u) = f u - f (3 * u) := by
  unfold X
  have a : f (2 * u) = f u := even_to i rfl
  have b : f (9 * (2 * u) + 2) = f (3 * u) :=
    calc f (9 * (2 * u) + 2) = f (9 * u + 1) := even_to i (by omega)
      _ = f ((9 * u + 1) / 2) := even_to i (by omega)
      _ = f (3 * u) := (odd_to i (by omega) (by omega)).symm
  rw [a, b]

theorem decomp {t : ℕ} (ht : 0 < t) : ∃ d l u, d ≤ 1 ∧ u % 2 = 1 ∧ t = 2 ^ d * 4 ^ l * u := by
  obtain ⟨k, u, hu, e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t ≠ 0)
  refine ⟨k % 2, k / 2, u, by omega, Nat.odd_iff.mp hu, ?_⟩
  rw [e]
  conv_lhs => rw [← Nat.mod_add_div k 2]
  rw [pow_add, pow_mul]
  norm_num

theorem three_le (d l u : ℕ) : 3 ^ l * u ≤ 2 ^ d * 4 ^ l * u := by
  have a : 3 ^ l ≤ 4 ^ l := Nat.pow_le_pow_left (by decide) l
  have b : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  calc 3 ^ l * u ≤ 4 ^ l * u := Nat.mul_le_mul_right u a
    _ = 1 * 4 ^ l * u := by ring
    _ ≤ 2 ^ d * 4 ^ l * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_right _ b)

/-! ## The reduction, by induction on a bound -/

/-- Both claims for indices below `N`. -/
structure Upto (f : ℕ → ℤ) (N : ℕ) : Prop where
  k : ∀ r, r < N → r % 2 = 1 → K f r ≠ 0 →
    ∃ j, j % 2 = 1 ∧ 3 * j ≤ r ∧ (4 * j < r ∨ r % 24 = 15) ∧ X f j ≠ 0
  x : ∀ d l u, d ≤ 1 → u % 2 = 1 → 2 ^ d * 4 ^ l * u < N → X f (2 ^ d * 4 ^ l * u) ≠ 0 →
    ∃ j, j % 2 = 1 ∧ j ≤ 3 ^ l * u ∧ X f j ≠ 0

theorem Upto.two (U : Upto f N) {v : ℕ} (hv : v % 2 = 1) (hN : 2 * v < N)
    (hx : X f (2 * v) ≠ 0) : ∃ j, j % 2 = 1 ∧ j ≤ v ∧ X f j ≠ 0 := by
  have := U.x 1 0 v le_rfl hv (by simpa using hN) (by simpa using hx)
  simpa using this

theorem Upto.any (U : Upto f N) {t : ℕ} (ht : 0 < t) (hN : t < N) (hx : X f t ≠ 0) :
    ∃ j, j % 2 = 1 ∧ j ≤ t ∧ X f j ≠ 0 := by
  obtain ⟨d, l, u, hd, hu, rfl⟩ := decomp ht
  obtain ⟨j, hj, hb, hxj⟩ := U.x d l u hd hu hN hx
  exact ⟨j, hj, hb.trans (three_le d l u), hxj⟩

theorem x_step (i : Inv f) (U : Upto f N) {d l u : ℕ} (hd : d ≤ 1) (hu : u % 2 = 1)
    (hN : 2 ^ d * 4 ^ l * u = N) (hx : X f (2 ^ d * 4 ^ l * u) ≠ 0) :
    ∃ j, j % 2 = 1 ∧ j ≤ 3 ^ l * u ∧ X f j ≠ 0 := by
  rcases l with _ | l
  · interval_cases d
    · exact ⟨u, hu, by simp, by simpa using hx⟩
    · obtain ⟨h, z, a, F, c⟩ := data hu
      have sa := c.small
      simp only [pow_zero, pow_one, mul_one, one_mul] at hx hN ⊢
      interval_cases a
      · rw [double_zero i c rfl] at hx
        exact ⟨u, hu, le_rfl, hx⟩
      · rw [double_one i c rfl] at hx
        obtain ⟨j, hj, h3, -, hxj⟩ := U.k u (by omega) hu hx
        exact ⟨j, hj, by omega, hxj⟩
  · have e : 2 ^ d * 4 ^ (l + 1) * u = 4 * (2 ^ d * 4 ^ l * u) := by ring
    have e3 : 3 * (2 ^ d * 4 ^ l * u) = 2 ^ d * 4 ^ l * (3 * u) := by ring
    rw [e, fold_step i, e3, halve_four i, halve_four i, ← two_odd i hu] at hx
    have hpos : 0 < 2 ^ d * 4 ^ l * u :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by omega)
    have hu3 := three_le d l u
    have h3u : 2 ^ d * 4 ^ l * (3 * u) = 3 * (2 ^ d * 4 ^ l * u) := by ring
    by_cases h1 : X f (2 ^ d * 4 ^ l * (3 * u)) = 0
    · rw [h1, zero_add] at hx
      have hu1 : u ≤ 2 ^ d * 4 ^ l * u := le_trans (by
        calc u = 3 ^ 0 * u := by simp
          _ ≤ 3 ^ l * u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega)))
        hu3
      obtain ⟨j, hj, hb, hxj⟩ := U.two hu (by omega) hx
      refine ⟨j, hj, le_trans hb ?_, hxj⟩
      calc u = 3 ^ 0 * u := by simp
        _ ≤ 3 ^ (l + 1) * u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega))
    · obtain ⟨j, hj, hb, hxj⟩ := U.x d l (3 * u) hd (by omega) (by omega) h1
      exact ⟨j, hj, by rw [pow_succ]; linarith, hxj⟩

theorem peel (i : Inv f) (U : Upto f N) : ∀ n, 2 * n + 1 ≤ N → n % 4 = 3 →
    f (2 * n + 1) - f n ≠ 0 →
    ∃ j, j % 2 = 1 ∧ 3 * j ≤ 2 * n + 1 ∧ (4 * j < 2 * n + 1 ∨ n % 12 = 7) ∧ X f j ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hN hn hk
    have h12 : n % 12 = 3 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
    rcases h12 with h | h | h
    · obtain ⟨u, rfl⟩ : ∃ u, n = 3 * u := ⟨n / 3, by omega⟩
      have hu : u % 2 = 1 := by omega
      rw [show 2 * (3 * u) + 1 = 6 * u + 1 by ring, end_three i hu] at hk
      by_cases h2 : X f (2 * u) = 0
      · rw [h2, zero_sub, neg_ne_zero] at hk
        exact ⟨u, hu, by omega, Or.inl (by omega), hk⟩
      · obtain ⟨j, hj, hb, hxj⟩ := U.two hu (by omega) h2
        exact ⟨j, hj, by omega, Or.inl (by omega), hxj⟩
    · obtain ⟨u, rfl⟩ : ∃ u, n = 6 * u + 1 := ⟨n / 6, by omega⟩
      have hu : u % 2 = 1 := by omega
      rw [show 2 * (6 * u + 1) + 1 = 12 * u + 3 by ring, end_seven i hu] at hk
      by_cases h2 : X f u = 0
      · rw [h2, zero_sub, neg_ne_zero] at hk
        obtain ⟨j, hj, hb, hxj⟩ := U.two (v := 4 * u + 1) (by omega) (by omega) hk
        exact ⟨j, hj, by omega, Or.inr h, hxj⟩
      · exact ⟨u, hu, by omega, Or.inl (by omega), h2⟩
    · rw [peel_step i h] at hk
      obtain ⟨j, hj, h3, h4, hxj⟩ :=
        ih ((2 * n - 1) / 3) (by omega) (by omega) (by omega) hk
      exact ⟨j, hj, by omega, Or.inl (by omega), hxj⟩

theorem k_step (i : Inv f) (U : Upto f N) {r : ℕ} (hr : r % 2 = 1) (hN : r = N)
    (hk : K f r ≠ 0) :
    ∃ j, j % 2 = 1 ∧ 3 * j ≤ r ∧ (4 * j < r ∨ r % 24 = 15) ∧ X f j ≠ 0 := by
  have h8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  obtain ⟨k, hk8⟩ : ∃ k, r = 8 * k + r % 8 := ⟨r / 8, by omega⟩
  rcases h8 with h | h | h | h
  · rw [h] at hk8
    subst hk8
    rw [k_one i] at hk
    rcases Nat.eq_zero_or_pos k with k0 | kpos
    · subst k0
      simp at hk
    · by_cases h2 : X f (2 * k) = 0
      · rw [h2, zero_sub, neg_ne_zero] at hk
        obtain ⟨j, hj, hb, hxj⟩ := U.any kpos (by omega) hk
        exact ⟨j, hj, by omega, Or.inl (by omega), hxj⟩
      · obtain ⟨j, hj, hb, hxj⟩ := U.any (by omega) (by omega) h2
        exact ⟨j, hj, by omega, Or.inl (by omega), hxj⟩
  · rw [h] at hk8
    subst hk8
    rcases Nat.mod_two_eq_zero_or_one k with k2 | k2
    · exact absurd (k_three_even i k2) hk
    · rw [k_three_odd i k2, neg_ne_zero] at hk
      obtain ⟨j, hj, hb, hxj⟩ := U.any (by omega) (by omega) hk
      exact ⟨j, hj, by omega, Or.inl (by omega), hxj⟩
  · rw [h] at hk8
    subst hk8
    rw [k_five i] at hk
    exact ⟨2 * k + 1, by omega, by omega, Or.inl (by omega), hk⟩
  · rw [h] at hk8
    subst hk8
    have e : 8 * k + 7 = 2 * (4 * k + 3) + 1 := by ring
    rw [e, k_seven i (by omega)] at hk
    obtain ⟨j, hj, h3, h4, hxj⟩ := peel i U (4 * k + 3) (by omega) (by omega) hk
    exact ⟨j, hj, by omega, by omega, hxj⟩

theorem upto (i : Inv f) : ∀ N, Upto f N := by
  intro N
  induction N with
  | zero => exact ⟨fun r h => absurd h (by omega), fun d l u _ _ h => absurd h (by omega)⟩
  | succ N U =>
    refine ⟨fun r hr ho hk => ?_, fun d l u hd hu hN hx => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | h
      · exact U.k r h ho hk
      · exact k_step i U ho h hk
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hN with h | h
      · exact U.x d l u hd hu h hx
      · exact x_step i U hd hu h hx

/-! ## Main statements -/

/-- `K r ≠ 0` at an odd `r` gives a smaller odd discrepancy. -/
theorem smaller (i : Inv f) {r : ℕ} (hr : r % 2 = 1) (hk : K f r ≠ 0) :
    ∃ j, j % 2 = 1 ∧ 3 * j ≤ r ∧ (4 * j < r ∨ r % 24 = 15) ∧ X f j ≠ 0 :=
  (upto i (r + 1)).k r (by omega) hr hk

/-- At an odd `r` prime to 3, `K r ≠ 0` gives an odd discrepancy at `j` with `4j < r`
(the exception `r ≡ 15 (mod 24)` of `smaller` is divisible by 3). -/
theorem smaller_unit (i : Inv f) {r : ℕ} (hr : r % 2 = 1) (h3 : r % 3 ≠ 0) (hk : K f r ≠ 0) :
    ∃ j, j % 2 = 1 ∧ 4 * j < r ∧ X f j ≠ 0 := by
  obtain ⟨j, hj, -, h4, hx⟩ := smaller i hr hk
  exact ⟨j, hj, by omega, hx⟩

/-- `X t ≠ 0` at `t = 2^d 4^ℓ u` gives an odd discrepancy at most `3^ℓ u`. -/
theorem reduce (i : Inv f) {d l u : ℕ} (hd : d ≤ 1) (hu : u % 2 = 1)
    (hx : X f (2 ^ d * 4 ^ l * u) ≠ 0) : ∃ j, j % 2 = 1 ∧ j ≤ 3 ^ l * u ∧ X f j ≠ 0 :=
  (upto i (2 ^ d * 4 ^ l * u + 1)).x d l u hd hu (by omega) hx

/-- A nonzero odd discrepancy passes to the return in the same sign, or a smaller odd
discrepancy exists. -/
theorem return_or_smaller (i : Inv f) (c : Data r h z a F) :
    X f F = X f r ∨ ∃ j, j % 2 = 1 ∧ 3 * j ≤ r ∧ (4 * j < r ∨ r % 24 = 15) ∧ X f j ≠ 0 := by
  by_cases hk : K f r = 0
  · left
    rw [transfer i c, hk, zero_add]
  · exact Or.inr (smaller i c.odd hk)

/-- Below the least odd discrepancy `T`, odd discrepancies at `r < 3T`, and at `r ≤ 4T` with
`r ≢ 15 (mod 24)`, return in exactly the same sign. -/
theorem propagate (i : Inv f) (c : Data r h z a F) {T : ℕ}
    (least : ∀ j, j % 2 = 1 → j < T → X f j = 0)
    (hr : r < 3 * T ∨ (r ≤ 4 * T ∧ r % 24 ≠ 15)) : X f F = X f r := by
  rcases return_or_smaller i c with e | ⟨j, hj, h3, h4, hxj⟩
  · exact e
  · exact absurd (least j hj (by omega)) hxj

/-! ## The same statements for a predicate -/

open Classical in
/-- The indicator of a predicate as an integer label. -/
noncomputable def ind (P : ℕ → Prop) (n : ℕ) : ℤ := if P n then 1 else 0

theorem ind_inv {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Inv (ind P) := by
  intro n
  unfold ind
  by_cases h : P n
  · simp [h, (inv n).mp h]
  · have g : ¬P (shortcutStep n) := fun g => h ((inv n).mpr g)
    simp [h, g]

theorem ind_eq {P : ℕ → Prop} {a b : ℕ} : ind P a = ind P b ↔ (P a ↔ P b) := by
  unfold ind
  by_cases ha : P a <;> by_cases hb : P b <;> simp [ha, hb]

theorem ind_x {P : ℕ → Prop} {t : ℕ} : X (ind P) t ≠ 0 ↔ ¬(P t ↔ P (9 * t + 2)) := by
  rw [X, Ne, sub_eq_zero, ind_eq]

theorem ind_k {P : ℕ → Prop} {r : ℕ} : K (ind P) r ≠ 0 ↔ ¬(P r ↔ P ((3 * r - 1) / 2)) := by
  rw [K, Ne, sub_eq_zero, ind_eq]

/-- Predicate form of `smaller`. -/
theorem label_smaller {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {r : ℕ}
    (hr : r % 2 = 1) (hk : ¬(P r ↔ P ((3 * r - 1) / 2))) :
    ∃ j, j % 2 = 1 ∧ 3 * j ≤ r ∧ (4 * j < r ∨ r % 24 = 15) ∧ ¬(P j ↔ P (9 * j + 2)) := by
  obtain ⟨j, hj, h3, h4, hx⟩ := smaller (ind_inv inv) hr (ind_k.mpr hk)
  exact ⟨j, hj, h3, h4, ind_x.mp hx⟩

/-- Predicate form of `return_or_smaller`: `F` keeps the label of `r` and `Y F` that of
`Y r`, or a smaller odd discrepancy exists. -/
theorem label_return {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (c : Data r h z a F) :
    ((P F ↔ P r) ∧ (P (9 * F + 2) ↔ P (9 * r + 2))) ∨
      ∃ j, j % 2 = 1 ∧ 3 * j ≤ r ∧ (4 * j < r ∨ r % 24 = 15) ∧ ¬(P j ↔ P (9 * j + 2)) := by
  have i := ind_inv inv
  have up : P (9 * F + 2) ↔ P (9 * r + 2) := ind_eq.mp (c.upper i).symm
  by_cases hk : P r ↔ P ((3 * r - 1) / 2)
  · exact Or.inl ⟨(ind_eq.mp (c.lower i)).symm.trans hk.symm, up⟩
  · exact Or.inr (label_smaller inv c.odd hk)

/-- Predicate form of `propagate`. -/
theorem label_propagate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (c : Data r h z a F) {T : ℕ} (least : ∀ j, j % 2 = 1 → j < T → (P j ↔ P (9 * j + 2)))
    (hr : r < 3 * T ∨ (r ≤ 4 * T ∧ r % 24 ≠ 15)) :
    (P F ↔ P r) ∧ (P (9 * F + 2) ↔ P (9 * r + 2)) := by
  rcases label_return inv c with e | ⟨j, hj, h3, h4, hx⟩
  · exact e
  · exact absurd (least j hj (by omega)) hx

#print axioms iter
#print axioms halve_four
#print axioms four_add_one
#print axioms data
#print axioms Data.lower
#print axioms Data.upper
#print axioms Data.double_base
#print axioms Data.double_one
#print axioms Data.double_zero
#print axioms transfer
#print axioms double_one
#print axioms double_zero
#print axioms k_one
#print axioms k_three_odd
#print axioms k_three_even
#print axioms k_five
#print axioms k_seven
#print axioms peel_step
#print axioms end_three
#print axioms end_seven
#print axioms fold_step
#print axioms two_odd
#print axioms decomp
#print axioms upto
#print axioms smaller
#print axioms smaller_unit
#print axioms reduce
#print axioms return_or_smaller
#print axioms propagate
#print axioms ind_inv
#print axioms label_smaller
#print axioms label_return
#print axioms label_propagate

end CollatzConjecture.PairedSignedReturns
