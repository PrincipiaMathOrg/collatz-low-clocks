import Mathlib

/-!
# Affine labels and clock classification for the arbitrary-centre reduction

Part `lean-1bdc31e94ffe`, note n-f3b8f89f73. This supplies the instantiation layer behind
the landed abstract cores `ArbitraryCentreReduction` and `ArbitraryCentreExcessCore`:

* `label`: the signed shortcut map `sT` on `ℤ` acts affinely on a `2^J`-cylinder, i.e.
  `sT^[j] (n + 2^J U) = sT^[j] n + 2^(J-j) 3^(o_j n) U` for `j ≤ J` (this gives both the
  donor labels `α_j U + β_j` and, with `U := 3^b U`, the receiver labels);
* `release`, `release_neg_one`, `release_neg_two`: after the release clock the donor
  follows the orbit of `a ∈ {-1, -2}`, with `o_s = s` resp. `o_s = s - 1` and value `-1`;
* `two_three_zpow_inj`, `mixed_collapse`: equal slopes `2^u 3^v` force equal exponents,
  so the clocks satisfy `J - j = r - l`, and mixed pre/post-release cases collapse to
  the boundary;
* `growth_upper`, `growth_lower`: the two-sided intercept bound
  `|n| ≤ 2^j |sT^[j] n|` and `2^j (|sT^[j] n| + 1) ≤ 3^j (|n| + 1)`; the upper one is an
  equality at `n = 1`, `j = 1`.
-/

namespace CollatzConjecture.ArbitraryCentreAffineLabels

/-- The signed shortcut map on `ℤ`. -/
def sT (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `1` on an odd step, `0` on an even step. -/
def oddBit (n : ℤ) : ℕ := if n % 2 = 0 then 0 else 1

/-- Number of odd steps among the first `j` steps of the signed orbit of `n`. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | j + 1, n => oddCount j n + oddBit (sT^[j] n)

theorem sT_add_two_mul (m c : ℤ) : sT (m + 2 * c) = sT m + 3 ^ oddBit m * c := by
  have hp : (m + 2 * c) % 2 = m % 2 := by omega
  unfold sT oddBit
  rw [hp]
  split_ifs <;> simp <;> omega

/-- **Affine labels.** On the cylinder `n + 2^J ℤ` the first `j ≤ J` signed steps are affine
in the address, with slope `2^(J-j) 3^(o_j)`. -/
theorem label (n U : ℤ) (J : ℕ) :
    ∀ j, j ≤ J → sT^[j] (n + 2 ^ J * U) = sT^[j] n + 2 ^ (J - j) * 3 ^ oddCount j n * U := by
  intro j
  induction j with
  | zero => intro _; simp [oddCount]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have hJ : J - j = (J - (j + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hJ]
    have : sT^[j] n + 2 ^ (J - (j + 1) + 1) * 3 ^ oddCount j n * U
        = sT^[j] n + 2 * (2 ^ (J - (j + 1)) * 3 ^ oddCount j n * U) := by ring
    rw [this, sT_add_two_mul]
    simp only [oddCount, pow_add]
    ring

/-- At the release clock `j = J` the slope is the pure power `3^(o_J)`. -/
theorem label_full (n U : ℤ) (J : ℕ) :
    sT^[J] (n + 2 ^ J * U) = sT^[J] n + 3 ^ oddCount J n * U := by
  rw [label n U J J le_rfl]; simp

theorem sT_neg_one : sT (-1) = -1 := by decide
theorem sT_neg_two : sT (-2) = -1 := by decide

theorem iterate_neg_one (s : ℕ) : sT^[s] (-1) = -1 :=
  Function.iterate_fixed sT_neg_one s

theorem oddCount_neg_one (s : ℕ) : oddCount s (-1) = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [oddCount, ih, iterate_neg_one, oddBit]

theorem iterate_neg_two (s : ℕ) : sT^[s + 1] (-2) = -1 := by
  rw [Function.iterate_succ_apply, sT_neg_two, iterate_neg_one]

theorem oddCount_neg_two (s : ℕ) : oddCount (s + 1) (-2) = s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [oddCount, ih, iterate_neg_two]; simp [oddBit]

/-- **Release.** If the release value `x + 3^e U` lies in the cylinder `a + 2^K ℤ`, then for
`s ≤ K` the next `s` steps follow the orbit of `a`, affinely in the quotient `V`. -/
theorem release (x a U V : ℤ) (e K s : ℕ) (hs : s ≤ K)
    (hrel : 3 ^ e * U = (a - x) + 2 ^ K * V) :
    sT^[s] (x + 3 ^ e * U) = sT^[s] a + 2 ^ (K - s) * 3 ^ oddCount s a * V := by
  have : x + 3 ^ e * U = a + 2 ^ K * V := by rw [hrel]; ring
  rw [this, label a V K s hs]

/-- Phase `a = -1`: all-odd word, `o_s = s`, target value `-1`. -/
theorem release_neg_one (x U V : ℤ) (e K s : ℕ) (hs : s ≤ K)
    (hrel : 3 ^ e * U = (-1 - x) + 2 ^ K * V) :
    sT^[s] (x + 3 ^ e * U) = -1 + 2 ^ (K - s) * 3 ^ s * V := by
  rw [release x (-1) U V e K s hs hrel, iterate_neg_one, oddCount_neg_one]

/-- Phase `a = -2`: even-then-all-odd word, `o_{s+1} = s`, target value `-1`. -/
theorem release_neg_two (x U V : ℤ) (e K s : ℕ) (hs : s + 1 ≤ K)
    (hrel : 3 ^ e * U = (-2 - x) + 2 ^ K * V) :
    sT^[s + 1] (x + 3 ^ e * U) = -1 + 2 ^ (K - (s + 1)) * 3 ^ s * V := by
  rw [release x (-2) U V e K (s + 1) hs hrel, iterate_neg_two, oddCount_neg_two]

theorem padic_two_two : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
theorem padic_three_three : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by norm_num)

theorem padic_two_three : padicValRat 2 (3 : ℚ) = 0 := by
  have : ((3 : ℕ) : ℚ) = (3 : ℚ) := by norm_num
  rw [← this, padicValRat.of_nat]; simp

theorem padic_three_two : padicValRat 3 (2 : ℚ) = 0 := by
  have : ((2 : ℕ) : ℚ) = (2 : ℚ) := by norm_num
  rw [← this, padicValRat.of_nat]; simp

theorem val_two (u v : ℤ) : padicValRat 2 ((2 : ℚ) ^ u * 3 ^ v) = u := by
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    padicValRat.zpow, padicValRat.zpow, padic_two_two, padic_two_three]; ring

theorem val_three (u v : ℤ) : padicValRat 3 ((2 : ℚ) ^ u * 3 ^ v) = v := by
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    padicValRat.zpow, padicValRat.zpow, padic_three_three, padic_three_two]; ring

/-- **Clock classification.** Slopes `2^u 3^v` (integer exponents) are equal only when the
exponents are. -/
theorem two_three_zpow_inj {u v u' v' : ℤ}
    (h : (2 : ℚ) ^ u * 3 ^ v = 2 ^ u' * 3 ^ v') : u = u' ∧ v = v' := by
  constructor
  · have := congrArg (padicValRat 2) h; rwa [val_two, val_two] at this
  · have := congrArg (padicValRat 3) h; rwa [val_three, val_three] at this

theorem two_three_zpow_iff (u v u' v' : ℤ) :
    (2 : ℚ) ^ u * 3 ^ v = 2 ^ u' * 3 ^ v' ↔ u = u' ∧ v = v' :=
  ⟨two_three_zpow_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Mixed cases collapse: with the `2`-exponents equal (`J - j = r - l`), a pre-release
donor clock against a post-release receiver clock meets only at the boundary. -/
theorem mixed_collapse {J j r l : ℕ} (h : (J : ℤ) - j = r - l) (hj : j ≤ J) (hl : r ≤ l) :
    j = J ∧ l = r := by omega

/-- Post-release on both sides: the common excess clock `s := j - J = l - r`. -/
theorem post_post {J j r l : ℕ} (h : (J : ℤ) - j = r - l) (hj : J ≤ j) :
    r ≤ l ∧ j - J = l - r := by omega

theorem sT_two_mul (m : ℤ) : 2 * sT m = m ∨ 2 * sT m = 3 * m + 1 := by
  unfold sT; split_ifs <;> omega

/-- One-step two-sided growth: `|m| ≤ 2 |sT m|` and `2 (|sT m| + 1) ≤ 3 (|m| + 1)`. -/
theorem step_bounds (m : ℤ) : |m| ≤ 2 * |sT m| ∧ 2 * (|sT m| + 1) ≤ 3 * (|m| + 1) := by
  rcases sT_two_mul m with h | h
  · rcases abs_cases (sT m) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases m with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> omega
  · rcases abs_cases (sT m) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases m with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> omega

/-- **Intercept bounds**, two-sided: `|n| ≤ 2^j |sT^[j] n|` and
`2^j (|sT^[j] n| + 1) ≤ 3^j (|n| + 1)`. -/
theorem growth_lower (n : ℤ) (j : ℕ) : |n| ≤ 2 ^ j * |sT^[j] n| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := (step_bounds (sT^[j] n)).1
    have h2 : (0 : ℤ) ≤ 2 ^ j := by positivity
    nlinarith

theorem growth_upper (n : ℤ) (j : ℕ) : 2 ^ j * (|sT^[j] n| + 1) ≤ 3 ^ j * (|n| + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have := (step_bounds (sT^[j] n)).2
    have h2 : (0 : ℤ) ≤ 2 ^ j := by positivity
    nlinarith

/-- The upper bound is attained: `n = 1`, `j = 1`. -/
theorem growth_upper_sharp : 2 ^ 1 * (|sT^[1] 1| + 1) = 3 ^ 1 * (|(1 : ℤ)| + 1) := by decide

/-- The lower bound is attained on every even power: `n = 2^j`. -/
theorem growth_lower_sharp (j : ℕ) : |(2 : ℤ) ^ j| = 2 ^ j * |sT^[j] (2 ^ j)| := by
  have : ∀ i, i ≤ j → sT^[i] ((2 : ℤ) ^ j) = 2 ^ (j - i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hji : j - i = (j - (i + 1)) + 1 := by omega
      rw [hji, pow_succ]; unfold sT; simp
  rw [this j le_rfl]; simp

#print axioms label
#print axioms release_neg_two
#print axioms two_three_zpow_iff
#print axioms growth_upper

end CollatzConjecture.ArbitraryCentreAffineLabels
