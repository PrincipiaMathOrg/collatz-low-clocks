import Collatz.Community.Ledger.SparseExponentialFamily
import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# Label-only Q on the sub-ray `3^42 ∣ 2^(N+5) − 199` of the S-ray

Part lean-e6b8f00d0c7e; hand proof n-0602ecb40e (@kapoiosallos). `B = (2^N − 2)/27`.
* Lower arm: `T^[7] B = 2^(N−7) + 1`, then the trivial-cycle ladder gives
  `T^[7+2s] B = 3^s 2^(N−7−2s) + 1` (clock 81 for `s = 37`, clock 97 for `s = 45`).
* Upper arm: `T^[2] (9B − 1) = 2^(N−2) − 1`; the label `f = 2^(k−3) m − 1`, `3^k m = 2^(N+5) − 199`,
  reaches `(2^(N+7) − 1039)/243` by the odd tower, then `2^(N−2) − 1` by `OOEOEEOOE`.
* `sub_ray42`: labels of all `x` with `196609 x ≤ B` give `Q(B)`; `sub_ray48`: the `3^48`
  variant at `9·196609`; `sub_ray42_step`: `N ≡ 37 (mod 162)`, `B ≡ 10 (mod 144)` and
  `OneFamilyBoundedRank.Step P ((B−10)/144)` (for `199 < 2^(N+5)`; when `N ≤ 2` the truncated
  `2^(N+5) − 199` is `0` and only the trivial `B = 0` case occurs).
No large numeral is evaluated: everything is symbolic in `N`.
-/

namespace CollatzConjecture.OneFamilySubRay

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

theorem low_seven (u : ℕ) :
    shortcutStep^[7] (90 + 128 * u) = 20 + 27 * u :=
  iter_step (st (y := 45 + 64 * u) (by omega))
    (iter_step (st (y := 68 + 96 * u) (by omega))
    (iter_step (st (y := 34 + 48 * u) (by omega))
    (iter_step (st (y := 17 + 24 * u) (by omega))
    (iter_step (st (y := 26 + 36 * u) (by omega))
    (iter_step (st (y := 13 + 18 * u) (by omega))
    (iter_step (st (y := 20 + 27 * u) (by omega))
    (rfl)))))))

theorem up_nine (v : ℕ) :
    shortcutStep^[9] (139 + 512 * v) = 67 + 243 * v :=
  iter_step (st (y := 209 + 768 * v) (by omega))
    (iter_step (st (y := 314 + 1152 * v) (by omega))
    (iter_step (st (y := 157 + 576 * v) (by omega))
    (iter_step (st (y := 236 + 864 * v) (by omega))
    (iter_step (st (y := 118 + 432 * v) (by omega))
    (iter_step (st (y := 59 + 216 * v) (by omega))
    (iter_step (st (y := 89 + 324 * v) (by omega))
    (iter_step (st (y := 134 + 486 * v) (by omega))
    (iter_step (st (y := 67 + 243 * v) (by omega))
    (rfl)))))))))

theorem ladder_two (y : ℕ) :
    shortcutStep^[2] (1 + 4 * y) = 1 + 3 * y :=
  iter_step (st (y := 2 + 6 * y) (by omega))
    (iter_step (st (y := 1 + 3 * y) (by omega))
    (rfl))

private theorem label_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x)
  | 0, _ => Iff.rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (label_iter hp n _)

/-- The trivial-cycle ladder: `T^[2n] (1 + 4^n x) = 1 + 3^n x`. -/
theorem ladder (n x : ℕ) : shortcutStep^[2 * n] (1 + 4 ^ n * x) = 1 + 3 ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply,
      show 4 ^ (n + 1) * x = 4 * (4 ^ n * x) by ring, ladder_two,
      show 3 * (4 ^ n * x) = 4 ^ n * (3 * x) by ring, ih]
    ring

/-- Seven steps from `B = (2^N − 2)/27` reach `2^(N−7) + 1`. -/
theorem lower_seven {B N : ℕ} (hN : 7 ≤ N) (hB : 27 * B + 2 = 2 ^ N) :
    shortcutStep^[7] B = 2 ^ (N - 7) + 1 := by
  have e : 2 ^ N = 2 ^ 7 * 2 ^ (N - 7) := by rw [← pow_add, Nat.add_sub_cancel' hN]
  norm_num at e
  generalize 2 ^ (N - 7) = Z at e ⊢
  rw [e] at hB
  obtain ⟨u, rfl⟩ : ∃ u, Z = 19 + 27 * u := ⟨Z / 27, by omega⟩
  rw [show B = 90 + 128 * u by omega, low_seven]
  omega

/-- **Lower arm** at clock `7 + 2s`: `T^[7+2s] B = 3^s 2^(N−7−2s) + 1`. -/
theorem lower_arm {B N s : ℕ} (hs : 7 + 2 * s ≤ N) (hB : 27 * B + 2 = 2 ^ N) :
    shortcutStep^[7 + 2 * s] B = 3 ^ s * 2 ^ (N - 7 - 2 * s) + 1 := by
  rw [show 7 + 2 * s = 2 * s + 7 by ring, Function.iterate_add_apply,
    lower_seven (by omega) hB]
  have e : 2 ^ (N - 7) = 4 ^ s * 2 ^ (N - 7 - 2 * s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [e, add_comm, ladder]
  ring

/-- Two steps from `9B − 1` reach `2^(N−2) − 1`. -/
theorem upper_two {B N : ℕ} (hN : 2 ≤ N) (hB : 27 * B + 2 = 2 ^ N) :
    shortcutStep^[2] (9 * B - 1) = 2 ^ (N - 2) - 1 := by
  have e : 2 ^ N = 2 ^ 2 * 2 ^ (N - 2) := by rw [← pow_add, Nat.add_sub_cancel' hN]
  norm_num at e
  generalize 2 ^ (N - 2) = Y at e ⊢
  rw [e] at hB
  exact iter_step (st (y := 2 * Y - 2) (by omega)) (iter_step (st (y := Y - 1) (by omega)) rfl)

/-- Nine steps (parity word `OOEOEEOOE`) from `z = (2^(N+7) − 1039)/243` reach `2^(N−2) − 1`. -/
theorem upper_nine {N z : ℕ} (hz : 243 * z + 1039 = 512 * 2 ^ (N - 2)) :
    shortcutStep^[9] z = 2 ^ (N - 2) - 1 := by
  generalize 2 ^ (N - 2) = Y at hz ⊢
  obtain ⟨v, rfl⟩ : ∃ v, Y = 68 + 243 * v := ⟨Y / 243, by omega⟩
  rw [show z = 139 + 512 * v by omega, up_nine]
  omega

/-- **Upper label.** With `3^k m + 199 = 2^(N+5)`, the label `f = 2^(k−3) m − 1` reaches
`2^(N−2) − 1` in `(k−5) + 9` steps (odd tower, then `upper_nine`). -/
theorem upper_label {N k m : ℕ} (hk : 5 ≤ k) (hN : 2 ≤ N) (hm : 3 ^ k * m + 199 = 2 ^ (N + 5)) :
    shortcutStep^[9 + (k - 5)] (2 ^ (k - 3) * m - 1) = 2 ^ (N - 2) - 1 := by
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | p
    · exfalso
      rw [show N + 5 = (N + 4) + 1 by ring, pow_succ] at hm
      omega
    · exact p
  rw [Function.iterate_add_apply]
  have ef : 2 ^ (k - 3) * m = 2 ^ (k - 5) * (4 * m) := by
    rw [show k - 3 = (k - 5) + 2 by omega, pow_add]; ring
  rw [ef, SparseExponentialFamily.tower (k - 5) (4 * m) (by omega)]
  apply upper_nine
  have e3 : 3 ^ 5 * 3 ^ (k - 5) = 3 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have e2 : 2 ^ (N + 5) = 2 ^ 7 * 2 ^ (N - 2) := by
    rw [← pow_add]; congr 1; omega
  norm_num at e3 e2
  have p : 0 < 3 ^ (k - 5) * m := by positivity
  rw [← e3, e2] at hm
  have hm' : 243 * (3 ^ (k - 5) * m) + 199 = 128 * 2 ^ (N - 2) := by rw [← hm]; ring
  rw [show 3 ^ (k - 5) * (4 * m) = 4 * (3 ^ (k - 5) * m) by ring]
  generalize 3 ^ (k - 5) * m = q at hm' p ⊢
  omega

/-- **Core comparison.** If both arms land at labels of size at most `B / c`, then `Q(B)`. -/
theorem core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {N k s B m c : ℕ}
    (hk : 5 ≤ k) (hs : 7 + 2 * s ≤ N) (hB : 27 * B + 2 = 2 ^ N)
    (hm : 3 ^ k * m + 199 = 2 ^ (N + 5))
    (lab : ∀ x, 0 < x → c * x ≤ B → (P x ↔ P 1))
    (low : c * (3 ^ s * 2 ^ (N - 7 - 2 * s) + 1) ≤ B)
    (fpos : 0 < 2 ^ (k - 3) * m - 1) (up : c * (2 ^ (k - 3) * m - 1) ≤ B) :
    P B ↔ P (9 * B - 1) := by
  have a := label_iter hp (7 + 2 * s) B
  rw [lower_arm hs hB] at a
  have a1 := lab _ (by positivity) low
  have b := label_iter hp 2 (9 * B - 1)
  rw [upper_two (by omega) hB] at b
  have f := label_iter hp (9 + (k - 5)) (2 ^ (k - 3) * m - 1)
  rw [upper_label hk (by omega) hm] at f
  have f1 := lab _ fpos up
  exact a.trans (a1.trans (f1.symm.trans (f.trans b.symm)))

/-- The exponent: `3^42 m + 199 = 2^(N+5)` forces `N ≡ 37 (mod 162)` and `N ≥ 199`. -/
theorem exponent_facts {N m : ℕ} (hm : 3 ^ 42 * m + 199 = 2 ^ (N + 5)) :
    N % 162 = 37 ∧ 199 ≤ N := by
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | p
    · exfalso
      rw [show N + 5 = (N + 4) + 1 by ring, pow_succ] at hm
      omega
    · exact p
  have r243 : 2 ^ (N + 5) % 243 = 199 := by
    have d : 243 ∣ 3 ^ 42 * m := Dvd.dvd.mul_right (by norm_num) m
    obtain ⟨q, hq⟩ := d
    omega
  have per : 2 ^ (N + 5) % 243 = 2 ^ (N % 162 + 5) % 243 := by
    have h162 : Nat.ModEq 243 (2 ^ 162) 1 := by decide +kernel
    have e : N + 5 = (N % 162 + 5) + 162 * (N / 162) := by omega
    rw [e, pow_add, pow_mul]
    have := (Nat.ModEq.refl (2 ^ (N % 162 + 5))).mul (h162.pow (N / 162))
    simp only [one_pow, mul_one] at this
    exact this
  have table : ∀ r, r < 162 → 2 ^ (r + 5) % 243 = 199 → r = 37 := by decide +kernel
  have h37 := table (N % 162) (Nat.mod_lt _ (by norm_num)) (per ▸ r243)
  refine ⟨h37, ?_⟩
  by_contra hlt
  have big : 3 ^ 42 ≤ 2 ^ (N + 5) := by rw [← hm]; nlinarith
  have small : 2 ^ (N + 5) ≤ 2 ^ 66 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (2 : ℕ) ^ 66 < 3 ^ 42 := by norm_num
  omega

/-- The parent: for `N ≡ 37 (mod 162)`, `B = (2^N − 2)/27` has `27B + 2 = 2^N`, `B % 144 = 10`. -/
theorem parent_facts {N : ℕ} (h37 : N % 162 = 37) :
    27 * ((2 ^ N - 2) / 27) + 2 = 2 ^ N ∧ (2 ^ N - 2) / 27 % 144 = 10 := by
  obtain ⟨t, rfl⟩ : ∃ t, N = 37 + 162 * t := ⟨N / 162, by omega⟩
  have f := SparseExponentialFamily.family t
  have e : 2 ^ (37 + 162 * t) = 4 * 2 ^ (35 + 162 * t) := by
    rw [show 37 + 162 * t = 2 + (35 + 162 * t) by ring, pow_add]; norm_num
  unfold SparseExponentialFamily.famB at f
  rw [e] at f ⊢
  exact f

private theorem big_of_dvd {N k : ℕ} (hk : 1 ≤ k) (h : 3 ^ k ∣ 2 ^ (N + 5) - 199)
    (big : 199 < 2 ^ (N + 5)) : 3 ^ k * ((2 ^ (N + 5) - 199) / 3 ^ k) + 199 = 2 ^ (N + 5) := by
  rw [Nat.mul_div_cancel' h]; omega

private theorem low42 {w B : ℕ} (W : 0 < w) (hB : 27 * B + 2 = 2 ^ 81 * w) :
    196609 * (3 ^ 37 * w + 1) ≤ B := by
  have W1 : 1 ≤ w := W
  nlinarith [hB, W1]

private theorem low48 {w B : ℕ} (W : 0 < w) (hB : 27 * B + 2 = 2 ^ 97 * w) :
    9 * 196609 * (3 ^ 45 * w + 1) ≤ B := by
  have W1 : 1 ≤ w := W
  nlinarith [hB, W1]

private theorem up42 {m B X : ℕ} (hm : 3 ^ 42 * m + 199 = 32 * X) (hB : 27 * B + 2 = X) :
    196609 * (2 ^ 39 * m - 1) ≤ B := by
  have h2 : 196609 * (2 ^ 39 * m) ≤ B := by nlinarith [hm, hB]
  calc 196609 * (2 ^ 39 * m - 1) ≤ 196609 * (2 ^ 39 * m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ B := h2

private theorem up48 {m B X : ℕ} (hm : 3 ^ 48 * m + 199 = 32 * X) (hB : 27 * B + 2 = X) :
    9 * 196609 * (2 ^ 45 * m - 1) ≤ B := by
  have h2 : 9 * 196609 * (2 ^ 45 * m) ≤ B := by nlinarith [hm, hB]
  calc 9 * 196609 * (2 ^ 45 * m - 1) ≤ 9 * 196609 * (2 ^ 45 * m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ B := h2

private theorem fpos_of {k m : ℕ} (hk : 4 ≤ k) (mpos : 0 < m) : 0 < 2 ^ (k - 3) * m - 1 := by
  have h1 : 2 ^ (k - 3) ≤ 2 ^ (k - 3) * m := Nat.le_mul_of_pos_right _ mpos
  have h2 : 2 ≤ 2 ^ (k - 3) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Q on the sub-ray `3^42 ∣ 2^(N+5) − 199`.** For `B = (2^N − 2)/27` and labels of every
`x` with `196609 x ≤ B`, `P B ↔ P (9B − 1)`. -/
theorem sub_ray42 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {N : ℕ}
    (h : 3 ^ 42 ∣ 2 ^ (N + 5) - 199)
    (lab : ∀ x, 0 < x → 196609 * x ≤ (2 ^ N - 2) / 27 → (P x ↔ P 1)) :
    P ((2 ^ N - 2) / 27) ↔ P (9 * ((2 ^ N - 2) / 27) - 1) := by
  by_cases big : 199 < 2 ^ (N + 5)
  · have hm := big_of_dvd (by norm_num) h big
    generalize (2 ^ (N + 5) - 199) / 3 ^ 42 = m at hm
    obtain ⟨h37, h199⟩ := exponent_facts hm
    obtain ⟨hB, -⟩ := parent_facts h37
    generalize (2 ^ N - 2) / 27 = B at hB lab ⊢
    have mpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | p
      · exfalso
        rw [show N + 5 = (N + 4) + 1 by ring, pow_succ] at hm
        omega
      · exact p
    refine core hp (k := 42) (s := 37) (m := m) (by norm_num) (by omega) hB hm lab ?_ ?_ ?_
    · have e : 2 ^ N = 2 ^ 81 * 2 ^ (N - 81) := by rw [← pow_add]; congr 1; omega
      have W : 0 < 2 ^ (N - 81) := by positivity
      rw [show N - 7 - 2 * 37 = N - 81 from Nat.sub_sub N 7 (2 * 37)]
      rw [e] at hB
      exact low42 W hB
    · exact fpos_of (k := 42) (by norm_num) mpos
    · have e : 2 ^ (N + 5) = 32 * 2 ^ N := by rw [pow_add]; ring
      rw [e] at hm
      exact up42 hm hB
  · have hN : N ≤ 2 := by
      by_contra c
      have : 2 ^ 8 ≤ 2 ^ (N + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : (2 ^ N - 2) / 27 = 0 := by
      interval_cases N <;> norm_num
    rw [this]

/-- **Variant `3^48`, rank `9 · 196609`.** Lower arm at clock 97, label `2^45 m − 1`. -/
theorem sub_ray48 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {N : ℕ}
    (h : 3 ^ 48 ∣ 2 ^ (N + 5) - 199)
    (lab : ∀ x, 0 < x → 9 * 196609 * x ≤ (2 ^ N - 2) / 27 → (P x ↔ P 1)) :
    P ((2 ^ N - 2) / 27) ↔ P (9 * ((2 ^ N - 2) / 27) - 1) := by
  by_cases big : 199 < 2 ^ (N + 5)
  · have hm := big_of_dvd (by norm_num) h big
    generalize (2 ^ (N + 5) - 199) / 3 ^ 48 = m at hm
    have hm42 : 3 ^ 42 * (729 * m) + 199 = 2 ^ (N + 5) := by rw [← hm]; ring
    obtain ⟨h37, h199⟩ := exponent_facts hm42
    obtain ⟨hB, -⟩ := parent_facts h37
    generalize (2 ^ N - 2) / 27 = B at hB lab ⊢
    have mpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | p
      · exfalso
        rw [show N + 5 = (N + 4) + 1 by ring, pow_succ] at hm
        omega
      · exact p
    refine core hp (k := 48) (s := 45) (m := m) (by norm_num) (by omega) hB hm lab ?_ ?_ ?_
    · have e : 2 ^ N = 2 ^ 97 * 2 ^ (N - 97) := by rw [← pow_add]; congr 1; omega
      have W : 0 < 2 ^ (N - 97) := by positivity
      rw [show N - 7 - 2 * 45 = N - 97 from Nat.sub_sub N 7 (2 * 45)]
      rw [e] at hB
      exact low48 W hB
    · exact fpos_of (k := 48) (by norm_num) mpos
    · have e : 2 ^ (N + 5) = 32 * 2 ^ N := by rw [pow_add]; ring
      rw [e] at hm
      exact up48 hm hB
  · have hN : N ≤ 2 := by
      by_contra c
      have : 2 ^ 8 ≤ 2 ^ (N + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : (2 ^ N - 2) / 27 = 0 := by
      interval_cases N <;> norm_num
    rw [this]

/-- **Corollaries.** On the sub-ray (away from the degenerate `N ≤ 2`, where `2^(N+5) − 199`
truncates to `0`): `N ≡ 37 (mod 162)`, `B % 144 = 10`, and `Step P ((B − 10)/144)`. -/
theorem sub_ray42_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {N : ℕ}
    (h : 3 ^ 42 ∣ 2 ^ (N + 5) - 199) (big : 199 < 2 ^ (N + 5)) :
    N % 162 = 37 ∧ (2 ^ N - 2) / 27 % 144 = 10 ∧
      OneFamilyBoundedRank.Step P (((2 ^ N - 2) / 27 - 10) / 144) := by
  have hm := big_of_dvd (by norm_num) h big
  obtain ⟨h37, -⟩ := exponent_facts hm
  obtain ⟨-, h144⟩ := parent_facts h37
  refine ⟨h37, h144, ?_⟩
  intro _ lab
  have e : 10 + 144 * (((2 ^ N - 2) / 27 - 10) / 144) = (2 ^ N - 2) / 27 := by omega
  rw [e] at lab ⊢
  exact sub_ray42 hp h lab
#print axioms ladder
#print axioms lower_arm
#print axioms upper_two
#print axioms upper_nine
#print axioms upper_label
#print axioms core
#print axioms exponent_facts
#print axioms parent_facts
#print axioms sub_ray42
#print axioms sub_ray48
#print axioms sub_ray42_step
end CollatzConjecture.OneFamilySubRay
