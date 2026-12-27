import Mathlib

/-!
# Tower merges of the thinking-n peel, for 91 of the 2048 residues of `d`

For `d ≥ 1`, the `d`-tower is `B = oddpart(3^d - 1)`, `b(d-1) = oddpart(3^(d-1) - B)` and
`b j = oddpart(b(j+1) + 3^j)` down to `j = 0`, with `g(j+1) = v₂(b(j+1) + 3^j)`.
`TowerData` records the `d`-tower and the `(d+2)`-tower as hypotheses: each odd-part relation
is written as `x = 2^e * y` with `y` odd, so no `oddpart` function is needed.

* `towers_agree_r{r}_m{m}`: for every `d ≡ r (mod 2^m)`, the two towers agree, in `b` and in
  `g`, at every index `j ≤ d - (k+1)`. Here `k` is the class depth, 0 to 5. The range is sharp:
  in a numerical replay of 187 instances `d < 4200`, the towers differ at index `d - k`.
* `InMergeClass d`: `d` lies in one of the eighteen primitive classes (moduli 64 to 2048).
  `card_mergeClass_mod2048`: they cover exactly 91 of the 2048 residues (density `91/2048`).
* `towers_agree_of_mergeClass`, `pair_eq_of_mergeClass`: the uniform consequence. For
  `d ≥ 10` in a merge class, `(b 0, g 1, g 2, g 3, g 4)` is the same for `d` and `d + 2`.

Proof pattern. Write `3^(d-K-1) = 2^(m+2) t + w₀` (from `d mod 2^m`). Then every tower entry
above the merge index is an explicit affine form `A t + C` with `C` odd. Each 2-adic valuation
is constant on the class, and the two raw entries at the merge index differ by an exact power
of 2. `two_pow_mul_odd_inj` reads off each entry, and `tower_agree` carries the merge down to 0.
-/

namespace CollatzConjecture.TowerMergeMod2048

/-- Odd-part uniqueness: `2^g * b = 2^h * c` with `b, c` odd forces `g = h`, `b = c`. -/
theorem two_pow_mul_odd_inj {g h b c : ℕ} (hb : b % 2 = 1) (hc : c % 2 = 1)
    (e : 2 ^ g * b = 2 ^ h * c) : g = h ∧ b = c := by
  have side : ∀ {g h b c : ℕ}, c % 2 = 1 → g < h → 2 ^ g * b = 2 ^ h * c → b % 2 = 0 := by
    intro g h b c _ hlt e
    obtain ⟨k, rfl⟩ : ∃ k, h = g + (k + 1) := ⟨h - g - 1, by omega⟩
    rw [pow_add, mul_assoc] at e
    have := Nat.eq_of_mul_eq_mul_left (pow_pos two_pos g) e
    rw [this, pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    exact Nat.mul_mod_right 2 _
  rcases lt_trichotomy g h with hlt | rfl | hgt
  · exact absurd (side hc hlt e) (by omega)
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) e⟩
  · exact absurd (side hb hgt e.symm) (by omega)

/-- **Two peel towers that agree at index `n` agree below it.** Let `b`, `c` satisfy the
peel recurrence `x (j+1) + 3^j = 2^(g (j+1)) * x j` for `j < n` (with their own
exponents `g`, `h`), with all entries odd. If `b n = c n`, then `b j = c j` for
every `j ≤ n`, and `g j = h j` for `1 ≤ j ≤ n`. -/
theorem tower_agree (b c g h : ℕ → ℕ) (n : ℕ)
    (hb : ∀ j, j < n → b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hc : ∀ j, j < n → c (j + 1) + 3 ^ j = 2 ^ h (j + 1) * c j)
    (hbo : ∀ j, j ≤ n → b j % 2 = 1) (hco : ∀ j, j ≤ n → c j % 2 = 1)
    (htop : b n = c n) :
    ∀ j, j ≤ n → b j = c j ∧ (1 ≤ j → g j = h j) := by
  have main : ∀ t, t ≤ n → b (n - t) = c (n - t) ∧ (t < n → g (n - t) = h (n - t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simpa using htop, fun hn => ?_⟩
      have e1 := hb (n - 1) (by omega)
      have e2 := hc (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at e1 e2
      rw [htop] at e1
      have := two_pow_mul_odd_inj (hbo (n - 1) (by omega)) (hco (n - 1) (by omega))
        (e1.symm.trans e2)
      simpa using this.1
    | succ t ih =>
      intro ht
      obtain ⟨ih1, _⟩ := ih (by omega)
      have e1 := hb (n - (t + 1)) (by omega)
      have e2 := hc (n - (t + 1)) (by omega)
      rw [show n - (t + 1) + 1 = n - t by omega] at e1 e2
      rw [ih1] at e1
      have hx := two_pow_mul_odd_inj (hbo (n - (t + 1)) (by omega))
        (hco (n - (t + 1)) (by omega)) (e1.symm.trans e2)
      refine ⟨hx.2, fun ht' => ?_⟩
      have f1 := hb (n - (t + 1) - 1) (by omega)
      have f2 := hc (n - (t + 1) - 1) (by omega)
      rw [show n - (t + 1) - 1 + 1 = n - (t + 1) by omega] at f1 f2
      rw [hx.2] at f1
      exact (two_pow_mul_odd_inj (hbo _ (by omega)) (hco _ (by omega))
        (f1.symm.trans f2)).1
  intro j hj
  obtain ⟨h1, h2⟩ := main (n - j) (by omega)
  rw [show n - (n - j) = j by omega] at h1 h2
  refine ⟨h1, fun hj1 => ?_⟩
  -- g j for 1 ≤ j: from the step at index j (j-1 < n)
  have e1 := hb (j - 1) (by omega)
  have e2 := hc (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at e1 e2
  rw [h1] at e1
  exact (two_pow_mul_odd_inj (hbo _ (by omega)) (hco _ (by omega)) (e1.symm.trans e2)).1


/-- **Tower data for `d` and `d + 2`.** `(b, g)` is the `d`-tower and `(c, h)` the
`(d+2)`-tower of the thinking-n peel. `3^d = 2^a B + 1` with `B` odd, the top entry is
`3^(d-1) = B + 2^v b(d-1)`, and each step down is `b(j+1) + 3^j = 2^g(j+1) b j`, all entries
odd. Likewise `3^(d+2) = 2^a' B' + 1`, `3^(d+1) = B' + 2^v' c(d+1)`, with steps down to 0. -/
structure TowerData (d : ℕ) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ) : Prop where
  top : 3 ^ d = 2 ^ a * B + 1
  top_odd : B % 2 = 1
  first : 3 ^ (d - 1) = B + 2 ^ v * b (d - 1)
  step : ∀ j, j < d - 1 → b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j
  odd : ∀ j, j ≤ d - 1 → b j % 2 = 1
  top' : 3 ^ (d + 2) = 2 ^ a' * B' + 1
  top_odd' : B' % 2 = 1
  first' : 3 ^ (d + 1) = B' + 2 ^ v' * c (d + 1)
  step' : ∀ j, j < d + 1 → c (j + 1) + 3 ^ j = 2 ^ h (j + 1) * c j
  odd' : ∀ j, j ≤ d + 1 → c j % 2 = 1

set_option exponentiation.threshold 65 in
/-- `d ≡ 32 (mod 64)` gives `3^(d-2) ≡ 185 (mod 256)`. -/
theorem pow_mod_r32_m6 (d : ℕ) (hd : d % 64 = 32) : 3 ^ (d - 2) % 256 = 185 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 64 * q + 32 := ⟨d / 64, by omega⟩
  rw [show 64 * q + 32 - 2 = 64 * q + 30 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 32 (mod 64)`, depth 0.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 1`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r32_m6 (d : ℕ) (hd : d % 64 = 32) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 1 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 32 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 2) = 256 * t + 185 :=
    ⟨3 ^ (d - 2) / 256, by have := pow_mod_r32_m6 d hd; omega⟩
  have p4 : 3 ^ (d + 2) = 81 * (256 * t + 185) := by
    rw [show d + 2 = 4 + (d - 2) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d + 1) = 27 * (256 * t + 185) := by
    rw [show d + 1 = 3 + (d - 2) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d) = 9 * (256 * t + 185) := by
    rw [show d = 2 + (d - 2) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 1) = 3 * (256 * t + 185) := by
    rw [show d - 1 = 1 + (d - 2) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (18 * t + 13)) (by omega) hB
    (show 2 ^ 7 * (18 * t + 13) = 2 ^ a * B by
      clear * - h1 p2; rw [show (2 : ℕ) ^ 7 = 128 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (2592 * t + 1873)) (by omega) hB'
    (show 2 ^ 3 * (2592 * t + 1873) = 2 ^ a' * B' by
      clear * - h1' p4; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (2160 * t + 1561)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (2160 * t + 1561) = 2 ^ v' * c (d + 1) by
      clear * - hct p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (2232 * t + 1613)) (by omega) (hco d (by omega))
    (show 2 ^ 1 * (2232 * t + 1613) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hbt
  have my := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at my
  have key : 2 ^ (2 + v) * b (d - 1) = 2 ^ (h d) * c (d - 1) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ec0 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 1) (by omega)) (hco (d - 1) (by omega)) key
  exact tower_agree b c g h (d - 1) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 129 in
/-- `d ≡ 48 (mod 128)` gives `3^(d-3) ≡ 339 (mod 512)`. -/
theorem pow_mod_r48_m7 (d : ℕ) (hd : d % 128 = 48) : 3 ^ (d - 3) % 512 = 339 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 128 * q + 48 := ⟨d / 128, by omega⟩
  rw [show 128 * q + 48 - 3 = 128 * q + 45 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 48 (mod 128)`, depth 1.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 2`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r48_m7 (d : ℕ) (hd : d % 128 = 48) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 2 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 48 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 3) = 512 * t + 339 :=
    ⟨3 ^ (d - 3) / 512, by have := pow_mod_r48_m7 d hd; omega⟩
  have p5 : 3 ^ (d + 2) = 243 * (512 * t + 339) := by
    rw [show d + 2 = 5 + (d - 3) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d + 1) = 81 * (512 * t + 339) := by
    rw [show d + 1 = 4 + (d - 3) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d) = 27 * (512 * t + 339) := by
    rw [show d = 3 + (d - 3) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 1) = 9 * (512 * t + 339) := by
    rw [show d - 1 = 2 + (d - 3) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 2) = 3 * (512 * t + 339) := by
    rw [show d - 2 = 1 + (d - 3) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (216 * t + 143)) (by omega) hB
    (show 2 ^ 6 * (216 * t + 143) = 2 ^ a * B by
      clear * - h1 p3; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (15552 * t + 10297)) (by omega) hB'
    (show 2 ^ 3 * (15552 * t + 10297) = 2 ^ a' * B' by
      clear * - h1' p5; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (12960 * t + 8581)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (12960 * t + 8581) = 2 ^ v' * c (d + 1) by
      clear * - hct p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (13392 * t + 8867)) (by omega) (hco d (by omega))
    (show 2 ^ 1 * (13392 * t + 8867) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (1098 * t + 727)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 2 * (1098 * t + 727) = 2 ^ v * b (d - 1) by
      clear * - hbt p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (9000 * t + 5959)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (9000 * t + 5959) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 2) (by omega)
  have my := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at mx my
  have key : 2 ^ (2 + g (d - 1)) * b (d - 2) = 2 ^ (h (d - 1)) * c (d - 2) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex1 ey1 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 2) (by omega)) (hco (d - 2) (by omega)) key
  exact tower_agree b c g h (d - 2) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 257 in
/-- `d ≡ 56 (mod 256)` gives `3^(d-3) ≡ 563 (mod 1024)`. -/
theorem pow_mod_r56_m8 (d : ℕ) (hd : d % 256 = 56) : 3 ^ (d - 3) % 1024 = 563 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 256 * q + 56 := ⟨d / 256, by omega⟩
  rw [show 256 * q + 56 - 3 = 256 * q + 53 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 56 (mod 256)`, depth 1.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 2`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r56_m8 (d : ℕ) (hd : d % 256 = 56) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 2 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 56 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 3) = 1024 * t + 563 :=
    ⟨3 ^ (d - 3) / 1024, by have := pow_mod_r56_m8 d hd; omega⟩
  have p5 : 3 ^ (d + 2) = 243 * (1024 * t + 563) := by
    rw [show d + 2 = 5 + (d - 3) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d + 1) = 81 * (1024 * t + 563) := by
    rw [show d + 1 = 4 + (d - 3) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d) = 27 * (1024 * t + 563) := by
    rw [show d = 3 + (d - 3) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 1) = 9 * (1024 * t + 563) := by
    rw [show d - 1 = 2 + (d - 3) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 2) = 3 * (1024 * t + 563) := by
    rw [show d - 2 = 1 + (d - 3) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (864 * t + 475)) (by omega) hB
    (show 2 ^ 5 * (864 * t + 475) = 2 ^ a * B by
      clear * - h1 p3; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (31104 * t + 17101)) (by omega) hB'
    (show 2 ^ 3 * (31104 * t + 17101) = 2 ^ a' * B' by
      clear * - h1' p5; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (25920 * t + 14251)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (25920 * t + 14251) = 2 ^ v' * c (d + 1) by
      clear * - hct p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (13392 * t + 7363)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (13392 * t + 7363) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p3; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (522 * t + 287)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 4 * (522 * t + 287) = 2 ^ v * b (d - 1) by
      clear * - hbt p2; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (11304 * t + 6215)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (11304 * t + 6215) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 2) (by omega)
  have my := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at mx my
  have key : 2 ^ (2 + g (d - 1)) * b (d - 2) = 2 ^ (h (d - 1)) * c (d - 2) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex1 ey1 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 2) (by omega)) (hco (d - 2) (by omega)) key
  exact tower_agree b c g h (d - 2) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 257 in
/-- `d ≡ 144 (mod 256)` gives `3^(d-4) ≡ 497 (mod 1024)`. -/
theorem pow_mod_r144_m8 (d : ℕ) (hd : d % 256 = 144) : 3 ^ (d - 4) % 1024 = 497 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 256 * q + 144 := ⟨d / 256, by omega⟩
  rw [show 256 * q + 144 - 4 = 256 * q + 140 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 144 (mod 256)`, depth 2.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 3`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r144_m8 (d : ℕ) (hd : d % 256 = 144) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 3 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 144 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 4) = 1024 * t + 497 :=
    ⟨3 ^ (d - 4) / 1024, by have := pow_mod_r144_m8 d hd; omega⟩
  have p6 : 3 ^ (d + 2) = 729 * (1024 * t + 497) := by
    rw [show d + 2 = 6 + (d - 4) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d + 1) = 243 * (1024 * t + 497) := by
    rw [show d + 1 = 5 + (d - 4) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d) = 81 * (1024 * t + 497) := by
    rw [show d = 4 + (d - 4) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 1) = 27 * (1024 * t + 497) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 2) = 9 * (1024 * t + 497) := by
    rw [show d - 2 = 2 + (d - 4) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 3) = 3 * (1024 * t + 497) := by
    rw [show d - 3 = 1 + (d - 4) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (1296 * t + 629)) (by omega) hB
    (show 2 ^ 6 * (1296 * t + 629) = 2 ^ a * B by
      clear * - h1 p4; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (93312 * t + 45289)) (by omega) hB'
    (show 2 ^ 3 * (93312 * t + 45289) = 2 ^ a' * B' by
      clear * - h1' p6; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (77760 * t + 37741)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (77760 * t + 37741) = 2 ^ v' * c (d + 1) by
      clear * - hct p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (80352 * t + 38999)) (by omega) (hco d (by omega))
    (show 2 ^ 1 * (80352 * t + 38999) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (13176 * t + 6395)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 1 * (13176 * t + 6395) = 2 ^ v * b (d - 1) by
      clear * - hbt p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (54000 * t + 26209)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (54000 * t + 26209) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (5598 * t + 2717)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 2 * (5598 * t + 2717) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (31608 * t + 15341)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (31608 * t + 15341) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 3) (by omega)
  have my := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at mx my
  have key : 2 ^ (2 + g (d - 2)) * b (d - 3) = 2 ^ (h (d - 2)) * c (d - 3) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex2 ey2 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 3) (by omega)) (hco (d - 3) (by omega)) key
  exact tower_agree b c g h (d - 3) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 513 in
/-- `d ≡ 188 (mod 512)` gives `3^(d-3) ≡ 1059 (mod 2048)`. -/
theorem pow_mod_r188_m9 (d : ℕ) (hd : d % 512 = 188) : 3 ^ (d - 3) % 2048 = 1059 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 512 * q + 188 := ⟨d / 512, by omega⟩
  rw [show 512 * q + 188 - 3 = 512 * q + 185 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 188 (mod 512)`, depth 1.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 2`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r188_m9 (d : ℕ) (hd : d % 512 = 188) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 2 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 188 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 3) = 2048 * t + 1059 :=
    ⟨3 ^ (d - 3) / 2048, by have := pow_mod_r188_m9 d hd; omega⟩
  have p5 : 3 ^ (d + 2) = 243 * (2048 * t + 1059) := by
    rw [show d + 2 = 5 + (d - 3) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d + 1) = 81 * (2048 * t + 1059) := by
    rw [show d + 1 = 4 + (d - 3) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d) = 27 * (2048 * t + 1059) := by
    rw [show d = 3 + (d - 3) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 1) = 9 * (2048 * t + 1059) := by
    rw [show d - 1 = 2 + (d - 3) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 2) = 3 * (2048 * t + 1059) := by
    rw [show d - 2 = 1 + (d - 3) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (3456 * t + 1787)) (by omega) hB
    (show 2 ^ 4 * (3456 * t + 1787) = 2 ^ a * B by
      clear * - h1 p3; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (62208 * t + 32167)) (by omega) hB'
    (show 2 ^ 3 * (62208 * t + 32167) = 2 ^ a' * B' by
      clear * - h1' p5; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (25920 * t + 13403)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 2 * (25920 * t + 13403) = 2 ^ v' * c (d + 1) by
      clear * - hct p4; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (20304 * t + 10499)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (20304 * t + 10499) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p3; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (234 * t + 121)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 6 * (234 * t + 121) = 2 ^ v * b (d - 1) by
      clear * - hbt p2; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (19368 * t + 10015)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (19368 * t + 10015) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 2) (by omega)
  have my := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at mx my
  have key : 2 ^ (2 + g (d - 1)) * b (d - 2) = 2 ^ (h (d - 1)) * c (d - 2) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex1 ey1 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 2) (by omega)) (hco (d - 2) (by omega)) key
  exact tower_agree b c g h (d - 2) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 513 in
/-- `d ≡ 208 (mod 512)` gives `3^(d-5) ≡ 251 (mod 2048)`. -/
theorem pow_mod_r208_m9 (d : ℕ) (hd : d % 512 = 208) : 3 ^ (d - 5) % 2048 = 251 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 512 * q + 208 := ⟨d / 512, by omega⟩
  rw [show 512 * q + 208 - 5 = 512 * q + 203 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 208 (mod 512)`, depth 3.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 4`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r208_m9 (d : ℕ) (hd : d % 512 = 208) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 4 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 208 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 5) = 2048 * t + 251 :=
    ⟨3 ^ (d - 5) / 2048, by have := pow_mod_r208_m9 d hd; omega⟩
  have p7 : 3 ^ (d + 2) = 2187 * (2048 * t + 251) := by
    rw [show d + 2 = 7 + (d - 5) by omega, pow_add, ht]; norm_num
  have p6 : 3 ^ (d + 1) = 729 * (2048 * t + 251) := by
    rw [show d + 1 = 6 + (d - 5) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d) = 243 * (2048 * t + 251) := by
    rw [show d = 5 + (d - 5) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d - 1) = 81 * (2048 * t + 251) := by
    rw [show d - 1 = 4 + (d - 5) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 2) = 27 * (2048 * t + 251) := by
    rw [show d - 2 = 3 + (d - 5) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 3) = 9 * (2048 * t + 251) := by
    rw [show d - 3 = 2 + (d - 5) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 4) = 3 * (2048 * t + 251) := by
    rw [show d - 4 = 1 + (d - 5) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (7776 * t + 953)) (by omega) hB
    (show 2 ^ 6 * (7776 * t + 953) = 2 ^ a * B by
      clear * - h1 p5; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (559872 * t + 68617)) (by omega) hB'
    (show 2 ^ 3 * (559872 * t + 68617) = 2 ^ a' * B' by
      clear * - h1' p7; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (466560 * t + 57181)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (466560 * t + 57181) = 2 ^ v' * c (d + 1) by
      clear * - hct p6; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (482112 * t + 59087)) (by omega) (hco d (by omega))
    (show 2 ^ 1 * (482112 * t + 59087) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (79056 * t + 9689)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 1 * (79056 * t + 9689) = 2 ^ v * b (d - 1) by
      clear * - hbt p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (324000 * t + 39709)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (324000 * t + 39709) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (67176 * t + 8233)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 1 * (67176 * t + 8233) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (189648 * t + 23243)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (189648 * t + 23243) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx3 := hb (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sx3
  obtain ⟨_, ex3⟩ := two_pow_mul_odd_inj (b := (21402 * t + 2623)) (by omega) (hbo (d - 3) (by omega))
    (show 2 ^ 2 * (21402 * t + 2623) = 2 ^ g (d - 2) * b (d - 3) by
      clear * - sx3 ex2 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy3 := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sy3
  obtain ⟨_, ey3⟩ := two_pow_mul_odd_inj (b := (104040 * t + 12751)) (by omega) (hco (d - 3) (by omega))
    (show 2 ^ 1 * (104040 * t + 12751) = 2 ^ h (d - 2) * c (d - 3) by
      clear * - sy3 ey2 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 4) (by omega)
  have my := hc (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at mx my
  have key : 2 ^ (2 + g (d - 3)) * b (d - 4) = 2 ^ (h (d - 3)) * c (d - 4) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex3 ey3 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 4) (by omega)) (hco (d - 4) (by omega)) key
  exact tower_agree b c g h (d - 4) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 513 in
/-- `d ≡ 248 (mod 512)` gives `3^(d-4) ≡ 273 (mod 2048)`. -/
theorem pow_mod_r248_m9 (d : ℕ) (hd : d % 512 = 248) : 3 ^ (d - 4) % 2048 = 273 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 512 * q + 248 := ⟨d / 512, by omega⟩
  rw [show 512 * q + 248 - 4 = 512 * q + 244 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 248 (mod 512)`, depth 2.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 3`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r248_m9 (d : ℕ) (hd : d % 512 = 248) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 3 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 248 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 4) = 2048 * t + 273 :=
    ⟨3 ^ (d - 4) / 2048, by have := pow_mod_r248_m9 d hd; omega⟩
  have p6 : 3 ^ (d + 2) = 729 * (2048 * t + 273) := by
    rw [show d + 2 = 6 + (d - 4) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d + 1) = 243 * (2048 * t + 273) := by
    rw [show d + 1 = 5 + (d - 4) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d) = 81 * (2048 * t + 273) := by
    rw [show d = 4 + (d - 4) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 1) = 27 * (2048 * t + 273) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 2) = 9 * (2048 * t + 273) := by
    rw [show d - 2 = 2 + (d - 4) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 3) = 3 * (2048 * t + 273) := by
    rw [show d - 3 = 1 + (d - 4) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (5184 * t + 691)) (by omega) hB
    (show 2 ^ 5 * (5184 * t + 691) = 2 ^ a * B by
      clear * - h1 p4; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (186624 * t + 24877)) (by omega) hB'
    (show 2 ^ 3 * (186624 * t + 24877) = 2 ^ a' * B' by
      clear * - h1' p6; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (155520 * t + 20731)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (155520 * t + 20731) = 2 ^ v' * c (d + 1) by
      clear * - hct p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (80352 * t + 10711)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (80352 * t + 10711) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p4; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (6264 * t + 835)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 3 * (6264 * t + 835) = 2 ^ v * b (d - 1) by
      clear * - hbt p3; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (67824 * t + 9041)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (67824 * t + 9041) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (6174 * t + 823)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 2 * (6174 * t + 823) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (43128 * t + 5749)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (43128 * t + 5749) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 3) (by omega)
  have my := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at mx my
  have key : 2 ^ (2 + g (d - 2)) * b (d - 3) = 2 ^ (h (d - 2)) * c (d - 3) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex2 ey2 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 3) (by omega)) (hco (d - 3) (by omega)) key
  exact tower_agree b c g h (d - 3) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 1025 in
/-- `d ≡ 80 (mod 1024)` gives `3^(d-6) ≡ 2985 (mod 4096)`. -/
theorem pow_mod_r80_m10 (d : ℕ) (hd : d % 1024 = 80) : 3 ^ (d - 6) % 4096 = 2985 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 1024 * q + 80 := ⟨d / 1024, by omega⟩
  rw [show 1024 * q + 80 - 6 = 1024 * q + 74 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 80 (mod 1024)`, depth 4.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 5`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r80_m10 (d : ℕ) (hd : d % 1024 = 80) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 5 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 80 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 6) = 4096 * t + 2985 :=
    ⟨3 ^ (d - 6) / 4096, by have := pow_mod_r80_m10 d hd; omega⟩
  have p8 : 3 ^ (d + 2) = 6561 * (4096 * t + 2985) := by
    rw [show d + 2 = 8 + (d - 6) by omega, pow_add, ht]; norm_num
  have p7 : 3 ^ (d + 1) = 2187 * (4096 * t + 2985) := by
    rw [show d + 1 = 7 + (d - 6) by omega, pow_add, ht]; norm_num
  have p6 : 3 ^ (d) = 729 * (4096 * t + 2985) := by
    rw [show d = 6 + (d - 6) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d - 1) = 243 * (4096 * t + 2985) := by
    rw [show d - 1 = 5 + (d - 6) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d - 2) = 81 * (4096 * t + 2985) := by
    rw [show d - 2 = 4 + (d - 6) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 3) = 27 * (4096 * t + 2985) := by
    rw [show d - 3 = 3 + (d - 6) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 4) = 9 * (4096 * t + 2985) := by
    rw [show d - 4 = 2 + (d - 6) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 5) = 3 * (4096 * t + 2985) := by
    rw [show d - 5 = 1 + (d - 6) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (46656 * t + 34001)) (by omega) hB
    (show 2 ^ 6 * (46656 * t + 34001) = 2 ^ a * B by
      clear * - h1 p6; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (3359232 * t + 2448073)) (by omega) hB'
    (show 2 ^ 3 * (3359232 * t + 2448073) = 2 ^ a' * B' by
      clear * - h1' p8; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (2799360 * t + 2040061)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (2799360 * t + 2040061) = 2 ^ v' * c (d + 1) by
      clear * - hct p7; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (2892672 * t + 2108063)) (by omega) (hco d (by omega))
    (show 2 ^ 1 * (2892672 * t + 2108063) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p6; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (474336 * t + 345677)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 1 * (474336 * t + 345677) = 2 ^ v * b (d - 1) by
      clear * - hbt p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (1944000 * t + 1416709)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (1944000 * t + 1416709) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (403056 * t + 293731)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 1 * (403056 * t + 293731) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (1137888 * t + 829247)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (1137888 * t + 829247) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx3 := hb (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sx3
  obtain ⟨_, ex3⟩ := two_pow_mul_odd_inj (b := (256824 * t + 187163)) (by omega) (hbo (d - 3) (by omega))
    (show 2 ^ 1 * (256824 * t + 187163) = 2 ^ g (d - 2) * b (d - 3) by
      clear * - sx3 ex2 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy3 := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sy3
  obtain ⟨_, ey3⟩ := two_pow_mul_odd_inj (b := (624240 * t + 454921)) (by omega) (hco (d - 3) (by omega))
    (show 2 ^ 1 * (624240 * t + 454921) = 2 ^ h (d - 2) * c (d - 3) by
      clear * - sy3 ey2 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx4 := hb (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at sx4
  obtain ⟨_, ex4⟩ := two_pow_mul_odd_inj (b := (73422 * t + 53507)) (by omega) (hbo (d - 4) (by omega))
    (show 2 ^ 2 * (73422 * t + 53507) = 2 ^ g (d - 3) * b (d - 4) by
      clear * - sx4 ex3 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy4 := hc (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at sy4
  obtain ⟨_, ey4⟩ := two_pow_mul_odd_inj (b := (330552 * t + 240893)) (by omega) (hco (d - 4) (by omega))
    (show 2 ^ 1 * (330552 * t + 240893) = 2 ^ h (d - 3) * c (d - 4) by
      clear * - sy4 ey3 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 5) (by omega)
  have my := hc (d - 5) (by omega)
  rw [show d - 5 + 1 = d - 4 by omega] at mx my
  have key : 2 ^ (2 + g (d - 4)) * b (d - 5) = 2 ^ (h (d - 4)) * c (d - 5) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex4 ey4 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 5) (by omega)) (hco (d - 5) (by omega)) key
  exact tower_agree b c g h (d - 5) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 1025 in
/-- `d ≡ 572 (mod 1024)` gives `3^(d-4) ≡ 3937 (mod 4096)`. -/
theorem pow_mod_r572_m10 (d : ℕ) (hd : d % 1024 = 572) : 3 ^ (d - 4) % 4096 = 3937 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 1024 * q + 572 := ⟨d / 1024, by omega⟩
  rw [show 1024 * q + 572 - 4 = 1024 * q + 568 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 572 (mod 1024)`, depth 2.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 3`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r572_m10 (d : ℕ) (hd : d % 1024 = 572) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 3 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 572 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 4) = 4096 * t + 3937 :=
    ⟨3 ^ (d - 4) / 4096, by have := pow_mod_r572_m10 d hd; omega⟩
  have p6 : 3 ^ (d + 2) = 729 * (4096 * t + 3937) := by
    rw [show d + 2 = 6 + (d - 4) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d + 1) = 243 * (4096 * t + 3937) := by
    rw [show d + 1 = 5 + (d - 4) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d) = 81 * (4096 * t + 3937) := by
    rw [show d = 4 + (d - 4) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 1) = 27 * (4096 * t + 3937) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 2) = 9 * (4096 * t + 3937) := by
    rw [show d - 2 = 2 + (d - 4) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 3) = 3 * (4096 * t + 3937) := by
    rw [show d - 3 = 1 + (d - 4) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (20736 * t + 19931)) (by omega) hB
    (show 2 ^ 4 * (20736 * t + 19931) = 2 ^ a * B by
      clear * - h1 p4; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (373248 * t + 358759)) (by omega) hB'
    (show 2 ^ 3 * (373248 * t + 358759) = 2 ^ a' * B' by
      clear * - h1' p6; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (155520 * t + 149483)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 2 * (155520 * t + 149483) = 2 ^ v' * c (d + 1) by
      clear * - hct p5; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (121824 * t + 117095)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (121824 * t + 117095) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p4; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (2808 * t + 2699)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 5 * (2808 * t + 2699) = 2 ^ v * b (d - 1) by
      clear * - hbt p3; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (116208 * t + 111697)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (116208 * t + 111697) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (9918 * t + 9533)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 2 * (9918 * t + 9533) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (76536 * t + 73565)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (76536 * t + 73565) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 3) (by omega)
  have my := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at mx my
  have key : 2 ^ (2 + g (d - 2)) * b (d - 3) = 2 ^ (h (d - 2)) * c (d - 3) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex2 ey2 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 3) (by omega)) (hco (d - 3) (by omega)) key
  exact tower_agree b c g h (d - 3) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 1025 in
/-- `d ≡ 600 (mod 1024)` gives `3^(d-4) ≡ 145 (mod 4096)`. -/
theorem pow_mod_r600_m10 (d : ℕ) (hd : d % 1024 = 600) : 3 ^ (d - 4) % 4096 = 145 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 1024 * q + 600 := ⟨d / 1024, by omega⟩
  rw [show 1024 * q + 600 - 4 = 1024 * q + 596 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 600 (mod 1024)`, depth 2.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 3`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r600_m10 (d : ℕ) (hd : d % 1024 = 600) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 3 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 600 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 4) = 4096 * t + 145 :=
    ⟨3 ^ (d - 4) / 4096, by have := pow_mod_r600_m10 d hd; omega⟩
  have p6 : 3 ^ (d + 2) = 729 * (4096 * t + 145) := by
    rw [show d + 2 = 6 + (d - 4) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d + 1) = 243 * (4096 * t + 145) := by
    rw [show d + 1 = 5 + (d - 4) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d) = 81 * (4096 * t + 145) := by
    rw [show d = 4 + (d - 4) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 1) = 27 * (4096 * t + 145) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 2) = 9 * (4096 * t + 145) := by
    rw [show d - 2 = 2 + (d - 4) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 3) = 3 * (4096 * t + 145) := by
    rw [show d - 3 = 1 + (d - 4) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (10368 * t + 367)) (by omega) hB
    (show 2 ^ 5 * (10368 * t + 367) = 2 ^ a * B by
      clear * - h1 p4; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (373248 * t + 13213)) (by omega) hB'
    (show 2 ^ 3 * (373248 * t + 13213) = 2 ^ a' * B' by
      clear * - h1' p6; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (311040 * t + 11011)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (311040 * t + 11011) = 2 ^ v' * c (d + 1) by
      clear * - hct p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (160704 * t + 5689)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (160704 * t + 5689) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p4; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (25056 * t + 887)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 2 * (25056 * t + 887) = 2 ^ v * b (d - 1) by
      clear * - hbt p3; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (67824 * t + 2401)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 2 * (67824 * t + 2401) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p3; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (3870 * t + 137)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 4 * (3870 * t + 137) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p2; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (52344 * t + 1853)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (52344 * t + 1853) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 3) (by omega)
  have my := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at mx my
  have key : 2 ^ (2 + g (d - 2)) * b (d - 3) = 2 ^ (h (d - 2)) * c (d - 3) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex2 ey2 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 3) (by omega)) (hco (d - 3) (by omega)) key
  exact tower_agree b c g h (d - 3) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 1025 in
/-- `d ≡ 888 (mod 1024)` gives `3^(d-5) ≡ 3675 (mod 4096)`. -/
theorem pow_mod_r888_m10 (d : ℕ) (hd : d % 1024 = 888) : 3 ^ (d - 5) % 4096 = 3675 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 1024 * q + 888 := ⟨d / 1024, by omega⟩
  rw [show 1024 * q + 888 - 5 = 1024 * q + 883 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 888 (mod 1024)`, depth 3.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 4`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r888_m10 (d : ℕ) (hd : d % 1024 = 888) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 4 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 888 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 5) = 4096 * t + 3675 :=
    ⟨3 ^ (d - 5) / 4096, by have := pow_mod_r888_m10 d hd; omega⟩
  have p7 : 3 ^ (d + 2) = 2187 * (4096 * t + 3675) := by
    rw [show d + 2 = 7 + (d - 5) by omega, pow_add, ht]; norm_num
  have p6 : 3 ^ (d + 1) = 729 * (4096 * t + 3675) := by
    rw [show d + 1 = 6 + (d - 5) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d) = 243 * (4096 * t + 3675) := by
    rw [show d = 5 + (d - 5) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d - 1) = 81 * (4096 * t + 3675) := by
    rw [show d - 1 = 4 + (d - 5) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 2) = 27 * (4096 * t + 3675) := by
    rw [show d - 2 = 3 + (d - 5) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 3) = 9 * (4096 * t + 3675) := by
    rw [show d - 3 = 2 + (d - 5) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 4) = 3 * (4096 * t + 3675) := by
    rw [show d - 4 = 1 + (d - 5) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (31104 * t + 27907)) (by omega) hB
    (show 2 ^ 5 * (31104 * t + 27907) = 2 ^ a * B by
      clear * - h1 p5; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (1119744 * t + 1004653)) (by omega) hB'
    (show 2 ^ 3 * (1119744 * t + 1004653) = 2 ^ a' * B' by
      clear * - h1' p7; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (933120 * t + 837211)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (933120 * t + 837211) = 2 ^ v' * c (d + 1) by
      clear * - hct p6; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (482112 * t + 432559)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (482112 * t + 432559) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p5; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (37584 * t + 33721)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 3 * (37584 * t + 33721) = 2 ^ v * b (d - 1) by
      clear * - hbt p4; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (406944 * t + 365117)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (406944 * t + 365117) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (74088 * t + 66473)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 1 * (74088 * t + 66473) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (258768 * t + 232171)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (258768 * t + 232171) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx3 := hb (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sx3
  obtain ⟨_, ex3⟩ := two_pow_mul_odd_inj (b := (27738 * t + 24887)) (by omega) (hbo (d - 3) (by omega))
    (show 2 ^ 2 * (27738 * t + 24887) = 2 ^ g (d - 2) * b (d - 3) by
      clear * - sx3 ex2 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy3 := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sy3
  obtain ⟨_, ey3⟩ := two_pow_mul_odd_inj (b := (147816 * t + 132623)) (by omega) (hco (d - 3) (by omega))
    (show 2 ^ 1 * (147816 * t + 132623) = 2 ^ h (d - 2) * c (d - 3) by
      clear * - sy3 ey2 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 4) (by omega)
  have my := hc (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at mx my
  have key : 2 ^ (2 + g (d - 3)) * b (d - 4) = 2 ^ (h (d - 3)) * c (d - 4) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex3 ey3 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 4) (by omega)) (hco (d - 4) (by omega)) key
  exact tower_agree b c g h (d - 4) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 2049 in
/-- `d ≡ 252 (mod 2048)` gives `3^(d-4) ≡ 7777 (mod 8192)`. -/
theorem pow_mod_r252_m11 (d : ℕ) (hd : d % 2048 = 252) : 3 ^ (d - 4) % 8192 = 7777 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2048 * q + 252 := ⟨d / 2048, by omega⟩
  rw [show 2048 * q + 252 - 4 = 2048 * q + 248 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 252 (mod 2048)`, depth 2.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 3`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r252_m11 (d : ℕ) (hd : d % 2048 = 252) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 3 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 252 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 4) = 8192 * t + 7777 :=
    ⟨3 ^ (d - 4) / 8192, by have := pow_mod_r252_m11 d hd; omega⟩
  have p6 : 3 ^ (d + 2) = 729 * (8192 * t + 7777) := by
    rw [show d + 2 = 6 + (d - 4) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d + 1) = 243 * (8192 * t + 7777) := by
    rw [show d + 1 = 5 + (d - 4) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d) = 81 * (8192 * t + 7777) := by
    rw [show d = 4 + (d - 4) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 1) = 27 * (8192 * t + 7777) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 2) = 9 * (8192 * t + 7777) := by
    rw [show d - 2 = 2 + (d - 4) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 3) = 3 * (8192 * t + 7777) := by
    rw [show d - 3 = 1 + (d - 4) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (41472 * t + 39371)) (by omega) hB
    (show 2 ^ 4 * (41472 * t + 39371) = 2 ^ a * B by
      clear * - h1 p4; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (746496 * t + 708679)) (by omega) hB'
    (show 2 ^ 3 * (746496 * t + 708679) = 2 ^ a' * B' by
      clear * - h1' p6; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (311040 * t + 295283)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 2 * (311040 * t + 295283) = 2 ^ v' * c (d + 1) by
      clear * - hct p5; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (243648 * t + 231305)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (243648 * t + 231305) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p4; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (11232 * t + 10663)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 4 * (11232 * t + 10663) = 2 ^ v * b (d - 1) by
      clear * - hbt p3; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (116208 * t + 110321)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 2 * (116208 * t + 110321) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p3; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (5310 * t + 5041)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 4 * (5310 * t + 5041) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p2; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (94968 * t + 90157)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (94968 * t + 90157) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 3) (by omega)
  have my := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at mx my
  have key : 2 ^ (2 + g (d - 2)) * b (d - 3) = 2 ^ (h (d - 2)) * c (d - 3) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex2 ey2 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 3) (by omega)) (hco (d - 3) (by omega)) key
  exact tower_agree b c g h (d - 3) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 2049 in
/-- `d ≡ 336 (mod 2048)` gives `3^(d-7) ≡ 8163 (mod 8192)`. -/
theorem pow_mod_r336_m11 (d : ℕ) (hd : d % 2048 = 336) : 3 ^ (d - 7) % 8192 = 8163 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2048 * q + 336 := ⟨d / 2048, by omega⟩
  rw [show 2048 * q + 336 - 7 = 2048 * q + 329 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 336 (mod 2048)`, depth 5.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 6`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r336_m11 (d : ℕ) (hd : d % 2048 = 336) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 6 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 336 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 7) = 8192 * t + 8163 :=
    ⟨3 ^ (d - 7) / 8192, by have := pow_mod_r336_m11 d hd; omega⟩
  have p9 : 3 ^ (d + 2) = 19683 * (8192 * t + 8163) := by
    rw [show d + 2 = 9 + (d - 7) by omega, pow_add, ht]; norm_num
  have p8 : 3 ^ (d + 1) = 6561 * (8192 * t + 8163) := by
    rw [show d + 1 = 8 + (d - 7) by omega, pow_add, ht]; norm_num
  have p7 : 3 ^ (d) = 2187 * (8192 * t + 8163) := by
    rw [show d = 7 + (d - 7) by omega, pow_add, ht]; norm_num
  have p6 : 3 ^ (d - 1) = 729 * (8192 * t + 8163) := by
    rw [show d - 1 = 6 + (d - 7) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d - 2) = 243 * (8192 * t + 8163) := by
    rw [show d - 2 = 5 + (d - 7) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d - 3) = 81 * (8192 * t + 8163) := by
    rw [show d - 3 = 4 + (d - 7) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 4) = 27 * (8192 * t + 8163) := by
    rw [show d - 4 = 3 + (d - 7) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 5) = 9 * (8192 * t + 8163) := by
    rw [show d - 5 = 2 + (d - 7) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 6) = 3 * (8192 * t + 8163) := by
    rw [show d - 6 = 1 + (d - 7) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (279936 * t + 278945)) (by omega) hB
    (show 2 ^ 6 * (279936 * t + 278945) = 2 ^ a * B by
      clear * - h1 p7; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (20155392 * t + 20084041)) (by omega) hB'
    (show 2 ^ 3 * (20155392 * t + 20084041) = 2 ^ a' * B' by
      clear * - h1' p9; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (16796160 * t + 16736701)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (16796160 * t + 16736701) = 2 ^ v' * c (d + 1) by
      clear * - hct p8; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (17356032 * t + 17294591)) (by omega) (hco d (by omega))
    (show 2 ^ 1 * (17356032 * t + 17294591) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p7; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (2846016 * t + 2835941)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 1 * (2846016 * t + 2835941) = 2 ^ v * b (d - 1) by
      clear * - hbt p6; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (11664000 * t + 11622709)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (11664000 * t + 11622709) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p6; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (2418336 * t + 2409775)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 1 * (2418336 * t + 2409775) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (6827328 * t + 6803159)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (6827328 * t + 6803159) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx3 := hb (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sx3
  obtain ⟨_, ex3⟩ := two_pow_mul_odd_inj (b := (1540944 * t + 1535489)) (by omega) (hbo (d - 3) (by omega))
    (show 2 ^ 1 * (1540944 * t + 1535489) = 2 ^ g (d - 2) * b (d - 3) by
      clear * - sx3 ex2 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy3 := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sy3
  obtain ⟨_, ey3⟩ := two_pow_mul_odd_inj (b := (3745440 * t + 3732181)) (by omega) (hco (d - 3) (by omega))
    (show 2 ^ 1 * (3745440 * t + 3732181) = 2 ^ h (d - 2) * c (d - 3) by
      clear * - sy3 ey2 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx4 := hb (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at sx4
  obtain ⟨_, ex4⟩ := two_pow_mul_odd_inj (b := (881064 * t + 877945)) (by omega) (hbo (d - 4) (by omega))
    (show 2 ^ 1 * (881064 * t + 877945) = 2 ^ g (d - 3) * b (d - 4) by
      clear * - sx4 ex3 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy4 := hc (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at sy4
  obtain ⟨_, ey4⟩ := two_pow_mul_odd_inj (b := (1983312 * t + 1976291)) (by omega) (hco (d - 4) (by omega))
    (show 2 ^ 1 * (1983312 * t + 1976291) = 2 ^ h (d - 3) * c (d - 4) by
      clear * - sy4 ey3 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx5 := hb (d - 5) (by omega)
  rw [show d - 5 + 1 = d - 4 by omega] at sx5
  obtain ⟨_, ex5⟩ := two_pow_mul_odd_inj (b := (238698 * t + 237853)) (by omega) (hbo (d - 5) (by omega))
    (show 2 ^ 2 * (238698 * t + 237853) = 2 ^ g (d - 4) * b (d - 5) by
      clear * - sx5 ex4 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy5 := hc (d - 5) (by omega)
  rw [show d - 5 + 1 = d - 4 by omega] at sy5
  obtain ⟨_, ey5⟩ := two_pow_mul_odd_inj (b := (1028520 * t + 1024879)) (by omega) (hco (d - 5) (by omega))
    (show 2 ^ 1 * (1028520 * t + 1024879) = 2 ^ h (d - 4) * c (d - 5) by
      clear * - sy5 ey4 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 6) (by omega)
  have my := hc (d - 6) (by omega)
  rw [show d - 6 + 1 = d - 5 by omega] at mx my
  have key : 2 ^ (2 + g (d - 5)) * b (d - 6) = 2 ^ (h (d - 5)) * c (d - 6) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex5 ey5 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 6) (by omega)) (hco (d - 6) (by omega)) key
  exact tower_agree b c g h (d - 6) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 2049 in
/-- `d ≡ 632 (mod 2048)` gives `3^(d-6) ≡ 4297 (mod 8192)`. -/
theorem pow_mod_r632_m11 (d : ℕ) (hd : d % 2048 = 632) : 3 ^ (d - 6) % 8192 = 4297 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2048 * q + 632 := ⟨d / 2048, by omega⟩
  rw [show 2048 * q + 632 - 6 = 2048 * q + 626 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 632 (mod 2048)`, depth 4.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 5`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r632_m11 (d : ℕ) (hd : d % 2048 = 632) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 5 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 632 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 6) = 8192 * t + 4297 :=
    ⟨3 ^ (d - 6) / 8192, by have := pow_mod_r632_m11 d hd; omega⟩
  have p8 : 3 ^ (d + 2) = 6561 * (8192 * t + 4297) := by
    rw [show d + 2 = 8 + (d - 6) by omega, pow_add, ht]; norm_num
  have p7 : 3 ^ (d + 1) = 2187 * (8192 * t + 4297) := by
    rw [show d + 1 = 7 + (d - 6) by omega, pow_add, ht]; norm_num
  have p6 : 3 ^ (d) = 729 * (8192 * t + 4297) := by
    rw [show d = 6 + (d - 6) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d - 1) = 243 * (8192 * t + 4297) := by
    rw [show d - 1 = 5 + (d - 6) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d - 2) = 81 * (8192 * t + 4297) := by
    rw [show d - 2 = 4 + (d - 6) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 3) = 27 * (8192 * t + 4297) := by
    rw [show d - 3 = 3 + (d - 6) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 4) = 9 * (8192 * t + 4297) := by
    rw [show d - 4 = 2 + (d - 6) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 5) = 3 * (8192 * t + 4297) := by
    rw [show d - 5 = 1 + (d - 6) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (186624 * t + 97891)) (by omega) hB
    (show 2 ^ 5 * (186624 * t + 97891) = 2 ^ a * B by
      clear * - h1 p6; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (6718464 * t + 3524077)) (by omega) hB'
    (show 2 ^ 3 * (6718464 * t + 3524077) = 2 ^ a' * B' by
      clear * - h1' p8; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (5598720 * t + 2936731)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (5598720 * t + 2936731) = 2 ^ v' * c (d + 1) by
      clear * - hct p7; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (2892672 * t + 1517311)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (2892672 * t + 1517311) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p6; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (225504 * t + 118285)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 3 * (225504 * t + 118285) = 2 ^ v * b (d - 1) by
      clear * - hbt p5; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (2441664 * t + 1280741)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (2441664 * t + 1280741) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (444528 * t + 233171)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 1 * (444528 * t + 233171) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (1552608 * t + 814399)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (1552608 * t + 814399) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx3 := hb (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sx3
  obtain ⟨_, ex3⟩ := two_pow_mul_odd_inj (b := (332856 * t + 174595)) (by omega) (hbo (d - 3) (by omega))
    (show 2 ^ 1 * (332856 * t + 174595) = 2 ^ g (d - 2) * b (d - 3) by
      clear * - sx3 ex2 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy3 := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sy3
  obtain ⟨_, ey3⟩ := two_pow_mul_odd_inj (b := (886896 * t + 465209)) (by omega) (hco (d - 3) (by omega))
    (show 2 ^ 1 * (886896 * t + 465209) = 2 ^ h (d - 2) * c (d - 3) by
      clear * - sy3 ey2 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx4 := hb (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at sx4
  obtain ⟨_, ex4⟩ := two_pow_mul_odd_inj (b := (101646 * t + 53317)) (by omega) (hbo (d - 4) (by omega))
    (show 2 ^ 2 * (101646 * t + 53317) = 2 ^ g (d - 3) * b (d - 4) by
      clear * - sx4 ex3 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy4 := hc (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at sy4
  obtain ⟨_, ey4⟩ := two_pow_mul_odd_inj (b := (480312 * t + 251941)) (by omega) (hco (d - 4) (by omega))
    (show 2 ^ 1 * (480312 * t + 251941) = 2 ^ h (d - 3) * c (d - 4) by
      clear * - sy4 ey3 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 5) (by omega)
  have my := hc (d - 5) (by omega)
  rw [show d - 5 + 1 = d - 4 by omega] at mx my
  have key : 2 ^ (2 + g (d - 4)) * b (d - 5) = 2 ^ (h (d - 4)) * c (d - 5) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex4 ey4 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 5) (by omega)) (hco (d - 5) (by omega)) key
  exact tower_agree b c g h (d - 5) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 2049 in
/-- `d ≡ 856 (mod 2048)` gives `3^(d-5) ≡ 5851 (mod 8192)`. -/
theorem pow_mod_r856_m11 (d : ℕ) (hd : d % 2048 = 856) : 3 ^ (d - 5) % 8192 = 5851 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2048 * q + 856 := ⟨d / 2048, by omega⟩
  rw [show 2048 * q + 856 - 5 = 2048 * q + 851 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 856 (mod 2048)`, depth 3.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 4`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r856_m11 (d : ℕ) (hd : d % 2048 = 856) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 4 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 856 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 5) = 8192 * t + 5851 :=
    ⟨3 ^ (d - 5) / 8192, by have := pow_mod_r856_m11 d hd; omega⟩
  have p7 : 3 ^ (d + 2) = 2187 * (8192 * t + 5851) := by
    rw [show d + 2 = 7 + (d - 5) by omega, pow_add, ht]; norm_num
  have p6 : 3 ^ (d + 1) = 729 * (8192 * t + 5851) := by
    rw [show d + 1 = 6 + (d - 5) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d) = 243 * (8192 * t + 5851) := by
    rw [show d = 5 + (d - 5) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d - 1) = 81 * (8192 * t + 5851) := by
    rw [show d - 1 = 4 + (d - 5) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 2) = 27 * (8192 * t + 5851) := by
    rw [show d - 2 = 3 + (d - 5) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 3) = 9 * (8192 * t + 5851) := by
    rw [show d - 3 = 2 + (d - 5) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 4) = 3 * (8192 * t + 5851) := by
    rw [show d - 4 = 1 + (d - 5) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (62208 * t + 44431)) (by omega) hB
    (show 2 ^ 5 * (62208 * t + 44431) = 2 ^ a * B by
      clear * - h1 p5; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (2239488 * t + 1599517)) (by omega) hB'
    (show 2 ^ 3 * (2239488 * t + 1599517) = 2 ^ a' * B' by
      clear * - h1' p7; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (1866240 * t + 1332931)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (1866240 * t + 1332931) = 2 ^ v' * c (d + 1) by
      clear * - hct p6; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (964224 * t + 688681)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (964224 * t + 688681) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p5; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (150336 * t + 107375)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 2 * (150336 * t + 107375) = 2 ^ v * b (d - 1) by
      clear * - hbt p4; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (406944 * t + 290653)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 2 * (406944 * t + 290653) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p4; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (46440 * t + 33169)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 3 * (46440 * t + 33169) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p3; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (314064 * t + 224315)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (314064 * t + 224315) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx3 := hb (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sx3
  obtain ⟨_, ex3⟩ := two_pow_mul_odd_inj (b := (30042 * t + 21457)) (by omega) (hbo (d - 3) (by omega))
    (show 2 ^ 2 * (30042 * t + 21457) = 2 ^ g (d - 2) * b (d - 3) by
      clear * - sx3 ex2 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy3 := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sy3
  obtain ⟨_, ey3⟩ := two_pow_mul_odd_inj (b := (193896 * t + 138487)) (by omega) (hco (d - 3) (by omega))
    (show 2 ^ 1 * (193896 * t + 138487) = 2 ^ h (d - 2) * c (d - 3) by
      clear * - sy3 ey2 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 4) (by omega)
  have my := hc (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at mx my
  have key : 2 ^ (2 + g (d - 3)) * b (d - 4) = 2 ^ (h (d - 3)) * c (d - 4) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex3 ey3 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 4) (by omega)) (hco (d - 4) (by omega)) key
  exact tower_agree b c g h (d - 4) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 2049 in
/-- `d ≡ 1416 (mod 2048)` gives `3^(d-4) ≡ 7761 (mod 8192)`. -/
theorem pow_mod_r1416_m11 (d : ℕ) (hd : d % 2048 = 1416) : 3 ^ (d - 4) % 8192 = 7761 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2048 * q + 1416 := ⟨d / 2048, by omega⟩
  rw [show 2048 * q + 1416 - 4 = 2048 * q + 1412 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 1416 (mod 2048)`, depth 2.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 3`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r1416_m11 (d : ℕ) (hd : d % 2048 = 1416) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 3 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 1416 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 4) = 8192 * t + 7761 :=
    ⟨3 ^ (d - 4) / 8192, by have := pow_mod_r1416_m11 d hd; omega⟩
  have p6 : 3 ^ (d + 2) = 729 * (8192 * t + 7761) := by
    rw [show d + 2 = 6 + (d - 4) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d + 1) = 243 * (8192 * t + 7761) := by
    rw [show d + 1 = 5 + (d - 4) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d) = 81 * (8192 * t + 7761) := by
    rw [show d = 4 + (d - 4) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 1) = 27 * (8192 * t + 7761) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 2) = 9 * (8192 * t + 7761) := by
    rw [show d - 2 = 2 + (d - 4) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 3) = 3 * (8192 * t + 7761) := by
    rw [show d - 3 = 1 + (d - 4) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (20736 * t + 19645)) (by omega) hB
    (show 2 ^ 5 * (20736 * t + 19645) = 2 ^ a * B by
      clear * - h1 p4; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (746496 * t + 707221)) (by omega) hB'
    (show 2 ^ 3 * (746496 * t + 707221) = 2 ^ a' * B' by
      clear * - h1' p6; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (622080 * t + 589351)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 1 * (622080 * t + 589351) = 2 ^ v' * c (d + 1) by
      clear * - hct p5; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (160704 * t + 152249)) (by omega) (hco d (by omega))
    (show 2 ^ 3 * (160704 * t + 152249) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p4; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (100224 * t + 94951)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 1 * (100224 * t + 94951) = 2 ^ v * b (d - 1) by
      clear * - hbt p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (95472 * t + 90449)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 2 * (95472 * t + 90449) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p3; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (2718 * t + 2575)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 6 * (2718 * t + 2575) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p2; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (84600 * t + 80149)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (84600 * t + 80149) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 3) (by omega)
  have my := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at mx my
  have key : 2 ^ (2 + g (d - 2)) * b (d - 3) = 2 ^ (h (d - 2)) * c (d - 3) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex2 ey2 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 3) (by omega)) (hco (d - 3) (by omega)) key
  exact tower_agree b c g h (d - 3) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 2049 in
/-- `d ≡ 1420 (mod 2048)` gives `3^(d-4) ≡ 6049 (mod 8192)`. -/
theorem pow_mod_r1420_m11 (d : ℕ) (hd : d % 2048 = 1420) : 3 ^ (d - 4) % 8192 = 6049 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2048 * q + 1420 := ⟨d / 2048, by omega⟩
  rw [show 2048 * q + 1420 - 4 = 2048 * q + 1416 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 1420 (mod 2048)`, depth 2.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 3`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r1420_m11 (d : ℕ) (hd : d % 2048 = 1420) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 3 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 1420 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 4) = 8192 * t + 6049 :=
    ⟨3 ^ (d - 4) / 8192, by have := pow_mod_r1420_m11 d hd; omega⟩
  have p6 : 3 ^ (d + 2) = 729 * (8192 * t + 6049) := by
    rw [show d + 2 = 6 + (d - 4) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d + 1) = 243 * (8192 * t + 6049) := by
    rw [show d + 1 = 5 + (d - 4) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d) = 81 * (8192 * t + 6049) := by
    rw [show d = 4 + (d - 4) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 1) = 27 * (8192 * t + 6049) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 2) = 9 * (8192 * t + 6049) := by
    rw [show d - 2 = 2 + (d - 4) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 3) = 3 * (8192 * t + 6049) := by
    rw [show d - 3 = 1 + (d - 4) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (41472 * t + 30623)) (by omega) hB
    (show 2 ^ 4 * (41472 * t + 30623) = 2 ^ a * B by
      clear * - h1 p4; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (746496 * t + 551215)) (by omega) hB'
    (show 2 ^ 3 * (746496 * t + 551215) = 2 ^ a' * B' by
      clear * - h1' p6; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (311040 * t + 229673)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 2 * (311040 * t + 229673) = 2 ^ v' * c (d + 1) by
      clear * - hct p5; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (487296 * t + 359821)) (by omega) (hco d (by omega))
    (show 2 ^ 1 * (487296 * t + 359821) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (44928 * t + 33175)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 2 * (44928 * t + 33175) = 2 ^ v * b (d - 1) by
      clear * - hbt p3; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (88560 * t + 65393)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 3 * (88560 * t + 65393) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p3; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (1854 * t + 1369)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 6 * (1854 * t + 1369) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p2; rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (81144 * t + 59917)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (81144 * t + 59917) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 3) (by omega)
  have my := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at mx my
  have key : 2 ^ (2 + g (d - 2)) * b (d - 3) = 2 ^ (h (d - 2)) * c (d - 3) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex2 ey2 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 3) (by omega)) (hco (d - 3) (by omega)) key
  exact tower_agree b c g h (d - 3) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

set_option exponentiation.threshold 2049 in
/-- `d ≡ 1852 (mod 2048)` gives `3^(d-5) ≡ 7115 (mod 8192)`. -/
theorem pow_mod_r1852_m11 (d : ℕ) (hd : d % 2048 = 1852) : 3 ^ (d - 5) % 8192 = 7115 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2048 * q + 1852 := ⟨d / 2048, by omega⟩
  rw [show 2048 * q + 1852 - 5 = 2048 * q + 1847 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
/-- **Merge class `d ≡ 1852 (mod 2048)`, depth 3.** The `d`- and `(d+2)`-towers agree at every
index `j ≤ d - 4`, in `b` and in `g`. Hypotheses as in `TowerData`. -/
theorem towers_agree_r1852_m11 (d : ℕ) (hd : d % 2048 = 1852) (b g c h : ℕ → ℕ) (a v a' v' B B' : ℕ)
    (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 4 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  obtain ⟨h1, hB, hbt, hb, hbo, h1', hB', hct, hc, hco⟩ := H
  have hdr : 1852 ≤ d := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ (d - 5) = 8192 * t + 7115 :=
    ⟨3 ^ (d - 5) / 8192, by have := pow_mod_r1852_m11 d hd; omega⟩
  have p7 : 3 ^ (d + 2) = 2187 * (8192 * t + 7115) := by
    rw [show d + 2 = 7 + (d - 5) by omega, pow_add, ht]; norm_num
  have p6 : 3 ^ (d + 1) = 729 * (8192 * t + 7115) := by
    rw [show d + 1 = 6 + (d - 5) by omega, pow_add, ht]; norm_num
  have p5 : 3 ^ (d) = 243 * (8192 * t + 7115) := by
    rw [show d = 5 + (d - 5) by omega, pow_add, ht]; norm_num
  have p4 : 3 ^ (d - 1) = 81 * (8192 * t + 7115) := by
    rw [show d - 1 = 4 + (d - 5) by omega, pow_add, ht]; norm_num
  have p3 : 3 ^ (d - 2) = 27 * (8192 * t + 7115) := by
    rw [show d - 2 = 3 + (d - 5) by omega, pow_add, ht]; norm_num
  have p2 : 3 ^ (d - 3) = 9 * (8192 * t + 7115) := by
    rw [show d - 3 = 2 + (d - 5) by omega, pow_add, ht]; norm_num
  have p1 : 3 ^ (d - 4) = 3 * (8192 * t + 7115) := by
    rw [show d - 4 = 1 + (d - 5) by omega, pow_add, ht]; norm_num
  obtain ⟨_, eB⟩ := two_pow_mul_odd_inj (b := (124416 * t + 108059)) (by omega) hB
    (show 2 ^ 4 * (124416 * t + 108059) = 2 ^ a * B by
      clear * - h1 p5; rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; linarith)
  rw [← eB] at hbt; clear h1
  obtain ⟨_, eB'⟩ := two_pow_mul_odd_inj (b := (2239488 * t + 1945063)) (by omega) hB'
    (show 2 ^ 3 * (2239488 * t + 1945063) = 2 ^ a' * B' by
      clear * - h1' p7; rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith)
  rw [← eB'] at hct; clear h1'
  obtain ⟨_, ec1⟩ := two_pow_mul_odd_inj (b := (933120 * t + 810443)) (by omega) (hco (d + 1) le_rfl)
    (show 2 ^ 2 * (933120 * t + 810443) = 2 ^ v' * c (d + 1) by
      clear * - hct p6; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sc0 := hc d (by omega)
  obtain ⟨_, ec0⟩ := two_pow_mul_odd_inj (b := (730944 * t + 634847)) (by omega) (hco d (by omega))
    (show 2 ^ 2 * (730944 * t + 634847) = 2 ^ h (d + 1) * c d by
      clear * - sc0 ec1 p5; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  obtain ⟨_, ex1⟩ := two_pow_mul_odd_inj (b := (16848 * t + 14633)) (by omega) (hbo (d - 1) le_rfl)
    (show 2 ^ 5 * (16848 * t + 14633) = 2 ^ v * b (d - 1) by
      clear * - hbt p4; rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; linarith)
  have sy1 := hc (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at sy1
  obtain ⟨_, ey1⟩ := two_pow_mul_odd_inj (b := (697248 * t + 605581)) (by omega) (hco (d - 1) (by omega))
    (show 2 ^ 1 * (697248 * t + 605581) = 2 ^ h d * c (d - 1) by
      clear * - sy1 ec0 p4; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx2 := hb (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sx2
  obtain ⟨_, ex2⟩ := two_pow_mul_odd_inj (b := (119016 * t + 103369)) (by omega) (hbo (d - 2) (by omega))
    (show 2 ^ 1 * (119016 * t + 103369) = 2 ^ g (d - 1) * b (d - 2) by
      clear * - sx2 ex1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sy2 := hc (d - 2) (by omega)
  rw [show d - 2 + 1 = d - 1 by omega] at sy2
  obtain ⟨_, ey2⟩ := two_pow_mul_odd_inj (b := (459216 * t + 398843)) (by omega) (hco (d - 2) (by omega))
    (show 2 ^ 1 * (459216 * t + 398843) = 2 ^ h (d - 1) * c (d - 2) by
      clear * - sy2 ey1 p3; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have sx3 := hb (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sx3
  obtain ⟨_, ex3⟩ := two_pow_mul_odd_inj (b := (48186 * t + 41851)) (by omega) (hbo (d - 3) (by omega))
    (show 2 ^ 2 * (48186 * t + 41851) = 2 ^ g (d - 2) * b (d - 3) by
      clear * - sx3 ex2 p2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; linarith)
  have sy3 := hc (d - 3) (by omega)
  rw [show d - 3 + 1 = d - 2 by omega] at sy3
  obtain ⟨_, ey3⟩ := two_pow_mul_odd_inj (b := (266472 * t + 231439)) (by omega) (hco (d - 3) (by omega))
    (show 2 ^ 1 * (266472 * t + 231439) = 2 ^ h (d - 2) * c (d - 3) by
      clear * - sy3 ey2 p2; rw [show (2 : ℕ) ^ 1 = 2 by norm_num]; linarith)
  have mx := hb (d - 4) (by omega)
  have my := hc (d - 4) (by omega)
  rw [show d - 4 + 1 = d - 3 by omega] at mx my
  have key : 2 ^ (2 + g (d - 3)) * b (d - 4) = 2 ^ (h (d - 3)) * c (d - 4) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 2 = 4 by norm_num]
    clear * - mx my ex3 ey3 p1; linarith
  obtain ⟨_, htop⟩ := two_pow_mul_odd_inj (hbo (d - 4) (by omega)) (hco (d - 4) (by omega)) key
  exact tower_agree b c g h (d - 4) (fun j hj => hb j (by omega)) (fun j hj => hc j (by omega))
    (fun j hj => hbo j (by omega)) (fun j hj => hco j (by omega)) htop

/-- **The eighteen primitive merge classes.** `d` lies in one of the classes `r mod 2^m`
(`m ≤ 11`) on which the `d`- and `(d+2)`-towers merge for every `d` in the class. -/
def InMergeClass (d : ℕ) : Prop :=
  d % 64 = 32 ∨ d % 128 = 48 ∨ d % 256 = 56 ∨ d % 256 = 144 ∨ d % 512 = 188 ∨ d % 512 = 208 ∨ d % 512 = 248 ∨
  d % 1024 = 80 ∨ d % 1024 = 572 ∨ d % 1024 = 600 ∨ d % 1024 = 888 ∨
  d % 2048 = 252 ∨ d % 2048 = 336 ∨ d % 2048 = 632 ∨ d % 2048 = 856 ∨ d % 2048 = 1416 ∨ d % 2048 = 1420 ∨ d % 2048 = 1852

instance : DecidablePred InMergeClass := fun d => by unfold InMergeClass; infer_instance

/-- The classes cover exactly 91 of the 2048 residues of `d` mod 2048, i.e. density `91/2048`. -/
theorem card_mergeClass_mod2048 : ((Finset.range 2048).filter InMergeClass).card = 91 := by
  decide +kernel

/-- **Uniform tower merge.** For `d` in a merge class, the `d`- and `(d+2)`-towers agree at
every index `j ≤ d - 6`. (Each class theorem `towers_agree_r*_m*` gives its own sharper range.) -/
theorem towers_agree_of_mergeClass (d : ℕ) (hd : InMergeClass d) (b g c h : ℕ → ℕ)
    (a v a' v' B B' : ℕ) (H : TowerData d b g c h a v a' v' B B') :
    ∀ j, j ≤ d - 6 → b j = c j ∧ (1 ≤ j → g j = h j) := by
  intro j hj
  unfold InMergeClass at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact towers_agree_r32_m6 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r48_m7 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r56_m8 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r144_m8 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r188_m9 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r208_m9 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r248_m9 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r80_m10 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r572_m10 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r600_m10 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r888_m10 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r252_m11 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r336_m11 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r632_m11 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r856_m11 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r1416_m11 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r1420_m11 d hd b g c h a v a' v' B B' H j (by omega)
  · exact towers_agree_r1852_m11 d hd b g c h a v a' v' B B' H j (by omega)

/-- **Pair stability.** For `d ≥ 10` in a merge class, the pair `(b 0, g 1, g 2, g 3, g 4)`
of the `d`-tower equals that of the `(d+2)`-tower. -/
theorem pair_eq_of_mergeClass (d : ℕ) (hd : InMergeClass d) (hd10 : 10 ≤ d) (b g c h : ℕ → ℕ)
    (a v a' v' B B' : ℕ) (H : TowerData d b g c h a v a' v' B B') :
    b 0 = c 0 ∧ g 1 = h 1 ∧ g 2 = h 2 ∧ g 3 = h 3 ∧ g 4 = h 4 := by
  have T := towers_agree_of_mergeClass d hd b g c h a v a' v' B B' H
  exact ⟨(T 0 (by omega)).1, (T 1 (by omega)).2 le_rfl, (T 2 (by omega)).2 (by omega),
    (T 3 (by omega)).2 (by omega), (T 4 (by omega)).2 (by omega)⟩

end CollatzConjecture.TowerMergeMod2048
