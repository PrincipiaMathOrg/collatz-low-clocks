/-
  AffineWorldControls.lean

  Formalization of generalized affine controls (`3x - 1`, `3x + 5`, `5x + 1`,
  and the parametric `W+` family `3x + (2^(k+m) - 3^k)` with unit cycles above `2^71`),
  the Two-Keys Obstruction for cycle exclusion (companion to n-4851607ea3 / n-f1d1744c43),
  constructive `c`-conjugacy modulo `M`, cycle sign-dichotomy, and the sharp
  `c ≤ q - 2` inverse-tree positivity barrier.

  Pure Lean 4 (`Init`-only, zero external imports, zero `sorry`, zero `native_decide`).
-/

namespace CollatzConjecture.AffineWorldControls

/-! ## Section 1: Generalized Affine Map and Concrete Controls -/

/-- Unaccelerated generalized affine Collatz step for `q * x + d`. -/
def affineStep (q d x : Int) : Int :=
  if x % 2 = 0 then x / 2 else q * x + d

/-- `n`-fold iteration of `affineStep q d`. -/
def affineIter (q d : Int) : Nat → Int → Int
  | 0, x => x
  | n + 1, x => affineIter q d n (affineStep q d x)

theorem affineIter_add (q d : Int) (a b : Nat) (x : Int) :
    affineIter q d (a + b) x = affineIter q d b (affineIter q d a x) := by
  induction a generalizing x with
  | zero => simp [affineIter]
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (affineStep q d x)

/-- A genuine positive unit cycle of `q * x + d` whose entire orbit lies strictly above `B`.
    Requiring `Int.gcd x d = 1` excludes scaled copies `{d, 4d, 2d}` of the trivial cycle. -/
def HasUnitPosCycleAbove (q d B : Int) : Prop :=
  ∃ (x : Int) (p : Nat),
    B < x ∧ 0 < p ∧ Int.gcd x d = 1 ∧
    affineIter q d p x = x ∧
    (∀ k, k < p → B < affineIter q d k x)

private theorem check_all_lt_bound (q d B x : Int) :
    ∀ p : Nat, (∀ k : Fin p, B < affineIter q d k.val x) →
      ∀ k, k < p → B < affineIter q d k x := by
  intro p h k hk
  exact h ⟨k, hk⟩

/-- Control `W-1` (`3x - 1`): positive unit cycle `5 → 14 → 7 → 20 → 10 → 5` above `1`. -/
theorem w_neg_one_cycle : HasUnitPosCycleAbove 3 (-1) 1 := by
  refine ⟨5, 5, by omega, by omega, by decide, by decide, ?_⟩
  exact check_all_lt_bound 3 (-1) 1 5 5 (by decide)

/-- Control `W5` (`3x + 5`): positive unit cycle `19 → 62 → 31 → 98 → 49 → 152 → 76 → 38 → 19`. -/
theorem w_five_cycle_19 : HasUnitPosCycleAbove 3 5 1 := by
  refine ⟨19, 8, by omega, by omega, by decide, by decide, ?_⟩
  exact check_all_lt_bound 3 5 1 19 8 (by decide)

/-- Control `W5` (`3x + 5`): positive unit cycle `23 → 74 → 37 → 116 → 58 → 29 → 92 → 46 → 23`. -/
theorem w_five_cycle_23 : HasUnitPosCycleAbove 3 5 1 := by
  refine ⟨23, 8, by omega, by omega, by decide, by decide, ?_⟩
  exact check_all_lt_bound 3 5 1 23 8 (by decide)

/-- Control `5x + 1`: positive unit cycle `13 → 66 → 33 → 166 → 83 → 416 → 208 → 104 → 52 → 26 → 13`. -/
theorem five_x_plus_one_cycle_13 : HasUnitPosCycleAbove 5 1 1 := by
  refine ⟨13, 10, by omega, by omega, by decide, by decide, ?_⟩
  exact check_all_lt_bound 5 1 1 13 10 (by decide)

/-- Control `5x + 1`: positive unit cycle `17 → 86 → 43 → 216 → 108 → 54 → 27 → 136 → 68 → 34 → 17`. -/
theorem five_x_plus_one_cycle_17 : HasUnitPosCycleAbove 5 1 1 := by
  refine ⟨17, 10, by omega, by omega, by decide, by decide, ?_⟩
  exact check_all_lt_bound 5 1 1 17 10 (by decide)

/-! ## Section 2: Parametric `W+` Control Family and Explicit Witness Above `2^71` -/

private theorem two_pow_mod_two_eq_zero {n : Nat} (hn : 1 ≤ n) :
    ((2 : Int) ^ n) % 2 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Int.pow_succ]
  omega

private theorem three_pow_mod_two_eq_one (k : Nat) :
    ((3 : Int) ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    omega

private theorem two_pow_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    omega

private theorem two_pow_le_three_pow (n : Nat) : (2 : Int) ^ n ≤ (3 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have h2 : (0 : Int) < (2 : Int) ^ n := two_pow_pos n
    omega

/-- The `j`-th odd point along the Steiner circuit in `3x + (2^(k+m) - 3^k)`. -/
def steinerOdd (k m j : Nat) : Int :=
  (3 : Int) ^ j * (2 : Int) ^ (k - j) * ((2 : Int) ^ m - 1) - ((2 : Int) ^ (k + m) - (3 : Int) ^ k)

private theorem steinerOdd_zero (k m : Nat) :
    steinerOdd k m 0 = (3 : Int) ^ k - (2 : Int) ^ k := by
  unfold steinerOdd
  simp only [Int.pow_zero, Int.one_mul, Nat.sub_zero]
  have hpow : (2 : Int) ^ (k + m) = (2 : Int) ^ k * (2 : Int) ^ m := Int.pow_add 2 k m
  rw [hpow, Int.mul_sub, Int.mul_one]
  omega

private theorem steinerOdd_k (k m : Nat) :
    steinerOdd k m k = (2 : Int) ^ m * ((3 : Int) ^ k - (2 : Int) ^ k) := by
  unfold steinerOdd
  simp only [Nat.sub_self, Int.pow_zero, Int.mul_one]
  have hpow : (2 : Int) ^ (k + m) = (2 : Int) ^ k * (2 : Int) ^ m := Int.pow_add 2 k m
  rw [hpow, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_comm ((2 : Int) ^ m) ((3 : Int) ^ k),
      Int.mul_comm ((2 : Int) ^ m) ((2 : Int) ^ k)]
  omega

private theorem steinerOdd_ge_zero (k m j : Nat) (hjk : j ≤ k) :
    (3 : Int) ^ k - (2 : Int) ^ k ≤ steinerOdd k m j := by
  rw [← steinerOdd_zero k m]
  unfold steinerOdd
  have h2m : (0 : Int) ≤ (2 : Int) ^ m - 1 := by
    have := two_pow_pos m
    omega
  have h2kj : (0 : Int) ≤ (2 : Int) ^ (k - j) := Int.le_of_lt (two_pow_pos (k - j))
  have hle : (2 : Int) ^ k ≤ (3 : Int) ^ j * (2 : Int) ^ (k - j) := by
    have hsplit : (2 : Int) ^ k = (2 : Int) ^ j * (2 : Int) ^ (k - j) := by
      rw [← Int.pow_add, Nat.add_sub_of_le hjk]
    rw [hsplit]
    exact Int.mul_le_mul_of_nonneg_right (two_pow_le_three_pow j) h2kj
  have hmul : (2 : Int) ^ k * ((2 : Int) ^ m - 1) ≤
      (3 : Int) ^ j * (2 : Int) ^ (k - j) * ((2 : Int) ^ m - 1) :=
    Int.mul_le_mul_of_nonneg_right hle h2m
  simp only [Int.pow_zero, Int.one_mul, Nat.sub_zero]
  omega

private theorem steinerOdd_mod_two (k m j : Nat) (hj : j < k) (hm : 1 ≤ m) :
    steinerOdd k m j % 2 = 1 := by
  unfold steinerOdd
  have h1 : ((2 : Int) ^ (k - j)) % 2 = 0 := two_pow_mod_two_eq_zero (by omega)
  have h2 : ((2 : Int) ^ (k + m)) % 2 = 0 := two_pow_mod_two_eq_zero (by omega)
  have h3 : ((3 : Int) ^ k) % 2 = 1 := three_pow_mod_two_eq_one k
  have hprod0 : ((3 : Int) ^ j * (2 : Int) ^ (k - j)) % 2 = 0 := by
    rw [Int.mul_emod, h1]
    simp
  have hprod : ((3 : Int) ^ j * (2 : Int) ^ (k - j) * ((2 : Int) ^ m - 1)) % 2 = 0 := by
    rw [Int.mul_emod, hprod0]
    simp
  omega

private theorem steiner_two_steps (k m j : Nat) (hj : j < k) (hm : 1 ≤ m) :
    let d := (2 : Int) ^ (k + m) - (3 : Int) ^ k
    affineStep 3 d (steinerOdd k m j) = 2 * steinerOdd k m (j + 1) ∧
    affineStep 3 d (2 * steinerOdd k m (j + 1)) = steinerOdd k m (j + 1) := by
  intro d
  have hodd : steinerOdd k m j % 2 = 1 := steinerOdd_mod_two k m j hj hm
  have hstep1 : affineStep 3 d (steinerOdd k m j) = 2 * steinerOdd k m (j + 1) := by
    unfold affineStep
    have hne : ¬ (steinerOdd k m j % 2 = 0) := by omega
    simp only [hne, ↓reduceIte]
    unfold steinerOdd
    have hkj : k - j = (k - (j + 1)) + 1 := by omega
    have hpow2 : (2 : Int) ^ (k - j) = (2 : Int) ^ (k - (j + 1)) * 2 := by
      rw [hkj, Int.pow_succ]
    have hpow3 : (3 : Int) ^ (j + 1) = (3 : Int) ^ j * 3 := Int.pow_succ 3 j
    rw [hpow2, hpow3]
    have hA : 3 * ((3 : Int) ^ j * ((2 : Int) ^ (k - (j + 1)) * 2) * ((2 : Int) ^ m - 1)) =
        2 * ((3 : Int) ^ j * 3 * (2 : Int) ^ (k - (j + 1)) * ((2 : Int) ^ m - 1)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm 3 ((3 : Int) ^ j), Int.mul_left_comm 2 ((3 : Int) ^ j)]
      rw [Int.mul_left_comm 3 ((2 : Int) ^ (k - (j + 1))),
          Int.mul_left_comm 3 2,
          Int.mul_left_comm ((2 : Int) ^ (k - (j + 1))) 2,
          Int.mul_left_comm ((2 : Int) ^ (k - (j + 1))) 3]
    have hL : 3 * ((3 : Int) ^ j * ((2 : Int) ^ (k - (j + 1)) * 2) * ((2 : Int) ^ m - 1) - d) =
        3 * ((3 : Int) ^ j * ((2 : Int) ^ (k - (j + 1)) * 2) * ((2 : Int) ^ m - 1)) - 3 * d :=
      Int.mul_sub 3 _ d
    have hR : 2 * ((3 : Int) ^ j * 3 * (2 : Int) ^ (k - (j + 1)) * ((2 : Int) ^ m - 1) - d) =
        2 * ((3 : Int) ^ j * 3 * (2 : Int) ^ (k - (j + 1)) * ((2 : Int) ^ m - 1)) - 2 * d :=
      Int.mul_sub 2 _ d
    rw [hL, hR, hA]
    omega
  have hstep2 : affineStep 3 d (2 * steinerOdd k m (j + 1)) = steinerOdd k m (j + 1) := by
    unfold affineStep
    have heven : (2 * steinerOdd k m (j + 1)) % 2 = 0 := by omega
    simp only [heven, ↓reduceIte]
    omega
  exact ⟨hstep1, hstep2⟩

private theorem steiner_climb (k m : Nat) (hm : 1 ≤ m) :
    ∀ j, j ≤ k →
      affineIter 3 ((2 : Int) ^ (k + m) - (3 : Int) ^ k) (2 * j) (steinerOdd k m 0) =
        steinerOdd k m j := by
  intro j
  induction j with
  | zero =>
    intro _
    rfl
  | succ j ih =>
    intro hj
    have h2 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [h2, affineIter_add, ih (by omega)]
    have hsteps := steiner_two_steps k m j (by omega) hm
    simp only [affineIter]
    rw [hsteps.1, hsteps.2]

private theorem steiner_even_descent (q d x : Int) :
    ∀ r : Nat, affineIter q d r ((2 : Int) ^ r * x) = x := by
  intro r
  induction r with
  | zero => simp [affineIter]
  | succ r ih =>
    simp only [affineIter]
    have hstep : affineStep q d ((2 : Int) ^ (r + 1) * x) = (2 : Int) ^ r * x := by
      unfold affineStep
      have hrew : (2 : Int) ^ (r + 1) * x = 2 * ((2 : Int) ^ r * x) := by
        rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ r) 2, Int.mul_assoc]
      rw [hrew]
      have heven : (2 * ((2 : Int) ^ r * x)) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte]
      omega
    rw [hstep, ih]

private theorem steiner_even_descent_partial (q d x : Int) (m : Nat) :
    ∀ r, r ≤ m → affineIter q d r ((2 : Int) ^ m * x) = (2 : Int) ^ (m - r) * x := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [affineIter]
  | succ r ih =>
    intro hr
    have hsplit : r + 1 = r + 1 := rfl
    rw [affineIter_add, ih (by omega)]
    simp only [affineIter]
    unfold affineStep
    have hmr : m - r = (m - (r + 1)) + 1 := by omega
    have hrew : (2 : Int) ^ (m - r) * x = 2 * ((2 : Int) ^ (m - (r + 1)) * x) := by
      rw [hmr, Int.pow_succ, Int.mul_comm ((2 : Int) ^ (m - (r + 1))) 2, Int.mul_assoc]
    rw [hrew]
    have heven : (2 * ((2 : Int) ^ (m - (r + 1)) * x)) % 2 = 0 := by omega
    simp only [heven, ↓reduceIte]
    omega

/-- Parametric `W+` theorem: for any `k ≥ 1, m ≥ 1` with `3^k < 2^(k+m)` and
    `gcd(3^k - 2^k, 2^(k+m) - 3^k) = 1`, the positive odd world `3x + (2^(k+m) - 3^k)`
    admits a genuine positive unit cycle of period `2k + m` whose exact minimum is `3^k - 2^k`. -/
theorem steiner_circuit_unit_cycle (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hd_pos : (3 : Int) ^ k < (2 : Int) ^ (k + m))
    (hcop : Int.gcd ((3 : Int) ^ k - (2 : Int) ^ k) ((2 : Int) ^ (k + m) - (3 : Int) ^ k) = 1) :
    let d := (2 : Int) ^ (k + m) - (3 : Int) ^ k
    0 < d ∧ d % 2 = 1 ∧
    HasUnitPosCycleAbove 3 d ((3 : Int) ^ k - (2 : Int) ^ k - 1) := by
  intro d
  have hd_gt : 0 < d := by dsimp [d]; omega
  have hd_odd : d % 2 = 1 := by
    dsimp [d]
    have h2 := two_pow_mod_two_eq_zero (n := k + m) (by omega)
    have h3 := three_pow_mod_two_eq_one k
    omega
  refine ⟨hd_gt, hd_odd, ?_⟩
  let x0 : Int := (3 : Int) ^ k - (2 : Int) ^ k
  have hx0_pos : 0 < x0 := by
    dsimp [x0]
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, Int.pow_succ, Int.pow_succ]
    have hle := two_pow_le_three_pow (k - 1)
    have hpos := two_pow_pos (k - 1)
    omega
  refine ⟨x0, 2 * k + m, by omega, by omega, hcop, ?_, ?_⟩
  · -- Periodicity: `2k` climb steps + `m` even descent steps return to `x0`.
    rw [affineIter_add]
    have h0 : x0 = steinerOdd k m 0 := (steinerOdd_zero k m).symm
    rw [h0, steiner_climb k m hm k (Nat.le_refl k), steinerOdd_k k m, ← h0]
    exact steiner_even_descent 3 d x0 m
  · -- Every point on the cycle is `≥ x0 > x0 - 1`.
    intro t ht
    have h0 : x0 = steinerOdd k m 0 := (steinerOdd_zero k m).symm
    by_cases hlt : t < 2 * k
    · -- Climb phase: `t = 2*j` or `t = 2*j + 1` with `j < k`.
      let j := t / 2
      have hjk : j < k := by omega
      have hge := steinerOdd_ge_zero k m j (by omega)
      by_cases heven : t % 2 = 0
      · have ht_eq : t = 2 * j := by omega
        rw [ht_eq, h0, steiner_climb k m hm j (by omega)]
        omega
      · have ht_eq : t = 2 * j + 1 := by omega
        rw [ht_eq, affineIter_add, h0, steiner_climb k m hm j (by omega)]
        simp only [affineIter]
        have hstep := (steiner_two_steps k m j hjk hm).1
        rw [hstep]
        have hge1 := steinerOdd_ge_zero k m (j + 1) (by omega)
        omega
    · -- Even descent phase: `t = 2*k + r` with `r < m`.
      let r := t - 2 * k
      have hrm : r ≤ m := by omega
      have ht_eq : t = 2 * k + r := by omega
      rw [ht_eq, affineIter_add, h0, steiner_climb k m hm k (Nat.le_refl k), steinerOdd_k k m]
      rw [steiner_even_descent_partial 3 d x0 m r hrm]
      have hpow : (1 : Int) ≤ (2 : Int) ^ (m - r) := by
        have := two_pow_pos (m - r)
        omega
      have hmul : 1 * x0 ≤ (2 : Int) ^ (m - r) * x0 :=
        Int.mul_le_mul_of_nonneg_right hpow (Int.le_of_lt hx0_pos)
      omega

private theorem int_gcd_eq_one_of_bezout {a b u v : Int} (h : u * a + v * b = 1) :
    Int.gcd a b = 1 := by
  have hd1 : (Int.gcd a b : Int) ∣ a := Int.gcd_dvd_left a b
  have hd2 : (Int.gcd a b : Int) ∣ b := Int.gcd_dvd_right a b
  have hd : (Int.gcd a b : Int) ∣ 1 := by
    rw [← h]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hd1) (Int.dvd_mul_of_dvd_right hd2)
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd)

/-- Explicit `W+` witness above `2^71`: `k = 46, m = 27`, `d = 2^73 - 3^46 > 0`,
    unit cycle minimum `3^46 - 2^46 > 2^71`. -/
theorem w_plus_46_27_above_2_pow_71 :
    ∃ d : Int, 0 < d ∧ d % 2 = 1 ∧ HasUnitPosCycleAbove 3 d ((2 : Int) ^ 71) := by
  have hcop : Int.gcd ((3 : Int) ^ 46 - (2 : Int) ^ 46) ((2 : Int) ^ (46 + 27) - (3 : Int) ^ 46) = 1 :=
    int_gcd_eq_one_of_bezout (u := -209150474761642653970) (v := 3186153526898381363877) (by omega)
  have h := steiner_circuit_unit_cycle 46 27 (by omega) (by omega) (by omega) hcop
  refine ⟨(2 : Int) ^ (46 + 27) - (3 : Int) ^ 46, h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨x, p, hx, hp, hcop', hcyc, hall⟩
  have hbound : (2 : Int) ^ 71 ≤ (3 : Int) ^ 46 - (2 : Int) ^ 46 - 1 := by omega
  refine ⟨x, p, by omega, hp, hcop', hcyc, fun k hk => ?_⟩
  have := hall k hk
  omega

/-! ## Section 3: Formal Two-Keys Obstruction (Companion to n-4851607ea3) -/

/-- No property satisfied by all positive odd worlds `3x + d` (even combined with
    verification up to `2^71`) can exclude nontrivial positive unit cycles. -/
theorem range_and_sign_insufficient (P : Int → Prop)
    (hP : ∀ d : Int, 0 < d → d % 2 = 1 → P d) :
    ¬ (∀ d : Int, P d → ¬ HasUnitPosCycleAbove 3 d ((2 : Int) ^ 71)) := by
  intro hall
  rcases w_plus_46_27_above_2_pow_71 with ⟨d, hd_pos, hd_odd, hcyc⟩
  exact hall d (hP d hd_pos hd_odd) hcyc

/-- No property satisfied by all `|d| = 1` worlds (e.g. integrality + unit `|d|` alone)
    can exclude nontrivial positive unit cycles. -/
theorem unit_abs_d_insufficient (P : Int → Prop)
    (hP : ∀ d : Int, d.natAbs = 1 → P d) :
    ¬ (∀ d : Int, P d → ¬ HasUnitPosCycleAbove 3 d 1) := by
  intro hall
  exact hall (-1) (hP (-1) rfl) w_neg_one_cycle

/-- Combined Two-Keys Obstruction: any predicate `P` on worlds `3x + d` that implies
    absence of nontrivial positive unit cycles above `1` must fail on `d = -1` AND
    must fail on at least one positive odd `d > 0` whose unit cycle lies above `2^71`. -/
theorem two_keys_obstruction (P : Int → Prop)
    (hNoCycle : ∀ d : Int, P d → ¬ HasUnitPosCycleAbove 3 d 1) :
    ¬ P (-1) ∧ ∃ d : Int, 0 < d ∧ d % 2 = 1 ∧ ¬ P d := by
  refine ⟨fun hneg => hNoCycle (-1) hneg w_neg_one_cycle, ?_⟩
  rcases w_plus_46_27_above_2_pow_71 with ⟨d, hd_pos, hd_odd, hcyc⟩
  refine ⟨d, hd_pos, hd_odd, fun hPd => hNoCycle d hPd ?_⟩
  rcases hcyc with ⟨x, p, hx, hp, hcop, hret, hall⟩
  have h1 : (1 : Int) ≤ (2 : Int) ^ 71 := by decide
  exact ⟨x, p, by omega, hp, hcop, hret, fun k hk => by have := hall k hk; omega⟩

/-! ## Section 4: Constructive `c`-Conjugacy No-Go Modulo `M` -/

/-- Scaling map `y ↦ (c * y) % M` conjugating `q * x + 1` to `q * x + c` modulo `M`. -/
def phiC (M c y : Nat) : Nat := (c * y) % M

theorem phiC_left_inv {M c u y : Nat} (hinv : (c * u) % M = 1) :
    phiC M u (phiC M c y) = y % M := by
  unfold phiC
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_comm u c, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]

theorem phiC_right_inv {M c u y : Nat} (hinv : (c * u) % M = 1) :
    phiC M c (phiC M u y) = y % M := by
  rw [Nat.mul_comm] at hinv
  exact phiC_left_inv hinv

/-- Exact modular conjugacy of the affine step `y ↦ (q * y + 1) % M` and
    `z ↦ (q * z + c) % M` under `phiC M c`, explaining why purely modular / `q`-adic
    arguments transfer identically from `3x + 1` to `3x - 1` and `3x + 5`. -/
theorem affine_mod_conj (M q c y : Nat) :
    phiC M c (q * y + 1) = (q * phiC M c y + c) % M := by
  unfold phiC
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mod (c * (q * y)),
      Nat.add_mod (q * ((c * y) % M)), Nat.mul_mod q ((c * y) % M),
      Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm c q y]

/-! ## Section 5: Cycle Sign-Dichotomy and Sharp `c ≤ q - 2` Inverse-Tree Positivity -/

/-- Cycle sign-dichotomy (case `d > 0`, `n_min > 0`): forces `q^L < 2^W`. -/
theorem cycle_sign_pos_pos {q L W : Nat} {n_min d C_val : Int}
    (heq : ((2 : Int) ^ W - (q : Int) ^ L) * n_min = d * C_val)
    (hn : 0 < n_min) (hd : 0 < d) (hC : 0 < C_val) :
    (q : Int) ^ L < (2 : Int) ^ W := by
  have hprod : 0 < ((2 : Int) ^ W - (q : Int) ^ L) * n_min := by
    rw [heq]
    exact Int.mul_pos hd hC
  exact Decidable.byContradiction fun hle => by
    have hnonpos : ((2 : Int) ^ W - (q : Int) ^ L) ≤ 0 := by omega
    have hmul : ((2 : Int) ^ W - (q : Int) ^ L) * n_min ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hnonpos (Int.le_of_lt hn)
    omega

/-- Cycle sign-dichotomy (case `d < 0`, `n_min > 0`, e.g. `3x - 1`): forces `2^W < q^L`. -/
theorem cycle_sign_opp {q L W : Nat} {n_min d C_val : Int}
    (heq : ((2 : Int) ^ W - (q : Int) ^ L) * n_min = d * C_val)
    (hn : 0 < n_min) (hd : d < 0) (hC : 0 < C_val) :
    (2 : Int) ^ W < (q : Int) ^ L := by
  have hprod : ((2 : Int) ^ W - (q : Int) ^ L) * n_min < 0 := by
    rw [heq]
    exact Int.mul_neg_of_neg_of_pos hd hC
  exact Decidable.byContradiction fun hge => by
    have hnonneg : 0 ≤ ((2 : Int) ^ W - (q : Int) ^ L) := by omega
    have hmul : 0 ≤ ((2 : Int) ^ W - (q : Int) ^ L) * n_min :=
      Int.mul_nonneg hnonneg (Int.le_of_lt hn)
    omega

/-- Sharp inverse-tree positivity (`c ≤ q - 2`): if `c` is odd with `c + 2 ≤ q`, `y ≥ 1`, `u ≥ 1`,
    and `q * x = 2^u * y - c`, then `x ≥ 1`. For `q = 3`, `c = 1` is the UNIQUE positive odd
    shift with this property. -/
theorem inv_positivity_of_c_le_q_sub_2 {q c u : Nat} {y x : Int}
    (hq : 3 ≤ q) (hc : c + 2 ≤ q) (hc_odd : c % 2 = 1) (hu : 1 ≤ u) (hy : 1 ≤ y)
    (hstep : (q : Int) * x = (2 : Int) ^ u * y - (c : Int)) :
    1 ≤ x := by
  have h2u : (2 : Int) ≤ (2 : Int) ^ u := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hu
    rw [Int.pow_succ]
    have := two_pow_pos r
    omega
  have hmul : (2 : Int) * 1 ≤ (2 : Int) ^ u * y := by
    have h1 : (2 : Int) * 1 ≤ (2 : Int) ^ u * 1 :=
      Int.mul_le_mul_of_nonneg_right h2u (by omega)
    have h2 : (2 : Int) ^ u * 1 ≤ (2 : Int) ^ u * y :=
      Int.mul_le_mul_of_nonneg_left hy (by omega)
    omega
  have hgt : -(q : Int) < (q : Int) * x := by omega
  have hx_ne : x ≠ 0 := by
    intro hx0
    subst hx0
    have h2even : ((2 : Int) ^ u) % 2 = 0 := two_pow_mod_two_eq_zero hu
    have hprod : ((2 : Int) ^ u * y) % 2 = 0 := by
      rw [Int.mul_emod, h2even]
      simp
    omega
  exact Decidable.byContradiction fun hle => by
    have hxm1 : x ≤ -1 := by omega
    have hmul_neg : (q : Int) * x ≤ (q : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hxm1 (by omega)
    omega

/-- Sharpness witness (`c = q + 2`, e.g. `3x + 5`): starting at `y = 1, u = 1`, the inverse
    step leaks immediately to `x = -1 < 0`. -/
theorem inv_neg_counterexample_of_c_eq_q_add_2 (q : Nat) :
    (q : Int) * (-1) = (2 : Int) ^ (1 : Nat) * 1 - ((q + 2 : Nat) : Int) := by
  omega

end CollatzConjecture.AffineWorldControls
