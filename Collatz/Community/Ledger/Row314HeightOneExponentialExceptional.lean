import Collatz.Community.Ledger.Row314SmallerTransfers

/-!
# Height-One Exponential Exceptional Set and Interval-Budget Contraction

For the height-one Batch family `buyer q = 82 + 576 * q`:
1. The first six `shortcutStep` iterations normalize the two arms to
   `lowerArm q = 107 + 729 * q` and `upperArm q = 935 + 6561 * q` (both slopes odd).
2. For every `n : ℕ`, the explicit residue set `exceptionalSet n ⊆ Finset.range (2 ^ (35 * n))`
   excluding words with more than `21 * n` odd steps on either normalized arm has
   cardinality at most `2 ^ (34 * n + 1)` via the exact exponential moment at `3 / 2`:
   `∑ r < 2^k, 2^(k - oddCount k r) * 3^(oddCount k r) = 5^k` and `2 * 3125 ^ 7 < 3456 ^ 7`.
3. For every `n ≥ 2746` and every `q ≥ 2 ^ (35 * n)` with `q % 2 ^ (35 * n) ∉ exceptionalSet n`,
   both `shortcutStep^[6 + 35 * n] (buyer q)` and `shortcutStep^[6 + 35 * n] (9 * buyer q - 1)`
   are positive and fit in the `2 ^ 4096 * 196609` interval budget at `buyer q`, giving
   `InsideBudget (buyer q) (buyer q)` (definitionally equal to `Row314BudgetBasin.Inside (buyer q) (buyer q)`).
4. Covers whole binary progressions `q = r + 2 ^ (35 * n) * t` (`t ≥ 1`) off `exceptionalSet n`
   simultaneously, including all of their ternary refinements `t = c + 3 ^ e * z`, and
   specializes directly to any live guard / `Gap` predicate incompatible with `InsideBudget b b`
   (including `Row314ExternalFrontier.Gap`, `Row314ResidualBuyerRank.Live`,
   `Row314ResidualBuyerRank.Source`, and `Row314Ray40CommonBudget.Remaining`).

Note on imports: this module intentionally imports only `Collatz.Community.Ledger.Row314SmallerTransfers`
so it is simultaneously clash-free with `Collatz.Community` and directly importable from
`Collatz.Ledger.Row314ResidualBuyerRank` / `Collatz.Ledger.Row314ExternalFrontier`.
-/

namespace CollatzConjecture.Row314HeightOneExponentialExceptional

open Function
open Row314SmallerTransfers (Meets)

set_option exponentiation.threshold 5000

/-- Height-one Batch caller `b = 82 + 576 * q`. -/
def buyer (q : ℕ) : ℕ := 82 + 576 * q

/-- Lower arm after 6 shortcut steps: `107 + 729 * q`. -/
def lowerArm (q : ℕ) : ℕ := 107 + 729 * q

/-- Upper arm after 6 shortcut steps: `935 + 6561 * q`. -/
def upperArm (q : ℕ) : ℕ := 935 + 6561 * q

/-- Number of odd steps in the first `k` iterations of `shortcutStep` starting from `x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount k (shortcutStep x)

/-- Lower-arm exceptional residues modulo `2 ^ (35 * n)` (`> 21 * n` odd steps). -/
def exceptionalLower (n : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (35 * n))).filter (fun r => 21 * n < oddCount (35 * n) (lowerArm r))

/-- Upper-arm exceptional residues modulo `2 ^ (35 * n)` (`> 21 * n` odd steps). -/
def exceptionalUpper (n : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (35 * n))).filter (fun r => 21 * n < oddCount (35 * n) (upperArm r))

/-- Explicit combined exceptional residue set modulo `2 ^ (35 * n)`. -/
def exceptionalSet (n : ℕ) : Finset ℕ :=
  exceptionalLower n ∪ exceptionalUpper n

/-- Definitionally identical to `Row314BudgetBasin.Inside x B`. -/
def InsideBudget (x B : ℕ) : Prop :=
  ∃ a b : ℕ, Meets x a ∧ Meets (9 * x - 1) b ∧ 0 < a ∧ 0 < b ∧
    2 ^ 4096 * (196609 * max a b) ≤ B

/-- Every `n ≥ 2746` with `2 ^ (35 * n) ≤ b / 576` forces `b / 576` into `exceptionalSet n`. -/
def InExceptional (b : ℕ) : Prop :=
  ∀ n : ℕ, 2746 ≤ n → 2 ^ (35 * n) ≤ b / 576 → (b / 576) % 2 ^ (35 * n) ∈ exceptionalSet n

private theorem shortcutStep_even (m : ℕ) : shortcutStep (2 * m) = m := by
  simp [shortcutStep]

private theorem shortcutStep_odd (m : ℕ) : shortcutStep (2 * m + 1) = 3 * m + 2 := by
  simp [shortcutStep]
  omega

theorem buyer_mod576 (q : ℕ) : buyer q % 576 = 82 := by
  unfold buyer
  omega

theorem buyer_eq_of_mod576 {b : ℕ} (h1 : b % 576 = 82) : b = buyer (b / 576) := by
  unfold buyer
  omega

theorem lowerArm_eq (q : ℕ) : shortcutStep^[6] (buyer q) = lowerArm q := by
  unfold buyer lowerArm
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (82 + 576 * q)))))) = 107 + 729 * q
  rw [show 82 + 576 * q = 2 * (41 + 288 * q) by omega, shortcutStep_even]
  rw [show 41 + 288 * q = 2 * (20 + 144 * q) + 1 by omega, shortcutStep_odd]
  rw [show 3 * (20 + 144 * q) + 2 = 2 * (31 + 216 * q) by omega, shortcutStep_even]
  rw [show 31 + 216 * q = 2 * (15 + 108 * q) + 1 by omega, shortcutStep_odd]
  rw [show 3 * (15 + 108 * q) + 2 = 2 * (23 + 162 * q) + 1 by omega, shortcutStep_odd]
  rw [show 3 * (23 + 162 * q) + 2 = 2 * (35 + 243 * q) + 1 by omega, shortcutStep_odd]
  omega

theorem upperArm_eq (q : ℕ) : shortcutStep^[6] (9 * buyer q - 1) = upperArm q := by
  unfold buyer upperArm
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (9 * (82 + 576 * q) - 1)))))) = 935 + 6561 * q
  rw [show 9 * (82 + 576 * q) - 1 = 2 * (368 + 2592 * q) + 1 by omega, shortcutStep_odd]
  rw [show 3 * (368 + 2592 * q) + 2 = 2 * (553 + 3888 * q) by omega, shortcutStep_even]
  rw [show 553 + 3888 * q = 2 * (276 + 1944 * q) + 1 by omega, shortcutStep_odd]
  rw [show 3 * (276 + 1944 * q) + 2 = 2 * (415 + 2916 * q) by omega, shortcutStep_even]
  rw [show 415 + 2916 * q = 2 * (207 + 1458 * q) + 1 by omega, shortcutStep_odd]
  rw [show 3 * (207 + 1458 * q) + 2 = 2 * (311 + 2187 * q) + 1 by omega, shortcutStep_odd]
  omega

theorem shortcutStep_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  by_cases h : x % 2 = 0
  · have he : x = 2 * (x / 2) := by omega
    have hpos : 0 < x / 2 := by omega
    rw [he, shortcutStep_even]
    exact hpos
  · have ho : x = 2 * (x / 2) + 1 := by omega
    rw [ho, shortcutStep_odd]
    omega

theorem iterate_shortcutStep_pos (k : ℕ) {x : ℕ} (hx : 0 < x) : 0 < shortcutStep^[k] x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih (shortcutStep_pos hx)

theorem oddCount_le (k x : ℕ) : oddCount k x ≤ k := by
  induction k generalizing x with
  | zero => simp [oddCount]
  | succ k ih =>
    unfold oddCount
    have := ih (shortcutStep x)
    split <;> omega

private theorem shortcutStep_mod_pow2 (k x : ℕ) :
    shortcutStep (x % 2 ^ (k + 1)) % 2 ^ k = shortcutStep x % 2 ^ k := by
  set q := x / 2 ^ (k + 1)
  set r := x % 2 ^ (k + 1)
  have hx : x = r + 2 ^ (k + 1) * q := by
    rw [add_comm]
    exact (Nat.div_add_mod x (2 ^ (k + 1))).symm
  rw [hx]
  by_cases he : r % 2 = 0
  · have h1 : r = 2 * (r / 2) := by omega
    rw [h1, shortcutStep_even]
    rw [show 2 * (r / 2) + 2 ^ (k + 1) * q = 2 * (r / 2 + 2 ^ k * q) by rw [pow_succ']; ring]
    rw [shortcutStep_even, Nat.add_mul_mod_self_left]
  · have h1 : r = 2 * (r / 2) + 1 := by omega
    rw [h1, shortcutStep_odd]
    rw [show 2 * (r / 2) + 1 + 2 ^ (k + 1) * q = 2 * (r / 2 + 2 ^ k * q) + 1 by rw [pow_succ']; ring]
    rw [shortcutStep_odd]
    rw [show 3 * (r / 2 + 2 ^ k * q) + 2 = (3 * (r / 2) + 2) + 2 ^ k * (3 * q) by ring]
    rw [Nat.add_mul_mod_self_left]

theorem oddCount_mod (k x : ℕ) : oddCount k (x % 2 ^ k) = oddCount k x := by
  induction k generalizing x with
  | zero => simp [oddCount]
  | succ k ih =>
    unfold oddCount
    have hmod2 : (x % 2 ^ (k + 1)) % 2 = x % 2 := by
      have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
      exact Nat.mod_mod_of_dvd x hd
    rw [hmod2, ← ih (shortcutStep (x % 2 ^ (k + 1))), shortcutStep_mod_pow2, ih]

theorem oddCount_eq_of_mod_eq {k x y : ℕ} (h : x % 2 ^ k = y % 2 ^ k) :
    oddCount k x = oddCount k y := by
  rw [← oddCount_mod k x, h, oddCount_mod k y]

/-- Exact affine upper bound on `k` shortcut steps in terms of `oddCount k x`. -/
theorem two_pow_mul_iterate_lt (k x : ℕ) :
    2 ^ k * shortcutStep^[k] x < 3 ^ (oddCount k x) * (x + 2 ^ k) := by
  induction k generalizing x with
  | zero =>
    simp [oddCount]
  | succ k ih =>
    rw [iterate_succ_apply]
    rw [show 2 ^ (k + 1) * shortcutStep^[k] (shortcutStep x) =
        2 * (2 ^ k * shortcutStep^[k] (shortcutStep x)) by rw [pow_succ']; ring]
    have hstep := ih (shortcutStep x)
    have hmul : 2 * (2 ^ k * shortcutStep^[k] (shortcutStep x)) <
        2 * (3 ^ (oddCount k (shortcutStep x)) * (shortcutStep x + 2 ^ k)) :=
      Nat.mul_lt_mul_of_pos_left hstep (by decide)
    have hrew : 2 * (3 ^ (oddCount k (shortcutStep x)) * (shortcutStep x + 2 ^ k)) =
        3 ^ (oddCount k (shortcutStep x)) * (2 * shortcutStep x + 2 ^ (k + 1)) := by
      rw [pow_succ']
      ring
    rw [hrew] at hmul
    unfold oddCount
    by_cases ho : x % 2 = 1
    · simp only [ho, ↓reduceIte]
      have h2y : 2 * shortcutStep x = 3 * x + 1 := by
        have hx : x = 2 * (x / 2) + 1 := by omega
        rw [hx, shortcutStep_odd]
        omega
      have h2pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      have hle : 2 * shortcutStep x + 2 ^ (k + 1) ≤ 3 * (x + 2 ^ (k + 1)) := by omega
      have hle2 : 3 ^ (oddCount k (shortcutStep x)) * (2 * shortcutStep x + 2 ^ (k + 1)) ≤
          3 ^ (1 + oddCount k (shortcutStep x)) * (x + 2 ^ (k + 1)) := by
        calc 3 ^ (oddCount k (shortcutStep x)) * (2 * shortcutStep x + 2 ^ (k + 1))
            ≤ 3 ^ (oddCount k (shortcutStep x)) * (3 * (x + 2 ^ (k + 1))) :=
              Nat.mul_le_mul_left _ hle
          _ = 3 ^ (1 + oddCount k (shortcutStep x)) * (x + 2 ^ (k + 1)) := by
              rw [add_comm 1, pow_succ]
              ring
      exact hmul.trans_le hle2
    · simp only [ho, ↓reduceIte, Nat.zero_add]
      have h2y : 2 * shortcutStep x = x := by
        have hx : x = 2 * (x / 2) := by omega
        rw [hx, shortcutStep_even]
      rwa [h2y] at hmul

private theorem coprime_two_pow_of_odd (k : ℕ) {s : ℕ} (hs : s % 2 = 1) :
    Nat.Coprime (2 ^ k) s := by
  have h2 : Nat.Coprime 2 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  exact h2.pow_left k

private theorem affine_mod_pow2_injOn {k a s : ℕ} (hs : s % 2 = 1) :
    Set.InjOn (fun r => (a + s * r) % 2 ^ k) (Finset.range (2 ^ k)) := by
  intro r1 hr1 r2 hr2 heq
  dsimp only at heq
  simp only [Finset.coe_range, Set.mem_Iio] at hr1 hr2
  have hcop := coprime_two_pow_of_odd k hs
  rcases le_total r1 r2 with hle | hle
  · have hdvd : 2 ^ k ∣ s * (r2 - r1) := by
      have hsub : (a + s * r2) - (a + s * r1) = s * (r2 - r1) := by
        rw [Nat.add_sub_add_left, ← Nat.mul_sub]
      have hd : 2 ^ k ∣ (a + s * r2) - (a + s * r1) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h1 := Nat.div_add_mod (a + s * r1) (2 ^ k)
        have h2 := Nat.div_add_mod (a + s * r2) (2 ^ k)
        have hdiff : (a + s * r2) - (a + s * r1) =
            2 ^ k * ((a + s * r2) / 2 ^ k - (a + s * r1) / 2 ^ k) := by
          conv_lhs => rw [← h2, ← h1]
          rw [heq, Nat.add_sub_add_right, ← Nat.mul_sub]
        rw [hdiff, Nat.mul_mod_right]
      rwa [hsub] at hd
    have hdiff : 2 ^ k ∣ (r2 - r1) := hcop.dvd_of_dvd_mul_left hdvd
    have hzero : r2 - r1 = 0 := Nat.eq_zero_of_dvd_of_lt hdiff (by omega)
    omega
  · have hdvd : 2 ^ k ∣ s * (r1 - r2) := by
      have hsub : (a + s * r1) - (a + s * r2) = s * (r1 - r2) := by
        rw [Nat.add_sub_add_left, ← Nat.mul_sub]
      have hd : 2 ^ k ∣ (a + s * r1) - (a + s * r2) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h1 := Nat.div_add_mod (a + s * r1) (2 ^ k)
        have h2 := Nat.div_add_mod (a + s * r2) (2 ^ k)
        have hdiff : (a + s * r1) - (a + s * r2) =
            2 ^ k * ((a + s * r1) / 2 ^ k - (a + s * r2) / 2 ^ k) := by
          conv_lhs => rw [← h1, ← h2]
          rw [heq, Nat.add_sub_add_right, ← Nat.mul_sub]
        rw [hdiff, Nat.mul_mod_right]
      rwa [hsub] at hd
    have hdiff : 2 ^ k ∣ (r1 - r2) := hcop.dvd_of_dvd_mul_left hdvd
    have hzero : r1 - r2 = 0 := Nat.eq_zero_of_dvd_of_lt hdiff (by omega)
    omega

private theorem affine_mod_pow2_image {k a s : ℕ} (hs : s % 2 = 1) :
    (Finset.range (2 ^ k)).image (fun r => (a + s * r) % 2 ^ k) = Finset.range (2 ^ k) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
    rcases hy with ⟨r, _, rfl⟩
    exact Nat.mod_lt _ (Nat.two_pow_pos k)
  · rw [Finset.card_image_of_injOn (affine_mod_pow2_injOn hs)]

private theorem range_two_mul_eq_union (N : ℕ) :
    Finset.range (2 * N) =
      (Finset.range N).image (fun m => 2 * m) ∪
      (Finset.range N).image (fun m => 2 * m + 1) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    by_cases he : x % 2 = 0
    · left; exact ⟨x / 2, by omega, by omega⟩
    · right; exact ⟨x / 2, by omega, by omega⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega

private theorem range_even_odd_disjoint (N : ℕ) :
    Disjoint ((Finset.range N).image (fun m => 2 * m))
             ((Finset.range N).image (fun m => 2 * m + 1)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨m1, _, rfl⟩
  rcases hx2 with ⟨m2, _, h⟩
  omega

/-- Exact exponential moment at `3 / 2` in integer form:
    `∑_{r < 2^k} 2^(k - oddCount k r) * 3^(oddCount k r) = 5^k`. -/
theorem expMoment_sum (k : ℕ) :
    (Finset.range (2 ^ k)).sum (fun r => 2 ^ (k - oddCount k r) * 3 ^ (oddCount k r)) = 5 ^ k := by
  induction k with
  | zero =>
    simp [oddCount]
  | succ k ih =>
    rw [pow_succ' 2 k, range_two_mul_eq_union (2 ^ k),
      Finset.sum_union (range_even_odd_disjoint (2 ^ k))]
    have heven_inj : Set.InjOn (fun m => 2 * m) (Finset.range (2 ^ k)) := by
      intro _ _ _ _ h; dsimp only at h; omega
    have hodd_inj : Set.InjOn (fun m => 2 * m + 1) (Finset.range (2 ^ k)) := by
      intro _ _ _ _ h; dsimp only at h; omega
    rw [Finset.sum_image heven_inj, Finset.sum_image hodd_inj]
    have heven :
        (Finset.range (2 ^ k)).sum
          (fun m => 2 ^ (k + 1 - oddCount (k + 1) (2 * m)) * 3 ^ (oddCount (k + 1) (2 * m))) =
        2 * 5 ^ k := by
      have hterm : ∀ m ∈ Finset.range (2 ^ k),
          2 ^ (k + 1 - oddCount (k + 1) (2 * m)) * 3 ^ (oddCount (k + 1) (2 * m)) =
          2 * (2 ^ (k - oddCount k m) * 3 ^ (oddCount k m)) := by
        intro m _
        have hoc : oddCount (k + 1) (2 * m) = oddCount k m := by
          rw [oddCount]
          have h0 : (2 * m) % 2 ≠ 1 := by omega
          simp only [h0, ↓reduceIte, Nat.zero_add, shortcutStep_even]
        have hle := oddCount_le k m
        rw [hoc, show k + 1 - oddCount k m = (k - oddCount k m) + 1 by omega, pow_succ']
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
    have hodd :
        (Finset.range (2 ^ k)).sum
          (fun m => 2 ^ (k + 1 - oddCount (k + 1) (2 * m + 1)) * 3 ^ (oddCount (k + 1) (2 * m + 1))) =
        3 * 5 ^ k := by
      let g : ℕ → ℕ := fun r => 2 ^ (k - oddCount k r) * 3 ^ (oddCount k r)
      have hterm : ∀ m ∈ Finset.range (2 ^ k),
          2 ^ (k + 1 - oddCount (k + 1) (2 * m + 1)) * 3 ^ (oddCount (k + 1) (2 * m + 1)) =
          3 * g ((2 + 3 * m) % 2 ^ k) := by
        intro m _
        have hoc : oddCount (k + 1) (2 * m + 1) = 1 + oddCount k ((2 + 3 * m) % 2 ^ k) := by
          rw [oddCount]
          have h1 : (2 * m + 1) % 2 = 1 := by omega
          simp only [h1, ↓reduceIte, shortcutStep_odd]
          rw [show 3 * m + 2 = 2 + 3 * m by omega, oddCount_mod]
        have hsub : k + 1 - (1 + oddCount k ((2 + 3 * m) % 2 ^ k)) =
            k - oddCount k ((2 + 3 * m) % 2 ^ k) := by omega
        rw [hoc, hsub, add_comm 1, pow_succ']
        dsimp only [g]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbij : (Finset.range (2 ^ k)).sum (fun m => g ((2 + 3 * m) % 2 ^ k)) =
          (Finset.range (2 ^ k)).sum g := by
        rw [← Finset.sum_image (affine_mod_pow2_injOn (k := k) (a := 2) (s := 3) (by decide)),
          affine_mod_pow2_image (by decide)]
      rw [hbij, ih]
    rw [heven, hodd, pow_succ']
    ring

/-- The base exponential-moment inequality `(3125 / 3456) ^ 7 < 1 / 2` in exact integer form. -/
theorem base_moment_ratio : 2 * 3125 ^ 7 < 3456 ^ 7 := by decide

private theorem expMoment_markov_base : 5 ^ 35 ≤ 2 ^ 34 * (2 ^ 14 * 3 ^ 21) := by
  have h := base_moment_ratio
  have h1 : 5 ^ 35 = 3125 ^ 7 := by decide
  have h2 : 2 * (2 ^ 34 * (2 ^ 14 * 3 ^ 21)) = 3456 ^ 7 := by decide
  omega

private theorem weight_mono {k a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    2 ^ (k - a) * 3 ^ a ≤ 2 ^ (k - b) * 3 ^ b := by
  have h2 : 2 ^ (k - a) = 2 ^ (k - b) * 2 ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : 3 ^ b = 3 ^ a * 3 ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2, h3]
  calc 2 ^ (k - b) * 2 ^ (b - a) * 3 ^ a
      = 2 ^ (k - b) * 3 ^ a * 2 ^ (b - a) := by ring
    _ ≤ 2 ^ (k - b) * 3 ^ a * 3 ^ (b - a) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) (b - a))
    _ = 2 ^ (k - b) * (3 ^ a * 3 ^ (b - a)) := by ring

/-- At most `2 ^ (34 * n)` residues modulo `2 ^ (35 * n)` have more than `21 * n` odd steps. -/
theorem heavyResidues_card_le (n : ℕ) :
    ((Finset.range (2 ^ (35 * n))).filter (fun r => 21 * n < oddCount (35 * n) r)).card ≤
      2 ^ (34 * n) := by
  set S := (Finset.range (2 ^ (35 * n))).filter (fun r => 21 * n < oddCount (35 * n) r)
  have hlow : S.card * (2 ^ (14 * n) * 3 ^ (21 * n)) ≤
      S.sum (fun r => 2 ^ (35 * n - oddCount (35 * n) r) * 3 ^ (oddCount (35 * n) r)) := by
    calc S.card * (2 ^ (14 * n) * 3 ^ (21 * n))
        = S.sum (fun _ => 2 ^ (14 * n) * 3 ^ (21 * n)) := by simp
      _ ≤ S.sum (fun r => 2 ^ (35 * n - oddCount (35 * n) r) * 3 ^ (oddCount (35 * n) r)) := by
          apply Finset.sum_le_sum
          intro r hr
          have hgt : 21 * n < oddCount (35 * n) r := (Finset.mem_filter.mp hr).2
          have hle := oddCount_le (35 * n) r
          have hm := weight_mono (k := 35 * n) (le_of_lt hgt) hle
          rwa [show 35 * n - 21 * n = 14 * n by omega] at hm
  have hsub : S.sum (fun r => 2 ^ (35 * n - oddCount (35 * n) r) * 3 ^ (oddCount (35 * n) r)) ≤
      5 ^ (35 * n) := by
    rw [← expMoment_sum (35 * n)]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpow : 5 ^ (35 * n) ≤ 2 ^ (34 * n) * (2 ^ (14 * n) * 3 ^ (21 * n)) := by
    calc 5 ^ (35 * n)
        = (5 ^ 35) ^ n := by rw [pow_mul]
      _ ≤ (2 ^ 34 * (2 ^ 14 * 3 ^ 21)) ^ n := Nat.pow_le_pow_left expMoment_markov_base n
      _ = 2 ^ (34 * n) * (2 ^ (14 * n) * 3 ^ (21 * n)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have htot := (hlow.trans hsub).trans hpow
  have hpos : 0 < 2 ^ (14 * n) * 3 ^ (21 * n) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_right htot hpos

private theorem affine_heavy_card_le (n a s : ℕ) (hs : s % 2 = 1) :
    ((Finset.range (2 ^ (35 * n))).filter
      (fun r => 21 * n < oddCount (35 * n) (a + s * r))).card ≤ 2 ^ (34 * n) := by
  let f : ℕ → ℕ := fun r => (a + s * r) % 2 ^ (35 * n)
  have hmaps : ∀ r ∈ (Finset.range (2 ^ (35 * n))).filter
        (fun r => 21 * n < oddCount (35 * n) (a + s * r)),
      f r ∈ (Finset.range (2 ^ (35 * n))).filter (fun r => 21 * n < oddCount (35 * n) r) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    simpa only [f, oddCount_mod] using hr.2
  have hinj : Set.InjOn f
      ((Finset.range (2 ^ (35 * n))).filter (fun r => 21 * n < oddCount (35 * n) (a + s * r))) :=
    (affine_mod_pow2_injOn hs).mono (Finset.filter_subset _ _)
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (heavyResidues_card_le n)

theorem exceptionalLower_card_le (n : ℕ) : (exceptionalLower n).card ≤ 2 ^ (34 * n) :=
  affine_heavy_card_le n 107 729 (by decide)

theorem exceptionalUpper_card_le (n : ℕ) : (exceptionalUpper n).card ≤ 2 ^ (34 * n) :=
  affine_heavy_card_le n 935 6561 (by decide)

theorem exceptionalSet_subset (n : ℕ) : exceptionalSet n ⊆ Finset.range (2 ^ (35 * n)) :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Explicit exceptional set has cardinality at most `2 ^ (34 * n + 1)` modulo `2 ^ (35 * n)`. -/
theorem exceptionalSet_card_le (n : ℕ) : (exceptionalSet n).card ≤ 2 ^ (34 * n + 1) := by
  calc (exceptionalSet n).card
      ≤ (exceptionalLower n).card + (exceptionalUpper n).card := Finset.card_union_le _ _
    _ ≤ 2 ^ (34 * n) + 2 ^ (34 * n) :=
        Nat.add_le_add (exceptionalLower_card_le n) (exceptionalUpper_card_le n)
    _ = 2 ^ (34 * n + 1) := by rw [pow_succ]; ring

private theorem pow_budget_le {n : ℕ} (hn : 2746 ≤ n) :
    2 ^ 4096 * (196609 * 12) * 3 ^ (21 * n) ≤ 2 ^ (35 * n) := by
  have hstep : 3 * 3 ^ 21 ≤ 2 ^ 35 := by decide
  have hpow : 3 ^ n * 3 ^ (21 * n) ≤ 2 ^ (35 * n) := by
    calc 3 ^ n * 3 ^ (21 * n)
        = (3 * 3 ^ 21) ^ n := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ 35) ^ n := Nat.pow_le_pow_left hstep n
      _ = 2 ^ (35 * n) := by rw [← pow_mul]
  have hcoeff : 196609 * 12 ≤ 2 ^ 23 := by decide
  have hbase : 2 ^ 4096 * (196609 * 12) ≤ 3 ^ n := by
    calc 2 ^ 4096 * (196609 * 12)
        ≤ 2 ^ 4096 * 2 ^ 23 := Nat.mul_le_mul_left _ hcoeff
      _ = (2 ^ 3) ^ 1373 := by
          rw [← pow_add, ← pow_mul, show (4096 + 23 : ℕ) = 3 * 1373 by decide]
      _ ≤ (3 ^ 2) ^ 1373 := Nat.pow_le_pow_left (by decide) 1373
      _ = 3 ^ 2746 := by
          rw [← pow_mul, show (2 * 1373 : ℕ) = 2746 by decide]
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact (Nat.mul_le_mul_right (3 ^ (21 * n)) hbase).trans hpow

private theorem oddCount_lower_le_of_not_mem {n q : ℕ}
    (hoff : q % 2 ^ (35 * n) ∉ exceptionalSet n) :
    oddCount (35 * n) (lowerArm q) ≤ 21 * n := by
  have hnot : q % 2 ^ (35 * n) ∉ exceptionalLower n :=
    fun h => hoff (Finset.mem_union_left _ h)
  have hlt : q % 2 ^ (35 * n) < 2 ^ (35 * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hng : ¬(21 * n < oddCount (35 * n) (lowerArm (q % 2 ^ (35 * n)))) := by
    intro hgt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hgt⟩)
  have hmod : lowerArm q % 2 ^ (35 * n) = lowerArm (q % 2 ^ (35 * n)) % 2 ^ (35 * n) := by
    unfold lowerArm
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
  rw [oddCount_eq_of_mod_eq hmod]
  omega

private theorem oddCount_upper_le_of_not_mem {n q : ℕ}
    (hoff : q % 2 ^ (35 * n) ∉ exceptionalSet n) :
    oddCount (35 * n) (upperArm q) ≤ 21 * n := by
  have hnot : q % 2 ^ (35 * n) ∉ exceptionalUpper n :=
    fun h => hoff (Finset.mem_union_right _ h)
  have hlt : q % 2 ^ (35 * n) < 2 ^ (35 * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hng : ¬(21 * n < oddCount (35 * n) (upperArm (q % 2 ^ (35 * n)))) := by
    intro hgt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hgt⟩)
  have hmod : upperArm q % 2 ^ (35 * n) = upperArm (q % 2 ^ (35 * n)) % 2 ^ (35 * n) := by
    unfold upperArm
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
  rw [oddCount_eq_of_mod_eq hmod]
  omega

/-- For `n ≥ 2746` and `q ≥ 2 ^ (35 * n)` off `exceptionalSet n`, both arms at clock
    `6 + 35 * n` are positive and fit inside the `2 ^ 4096 * 196609` interval budget at `buyer q`. -/
theorem off_exceptional_arms_budget {n q : ℕ} (hn : 2746 ≤ n) (hq : 2 ^ (35 * n) ≤ q)
    (hoff : q % 2 ^ (35 * n) ∉ exceptionalSet n) :
    0 < shortcutStep^[6 + 35 * n] (buyer q) ∧
    0 < shortcutStep^[6 + 35 * n] (9 * buyer q - 1) ∧
    2 ^ 4096 * (196609 * max (shortcutStep^[6 + 35 * n] (buyer q))
      (shortcutStep^[6 + 35 * n] (9 * buyer q - 1))) ≤ buyer q := by
  have hlo_eq : shortcutStep^[6 + 35 * n] (buyer q) =
      shortcutStep^[35 * n] (lowerArm q) := by
    rw [add_comm 6, iterate_add_apply, lowerArm_eq]
  have hhi_eq : shortcutStep^[6 + 35 * n] (9 * buyer q - 1) =
      shortcutStep^[35 * n] (upperArm q) := by
    rw [add_comm 6, iterate_add_apply, upperArm_eq]
  have hlo_pos : 0 < shortcutStep^[6 + 35 * n] (buyer q) := by
    rw [hlo_eq]
    exact iterate_shortcutStep_pos (35 * n) (by unfold lowerArm; omega)
  have hhi_pos : 0 < shortcutStep^[6 + 35 * n] (9 * buyer q - 1) := by
    rw [hhi_eq]
    exact iterate_shortcutStep_pos (35 * n) (by unfold upperArm; omega)
  refine ⟨hlo_pos, hhi_pos, ?_⟩
  have ho_lo := oddCount_lower_le_of_not_mem hoff
  have ho_hi := oddCount_upper_le_of_not_mem hoff
  have hlo_arm : lowerArm q + 2 ^ (35 * n) ≤ 12 * buyer q := by
    unfold lowerArm buyer; omega
  have hhi_arm : upperArm q + 2 ^ (35 * n) ≤ 12 * buyer q := by
    unfold upperArm buyer; omega
  have hlo_bound : 2 ^ (35 * n) * shortcutStep^[6 + 35 * n] (buyer q) ≤
      3 ^ (21 * n) * (12 * buyer q) := by
    rw [hlo_eq]
    calc 2 ^ (35 * n) * shortcutStep^[35 * n] (lowerArm q)
        ≤ 3 ^ (oddCount (35 * n) (lowerArm q)) * (lowerArm q + 2 ^ (35 * n)) :=
          (two_pow_mul_iterate_lt (35 * n) (lowerArm q)).le
      _ ≤ 3 ^ (21 * n) * (12 * buyer q) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ho_lo) hlo_arm
  have hhi_bound : 2 ^ (35 * n) * shortcutStep^[6 + 35 * n] (9 * buyer q - 1) ≤
      3 ^ (21 * n) * (12 * buyer q) := by
    rw [hhi_eq]
    calc 2 ^ (35 * n) * shortcutStep^[35 * n] (upperArm q)
        ≤ 3 ^ (oddCount (35 * n) (upperArm q)) * (upperArm q + 2 ^ (35 * n)) :=
          (two_pow_mul_iterate_lt (35 * n) (upperArm q)).le
      _ ≤ 3 ^ (21 * n) * (12 * buyer q) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ho_hi) hhi_arm
  have hmax : 2 ^ (35 * n) * max (shortcutStep^[6 + 35 * n] (buyer q))
      (shortcutStep^[6 + 35 * n] (9 * buyer q - 1)) ≤ 3 ^ (21 * n) * (12 * buyer q) := by
    rcases le_total (shortcutStep^[6 + 35 * n] (buyer q))
      (shortcutStep^[6 + 35 * n] (9 * buyer q - 1)) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hscaled : 2 ^ (35 * n) *
      (2 ^ 4096 * (196609 * max (shortcutStep^[6 + 35 * n] (buyer q))
        (shortcutStep^[6 + 35 * n] (9 * buyer q - 1)))) ≤
      2 ^ (35 * n) * buyer q := by
    calc 2 ^ (35 * n) *
          (2 ^ 4096 * (196609 * max (shortcutStep^[6 + 35 * n] (buyer q))
            (shortcutStep^[6 + 35 * n] (9 * buyer q - 1))))
        = 2 ^ 4096 * 196609 *
            (2 ^ (35 * n) * max (shortcutStep^[6 + 35 * n] (buyer q))
              (shortcutStep^[6 + 35 * n] (9 * buyer q - 1))) := by ring
      _ ≤ 2 ^ 4096 * 196609 * (3 ^ (21 * n) * (12 * buyer q)) :=
          Nat.mul_le_mul_left _ hmax
      _ = (2 ^ 4096 * (196609 * 12) * 3 ^ (21 * n)) * buyer q := by ring
      _ ≤ 2 ^ (35 * n) * buyer q := Nat.mul_le_mul_right _ (pow_budget_le hn)
  exact Nat.le_of_mul_le_mul_left hscaled (Nat.two_pow_pos (35 * n))

/-- Every `q ≥ 2 ^ (35 * n)` (`n ≥ 2746`) off `exceptionalSet n` satisfies `InsideBudget (buyer q) (buyer q)`
    (definitionally equal to `Row314BudgetBasin.Inside (buyer q) (buyer q)`). -/
theorem off_exceptional_insideBudget {n q : ℕ} (hn : 2746 ≤ n) (hq : 2 ^ (35 * n) ≤ q)
    (hoff : q % 2 ^ (35 * n) ∉ exceptionalSet n) :
    InsideBudget (buyer q) (buyer q) := by
  obtain ⟨hlo, hhi, hbud⟩ := off_exceptional_arms_budget hn hq hoff
  exact ⟨shortcutStep^[6 + 35 * n] (buyer q), shortcutStep^[6 + 35 * n] (9 * buyer q - 1),
    ⟨6 + 35 * n, 0, rfl⟩, ⟨6 + 35 * n, 0, rfl⟩, hlo, hhi, hbud⟩

/-- Whole binary progressions off `exceptionalSet n` (`q = r + 2 ^ (35 * n) * t`, `1 ≤ t`)
    simultaneously satisfy `InsideBudget (buyer q) (buyer q)`. -/
theorem binary_progression_insideBudget {n r t : ℕ} (hn : 2746 ≤ n) (hr : r < 2 ^ (35 * n))
    (hoff : r ∉ exceptionalSet n) (ht : 1 ≤ t) :
    InsideBudget (buyer (r + 2 ^ (35 * n) * t)) (buyer (r + 2 ^ (35 * n) * t)) := by
  have hq : 2 ^ (35 * n) ≤ r + 2 ^ (35 * n) * t := by
    have : 2 ^ (35 * n) * 1 ≤ 2 ^ (35 * n) * t := Nat.mul_le_mul_left _ ht
    omega
  have hmod : (r + 2 ^ (35 * n) * t) % 2 ^ (35 * n) = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact off_exceptional_insideBudget hn hq (by rwa [hmod])

/-- All ternary refinements `q = r + 2 ^ (35 * n) * (c + 3 ^ e * z)` (`1 ≤ c + 3 ^ e * z`)
    of a non-exceptional binary residue satisfy `InsideBudget (buyer q) (buyer q)`. -/
theorem ternary_refinement_insideBudget {n r e c z : ℕ} (hn : 2746 ≤ n) (hr : r < 2 ^ (35 * n))
    (hoff : r ∉ exceptionalSet n) (ht : 1 ≤ c + 3 ^ e * z) :
    InsideBudget (buyer (r + 2 ^ (35 * n) * (c + 3 ^ e * z)))
      (buyer (r + 2 ^ (35 * n) * (c + 3 ^ e * z))) :=
  binary_progression_insideBudget hn hr hoff ht

/-- Generic live-guard specialization: any predicate `G : ℕ → Prop` on height-one callers
    that excludes `InsideBudget b b` (such as `Row314ExternalFrontier.Gap`,
    `Row314ResidualBuyerRank.Live`, or `fun b => ∃ h, parent h = b ∧ Source h`)
    forces `InExceptional b`. -/
theorem live_guard_imp_inExceptional {G : ℕ → Prop}
    (hG : ∀ b, G b → b % 576 = 82 ∧ ¬InsideBudget b b) {b : ℕ} (hb : G b) :
    InExceptional b := by
  intro n hn hq
  by_contra hoff
  obtain ⟨h1, hnot⟩ := hG b hb
  have hbe : b = buyer (b / 576) := buyer_eq_of_mod576 h1
  rw [hbe] at hnot
  exact hnot (off_exceptional_insideBudget hn hq hoff)

/-- Generic residual-frontier refinement: for any indexed live-source predicate `S : ℕ → Prop`
    with caller map `p : ℕ → ℕ` whose live callers satisfy `p h % 576 = 82 ∧ ¬InsideBudget (p h) (p h)`,
    adjoining `InExceptional (p h)` leaves any residual obligation `∀ h, S h → R h` unchanged,
    retaining every exclusion encoded inside `S`. -/
theorem residual_guard_iff {S R : ℕ → Prop} {p : ℕ → ℕ}
    (hS : ∀ h, S h → p h % 576 = 82 ∧ ¬InsideBudget (p h) (p h)) :
    (∀ h, S h → R h) ↔ (∀ h, S h → InExceptional (p h) → R h) := by
  constructor
  · intro hall h hs _
    exact hall h hs
  · intro hall h hs
    exact hall h hs (live_guard_imp_inExceptional (G := fun b => ∃ h', p h' = b ∧ S h')
      (fun b ⟨h', heq, hs'⟩ => heq ▸ hS h' hs') ⟨h, rfl, hs⟩)

#print axioms lowerArm_eq
#print axioms upperArm_eq
#print axioms expMoment_sum
#print axioms base_moment_ratio
#print axioms heavyResidues_card_le
#print axioms exceptionalSet_card_le
#print axioms off_exceptional_arms_budget
#print axioms off_exceptional_insideBudget
#print axioms binary_progression_insideBudget
#print axioms ternary_refinement_insideBudget
#print axioms live_guard_imp_inExceptional
#print axioms residual_guard_iff

end CollatzConjecture.Row314HeightOneExponentialExceptional
