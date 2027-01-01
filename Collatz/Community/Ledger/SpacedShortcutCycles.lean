import Mathlib
import Collatz.Community.Ledger.SpacedLevelCycles
import Collatz.Community.Ledger.CycleOddStepsTenMillion

/-!
# Shortcut cycles in the `LevelPeakBound` convention; Theorem F for shortcut cycles

Bridge from an actual cycle of the shortcut map `T = shortcutStep` to the cycle data
`(x, e, h)` of `LevelPeakBound` / `SpacedLevelCycles`, and the resulting statements about
positive shortcut cycles avoiding `1`.

**The data of an odd point `n` of a `T`-cycle.** Let `S = period n` be the minimal period of `n`
under `T` and `K = oddCount n` the number of odd points among `n, T n, …, T^(S-1) n`.
* `oddPt n i = syr^[i] n` is the `i`-th odd point of the orbit (`syr y = oddPart (3y+1)`), and
  `gap n i = v₂(3 · oddPt n i + 1)`, so `2^(gap n i) · oddPt n (i+1) = 3 · oddPt n i + 1`;
* `path n i = ∑_{j<i} gap n j` (the time of the `i`-th odd point, `path n K = S`),
  `tmpl n i = ⌊i S / K⌋` (the template), and the **level function**
  `level n i = lift n + ⌊iS/K⌋ - path n i` with `lift n = max_{j<K} (path n j - ⌊jS/K⌋)`.
  So `level` is the template minus the path, shifted to have minimum `0`; it is `K`-periodic and
  `gap n i + level n (i+1) = (⌊(i+1)S/K⌋ - ⌊iS/K⌋) + level n i` (`cycle_data`).

`cycle_data` gives all the hypotheses of `SpacedLevelCycles.no_spaced_cycle_*`, and
`CycleOddStepsTenMillion.odd_steps_ge` gives `10946 ≤ K`. Corollaries: for an odd point `n` of a
positive shortcut cycle avoiding `1`, the level function is not
* `< 2` and `Spaced 45` (`no_spaced_shortcut_cycle_2_45`),
* `< 3` and `Spaced 60` (`no_spaced_shortcut_cycle_3_60`, from the new row `no_spaced_cycle_3_60`),
* `< 4` and `Spaced 70` (`no_spaced_shortcut_cycle_4_70`).

**Row `(3, 60)`** (`no_spaced_cycle_3_60`), as row `(4, 70)` of `SpacedLevelCycles`: window
count `c n ≤ 37 (1061/1000)^n`; Farey segments `[10946, 6.4·10^7)` (`l = 34`),
`[6.4·10^7, 7.8·10^36)` (`l = 156`), `[7.8·10^36, 5.2·10^37)` (`l = 160`); Erichou range
`K ≥ 3^79`.
-/

namespace CollatzConjecture.SpacedShortcutCycles

open CollatzConjecture Finset SpacedLevelCycles

/-! ## 2-adic valuation and odd part -/

/-- The 2-adic valuation (`0` at `0`). -/
def v2 (m : ℕ) : ℕ := if h : m ≠ 0 ∧ m % 2 = 0 then v2 (m / 2) + 1 else 0
termination_by m
decreasing_by omega

/-- The odd part (`0` at `0`). -/
def oddPart (m : ℕ) : ℕ := if h : m ≠ 0 ∧ m % 2 = 0 then oddPart (m / 2) else m
termination_by m
decreasing_by omega

theorem v2_spec (m : ℕ) : 2 ^ v2 m * oddPart m = m ∧ (m ≠ 0 → oddPart m % 2 = 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m ≠ 0 ∧ m % 2 = 0
    · rw [v2, oddPart, dif_pos h, dif_pos h]
      obtain ⟨h1, h2⟩ := ih (m / 2) (by omega)
      refine ⟨?_, fun _ => h2 (by omega)⟩
      rw [pow_succ, mul_comm (2 ^ v2 (m / 2)) 2, mul_assoc, h1]
      omega
    · rw [v2, oddPart, dif_neg h, dif_neg h]
      refine ⟨by simp, fun hm => ?_⟩
      omega

/-- The odd-to-odd (Syracuse) map. -/
def syr (y : ℕ) : ℕ := oddPart (3 * y + 1)

theorem two_pow_mul_syr (y : ℕ) : 2 ^ v2 (3 * y + 1) * syr y = 3 * y + 1 :=
  (v2_spec _).1

theorem syr_odd (y : ℕ) : syr y % 2 = 1 := (v2_spec _).2 (by omega)

theorem one_le_v2 {y : ℕ} (hy : y % 2 = 1) : 1 ≤ v2 (3 * y + 1) := by
  by_contra h
  have h0 : v2 (3 * y + 1) = 0 := by omega
  have := two_pow_mul_syr y
  rw [h0, pow_zero, one_mul] at this
  have := syr_odd y
  omega

/-! ## One odd step of the shortcut map -/

theorem step_two_mul (m : ℕ) : shortcutStep (2 * m) = m := by
  simp [shortcutStep]

theorem iter_two_pow (z j : ℕ) : shortcutStep^[j] (2 ^ j * z) = z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ j) 2, mul_assoc, step_two_mul]
    exact ih z

theorem step_odd {y : ℕ} (hy : y % 2 = 1) :
    shortcutStep y = 2 ^ (v2 (3 * y + 1) - 1) * syr y := by
  have h1 := one_le_v2 hy
  have h2 := two_pow_mul_syr y
  have hy' : ¬ Even y := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact hy
  rw [shortcutStep, if_neg hy']
  obtain ⟨v, hv⟩ : ∃ v, v2 (3 * y + 1) = v + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  rw [hv, pow_succ, mul_comm (2 ^ v) 2, mul_assoc] at h2
  rw [hv, Nat.add_sub_cancel]
  omega

/-- From an odd `y`, the shortcut map reaches `syr y` after `v₂(3y+1)` steps. -/
theorem iter_mid {y : ℕ} (hy : y % 2 = 1) (a m : ℕ) (ha : a + 1 + m = v2 (3 * y + 1)) :
    shortcutStep^[a + 1] y = 2 ^ m * syr y := by
  rw [Function.iterate_succ_apply, step_odd hy, show v2 (3 * y + 1) - 1 = a + m by omega,
    pow_add, mul_assoc]
  exact iter_two_pow _ a

theorem iter_v2 {y : ℕ} (hy : y % 2 = 1) : shortcutStep^[v2 (3 * y + 1)] y = syr y := by
  have h1 := one_le_v2 hy
  have := iter_mid hy (v2 (3 * y + 1) - 1) 0 (by omega)
  rwa [show v2 (3 * y + 1) - 1 + 1 = v2 (3 * y + 1) by omega, pow_zero, one_mul] at this

theorem iter_even {y : ℕ} (hy : y % 2 = 1) {j : ℕ} (hj0 : 0 < j) (hj : j < v2 (3 * y + 1)) :
    shortcutStep^[j] y % 2 = 0 := by
  have := iter_mid hy (j - 1) (v2 (3 * y + 1) - j) (by omega)
  rw [show j - 1 + 1 = j by omega] at this
  rw [this, show v2 (3 * y + 1) - j = (v2 (3 * y + 1) - j - 1) + 1 by omega, pow_succ,
    mul_comm (2 ^ (v2 (3 * y + 1) - j - 1)) 2, mul_assoc]
  exact Nat.mul_mod_right _ _

theorem block_count {y : ℕ} (hy : y % 2 = 1) :
    ∑ j ∈ range (v2 (3 * y + 1)), shortcutStep^[j] y % 2 = 1 := by
  have h1 := one_le_v2 hy
  obtain ⟨v, hv⟩ : ∃ v, v2 (3 * y + 1) = v + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  rw [hv, sum_range_succ', Function.iterate_zero, id, hy]
  rw [sum_eq_zero fun j hj => iter_even hy (by omega) (by rw [hv]; simp at hj; omega)]

/-! ## The odd points of an orbit -/

/-- The `i`-th odd point of the orbit of an odd `n`. -/
def oddPt (n i : ℕ) : ℕ := syr^[i] n

/-- The exponent `e i`: `2^(gap n i) · oddPt n (i+1) = 3 · oddPt n i + 1`. -/
def gap (n i : ℕ) : ℕ := v2 (3 * oddPt n i + 1)

/-- The time of the `i`-th odd point (the path). -/
def path (n i : ℕ) : ℕ := ∑ j ∈ range i, gap n j

/-- The minimal shortcut period `S` of `n`. -/
noncomputable def period (n : ℕ) : ℕ := Function.minimalPeriod shortcutStep n

/-- The number `K` of odd steps in one period. -/
noncomputable def oddCount (n : ℕ) : ℕ := ∑ i ∈ range (period n), shortcutStep^[i] n % 2

/-- The template `⌊i S / K⌋`. -/
noncomputable def tmpl (n i : ℕ) : ℕ := i * period n / oddCount n

/-- The shift making the minimum level `0`: `max_{j<K} (path n j - ⌊jS/K⌋)`. -/
noncomputable def lift (n : ℕ) : ℕ := (range (oddCount n)).sup fun j => path n j - tmpl n j

/-- The **level function**: template minus path, shifted to minimum `0`. -/
noncomputable def level (n i : ℕ) : ℕ := lift n + tmpl n i - path n i

theorem oddPt_succ (n i : ℕ) : oddPt n (i + 1) = syr (oddPt n i) := by
  simp only [oddPt]; exact Function.iterate_succ_apply' _ _ _

theorem oddPt_odd {n : ℕ} (hn : n % 2 = 1) (i : ℕ) : oddPt n i % 2 = 1 := by
  cases i with
  | zero => simpa [oddPt] using hn
  | succ i => rw [oddPt_succ]; exact syr_odd _

theorem gap_pos {n : ℕ} (hn : n % 2 = 1) (i : ℕ) : 1 ≤ gap n i := one_le_v2 (oddPt_odd hn i)

theorem path_succ (n i : ℕ) : path n (i + 1) = path n i + gap n i := sum_range_succ _ _

theorem path_strictMono {n : ℕ} (hn : n % 2 = 1) : StrictMono (path n) :=
  strictMono_nat_of_lt_succ fun i => by rw [path_succ]; have := gap_pos hn i; omega

theorem le_path {n : ℕ} (hn : n % 2 = 1) (i : ℕ) : i ≤ path n i := by
  induction i with
  | zero => simp [path]
  | succ i ih => rw [path_succ]; have := gap_pos hn i; omega

/-- The shortcut orbit visits `oddPt n i` at time `path n i`, after `i` odd steps. -/
theorem orbit {n : ℕ} (hn : n % 2 = 1) (i : ℕ) :
    shortcutStep^[path n i] n = oddPt n i ∧
      ∑ t ∈ range (path n i), shortcutStep^[t] n % 2 = i := by
  induction i with
  | zero => simp [path, oddPt]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have hy := oddPt_odd hn i
    refine ⟨?_, ?_⟩
    · rw [path_succ, add_comm, Function.iterate_add_apply, h1, oddPt_succ]
      exact iter_v2 hy
    · rw [path_succ, sum_range_add, h2]
      have : ∀ t ∈ range (gap n i), shortcutStep^[path n i + t] n % 2 =
          shortcutStep^[t] (oddPt n i) % 2 := fun t _ => by
        rw [add_comm, Function.iterate_add_apply, h1]
      rw [sum_congr rfl this]
      exact congrArg (i + ·) (block_count hy)

/-- Every odd time of the orbit of an odd `n` is some `path n i`. -/
theorem odd_time {n : ℕ} (hn : n % 2 = 1) {t : ℕ} (ht : shortcutStep^[t] n % 2 = 1) :
    ∃ i, path n i = t := by
  have hex : ∃ i, t < path n (i + 1) := ⟨t, by have := le_path hn (t + 1); omega⟩
  let i := Nat.find hex
  have hi : t < path n (i + 1) := Nat.find_spec hex
  have hle : path n i ≤ t := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; simp [path]
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rw [show i - 1 + 1 = i by omega] at this
      omega
  refine ⟨i, ?_⟩
  by_contra hne
  rw [path_succ] at hi
  have hy := oddPt_odd hn i
  have hev := iter_even hy (j := t - path n i) (by omega) (by unfold gap at hi; omega)
  rw [← (orbit hn i).1, ← Function.iterate_add_apply, show t - path n i + path n i = t by omega]
    at hev
  omega

/-! ## The bridge -/

section bridge

variable {n : ℕ} (hn : n % 2 = 1) (hp : 0 < period n)
include hn hp

omit hn hp in
theorem period_fixed : shortcutStep^[period n] n = n :=
  Function.isPeriodicPt_minimalPeriod shortcutStep n

/-- One period of the shortcut orbit consists of `K = oddCount n` odd steps: `path n K = S`. -/
theorem path_oddCount : path n (oddCount n) = period n := by
  have hfix := (period_fixed (n := n))
  obtain ⟨i, hi⟩ := odd_time hn (t := period n) (by rw [hfix]; exact hn)
  have := (orbit hn i).2
  rw [hi] at this
  rw [oddCount, this, hi]

theorem oddCount_pos : 0 < oddCount n := by
  rcases Nat.eq_zero_or_pos (oddCount n) with h | h
  · have := path_oddCount hn hp; rw [h] at this; simp [path] at this; omega
  · exact h

theorem oddPt_periodic : ∀ i, oddPt n (i + oddCount n) = oddPt n i := by
  intro i
  have hK : oddPt n (oddCount n) = n := by
    rw [← (orbit hn _).1, path_oddCount hn hp, (period_fixed (n := n))]
  simp only [oddPt] at hK ⊢
  rw [Function.iterate_add_apply, hK]

theorem path_periodic (i : ℕ) : path n (i + oddCount n) = path n i + period n := by
  rw [path, add_comm, sum_range_add, ← path, path_oddCount hn hp, add_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  show v2 (3 * oddPt n (oddCount n + j) + 1) = v2 (3 * oddPt n j + 1)
  rw [add_comm (oddCount n) j, oddPt_periodic hn hp]

theorem tmpl_periodic (i : ℕ) : tmpl n (i + oddCount n) = tmpl n i + period n := by
  have hK := oddCount_pos hn hp
  rw [tmpl, tmpl, add_mul, show oddCount n * period n = period n * oddCount n by ring,
    Nat.add_mul_div_right _ _ hK]

theorem dev_le (i : ℕ) : path n i - tmpl n i ≤ lift n := by
  have hK := oddCount_pos hn hp
  have hper : Function.Periodic (fun i => path n i - tmpl n i) (oddCount n) := fun i => by
    simp only; rw [path_periodic hn hp, tmpl_periodic hn hp]; omega
  have : path n (i % oddCount n) - tmpl n (i % oddCount n) = path n i - tmpl n i :=
    hper.map_mod_nat i
  rw [← this]
  exact le_sup (f := fun j => path n j - tmpl n j) (mem_range.mpr (Nat.mod_lt _ hK))

/-- **Bridge.** For an odd point `n` of a shortcut cycle, the odd points `oddPt n`, exponents
`gap n` and levels `level n` are cycle data in the `LevelPeakBound` convention with
`K = oddCount n` odd steps and `S = period n` halvings. -/
theorem cycle_data :
    (∀ i, oddPt n (i + oddCount n) = oddPt n i) ∧ (∀ i, oddPt n i % 2 = 1) ∧
    (∀ i j, oddPt n i = oddPt n j → i % oddCount n = j % oddCount n) ∧
    (∀ i, 2 ^ (gap n i) * oddPt n (i + 1) = 3 * oddPt n i + 1) ∧
    (∀ i, level n (i + oddCount n) = level n i) ∧
    (∀ i, gap n i + level n (i + 1) =
      ((i + 1) * period n / oddCount n - i * period n / oddCount n) + level n i) := by
  have hK := oddCount_pos hn hp
  refine ⟨oddPt_periodic hn hp, oddPt_odd hn, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hper : Function.Periodic (oddPt n) (oddCount n) := oddPt_periodic hn hp
    rw [← hper.map_mod_nat i, ← hper.map_mod_nat j] at hij
    have hmono := path_strictMono hn
    have hKp := path_oddCount hn hp
    have ha : path n (i % oddCount n) < period n := hKp ▸ hmono (Nat.mod_lt _ hK)
    have hb : path n (j % oddCount n) < period n := hKp ▸ hmono (Nat.mod_lt _ hK)
    have := Function.iterate_injOn_Iio_minimalPeriod (f := shortcutStep) (x := n) ha hb
      (by simp only; rw [(orbit hn _).1, (orbit hn _).1]; exact hij)
    exact hmono.injective this
  · intro i
    rw [oddPt_succ]; exact two_pow_mul_syr _
  · intro i
    rw [level, level, path_periodic hn hp, tmpl_periodic hn hp]; omega
  · intro i
    have h1 := dev_le hn hp i
    have h2 := dev_le hn hp (i + 1)
    have h3 := path_succ n i
    have h4 : tmpl n i ≤ tmpl n (i + 1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
    simp only [level, tmpl] at h1 h2 h4 ⊢
    omega

end bridge

/-- `10946 ≤ K` for an odd point of a positive shortcut cycle avoiding `1`, together with the
cycle data of `cycle_data` (positive period). -/
theorem period_pos_of_cycle {k n : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n) :
    0 < period n := Function.IsPeriodicPt.minimalPeriod_pos hk hc

theorem oddCount_ge {k n : ℕ} (hk : 0 < k) (hn : n % 2 = 1) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : 10946 ≤ oddCount n := by
  have hp := period_pos_of_cycle hk hc
  have hle : period n ≤ k := Function.IsPeriodicPt.minimalPeriod_le hk hc
  exact CycleOddStepsTenMillion.odd_steps_ge hp (by omega) ((period_fixed (n := n)))
    fun a ha => h1 a (by omega)

/-! ## Row `(L, r) = (3, 60)` -/

/-- **Theorem F, row `(L, r) = (3, 60)`.** A `K`-periodic `3x+1` cycle of odd states with three
levels `h < 3` changing at times at least `60` apart, cyclically, has `K < 10946`. -/
theorem no_spaced_cycle_3_60 {K S : ℕ} (hK : 10946 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < 3)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hsp : Spaced h 60) : False := by
  have hK1 : 1 ≤ K := by omega
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  have hb : ∀ n < 60 + 1, 1 ≤ n → (3 + (n - 1) * (3 * (3 - 1))) * 1000 ^ n ≤ 37 * 1061 ^ n := by
    decide +kernel
  have hg : 1000 * 1061 ^ (60 - 1) + (3 - 1) * 1000 ^ 60 ≤ 1061 ^ 60 := by norm_num
  have seg := fun {l : ℕ} (hl : ∀ i, x i < 3 ^ l) =>
    seg_row (by norm_num) hb hg hK1 hinj hstep hh he hsp hl
  rcases lt_or_ge K 64497107 with hA | hA
  · -- `10946 ≤ K < 6.4·10^7`: `85137581/53715833 < log₂ 3 < 17087915/10781274`
    have hΛ := farey_measure (p := 17087915) (q := 10781274) (p' := 85137581) (q' := 53715833)
      (P := 272500658) (Q := 171928773) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 34) (B := 64497107) hK1 hx hodd hstep hh hhp he
      (by norm_num) hΛ hA.le (by norm_num))
    have hc : (34 + 1) * 37 * 1061 ^ (34 + 1) < 10946 * 1000 ^ (34 + 1) := by norm_num
    have := Nat.mul_le_mul_right (1000 ^ (34 + 1)) hK
    omega
  rcases lt_or_ge K 7797285910967231555816016771572875912 with hB | hB
  · -- `6.4·10^7 ≤ K < 7.8·10^36`
    have hΛ := farey_measure (p := 1522076097743333607781100045449522888)
      (q := 960323097266207036440783078900790949)
      (p' := 10836329678541128070260110436700978507)
      (q' := 6836962813701024519375233692672084963)
      (P := 12358405776284461678041210482150501395)
      (Q := 7797285910967231555816016771572875912) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 156) (B := 7797285910967231555816016771572875912)
      hK1 hx hodd hstep hh hhp he (by norm_num) hΛ hB.le (by norm_num))
    have hc : (156 + 1) * 37 * 1061 ^ (156 + 1) < 64497107 * 1000 ^ (156 + 1) := by norm_num
    have := Nat.mul_le_mul_right (1000 ^ (156 + 1)) hA
    omega
  rcases lt_or_ge K 51700032084971999781389768164307758537 with hC | hC
  · -- `7.8·10^36 ≤ K < 5.2·10^37`
    have hΛ := farey_measure (p := 58747876685935641174643852319853461199)
      (q := 37065783360303743706198517700062797662)
      (p' := 23194735454825589748301320918851479902)
      (q' := 14634248724668256075191250464244960875)
      (P := 140690488826696872097589025558558402300)
      (Q := 88765815445275743487588285864370556199) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 160) (B := 51700032084971999781389768164307758537)
      hK1 hx hodd hstep hh hhp he (by norm_num) hΛ hC.le (by norm_num))
    have hc : (160 + 1) * 37 * 1061 ^ (160 + 1) <
        7797285910967231555816016771572875912 * 1000 ^ (160 + 1) := by norm_num
    have := Nat.mul_le_mul_right (1000 ^ (160 + 1)) hB
    omega
  · -- `K ≥ 5.2·10^37 > 3^79`: Erichou's measure `μ = 13.6`
    have hm1 : 3 ^ Nat.log 3 K ≤ K := Nat.pow_log_le_self 3 (by omega)
    have hm0 : 79 ≤ Nat.log 3 K := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hC)
    have := seg (erichou_peak (w := 2) hK1 (by norm_num) hx hodd hstep hh hhp he)
    have hc := tail_gen (A := 37) (gn := 1061) (gd := 1000) (w := 2) (m0 := 79) (by norm_num)
      (by decide +kernel) (by norm_num) (by norm_num) _ hm0
    have := Nat.mul_le_mul_right (1000 ^ (ltw 2 (Nat.log 3 K) + 1)) hm1
    omega

/-! ## Theorem F for positive shortcut cycles -/

/-- **No spaced two-level shortcut cycle.** If `n` is an odd point of a positive shortcut cycle
avoiding `1`, its level function is not both `< 2` and `Spaced 45`. -/
theorem no_spaced_shortcut_cycle_2_45 {k n : ℕ} (hk : 0 < k) (hn : n % 2 = 1)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1)
    (hh : ∀ i, level n i < 2) (hsp : Spaced (level n) 45) : False := by
  have hp := period_pos_of_cycle hk hc
  obtain ⟨hx, hodd, hinj, hstep, hhp, he⟩ := cycle_data hn hp
  exact no_spaced_cycle_2_45 (oddCount_ge hk hn hc h1) hx hodd hinj hstep hh hhp he hsp

/-- **No spaced three-level shortcut cycle**: level function `< 3` and `Spaced 60` is
impossible on a positive shortcut cycle avoiding `1`. -/
theorem no_spaced_shortcut_cycle_3_60 {k n : ℕ} (hk : 0 < k) (hn : n % 2 = 1)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1)
    (hh : ∀ i, level n i < 3) (hsp : Spaced (level n) 60) : False := by
  have hp := period_pos_of_cycle hk hc
  obtain ⟨hx, hodd, hinj, hstep, hhp, he⟩ := cycle_data hn hp
  exact no_spaced_cycle_3_60 (oddCount_ge hk hn hc h1) hx hodd hinj hstep hh hhp he hsp

/-- **No spaced four-level shortcut cycle**: level function `< 4` and `Spaced 70` is
impossible on a positive shortcut cycle avoiding `1`. -/
theorem no_spaced_shortcut_cycle_4_70 {k n : ℕ} (hk : 0 < k) (hn : n % 2 = 1)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1)
    (hh : ∀ i, level n i < 4) (hsp : Spaced (level n) 70) : False := by
  have hp := period_pos_of_cycle hk hc
  obtain ⟨hx, hodd, hinj, hstep, hhp, he⟩ := cycle_data hn hp
  exact no_spaced_cycle_4_70 (oddCount_ge hk hn hc h1) hx hodd hinj hstep hh hhp he hsp

end CollatzConjecture.SpacedShortcutCycles

#print axioms CollatzConjecture.SpacedShortcutCycles.no_spaced_shortcut_cycle_2_45
#print axioms CollatzConjecture.SpacedShortcutCycles.no_spaced_shortcut_cycle_3_60
#print axioms CollatzConjecture.SpacedShortcutCycles.no_spaced_shortcut_cycle_4_70
