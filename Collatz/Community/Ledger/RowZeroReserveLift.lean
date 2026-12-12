import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! # Reserve-gated CRT lift into the row-zero class `a_h`

Combinatorial input (A) of part lean-d419b5a4a42c (Principia note n-11ee9e9240).

Let `h ≥ 6`, `L ≥ h + 4`, `m = L - h - 4`, and let `u < 2^(h-4)` satisfy
`2^(h-4) ∣ 243 u + 153` (for example the least such `u`, the paper's `u_h`).
Put `r = log₂ 3`, `A = ⌈(L+3)/r⌉`, `z = r·A - (L-2)` and `H_h = (r-1) h + r - 2`.
Every Bool word `v` of length `m` whose prefix heights `r·#ones(v[0,j)) - j` are all
`≥ z - H_h` (`0 ≤ j ≤ m`) gives a parent `B ∈ [2^L, 2^(L+1))` with
`B % 2^h = (10 + 16 u) % 2^h` and `TriplingMersenneSupport.S B`, and distinct words give
distinct parents (`reserve_lift_card`).

Construction: the source is `n = 4B - 1 = 39 + 64u + 2^(h+2) Q`. Its first `h+2` parity
bits are forced (`111011` then `h-4` odd steps, with `h+1` odd steps in all); the next `m`
bits are the word `v` (dyadic parity realization, `realize`); a top factor
`16 ≤ t < 25` fixes `B ≡ 1 mod 9`, so `n ≡ 39 mod 576`. The height condition makes every
slope `3^(#odd)` at least `2^i` up to the binary horizon `L+3`, so the source is live and
`sparse_of_row_zero` gives `S B`. The ones-count condition of the part is kept in the
counted set but is not needed for the injection. -/

namespace CollatzConjecture.RowZeroReserveLift

open Function Finset TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! ## Odd counts -/

/-- Shorthand for the number of odd inputs in the first `k` shortcut steps. -/
local notation "oc" => shortcutOddCount

theorem oc_add (a b n : ℕ) : oc (a + b) n = oc a n + oc b (shortcutStep^[a] n) := by
  have e := shortcutSlope_add a b n
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow,
    ← pow_add] at e
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) e

theorem oc_modEq {i n N : ℕ} (hn : n ≡ N [MOD 2 ^ i]) : oc i n = oc i N := by
  have e := slope_eq_of_modEq hn
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at e
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) e

theorem oc_one (n : ℕ) : oc 1 n = if Even n then 0 else 1 := by
  simp [shortcutOddCount]

theorem oc_allOdd {f n : ℕ} (h : AllOddShortcutPrefix f n) : oc f n = f := by
  induction f with
  | zero => simp [shortcutOddCount]
  | succ f ih =>
    rw [oc_add f 1, ih (fun j hj => h j (by omega)), oc_one, if_neg (h f (by omega))]

theorem oc_mono (a b n : ℕ) : oc a n ≤ oc (a + b) n := by
  rw [oc_add]; omega

theorem oc_flip {w d : ℕ} (hd : Odd d) : oc 1 (w + d) + oc 1 w = 1 := by
  rw [oc_one, oc_one]
  rcases Nat.even_or_odd w with hw | hw
  · have : ¬ Even (w + d) := by
      rw [Nat.not_even_iff_odd]; exact hw.add_odd hd
    simp [hw, this]
  · have : Even (w + d) := hw.add_odd hd
    have hw' : ¬ Even w := Nat.not_even_iff_odd.mpr hw
    simp [hw', this]

/-! ## Realizing a prescribed parity word -/

/-- Number of `true` letters among the first `j` letters of an infinite word. -/
def cnt (b : ℕ → Bool) (j : ℕ) : ℕ := ∑ i ∈ range j, if b i = true then 1 else 0

theorem cnt_succ (b : ℕ → Bool) (j : ℕ) :
    cnt b (j + 1) = cnt b j + if b j = true then 1 else 0 := by
  unfold cnt; rw [sum_range_succ]

/-- On an affine progression with odd coefficient, every parity word of length `m` is the
parity word of some member with parameter below `2^m`. -/
theorem realize (b : ℕ → Bool) (a c : ℕ) (hc : Odd c) :
    ∀ m, ∃ s < 2 ^ m, ∀ j ≤ m, oc j (a + c * s) = cnt b j := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp, fun j hj => by
      have : j = 0 := by omega
      subst this; simp [shortcutOddCount, cnt]⟩
  | succ m ih =>
    obtain ⟨s, hs, hj⟩ := ih
    set y := a + c * s with hy
    have hy' : a + c * (s + 2 ^ m) = y + 2 ^ m * c := by rw [hy]; ring
    have low : ∀ j ≤ m, oc j (a + c * (s + 2 ^ m)) = oc j y := by
      intro j hjm
      apply oc_modEq
      rw [hy']
      have e : 2 ^ m * c = 2 ^ j * (2 ^ (m - j) * c) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjm]
      rw [e]
      exact Nat.add_mul_mod_self_left _ _ _
    have top : oc 1 (shortcutStep^[m] (a + c * (s + 2 ^ m))) + oc 1 (shortcutStep^[m] y) = 1 := by
      rw [hy', shortcutIterate_add_pow]
      apply oc_flip
      rw [shortcutSlope_eq_three_pow]
      exact (Odd.pow (by decide : Odd 3)).mul hc
    by_cases hb : oc 1 (shortcutStep^[m] y) = if b m = true then 1 else 0
    · refine ⟨s, by rw [pow_succ]; omega, fun j hjm => ?_⟩
      rcases Nat.lt_or_ge j (m + 1) with hlt | hge
      · exact hj j (by omega)
      · have : j = m + 1 := by omega
        subst this
        rw [oc_add m 1, cnt_succ, hj m le_rfl, hb]
    · refine ⟨s + 2 ^ m, by rw [pow_succ]; omega, fun j hjm => ?_⟩
      rcases Nat.lt_or_ge j (m + 1) with hlt | hge
      · rw [low j (by omega)]; exact hj j (by omega)
      · have : j = m + 1 := by omega
        subst this
        rw [oc_add m 1, cnt_succ, low m le_rfl, hj m le_rfl]
        congr 1
        have h1 := oc_one (shortcutStep^[m] y)
        have h2 := oc_one (shortcutStep^[m] (a + c * (s + 2 ^ m)))
        split_ifs at hb ⊢ <;> split_ifs at h1 h2 <;> omega

/-! ## Words -/

/-- A finite word read as an infinite word (padded with `false`). -/
def ext {m : ℕ} (v : Fin m → Bool) (i : ℕ) : Bool := if hi : i < m then v ⟨i, hi⟩ else false

/-- Number of ones among the first `j` letters of a word. -/
def pre {m : ℕ} (v : Fin m → Bool) (j : ℕ) : ℕ := cnt (ext v) j

theorem eq_of_pre {m : ℕ} {v w : Fin m → Bool} (h : ∀ j ≤ m, pre v j = pre w j) : v = w := by
  funext i
  have e1 := h (i.val + 1) i.isLt
  have e0 := h i.val (le_of_lt i.isLt)
  simp only [pre, cnt_succ] at e1 e0
  rw [e0] at e1
  have e2 : (if ext v i.val = true then 1 else 0) = (if ext w i.val = true then 1 else 0) := by
    omega
  have ev : ext v i.val = v i := by simp [ext, i.isLt]
  have ew : ext w i.val = w i := by simp [ext, i.isLt]
  rw [ev, ew] at e2
  cases hv : v i <;> cases hw : w i <;> simp [hv, hw] at e2 ⊢

/-! ## Heights -/

/-- `r = log₂ 3`. -/
noncomputable def r : ℝ := Real.logb 2 3

/-- `A = ⌈(L+3)/log₂ 3⌉`. -/
noncomputable def A (L : ℕ) : ℕ := ⌈((L : ℝ) + 3) / r⌉₊

/-- Endpoint height `z = log₂3·A - (L-2)`. -/
noncomputable def z (L : ℕ) : ℝ := r * A L - ((L : ℝ) - 2)

/-- Height of the forced prefix `H_h = (log₂3 - 1) h + log₂3 - 2`. -/
noncomputable def H (h : ℕ) : ℝ := (r - 1) * h + r - 2

theorem r_pos : 0 < r := by unfold r; exact Real.logb_pos (by norm_num) (by norm_num)

theorem A_spec (L : ℕ) : (L : ℝ) + 3 ≤ r * A L := by
  have h1 : ((L : ℝ) + 3) / r ≤ A L := Nat.le_ceil _
  rw [div_le_iff₀ r_pos] at h1
  linarith [mul_comm r (A L : ℝ)]

theorem two_pow_le_three_pow {i K : ℕ} (hle : (i : ℝ) ≤ r * K) : 2 ^ i ≤ 3 ^ K := by
  have h2 : (2 : ℝ) ^ (i : ℝ) ≤ (2 : ℝ) ^ (r * K) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have e : (2 : ℝ) ^ (r * K) = 3 ^ K := by
    unfold r
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  rw [Real.rpow_natCast, e] at h2
  exact_mod_cast h2

/-- The word condition gives a reserve of at least five at every suffix clock. -/
theorem height_bound {h L p j : ℕ} (hv : z L - H h ≤ r * p - j) :
    ((h + 2 + j : ℕ) : ℝ) + 5 ≤ r * ((h + 1 + p : ℕ) : ℝ) := by
  have hA := A_spec L
  unfold z H at hv
  push_cast
  have e : r * ((h : ℝ) + 1 + p) = ((r - 1) * h + r - 2) + (h + 2) + r * p := by ring
  rw [e]
  linarith

/-! ## The forced prefix of row zero -/

theorem six_step : shortcutStep^[6] 39 = 152 ∧ shortcutSlope 6 39 = 243 := by decide

theorem small_prefix : ∀ i ≤ 6, 2 ^ i ≤ 3 ^ oc i 39 := by decide

theorem oc_six : oc 6 39 = 5 := by decide

theorem pow_gap (k : ℕ) : 2 ^ (k + 6) ≤ 3 ^ (k + 5) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc 2 ^ (k + 1 + 6) = 2 * 2 ^ (k + 6) := by ring
      _ ≤ 3 * 3 ^ (k + 5) := by omega
      _ = 3 ^ (k + 1 + 5) := by ring

theorem prefix_facts {h u : ℕ} (hh : 6 ≤ h) (hu : 2 ^ (h - 4) ∣ 243 * u + 153) :
    oc (h + 2) (39 + 64 * u) = h + 1 ∧ ∀ i ≤ h + 2, 2 ^ i ≤ 3 ^ oc i (39 + 64 * u) := by
  have e64 : (64 : ℕ) = 2 ^ 6 := by norm_num
  have t6 : shortcutStep^[6] (39 + 64 * u) = 152 + 243 * u := by
    rw [e64, shortcutIterate_add_pow, six_step.1, six_step.2]
  have lowmod : ∀ i ≤ 6, oc i (39 + 64 * u) = oc i 39 := by
    intro i hi
    apply oc_modEq
    have : 64 * u = 2 ^ i * (2 ^ (6 - i) * u) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]; norm_num
    rw [this]
    exact Nat.add_mul_mod_self_left _ _ _
  have run : ∀ k ≤ h - 4, oc (6 + k) (39 + 64 * u) = 5 + k := by
    intro k hk
    rw [oc_add, lowmod 6 le_rfl, oc_six, t6]
    congr 1
    apply oc_allOdd
    apply allOddShortcutPrefix_of_dvd_add_one
    exact (pow_dvd_pow 2 hk).trans (by rw [show 152 + 243 * u + 1 = 243 * u + 153 by ring]; exact hu)
  refine ⟨?_, ?_⟩
  · have := run (h - 4) le_rfl
    rw [show 6 + (h - 4) = h + 2 by omega] at this
    rw [this]; omega
  · intro i hi
    by_cases hi6 : i ≤ 6
    · rw [lowmod i hi6]; exact small_prefix i hi6
    · have := run (i - 6) (by omega)
      rw [show 6 + (i - 6) = i by omega] at this
      rw [this]
      have g := pow_gap (i - 6)
      rw [show i - 6 + 6 = i by omega, show i - 6 + 5 = 5 + (i - 6) by omega] at g
      exact g

/-! ## The mod-9 choice of the top factor -/

theorem mod9_table : ∀ y < 9, Nat.Coprime y 9 → ∀ c < 9, ∃ e < 9, (c + y * (16 + e)) % 9 = 1 := by
  decide

theorem mod9_choice (R Y : ℕ) (hY : Nat.Coprime Y 9) : ∃ e < 9, (R + Y * (16 + e)) % 9 = 1 := by
  have hy : Nat.Coprime (Y % 9) 9 := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hY
  obtain ⟨e, he, hm⟩ := mod9_table (Y % 9) (Nat.mod_lt _ (by norm_num)) hy (R % 9)
    (Nat.mod_lt _ (by norm_num))
  refine ⟨e, he, ?_⟩
  have md : R + Y * (16 + e) ≡ R % 9 + Y % 9 * (16 + e) [MOD 9] :=
    (Nat.mod_modEq R 9).symm.add ((Nat.mod_modEq Y 9).symm.mul_right _)
  unfold Nat.ModEq at md
  rw [md, hm]

/-! ## The lift -/

/-- Every word with the reserve condition gives a sparse parent in the class, whose source
records the word in its odd counts after the forced prefix. -/
theorem exists_parent {h L u m : ℕ} (hh : 6 ≤ h) (hm : L = h + m + 4)
    (hu : 2 ^ (h - 4) ∣ 243 * u + 153) (hu' : u < 2 ^ (h - 4)) (v : Fin m → Bool)
    (hv : ∀ j ≤ m, z L - H h ≤ r * pre v j - j) :
    ∃ B, (2 ^ L ≤ B ∧ B < 2 ^ (L + 1)) ∧ B % 2 ^ h = (10 + 16 * u) % 2 ^ h ∧ S B ∧
      ∀ j ≤ m, oc j (shortcutStep^[h + 2] (4 * B - 1)) = pre v j := by
  obtain ⟨pre_top, pre_all⟩ := prefix_facts hh hu
  set q := 2 ^ (h - 4) with hq
  set M := 2 ^ m with hM
  set n0 := 39 + 64 * u with hn0
  set a := shortcutStep^[h + 2] n0 with ha
  set σ := shortcutSlope (h + 2) n0 with hσ
  have σodd : Odd σ := by rw [hσ, shortcutSlope_eq_three_pow]; exact Odd.pow (by decide)
  obtain ⟨s, hs, hsw⟩ := realize (ext v) a σ σodd m
  -- powers
  have p_h : 2 ^ h = 16 * q := by
    rw [hq, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1 <;> omega
  have p_h2 : 2 ^ (h + 2) = 64 * q := by
    rw [hq, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1 <;> omega
  have p_L : 2 ^ L = 2 ^ h * M * 16 := by
    rw [hM, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]; congr 1 <;> omega
  have p_L1 : 2 ^ (L + 1) = 2 ^ h * M * 32 := by
    rw [hM, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add]; congr 1 <;> omega
  have p_L3 : 2 ^ (L + 3) = 2 ^ h * M * 128 := by
    rw [hM, show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_add, ← pow_add]; congr 1 <;> omega
  have qpos : 0 < q := by positivity
  have hcop : Nat.Coprime (2 ^ h * M) 9 := by
    rw [hM, ← pow_add]; exact Nat.Coprime.pow_left _ (by decide)
  obtain ⟨e, he, he9⟩ := mod9_choice (10 + 16 * u + 2 ^ h * s) (2 ^ h * M) hcop
  set t := 16 + e with ht
  set Q := s + M * t with hQ
  set B := 10 + 16 * u + 2 ^ h * Q with hB
  have B9 : B % 9 = 1 := by
    rw [hB, hQ, show 10 + 16 * u + 2 ^ h * (s + M * t) = 10 + 16 * u + 2 ^ h * s + 2 ^ h * M * t
      by ring]
    exact he9
  -- linear bookkeeping
  obtain ⟨W, hW⟩ : ∃ W, W = q * Q := ⟨_, rfl⟩
  have BW : B = 10 + 16 * u + 16 * W := by rw [hB, p_h, hW]; ring
  have n_eq : 4 * B - 1 = n0 + 2 ^ (h + 2) * Q := by
    rw [p_h2, BW, hn0, show 64 * q * Q = 64 * W by rw [hW]; ring]; omega
  have B144 : B % 144 = 10 := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ h * s := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ h * M := ⟨_, rfl⟩
  obtain ⟨Ye, hYe⟩ : ∃ Ye, Ye = Y * e := ⟨_, rfl⟩
  have BXY : B = 10 + 16 * u + X + 16 * Y + Ye := by
    rw [hB, hQ, ht, hX, hYe, hY]; ring
  have XY : X + 2 ^ h ≤ Y := by
    rw [hX, hY, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hs
  have Yeb : Ye ≤ 8 * Y := by rw [hYe, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have uq : 10 + 16 * u < 2 ^ h := by rw [p_h]; omega
  have Blo : 2 ^ L ≤ B := by rw [p_L, ← hY]; omega
  have Bhi : B < 2 ^ (L + 1) := by rw [p_L1, ← hY]; omega
  -- the source and its tail
  set n := 4 * B - 1 with hn
  have x_eq : shortcutStep^[h + 2] n = a + σ * Q := by
    rw [n_eq, shortcutIterate_add_pow]
  have x_mod : ∀ j ≤ m, oc j (shortcutStep^[h + 2] n) = pre v j := by
    intro j hj
    rw [x_eq]
    unfold pre
    rw [← hsw j hj]
    apply oc_modEq
    have : a + σ * Q = (a + σ * s) + 2 ^ j * (2 ^ (m - j) * (σ * t)) := by
      rw [hQ, ← mul_assoc (2 ^ j), ← pow_add, Nat.add_sub_cancel' hj, ← hM]; ring
    rw [this]
    exact Nat.add_mul_mod_self_left _ _ _
  have n_low : ∀ i ≤ h + 2, oc i n = oc i n0 := by
    intro i hi
    apply oc_modEq
    rw [n_eq]
    have : 2 ^ (h + 2) * Q = 2 ^ i * (2 ^ (h + 2 - i) * Q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
    rw [this]
    exact Nat.add_mul_mod_self_left _ _ _
  have n_mid : ∀ j ≤ m, oc (h + 2 + j) n = h + 1 + pre v j := by
    intro j hj
    rw [oc_add, n_low (h + 2) le_rfl, pre_top, x_mod j hj]
  have stays : ∀ i ≤ L + 3, 2 ^ i ≤ shortcutSlope i n := by
    intro i hi
    rw [shortcutSlope_eq_three_pow]
    by_cases h1 : i ≤ h + 2
    · rw [n_low i h1]; exact pre_all i h1
    · by_cases h2 : i ≤ h + 2 + m
      · have hj : i - (h + 2) ≤ m := by omega
        have e := n_mid (i - (h + 2)) hj
        rw [show h + 2 + (i - (h + 2)) = i by omega] at e
        rw [e]
        apply two_pow_le_three_pow
        have hb := height_bound (hv (i - (h + 2)) hj)
        rw [show h + 2 + (i - (h + 2)) = i by omega] at hb
        linarith
      · have e := n_mid m le_rfl
        have mono := oc_mono (h + 2 + m) (i - (h + 2 + m)) n
        rw [show h + 2 + m + (i - (h + 2 + m)) = i by omega, e] at mono
        refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) mono)
        apply two_pow_le_three_pow
        have hb := height_bound (hv m le_rfl)
        have : (i : ℝ) ≤ ((h + 2 + m : ℕ) : ℝ) + 5 := by
          have : i ≤ h + 2 + m + 5 := by omega
          exact_mod_cast this
        linarith
  have npos : 0 < n := by rw [n_eq, hn0]; omega
  have nsize : Nat.size n ≤ L + 3 := by
    apply Nat.size_le.mpr
    rw [p_L3, ← hY, hn]
    rw [p_L1, ← hY] at Bhi
    omega
  have live : drops n (Nat.size n) n = false := by
    apply (drops_false_iff_stays _ _ _ npos).mpr
    intro i hi
    exact prefix_no_drop (Nat.ModEq.refl n) (stays i (hi.trans nsize))
  refine ⟨B, ⟨Blo, Bhi⟩, ?_, ?_, x_mod⟩
  · rw [hB]; exact Nat.add_mul_mod_self_left _ _ _
  · apply sparse_of_row_zero B B144 (by
      have : 2 ^ 10 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega) live

open Classical in
/-- **Reserve-gated CRT lift.** The words of length `m = L-h-4` with `A-(h+1)` ones whose
prefix heights stay at least `z - H_h` are at most as many as the sparse parents in
`[2^L, 2^(L+1))` of the class `(10+16u) mod 2^h`. -/
theorem reserve_lift_card {h L u : ℕ} (hh : 6 ≤ h) (hL : h + 4 ≤ L)
    (hu : 2 ^ (h - 4) ∣ 243 * u + 153) (hu' : u < 2 ^ (h - 4)) :
    (univ.filter (fun v : Fin (L - h - 4) → Bool => pre v (L - h - 4) = A L - (h + 1) ∧
        ∀ j ≤ L - h - 4, z L - H h ≤ r * pre v j - j)).card ≤
      ((Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun B => B % 2 ^ h = (10 + 16 * u) % 2 ^ h ∧ S B)).card := by
  have hmL : L = h + (L - h - 4) + 4 := by omega
  let good := fun v : Fin (L - h - 4) → Bool => ∀ j ≤ L - h - 4, z L - H h ≤ r * pre v j - j
  let f : (Fin (L - h - 4) → Bool) → ℕ := fun v =>
    if hv : good v then Classical.choose (exists_parent hh hmL hu hu' v hv) else 0
  have spec : ∀ v (hv : good v), f v = Classical.choose (exists_parent hh hmL hu hu' v hv) := by
    intro v hv; simp only [f, dif_pos hv]
  apply card_le_card_of_injOn f
  · intro v hv
    have hv' : good v := (mem_filter.mp hv).2.2
    obtain ⟨⟨lo, hi⟩, cls, sp, _⟩ := Classical.choose_spec (exists_parent hh hmL hu hu' v hv')
    have : f v ∈ (Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun B => B % 2 ^ h = (10 + 16 * u) % 2 ^ h ∧ S B) := by
      rw [mem_filter, mem_Ico, spec v hv']
      exact ⟨⟨lo, hi⟩, cls, sp⟩
    exact this
  · intro v hv w hw hvw
    have hv' : good v := (mem_filter.mp hv).2.2
    have hw' : good w := (mem_filter.mp hw).2.2
    have sv := (Classical.choose_spec (exists_parent hh hmL hu hu' v hv')).2.2.2
    have sw := (Classical.choose_spec (exists_parent hh hmL hu hu' w hw')).2.2.2
    rw [spec v hv', spec w hw'] at hvw
    apply eq_of_pre
    intro j hj
    rw [← sv j hj, ← sw j hj, hvw]

open Classical in
/-- The statement at the part's parameters `h ≥ 32`, `L ≥ h + 40`. -/
theorem reserve_lift_card_part {h L u : ℕ} (hh : 32 ≤ h) (hL : h + 40 ≤ L)
    (hu : 2 ^ (h - 4) ∣ 243 * u + 153) (hu' : u < 2 ^ (h - 4)) :
    (univ.filter (fun v : Fin (L - h - 4) → Bool => pre v (L - h - 4) = A L - (h + 1) ∧
        ∀ j ≤ L - h - 4, z L - H h ≤ r * pre v j - j)).card ≤
      ((Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun B => B % 2 ^ h = (10 + 16 * u) % 2 ^ h ∧ S B)).card :=
  reserve_lift_card (by omega) (by omega) hu hu'

#print axioms reserve_lift_card
#print axioms reserve_lift_card_part

end CollatzConjecture.RowZeroReserveLift
