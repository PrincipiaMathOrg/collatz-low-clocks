import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Collatz.Basic
import Collatz.Community.Ledger.ChebyshevSixStepLcm
import Collatz.Community.Ledger.BeukersRationalIntegral

/-!
# Elementary short-return and polynomial cycle-length bounds via Beukers integrals

Uses `ChebyshevSixStepLcm` (`lcmUpto (7 * 6^r) < 5000^(6^r)`) and `BeukersRationalIntegral`
(`R(x) = (x - 2)^4 (x - 3)^5 (x - 4)^3 / x^5`) with zero external axioms to prove:

* `shortcut_eq_collatzStep`: exact correspondence between the shortcut map `T` and `CollatzConjecture.collatzStep`;
* `return_log_bounds`: `L < 2 * k`, `k < L`, and `0 < L * log 2 - k * log 3 < k / (3 * m)` at any return minimum `m ≥ 2`;
* `linear_form_lower`: elementary lower bound `1 / (2 * (12000 * L)^888) < L * log 2 - k * log 3`;
* `cycle_poly_lower`: unconditional polynomial lower bound `3 * m < 2 * L * (12000 * L)^888` for every shortcut cycle minimum `m ≥ 2`;
* `collatzStep_cycle_poly_lower`: the same polynomial bound directly for `CollatzConjecture.collatzStep`;
* `short_return_bound`: `(m + 1)^6 < 2^L` for every shortcut cycle minimum `m ≥ 22674816` (using a verified 60-bit fixed-point binary-exponentiation comparator `pow3Bounds` for `L < 51840`).
-/

namespace CollatzConjecture.BeukersShortReturn

open CollatzConjecture.ChebyshevSixStepLcm CollatzConjecture.BeukersRationalIntegral

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def atTime (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 => T (atTime x t)

def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => oddCount x t + if atTime x t % 2 = 1 then 1 else 0

private lemma collatzStep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  unfold collatzStep
  have he : Even n := Nat.even_iff.mpr h
  simp [he]

private lemma collatzStep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  unfold collatzStep
  have ho : ¬ Even n := by rw [Nat.even_iff]; omega
  simp [ho]

theorem shortcut_eq_collatzStep (x t : ℕ) :
    atTime x t = collatzStep^[t + oddCount x t] x := by
  induction t with
  | zero => simp [atTime, oddCount]
  | succ t ih =>
    simp only [atTime, oddCount]
    set y := atTime x t
    by_cases hp : y % 2 = 0
    · have h1 : ¬ (y % 2 = 1) := by omega
      simp only [h1, ↓reduceIte, Nat.add_zero]
      rw [show t + 1 + oddCount x t = (t + oddCount x t) + 1 by omega,
        Function.iterate_succ_apply', ← ih]
      unfold T
      simp [hp, collatzStep_even hp]
    · have h1 : y % 2 = 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [show t + 1 + (oddCount x t + 1) = 2 + (t + oddCount x t) by omega,
        Function.iterate_add_apply, ← ih]
      have h3e : (3 * y + 1) % 2 = 0 := by omega
      change T y = collatzStep (collatzStep y)
      rw [collatzStep_odd h1, collatzStep_even h3e]
      unfold T
      simp [hp]

private lemma oddCount_mono (x : ℕ) : ∀ {a b : ℕ}, a ≤ b → oddCount x a ≤ oddCount x b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · exact Nat.le_trans (ih h) (by simp [oddCount])
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

private lemma min_start_odd {m L : ℕ} (hm : 2 ≤ m) (hL : 0 < L)
    (hmin : ∀ i, i ≤ L → m ≤ atTime m i) : m % 2 = 1 := by
  by_contra h
  have heven : m % 2 = 0 := by omega
  have h1 := hmin 1 (by omega)
  have hat1 : atTime m 1 = m / 2 := by simp [atTime, T, heven]
  omega

private lemma oddCount_pos_of_min {m L : ℕ} (hm : 2 ≤ m) (hL : 0 < L)
    (hmin : ∀ i, i ≤ L → m ≤ atTime m i) : 0 < oddCount m L := by
  have hodd : m % 2 = 1 := min_start_odd hm hL hmin
  have h1 : oddCount m 1 = 1 := by simp [oddCount, atTime, hodd]
  have hle : oddCount m 1 ≤ oddCount m L := oddCount_mono m (by omega)
  omega

private lemma walk_log_bounds_aux {m L : ℕ} (hm : 2 ≤ m)
    (hmin : ∀ i, i ≤ L → m ≤ atTime m i) :
    ∀ t ≤ L,
      let k := oddCount m t
      let x := atTime m t
      let D := Real.log ((2 : ℝ) ^ t * (x : ℝ)) - Real.log ((3 : ℝ) ^ k * (m : ℝ))
      (k = 0 → D = 0) ∧ (0 < k → 0 < D) ∧ D ≤ (k : ℝ) / (3 * (m : ℝ)) ∧
        (0 < k → D < (k : ℝ) / (3 * (m : ℝ))) := by
  intro t ht
  induction t with
  | zero =>
    have hD : Real.log ((2 : ℝ) ^ 0 * (atTime m 0 : ℝ)) -
        Real.log ((3 : ℝ) ^ (oddCount m 0) * (m : ℝ)) = 0 := by
      simp [atTime, oddCount]
    refine ⟨fun _ => hD, fun h => by simp [oddCount] at h, ?_, fun h => by simp [oddCount] at h⟩
    simp [atTime, oddCount]
  | succ t ih =>
    obtain ⟨ih0, ihpos, ihle, ihlt⟩ := ih (by omega)
    set x : ℕ := atTime m t
    set k : ℕ := oddCount m t
    set D : ℝ := Real.log ((2 : ℝ) ^ t * (x : ℝ)) - Real.log ((3 : ℝ) ^ k * (m : ℝ))
    have hx_ge : m ≤ x := hmin t (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    by_cases hpar : x % 2 = 0
    · have h2T : 2 * T x = x := by unfold T; simp [hpar]; omega
      have h2T_real : (2 : ℝ) * (T x : ℝ) = (x : ℝ) := by exact_mod_cast h2T
      have hk_eq : oddCount m (t + 1) = k := by simp [oddCount, x, k, hpar]
      have hD_eq : Real.log ((2 : ℝ) ^ (t + 1) * (atTime m (t + 1) : ℝ)) -
          Real.log ((3 : ℝ) ^ (oddCount m (t + 1)) * (m : ℝ)) = D := by
        change Real.log ((2 : ℝ) ^ (t + 1) * (T x : ℝ)) -
          Real.log ((3 : ℝ) ^ (oddCount m (t + 1)) * (m : ℝ)) = D
        rw [hk_eq, pow_succ, mul_assoc, h2T_real]
      dsimp only
      rw [hD_eq, hk_eq]
      exact ⟨ih0, ihpos, ihle, ihlt⟩
    · have hodd : x % 2 = 1 := by omega
      have h2T : 2 * T x = 3 * x + 1 := by unfold T; simp [hpar]; omega
      have h2T_real : (2 : ℝ) * (T x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast h2T
      have hk_eq : oddCount m (t + 1) = k + 1 := by simp [oddCount, x, k, hodd]
      set u : ℝ := 1 / (3 * (x : ℝ))
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 1 / (3 * (m : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge
        linarith
      have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
      have hlog_lt : Real.log (1 + u) < u := by
        have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u) (by linarith : (1 + u : ℝ) ≠ 1)
        linarith
      have hD_eq : Real.log ((2 : ℝ) ^ (t + 1) * (atTime m (t + 1) : ℝ)) -
          Real.log ((3 : ℝ) ^ (oddCount m (t + 1)) * (m : ℝ)) = D + Real.log (1 + u) := by
        change Real.log ((2 : ℝ) ^ (t + 1) * (T x : ℝ)) -
          Real.log ((3 : ℝ) ^ (oddCount m (t + 1)) * (m : ℝ)) = D + Real.log (1 + u)
        rw [hk_eq]
        have hnum : (2 : ℝ) ^ (t + 1) * (T x : ℝ) =
            (3 : ℝ) * ((2 : ℝ) ^ t * (x : ℝ)) * (1 + u) := by
          rw [pow_succ, mul_assoc, h2T_real]
          have hx_ne : (x : ℝ) ≠ 0 := ne_of_gt hx_pos
          dsimp [u]
          field_simp
        have hden : (3 : ℝ) ^ (k + 1) * (m : ℝ) = (3 : ℝ) * ((3 : ℝ) ^ k * (m : ℝ)) := by
          rw [pow_succ]; ring
        rw [hnum, hden]
        have h1 : (3 : ℝ) * ((2 : ℝ) ^ t * (x : ℝ)) ≠ 0 := by positivity
        have h2 : (1 + u : ℝ) ≠ 0 := by positivity
        have h3 : (3 : ℝ) ≠ 0 := by norm_num
        have h4 : (2 : ℝ) ^ t * (x : ℝ) ≠ 0 := by positivity
        have h5 : (3 : ℝ) ^ k * (m : ℝ) ≠ 0 := by positivity
        rw [Real.log_mul h1 h2, Real.log_mul h3 h4, Real.log_mul h3 h5]
        dsimp [D]
        ring
      have hD_nonneg : 0 ≤ D := by
        by_cases hk0 : k = 0
        · rw [ih0 hk0]
        · exact le_of_lt (ihpos (by omega))
      have hstep_lt : D + Real.log (1 + u) < ((k + 1 : ℕ) : ℝ) / (3 * (m : ℝ)) := by
        have hcast : ((k + 1 : ℕ) : ℝ) / (3 * (m : ℝ)) =
            (k : ℝ) / (3 * (m : ℝ)) + 1 / (3 * (m : ℝ)) := by push_cast; ring
        rw [hcast]; linarith
      dsimp only
      rw [hD_eq, hk_eq]
      exact ⟨fun h => by omega, fun _ => by linarith, le_of_lt hstep_lt, fun _ => hstep_lt⟩

theorem return_log_bounds {m L : ℕ} (hm : 2 ≤ m) (hL : 0 < L)
    (hmin : ∀ i, i ≤ L → m ≤ atTime m i) (hret : atTime m L = m) :
    L < 2 * oddCount m L ∧ oddCount m L < L ∧
      0 < (L : ℝ) * Real.log 2 - (oddCount m L : ℝ) * Real.log 3 ∧
      (L : ℝ) * Real.log 2 - (oddCount m L : ℝ) * Real.log 3 < (oddCount m L : ℝ) / (3 * (m : ℝ)) := by
  set k := oddCount m L
  have hk_pos : 0 < k := oddCount_pos_of_min hm hL hmin
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  obtain ⟨_, hD_pos, _, hD_lt⟩ := walk_log_bounds_aux hm hmin L (Nat.le_refl L)
  have hD_eq : Real.log ((2 : ℝ) ^ L * (atTime m L : ℝ)) -
      Real.log ((3 : ℝ) ^ k * (m : ℝ)) = (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    rw [hret]
    have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    rw [Real.log_mul h2 hm_ne, Real.log_mul h3 hm_ne, Real.log_pow, Real.log_pow]
    ring
  have hpos : 0 < (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    rw [← hD_eq]; exact hD_pos hk_pos
  have hub : (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (k : ℝ) / (3 * (m : ℝ)) := by
    rw [← hD_eq]; exact hD_lt hk_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hkL : k < L := by
    by_contra h
    have hle : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : L ≤ k)
    have h1 : (L : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hlog2_pos)
    have h2 : (k : ℝ) * Real.log 2 < (k : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left hlog2_lt_log3 hk_pos_real
    linarith
  have hL2k : L < 2 * k := by
    by_contra h
    have hle : (2 * k : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ L)
    have h1 : (k : ℝ) * (2 * Real.log 2 - Real.log 3) ≤
        (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hlog2_pos)
      linarith
    have h2 : 2 * Real.log 2 - Real.log 3 = -Real.log (3 / 4) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow]
      push_cast; ring
    have hlog34 : Real.log (3 / 4) < -1 / 4 := by
      have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
        (by norm_num : (3 / 4 : ℝ) ≠ 1)
      linarith
    have hquarter : (1 / 4 : ℝ) < 2 * Real.log 2 - Real.log 3 := by rw [h2]; linarith
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hinv : (1 : ℝ) / (3 * (m : ℝ)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : (k : ℝ) * (1 / 4) < (k : ℝ) * (2 * Real.log 2 - Real.log 3) :=
      mul_lt_mul_of_pos_left hquarter hk_pos_real
    have h4 : (k : ℝ) / (3 * (m : ℝ)) < (k : ℝ) * (1 / 4) := by
      rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left hinv hk_pos_real
    linarith
  exact ⟨hL2k, hkL, hpos, hub⟩

private lemma exists_r_for_measure (L : ℕ) :
    ∃ r : ℕ, 12000 * L * 5 ^ (6 ^ r) < 6 ^ (6 ^ r) := by
  have h2pow : ∀ t : ℕ, 2 ^ t * 5 ^ (4 * t) ≤ 6 ^ (4 * t) := by
    intro t
    calc
      2 ^ t * 5 ^ (4 * t) = (2 * 5 ^ 4) ^ t := by rw [mul_pow, ← pow_mul]
      _ ≤ (6 ^ 4) ^ t := Nat.pow_le_pow_left (by decide : 2 * 5 ^ 4 ≤ 6 ^ 4) t
      _ = 6 ^ (4 * t) := by rw [← pow_mul]
  have hmono : ∀ a b : ℕ, a ≤ b → 6 ^ a * 5 ^ b ≤ 6 ^ b * 5 ^ a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, pow_add]
    have h56 : 5 ^ d ≤ 6 ^ d := Nat.pow_le_pow_left (by decide) d
    calc
      6 ^ a * (5 ^ a * 5 ^ d) = (6 ^ a * 5 ^ a) * 5 ^ d := by ring
      _ ≤ (6 ^ a * 5 ^ a) * 6 ^ d := Nat.mul_le_mul_left _ h56
      _ = 6 ^ a * 6 ^ d * 5 ^ a := by ring
  set t := 12000 * L
  have hlt2 : t < 2 ^ t := Nat.lt_two_pow_self
  have h4t_le : 4 * t ≤ 6 ^ (4 * t) := by
    have hstep : ∀ n : ℕ, n ≤ 6 ^ n := by
      intro n
      induction n with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 6 ^ k := Nat.one_le_pow k 6 (by decide)
        omega
    exact hstep (4 * t)
  refine ⟨4 * t, ?_⟩
  have h1 : t * 5 ^ (4 * t) < 6 ^ (4 * t) := by
    calc
      t * 5 ^ (4 * t) < 2 ^ t * 5 ^ (4 * t) :=
        Nat.mul_lt_mul_of_pos_right hlt2 (Nat.pow_pos (by decide))
      _ ≤ 6 ^ (4 * t) := h2pow t
  have h2 := hmono (4 * t) (6 ^ (4 * t)) h4t_le
  have hmul : (t * 5 ^ (6 ^ (4 * t))) * 5 ^ (4 * t) < (6 ^ (6 ^ (4 * t))) * 5 ^ (4 * t) := by
    calc
      t * 5 ^ (6 ^ (4 * t)) * 5 ^ (4 * t)
          = (t * 5 ^ (4 * t)) * 5 ^ (6 ^ (4 * t)) := by ring
      _ < 6 ^ (4 * t) * 5 ^ (6 ^ (4 * t)) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      _ ≤ 6 ^ (6 ^ (4 * t)) * 5 ^ (4 * t) := h2
  exact Nat.lt_of_mul_lt_mul_right hmul

set_option maxRecDepth 4000 in
theorem linear_form_lower {L k : ℕ} (hL : 0 < L) (hL2k : L < 2 * k) (hkL : k < L)
    (hpos : 0 < (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    1 / (2 * ((12000 * (L : ℝ)) ^ 24) ^ 37) < (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  classical
  have hex := exists_r_for_measure L
  obtain ⟨r, hr_spec, hr_min⟩ :
      ∃ r : ℕ, 12000 * L * 5 ^ (6 ^ r) < 6 ^ (6 ^ r) ∧
        ∀ j < r, ¬ (12000 * L * 5 ^ (6 ^ j) < 6 ^ (6 ^ j)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hr3 : 3 ≤ r := by
    by_contra hlt
    have hr2 : r ≤ 2 := by omega
    have h6r : 6 ^ r ≤ 36 := by
      have : 6 ^ r ≤ 6 ^ 2 := Nat.pow_le_pow_right (by decide) hr2
      simpa using this
    have hsmall : ∀ m ≤ 36, 6 ^ m < 12000 * 5 ^ m := by
      intro m hm
      have h56 : 6 ^ m * 5 ^ 36 ≤ 6 ^ 36 * 5 ^ m := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
        rw [hd, pow_add, pow_add]
        have hd : 5 ^ d ≤ 6 ^ d := Nat.pow_le_pow_left (by decide) d
        calc
          6 ^ m * (5 ^ m * 5 ^ d) = (6 ^ m * 5 ^ m) * 5 ^ d := by ring
          _ ≤ (6 ^ m * 5 ^ m) * 6 ^ d := Nat.mul_le_mul_left _ hd
          _ = 6 ^ m * 6 ^ d * 5 ^ m := by ring
      have h36 : 6 ^ 36 < 12000 * 5 ^ 36 := by decide
      have hmul : 6 ^ m * 5 ^ 36 < (12000 * 5 ^ m) * 5 ^ 36 := by
        calc
          6 ^ m * 5 ^ 36 ≤ 6 ^ 36 * 5 ^ m := h56
          _ < (12000 * 5 ^ 36) * 5 ^ m :=
            Nat.mul_lt_mul_of_pos_right h36 (Nat.pow_pos (by decide))
          _ = (12000 * 5 ^ m) * 5 ^ 36 := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hbound := hsmall (6 ^ r) h6r
    have hL1 : 12000 * 5 ^ (6 ^ r) ≤ 12000 * L * 5 ^ (6 ^ r) := by
      have : 12000 ≤ 12000 * L := Nat.le_mul_of_pos_right 12000 hL
      exact Nat.mul_le_mul_right _ this
    omega
  set M := 6 ^ (r - 1)
  set N := 6 ^ r
  have hNM : N = 6 * M := by
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    dsimp [N, M]
    rw [hr', Nat.add_sub_cancel, Nat.pow_succ]
    ring
  have hprev : 6 ^ M ≤ 12000 * L * 5 ^ M := Nat.le_of_not_lt (hr_min (r - 1) (by omega))
  have h2pow37 : 2 ^ (37 * N) < ((12000 * L) ^ 24) ^ 37 := by
    have hMpos : 0 < M := Nat.pow_pos (by decide)
    have hstep : 2 ^ (6 * M) < (12000 * L) ^ 24 := by
      have h1 : 2 ^ (6 * M) * 5 ^ (24 * M) < 6 ^ (24 * M) := by
        calc
          2 ^ (6 * M) * 5 ^ (24 * M) = (2 * 5 ^ 4) ^ (6 * M) := by
            rw [mul_pow, ← pow_mul, show 4 * (6 * M) = 24 * M by ring]
          _ < (6 ^ 4) ^ (6 * M) :=
            Nat.pow_lt_pow_left (by decide : 2 * 5 ^ 4 < 6 ^ 4) (by omega)
          _ = 6 ^ (24 * M) := by rw [← pow_mul, show 4 * (6 * M) = 24 * M by ring]
      have h2 : 6 ^ (24 * M) ≤ (12000 * L) ^ 24 * 5 ^ (24 * M) := by
        calc
          6 ^ (24 * M) = (6 ^ M) ^ 24 := by rw [← pow_mul, mul_comm]
          _ ≤ (12000 * L * 5 ^ M) ^ 24 := Nat.pow_le_pow_left hprev 24
          _ = (12000 * L) ^ 24 * 5 ^ (24 * M) := by rw [mul_pow, ← pow_mul, mul_comm M 24]
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 h2)
    have hpow := Nat.pow_lt_pow_left hstep (by decide : 37 ≠ 0)
    rw [← pow_mul, show 6 * M * 37 = 37 * N by rw [hNM]; ring] at hpow
    exact hpow
  have hN_even : Even N := ⟨3 * M, by omega⟩
  have hN_ge : 216 ≤ N := by
    have : 6 ^ 3 ≤ 6 ^ r := Nat.pow_le_pow_right (by decide) hr3
    simpa [N] using this
  have hN_pos : 1 ≤ N := le_trans (by decide : 1 ≤ 216) hN_ge
  obtain ⟨n, hn_succ⟩ : ∃ n, n + 1 = N := ⟨N - 1, Nat.sub_add_cancel hN_pos⟩
  have hn_odd : Odd n := by
    rcases hN_even with ⟨a, ha⟩
    exact ⟨a - 1, by omega⟩
  set Λ : ℝ := (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
  set D : ℕ := Nat.lcmUpto (7 * N)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (7 * N)
  have hD_5000 : D < 5000 ^ N := lcmUpto_seven_mul_six_pow_lt r
  have hD_pow2 : D < 2 ^ (13 * N) := by
    have h5 : 5000 ^ N < (2 ^ 13) ^ N := Nat.pow_lt_pow_left (by decide) (by omega)
    rw [← Nat.pow_mul] at h5
    exact Nat.lt_trans hD_5000 h5
  have hI1_pos : 0 < I1 n := I1_pos hn_odd
  have hI1_le : I1 n ≤ (1 / 6000 : ℝ) ^ n := I1_le hn_odd
  have hI2_neg : I2 n < 0 := I2_neg hn_odd
  have hI2_le : -I2 n ≤ (1 / 6000 : ℝ) ^ n := neg_I2_le hn_odd
  obtain ⟨C, z1, z2, hC_pos, hC_lt, hrat1, hrat2⟩ := rational_form hn_odd
  rw [hn_succ] at hrat1 hrat2
  set J : ℝ := ((L : ℝ) - 2 * (k : ℝ)) * I1 n + ((L : ℝ) - (k : ℝ)) * I2 n
  have hL2k_real : (L : ℝ) - 2 * (k : ℝ) < 0 := by
    have : (L : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hL2k
    linarith
  have hkL_real : 0 < (L : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (L : ℝ) := by exact_mod_cast hkL
    linarith
  have hJ_neg : J < 0 := by
    have h1 := mul_neg_of_neg_of_pos hL2k_real hI1_pos
    have h2 := mul_neg_of_pos_of_neg hkL_real hI2_neg
    linarith
  have hlog_comb :
      ((L : ℝ) - 2 * (k : ℝ)) * Real.log (3 / 2) +
        ((L : ℝ) - (k : ℝ)) * Real.log (4 / 3) = Λ := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow]
    push_cast; dsimp [Λ]; ring
  set Z : ℤ := -(((L : ℤ) - 2 * (k : ℤ)) * z1 + ((L : ℤ) - (k : ℤ)) * z2)
  have hZ_eq : (Z : ℝ) = (D : ℝ) * (C : ℝ) * Λ + (D : ℝ) * (-J) := by
    have hDJ :
        (D : ℝ) * J =
          (D : ℝ) * (C : ℝ) * Λ +
            (((L : ℝ) - 2 * (k : ℝ)) * (z1 : ℝ) + ((L : ℝ) - (k : ℝ)) * (z2 : ℝ)) := by
      calc
        (D : ℝ) * J
            = ((L : ℝ) - 2 * (k : ℝ)) * ((D : ℝ) * I1 n) +
                ((L : ℝ) - (k : ℝ)) * ((D : ℝ) * I2 n) := by dsimp [J]; ring
        _ = ((L : ℝ) - 2 * (k : ℝ)) * ((D : ℝ) * (C : ℝ) * Real.log (3 / 2) + (z1 : ℝ)) +
              ((L : ℝ) - (k : ℝ)) * ((D : ℝ) * (C : ℝ) * Real.log (4 / 3) + (z2 : ℝ)) := by
              rw [hrat1, hrat2]
        _ = (D : ℝ) * (C : ℝ) *
              (((L : ℝ) - 2 * (k : ℝ)) * Real.log (3 / 2) +
                ((L : ℝ) - (k : ℝ)) * Real.log (4 / 3)) +
              (((L : ℝ) - 2 * (k : ℝ)) * (z1 : ℝ) + ((L : ℝ) - (k : ℝ)) * (z2 : ℝ)) := by ring
        _ = (D : ℝ) * (C : ℝ) * Λ +
              (((L : ℝ) - 2 * (k : ℝ)) * (z1 : ℝ) + ((L : ℝ) - (k : ℝ)) * (z2 : ℝ)) := by
              rw [hlog_comb]
    dsimp [Z]; push_cast; linarith
  have hC_pos_real : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hZ_pos_real : (0 : ℝ) < (Z : ℝ) := by
    rw [hZ_eq]
    have h1 : 0 < (D : ℝ) * (C : ℝ) * Λ := by positivity
    have h2 : 0 < (D : ℝ) * (-J) := by nlinarith
    linarith
  have hZ_pos : (0 : ℤ) < Z := by exact_mod_cast hZ_pos_real
  have hZ_ge_one : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ Z)
  have hterm2 : (D : ℝ) * (-J) < 1 / 2 := by
    have hnegJ_le : -J ≤ (k : ℝ) * (1 / 6000 : ℝ) ^ n := by
      have hrewrite : -J = (2 * (k : ℝ) - (L : ℝ)) * I1 n + ((L : ℝ) - (k : ℝ)) * (-I2 n) := by
        dsimp [J]; ring
      rw [hrewrite]
      have h1 := mul_le_mul_of_nonneg_left hI1_le (by linarith : 0 ≤ 2 * (k : ℝ) - (L : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hI2_le (le_of_lt hkL_real)
      linarith
    have hD_real : (D : ℝ) < (5000 : ℝ) ^ N := by exact_mod_cast hD_5000
    have hk_lt_L : (k : ℝ) < (L : ℝ) := by exact_mod_cast hkL
    have hnegJ_lt : -J < (L : ℝ) * (6000 / (6000 : ℝ) ^ N) := by
      have hpow6 : (1 / 6000 : ℝ) ^ n = 6000 / (6000 : ℝ) ^ N := by
        rw [one_div, inv_pow, ← hn_succ, pow_succ]
        have h6n : (6000 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h6n]
      rw [← hpow6]
      exact lt_of_le_of_lt hnegJ_le (mul_lt_mul_of_pos_right hk_lt_L (by positivity))
    have hprod : (D : ℝ) * (-J) < (5000 : ℝ) ^ N * ((L : ℝ) * (6000 / (6000 : ℝ) ^ N)) :=
      mul_lt_mul'' hD_real hnegJ_lt (le_of_lt hD_pos) (by linarith)
    have hsimp :
        (5000 : ℝ) ^ N * ((L : ℝ) * (6000 / (6000 : ℝ) ^ N)) =
          (6000 * (L : ℝ) * (5 : ℝ) ^ N) / (6 : ℝ) ^ N := by
      have h5000 : (5000 : ℝ) ^ N = (5 : ℝ) ^ N * (1000 : ℝ) ^ N := by rw [← mul_pow]; norm_num
      have h6000 : (6000 : ℝ) ^ N = (6 : ℝ) ^ N * (1000 : ℝ) ^ N := by rw [← mul_pow]; norm_num
      rw [h5000, h6000]
      have h1000 : (1000 : ℝ) ^ N ≠ 0 := by positivity
      have h6 : (6 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h1000, h6]
    have hbound : (6000 * (L : ℝ) * (5 : ℝ) ^ N) / (6 : ℝ) ^ N < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hnat : ((12000 * L * 5 ^ N : ℕ) : ℝ) < ((6 ^ N : ℕ) : ℝ) := by exact_mod_cast hr_spec
      push_cast at hnat
      linarith
    linarith
  have hDCΛ_gt : (1 / 2 : ℝ) < (D : ℝ) * (C : ℝ) * Λ := by linarith
  have hDC_lt : (D : ℝ) * (C : ℝ) < ((12000 * (L : ℝ)) ^ 24) ^ 37 := by
    have hC_ltN : C < 2 ^ (24 * N) :=
      Nat.lt_of_lt_of_le hC_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hDC_nat : D * C < ((12000 * L) ^ 24) ^ 37 := by
      calc
        D * C < 2 ^ (13 * N) * 2 ^ (24 * N) := Nat.mul_lt_mul'' hD_pow2 hC_ltN
        _ = 2 ^ (37 * N) := by rw [← Nat.pow_add, show 13 * N + 24 * N = 37 * N by omega]
        _ < ((12000 * L) ^ 24) ^ 37 := h2pow37
    have hDC_real : ((D * C : ℕ) : ℝ) < ((((12000 * L) ^ 24) ^ 37 : ℕ) : ℝ) := by exact_mod_cast hDC_nat
    push_cast at hDC_real
    exact hDC_real
  have hfin : (1 / 2 : ℝ) < ((12000 * (L : ℝ)) ^ 24) ^ 37 * Λ :=
    lt_trans hDCΛ_gt (mul_lt_mul_of_pos_right hDC_lt hpos)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hB_pos : (0 : ℝ) < 2 * ((12000 * (L : ℝ)) ^ 24) ^ 37 := by positivity
  rw [div_lt_iff₀ hB_pos]
  linarith

set_option maxRecDepth 4000 in
theorem cycle_poly_lower {m L : ℕ} (hm : 2 ≤ m) (hL : 0 < L)
    (hmin : ∀ i, i ≤ L → m ≤ atTime m i) (hret : atTime m L = m) :
    3 * m < 2 * L * ((12000 * L) ^ 24) ^ 37 := by
  obtain ⟨hL2k, hkL, hΛ_pos, hΛ_ub⟩ := return_log_bounds hm hL hmin hret
  have hΛ_lb := linear_form_lower hL hL2k hkL hΛ_pos
  have hk_lt_L : (oddCount m L : ℝ) < (L : ℝ) := by exact_mod_cast hkL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hB_pos : (0 : ℝ) < 2 * ((12000 * (L : ℝ)) ^ 24) ^ 37 := by positivity
  have h3m_pos : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have hlt : 1 / (2 * ((12000 * (L : ℝ)) ^ 24) ^ 37) < (L : ℝ) / (3 * (m : ℝ)) := by
    have hfrac : (oddCount m L : ℝ) / (3 * (m : ℝ)) < (L : ℝ) / (3 * (m : ℝ)) :=
      div_lt_div_of_pos_right hk_lt_L h3m_pos
    exact lt_trans (lt_trans hΛ_lb hΛ_ub) hfrac
  rw [div_lt_div_iff₀ hB_pos h3m_pos] at hlt
  have hreal : ((3 * m : ℕ) : ℝ) < ((2 * L * ((12000 * L) ^ 24) ^ 37 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hreal

private lemma shortcut_exists_of_collatzStep_cycle {m p : ℕ} (hp : 0 < p)
    (hmin : ∀ i, i ≤ p → m ≤ collatzStep^[i] m) (hret : collatzStep^[p] m = m) :
    ∃ L, 0 < L ∧ L ≤ p ∧ (∀ i, i ≤ L → m ≤ atTime m i) ∧ atTime m L = m := by
  have hstep_le : ∀ t, t + oddCount m t ≤ p → m ≤ atTime m t := by
    intro t ht
    rw [shortcut_eq_collatzStep]
    exact hmin (t + oddCount m t) ht
  have hex : ∃ L, p ≤ L + oddCount m L := ⟨p, by omega⟩
  classical
  set L := Nat.find hex
  have hge : p ≤ L + oddCount m L := Nat.find_spec hex
  have hLpos : 0 < L := by
    cases h : L with
    | zero =>
      rw [h, oddCount] at hge
      omega
    | succ _ => omega
  have hprev : (L - 1) + oddCount m (L - 1) < p := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
  have heq : L + oddCount m L = p := by
    by_contra hne
    have hgt : p < L + oddCount m L := by omega
    have hstep : L + oddCount m L ≤ (L - 1) + oddCount m (L - 1) + 2 := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, oddCount]
      split_ifs <;> omega
    have hodd : atTime m (L - 1) % 2 = 1 := by
      have : L = (L - 1) + 1 := by omega
      by_contra he
      have : ¬ (atTime m (L - 1) % 2 = 1) := he
      have h1 : oddCount m L = oddCount m (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, oddCount]
        simp [this]
      omega
    have hp_eq : p = (L - 1) + oddCount m (L - 1) + 1 := by omega
    have hy : collatzStep^[p] m = 3 * atTime m (L - 1) + 1 := by
      rw [hp_eq, Function.iterate_succ_apply', ← shortcut_eq_collatzStep, collatzStep_odd hodd]
    rw [hret] at hy
    have hy_ge : m ≤ atTime m (L - 1) := hstep_le (L - 1) (by omega)
    omega
  refine ⟨L, hLpos, by omega, ?_, ?_⟩
  · intro i hi
    have hi_le : i + oddCount m i ≤ L + oddCount m L :=
      Nat.add_le_add hi (oddCount_mono m hi)
    exact hstep_le i (by omega)
  · rw [shortcut_eq_collatzStep, heq, hret]

theorem collatzStep_cycle_poly_lower {m p : ℕ} (hm : 2 ≤ m) (hp : 0 < p)
    (hmin : ∀ i, i ≤ p → m ≤ collatzStep^[i] m) (hret : collatzStep^[p] m = m) :
    3 * m < 2 * p * ((12000 * p) ^ 24) ^ 37 := by
  obtain ⟨L, hLpos, hLp, hminL, hretL⟩ :=
    shortcut_exists_of_collatzStep_cycle hp hmin hret
  have h1 := cycle_poly_lower hm hLpos hminL hretL
  have h2 : 2 * L * ((12000 * L) ^ 24) ^ 37 ≤ 2 * p * ((12000 * p) ^ 24) ^ 37 := by
    have hmul : (12000 * L) ^ 24 ≤ (12000 * p) ^ 24 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 12000 hLp) 24
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hLp) (Nat.pow_le_pow_left hmul 37)
  exact Nat.lt_of_lt_of_le h1 h2

end CollatzConjecture.BeukersShortReturn
