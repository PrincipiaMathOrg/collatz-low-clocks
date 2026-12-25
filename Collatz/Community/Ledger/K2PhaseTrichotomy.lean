import Mathlib

/-!
# K2 phase trichotomy: partial iff `s = 2 * floor(q log₂ 3) + 1`
(n-44d91da2a4, delegate lean-b3e2835836cc)

Setup of n-44d91da2a4: `alpha_a > alpha_h > 0` reals with
`alpha_a / alpha_h = 2^s / 3^q`, `q ≥ 1`, `s` an integer, and `m` the
unique natural with `2^m < 3^q < 2^(m+1)` (i.e. `m = floor(q log₂ 3)`,
stated without logs). For a phase `x ∈ [1, 2)`,
`u(x) = floorLog2 (alpha_h * x) - floorLog2 (alpha_a * x) + s`, where
`floorLog2 y` is the integer `k` with `2^k ≤ y < 2^(k+1)`
(`floorLog2_eq_of` / `zpow_floorLog2_le` / `lt_zpow_floorLog2_succ`
below), and `K2 x` is `0 < u x ∧ 2^(s - u x) < 3^q` (real `zpow`, so
the `s - u < 0` case needs no separate reading).

Results:
* `phaseU_mem`: `u x = m ∨ u x = m + 1` (the proof only uses `x > 0`;
  hence `0 < u x` is automatic since `m ≥ 1`).
* `k2_iff`: `K2 x ↔ s - m ≤ u x`.
* `trichotomy`: `s ≤ 2m` → K2 at every phase; `s = 2m + 1` → K2 iff
  `u x = m + 1`; `s ≥ 2m + 2` → K2 at no phase.
* `k2_set_eq` / `k2_volume`: in the partial case `s = 2m + 1`, with
  mantissa `mu = alpha_h / 2^(floorLog2 alpha_h) ∈ [1, 2)` and
  `r = 3^q / 2^m ∈ (1, 2)`, the K2 phase set is
  `(Ico 1 (r/mu) ∪ Ico (2/mu) (2*r/mu)) ∩ Ico 1 2`, of Lebesgue measure
  `(r/mu - 1) + (2 - 2/mu)` if `mu < r`, else `(2/mu) * (r - 1)`.
* `exists_phaseU_eq` : in the partial case both `{x : u x = m}` and
  `{x : u x = m + 1}` meet `[1, 2)`.
* `partial_at_every_q`: for every `q ≥ 1` there is `m` with
  `2^m < 3^q < 2^(m+1)` and `alpha_h = 1`,
  `alpha_a = 2^(2m+1) / 3^q` is partial-phase (K2 somewhere, not
  everywhere), so no `q`-threshold forces full-phase.

Statement-hygiene note: `alpha_a > alpha_h` is not needed for
`phaseU_mem` / `k2_iff` (it only forces `s ≥ m + 1`); it is kept as a
hypothesis of `trichotomy` to match n-44d91da2a4 exactly. `G_I`
e-dependence is separate and not claimed away.
-/

namespace CollatzConjecture.K2PhaseTrichotomy

open MeasureTheory Set

/-- `floorLog2 y = ⌊log₂ y⌋`, characterized by `2^k ≤ y < 2^(k+1)`. -/
noncomputable def floorLog2 (y : ℝ) : ℤ := ⌊Real.log y / Real.log 2⌋

/-- Phase exponent `u(x)` of n-44d91da2a4. -/
noncomputable def phaseU (ah aa : ℝ) (s : ℤ) (x : ℝ) : ℤ :=
  floorLog2 (ah * x) - floorLog2 (aa * x) + s

/-- K2 at phase `x`: `u(x) > 0` and `2^(s - u(x)) < 3^q`. -/
def K2 (ah aa : ℝ) (s : ℤ) (q : ℕ) (x : ℝ) : Prop :=
  0 < phaseU ah aa s x ∧ (2 : ℝ) ^ (s - phaseU ah aa s x) < (3 : ℝ) ^ q

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma zpow_two_eq_exp (k : ℤ) :
    (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

/-- `2^k ≤ y ↔ k ≤ log₂ y` for `y > 0`, in floor form. -/
lemma floorLog2_eq_of {y : ℝ} (hy : 0 < y) {k : ℤ}
    (h1 : (2 : ℝ) ^ k ≤ y) (h2 : y < (2 : ℝ) ^ (k + 1)) :
    floorLog2 y = k := by
  unfold floorLog2
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ log_two_pos]
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h1
    rw [zpow_two_eq_exp, Real.log_exp] at h
    linarith [h]
  · rw [div_lt_iff₀ log_two_pos]
    have h := Real.log_lt_log hy h2
    rw [zpow_two_eq_exp, Real.log_exp] at h
    push_cast at h ⊢
    linarith [h]

lemma zpow_floorLog2_le {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ (floorLog2 y) ≤ y := by
  have h : (floorLog2 y : ℝ) ≤ Real.log y / Real.log 2 := by
    unfold floorLog2
    exact Int.floor_le _
  rw [le_div_iff₀ log_two_pos] at h
  calc (2 : ℝ) ^ (floorLog2 y) = Real.exp ((floorLog2 y : ℝ) * Real.log 2) :=
        zpow_two_eq_exp _
    _ ≤ Real.exp (Real.log y) := Real.exp_le_exp.mpr h
    _ = y := Real.exp_log hy

lemma lt_zpow_floorLog2_succ {y : ℝ} (hy : 0 < y) :
    y < (2 : ℝ) ^ (floorLog2 y + 1) := by
  have h : Real.log y / Real.log 2 < (floorLog2 y : ℝ) + 1 := by
    have h' := Int.lt_floor_add_one (Real.log y / Real.log 2)
    unfold floorLog2
    push_cast
    linarith [h']
  rw [div_lt_iff₀ log_two_pos] at h
  calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
    _ < Real.exp (((floorLog2 y : ℝ) + 1) * Real.log 2) :=
        Real.exp_lt_exp.mpr h
    _ = (2 : ℝ) ^ (floorLog2 y + 1) := by
        rw [zpow_two_eq_exp]; push_cast; ring_nf

lemma floorLog2_zpow_mul {y : ℝ} (hy : 0 < y) (n : ℤ) :
    floorLog2 ((2 : ℝ) ^ n * y) = n + floorLog2 y := by
  apply floorLog2_eq_of (by positivity)
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (zpow_floorLog2_le hy) (by positivity)
  · have h : n + floorLog2 y + 1 = n + (floorLog2 y + 1) := by ring
    rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_lt_mul_of_pos_left (lt_zpow_floorLog2_succ hy) (by positivity)

private lemma zpow_two_lt_zpow_two_iff {a b : ℤ} :
    (2 : ℝ) ^ a < (2 : ℝ) ^ b ↔ a < b := by
  rw [zpow_two_eq_exp, zpow_two_eq_exp, Real.exp_lt_exp]
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have : (b : ℝ) * Real.log 2 ≤ (a : ℝ) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ log_two_pos.le
      exact_mod_cast hcon
    linarith
  · intro h
    apply mul_lt_mul_of_pos_right _ log_two_pos
    exact_mod_cast h

private lemma zpow_two_le_zpow_two_iff {a b : ℤ} :
    (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have := zpow_two_lt_zpow_two_iff.mpr hcon
    linarith
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (zpow_two_lt_zpow_two_iff.mpr hlt).le

section

variable {q m : ℕ} {s : ℤ} {ah aa : ℝ}

private lemma aa_eq (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) : aa = ah * ((2 : ℝ) ^ s / (3 : ℝ) ^ q) := by
  have h := (div_eq_iff hah.ne').mp hratio
  rw [h]; ring

private lemma aa_pos (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) : 0 < aa := by
  rw [aa_eq hah hratio]
  positivity

private lemma one_le_m (hq : 1 ≤ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) : 1 ≤ m := by
  by_contra h
  interval_cases m
  · simp at hm2
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ q := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := by ring
        _ ≤ (3 : ℝ) ^ q := by
            apply pow_le_pow_right₀ (by norm_num) hq
    linarith

/-- (1) `u(x) ∈ {m, m+1}` for every phase `x ∈ [1, 2)`. -/
theorem phaseU_mem (hq : 1 ≤ q) (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) {x : ℝ} (hx : x ∈ Set.Ico (1 : ℝ) 2) :
    phaseU ah aa s x = m ∨ phaseU ah aa s x = m + 1 := by
  have hx0 : 0 < x := by linarith [hx.1]
  set fh := floorLog2 (ah * x) with hfh
  set fa := floorLog2 (aa * x) with hfa
  have hahx : 0 < ah * x := mul_pos hah hx0
  have haax : 0 < aa * x := mul_pos (aa_pos hah hratio) hx0
  have hfh1 : (2 : ℝ) ^ fh ≤ ah * x := zpow_floorLog2_le hahx
  have hfh2 : ah * x < (2 : ℝ) ^ (fh + 1) := lt_zpow_floorLog2_succ hahx
  have hfa1 : (2 : ℝ) ^ fa ≤ aa * x := zpow_floorLog2_le haax
  have hfa2 : aa * x < (2 : ℝ) ^ (fa + 1) := lt_zpow_floorLog2_succ haax
  have h3q : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
  have heq : aa * x * (3 : ℝ) ^ q = ah * x * (2 : ℝ) ^ s := by
    rw [aa_eq hah hratio]; field_simp
  -- `3^q < 2^(u+1)` where `u = fh - fa + s`.
  have hupper : (3 : ℝ) ^ q < (2 : ℝ) ^ (fh - fa + s + 1) := by
    have h1 : (2 : ℝ) ^ fa * (3 : ℝ) ^ q < (2 : ℝ) ^ fa * (2 : ℝ) ^ (fh - fa + s + 1) := by
      have hpow : (2 : ℝ) ^ fa * (2 : ℝ) ^ (fh - fa + s + 1) = (2 : ℝ) ^ (fh + 1) * (2 : ℝ) ^ s := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      rw [hpow]
      calc (2 : ℝ) ^ fa * (3 : ℝ) ^ q ≤ aa * x * (3 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right hfa1 h3q.le
        _ = ah * x * (2 : ℝ) ^ s := heq
        _ < (2 : ℝ) ^ (fh + 1) * (2 : ℝ) ^ s :=
            mul_lt_mul_of_pos_right hfh2 (by positivity)
    exact lt_of_mul_lt_mul_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ fa)
  -- `2^(u-1) < 3^q`.
  have hlower : (2 : ℝ) ^ (fh - fa + s - 1) < (3 : ℝ) ^ q := by
    have h1 : (2 : ℝ) ^ (fa + 1) * (2 : ℝ) ^ (fh - fa + s - 1)
        < (2 : ℝ) ^ (fa + 1) * (3 : ℝ) ^ q := by
      have hpow : (2 : ℝ) ^ (fa + 1) * (2 : ℝ) ^ (fh - fa + s - 1)
          = (2 : ℝ) ^ fh * (2 : ℝ) ^ s := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      rw [hpow]
      calc (2 : ℝ) ^ fh * (2 : ℝ) ^ s ≤ ah * x * (2 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right hfh1 (by positivity)
        _ = aa * x * (3 : ℝ) ^ q := heq.symm
        _ < (2 : ℝ) ^ (fa + 1) * (3 : ℝ) ^ q :=
            mul_lt_mul_of_pos_right hfa2 h3q
    exact lt_of_mul_lt_mul_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (fa + 1))
  have h1 : (m : ℤ) < fh - fa + s + 1 := by
    have h : (2 : ℝ) ^ (m : ℤ) < (2 : ℝ) ^ (fh - fa + s + 1) := by
      rw [zpow_natCast]; exact lt_trans hm1 hupper
    exact zpow_two_lt_zpow_two_iff.mp h
  have h2 : fh - fa + s - 1 < (m : ℤ) + 1 := by
    have h : (2 : ℝ) ^ (fh - fa + s - 1) < (2 : ℝ) ^ ((m : ℤ) + 1) := by
      have hm2' : (3 : ℝ) ^ q < (2 : ℝ) ^ ((m : ℤ) + 1) := by
        have : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [← this, zpow_natCast]; exact hm2
      exact lt_trans hlower hm2'
    exact zpow_two_lt_zpow_two_iff.mp h
  unfold phaseU
  omega

/-- K2 at phase `x` iff `s - m ≤ u(x)` (the `u(x) > 0` half is automatic). -/
theorem k2_iff (hq : 1 ≤ q) (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) {x : ℝ} (hx : x ∈ Set.Ico (1 : ℝ) 2) :
    K2 ah aa s q x ↔ s - (m : ℤ) ≤ phaseU ah aa s x := by
  have hu := phaseU_mem hq hm1 hm2 hah hratio hx
  have hmpos : 1 ≤ m := one_le_m hq hm2
  constructor
  · intro hK
    by_contra hcon
    push_neg at hcon
    have hle : (2 : ℝ) ^ ((m : ℤ) + 1) ≤ (2 : ℝ) ^ (s - phaseU ah aa s x) := by
      rw [zpow_two_le_zpow_two_iff]; omega
    have hm2' : (3 : ℝ) ^ q < (2 : ℝ) ^ ((m : ℤ) + 1) := by
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [← hcast, zpow_natCast]; exact hm2
    exact absurd (lt_of_lt_of_le hm2' hle) (not_lt.mpr hK.2.le)
  · intro hle
    constructor
    · rcases hu with h | h <;> omega
    · have hlt : (2 : ℝ) ^ (s - phaseU ah aa s x) ≤ (2 : ℝ) ^ (m : ℤ) := by
        rw [zpow_two_le_zpow_two_iff]; omega
      rw [zpow_natCast] at hlt
      exact lt_of_le_of_lt hlt hm1

/-- (2) The trichotomy of n-44d91da2a4. `alpha_a > alpha_h` is kept to
match the note; the conclusions in fact hold without it. -/
theorem trichotomy (hq : 1 ≤ q) (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) (_haa : ah < aa) :
    (∀ x ∈ Set.Ico (1 : ℝ) 2, phaseU ah aa s x = m ∨ phaseU ah aa s x = m + 1) ∧
    (s ≤ 2 * (m : ℤ) → ∀ x ∈ Set.Ico (1 : ℝ) 2, K2 ah aa s q x) ∧
    (s = 2 * (m : ℤ) + 1 → ∀ x ∈ Set.Ico (1 : ℝ) 2,
      (K2 ah aa s q x ↔ phaseU ah aa s x = m + 1)) ∧
    (2 * (m : ℤ) + 2 ≤ s → ∀ x ∈ Set.Ico (1 : ℝ) 2, ¬ K2 ah aa s q x) := by
  refine ⟨fun x hx => phaseU_mem hq hm1 hm2 hah hratio hx, ?_, ?_, ?_⟩
  · intro hs x hx
    rw [k2_iff hq hm1 hm2 hah hratio hx]
    rcases phaseU_mem hq hm1 hm2 hah hratio hx with h | h <;> omega
  · intro hs x hx
    rw [k2_iff hq hm1 hm2 hah hratio hx]
    rcases phaseU_mem hq hm1 hm2 hah hratio hx with h | h <;> omega
  · intro hs x hx
    rw [k2_iff hq hm1 hm2 hah hratio hx]
    rcases phaseU_mem hq hm1 hm2 hah hratio hx with h | h <;> omega

/-- Mantissa `mu = y / 2^(floorLog2 y) ∈ [1, 2)` for `y > 0`. -/
noncomputable def mantissa (y : ℝ) : ℝ := y / (2 : ℝ) ^ (floorLog2 y)

/-- `r = 3^q / 2^m ∈ (1, 2)` under `2^m < 3^q < 2^(m+1)`. -/
noncomputable def rOf (q m : ℕ) : ℝ := (3 : ℝ) ^ q / (2 : ℝ) ^ m

lemma mantissa_mem (hah : 0 < ah) : 1 ≤ mantissa ah ∧ mantissa ah < 2 := by
  unfold mantissa
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (floorLog2 ah))]
    simpa using zpow_floorLog2_le hah
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (floorLog2 ah))]
    have h := lt_zpow_floorLog2_succ hah
    have hpow : (2 : ℝ) ^ (floorLog2 ah + 1) = 2 * (2 : ℝ) ^ (floorLog2 ah) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    rw [hpow] at h
    linarith [h]

lemma rOf_mem (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) : 1 < rOf q m ∧ rOf q m < 2 := by
  unfold rOf
  constructor
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    simpa using hm1
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [hpow] at hm2
    linarith [hm2]

/-- In the partial case, `u(x) = m + 1` iff the mantissa of `alpha_h * x`
is `< r`, i.e. `mu * x < r` or `2 ≤ mu * x < 2 * r`. -/
theorem phaseU_eq_m_add_one_iff (hq : 1 ≤ q) (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) (hs : s = 2 * (m : ℤ) + 1)
    {x : ℝ} (hx : x ∈ Set.Ico (1 : ℝ) 2) :
    phaseU ah aa s x = m + 1 ↔
      mantissa ah * x < rOf q m ∨
        (2 ≤ mantissa ah * x ∧ mantissa ah * x < 2 * rOf q m) := by
  set mu := mantissa ah with hmu_def
  set r := rOf q m with hr_def
  have hmu : 1 ≤ mu ∧ mu < 2 := mantissa_mem hah
  have hr : 1 < r ∧ r < 2 := rOf_mem hm1 hm2
  have hmu0 : 0 < mu := by linarith [hmu.1]
  have hr0 : 0 < r := by linarith [hr.1]
  have hx0 : 0 < x := by linarith [hx.1]
  have hah_eq : ah = (2 : ℝ) ^ (floorLog2 ah) * mu := by
    have hmu_eq : mu = ah / (2 : ℝ) ^ (floorLog2 ah) := rfl
    rw [hmu_eq]
    field_simp [zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h3 : (3 : ℝ) ^ q = r * (2 : ℝ) ^ m := by
    have hr_eq : r = (3 : ℝ) ^ q / (2 : ℝ) ^ m := rfl
    rw [hr_eq]
    field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
  have haa_eq : aa = (2 : ℝ) ^ (floorLog2 ah + (m : ℤ) + 1) * (mu / r) := by
    have hpow : (2 : ℝ) ^ (floorLog2 ah) * (2 : ℝ) ^ (2 * (m : ℤ) + 1)
        / (2 : ℝ) ^ (m : ℤ) = (2 : ℝ) ^ (floorLog2 ah + (m : ℤ) + 1) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    calc aa = ah * ((2 : ℝ) ^ s / (3 : ℝ) ^ q) := aa_eq hah hratio
      _ = ((2 : ℝ) ^ (floorLog2 ah) * (2 : ℝ) ^ (2 * (m : ℤ) + 1)
            / (2 : ℝ) ^ (m : ℤ)) * (mu / r) := by
          nth_rewrite 1 [hah_eq]
          rw [hs, h3, ← zpow_natCast (2 : ℝ) m]
          field_simp [hr0.ne', zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = (2 : ℝ) ^ (floorLog2 ah + (m : ℤ) + 1) * (mu / r) := by rw [hpow]
  have hmux1 : 1 ≤ mu * x := by
    have h := mul_le_mul hmu.1 hx.1 (by norm_num : (0 : ℝ) ≤ 1) hmu0.le
    simpa using h
  have hmux4 : mu * x < 4 := by
    calc mu * x < 2 * x := mul_lt_mul_of_pos_right hmu.2 hx0
      _ < 4 := by linarith [hx.2]
  have fh_eq : floorLog2 (ah * x) = floorLog2 ah + floorLog2 (mu * x) := by
    have h : ah * x = (2 : ℝ) ^ (floorLog2 ah) * (mu * x) := by
      nth_rewrite 1 [hah_eq]; ring
    rw [h, floorLog2_zpow_mul (mul_pos hmu0 hx0)]
  have fa_eq : floorLog2 (aa * x)
      = (floorLog2 ah + (m : ℤ) + 1) + floorLog2 (mu * x / r) := by
    have h : aa * x = (2 : ℝ) ^ (floorLog2 ah + (m : ℤ) + 1) * (mu * x / r) := by
      rw [haa_eq]; ring
    rw [h, floorLog2_zpow_mul (div_pos (mul_pos hmu0 hx0) hr0)]
  have hphase : phaseU ah aa s x
      = (m : ℤ) + floorLog2 (mu * x) - floorLog2 (mu * x / r) := by
    unfold phaseU
    rw [fh_eq, fa_eq, hs]; ring
  have hA : floorLog2 (mu * x) = if mu * x < 2 then 0 else 1 := by
    by_cases h : mu * x < 2
    · rw [if_pos h]
      apply floorLog2_eq_of (mul_pos hmu0 hx0)
      · simpa using hmux1
      · simpa using h
    · rw [if_neg h]
      apply floorLog2_eq_of (mul_pos hmu0 hx0)
      · simpa using le_of_not_gt h
      · have hpow : (2 : ℝ) ^ ((1 : ℤ) + 1) = 4 := by norm_num
        rw [hpow]; exact hmux4
  have hB : floorLog2 (mu * x / r)
      = if mu * x < r then -1 else if mu * x < 2 * r then 0 else 1 := by
    by_cases h1 : mu * x < r
    · rw [if_pos h1]
      apply floorLog2_eq_of (div_pos (mul_pos hmu0 hx0) hr0)
      · have hle : (1 : ℝ) / 2 ≤ mu * x / r := by
          rw [le_div_iff₀ hr0]; linarith [hmux1, hr.2]
        simpa using hle
      · have hlt : mu * x / r < 1 := (div_lt_one hr0).mpr h1
        simpa using hlt
    · rw [if_neg h1]
      by_cases h2 : mu * x < 2 * r
      · rw [if_pos h2]
        apply floorLog2_eq_of (div_pos (mul_pos hmu0 hx0) hr0)
        · have hle : (1 : ℝ) ≤ mu * x / r := by
            rw [le_div_iff₀ hr0]; simpa using le_of_not_gt h1
          simpa using hle
        · have hlt : mu * x / r < 2 := by
            rw [div_lt_iff₀ hr0]; exact h2
          simpa using hlt
      · rw [if_neg h2]
        apply floorLog2_eq_of (div_pos (mul_pos hmu0 hx0) hr0)
        · have hle : (2 : ℝ) ≤ mu * x / r := by
            rw [le_div_iff₀ hr0]; exact le_of_not_gt h2
          simpa using hle
        · have hlt : mu * x / r < 4 := by
            rw [div_lt_iff₀ hr0]; linarith [hmux4, hr.1]
          have hpow : (2 : ℝ) ^ ((1 : ℤ) + 1) = 4 := by norm_num
          rw [hpow]; exact hlt
  -- The four intervals for `mu * x` (note `r < 2 < 2 * r`).
  have key1 : mu * x < r → phaseU ah aa s x = m + 1 := by
    intro h
    rw [hphase, hA, hB, if_pos (lt_trans h hr.2), if_pos h]; ring
  have key2 : r ≤ mu * x → mu * x < 2 → phaseU ah aa s x = m := by
    intro h1 h2
    rw [hphase, hA, hB, if_pos h2, if_neg (not_lt.mpr h1),
      if_pos (lt_trans h2 (by linarith [hr.1] : (2 : ℝ) < 2 * r))]; ring
  have key3 : 2 ≤ mu * x → mu * x < 2 * r → phaseU ah aa s x = m + 1 := by
    intro h1 h2
    rw [hphase, hA, hB, if_neg (not_lt.mpr h1),
      if_neg (not_lt.mpr (le_trans hr.2.le h1)), if_pos h2]; ring
  have key4 : 2 * r ≤ mu * x → phaseU ah aa s x = m := by
    intro h
    rw [hphase, hA, hB, if_neg (not_lt.mpr (by linarith [hr.1] : (2 : ℝ) ≤ mu * x)),
      if_neg (not_lt.mpr (by linarith [hr.2] : r ≤ mu * x)),
      if_neg (not_lt.mpr h)]; ring
  constructor
  · intro h
    by_cases h1 : mu * x < r
    · exact Or.inl h1
    · by_cases h2 : mu * x < 2
      · have := key2 (le_of_not_gt h1) h2
        omega
      · by_cases h3 : mu * x < 2 * r
        · exact Or.inr ⟨le_of_not_gt h2, h3⟩
        · have := key4 (le_of_not_gt h3)
          omega
  · intro h
    rcases h with h | ⟨h1, h2⟩
    · exact key1 h
    · exact key3 h1 h2

/-- In the partial case both phase values `m` and `m + 1` occur. -/
theorem exists_phaseU_eq (hq : 1 ≤ q) (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) (hs : s = 2 * (m : ℤ) + 1) :
    (∃ x ∈ Set.Ico (1 : ℝ) 2, phaseU ah aa s x = m) ∧
    (∃ x ∈ Set.Ico (1 : ℝ) 2, phaseU ah aa s x = m + 1) := by
  set mu := mantissa ah with hmu_def
  set r := rOf q m with hr_def
  have hmu : 1 ≤ mu ∧ mu < 2 := mantissa_mem hah
  have hr : 1 < r ∧ r < 2 := rOf_mem hm1 hm2
  have hmu0 : 0 < mu := by linarith [hmu.1]
  have hr0 : 0 < r := by linarith [hr.1]
  have hchar : ∀ x ∈ Set.Ico (1 : ℝ) 2, phaseU ah aa s x = m + 1 ↔
      mu * x < r ∨ (2 ≤ mu * x ∧ mu * x < 2 * r) :=
    fun x hx => phaseU_eq_m_add_one_iff hq hm1 hm2 hah hratio hs hx
  have hmem : ∀ x ∈ Set.Ico (1 : ℝ) 2,
      phaseU ah aa s x = m ∨ phaseU ah aa s x = m + 1 :=
    fun x hx => phaseU_mem hq hm1 hm2 hah hratio hx
  constructor
  · by_cases hcase : mu < r
    · refine ⟨r / mu, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hmu0]; simpa using hcase.le
      · rw [div_lt_iff₀ hmu0]; linarith [hr.2, hmu.1]
      · have hx : r / mu ∈ Set.Ico (1 : ℝ) 2 := by
          constructor
          · rw [le_div_iff₀ hmu0]; simpa using hcase.le
          · rw [div_lt_iff₀ hmu0]; linarith [hr.2, hmu.1]
        have hmul : mu * (r / mu) = r := by field_simp [hmu0.ne']
        rcases hmem _ hx with h | h
        · exact h
        · rw [hchar _ hx, hmul] at h
          rcases h with h | ⟨h, -⟩ <;> linarith [hr.2]
    · refine ⟨1, ⟨le_rfl, by norm_num⟩, ?_⟩
      have hx : (1 : ℝ) ∈ Set.Ico (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
      rcases hmem _ hx with h | h
      · exact h
      · rw [hchar _ hx] at h
        simp only [mul_one] at h
        rcases h with h | ⟨h, -⟩ <;> linarith [hmu.2]
  · by_cases hcase : mu < r
    · refine ⟨1, ⟨le_rfl, by norm_num⟩, ?_⟩
      have hx : (1 : ℝ) ∈ Set.Ico (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
      rw [hchar _ hx]
      simp only [mul_one]
      exact Or.inl hcase
    · have hmu1 : 1 < mu := lt_of_lt_of_le hr.1 (le_of_not_gt hcase)
      refine ⟨2 / mu, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hmu0]; linarith [hmu.2]
      · rw [div_lt_iff₀ hmu0]; linarith [hmu1]
      · have hx : 2 / mu ∈ Set.Ico (1 : ℝ) 2 := by
          constructor
          · rw [le_div_iff₀ hmu0]; linarith [hmu.2]
          · rw [div_lt_iff₀ hmu0]; linarith [hmu1]
        rw [hchar _ hx]
        have hmul : mu * (2 / mu) = 2 := by field_simp [hmu0.ne']
        rw [hmul]
        exact Or.inr ⟨le_rfl, by linarith [hr.1]⟩

/-- The K2 phase set in the partial case, as threshold intervals. -/
theorem k2_set_eq (hq : 1 ≤ q) (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) (hs : s = 2 * (m : ℤ) + 1) :
    {x ∈ Set.Ico (1 : ℝ) 2 | K2 ah aa s q x}
      = (Set.Ico 1 (rOf q m / mantissa ah)
          ∪ Set.Ico (2 / mantissa ah) (2 * rOf q m / mantissa ah))
        ∩ Set.Ico (1 : ℝ) 2 := by
  set mu := mantissa ah with hmu_def
  set r := rOf q m with hr_def
  have hmu : 1 ≤ mu ∧ mu < 2 := mantissa_mem hah
  have hmu0 : 0 < mu := by linarith [hmu.1]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
  constructor
  · rintro ⟨hx, hK⟩
    have h1 : phaseU ah aa s x = m + 1 := by
      have hK' := (k2_iff hq hm1 hm2 hah hratio hx).mp hK
      rcases phaseU_mem hq hm1 hm2 hah hratio hx with h | h <;> omega
    rw [phaseU_eq_m_add_one_iff hq hm1 hm2 hah hratio hs hx] at h1
    refine ⟨?_, hx⟩
    rcases h1 with h | ⟨h2, h3⟩
    · refine Or.inl ⟨hx.1, ?_⟩
      rw [lt_div_iff₀ hmu0]; linarith [h]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [div_le_iff₀ hmu0]; linarith [h2]
      · rw [lt_div_iff₀ hmu0]; linarith [h3]
  · rintro ⟨h | h, hx⟩
    · refine ⟨hx, ?_⟩
      have hlt : x < r / mu := h.2
      rw [lt_div_iff₀ hmu0] at hlt
      have hphase : phaseU ah aa s x = m + 1 :=
        (phaseU_eq_m_add_one_iff hq hm1 hm2 hah hratio hs hx).mpr
          (Or.inl (by linarith [hlt]))
      rw [k2_iff hq hm1 hm2 hah hratio hx]; omega
    · refine ⟨hx, ?_⟩
      have hle : 2 / mu ≤ x := h.1
      rw [div_le_iff₀ hmu0] at hle
      have hlt : x < 2 * r / mu := h.2
      rw [lt_div_iff₀ hmu0] at hlt
      have hphase : phaseU ah aa s x = m + 1 :=
        (phaseU_eq_m_add_one_iff hq hm1 hm2 hah hratio hs hx).mpr
          (Or.inr ⟨by linarith [hle], by linarith [hlt]⟩)
      rw [k2_iff hq hm1 hm2 hah hratio hx]; omega

/-- Exact Lebesgue measure of the K2 phase set in the partial case. -/
theorem k2_volume (hq : 1 ≤ q) (hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q)
    (hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1)) (hah : 0 < ah)
    (hratio : aa / ah = (2 : ℝ) ^ s / (3 : ℝ) ^ q) (hs : s = 2 * (m : ℤ) + 1) :
    MeasureTheory.volume {x ∈ Set.Ico (1 : ℝ) 2 | K2 ah aa s q x}
      = ENNReal.ofReal (if mantissa ah < rOf q m
          then (rOf q m / mantissa ah - 1) + (2 - 2 / mantissa ah)
          else (2 / mantissa ah) * (rOf q m - 1)) := by
  set mu := mantissa ah with hmu_def
  set r := rOf q m with hr_def
  have hmu : 1 ≤ mu ∧ mu < 2 := mantissa_mem hah
  have hr : 1 < r ∧ r < 2 := rOf_mem hm1 hm2
  have hmu0 : 0 < mu := by linarith [hmu.1]
  have hrmu_lt_two : r / mu < 2 := by
    rw [div_lt_iff₀ hmu0]; linarith [hr.2, hmu.1]
  have htwo_mu_gt_one : 1 < 2 / mu := by
    rw [lt_div_iff₀ hmu0]; linarith [hmu.2]
  have hdisj : Disjoint (Set.Ico 1 (r / mu))
      (Set.Ico (2 / mu) (min (2 * r / mu) 2)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hlt : r / mu < 2 / mu := by
      rw [div_lt_iff₀ hmu0, div_mul_cancel₀ 2 hmu0.ne']
      exact hr.2
    linarith [hx.2, hy.1]
  rw [k2_set_eq hq hm1 hm2 hah hratio hs, Set.union_inter_distrib_right,
    Set.Ico_inter_Ico, Set.Ico_inter_Ico,
    max_self, min_eq_left hrmu_lt_two.le, max_eq_left htwo_mu_gt_one.le,
    MeasureTheory.measure_union hdisj measurableSet_Ico,
    Real.volume_Ico, Real.volume_Ico]
  by_cases hcase : mu < r
  · have hmin : min (2 * r / mu) 2 = 2 := by
      apply min_eq_right
      rw [le_div_iff₀ hmu0]; linarith [hcase]
    rw [hmin, if_pos hcase]
    have hp : (0 : ℝ) ≤ r / mu - 1 := by
      have h1 : (1 : ℝ) ≤ r / mu := by
        rw [le_div_iff₀ hmu0]; simpa using hcase.le
      linarith [h1]
    have hq' : (0 : ℝ) ≤ 2 - 2 / mu := by
      have h2 : 2 / mu ≤ 2 := by
        rw [div_le_iff₀ hmu0]; linarith [hmu.1]
      linarith [h2]
    rw [← ENNReal.ofReal_add hp hq']
  · have hmin : min (2 * r / mu) 2 = 2 * r / mu := by
      apply min_eq_left
      rw [div_le_iff₀ hmu0]; linarith [le_of_not_gt hcase]
    rw [hmin, if_neg hcase]
    have hzero : ENNReal.ofReal (r / mu - 1) = 0 := by
      apply ENNReal.ofReal_of_nonpos
      have h1 : r / mu ≤ 1 := by
        rw [div_le_iff₀ hmu0]; simpa using le_of_not_gt hcase
      linarith [h1]
    rw [hzero, zero_add]
    congr 1
    ring


end

/-- (3) Partial-phase pairs exist at every `q ≥ 1`: with `m` such that
`2^m < 3^q < 2^(m+1)`, `alpha_h = 1`, `alpha_a = 2^(2m+1) / 3^q` is K2
at some phase and not at another. No `q`-threshold forces full-phase. -/
theorem partial_at_every_q (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, (2 : ℝ) ^ m < (3 : ℝ) ^ q ∧ (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1) ∧
      (∃ x ∈ Set.Ico (1 : ℝ) 2,
        K2 1 ((2 : ℝ) ^ (2 * (m : ℤ) + 1) / (3 : ℝ) ^ q) (2 * (m : ℤ) + 1) q x) ∧
      (∃ x ∈ Set.Ico (1 : ℝ) 2,
        ¬ K2 1 ((2 : ℝ) ^ (2 * (m : ℤ) + 1) / (3 : ℝ) ^ q) (2 * (m : ℤ) + 1) q x) := by
  have h3qpos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
  have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ q := by
    calc (3 : ℝ) = (3 : ℝ) ^ 1 := by ring
      _ ≤ (3 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
  set k := floorLog2 ((3 : ℝ) ^ q) with hk_def
  have hk1 : 1 ≤ k := by
    by_contra hcon
    push Not at hcon
    have hlt := lt_zpow_floorLog2_succ h3qpos
    have hle : (2 : ℝ) ^ (k + 1) ≤ 2 := by
      have h : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (1 : ℤ) := by
        rw [zpow_two_le_zpow_two_iff]; omega
      simpa using h
    linarith [hlt, hle, h3ge]
  set m := k.toNat with hm_def
  have hkm : (m : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hle : (2 : ℝ) ^ m ≤ (3 : ℝ) ^ q := by
    rw [← zpow_natCast, hkm]
    exact zpow_floorLog2_le h3qpos
  have hlt : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1) := by
    have h := lt_zpow_floorLog2_succ h3qpos
    have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (k + 1) := by
      rw [← zpow_natCast]
      congr 1
      push_cast
      omega
    rw [hpow]
    exact h
  have hne : 2 ^ m ≠ 3 ^ q := by
    intro heq
    have hodd : Odd (3 ^ q) := Odd.pow (by decide)
    by_cases hm0 : m = 0
    · rw [hm0] at heq
      simp at heq
      have h3 : 3 ≤ 3 ^ q := by
        calc 3 = 3 ^ 1 := by ring
          _ ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hq
      omega
    · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have heven : Even (2 ^ m) := ⟨2 ^ (m - 1), by
        have h : m = (m - 1) + 1 := by omega
        conv_lhs => rw [h]
        rw [pow_succ]; ring⟩
      rw [heq] at heven
      exact (Nat.not_even_iff_odd.mpr hodd) heven
  have hm1 : (2 : ℝ) ^ m < (3 : ℝ) ^ q := by
    refine lt_of_le_of_ne hle (fun heq => hne ?_)
    exact_mod_cast heq
  have hm2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (m + 1) := hlt
  set aa : ℝ := (2 : ℝ) ^ (2 * (m : ℤ) + 1) / (3 : ℝ) ^ q with haa_def
  have hah : (0 : ℝ) < 1 := one_pos
  have hratio : aa / 1 = (2 : ℝ) ^ (2 * (m : ℤ) + 1) / (3 : ℝ) ^ q := by
    rw [haa_def, div_one]
  have hexists := exists_phaseU_eq hq hm1 hm2 hah hratio rfl
  obtain ⟨⟨x₁, hx₁, hu₁⟩, ⟨x₂, hx₂, hu₂⟩⟩ := hexists
  refine ⟨m, hm1, hm2, ⟨x₂, hx₂, ?_⟩, ⟨x₁, hx₁, ?_⟩⟩
  · rw [k2_iff hq hm1 hm2 hah hratio hx₂, hu₂]; omega
  · rw [k2_iff hq hm1 hm2 hah hratio hx₁, hu₁]; omega


end CollatzConjecture.K2PhaseTrichotomy
