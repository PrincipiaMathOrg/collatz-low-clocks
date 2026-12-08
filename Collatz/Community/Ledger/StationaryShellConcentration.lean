import Collatz.Ledger.HarmonicShortcut

/-! Finite harmonic maximum principles for actual shortcut-stationary weights. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.StationaryShell

open Finset Function

/-- Exact harmonic forms of the even and odd stationary transport laws. -/
def HarmonicStationary (p : ℕ → ℝ) : Prop :=
  (∀ n, p (2 * n) = p n) ∧
  (∀ n, Odd n → p n / (n : ℝ) = (3 / 2 : ℝ) *
    (p (shortcutStep n) / (shortcutStep n : ℝ)))

noncomputable def z (n : ℕ) : ℝ := (n : ℝ) + 8 * Real.sqrt n

noncomputable def supportedShell (p : ℕ → ℝ) (U : ℕ) : Finset ℕ :=
  (Ioc (U / 4) U).filter (fun n => 0 < p n)

theorem z_zero : z 0 = 0 := by simp [z]

theorem z_pos {n : ℕ} (hn : 0 < n) : 0 < z n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp [z]
  positivity

theorem z_mono {a b : ℕ} (h : a ≤ b) : z a ≤ z b := by
  dsimp [z]
  exact add_le_add (by exact_mod_cast h)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast h)) (by norm_num))

theorem z_le_three_mul {n : ℕ} (hn : 16 ≤ n) : z n ≤ 3 * n := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hr := Real.sqrt_nonneg (n : ℝ)
  have h4 : (4 : ℝ) ≤ Real.sqrt n := by nlinarith
  dsimp [z]
  nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 4)]

/-- A strict finite barrier for the two exact stationary image cutoffs. -/
theorem z_strict_step {n : ℕ} (hn : 16 ≤ n) :
    z (n / 2) + z ((3 * n + 1) / 2) + 1 / 2 ≤ 2 * z n := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlN : 2 * (n / 2) ≤ n := by omega
  have hrN : 2 * ((3 * n + 1) / 2) ≤ 3 * n + 1 := by omega
  have hl : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast hlN
  have hr : (2 : ℝ) * ((3 * n + 1) / 2 : ℕ) ≤ 3 * n + 1 := by exact_mod_cast hrN
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hsql := Real.sq_sqrt (Nat.cast_nonneg (n / 2) : (0 : ℝ) ≤ (n / 2 : ℕ))
  have hsqr := Real.sq_sqrt
    (Nat.cast_nonneg ((3 * n + 1) / 2) : (0 : ℝ) ≤ ((3 * n + 1) / 2 : ℕ))
  have hroot := Real.sqrt_nonneg (n : ℝ)
  have hrootl := Real.sqrt_nonneg (n / 2 : ℕ)
  have hrootr := Real.sqrt_nonneg ((3 * n + 1) / 2 : ℕ)
  have h4 : (4 : ℝ) ≤ Real.sqrt n := by nlinarith
  have hleft : 7 * Real.sqrt (n / 2 : ℕ) ≤ 5 * Real.sqrt n := by nlinarith
  have hright : 4 * Real.sqrt ((3 * n + 1) / 2 : ℕ) ≤ 5 * Real.sqrt n := by
    nlinarith
  dsimp [z]
  nlinarith

theorem z_half_gap (n : ℕ) : (n : ℝ) / 2 ≤ z n - z (n / 2) := by
  have hd : 2 * (n / 2) ≤ n := by omega
  have hdR : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast hd
  have hr := Real.sqrt_le_sqrt (show ((n / 2 : ℕ) : ℝ) ≤ n by exact_mod_cast (show n / 2 ≤ n by omega))
  dsimp [z]
  linarith

theorem harmonic_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (N : ℕ) :
    0 ≤ harmonicSum p N := by
  exact sum_nonneg (fun n _ => div_nonneg (hp n) (Nat.cast_nonneg n))

theorem harmonic_zero (p : ℕ → ℝ) : harmonicSum p 0 = 0 := by simp [harmonicSum]

theorem harmonic_below_min {p : ℕ → ℝ} {a N : ℕ}
    (hmin : ∀ n, 0 < n → n < a → p n = 0) (hN : N < a) :
    harmonicSum p N = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  rw [hmin n (by omega) (by omega), zero_div]

theorem term_le_harmonic {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) {a : ℕ} (ha : 0 < a) :
    p a / (a : ℝ) ≤ harmonicSum p a := by
  unfold harmonicSum
  apply single_le_sum (f := fun n : ℕ => p n / (n : ℝ))
  · intro n _
    exact div_nonneg (hp n) (Nat.cast_nonneg n)
  · exact mem_Icc.mpr ⟨ha, le_rfl⟩

/-- Full finite transport, with every inverse image and cutoff derived exactly. -/
theorem harmonic_transport {p : ℕ → ℝ} (hp : HarmonicStationary p) (N : ℕ) :
    harmonicSum p N = (1 / 2 : ℝ) * harmonicSum p (N / 2) +
      (3 / 2 : ℝ) * harmonicResidueTwoSum p ((3 * N + 1) / 2) := by
  unfold harmonicSum harmonicResidueTwoSum
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) Even
    (fun n => p n / (n : ℝ)), mul_sum, mul_sum]
  congr 1
  · apply sum_bij (fun n _ => n / 2)
    · intro n hn
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn
      simp only [mem_Icc]
      omega
    · intro n hn y hy h
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn hy
      omega
    · intro y hy
      simp only [mem_Icc] at hy
      exact ⟨2 * y, by simp only [mem_filter, mem_Icc, Nat.even_iff]; omega, by omega⟩
    · intro n hn
      have hEven := Nat.even_iff.mp (mem_filter.mp hn).2
      have heq : n = 2 * (n / 2) := by omega
      nth_rw 1 [heq]
      rw [hp.1]
      have hcast : (n : ℝ) = 2 * (n / 2 : ℕ) := by exact_mod_cast heq
      rw [hcast]
      field_simp
  · apply sum_bij (fun n _ => (3 * n + 1) / 2)
    · intro n hn
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn ⊢
      omega
    · intro n hn y hy h
      omega
    · intro y hy
      simp only [mem_filter, mem_Icc] at hy
      exact ⟨(2 * y - 1) / 3,
        by simp only [mem_filter, mem_Icc, Nat.even_iff]; omega, by omega⟩
    · intro n hn
      have ho : Odd n := Nat.not_even_iff_odd.mp (mem_filter.mp hn).2
      simpa only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)] using hp.2 n ho

theorem harmonic_submean {p : ℕ → ℝ} (hp : HarmonicStationary p)
    {N U : ℕ} (hN : (3 * N + 1) / 2 ≤ U)
    (hC : ∀ X ≤ U, harmonicResidueContrast p X ≤ 0) :
    2 * harmonicSum p N ≤ harmonicSum p (N / 2) +
      harmonicSum p ((3 * N + 1) / 2) := by
  have ht := harmonic_transport hp N
  have hc := hC _ hN
  unfold harmonicResidueContrast at hc
  linarith

end CollatzConjecture.StationaryShell

namespace CollatzConjecture.StationaryShell

open Finset

/-- A genuine finite maximizer is forced into the upper half of the window. -/
theorem exists_high_maximizer {p : ℕ → ℝ} {a U : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hp : HarmonicStationary p)
    (ha : 16 ≤ a) (hpa : 0 < p a)
    (hmin : ∀ n, 0 < n → n < a → p n = 0)
    (hU : a ≤ U) (hC : ∀ X ≤ U, harmonicResidueContrast p X ≤ 0) :
    ∃ x : ℕ, ∃ M : ℝ, a ≤ x ∧ x ≤ U ∧ U ≤ 2 * x ∧ 0 < M ∧
      harmonicSum p x = M * z x ∧
      (∀ n ≤ U, harmonicSum p n ≤ M * z n) ∧ p a ≤ 3 * M * (a : ℝ) ^ 2 := by
  classical
  obtain ⟨x, hx, hmax⟩ := (range (U + 1)).exists_max_image
    (fun n => harmonicSum p n / z n) (by exact ⟨0, by simp⟩)
  have hxU : x ≤ U := by simpa only [mem_range, Nat.lt_succ_iff] using hx
  let M := harmonicSum p x / z x
  have hmax' (n : ℕ) (hn : n ≤ U) : harmonicSum p n / z n ≤ M :=
    hmax n (mem_range.mpr (by omega))
  have ha0 : 0 < a := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha0
  have hHapos : 0 < harmonicSum p a :=
    (div_pos hpa haR).trans_le (term_le_harmonic (fun n => (hbound n).1) ha0)
  have hM : 0 < M := (div_pos hHapos (z_pos ha0)).trans_le (hmax' a hU)
  have hax : a ≤ x := by
    by_contra h
    have hz := harmonic_below_min hmin (show x < a by omega)
    have hM0 : M = 0 := by dsimp [M]; rw [hz, zero_div]
    linarith
  have hx0 : 0 < x := by omega
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hzx : 0 < z x := z_pos hx0
  have heq : harmonicSum p x = M * z x := by
    dsimp [M]
    exact (div_mul_cancel₀ _ hzx.ne').symm
  have hdom (n : ℕ) (hn : n ≤ U) : harmonicSum p n ≤ M * z n := by
    by_cases hn0 : n = 0
    · simp only [hn0, harmonic_zero, z_zero, mul_zero, le_refl]
    · exact (div_le_iff₀ (z_pos (by omega : 0 < n))).mp (hmax' n hn)
  have hhigh : U ≤ 2 * x := by
    by_contra h
    have hy : (3 * x + 1) / 2 ≤ U := by omega
    have hstep := harmonic_submean hp hy hC
    have hleft := hdom (x / 2) (by omega)
    have hright := hdom ((3 * x + 1) / 2) hy
    have hw := mul_le_mul_of_nonneg_left (z_strict_step (show 16 ≤ x by omega)) hM.le
    rw [heq] at hstep
    nlinarith
  have hbase : p a ≤ 3 * M * (a : ℝ) ^ 2 := by
    have hval := (term_le_harmonic (fun n => (hbound n).1) ha0).trans (hdom a hU)
    have hval' := (div_le_iff₀ haR).mp hval
    calc
      p a ≤ (M * z a) * a := hval'
      _ = (M * a) * z a := by ring
      _ ≤ (M * a) * (3 * a) :=
        mul_le_mul_of_nonneg_left (z_le_three_mul ha) (mul_nonneg hM.le haR.le)
      _ = 3 * M * (a : ℝ) ^ 2 := by ring
  exact ⟨x, M, hax, hxU, hhigh, hM, heq, hdom, hbase⟩

theorem harmonic_half_shell (p : ℕ → ℝ) (x : ℕ) :
    harmonicSum p x = harmonicSum p (x / 2) +
      ∑ n ∈ Ioc (x / 2) x, p n / (n : ℝ) := by
  have heq : Icc 1 x = Icc 1 (x / 2) ∪ Ioc (x / 2) x := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (x / 2)) (Ioc (x / 2) x) := by
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨_, h1⟩ := mem_Icc.mp hn
    obtain ⟨h2, _⟩ := mem_Ioc.mp hm
    omega
  unfold harmonicSum
  rw [heq, sum_union hd]

/-- The maximum forces an explicit population of actual supported starts. -/
theorem quadratic_shell_count {p : ℕ → ℝ} {a U : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hp : HarmonicStationary p)
    (ha : 16 ≤ a) (hpa : 0 < p a)
    (hmin : ∀ n, 0 < n → n < a → p n = 0)
    (hU : a ≤ U) (hC : ∀ X ≤ U, harmonicResidueContrast p X ≤ 0) :
    p a * (U : ℝ) ^ 2 ≤ 48 * (a : ℝ) ^ 2 * (supportedShell p U).card := by
  classical
  obtain ⟨x, M, hax, hxU, hhigh, hM, heq, hdom, hbase⟩ :=
    exists_high_maximizer hbound hp ha hpa hmin hU hC
  have hx0 : 0 < x := by omega
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  let S := (Ioc (x / 2) x).filter (fun n => 0 < p n)
  have hfilter : (∑ n ∈ S, p n / (n : ℝ)) =
      ∑ n ∈ Ioc (x / 2) x, p n / (n : ℝ) := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have hnot' : ¬ 0 < p n := by
      intro h
      exact hnot (mem_filter.mpr ⟨hn, h⟩)
    have hp0 : p n = 0 := by linarith [(hbound n).1]
    rw [hp0, zero_div]
  have hlower : M * (x : ℝ) / 2 ≤ ∑ n ∈ S, p n / (n : ℝ) := by
    have hhalf := hdom (x / 2) (by omega)
    have hweight := mul_le_mul_of_nonneg_left (z_half_gap x) hM.le
    have hsum := harmonic_half_shell p x
    rw [← hfilter] at hsum
    rw [heq] at hsum
    nlinarith
  have hupper : (∑ n ∈ S, p n / (n : ℝ)) ≤ (S.card : ℝ) * (2 / (x : ℝ)) := by
    calc
      _ ≤ ∑ _n ∈ S, (2 / (x : ℝ)) := by
        apply sum_le_sum
        intro n hn
        have hnx := (mem_filter.mp hn).1
        have hni := mem_Ioc.mp hnx
        have hn0 : 0 < n := by omega
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
        have hnxR : (x : ℝ) ≤ 2 * n := by exact_mod_cast (show x ≤ 2 * n by omega)
        apply (div_le_div_iff₀ hnR hxR).mpr
        nlinarith [(hbound n).2]
      _ = _ := by simp
  have hprod := mul_le_mul_of_nonneg_right (hlower.trans hupper) hxR.le
  have hcancel : (S.card : ℝ) * (2 / (x : ℝ)) * x = 2 * S.card := by
    field_simp
  rw [hcancel] at hprod
  have hcount : M * (x : ℝ) ^ 2 ≤ 4 * (S.card : ℝ) := by nlinarith
  have hsub : S ⊆ supportedShell p U := by
    intro n hn
    obtain ⟨hni, hpn⟩ := mem_filter.mp hn
    obtain ⟨hnl, hnr⟩ := mem_Ioc.mp hni
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpn⟩
  have hcard : (S.card : ℝ) ≤ (supportedShell p U).card := by
    exact_mod_cast card_le_card hsub
  have hcount' : M * (x : ℝ) ^ 2 ≤ 4 * ((supportedShell p U).card : ℝ) := by
    linarith
  have hUR : (U : ℝ) ≤ 2 * x := by exact_mod_cast hhigh
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have hUSq : (U : ℝ) ^ 2 ≤ 4 * (x : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hUR)
      (show 0 ≤ 2 * (x : ℝ) + U by positivity)]
  calc
    p a * (U : ℝ) ^ 2 ≤ (3 * M * (a : ℝ) ^ 2) * (U : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
    _ ≤ (3 * M * (a : ℝ) ^ 2) * (4 * (x : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hUSq (by positivity)
    _ = (12 * (a : ℝ) ^ 2) * (M * (x : ℝ) ^ 2) := by ring
    _ ≤ (12 * (a : ℝ) ^ 2) * (4 * ((supportedShell p U).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount' (by positivity)
    _ = _ := by ring

/-- Every nonzero stationary profile forces positive contrast at a bounded cutoff. -/
theorem exists_positive_cutoff {p : ℕ → ℝ} {a : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hp : HarmonicStationary p)
    (ha : 16 ≤ a) (hpa : 0 < p a)
    (hmin : ∀ n, 0 < n → n < a → p n = 0) :
    ∃ X : ℕ, X ≤ ⌈96 * (a : ℝ) ^ 2 / p a⌉₊ ∧ 0 < harmonicResidueContrast p X := by
  classical
  let U := ⌈96 * (a : ℝ) ^ 2 / p a⌉₊
  have hceil := Nat.le_ceil (96 * (a : ℝ) ^ 2 / p a)
  have hpU : 96 * (a : ℝ) ^ 2 ≤ p a * U := by
    have h := (div_le_iff₀ hpa).mp hceil
    nlinarith
  have hU : a ≤ U := by
    have haR : (16 : ℝ) ≤ a := by exact_mod_cast ha
    have hpU' : p a * (U : ℝ) ≤ U :=
      mul_le_of_le_one_left (Nat.cast_nonneg U) (hbound a).2
    have hreal : (a : ℝ) ≤ U := by nlinarith
    exact_mod_cast hreal
  by_contra h
  have hC : ∀ X ≤ U, harmonicResidueContrast p X ≤ 0 := by
    intro X hX
    exact le_of_not_gt (fun hc => h ⟨X, hX, hc⟩)
  have hq := quadratic_shell_count hbound hp ha hpa hmin hU hC
  have hcardNat : (supportedShell p U).card ≤ U := by
    calc
      _ ≤ (Ioc (U / 4) U).card := card_filter_le _ _
      _ = U - U / 4 := by simp
      _ ≤ U := Nat.sub_le _ _
  have hcard : ((supportedShell p U).card : ℝ) ≤ U := by exact_mod_cast hcardNat
  have hq' : p a * (U : ℝ) ^ 2 ≤ 48 * (a : ℝ) ^ 2 * U :=
    hq.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  have hUpos : (0 : ℝ) < U := by
    exact_mod_cast (show 0 < U by omega)
  have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hmul := mul_le_mul_of_nonneg_right hpU hUpos.le
  nlinarith [sq_pos_of_pos hap]

end CollatzConjecture.StationaryShell
