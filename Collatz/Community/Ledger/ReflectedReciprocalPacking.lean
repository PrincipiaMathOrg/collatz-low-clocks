import Collatz.Ledger.ShortcutOddCountMoment

/-!
# Uniform reciprocal packing for reflected terminal paths
The reflected map is verified directly. The main results apply to actual
finite first-hit paths and remove the path-length loss in their clock costs.
-/

set_option maxHeartbeats 3000000


/-! Exact parity moments and homogeneous bounds for the positive `3n-1` shortcut. -/

namespace CollatzConjecture.ReflectedCollatz

open Function Finset

def step (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n - 1) / 2

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddCount k (step n) + if Even n then 0 else 1

@[simp] theorem step_one : step 1 = 1 := by norm_num [step]

@[simp] theorem step_double (n : ℕ) : step (2 * n) = n := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  rw [step, ite_eq_left he]
  omega

theorem step_of_odd {n : ℕ} (hn : ¬Even n) : step n = (3 * n - 1) / 2 := by
  rw [step, ite_eq_right hn]

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  by_cases he : Even n
  · simp only [step, ite_eq_left he]
    rw [Nat.even_iff] at he
    omega
  · simp only [step, ite_eq_right he]
    omega

theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < step^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => simpa only [iterate_succ_apply'] using step_pos ih

theorem oddCount_le (k n : ℕ) : oddCount k n ≤ k := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    have h := ih (step n)
    rw [oddCount]
    split_ifs <;> omega

private theorem step_mul_le (n : ℕ) :
    2 * step n ≤ (if Even n then 1 else 3) * n := by
  by_cases he : Even n
  · simp only [step, ite_eq_left he, one_mul]
    omega
  · simp only [step, ite_eq_right he]
    omega

/-- The negative affine correction only lowers the homogeneous trajectory. -/
theorem iterate_homogeneous_le (k n : ℕ) :
    2 ^ k * step^[k] n ≤ 3 ^ oddCount k n * n := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    let c : ℕ := if Even n then 1 else 3
    have hs : 2 * step n ≤ c * n := step_mul_le n
    calc
      2 ^ (k + 1) * step^[k + 1] n =
          2 * (2 ^ k * step^[k] (step n)) := by
        rw [pow_succ, iterate_succ_apply]
        ring
      _ ≤ 2 * (3 ^ oddCount k (step n) * step n) := Nat.mul_le_mul_left _ (ih _)
      _ = 3 ^ oddCount k (step n) * (2 * step n) := by ring
      _ ≤ 3 ^ oddCount k (step n) * (c * n) := Nat.mul_le_mul_left _ hs
      _ = 3 ^ oddCount (k + 1) n * n := by
        dsimp only [c]
        rw [oddCount]
        split_ifs <;> simp [pow_succ, Nat.mul_assoc]

/-- All finite reflected parity words depend only on the initial dyadic residue. -/
theorem oddCount_add_pow (h n q : ℕ) :
    oddCount h (n + 2 ^ h * q) = oddCount h n := by
  induction h generalizing n q with
  | zero => simp [oddCount]
  | succ h ih =>
    have hp : 2 ^ (h + 1) * q = 2 * (2 ^ h * q) := by ring
    have hpar : Even (n + 2 ^ (h + 1) * q) ↔ Even n := by
      rw [Nat.even_iff, Nat.even_iff, hp]
      omega
    by_cases he : Even n
    · have he' : Even (n + 2 ^ (h + 1) * q) := hpar.mpr he
      have hs : step (n + 2 ^ (h + 1) * q) = step n + 2 ^ h * q := by
        simp only [step, ite_eq_left he, ite_eq_left he']
        rw [hp]
        omega
      simp only [oddCount, ite_eq_left he, ite_eq_left he', hs, ih]
    · have he' : ¬Even (n + 2 ^ (h + 1) * q) := fun hn => he (hpar.mp hn)
      have hs : step (n + 2 ^ (h + 1) * q) = step n + 2 ^ h * (3 * q) := by
        simp only [step, ite_eq_right he, ite_eq_right he']
        rw [hp, show 2 ^ h * (3 * q) = 3 * (2 ^ h * q) by ring]
        rw [Nat.even_iff] at he
        omega
      simp only [oddCount, ite_eq_right he, ite_eq_right he', hs, ih]

theorem oddCount_mod_pow (h n : ℕ) : oddCount h (n % 2 ^ h) = oddCount h n := by
  have he := oddCount_add_pow h (n % 2 ^ h) (n / 2 ^ h)
  rw [Nat.mod_add_div] at he
  exact he.symm

private theorem sum_range_twice {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ range (2 * n), f i) = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih]
    ac_rfl

private theorem sum_range_odd_affine {R : Type*} [AddCommMonoid R] (f : ℕ → R) (h : ℕ) :
    (∑ i ∈ range (2 ^ h), f ((3 * i + 1) % 2 ^ h)) = ∑ i ∈ range (2 ^ h), f i := by
  let e (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
    ⟨(3 * (i : ℕ) + 1) % 2 ^ h, Nat.mod_lt _ (by positivity)⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hmod : Nat.ModEq (2 ^ h) (3 * (x : ℕ) + 1) (3 * (y : ℕ) + 1) :=
      congrArg Fin.val hxy
    have hcop : Nat.Coprime (2 ^ h) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
    have heq := (Nat.ModEq.add_right_cancel' 1 hmod).cancel_left_of_coprime hcop
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
      using heq)
  let E := Equiv.ofBijective e ((Finite.injective_iff_bijective).1 hi)
  let g (i : ℕ) := f ((3 * i + 1) % 2 ^ h)
  have hsum : (∑ i : Fin (2 ^ h), g (i : ℕ)) =
      ∑ i : Fin (2 ^ h), f (i : ℕ) :=
    Equiv.sum_comp E (fun i : Fin (2 ^ h) => f i)
  simpa only [Fin.sum_univ_eq_sum_range] using hsum

private theorem sum_oddCount_pow_range {R : Type*} [CommSemiring R] (a : R) (h : ℕ) :
    (∑ n ∈ range (2 ^ h), a ^ oddCount h n) = (1 + a) ^ h := by
  induction h with
  | zero => simp [oddCount]
  | succ h ih =>
    have he (n : ℕ) : oddCount (h + 1) (2 * n) = oddCount h n := by
      have hen : Even (2 * n) := ⟨n, by omega⟩
      have ht : step (2 * n) = n := by rw [step, ite_eq_left hen]; omega
      simp [oddCount, hen, ht]
    have ho (n : ℕ) : oddCount (h + 1) (2 * n + 1) =
        oddCount h ((3 * n + 1) % 2 ^ h) + 1 := by
      have hon : ¬Even (2 * n + 1) := by rw [Nat.even_iff]; omega
      have ht : step (2 * n + 1) = 3 * n + 1 := by
        rw [step, ite_eq_right hon]
        omega
      simp [oddCount, hon, ht, oddCount_mod_pow]
    rw [show (2 : ℕ) ^ (h + 1) = 2 * 2 ^ h by ring, sum_range_twice, sum_add_distrib]
    have hsum := sum_range_odd_affine (fun n => a ^ oddCount h n) h
    simp only [he, ho, pow_succ, ← sum_mul, ih]
    rw [hsum, ih]
    ring

/-- Every complete collection of dyadic blocks has the exact fair-binary moment. -/
theorem sum_oddCount_pow_dyadic {R : Type*} [CommSemiring R] (a : R)
    (h blocks : ℕ) :
    (∑ n ∈ range (2 ^ h * blocks), a ^ oddCount h n) = blocks • (1 + a) ^ h := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul, ← sum_oddCount_pow_range a h]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [Nat.add_comm, oddCount_add_pow]

/-- A rational moment gives an exponentially sparse high-odd-count set at every usable scale. -/
theorem oddCount_high_card_le (L m : ℕ) (h : 5 * m ≤ L) :
    (((range (2 ^ L)).filter (fun n => 3 * m < oddCount (5 * m) n)).card : ℝ) ≤
      (2 : ℝ) ^ L * (3125 / 3456 : ℝ) ^ m := by
  let all := range ((2 : ℕ) ^ L)
  let rare := all.filter (fun n => 3 * m < oddCount (5 * m) n)
  let a : ℝ := 3 / 2
  have ha : 1 ≤ a := by norm_num [a]
  have hp : 0 < a ^ (3 * m) := by dsimp [a]; positivity
  change (rare.card : ℝ) ≤ (2 : ℝ) ^ L * (3125 / 3456 : ℝ) ^ m
  apply le_of_mul_le_mul_right _ hp
  calc
    (rare.card : ℝ) * a ^ (3 * m) = ∑ n ∈ rare, a ^ (3 * m) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ rare, a ^ oddCount (5 * m) n := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_right₀ ha (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ all, a ^ oddCount (5 * m) n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (2 : ℝ) ^ (L - 5 * m) * (1 + a) ^ (5 * m) := by
      have hpow : (2 : ℕ) ^ L = 2 ^ (5 * m) * 2 ^ (L - 5 * m) := by
        rw [← pow_add]
        congr 1
        omega
      unfold all
      rw [hpow, sum_oddCount_pow_dyadic, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ L * (3125 / 3456 : ℝ) ^ m * a ^ (3 * m) := by
      have hsplit : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 5 * m) * (2 : ℝ) ^ (5 * m) := by
        rw [← pow_add]
        congr 1
        omega
      have hfactor : (1 + a) ^ (5 * m) =
          (2 : ℝ) ^ (5 * m) * (3125 / 3456 : ℝ) ^ m * a ^ (3 * m) := by
        simp only [a, pow_mul, ← mul_pow]
        norm_num
      rw [hsplit]
      rw [hfactor]
      ring

end CollatzConjecture.ReflectedCollatz

namespace CollatzConjecture.ReflectedPacking

open Function Finset

/-- A first-hit orbit is injective through its terminal clock. -/
theorem first_hit_injOn {f : ℕ → ℕ} {n R z : ℕ}
    (hend : f^[R] n = z) (hfirst : ∀ j < R, f^[j] n ≠ z) :
    Set.InjOn (fun j => f^[j] n) (Set.Iio (R + 1)) := by
  intro a ha b hb hab
  have haR : a ≤ R := by simpa only [Set.mem_Iio, Nat.lt_succ_iff] using ha
  have hbR : b ≤ R := by simpa only [Set.mem_Iio, Nat.lt_succ_iff] using hb
  have hnot (i j : ℕ) (hj : j ≤ R) (hij : i < j)
      (he : f^[i] n = f^[j] n) : False := by
    have h := congrArg (fun v => f^[R - j] v) he
    rw [← iterate_add_apply, ← iterate_add_apply] at h
    have hclock : R - j + j = R := by omega
    rw [hclock, hend] at h
    exact hfirst (R - j + i) (by omega) h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hnot a b hbR h hab
  · exact hnot b a haR h hab.symm

/-- Compress all good states except at most K terminal positions. -/
theorem finite_path_count_of_compression
    (x : ℕ → ℕ) (R K N : ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    (V W : ℝ) (hV : 0 ≤ V)
    (hinj : Set.InjOn x (Set.Iio (R + 1)))
    (hpos : ∀ j ≤ R, 0 < x j)
    (hgood : ∀ j < R, x j < N → ¬bad (x j) →
      j + K < R → (x (j + K) : ℝ) ≤ V)
    (htail : (((range N).filter bad).card : ℝ) ≤ W) :
    (((range R).filter (fun j => x j < N)).card : ℝ) ≤ K + W + V := by
  let S := (range R).filter (fun j => x j < N)
  let B := S.filter (fun j => bad (x j))
  let G := S.filter (fun j => ¬bad (x j))
  let E := G.filter (fun j => j + K < R)
  let L := G.filter (fun j => ¬j + K < R)
  have hS (j : ℕ) (hj : j ∈ S) : j < R ∧ x j < N := by
    exact ⟨mem_range.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
  have hbad : (B.card : ℝ) ≤ W := by
    have hc : B.card ≤ ((range N).filter bad).card := by
      apply card_le_card_of_injOn x
      · intro j hj
        obtain ⟨hjS, hjbad⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr (hS j hjS).2, hjbad⟩
      · intro a ha b hb hab
        exact hinj (by have := (hS a (mem_filter.mp ha).1).1; simp only [Set.mem_Iio]; omega)
          (by have := (hS b (mem_filter.mp hb).1).1; simp only [Set.mem_Iio]; omega) hab
    exact (Nat.cast_le.mpr hc).trans htail
  have hearly : (E.card : ℝ) ≤ V := by
    have hc : E.card ≤ (range ⌊V⌋₊).card := by
      apply card_le_card_of_injOn (fun j => x (j + K) - 1)
      · intro j hj
        obtain ⟨hjG, hjK⟩ := mem_filter.mp hj
        obtain ⟨hjS, hjbad⟩ := mem_filter.mp hjG
        have hbound := hgood j (hS j hjS).1 (hS j hjS).2 hjbad hjK
        have hfloor : x (j + K) ≤ ⌊V⌋₊ := Nat.le_floor hbound
        have hp := hpos (j + K) (by omega)
        apply mem_range.mpr
        change x (j + K) - 1 < ⌊V⌋₊
        omega
      · intro a ha b hb hab
        change x (a + K) - 1 = x (b + K) - 1 at hab
        have haK : a + K < R := (mem_filter.mp ha).2
        have hbK : b + K < R := (mem_filter.mp hb).2
        have hpa := hpos (a + K) (by omega)
        have hpb := hpos (b + K) (by omega)
        have he : x (a + K) = x (b + K) := by omega
        have hc := hinj (by simp only [Set.mem_Iio]; omega)
          (by simp only [Set.mem_Iio]; omega) he
        omega
    rw [card_range] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hV)
  have hlate : L.card ≤ K := by
    have hc : L.card ≤ (range K).card := by
      apply card_le_card_of_injOn (fun j => R - 1 - j)
      · intro j hj
        obtain ⟨hjG, hjK⟩ := mem_filter.mp hj
        have hjR := (hS j (mem_filter.mp hjG).1).1
        apply mem_range.mpr
        change R - 1 - j < K
        omega
      · intro a ha b hb hab
        change R - 1 - a = R - 1 - b at hab
        have haR := (hS a (mem_filter.mp (mem_filter.mp ha).1).1).1
        have hbR := (hS b (mem_filter.mp (mem_filter.mp hb).1).1).1
        omega
    simpa only [card_range] using hc
  have hBG : B.card + G.card = S.card := card_filter_add_card_filter_not _
  have hEL : E.card + L.card = G.card := card_filter_add_card_filter_not _
  have hBGR : (B.card : ℝ) + G.card = S.card := by exact_mod_cast hBG
  have hELR : (E.card : ℝ) + L.card = G.card := by exact_mod_cast hEL
  have hlateR : (L.card : ℝ) ≤ K := by exact_mod_cast hlate
  change (S.card : ℝ) ≤ _
  linarith

end CollatzConjecture.ReflectedPacking

namespace CollatzConjecture.ReflectedCollatz

open Function Finset

/-- A uniform source cutoff bound for the actual finite reflected first-hit path. -/
theorem first_hit_count_bound (n R L : ℕ) (hn : 0 < n)
    (hend : step^[R] n = 1) (hfirst : ∀ j < R, step^[j] n ≠ 1) :
    (((range R).filter (fun j => step^[j] n < 2 ^ L)).card : ℝ) ≤
      ((5 * (L / 5) : ℕ) : ℝ) +
        (2 : ℝ) ^ L * (2 * (3125 / 3456 : ℝ) ^ (L / 5)) := by
  let m := L / 5
  let K := 5 * m
  let N := (2 : ℕ) ^ L
  let x := fun j : ℕ => step^[j] n
  let V := (2 : ℝ) ^ L * (27 / 32 : ℝ) ^ m
  let W := (2 : ℝ) ^ L * (3125 / 3456 : ℝ) ^ m
  have hK : 5 * m ≤ L := by dsimp [m]; omega
  have hlow (v : ℕ) (hv : v < N) (hg : ¬3 * m < oddCount K v) :
      (step^[K] v : ℝ) ≤ V := by
    have hb : (2 : ℝ) ^ K * (step^[K] v : ℝ) ≤
        (3 : ℝ) ^ oddCount K v * v := by exact_mod_cast iterate_homogeneous_le K v
    have hcount : oddCount K v ≤ 3 * m := by omega
    have hslope : (3 : ℝ) ^ oddCount K v ≤ 3 ^ (3 * m) :=
      pow_le_pow_right₀ (by norm_num) hcount
    have hvR : (v : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.le_of_lt hv : v ≤ 2 ^ L)
    calc
      (step^[K] v : ℝ) ≤ (3 : ℝ) ^ oddCount K v * v / (2 : ℝ) ^ K := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ K)).2
        simpa only [mul_comm] using hb
      _ ≤ (3 : ℝ) ^ (3 * m) * (2 : ℝ) ^ L / (2 : ℝ) ^ K := by gcongr
      _ = (2 : ℝ) ^ L * ((3 : ℝ) ^ (3 * m) / (2 : ℝ) ^ (5 * m)) := by
        dsimp [K]
        ring
      _ = V := by
        dsimp [V]
        rw [pow_mul (3 : ℝ) 3 m, pow_mul (2 : ℝ) 5 m, ← div_pow]
        norm_num
  have htail : (((range N).filter (fun v => 3 * m < oddCount K v)).card : ℝ) ≤ W := by
    simpa only [N, K, W] using oddCount_high_card_le L m hK
  have hcount := ReflectedPacking.finite_path_count_of_compression
    x R K N (fun v => 3 * m < oddCount K v) V W (by dsimp [V]; positivity)
    (ReflectedPacking.first_hit_injOn hend hfirst)
    (fun j _ => iterate_pos hn j)
    (fun j _ hv hg _ => by
      change (step^[j + K] n : ℝ) ≤ V
      rw [Nat.add_comm j K, iterate_add_apply]
      exact hlow (x j) hv hg) htail
  have hratio : (27 / 32 : ℝ) ^ m ≤ (3125 / 3456 : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hVW : V ≤ W := by
    dsimp only [V, W]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  change (((range R).filter (fun j => x j < N)).card : ℝ) ≤ _
  calc
    _ ≤ (K : ℝ) + W + V := hcount
    _ ≤ (K : ℝ) + W + W := by
      linarith only [hVW]
    _ = _ := by simp only [K, W, m, Nat.cast_mul, Nat.cast_ofNat]; ring

end CollatzConjecture.ReflectedCollatz

/-! Finite dyadic summation for the HV04 reciprocal packing estimate.

The final constant 128 is deliberately generous. The proof below obtains 467/4
from a single comparison with the geometric ratio 50/51; this avoids infinite
series and fifth-root estimates altogether.
-/

namespace CollatzConjecture.DyadicPacking

open Finset

noncomputable def decay : ℝ := 3125 / 3456
noncomputable def comparisonRatio : ℝ := 50 / 51

theorem decay_nonneg : 0 ≤ decay := by norm_num [decay]
theorem comparisonRatio_nonneg : 0 ≤ comparisonRatio := by norm_num [comparisonRatio]

/-- The blockwise decay is dominated by 9/8 times an ordinary geometric sequence. -/
theorem decay_div_five_le (L : ℕ) :
    decay ^ (L / 5) ≤ (9 / 8 : ℝ) * comparisonRatio ^ L := by
  let q := L / 5
  have hbase : decay ≤ comparisonRatio ^ 5 := by norm_num [decay, comparisonRatio]
  have hp : decay ^ q ≤ (comparisonRatio ^ 5) ^ q :=
    pow_le_pow_left₀ decay_nonneg hbase q
  have hbudget : L ≤ 5 * q + 4 := by dsimp [q]; omega
  have hpowone : ∀ d : ℕ, comparisonRatio ^ d ≤ 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ]
      have hnonneg := pow_nonneg comparisonRatio_nonneg d
      norm_num [comparisonRatio] at *
      nlinarith
  have htail : comparisonRatio ^ (5 * q + 4) ≤ comparisonRatio ^ L := by
    calc
      _ = comparisonRatio ^ L * comparisonRatio ^ (5 * q + 4 - L) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ comparisonRatio ^ L * 1 :=
        mul_le_mul_of_nonneg_left (hpowone _) (pow_nonneg comparisonRatio_nonneg _)
      _ = _ := mul_one _
  have hsmall : decay ^ q * comparisonRatio ^ 4 ≤ comparisonRatio ^ L := by
    calc
      _ ≤ (comparisonRatio ^ 5) ^ q * comparisonRatio ^ 4 :=
        mul_le_mul_of_nonneg_right hp (pow_nonneg comparisonRatio_nonneg _)
      _ = comparisonRatio ^ (5 * q + 4) := by rw [← pow_mul, pow_add]
      _ ≤ _ := htail
  have hfour : (8 / 9 : ℝ) ≤ comparisonRatio ^ 4 := by norm_num [comparisonRatio]
  have hnonneg := pow_nonneg decay_nonneg q
  change decay ^ q ≤ (9 / 8 : ℝ) * comparisonRatio ^ L
  nlinarith

theorem finite_half_weight_identity (N : ℕ) :
    (∑ L ∈ range N, (L : ℝ) / (2 : ℝ) ^ L) +
      (2 * (N : ℝ) + 2) / (2 : ℝ) ^ N = 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have hterm : (N : ℝ) / (2 : ℝ) ^ N +
        (2 * ((N + 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (N + 1) =
          (2 * (N : ℝ) + 2) / (2 : ℝ) ^ N := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    calc
      _ = (∑ L ∈ range N, (L : ℝ) / (2 : ℝ) ^ L) +
          ((N : ℝ) / (2 : ℝ) ^ N +
            (2 * ((N + 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (N + 1)) := by ring
      _ = 2 := by rw [hterm]; exact ih

theorem finite_half_weight_sum_le_two (N : ℕ) :
    (∑ L ∈ range N, (L : ℝ) / (2 : ℝ) ^ L) ≤ 2 := by
  have h := finite_half_weight_identity N
  have htail : 0 ≤ (2 * (N : ℝ) + 2) / (2 : ℝ) ^ N := by positivity
  linarith

theorem finite_comparison_geometric_sum_le (N : ℕ) :
    (∑ L ∈ range N, comparisonRatio ^ L) ≤ 51 := by
  have hid : (∑ L ∈ range N, comparisonRatio ^ L) * (1 - comparisonRatio) =
      1 - comparisonRatio ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, pow_succ, add_mul, ih]
      ring
  have hnonneg : 0 ≤ (50 / 51 : ℝ) ^ N := pow_nonneg (by norm_num) N
  norm_num [comparisonRatio] at hid ⊢
  nlinarith

theorem finite_dyadic_majorant_sum_le (N : ℕ) :
    (∑ L ∈ range N,
      (5 * ((L / 5 : ℕ) : ℝ) / (2 : ℝ) ^ L + 2 * decay ^ (L / 5))) ≤ 128 := by
  have hpoint : ∀ L : ℕ,
      5 * ((L / 5 : ℕ) : ℝ) / (2 : ℝ) ^ L + 2 * decay ^ (L / 5) ≤
        (L : ℝ) / (2 : ℝ) ^ L + (9 / 4 : ℝ) * comparisonRatio ^ L := by
    intro L
    have hnat : 5 * (L / 5) ≤ L := by omega
    have hcast : 5 * ((L / 5 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
    have hfirst := div_le_div_of_nonneg_right hcast (show 0 ≤ (2 : ℝ) ^ L by positivity)
    have hsecond := decay_div_five_le L
    linarith
  calc
    _ ≤ ∑ L ∈ range N, ((L : ℝ) / (2 : ℝ) ^ L + (9 / 4 : ℝ) * comparisonRatio ^ L) :=
      sum_le_sum (fun L _ => hpoint L)
    _ = (∑ L ∈ range N, (L : ℝ) / (2 : ℝ) ^ L) +
        (9 / 4 : ℝ) * (∑ L ∈ range N, comparisonRatio ^ L) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ 128 := by
      have hfirst := finite_half_weight_sum_le_two N
      have hsecond := finite_comparison_geometric_sum_le N
      linarith

def dyadicIndex (v : ℕ) : ℕ := Nat.log 2 v + 1

theorem reciprocal_le_dyadic_weight {v : ℕ} (hv : 1 < v) :
    1 / (3 * (v : ℝ) - 1) ≤ 1 / (2 : ℝ) ^ dyadicIndex v := by
  have hnat : (2 : ℕ) ^ Nat.log 2 v ≤ v :=
    Nat.pow_log_le_self 2 (by omega)
  have hcast : (2 : ℝ) ^ Nat.log 2 v ≤ (v : ℝ) := by exact_mod_cast hnat
  have hvcast : 1 ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
  have hden : (2 : ℝ) ^ dyadicIndex v ≤ 3 * (v : ℝ) - 1 := by
    unfold dyadicIndex
    rw [pow_succ]
    linarith
  exact one_div_le_one_div_of_le (by positivity) hden

/-- Generic finite packing theorem from the dyadic counting estimate. Its input
is only a finite set, positivity, and the displayed cardinal bounds. -/
theorem reciprocal_sum_le_128_of_count
    (S : Finset ℕ) (hpositive : ∀ v ∈ S, 1 < v)
    (hcount : ∀ L : ℕ, 1 ≤ L →
      ((S.filter (fun v => v < 2 ^ L)).card : ℝ) ≤
        5 * ((L / 5 : ℕ) : ℝ) + 2 * (2 : ℝ) ^ L * decay ^ (L / 5)) :
    (∑ v ∈ S, 1 / (3 * (v : ℝ) - 1)) ≤ 128 := by
  classical
  let N := S.sup dyadicIndex + 1
  have hindex : ∀ v ∈ S, dyadicIndex v ∈ range N := by
    intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hv))
  have hgroup :
      (∑ L ∈ range N,
        ∑ v ∈ S.filter (fun v => dyadicIndex v = L), 1 / (3 * (v : ℝ) - 1)) =
          ∑ v ∈ S, 1 / (3 * (v : ℝ) - 1) := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    simp [hindex v hv]
  have hshell : ∀ L : ℕ,
      (∑ v ∈ S.filter (fun v => dyadicIndex v = L), 1 / (3 * (v : ℝ) - 1)) ≤
        5 * ((L / 5 : ℕ) : ℝ) / (2 : ℝ) ^ L + 2 * decay ^ (L / 5) := by
    intro L
    by_cases hL : L = 0
    · subst L
      have hempty : S.filter (fun v => dyadicIndex v = 0) = ∅ := by
        ext v
        simp [dyadicIndex]
      norm_num [hempty]
    have hLpos : 1 ≤ L := by omega
    have hsub : S.filter (fun v => dyadicIndex v = L) ⊆
        S.filter (fun v => v < 2 ^ L) := by
      intro v hv
      obtain ⟨hvS, hvL⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨hvS, ?_⟩
      rw [← hvL]
      exact Nat.lt_pow_succ_log_self (by norm_num) v
    have hcard := (show
        ((S.filter (fun v => dyadicIndex v = L)).card : ℝ) ≤
          ((S.filter (fun v => v < 2 ^ L)).card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans (hcount L hLpos)
    calc
      _ ≤ ∑ _v ∈ S.filter (fun v => dyadicIndex v = L), 1 / (2 : ℝ) ^ L := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hvS, hvL⟩ := mem_filter.mp hv
        simpa [hvL] using reciprocal_le_dyadic_weight (hpositive v hvS)
      _ = ((S.filter (fun v => dyadicIndex v = L)).card : ℝ) / (2 : ℝ) ^ L := by
        simp [div_eq_mul_inv]
      _ ≤ (5 * ((L / 5 : ℕ) : ℝ) +
          2 * (2 : ℝ) ^ L * decay ^ (L / 5)) / (2 : ℝ) ^ L :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  rw [← hgroup]
  exact (sum_le_sum (fun L _ => hshell L)).trans (finite_dyadic_majorant_sum_le N)

/-- Public form with the literal natural-number floor term used by the count
construction. -/
theorem reciprocal_sum_le_128
    (S : Finset ℕ) (hpositive : ∀ v ∈ S, 1 < v)
    (hcount : ∀ L : ℕ, 1 ≤ L →
      ((S.filter (fun v => v < 2 ^ L)).card : ℝ) ≤
        ((5 * (L / 5) : ℕ) : ℝ) +
          (2 : ℝ) ^ L * (2 * (3125 / 3456 : ℝ) ^ (L / 5))) :
    (∑ v ∈ S, 1 / (3 * (v : ℝ) - 1)) ≤ 128 := by
  apply reciprocal_sum_le_128_of_count S hpositive
  intro L hL
  simpa only [Nat.cast_mul, Nat.cast_ofNat, decay, mul_assoc, mul_left_comm, mul_comm]
    using hcount L hL

end CollatzConjecture.DyadicPacking

namespace CollatzConjecture.ReflectedCollatz

open Function Finset

/-- A fixed universal reciprocal bound for every actual reflected first-hit path. -/
theorem first_hit_reciprocal_bound (n R : ℕ) (hn : 0 < n)
    (hend : step^[R] n = 1) (hfirst : ∀ j < R, step^[j] n ≠ 1) :
    (∑ j ∈ range R, 1 / (3 * (step^[j] n : ℝ) - 1)) ≤ 128 := by
  let x := fun j : ℕ => step^[j] n
  let S := (range R).image x
  have hi := ReflectedPacking.first_hit_injOn hend hfirst
  have hxin : ∀ a ∈ range R, ∀ b ∈ range R, x a = x b → a = b := by
    intro a ha b hb hab
    exact hi (by have := mem_range.mp ha; simp only [Set.mem_Iio]; omega)
      (by have := mem_range.mp hb; simp only [Set.mem_Iio]; omega) hab
  have hpositive : ∀ v ∈ S, 1 < v := by
    intro v hv
    obtain ⟨j, hj, he⟩ := mem_image.mp hv
    have hp : 0 < x j := iterate_pos hn j
    have hn1 : x j ≠ 1 := hfirst j (mem_range.mp hj)
    omega
  have hcount (L : ℕ) (_hL : 1 ≤ L) :
      ((S.filter (fun v => v < 2 ^ L)).card : ℝ) ≤
        ((5 * (L / 5) : ℕ) : ℝ) +
          (2 : ℝ) ^ L * (2 * (3125 / 3456 : ℝ) ^ (L / 5)) := by
    have heq : S.filter (fun v => v < 2 ^ L) =
        ((range R).filter (fun j => x j < 2 ^ L)).image x := by
      ext v
      simp only [S, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨j, hj, he⟩, hv⟩
        exact ⟨j, ⟨hj, by rwa [he]⟩, he⟩
      · rintro ⟨j, ⟨hj, hv⟩, he⟩
        exact ⟨⟨j, hj, he⟩, by rwa [← he]⟩
    have hcard : (S.filter (fun v => v < 2 ^ L)).card =
        ((range R).filter (fun j => x j < 2 ^ L)).card := by
      rw [heq]
      apply card_image_of_injOn
      intro a ha b hb hab
      exact hxin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    rw [hcard]
    exact first_hit_count_bound n R L hn hend hfirst
  have hbound := DyadicPacking.reciprocal_sum_le_128 S hpositive hcount
  have hsum : (∑ v ∈ S, 1 / (3 * (v : ℝ) - 1)) =
      ∑ j ∈ range R, 1 / (3 * (x j : ℝ) - 1) := by
    dsimp only [S]
    rw [sum_image]
    exact hxin
  rw [hsum] at hbound
  exact hbound

end CollatzConjecture.ReflectedCollatz

/-!
Consumers for the positive reflected shortcut.  Concatenate this file after
ReflectedParity.lean: the only dynamics used here are `step_double`,
`step_of_odd`, and `step_one` in the shared namespace.

The finite odd path is represented by natural-indexed functions restricted to
the intervals `i ≤ r` and `i < r`.  Values outside those finite intervals are
irrelevant, so this representation retains the empty path without exceptions.
-/

namespace CollatzConjecture.ReflectedCollatz

open Function Finset

/-- The shortcut clock of the first `r` odd-to-odd edges. -/
def oddClock (e : ℕ → ℕ) (r : ℕ) : ℕ := ∑ i ∈ range r, e i

@[simp] theorem oddClock_zero (e : ℕ → ℕ) : oddClock e 0 = 0 := by
  simp [oddClock]

theorem oddClock_succ (e : ℕ → ℕ) (r : ℕ) :
    oddClock e (r + 1) = oddClock e r + e r := by
  simp only [oddClock, sum_range_succ]

theorem oddClock_mono (e : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    oddClock e i ≤ oddClock e j := by
  exact sum_le_sum_of_subset (range_mono hij)

theorem oddClock_lt (e : ℕ → ℕ) {i j r : ℕ} (hij : i < j) (hjr : j ≤ r)
    (he : ∀ a < r, 0 < e a) : oddClock e i < oddClock e j := by
  have hi := he i (by omega)
  calc
    oddClock e i < oddClock e (i + 1) := by rw [oddClock_succ]; omega
    _ ≤ oddClock e j := oddClock_mono e (by omega)

@[simp] theorem cost_iterate_one (j : ℕ) : step^[j] 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterate_succ_apply', ih, step_one]

/-- A block of pure halvings has exactly its indicated length. -/
theorem iterate_pow_two_mul (h q : ℕ) : step^[h] (2 ^ h * q) = q := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hp : 2 ^ (h + 1) * q = 2 * (2 ^ h * q) := by rw [pow_succ]; ring
    rw [iterate_succ_apply, hp, step_double, ih]

theorem iterate_pow_two_mul_partial (h q j : ℕ) (hj : j ≤ h) :
    step^[j] (2 ^ h * q) = 2 ^ (h - j) * q := by
  have hp : 2 ^ h * q = 2 ^ j * (2 ^ (h - j) * q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  rw [hp, iterate_pow_two_mul]

theorem odd_edge_step {v w e : ℕ} (hodd : ¬Even v) (he : 0 < e)
    (hedge : 3 * v - 1 = 2 ^ e * w) : step v = 2 ^ (e - 1) * w := by
  have hp : 2 ^ e * w = 2 * (2 ^ (e - 1) * w) := by
    calc
      2 ^ e * w = 2 ^ ((e - 1) + 1) * w :=
        congrArg (fun a : ℕ => 2 ^ a * w) (by omega)
      _ = 2 * (2 ^ (e - 1) * w) := by rw [pow_succ]; ring
  rw [step_of_odd hodd, hedge, hp]
  omega

/-- The full reflected shortcut realizes every positive odd-to-odd edge. -/
theorem odd_edge_iterate {v w e : ℕ} (hodd : ¬Even v) (he : 0 < e)
    (hedge : 3 * v - 1 = 2 ^ e * w) : step^[e] v = w := by
  calc
    step^[e] v = step^[((e - 1) + 1)] v :=
      congrArg (fun a : ℕ => step^[a] v) (by omega)
    _ = step^[e - 1] (step v) := iterate_succ_apply _ _ _
    _ = w := by rw [odd_edge_step hodd he hedge, iterate_pow_two_mul]

/-- No intermediate halving in an odd edge reaches one. -/
theorem odd_edge_before {v w e : ℕ} (hv : 1 < v) (hw : 0 < w)
    (hodd : ¬Even v) (he : 0 < e)
    (hedge : 3 * v - 1 = 2 ^ e * w) {j : ℕ} (hj : j < e) :
    step^[j] v ≠ 1 := by
  cases j with
  | zero => simpa using (show v ≠ 1 by omega)
  | succ j =>
    have hle : j ≤ e - 1 := by omega
    have hpow : 2 ≤ 2 ^ (e - 1 - j) := by
      have hexp : 1 ≤ e - 1 - j := by omega
      simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hexp)
    have hmul : 2 ≤ 2 ^ (e - 1 - j) * w := by nlinarith
    rw [iterate_succ_apply, odd_edge_step hodd he hedge,
      iterate_pow_two_mul_partial _ _ _ hle]
    omega

/-- Every odd state occurs at its prefix-sum shortcut clock. -/
theorem odd_path_iterate (v e : ℕ → ℕ) (r : ℕ) :
    (∀ i < r, ¬Even (v i)) →
    (∀ i < r, 0 < e i) →
    (∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1)) →
    step^[oddClock e r] (v 0) = v r := by
  induction r with
  | zero => intro _ _ _; simp
  | succ r ih =>
    intro hodd he hedge
    have hp := ih (fun i hi => hodd i (by omega))
      (fun i hi => he i (by omega)) (fun i hi => hedge i (by omega))
    rw [oddClock_succ, Nat.add_comm (oddClock e r) (e r), iterate_add_apply, hp]
    exact odd_edge_iterate (hodd r (by omega)) (he r (by omega))
      (hedge r (by omega))

/-- A terminating positive odd path is a first-hit shortcut path, not merely
an arbitrary iterate that happens to end at one. -/
theorem odd_path_first_hit (v e : ℕ → ℕ) (r : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hodd : ∀ i < r, ¬Even (v i))
    (hmin : ∀ i < r, 1 < v i)
    (he : ∀ i < r, 0 < e i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1) :
    step^[oddClock e r] (v 0) = 1 ∧
      ∀ j < oddClock e r, step^[j] (v 0) ≠ 1 := by
  refine ⟨(odd_path_iterate v e r hodd he hedge).trans hend, ?_⟩
  intro j hj hone
  cases r with
  | zero => simp at hj
  | succ r =>
    have hp : step^[oddClock e r] (v 0) = v r :=
      odd_path_iterate v e r (fun i hi => hodd i (by omega))
        (fun i hi => he i (by omega)) (fun i hi => hedge i (by omega))
    by_cases hjpre : j < oddClock e r
    · have hpone : step^[oddClock e r] (v 0) = 1 := by
        calc
          step^[oddClock e r] (v 0) = step^[oddClock e r - j + j] (v 0) :=
            congrArg (fun a : ℕ => step^[a] (v 0)) (by omega)
          _ = step^[oddClock e r - j] (step^[j] (v 0)) := iterate_add_apply _ _ _ _
          _ = 1 := by rw [hone, cost_iterate_one]
      have hv := hmin r (by omega)
      rw [hp] at hpone
      omega
    · have hgap : j - oddClock e r < e r := by rw [oddClock_succ] at hj; omega
      have hclock : step^[j] (v 0) = step^[j - oddClock e r] (v r) := by
        calc
          step^[j] (v 0) = step^[j - oddClock e r + oddClock e r] (v 0) :=
            congrArg (fun a : ℕ => step^[a] (v 0)) (by omega)
          _ = step^[j - oddClock e r] (step^[oddClock e r] (v 0)) :=
            iterate_add_apply _ _ _ _
          _ = step^[j - oddClock e r] (v r) := by rw [hp]
      apply odd_edge_before (hmin r (by omega)) (hpos (r + 1) (by omega))
        (hodd r (by omega)) (he r (by omega)) (hedge r (by omega)) hgap
      rw [← hclock]
      exact hone

private theorem reflected_factor_pos {v : ℕ} (hv : 0 < v) :
    0 < 1 - 1 / (3 * (v : ℝ)) := by
  have hvone : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hvreal : (0 : ℝ) < v := by exact_mod_cast hv
  have hthree : (0 : ℝ) < 3 * (v : ℝ) := by positivity
  apply sub_pos.mpr
  apply (div_lt_one hthree).mpr
  linarith

/-- The analytic loss of one odd edge is bounded by its reciprocal weight. -/
theorem odd_log_loss_bound {v : ℕ} (hv : 0 < v) :
    -Real.log (1 - 1 / (3 * (v : ℝ))) ≤ 1 / (3 * (v : ℝ) - 1) := by
  have hvone : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hvreal : (0 : ℝ) < v := by exact_mod_cast hv
  have hthree : (0 : ℝ) < 3 * (v : ℝ) := by positivity
  have hden : (0 : ℝ) < 3 * (v : ℝ) - 1 := by linarith
  have ha := reflected_factor_pos hv
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  have hcalc : (1 - 1 / (3 * (v : ℝ)))⁻¹ - 1 = 1 / (3 * (v : ℝ) - 1) := by
    field_simp [ne_of_gt hvreal, ne_of_gt hthree, ne_of_gt hden, ne_of_gt ha] <;> ring
  simpa only [Real.log_inv, hcalc] using hi

theorem odd_edge_log_identity {v w e : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hedge : 3 * v - 1 = 2 ^ e * w) :
    (e : ℝ) * Real.log 2 = Real.log 3 + Real.log (v : ℝ) - Real.log (w : ℝ) +
      Real.log (1 - 1 / (3 * (v : ℝ))) := by
  have hnat : 3 * v = 2 ^ e * w + 1 := by omega
  have hreal : (3 : ℝ) * (v : ℝ) = (2 : ℝ) ^ e * (w : ℝ) + 1 := by
    exact_mod_cast hnat
  have hthree : (0 : ℝ) < 3 * (v : ℝ) := by positivity
  have hvreal : (0 : ℝ) < v := by exact_mod_cast hv
  have ha := reflected_factor_pos hv
  have hfactor : (3 : ℝ) * (v : ℝ) * (1 - 1 / (3 * (v : ℝ))) =
      3 * (v : ℝ) - 1 := by
    field_simp [ne_of_gt hvreal, ne_of_gt hthree] <;> ring
  have heq : (2 : ℝ) ^ e * (w : ℝ) =
      3 * (v : ℝ) * (1 - 1 / (3 * (v : ℝ))) := by linarith
  have hl := congrArg Real.log heq
  rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (by positivity), Real.log_pow,
    Real.log_mul (mul_ne_zero (by norm_num) (by positivity)) (ne_of_gt ha),
    Real.log_mul (by norm_num) (by positivity)] at hl
  linarith

private theorem sum_log_telescope (v : ℕ → ℕ) (r : ℕ) :
    (∑ i ∈ range r, (Real.log (v i : ℝ) - Real.log (v (i + 1) : ℝ))) =
      Real.log (v 0 : ℝ) - Real.log (v r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih]; ring

/-- Exact real-log identity, including the positive starting-height term. -/
theorem odd_path_log_identity (v e : ℕ → ℕ) (r : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1) :
    (oddClock e r : ℝ) * Real.log 2 = (r : ℝ) * Real.log 3 + Real.log (v 0 : ℝ) +
      ∑ i ∈ range r, Real.log (1 - 1 / (3 * (v i : ℝ))) := by
  have hsum : (oddClock e r : ℝ) * Real.log 2 =
      (r : ℝ) * Real.log 3 + Real.log (v 0 : ℝ) - Real.log (v r : ℝ) +
        ∑ i ∈ range r, Real.log (1 - 1 / (3 * (v i : ℝ))) := by
    calc
      (oddClock e r : ℝ) * Real.log 2 =
          ∑ i ∈ range r, (e i : ℝ) * Real.log 2 := by
        simp [oddClock, sum_mul]
      _ = ∑ i ∈ range r, (Real.log 3 +
          (Real.log (v i : ℝ) - Real.log (v (i + 1) : ℝ)) +
          Real.log (1 - 1 / (3 * (v i : ℝ)))) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have hl := odd_edge_log_identity (hpos i (by omega))
          (hpos (i + 1) (by omega)) (hedge i hi')
        linarith
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_log_telescope]
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring
  simpa only [hend, Nat.cast_one, Real.log_one, sub_zero] using hsum

/-- Any uniform reciprocal bound removes the former logarithmic-in-length loss. -/
theorem odd_path_cost_lower (v e : ℕ → ℕ) (r : ℕ) (B : ℝ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1)
    (hbound : (∑ i ∈ range r, 1 / (3 * (v i : ℝ) - 1)) ≤ B) :
    ((r : ℝ) * Real.log 3 + Real.log (v 0 : ℝ) - B) / Real.log 2 ≤
      (oddClock e r : ℝ) := by
  have hloss : -(∑ i ∈ range r, Real.log (1 - 1 / (3 * (v i : ℝ)))) ≤ B := by
    calc
      -(∑ i ∈ range r, Real.log (1 - 1 / (3 * (v i : ℝ)))) =
          ∑ i ∈ range r, -Real.log (1 - 1 / (3 * (v i : ℝ))) := by
        rw [sum_neg_distrib]
      _ ≤ ∑ i ∈ range r, 1 / (3 * (v i : ℝ) - 1) := by
        apply sum_le_sum
        intro i hi
        exact odd_log_loss_bound (hpos i (by have := mem_range.mp hi; omega))
      _ ≤ B := hbound
  have hid := odd_path_log_identity v e r hpos hedge hend
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hlogtwo).mpr
  linarith

/-- The consumer of the uniform first-hit packing constant `128`. -/
theorem odd_path_cost_lower_128 (v e : ℕ → ℕ) (r : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1)
    (hbound : (∑ i ∈ range r, 1 / (3 * (v i : ℝ) - 1)) ≤ 128) :
    (r : ℝ) * (Real.log 3 / Real.log 2) - 128 / Real.log 2 ≤
      (oddClock e r : ℝ) := by
  have hvone : (1 : ℝ) ≤ v 0 := by
    exact_mod_cast (show 1 ≤ v 0 by have := hpos 0 (by omega); omega)
  have hvlog := Real.log_nonneg hvone
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (r : ℝ) * (Real.log 3 / Real.log 2) - 128 / Real.log 2 =
        ((r : ℝ) * Real.log 3 - 128) / Real.log 2 := by ring
    _ ≤ ((r : ℝ) * Real.log 3 + Real.log (v 0 : ℝ) - 128) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlogtwo.le
    _ ≤ (oddClock e r : ℝ) := odd_path_cost_lower v e r 128 hpos hedge hend hbound

end CollatzConjecture.ReflectedCollatz

namespace CollatzConjecture.ReflectedCollatz

open Function Finset

/-- The reciprocal bound for the actual accelerated odd path, with no packing
estimate supplied as a hypothesis. -/
theorem odd_path_reciprocal_bound (v e : ℕ → ℕ) (r : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hodd : ∀ i < r, ¬Even (v i))
    (hmin : ∀ i < r, 1 < v i)
    (he : ∀ i < r, 0 < e i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1) :
    (∑ i ∈ range r, 1 / (3 * (v i : ℝ) - 1)) ≤ 128 := by
  obtain ⟨hterminal, hfirst⟩ := odd_path_first_hit v e r hpos hodd hmin he hedge hend
  let S := oddClock e r
  let I := (range r).image (oddClock e)
  let g := fun j : ℕ => 1 / (3 * (step^[j] (v 0) : ℝ) - 1)
  have hpath (i : ℕ) (hi : i < r) : step^[oddClock e i] (v 0) = v i :=
    odd_path_iterate v e i (fun j hj => hodd j (by omega))
      (fun j hj => he j (by omega)) (fun j hj => hedge j (by omega))
  have hsub : I ⊆ range S := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := mem_image.mp hj
    apply mem_range.mpr
    rw [← hij]
    exact oddClock_lt e (mem_range.mp hi) le_rfl he
  have hinj : ∀ a ∈ range r, ∀ b ∈ range r,
      oddClock e a = oddClock e b → a = b := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hx := oddClock_lt e h (Nat.le_of_lt (mem_range.mp hb)) he
      omega
    · have hx := oddClock_lt e h (Nat.le_of_lt (mem_range.mp ha)) he
      omega
  have hsum : (∑ i ∈ range r, 1 / (3 * (v i : ℝ) - 1)) = ∑ j ∈ I, g j := by
    calc
      _ = ∑ i ∈ range r, g (oddClock e i) := by
        apply sum_congr rfl
        intro i hi
        dsimp only [g]
        rw [hpath i (mem_range.mp hi)]
      _ = _ := by
        dsimp only [I]
        rw [sum_image]
        exact hinj
  have hnonneg (j : ℕ) : 0 ≤ g j := by
    have hp : 1 ≤ step^[j] (v 0) := iterate_pos (hpos 0 (by omega)) j
    have hpR : (1 : ℝ) ≤ (step^[j] (v 0) : ℝ) := by exact_mod_cast hp
    dsimp only [g]
    apply div_nonneg (by norm_num)
    linarith
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ range S, g j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnonneg j)
    _ ≤ 128 := first_hit_reciprocal_bound (v 0) S (hpos 0 (by omega)) hterminal hfirst

/-- The improved clock cost for every actual terminal odd path. -/
theorem odd_path_uniform_cost_lower (v e : ℕ → ℕ) (r : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hodd : ∀ i < r, ¬Even (v i)) (hmin : ∀ i < r, 1 < v i)
    (he : ∀ i < r, 0 < e i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1) :
    (r : ℝ) * (Real.log 3 / Real.log 2) - 128 / Real.log 2 ≤
      (oddClock e r : ℝ) :=
  odd_path_cost_lower_128 v e r hpos hedge hend
    (odd_path_reciprocal_bound v e r hpos hodd hmin he hedge hend)

/-- The same unconditional bound retaining the useful initial-height term. -/
theorem odd_path_uniform_cost_with_start (v e : ℕ → ℕ) (r : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hodd : ∀ i < r, ¬Even (v i)) (hmin : ∀ i < r, 1 < v i)
    (he : ∀ i < r, 0 < e i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1) :
    ((r : ℝ) * Real.log 3 + Real.log (v 0 : ℝ) - 128) / Real.log 2 ≤
      (oddClock e r : ℝ) :=
  odd_path_cost_lower v e r 128 hpos hedge hend
    (odd_path_reciprocal_bound v e r hpos hodd hmin he hedge hend)

end CollatzConjecture.ReflectedCollatz

/-!
Actual same-word side-source floor.  Concatenate after ActualOddPacking.lean.
The final result is uniform in both odd depth and terminal value; the only
discrete inputs in the last real-algebra step are positivity of the source
and of the initial reflected state.
-/

namespace CollatzConjecture.ReflectedCollatz

open Function Finset

/-- Exponentiating the actual clock bound retains the reflected start factor. -/
theorem odd_path_uniform_ratio (v e : ℕ → ℕ) (r : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hodd : ∀ i < r, ¬Even (v i)) (hmin : ∀ i < r, 1 < v i)
    (he : ∀ i < r, 0 < e i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1) :
    Real.exp (-128) * (v 0 : ℝ) ≤ (2 : ℝ) ^ oddClock e r / (3 : ℝ) ^ r := by
  have hcost := odd_path_uniform_cost_with_start v e r hpos hodd hmin he hedge hend
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcost' := (div_le_iff₀ hlogtwo).mp hcost
  have hlogs : Real.log (v 0 : ℝ) - 128 ≤
      (oddClock e r : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3 := by linarith
  have hvreal : (0 : ℝ) < v 0 := by exact_mod_cast (hpos 0 (by omega))
  have hleft : Real.exp (Real.log (v 0 : ℝ) - 128) =
      Real.exp (-128) * (v 0 : ℝ) := by
    calc
      Real.exp (Real.log (v 0 : ℝ) - 128) =
          Real.exp (-128 + Real.log (v 0 : ℝ)) := congrArg Real.exp (by ring)
      _ = Real.exp (-128) * (v 0 : ℝ) := by rw [Real.exp_add, Real.exp_log hvreal]
  have hright : Real.exp ((oddClock e r : ℝ) * Real.log 2 -
      (r : ℝ) * Real.log 3) = (2 : ℝ) ^ oddClock e r / (3 : ℝ) ^ r := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hexp := Real.exp_le_exp.mpr hlogs
  simpa only [hleft, hright] using hexp

/-- A positive integral source turns a uniform affine ratio into a uniform
linear floor.  The split is at `c*z=2`; no large-value hypothesis is needed. -/
theorem positive_source_floor {a z v : ℕ} {c ratio : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hc : 0 < c)
    (hratio : c * (v : ℝ) ≤ ratio)
    (hidentity : (a : ℝ) + (v : ℝ) = ratio * ((z : ℝ) + 1)) :
    (c / 2) * (z : ℝ) ≤ (a : ℝ) := by
  have haone : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hvone : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  by_cases hsmall : c * (z : ℝ) ≤ 2
  · nlinarith
  · have hlarge : 2 < c * (z : ℝ) := lt_of_not_ge hsmall
    have hznonneg : (0 : ℝ) ≤ (z : ℝ) + 1 := by positivity
    have hmain : c * (v : ℝ) * ((z : ℝ) + 1) ≤ (a : ℝ) + (v : ℝ) := by
      rw [hidentity]
      exact mul_le_mul_of_nonneg_right hratio hznonneg
    have hbracket : (c / 2) * (z : ℝ) ≤ c * ((z : ℝ) + 1) - 1 := by
      nlinarith only [hc, hlarge]
    have hbracket_nonneg : 0 ≤ c * ((z : ℝ) + 1) - 1 := by
      nlinarith only [hc, hlarge]
    have hmul : c * ((z : ℝ) + 1) - 1 ≤
        (v : ℝ) * (c * ((z : ℝ) + 1) - 1) := by
      simpa using mul_le_mul_of_nonneg_right hvone hbracket_nonneg
    have hsource : (v : ℝ) * (c * ((z : ℝ) + 1) - 1) ≤ (a : ℝ) := by
      nlinarith only [hmain]
    exact hbracket.trans (hmul.trans hsource)

/-- Eliminating the common affine numerator is exact over naturals. -/
theorem same_word_side_identity {a z v S r N : ℕ}
    (hreflected : 3 ^ r * v = 2 ^ S + N)
    (hsource : 3 ^ r * a + N = 2 ^ S * z) :
    (a : ℝ) + (v : ℝ) = ((2 : ℝ) ^ S / (3 : ℝ) ^ r) * ((z : ℝ) + 1) := by
  have hnat : 3 ^ r * (a + v) = 2 ^ S * (z + 1) := by
    calc
      3 ^ r * (a + v) = 3 ^ r * a + 3 ^ r * v := by ring
      _ = 3 ^ r * a + (2 ^ S + N) := by rw [hreflected]
      _ = (3 ^ r * a + N) + 2 ^ S := by ring
      _ = 2 ^ S * z + 2 ^ S := by rw [hsource]
      _ = 2 ^ S * (z + 1) := by ring
  have hreal : (3 : ℝ) ^ r * ((a : ℝ) + (v : ℝ)) =
      (2 : ℝ) ^ S * ((z : ℝ) + 1) := by exact_mod_cast hnat
  calc
    (a : ℝ) + (v : ℝ) = ((2 : ℝ) ^ S * ((z : ℝ) + 1)) / (3 : ℝ) ^ r := by
      apply (eq_div_iff (by positivity : (3 : ℝ) ^ r ≠ 0)).mpr
      nlinarith only [hreal]
    _ = ((2 : ℝ) ^ S / (3 : ℝ) ^ r) * ((z : ℝ) + 1) := by ring

/-- Standalone algebraic floor, usable for any certified same-word ratio. -/
theorem same_word_side_floor {a z v S r N : ℕ} {c : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hc : 0 < c)
    (hratio : c * (v : ℝ) ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ r)
    (hreflected : 3 ^ r * v = 2 ^ S + N)
    (hsource : 3 ^ r * a + N = 2 ^ S * z) :
    (c / 2) * (z : ℝ) ≤ (a : ℝ) :=
  positive_source_floor ha hv hc hratio (same_word_side_identity hreflected hsource)

/-- The actual side source has a fixed positive fraction of terminal height,
uniformly over the complete terminal reflected path and its odd depth. -/
theorem odd_path_side_source_floor (v e : ℕ → ℕ) (r a z N : ℕ)
    (hpos : ∀ i ≤ r, 0 < v i)
    (hodd : ∀ i < r, ¬Even (v i)) (hmin : ∀ i < r, 1 < v i)
    (he : ∀ i < r, 0 < e i)
    (hedge : ∀ i < r, 3 * v i - 1 = 2 ^ e i * v (i + 1))
    (hend : v r = 1) (ha : 0 < a)
    (hreflected : 3 ^ r * v 0 = 2 ^ oddClock e r + N)
    (hsource : 3 ^ r * a + N = 2 ^ oddClock e r * z) :
    (Real.exp (-128) / 2) * (z : ℝ) ≤ (a : ℝ) := by
  exact same_word_side_floor ha (hpos 0 (by omega)) (Real.exp_pos _)
    (odd_path_uniform_ratio v e r hpos hodd hmin he hedge hend) hreflected hsource

end CollatzConjecture.ReflectedCollatz

#print axioms CollatzConjecture.ReflectedCollatz.first_hit_reciprocal_bound

#print axioms CollatzConjecture.ReflectedCollatz.odd_path_reciprocal_bound

#print axioms CollatzConjecture.ReflectedCollatz.odd_path_uniform_cost_lower

#print axioms CollatzConjecture.ReflectedCollatz.odd_path_uniform_cost_with_start

#print axioms CollatzConjecture.ReflectedCollatz.odd_path_side_source_floor
