import Mathlib

namespace CollatzConjecture.CylinderFirstMerger

/-- The accelerated Collatz step on integers: `T(2m) = m`, `T(2m+1) = 3m+2`. -/
def stepZ (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The orbit of `x` under `stepZ`, as a function of the date. -/
def orbitZ (x : ℤ) (t : ℕ) : ℤ := stepZ^[t] x

theorem orbitZ_zero (x : ℤ) : orbitZ x 0 = x := rfl

theorem orbitZ_succ (x : ℤ) (t : ℕ) : orbitZ x (t + 1) = stepZ (orbitZ x t) := by
  simp [orbitZ, Function.iterate_succ_apply']

/-- Number of odd steps among the first `t` steps from `x`. -/
def oddCount (x : ℤ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, (if (orbitZ x s) % 2 = 0 then 0 else 1)

theorem oddCount_zero (x : ℤ) : oddCount x 0 = 0 := by simp [oddCount]

theorem oddCount_succ (x : ℤ) (t : ℕ) :
    oddCount x (t + 1) = oddCount x t + (if (orbitZ x t) % 2 = 0 then 0 else 1) := by
  simp [oddCount, Finset.sum_range_succ]

theorem stepZ_eq_of_even {x : ℤ} (h : x % 2 = 0) : stepZ x = x / 2 := by
  simp [stepZ, h]

theorem stepZ_eq_of_odd {x : ℤ} (h : x % 2 ≠ 0) : stepZ x = (3 * x + 1) / 2 := by
  simp [stepZ, h]

theorem cast_stepZ_even {x : ℤ} (h : x % 2 = 0) : ((stepZ x : ℤ) : ℚ) = (x : ℚ) / 2 := by
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ x := by omega
  have hstep : stepZ x = k := by rw [stepZ_eq_of_even h]; omega
  rw [hstep]
  have hx : (x : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
  rw [hx]
  push_cast
  ring

theorem cast_stepZ_odd {x : ℤ} (h : x % 2 ≠ 0) :
    ((stepZ x : ℤ) : ℚ) = (3 * (x : ℚ) + 1) / 2 := by
  have h1 : x % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one x with h0 | h0
    · exact absurd h0 h
    · exact h0
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ x - 1 := by omega
  have hstep : stepZ x = 3 * k + 2 := by
    rw [stepZ_eq_of_odd h]
    have hx : x = 2 * k + 1 := by omega
    rw [hx]
    omega
  rw [hstep]
  have hx : (x : ℚ) = 2 * (k : ℚ) + 1 := by
    have hx' : x = 2 * k + 1 := by omega
    exact_mod_cast hx'
  rw [hx]
  push_cast
  ring

/-- The accumulated constant term of the orbit of `x`, built from its own
odd/even bits. -/
def accum (x : ℤ) : ℕ → ℚ
  | 0 => 0
  | t + 1 => if (orbitZ x t) % 2 = 0 then accum x t / 2 else (3 * accum x t + 1) / 2

theorem accum_zero (x : ℤ) : accum x 0 = 0 := rfl

theorem accum_succ (x : ℤ) (t : ℕ) :
    accum x (t + 1) =
      (if (orbitZ x t) % 2 = 0 then accum x t / 2 else (3 * accum x t + 1) / 2) := rfl

/-- Affine closed form of the orbit over `ℚ`. -/
theorem orbit_affine (x : ℤ) (t : ℕ) :
    ((orbitZ x t : ℤ) : ℚ) =
      (3 : ℚ) ^ (oddCount x t) / (2 : ℚ) ^ t * (x : ℚ) + accum x t := by
  induction t with
  | zero => simp [orbitZ_zero, oddCount_zero, accum_zero]
  | succ t ih =>
    rw [orbitZ_succ, oddCount_succ, accum_succ]
    have hne : (2 : ℚ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
    by_cases hev : (orbitZ x t) % 2 = 0
    · rw [if_pos hev, if_pos hev, cast_stepZ_even hev, ih, pow_succ (2 : ℚ) t]
      field_simp [hne]
      ring
    · rw [if_neg hev, if_neg hev, cast_stepZ_odd hev, ih, pow_succ (3 : ℚ) (oddCount x t),
        pow_succ (2 : ℚ) t]
      field_simp [hne]
      ring

/-- One shortcut step preserves congruences, at the cost of one factor of 2. -/
theorem stepZ_congr_dvd {k : ℕ} {x y : ℤ} (h : (2 : ℤ) ^ (k + 1) ∣ y - x) :
    (2 : ℤ) ^ k ∣ stepZ y - stepZ x := by
  have h2 : (2 : ℤ) ∣ y - x :=
    dvd_trans (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero k)) h
  obtain ⟨c, hc⟩ := h2
  have hpar : x % 2 = y % 2 := by
    have hx := Int.emod_two_eq_zero_or_one x
    have hy := Int.emod_two_eq_zero_or_one y
    omega
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · have hy : y % 2 = 0 := by omega
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ x := by omega
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ y := by omega
    have hstepx : stepZ x = a := by rw [stepZ_eq_of_even hx]; omega
    have hstepy : stepZ y = b := by rw [stepZ_eq_of_even hy]; omega
    rw [hstepx, hstepy]
    have h' : (2 : ℤ) ^ (k + 1) ∣ 2 * (b - a) := by
      have hh := h
      rw [ha, hb] at hh
      convert hh using 1
      ring
    rw [pow_succ'] at h'
    exact (mul_dvd_mul_iff_left (show (2 : ℤ) ≠ 0 by norm_num)).mp h'
  · have hy : y % 2 = 1 := by omega
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ x - 1 := by omega
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ y - 1 := by omega
    have hxrep : x = 2 * a + 1 := by omega
    have hyrep : y = 2 * b + 1 := by omega
    have hstepx : stepZ x = 3 * a + 2 := by
      rw [stepZ_eq_of_odd (by omega), hxrep]
      omega
    have hstepy : stepZ y = 3 * b + 2 := by
      rw [stepZ_eq_of_odd (by omega), hyrep]
      omega
    rw [hstepx, hstepy]
    have h' : (2 : ℤ) ^ (k + 1) ∣ 2 * (b - a) := by
      have hh := h
      rw [hxrep, hyrep] at hh
      convert hh using 1
      ring
    rw [pow_succ'] at h'
    have hdvd : (2 : ℤ) ^ k ∣ b - a :=
      (mul_dvd_mul_iff_left (show (2 : ℤ) ≠ 0 by norm_num)).mp h'
    have hdiff : (3 * b + 2) - (3 * a + 2) = 3 * (b - a) := by ring
    rw [hdiff]
    exact dvd_mul_of_dvd_right hdvd 3

/-- Congruences mod `2^t` are preserved by the orbit, losing one factor of 2
per step. -/
theorem orbit_congr_dvd : ∀ {s t : ℕ}, s ≤ t → ∀ {x y : ℤ},
    (2 : ℤ) ^ t ∣ y - x → (2 : ℤ) ^ (t - s) ∣ orbitZ y s - orbitZ x s := by
  intro s
  induction s with
  | zero =>
    intro t _ x y h
    simpa [orbitZ_zero] using h
  | succ s ih =>
    intro t ht x y h
    have ih' := ih (t := t) (by omega) h
    have hexp : t - s = (t - (s + 1)) + 1 := by omega
    rw [orbitZ_succ y s, orbitZ_succ x s]
    apply stepZ_congr_dvd (k := t - (s + 1))
    rw [← hexp]
    exact ih'

/-- The parity at date `s < t` depends only on the starting value mod `2^t`. -/
theorem parity_eq_of_congr_dvd {t s : ℕ} (hs : s < t) {x y : ℤ}
    (h : (2 : ℤ) ^ t ∣ y - x) : (orbitZ x s) % 2 = (orbitZ y s) % 2 := by
  have hdvd := orbit_congr_dvd (s := s) (t := t) (by omega) h
  have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (t - s) :=
    dvd_pow_self (2 : ℤ) (by omega : t - s ≠ 0)
  have h2dvd : (2 : ℤ) ∣ orbitZ y s - orbitZ x s := dvd_trans h2 hdvd
  obtain ⟨c, hc⟩ := h2dvd
  have hx := Int.emod_two_eq_zero_or_one (orbitZ x s)
  have hy := Int.emod_two_eq_zero_or_one (orbitZ y s)
  omega

/-- Hence the odd-step count over the first `t` steps depends only on the
starting value mod `2^t`: the bits are well-defined on the cylinder. -/
theorem oddCount_eq_of_congr_dvd {t : ℕ} {x y : ℤ} (h : (2 : ℤ) ^ t ∣ y - x) :
    oddCount x t = oddCount y t := by
  unfold oddCount
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [parity_eq_of_congr_dvd hs h]

/-- The accumulated constant depends only on the first `t` bits. -/
theorem accum_eq_of_parity_eq : ∀ {t : ℕ} {x y : ℤ},
    (∀ s < t, (orbitZ x s) % 2 = (orbitZ y s) % 2) → accum x t = accum y t := by
  intro t
  induction t with
  | zero => intro x y _; rw [accum_zero, accum_zero]
  | succ t ih =>
    intro x y h
    rw [accum_succ, accum_succ,
      ih (fun s hs => h s (by omega)), h t (by omega)]

/-- An arm: post-forced affine state `X(j) = D * j + C` with odd positive
slope `D`, forced length `f`, and forced one-count `b`. -/
structure Arm where
  D : ℤ
  C : ℤ
  f : ℕ
  b : ℕ
  hDpos : 0 < D
  hDodd : D % 2 = 1

/-- Post-forced state of an arm at class parameter `j`. -/
def armX (A : Arm) (j : ℕ) : ℤ := A.D * (j : ℤ) + A.C

/-- Date-`t` state of an arm at class parameter `j`. -/
def armOrbit (A : Arm) (j : ℕ) (t : ℕ) : ℤ := orbitZ (armX A j) t

/-- Odd-step count of an arm over its first `t` post-forced steps at `j`. -/
def armOdd (A : Arm) (j : ℕ) (t : ℕ) : ℕ := oddCount (armX A j) t

theorem armX_sub (A : Arm) (j σ : ℕ) : armX A j - armX A σ = A.D * ((j : ℤ) - (σ : ℤ)) := by
  simp [armX]
  ring

/-- On a cylinder `j ≡ σ (mod 2^t)`, the arm's odd count and accumulated
constant at date `t` agree with those at the representative `σ`. -/
theorem arm_cylinder_data (A : Arm) {t : ℕ} {j σ : ℕ}
    (hj : (2 : ℤ) ^ t ∣ (j : ℤ) - (σ : ℤ)) :
    armOdd A j t = armOdd A σ t ∧ accum (armX A j) t = accum (armX A σ) t := by
  have hdvd : (2 : ℤ) ^ t ∣ armX A j - armX A σ := by
    rw [armX_sub]
    exact dvd_mul_of_dvd_right hj A.D
  constructor
  · exact (oddCount_eq_of_congr_dvd hdvd).symm
  · exact accum_eq_of_parity_eq
      (fun s hs => (parity_eq_of_congr_dvd hs hdvd).symm)

/-- Affine difference formula on a cylinder: the date-`t` states at `j` and
at the representative `σ` differ by the increment times `(j - σ) / 2^t`. -/
theorem armOrbit_sub_cast (A : Arm) {t : ℕ} {j σ : ℕ}
    (hj : (2 : ℤ) ^ t ∣ (j : ℤ) - (σ : ℤ)) :
    ((armOrbit A j t : ℤ) : ℚ) - ((armOrbit A σ t : ℤ) : ℚ) =
      ((A.D : ℚ) * (3 : ℚ) ^ (armOdd A σ t) / (2 : ℚ) ^ t) * ((j : ℚ) - (σ : ℚ)) := by
  obtain ⟨hodd, hacc⟩ := arm_cylinder_data A hj
  have haffj := orbit_affine (armX A j) t
  have haffσ := orbit_affine (armX A σ) t
  have hX : (armX A j : ℚ) = (armX A σ : ℚ) + (A.D : ℚ) * ((j : ℚ) - (σ : ℚ)) := by
    have hsub : ((armX A j - armX A σ : ℤ) : ℚ) = (A.D : ℚ) * ((j : ℚ) - (σ : ℚ)) := by
      rw [armX_sub]
      push_cast
      ring
    have hcast : ((armX A j - armX A σ : ℤ) : ℚ) =
        (armX A j : ℚ) - (armX A σ : ℚ) := by push_cast; ring
    rw [hcast] at hsub
    linarith
  have hgoal : ((armOrbit A j t : ℤ) : ℚ) - ((armOrbit A σ t : ℤ) : ℚ) =
      ((3 : ℚ) ^ (armOdd A σ t) / (2 : ℚ) ^ t) *
        ((armX A j : ℚ) - (armX A σ : ℚ)) := by
    have e1 : ((armOrbit A j t : ℤ) : ℚ) =
        (3 : ℚ) ^ (armOdd A σ t) / (2 : ℚ) ^ t * (armX A j : ℚ) +
          accum (armX A σ) t := by
      have := haffj
      rw [show oddCount (armX A j) t = oddCount (armX A σ) t from hodd, hacc] at this
      exact this
    have e2 : ((armOrbit A σ t : ℤ) : ℚ) =
        (3 : ℚ) ^ (armOdd A σ t) / (2 : ℚ) ^ t * (armX A σ : ℚ) +
          accum (armX A σ) t := haffσ
    rw [e1, e2]
    ring
  rw [hgoal, hX]
  ring

/-- Item (1): the children `σ` and `σ + 2^t` have date-`t` states differing
by the odd increment `D * 3^{o(t)}`. -/
theorem children_diff_int (A : Arm) (σ t : ℕ) :
    armOrbit A (σ + 2 ^ t) t - armOrbit A σ t = A.D * (3 : ℤ) ^ (armOdd A σ t) := by
  have hj : (2 : ℤ) ^ t ∣ ((σ + 2 ^ t : ℕ) : ℤ) - (σ : ℤ) := by
    have hcast : ((σ + 2 ^ t : ℕ) : ℤ) - (σ : ℤ) = (2 : ℤ) ^ t := by
      push_cast
      ring
    rw [hcast]
  have hsub := armOrbit_sub_cast A (t := t) (j := σ + 2 ^ t) (σ := σ) hj
  have hne : (2 : ℚ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
  have key : ((armOrbit A (σ + 2 ^ t) t - armOrbit A σ t : ℤ) : ℚ) =
      ((A.D * (3 : ℤ) ^ (armOdd A σ t) : ℤ) : ℚ) := by
    push_cast
    rw [hsub]
    have hdiffℚ : (((σ + 2 ^ t : ℕ) : ℚ) - (σ : ℚ)) = (2 : ℚ) ^ t := by
      push_cast
      ring
    rw [hdiffℚ, div_mul_cancel₀ _ hne]
  exact_mod_cast key

theorem odd_three_pow (o : ℕ) : Odd ((3 : ℤ) ^ o) := by
  induction o with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨3 * r + 1, by rw [pow_succ, hr]; ring⟩

/-- Item (1), parity form: the two children have opposite parities at
date `t`, since their states differ by an odd number. -/
theorem parity_flip_children (A : Arm) (σ t : ℕ) :
    (armOrbit A (σ + 2 ^ t) t) % 2 ≠ (armOrbit A σ t) % 2 := by
  have hdiff := children_diff_int A σ t
  have hoddD : Odd A.D := Int.odd_iff.mpr A.hDodd
  obtain ⟨a, ha⟩ := hoddD
  obtain ⟨b, hb⟩ := odd_three_pow (armOdd A σ t)
  have hodd : Odd (armOrbit A (σ + 2 ^ t) t - armOrbit A σ t) := by
    rw [hdiff, ha, hb]
    exact ⟨(2 * a + 1) * b + a, by ring⟩
  obtain ⟨m, hm⟩ := hodd
  have hx := Int.emod_two_eq_zero_or_one (armOrbit A (σ + 2 ^ t) t)
  have hy := Int.emod_two_eq_zero_or_one (armOrbit A σ t)
  omega

theorem three_pow_inj {m n : ℕ} (h : (3 : ℚ) ^ m = (3 : ℚ) ^ n) : m = n := by
  by_contra hne
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have hkn : n = m + (n - m) := by omega
    rw [hkn, pow_add] at h
    have h1 : (1 : ℚ) < (3 : ℚ) ^ (n - m) := one_lt_pow₀ (by norm_num) (by omega)
    have hpos : (0 : ℚ) < (3 : ℚ) ^ m := pow_pos (by norm_num) m
    have hlt2 : (3 : ℚ) ^ m < (3 : ℚ) ^ m * (3 : ℚ) ^ (n - m) :=
      lt_mul_of_one_lt_right hpos h1
    linarith
  · exact hne heq
  · have hkn : m = n + (m - n) := by omega
    rw [hkn, pow_add] at h
    have h1 : (1 : ℚ) < (3 : ℚ) ^ (m - n) := one_lt_pow₀ (by norm_num) (by omega)
    have hpos : (0 : ℚ) < (3 : ℚ) ^ n := pow_pos (by norm_num) n
    have hlt2 : (3 : ℚ) ^ n < (3 : ℚ) ^ n * (3 : ℚ) ^ (m - n) :=
      lt_mul_of_one_lt_right hpos h1
    linarith

/-- Item (2): under the slope-ratio condition (in the cross-multiplied form
`D_a * 3^{b_h + q} = D_h * 3^{b_a}`, covering all signs of `b_a - b_h`), the
date-`t` increments are equal if and only if
`(b_a + o_a(t)) - (b_h + o_h(t)) = q`. -/
theorem increments_eq_iff {A H : Arm} {q t σ : ℕ}
    (hSlope : (A.D : ℚ) * (3 : ℚ) ^ (H.b + q) = (H.D : ℚ) * (3 : ℚ) ^ (A.b)) :
    (A.D : ℚ) * (3 : ℚ) ^ (armOdd A σ t) = (H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t) ↔
      ((A.b : ℤ) + (armOdd A σ t : ℤ)) - ((H.b : ℤ) + (armOdd H σ t : ℤ)) = (q : ℤ) := by
  constructor
  · intro hinc
    have hDposℚ : (0 : ℚ) < (H.D : ℚ) := by exact_mod_cast H.hDpos
    have hDne : (H.D : ℚ) ≠ 0 := ne_of_gt hDposℚ
    have key : (H.D : ℚ) * (3 : ℚ) ^ (A.b + armOdd A σ t) =
        (H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t + (H.b + q)) := by
      calc (H.D : ℚ) * (3 : ℚ) ^ (A.b + armOdd A σ t)
          = ((H.D : ℚ) * (3 : ℚ) ^ (A.b)) * (3 : ℚ) ^ (armOdd A σ t) := by
            rw [pow_add]; ring
        _ = ((A.D : ℚ) * (3 : ℚ) ^ (H.b + q)) * (3 : ℚ) ^ (armOdd A σ t) := by
            rw [← hSlope]
        _ = ((A.D : ℚ) * (3 : ℚ) ^ (armOdd A σ t)) * (3 : ℚ) ^ (H.b + q) := by ring
        _ = ((H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t)) * (3 : ℚ) ^ (H.b + q) := by
            rw [hinc]
        _ = (H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t + (H.b + q)) := by
            rw [pow_add (3 : ℚ) (armOdd H σ t) (H.b + q)]; ring
    have hpow : (3 : ℚ) ^ (A.b + armOdd A σ t) =
        (3 : ℚ) ^ (armOdd H σ t + (H.b + q)) := mul_left_cancel₀ hDne key
    have hexp := three_pow_inj hpow
    omega
  · intro hexpZ
    have hexp : A.b + armOdd A σ t = armOdd H σ t + (H.b + q) := by
      have h1 : ((A.b + armOdd A σ t : ℕ) : ℤ) =
          ((armOdd H σ t + (H.b + q) : ℕ) : ℤ) := by
        push_cast
        omega
      exact_mod_cast h1
    have hmul : ((A.D : ℚ) * (3 : ℚ) ^ (armOdd A σ t)) * (3 : ℚ) ^ (H.b + q) =
        ((H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t)) * (3 : ℚ) ^ (H.b + q) := by
      calc ((A.D : ℚ) * (3 : ℚ) ^ (armOdd A σ t)) * (3 : ℚ) ^ (H.b + q)
          = ((A.D : ℚ) * (3 : ℚ) ^ (H.b + q)) * (3 : ℚ) ^ (armOdd A σ t) := by ring
        _ = ((H.D : ℚ) * (3 : ℚ) ^ (A.b)) * (3 : ℚ) ^ (armOdd A σ t) := by rw [hSlope]
        _ = (H.D : ℚ) * (3 : ℚ) ^ (A.b + armOdd A σ t) := by rw [pow_add]; ring
        _ = (H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t + (H.b + q)) := by rw [hexp]
        _ = ((H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t)) * (3 : ℚ) ^ (H.b + q) := by
            rw [pow_add (3 : ℚ) (armOdd H σ t) (H.b + q)]; ring
    exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℚ) ≠ 0)) hmul

/-- Item (3): first-merger criterion on a cylinder. If the exponent
condition of item (2) holds at date `t` and the two arms' date-`t` states
agree at one representative `σ`, then they agree at every `j` in the
cylinder `σ mod 2^t`, as affine functions on the whole cylinder. -/
theorem arms_agree_on_cylinder {A H : Arm} {q t σ j : ℕ}
    (hSlope : (A.D : ℚ) * (3 : ℚ) ^ (H.b + q) = (H.D : ℚ) * (3 : ℚ) ^ (A.b))
    (hj : (2 : ℤ) ^ t ∣ (j : ℤ) - (σ : ℤ))
    (hexp : ((A.b : ℤ) + (armOdd A σ t : ℤ)) - ((H.b : ℤ) + (armOdd H σ t : ℤ)) =
      (q : ℤ))
    (hσ : armOrbit A σ t = armOrbit H σ t) :
    armOrbit A j t = armOrbit H j t := by
  have hinc := (increments_eq_iff hSlope).mpr hexp
  have dA := armOrbit_sub_cast A hj
  have dH := armOrbit_sub_cast H hj
  have hσℚ : ((armOrbit A σ t : ℤ) : ℚ) = ((armOrbit H σ t : ℤ) : ℚ) := by rw [hσ]
  have hexpr : ((A.D : ℚ) * (3 : ℚ) ^ (armOdd A σ t) / (2 : ℚ) ^ t) *
        ((j : ℚ) - (σ : ℚ)) =
      ((H.D : ℚ) * (3 : ℚ) ^ (armOdd H σ t) / (2 : ℚ) ^ t) * ((j : ℚ) - (σ : ℚ)) := by
    rw [hinc]
  have hℚ : ((armOrbit A j t : ℤ) : ℚ) = ((armOrbit H j t : ℤ) : ℚ) := by
    linarith [dA, dH, hσℚ, hexpr]
  exact_mod_cast hℚ

/-- Survival through date `t`: every prefix `u ≤ t` satisfies
`3^{b + o(u)} > 2^{f + u}`. -/
def survivesPrefix (A : Arm) (j t : ℕ) : Prop :=
  ∀ u ≤ t, 2 ^ (A.f + u) < 3 ^ (A.b + armOdd A j u)

/-- A merger of the two arms at date `t` at parameter `j`: states and
increments both agree. -/
def mergerAt (A H : Arm) (j t : ℕ) : Prop :=
  armOrbit A j t = armOrbit H j t ∧
    (A.D : ℚ) * (3 : ℚ) ^ (armOdd A j t) = (H.D : ℚ) * (3 : ℚ) ^ (armOdd H j t)

/-- A first merger at date `t`: a merger at `t`, survival of both arms
through `t`, and no merger at any earlier date. -/
def firstMerger (A H : Arm) (j t : ℕ) : Prop :=
  mergerAt A H j t ∧ survivesPrefix A j t ∧ survivesPrefix H j t ∧
    ∀ s < t, ¬ mergerAt A H j s

theorem survivesPrefix_of_le {A : Arm} {j t t' : ℕ}
    (h : survivesPrefix A j t') (ht : t ≤ t') : survivesPrefix A j t :=
  fun u hu => h u (le_trans hu ht)

theorem not_firstMerger_of_not_survives_left {A H : Arm} {j t t' : ℕ}
    (hfail : ¬ survivesPrefix A j t) (ht : t ≤ t') : ¬ firstMerger A H j t' := by
  intro hfm
  obtain ⟨-, hsurv, -, -⟩ := hfm
  exact hfail (survivesPrefix_of_le hsurv ht)

theorem not_firstMerger_of_not_survives_right {A H : Arm} {j t t' : ℕ}
    (hfail : ¬ survivesPrefix H j t) (ht : t ≤ t') : ¬ firstMerger A H j t' := by
  intro hfm
  obtain ⟨-, -, hsurv, -⟩ := hfm
  exact hfail (survivesPrefix_of_le hsurv ht)

/-- Item (4), earlier-merger half: if the arms already merged at an
earlier date `s < t` at `j`, then `t` is not a first merger at `j`. -/
theorem not_firstMerger_of_earlier_merger {A H : Arm} {j s t : ℕ}
    (hm : mergerAt A H j s) (hst : s < t) : ¬ firstMerger A H j t := by
  intro hfm
  obtain ⟨-, -, -, hmin⟩ := hfm
  exact hmin s hst hm

theorem armOdd_eq_of_congr_le (A : Arm) {t u : ℕ} (hu : u ≤ t) {j j' : ℕ}
    (hj : (2 : ℤ) ^ t ∣ (j' : ℤ) - (j : ℤ)) : armOdd A j' u = armOdd A j u := by
  have hdvd : (2 : ℤ) ^ u ∣ armX A j' - armX A j := by
    rw [armX_sub]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (2 : ℤ) hu) hj) A.D
  exact (oddCount_eq_of_congr_dvd hdvd).symm

/-- Item (4), survival half: if arm `A` fails survival at a prefix
`u ≤ t` at parameter `j`, then no descendant parameter `j' ≡ j (mod 2^t)`
has a first merger at any date `t' ≥ t`. -/
theorem not_firstMerger_descendant_of_survival_fail_left {A H : Arm} {j j' t t' u : ℕ}
    (hj : (2 : ℤ) ^ t ∣ (j' : ℤ) - (j : ℤ)) (hu : u ≤ t) (ht : t ≤ t')
    (hfail : ¬ (2 ^ (A.f + u) < 3 ^ (A.b + armOdd A j u))) :
    ¬ firstMerger A H j' t' := by
  intro hfm
  obtain ⟨-, hsurv, -, -⟩ := hfm
  have hsurv_u := hsurv u (le_trans hu ht)
  rw [armOdd_eq_of_congr_le A hu hj] at hsurv_u
  exact hfail hsurv_u

/-- Item (4), survival half for arm `H`. -/
theorem not_firstMerger_descendant_of_survival_fail_right {A H : Arm} {j j' t t' u : ℕ}
    (hj : (2 : ℤ) ^ t ∣ (j' : ℤ) - (j : ℤ)) (hu : u ≤ t) (ht : t ≤ t')
    (hfail : ¬ (2 ^ (H.f + u) < 3 ^ (H.b + armOdd H j u))) :
    ¬ firstMerger A H j' t' := by
  intro hfm
  obtain ⟨-, -, hsurv, -⟩ := hfm
  have hsurv_u := hsurv u (le_trans hu ht)
  rw [armOdd_eq_of_congr_le H hu hj] at hsurv_u
  exact hfail hsurv_u

end CollatzConjecture.CylinderFirstMerger
