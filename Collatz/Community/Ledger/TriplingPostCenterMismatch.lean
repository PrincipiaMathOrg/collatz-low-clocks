import Mathlib

/-!
# Post-center mismatch holding times and the killed-walk Green kernel

Elementary links of findings n-421b5da6fb (the synchronized post-center tail), for the exact
fair-bit chain of n-c1d3deb826 on states `(d, z)` (`L = 3^d R + z`).

* `child`: the fair-bit transition, `child_eq_formula`: it is the formula of the note.
* `hold_le_of_dvd`: for `d > 0` and `T = v₂(3^d-1)` (given by divisibility), `2^n` times the
  expected number of bits (among the first `n`) read before the exponent changes is at most
  `2^n (T + 2)`, uniformly in the offset.
* `hold_zero_le`: at `d = 0`, the same count is at most `2^n (k+1)` when `2^(k+1) ∤ z`.
* `green_step`, `visits_le`, `green_le`: `2 min(i,j) (R - max(i,j)) / R` solves the first-step
  equation of the simple walk killed at `0` and `R`, and bounds its expected visits.
-/
namespace CollatzConjecture.TriplingPostCenterMismatch

open Finset

/-- The fair-bit transition on `(d, z)`; `e` is the fresh bit. -/
def child (s : ℕ × ℤ) (e : Bool) : ℕ × ℤ :=
  if s.2 % 2 = 0 then
    (s.1, if s.1 = 0 then |(if e then (3 * s.2 + 1 - 3 ^ s.1) / 2 else s.2 / 2)|
      else (if e then (3 * s.2 + 1 - 3 ^ s.1) / 2 else s.2 / 2))
  else if e then
    if s.1 = 0 then (1, (1 - 3 * s.2) / 2)
    else (s.1 - 1, if s.1 - 1 = 0 then |(s.2 - 3 ^ (s.1 - 1)) / 2|
      else (s.2 - 3 ^ (s.1 - 1)) / 2)
  else (s.1 + 1, (3 * s.2 + 1) / 2)

/-- The transition as written in n-c1d3deb826: `f = (e+z) mod 2`, `j' = d+f-e`, new offset
`(3^f z + f - 3^j' e)/2`, arms exchanged when `j' = -1`, absolute value at `j' = 0`. -/
def childFormula (s : ℕ × ℤ) (e : Bool) : ℕ × ℤ :=
  if s.1 + (((if e then 1 else 0) + s.2) % 2).toNat < (if e then 1 else 0) then
    (1, (1 - 3 * s.2) / 2)
  else
    (s.1 + (((if e then 1 else 0) + s.2) % 2).toNat - (if e then 1 else 0),
      if s.1 + (((if e then 1 else 0) + s.2) % 2).toNat - (if e then 1 else 0) = 0 then
        |(3 ^ (((if e then 1 else 0) + s.2) % 2).toNat * s.2
            + ((((if e then 1 else 0) + s.2) % 2).toNat : ℤ)
            - 3 ^ (s.1 + (((if e then 1 else 0) + s.2) % 2).toNat - (if e then 1 else 0))
              * (if e then 1 else 0)) / 2|
      else
        (3 ^ (((if e then 1 else 0) + s.2) % 2).toNat * s.2
            + ((((if e then 1 else 0) + s.2) % 2).toNat : ℤ)
            - 3 ^ (s.1 + (((if e then 1 else 0) + s.2) % 2).toNat - (if e then 1 else 0))
              * (if e then 1 else 0)) / 2)

theorem child_eq_formula (s : ℕ × ℤ) (e : Bool) : child s e = childFormula s e := by
  rcases s with ⟨d, z⟩
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · have h1 : (1 + z) % 2 = 1 := by omega
    cases e
    · by_cases hd : d = 0 <;> simp [child, childFormula, h, hd]
    · by_cases hd : d = 0 <;> simp [child, childFormula, h, h1, hd]
  · have h1 : (1 + z) % 2 = 0 := by omega
    cases e
    · simp [child, childFormula, h]
    · by_cases hd : d = 0
      · simp [child, childFormula, h, h1, hd]
      · have hd' : ¬ d < 1 := by omega
        by_cases hd1 : d - 1 = 0 <;> simp [child, childFormula, h, h1, hd, hd', hd1]

theorem child_even (d : ℕ) (z : ℤ) (e : Bool) (h : z % 2 = 0) : (child (d, z) e).1 = d := by
  simp [child, h]

theorem child_odd (d : ℕ) (z : ℤ) (e : Bool) (h : z % 2 = 1) : (child (d, z) e).1 ≠ d := by
  cases e
  · simp [child, h]
  · by_cases hd : d = 0
    · simp [child, h, hd]
    · simp [child, h, hd]; omega

theorem child_false_snd (d : ℕ) (hd : 0 < d) (z : ℤ) (h : z % 2 = 0) :
    (child (d, z) false).2 = z / 2 := by
  simp [child, h, hd.ne']

theorem child_true_snd (d : ℕ) (hd : 0 < d) (z : ℤ) (h : z % 2 = 0) :
    (child (d, z) true).2 = (3 * z + 1 - 3 ^ d) / 2 := by
  simp [child, h, hd.ne']

/-! ## Holding times -/

/-- `2^n` times the expected number of bits, among the first `n`, read up to and including the
first bit read at an odd offset, when an even offset `z` moves to `g0 z` or `g1 z`. -/
def hc (g0 g1 : ℤ → ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, z => 2 ^ (n + 1) + if z % 2 = 0 then hc g0 g1 n (g0 z) + hc g0 g1 n (g1 z) else 0

theorem hc_low (g0 g1 : ℤ → ℤ) (T : ℕ)
    (h : ∀ k < T, ∀ z : ℤ, z % 2 = 0 → ¬ (2 : ℤ) ^ (k + 1) ∣ z →
      ¬ (2 : ℤ) ^ k ∣ g0 z ∧ ¬ (2 : ℤ) ^ k ∣ g1 z) :
    ∀ k ≤ T, ∀ (n : ℕ) (z : ℤ), ¬ (2 : ℤ) ^ k ∣ z → hc g0 g1 n z ≤ 2 ^ n * k := by
  intro k
  induction k with
  | zero => intro _ n z hz; exact absurd (by simp) hz
  | succ k ih =>
    intro hk n z hz
    cases n with
    | zero => simp [hc]
    | succ n =>
      have e : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
      by_cases hev : z % 2 = 0
      · obtain ⟨h0, h1⟩ := h k (by omega) z hev hz
        have a := ih (by omega) n _ h0
        have b := ih (by omega) n _ h1
        simp only [hc, if_pos hev]
        rw [e]
        nlinarith
      · simp only [hc, if_neg hev]
        rw [e]
        nlinarith [pow_pos (two_pos : (0 : ℕ) < 2) n]

theorem hc_high (g0 g1 : ℤ → ℤ) (T : ℕ)
    (h : ∀ k < T, ∀ z : ℤ, z % 2 = 0 → ¬ (2 : ℤ) ^ (k + 1) ∣ z →
      ¬ (2 : ℤ) ^ k ∣ g0 z ∧ ¬ (2 : ℤ) ^ k ∣ g1 z)
    (h2 : ∀ z : ℤ, z % 2 = 0 → (2 : ℤ) ^ T ∣ z →
      ¬ (2 : ℤ) ^ T ∣ g0 z ∨ ¬ (2 : ℤ) ^ T ∣ g1 z) :
    ∀ (n : ℕ) (z : ℤ), hc g0 g1 n z ≤ 2 ^ n * (T + 2) := by
  intro n
  induction n with
  | zero => intro z; simp [hc]
  | succ n ih =>
    intro z
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    by_cases hev : z % 2 = 0
    · by_cases hT : (2 : ℤ) ^ T ∣ z
      · simp only [hc, if_pos hev]
        rw [e]
        rcases h2 z hev hT with h0 | h1
        · have a := hc_low g0 g1 T h T le_rfl n _ h0
          have b := ih (g1 z)
          nlinarith
        · have a := hc_low g0 g1 T h T le_rfl n _ h1
          have b := ih (g0 z)
          nlinarith
      · have a := hc_low g0 g1 T h T le_rfl (n + 1) z hT
        nlinarith [pow_pos (two_pos : (0 : ℕ) < 2) (n + 1)]
    · simp only [hc, if_neg hev]
      rw [e]
      nlinarith [pow_pos (two_pos : (0 : ℕ) < 2) n]

theorem half_dvd {k : ℕ} {z : ℤ} (hev : z % 2 = 0) (h : (2 : ℤ) ^ k ∣ z / 2) :
    (2 : ℤ) ^ (k + 1) ∣ z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
  rw [Int.mul_ediv_cancel_left w (by norm_num)] at h
  rw [pow_succ']
  exact mul_dvd_mul_left 2 h

theorem dvd_of_three_mul {k : ℕ} {z : ℤ} (h : (2 : ℤ) ^ k ∣ 3 * z) : (2 : ℤ) ^ k ∣ z :=
  (IsCoprime.pow_left (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩)).dvd_of_dvd_mul_left h

/-- The generic holding bound: offsets move by `z ↦ z/2` or `z ↦ (3z-c)/2` while even, and
`v₂(c) = T ≥ 1`. -/
theorem hc_le (c : ℤ) (T : ℕ) (hT : 1 ≤ T) (hc1 : (2 : ℤ) ^ T ∣ c)
    (hc2 : ¬ (2 : ℤ) ^ (T + 1) ∣ c) (n : ℕ) (z : ℤ) :
    hc (fun z => z / 2) (fun z => (3 * z - c) / 2) n z ≤ 2 ^ n * (T + 2) := by
  have c2 : c % 2 = 0 := by
    have : (2 : ℤ) ∣ c := (dvd_pow_self 2 (by omega : T ≠ 0)).trans hc1
    omega
  apply hc_high
  · intro k hk z hev hz
    refine ⟨fun hd => hz (half_dvd hev hd), fun hd => ?_⟩
    have hd' : (2 : ℤ) ^ k ∣ (3 * z - c) / 2 := hd
    have hc' : (2 : ℤ) ^ (k + 1) ∣ c := (pow_dvd_pow 2 (by omega)).trans hc1
    have h3 := half_dvd (z := 3 * z - c) (by omega) hd'
    have h4 : (2 : ℤ) ^ (k + 1) ∣ 3 * z := by simpa using dvd_add h3 hc'
    exact hz (dvd_of_three_mul h4)
  · intro z hev hTz
    by_cases hb : (2 : ℤ) ^ (T + 1) ∣ z
    · right
      intro hd
      have hd' : (2 : ℤ) ^ T ∣ (3 * z - c) / 2 := hd
      have h3 := half_dvd (z := 3 * z - c) (by omega) hd'
      have h4 : (2 : ℤ) ^ (T + 1) ∣ c := by simpa using dvd_sub (Dvd.dvd.mul_left hb 3) h3
      exact hc2 h4
    · left
      intro hd
      exact hb (half_dvd hev hd)

/-- `2^n` times the expected number of bits, among the first `n`, read from `(d, z)` before the
exponent `d` changes (the changing bit included). -/
def hold (d : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, z => 2 ^ (n + 1) +
      ((if (child (d, z) false).1 = d then hold d n (child (d, z) false).2 else 0) +
       (if (child (d, z) true).1 = d then hold d n (child (d, z) true).2 else 0))

theorem hold_eq_hc (d : ℕ) (n : ℕ) (z : ℤ) :
    hold d n z = hc (fun z => (child (d, z) false).2) (fun z => (child (d, z) true).2) n z := by
  induction n generalizing z with
  | zero => simp [hold, hc]
  | succ n ih =>
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · simp only [hold, hc, if_pos h, if_pos (child_even d z false h),
        if_pos (child_even d z true h), ih]
    · have h' : ¬ z % 2 = 0 := by omega
      simp only [hold, hc, if_neg h', if_neg (child_odd d z false h),
        if_neg (child_odd d z true h)]

theorem hc_congr (g0 g1 g0' g1' : ℤ → ℤ) (h0 : ∀ z : ℤ, z % 2 = 0 → g0 z = g0' z)
    (h1 : ∀ z : ℤ, z % 2 = 0 → g1 z = g1' z) (n : ℕ) (z : ℤ) :
    hc g0 g1 n z = hc g0' g1' n z := by
  induction n generalizing z with
  | zero => simp [hc]
  | succ n ih =>
    by_cases h : z % 2 = 0
    · simp only [hc, if_pos h, h0 z h, h1 z h, ih]
    · simp only [hc, if_neg h]

/-- Mismatch holding time, divisibility form: for `d > 0` and `T = v₂(3^d-1)`, uniformly in the
offset `z`, the expected number of bits among the first `n` read before `d` changes is at most
`T + 2`. -/
theorem hold_le_of_dvd (d : ℕ) (hd : 0 < d) (T : ℕ) (hc1 : (2 : ℤ) ^ T ∣ (3 ^ d - 1 : ℤ))
    (hc2 : ¬ (2 : ℤ) ^ (T + 1) ∣ (3 ^ d - 1 : ℤ)) (n : ℕ) (z : ℤ) :
    hold d n z ≤ 2 ^ n * (T + 2) := by
  have two : (2 : ℤ) ∣ 3 ^ d - 1 := by
    have h := sub_dvd_pow_sub_pow (3 : ℤ) 1 d
    rw [one_pow] at h
    rwa [show (3 : ℤ) - 1 = 2 by norm_num] at h
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · exact absurd (by rw [zero_add, pow_one]; exact two) hc2
    · exact h
  rw [hold_eq_hc, hc_congr _ _ (fun z => z / 2) (fun z => (3 * z - (3 ^ d - 1)) / 2)
    (fun z h => child_false_snd d hd z h)
    (fun z h => by rw [child_true_snd d hd z h]; congr 1; ring)]
  exact hc_le (3 ^ d - 1) T hT hc1 hc2 n z

/-- At `d = 0` the holding time is at most `k+1` when `2^(k+1) ∤ z` (it is `1 + v₂(z)`). -/
theorem hold_zero_le (k n : ℕ) (z : ℤ) (hz : ¬ (2 : ℤ) ^ (k + 1) ∣ z) :
    hold 0 n z ≤ 2 ^ n * (k + 1) := by
  rw [hold_eq_hc, hc_congr _ _ (fun z => |z / 2|) (fun z => |(3 * z) / 2|)
    (fun z h => by simp [child, h]) (fun z h => by simp [child, h])]
  have := hc_low (fun z => |z / 2|) (fun z => |(3 * z) / 2|) (k + 1) (by
    intro j _ z hev hz
    refine ⟨fun hd => hz (half_dvd hev ((dvd_abs _ _).mp hd)), fun hd => ?_⟩
    have h3 := half_dvd (z := 3 * z) (by omega) ((dvd_abs _ _).mp hd)
    exact hz (dvd_of_three_mul h3)) (k + 1) le_rfl n z hz
  exact_mod_cast this

/-! ## The killed simple walk -/

/-- `R` times the Green kernel: `2 min(i,j) (R - max(i,j))`. -/
def green (R i j : ℕ) : ℤ := if i ≤ j then 2 * i * (R - j) else 2 * j * (R - i)

theorem green_eq (R i j : ℕ) : green R i j = 2 * (min i j : ℕ) * ((R : ℤ) - (max i j : ℕ)) := by
  unfold green
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right (by omega), max_eq_left (by omega)]

/-- The first-step equation with zero boundary. -/
theorem green_step (R i j : ℕ) (hi : 0 < i) :
    2 * green R i j = (if i = j then 2 * (R : ℤ) else 0) + green R (i - 1) j + green R (i + 1) j := by
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [green, Nat.add_sub_cancel]
  split_ifs <;> first
    | omega
    | (have hji : j = i := (by omega); subst hji; push_cast; ring)
    | (subst_vars; push_cast; ring)

theorem green_zero (R j : ℕ) : green R 0 j = 0 := by simp [green]

theorem green_top (R j : ℕ) (hj : j ≤ R) : green R R j = 0 := by
  unfold green
  split_ifs with h
  · have : j = R := by omega
    subst this; simp
  · simp

theorem green_nonneg (R i j : ℕ) (hi : i ≤ R) (hj : j ≤ R) : 0 ≤ green R i j := by
  unfold green
  have h1 : (0 : ℤ) ≤ (R : ℤ) - j := by omega
  have h2 : (0 : ℤ) ≤ (R : ℤ) - i := by omega
  split_ifs <;> positivity

theorem green_le (R i j : ℕ) (hi : i ≤ R) (hj : j ≤ R) : green R i j ≤ 2 * i * R := by
  unfold green
  split_ifs with h
  · have : (0 : ℤ) ≤ (i : ℤ) * j := by positivity
    nlinarith
  · have h1 : (j : ℤ) ≤ i := by omega
    have h2 : (0 : ℤ) ≤ (R : ℤ) - i := by omega
    have h3 : (0 : ℤ) ≤ (i : ℤ) := by positivity
    nlinarith

/-- `2^n` times the expected number of visits to `j`, among the first `n` times, of the simple
symmetric walk from `i` killed on leaving the open interval `(0, R)`. -/
def visits (R j : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => if 0 < i ∧ i < R then
      (if i = j then 2 ^ (n + 1) else 0) + visits R j n (i - 1) + visits R j n (i + 1) else 0

/-- Expected visits are bounded by the Green kernel. -/
theorem visits_le (R j : ℕ) (hj : j ≤ R) (n i : ℕ) (hi : i ≤ R) :
    (R : ℤ) * visits R j n i ≤ 2 ^ n * green R i j := by
  induction n generalizing i with
  | zero => simpa [visits] using green_nonneg R i j hi hj
  | succ n ih =>
    by_cases hin : 0 < i ∧ i < R
    · have a := ih (i - 1) (by omega)
      have b := ih (i + 1) (by omega)
      have s := green_step R i j hin.1
      simp only [visits, if_pos hin]
      push_cast
      rw [pow_succ]
      by_cases hij : i = j
      · rw [if_pos hij] at s ⊢
        nlinarith [pow_pos (two_pos : (0 : ℤ) < 2) n]
      · rw [if_neg hij] at s ⊢
        nlinarith [pow_pos (two_pos : (0 : ℤ) < 2) n]
    · simp only [visits, if_neg hin]
      have := green_nonneg R i j hi hj
      have : (0 : ℤ) < 2 ^ (n + 1) := by positivity
      simp only [Nat.cast_zero, mul_zero]
      positivity

theorem visits_le_two_mul (R j : ℕ) (hj : j ≤ R) (n i : ℕ) (hi : i ≤ R) :
    visits R j n i ≤ 2 ^ n * (2 * i) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · cases n <;> simp [visits]
  · have a := visits_le R j hj n i hi
    have b := green_le R i j hi hj
    have hR' : (0 : ℤ) < R := by exact_mod_cast hR
    have p : (0 : ℤ) < 2 ^ n := by positivity
    have : (R : ℤ) * visits R j n i ≤ R * (2 ^ n * (2 * i)) := by nlinarith
    have := le_of_mul_le_mul_left this hR'
    exact_mod_cast this

#print axioms child_eq_formula
#print axioms hold_le_of_dvd
#print axioms hold_zero_le
#print axioms green_step
#print axioms visits_le
#print axioms visits_le_two_mul
end CollatzConjecture.TriplingPostCenterMismatch
