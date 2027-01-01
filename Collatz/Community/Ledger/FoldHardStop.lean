import Mathlib

/-!
# Fold identity mod M_r, and first hard stops for an arbitrary map

Two independent, map-free / cycle-free statements (lean-114).

## Part A: the fold identity (break-B1 T7, confirmed by critic-326 §4)

Let `r ≥ 1`, `K = r K'`, `S = r S'`, and
`M_r = Σ_{k<r} 2^{S'k} 3^{K'(r-1-k)} = (2^S − 3^K)/(2^{S'} − 3^{K'})`
(`foldModulus`, `foldModulus_mul`). For an arbitrary exponent sequence
`t : ℕ → ℕ` (for a parity word: its clock `t_j = e_0+…+e_{j-1}`) put
`N = Σ_{i<K} 3^{K-1-i} 2^{t_i}`. With `θ = 2^{S'} 3^{-K'}` in `ZMod M_r`,

`N ≡ Σ_{j<K'} 3^{K-1-j} Σ_{k=1}^{r-1} θ^k (2^{t_{j+kK'} - kS'} − 2^{t_j})  (mod M_r)`,

i.e. `Σ_j 3^{K-1-j} Σ_{k=1}^{r-1} θ^k ((A_k − I)F)_j` with `F_j = 2^{t_j}` and
`A_k = 2^{-kS'} σ^{kK'}`. The core (`fold_identity`) is stated in any commutative
ring with two units `a, b` (images of 2 and 3) under the single hypothesis
`Σ_{k<r} a^{S'k} b^{K'(r-1-k)} = 0`; it uses `Σ_{k<r} θ^k = b^{-(r-1)K'} M_r = 0`
(critic-326). `fold_identity_zmod` is the instance in `ZMod M_r`;
`isUnit_two_three` shows the units exist when `S', K', r ≥ 1`.
No cycle, integrality or positivity hypothesis is used.

## Part B: first hard stops for any map (struct-hardstop §3.1, critic-325 §1)

For any `T : ℕ → ℕ`, `z` is hard if `z ≤ 2 T^n(z)` whenever `2^n ≤ z`
(anton n-980b285a20; same form as `FirstHardTail.warpHard`, here for an
arbitrary map). A map `ℕ+ → ℕ+` is covered by extending it to `ℕ` arbitrarily
at 0: only values on the orbit are used, and 0 is never needed.
* `exists_hard_le`: if `x < 2^k` there is `t ≤ k(k−1)/2` with `T^t x` hard
  (critic-325's sharp form; it is attained by an explicit map, not formalised).
* `IsFirstHard.lt_of_lt`: every value before the first hard date is strictly
  larger than the first hard value.
* `hardDate`, `hardDate_spec`, `hardDate_le`, `hardDate_strict_min`.
-/

namespace CollatzConjecture.Ceiling.FoldHardStop

open Finset

/-! ## Part A -/

section Fold

variable {R : Type*} [CommRing R] (a b : Rˣ)

/-- The monomial `a^x b^y` (integer exponents), as an element of `R`. -/
def E (x y : ℤ) : R := ((a ^ x * b ^ y : Rˣ) : R)

lemma E_mul (x y x' y' : ℤ) : E a b x y * E a b x' y' = E a b (x + x') (y + y') := by
  unfold E
  rw [← Units.val_mul, zpow_add, zpow_add, mul_mul_mul_comm]

lemma E_zero : E a b 0 0 = 1 := by simp [E]

lemma E_congr {x y x' y' : ℤ} (hx : x = x') (hy : y = y') : E a b x y = E a b x' y' := by
  subst hx; subst hy; rfl

/-- Split a sum over `range (r*K')` into `r` blocks of length `K'`. -/
lemma sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r K' : ℕ) :
    ∑ i ∈ range (r * K'), f i = ∑ k ∈ range r, ∑ j ∈ range K', f (k * K' + j) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- `Σ_{k<r} θ^k = 0` with `θ = a^{S'} b^{-K'}`, from the vanishing of `M_r`. -/
lemma sum_theta_eq_zero (S' K' r : ℕ)
    (hM : ∑ k ∈ range r, E a b ((S' : ℤ) * k) ((K' : ℤ) * ((r : ℤ) - 1 - k)) = 0) :
    ∑ k ∈ range r, E a b ((S' : ℤ) * k) (-((K' : ℤ) * k)) = 0 := by
  have h : E a b 0 ((K' : ℤ) * ((r : ℤ) - 1)) *
      ∑ k ∈ range r, E a b ((S' : ℤ) * k) (-((K' : ℤ) * k)) = 0 := by
    rw [mul_sum, ← hM]
    refine sum_congr rfl fun k _ => ?_
    rw [E_mul]; exact E_congr a b (by ring) (by ring)
  unfold E at h
  rwa [Units.mul_right_eq_zero] at h

/-- **Fold identity, ring core.** For any exponent sequence `t`, with
`θ^k = E(S'k, −K'k)`, `3^{K-1-j} = E(0, rK'−1−j)` and
`((A_k − I)F)_j = E(t_{j+kK'} − S'k, 0) − E(t_j, 0)`. -/
theorem fold_identity (S' K' r : ℕ) (t : ℕ → ℤ)
    (hM : ∑ k ∈ range r, E a b ((S' : ℤ) * k) ((K' : ℤ) * ((r : ℤ) - 1 - k)) = 0) :
    ∑ i ∈ range (r * K'), E a b (t i) ((r : ℤ) * K' - 1 - i) =
      ∑ j ∈ range K', ∑ k ∈ Ico 1 r,
        E a b ((S' : ℤ) * k) (-((K' : ℤ) * k)) * E a b 0 ((r : ℤ) * K' - 1 - j) *
          (E a b (t (j + k * K') - (S' : ℤ) * k) 0 - E a b (t j) 0) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp
  have hθ := sum_theta_eq_zero a b S' K' r hM
  rw [sum_range_eq_add_Ico _ hr] at hθ
  have hθ' : ∑ k ∈ Ico 1 r, E a b ((S' : ℤ) * k) (-((K' : ℤ) * k)) = -1 := by
    have h0 : E a b ((S' : ℤ) * ((0 : ℕ) : ℤ)) (-((K' : ℤ) * ((0 : ℕ) : ℤ))) = 1 := by
      simpa using E_zero a b
    rw [h0] at hθ
    linear_combination hθ
  rw [sum_range_mul_blocks, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  -- right side, block j
  have hR : ∑ k ∈ Ico 1 r,
        E a b ((S' : ℤ) * k) (-((K' : ℤ) * k)) * E a b 0 ((r : ℤ) * K' - 1 - j) *
          (E a b (t (j + k * K') - (S' : ℤ) * k) 0 - E a b (t j) 0) =
      ∑ k ∈ Ico 1 r, E a b (t (j + k * K')) ((r : ℤ) * K' - 1 - j - K' * k) +
        E a b (t j) ((r : ℤ) * K' - 1 - j) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, ← sum_mul, hθ']
    have h1 : ∀ k ∈ Ico 1 r,
        E a b ((S' : ℤ) * k) (-((K' : ℤ) * k)) * E a b 0 ((r : ℤ) * K' - 1 - j) *
          E a b (t (j + k * K') - (S' : ℤ) * k) 0 =
        E a b (t (j + k * K')) ((r : ℤ) * K' - 1 - j - K' * k) := by
      intro k _
      rw [E_mul, E_mul]; exact E_congr a b (by ring) (by ring)
    rw [sum_congr rfl h1, show E a b (t j) ((r : ℤ) * K' - 1 - j) =
        E a b 0 ((r : ℤ) * K' - 1 - j) * E a b (t j) 0 by
      rw [E_mul]; exact E_congr a b (by ring) (by ring)]
    ring
  rw [hR, sum_range_eq_add_Ico _ hr, add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    exact E_congr a b (by rw [add_comm]) (by push_cast; ring)
  · exact E_congr a b (by simp) (by push_cast; ring)

end Fold

/-- `M_r = Σ_{k<r} 2^{S'k} 3^{K'(r-1-k)}`. -/
def foldModulus (S' K' r : ℕ) : ℕ := ∑ k ∈ range r, 2 ^ (S' * k) * 3 ^ (K' * (r - 1 - k))

/-- `M_r (2^{S'} − 3^{K'}) = 2^{rS'} − 3^{rK'}`. -/
theorem foldModulus_mul (S' K' r : ℕ) :
    (foldModulus S' K' r : ℤ) * (2 ^ S' - 3 ^ K') = 2 ^ (r * S') - 3 ^ (r * K') := by
  unfold foldModulus
  push_cast
  have h := geom_sum₂_mul ((2 : ℤ) ^ S') ((3 : ℤ) ^ K') r
  simp only [← pow_mul] at h
  rw [mul_comm r S', mul_comm r K', ← h]

/-- 2 and 3 are units mod `M_r` when `S', K', r ≥ 1`. -/
theorem isUnit_two_three (S' K' r : ℕ) (hS : 0 < S') (hK : 0 < K') (hr : 0 < r) :
    IsUnit (2 : ZMod (foldModulus S' K' r)) ∧ IsUnit (3 : ZMod (foldModulus S' K' r)) := by
  have hdvd : (foldModulus S' K' r : ℤ) ∣ 2 ^ (r * S') - 3 ^ (r * K') :=
    ⟨_, (foldModulus_mul S' K' r).symm⟩
  obtain ⟨s1, hS1⟩ : ∃ m, r * S' = m + 1 := ⟨r * S' - 1, by have := Nat.mul_pos hr hS; omega⟩
  obtain ⟨k1, hK1⟩ : ∃ m, r * K' = m + 1 := ⟨r * K' - 1, by have := Nat.mul_pos hr hK; omega⟩
  have c2 : IsCoprime (2 : ℤ) (2 ^ (r * S') - 3 ^ (r * K')) := by
    have h3 : IsCoprime (2 : ℤ) (3 ^ (r * K')) :=
      IsCoprime.pow_right (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
    have : (2 : ℤ) ^ (r * S') - 3 ^ (r * K') = -(3 ^ (r * K')) + 2 * 2 ^ s1 := by
      rw [hS1, pow_succ]; ring
    rw [this]
    exact (h3.neg_right).add_mul_left_right _
  have c3 : IsCoprime (3 : ℤ) (2 ^ (r * S') - 3 ^ (r * K')) := by
    have h2 : IsCoprime (3 : ℤ) (2 ^ (r * S')) :=
      IsCoprime.pow_right (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
    have : (2 : ℤ) ^ (r * S') - 3 ^ (r * K') = 2 ^ (r * S') + 3 * (-(3 ^ k1)) := by
      rw [hK1, pow_succ]; ring
    rw [this]
    exact h2.add_mul_left_right _
  have u2 : Nat.Coprime 2 (foldModulus S' K' r) := by
    rw [← Nat.isCoprime_iff_coprime]; exact c2.of_isCoprime_of_dvd_right hdvd
  have u3 : Nat.Coprime 3 (foldModulus S' K' r) := by
    rw [← Nat.isCoprime_iff_coprime]; exact c3.of_isCoprime_of_dvd_right hdvd
  exact ⟨by simpa using (ZMod.unitOfCoprime 2 u2).isUnit,
    by simpa using (ZMod.unitOfCoprime 3 u3).isUnit⟩

/-- The word numerator `N = Σ_{i<K} 3^{K-1-i} 2^{t_i}`. -/
def wordN (t : ℕ → ℕ) (K : ℕ) : ℕ := ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ t i

/-- **Fold identity mod `M_r`** (break-B1 T7). `a`, `b` are the units 2 and 3 of
`ZMod M_r`, `θ = a^{S'} b^{-K'}`. -/
theorem fold_identity_zmod (S' K' r : ℕ) (t : ℕ → ℕ)
    (a b : (ZMod (foldModulus S' K' r))ˣ)
    (ha : (a : ZMod (foldModulus S' K' r)) = 2) (hb : (b : ZMod (foldModulus S' K' r)) = 3) :
    ((wordN t (r * K') : ℕ) : ZMod (foldModulus S' K' r)) =
      ∑ j ∈ range K', ∑ k ∈ Ico 1 r,
        (((a ^ S' * b⁻¹ ^ K') ^ k : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) *
          3 ^ (r * K' - 1 - j) *
          (2 ^ t (j + k * K') * (((a⁻¹) ^ (S' * k) : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) - 2 ^ t j) := by
  have hpa : ∀ n : ℕ, ((a ^ (n : ℤ) : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) = 2 ^ n := by
    intro n; rw [zpow_natCast, Units.val_pow_eq_pow_val, ha]
  have hpb : ∀ n : ℕ, ((b ^ (n : ℤ) : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) = 3 ^ n := by
    intro n; rw [zpow_natCast, Units.val_pow_eq_pow_val, hb]
  have hM : ∑ k ∈ range r, E a b ((S' : ℤ) * k) ((K' : ℤ) * ((r : ℤ) - 1 - k)) = 0 := by
    have h0 : ((∑ k ∈ range r, 2 ^ (S' * k) * 3 ^ (K' * (r - 1 - k)) : ℕ) :
        ZMod (foldModulus S' K' r)) = 0 := ZMod.natCast_self _
    rw [← h0]; push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have e1 : ((S' : ℤ) * k) = ((S' * k : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((K' : ℤ) * ((r : ℤ) - 1 - k)) = ((K' * (r - 1 - k) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    unfold E; rw [e1, e2, Units.val_mul, hpa, hpb]
  have key := fold_identity a b S' K' r (fun i => (t i : ℤ)) hM
  unfold wordN; simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have lhs : ∑ i ∈ range (r * K'), (3 : ZMod (foldModulus S' K' r)) ^ (r * K' - 1 - i) * 2 ^ t i
      = ∑ i ∈ range (r * K'), E a b (t i : ℤ) ((r : ℤ) * K' - 1 - i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have e : ((r : ℤ) * K' - 1 - i) = ((r * K' - 1 - i : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    unfold E; rw [e, Units.val_mul, hpa, hpb, mul_comm]
  rw [lhs, key]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
  have hj' := mem_range.mp hj
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at *
    · exact h
  have hθ : E a b ((S' : ℤ) * k) (-((K' : ℤ) * k)) =
      (((a ^ S' * b⁻¹ ^ K') ^ k : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) := by
    unfold E; congr 1
    rw [zpow_neg, show ((S' : ℤ) * k) = ((S' * k : ℕ) : ℤ) by push_cast; ring,
      show ((K' : ℤ) * k) = ((K' * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  have h3 : E a b 0 ((r : ℤ) * K' - 1 - j) = (3 : ZMod (foldModulus S' K' r)) ^ (r * K' - 1 - j) := by
    have hlt : j < r * K' := lt_of_lt_of_le hj' (Nat.le_mul_of_pos_left K' hr)
    have e : ((r : ℤ) * K' - 1 - j) = ((r * K' - 1 - j : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    unfold E; rw [e, zpow_zero, one_mul, hpb]
  have h4 : E a b ((t (j + k * K') : ℤ) - (S' : ℤ) * k) 0 =
      2 ^ t (j + k * K') * (((a⁻¹) ^ (S' * k) : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) := by
    unfold E
    rw [zpow_zero, mul_one, zpow_sub, Units.val_mul, hpa,
      show ((S' : ℤ) * k) = ((S' * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, inv_pow]
  have h5 : E a b (t j : ℤ) 0 = (2 : ZMod (foldModulus S' K' r)) ^ t j := by
    unfold E; rw [zpow_zero, mul_one, hpa]
  rw [hθ, h3, h4, h5]

/-- Integrality mod `M_r` is exactly the vanishing of the fold sum. -/
theorem dvd_iff_fold_sum_zero (S' K' r : ℕ) (t : ℕ → ℕ)
    (a b : (ZMod (foldModulus S' K' r))ˣ)
    (ha : (a : ZMod (foldModulus S' K' r)) = 2) (hb : (b : ZMod (foldModulus S' K' r)) = 3) :
    foldModulus S' K' r ∣ wordN t (r * K') ↔
      ∑ j ∈ range K', ∑ k ∈ Ico 1 r,
        (((a ^ S' * b⁻¹ ^ K') ^ k : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) *
          3 ^ (r * K' - 1 - j) *
          (2 ^ t (j + k * K') * (((a⁻¹) ^ (S' * k) : (ZMod (foldModulus S' K' r))ˣ) : ZMod (foldModulus S' K' r)) - 2 ^ t j) = 0 := by
  rw [← fold_identity_zmod S' K' r t a b ha hb, ZMod.natCast_eq_zero_iff]

/-! ## Part B -/

section HardStop

variable (T : ℕ → ℕ)

/-- Anton's hard value, for an arbitrary map `T`. -/
def Hard (z : ℕ) : Prop := ∀ n : ℕ, 2 ^ n ≤ z → z ≤ 2 * T^[n] z

lemma hard_zero : Hard T 0 := by
  intro n h; have := Nat.one_le_two_pow (n := n); omega

lemma hard_one : Hard T 1 := by
  intro n h
  have : n = 0 := by
    by_contra hn; have := Nat.one_lt_two_pow hn; omega
  subst this; simp

/-- `t` is the first hard date on the orbit of `x`. -/
def IsFirstHard (x t : ℕ) : Prop := Hard T (T^[t] x) ∧ ∀ i < t, ¬ Hard T (T^[i] x)

private lemma tri_step (k : ℕ) : k * (k - 1) / 2 + k = (k + 1) * (k + 1 - 1) / 2 := by
  have h : (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 := by
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

/-- **Deadline.** If `x < 2^k`, some `t ≤ k(k−1)/2` has `T^t x` hard. -/
theorem exists_hard_le (k : ℕ) : ∀ x, x < 2 ^ k → ∃ t ≤ k * (k - 1) / 2, Hard T (T^[t] x) := by
  induction k with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    exact ⟨0, le_rfl, by simpa [this] using hard_zero T⟩
  | succ k ih =>
    intro x hx
    by_cases hh : Hard T x
    · exact ⟨0, Nat.zero_le _, by simpa using hh⟩
    · simp only [Hard, not_forall, not_le] at hh
      obtain ⟨n, hn, hlt⟩ := hh
      have hnk : n ≤ k := by
        have : 2 ^ n < 2 ^ (k + 1) := lt_of_le_of_lt hn hx
        have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
        omega
      have hy : T^[n] x < 2 ^ k := by
        rw [pow_succ] at hx; omega
      obtain ⟨t', ht', hard⟩ := ih _ hy
      refine ⟨t' + n, ?_, by rwa [Function.iterate_add_apply]⟩
      rw [← tri_step]; omega

theorem exists_hard (x : ℕ) : ∃ t, Hard T (T^[t] x) :=
  let ⟨t, _, h⟩ := exists_hard_le T x x (Nat.lt_two_pow_self)
  ⟨t, h⟩

/-- **Strict minimum.** Every value before the first hard date exceeds the
first hard value. -/
theorem IsFirstHard.lt_of_lt {x t : ℕ} (v : IsFirstHard T x t) {i : ℕ} (hi : i < t) :
    T^[t] x < T^[i] x := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨j0, hj0, hmin⟩ := exists_min_image (range t) (fun k => T^[k] x)
    ⟨i, mem_range.mpr hi⟩
  have hj0t := mem_range.mp hj0
  have hwz : T^[j0] x ≤ T^[t] x := (hmin i (mem_range.mpr hi)).trans hle
  apply v.2 j0 hj0t
  intro n hn
  rw [← Function.iterate_add_apply]
  rcases lt_or_ge (n + j0) t with h | h
  · have := hmin (n + j0) (mem_range.mpr h); omega
  · have hr : 2 ^ (n + j0 - t) ≤ T^[t] x :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hn.trans hwz)
    have p := v.1 _ hr
    rw [← Function.iterate_add_apply, show n + j0 - t + t = n + j0 by omega] at p
    omega

open scoped Classical in
/-- The first hard date on the orbit of `x`. -/
noncomputable def hardDate (x : ℕ) : ℕ := Nat.find (exists_hard T x)

open scoped Classical in
theorem hardDate_isFirstHard (x : ℕ) : IsFirstHard T x (hardDate T x) :=
  ⟨Nat.find_spec (exists_hard T x), fun _ hi => Nat.find_min (exists_hard T x) hi⟩

theorem hardDate_spec (x : ℕ) : Hard T (T^[hardDate T x] x) :=
  (hardDate_isFirstHard T x).1

open scoped Classical in
/-- **Deadline for the first hard date**: `x < 2^k ⇒ t(x) ≤ k(k−1)/2`. -/
theorem hardDate_le {x k : ℕ} (hx : x < 2 ^ k) : hardDate T x ≤ k * (k - 1) / 2 := by
  obtain ⟨t, ht, h⟩ := exists_hard_le T k x hx
  exact (Nat.find_min' (exists_hard T x) h).trans ht

/-- Strict minimum at the first hard date. -/
theorem hardDate_strict_min {x i : ℕ} (hi : i < hardDate T x) :
    T^[hardDate T x] x < T^[i] x :=
  (hardDate_isFirstHard T x).lt_of_lt T hi

/-- The first hard date is unique. -/
theorem IsFirstHard.eq_hardDate {x t : ℕ} (v : IsFirstHard T x t) : t = hardDate T x := by
  have w := hardDate_isFirstHard T x
  rcases lt_trichotomy t (hardDate T x) with h | h | h
  · exact absurd v.1 (w.2 t h)
  · exact h
  · exact absurd w.1 (v.2 _ h)

end HardStop

end CollatzConjecture.Ceiling.FoldHardStop
