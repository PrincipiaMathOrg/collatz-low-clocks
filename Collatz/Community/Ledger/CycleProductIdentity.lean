import Mathlib

/-!
# Cycle product identity, and the denominator of the cycle potential

## (A) Cycle product identity (root-pos §4, critic-117 §3)

A cycle `x₀, …, x_{L-1}`, `x_L = x₀`, whose steps are
`2^(e i) · x_{i+1} = 3 x_i + d` (odd-type steps `i`) or `= x_i` (even-type steps), satisfies

* `cycle_poly`:    `∏_{odd i} (3 x_i + d) = 2^K · ∏_{odd i} x_i`,  `K = ∑_{i<L} e i`
  (any commutative domain; only the even-type points need to be nonzero);
* `cycle_product`: `∏_{odd i} (1 + d/(3 x_i)) = 2^K / 3^J`,  `J = #odd steps` (any field, `3 ≠ 0`).

Here `K` is the total number of divisions by 2, so this covers `T_d` (`e ≡ 1`, `K = L`), the
Syracuse map (all steps odd-type, `e i = v₂(3x_i+d)`) and anything in between.  The generic
telescoping facts are `prod_shift`, `prod_ratio_cycle` (`∏ x_{i+1}/x_i = 1`) and
`prod_mult_cycle` (`x_{i+1} = m_i x_i ⇒ ∏ m_i = 1`).
For the integer map `T d x = x/2` (x even), `(3x+d)/2` (x odd), `d` odd:
`T_cycle_poly` (in ℤ) and `T_cycle_product` (in ℚ): `∏_{odd x_i} (1 + d/(3x_i)) = 2^L/3^J`.

## (B) The potential's denominator (denom §1.1, §1.3; critic-118 item 1)

Word `e : ℕ → ℕ` (period `K`), `P t = e 0 + … + e (t-1)`, `S = P K`, `D = 2^S − 3^K`.
A potential of `c` is `λ` with `c_{j+1} = 2^{e_j} λ_j − 3 λ_{j+1}` (i.e. `c = Mᵀλ`), `λ_K = λ_0`.

* `potential_formula`: `D · λ_0 = L_0 := ∑_{t=1}^{K} c_t 3^{t−1} 2^{S−P_t}` (exact, over ℚ; telescoping
  `c_{t+1} ω_{t+1} = 3(λ_t ω_t − λ_{t+1} ω_{t+1})`, `ω_t = 3^t/2^{P_t}`).
* `Lpot_mod`, `Lpot_mod_dot`: in `ZMod n`, `n ∣ D`, `2h = 1`: `L_0 ≡ 3^{K−1} (c·ω)` with
  `ω_t = 3^t h^{P_t}`.
* periodic data, every coordinate: `potential_formula_shift` (`D λ_j = L_j`) and
  **`omega_mul_Lpot_shift`**: `ω_j · L_j ≡ 3^{K−1} (c·ω)`, i.e. `Dλ ≡ 3^{K−1}(c·ω)ω^{−1} (mod D)`.
* **`int_iff`**: (`K ≥ 1`, `D ≠ 0`) `λ ∈ ℤ^K ⇔ D ∣ c·ω` (stated as `c·ω = 0` in `ZMod |D|`);
  `int_zero_iff`: the same holds coordinatewise (one coordinate integral ⇒ all).
* `dot_x_eq_sum`: if `Mx = 1` (`2^{e_j} x_{j+1} − 3 x_j = 1`) then `c·x = ∑ λ`.
* **`mem_I_iff`**: `c ∈ I` (an integral potential with `∑ λ = 0`) `⇔ c·x = 0 ∧ D ∣ c·ω`.
-/

namespace CollatzConjecture.CycleProductIdentity

open Finset

/-! ## (A) Cycle product identity -/

/-- Shifting a cyclic product by one place. -/
theorem prod_shift {M : Type*} [CommMonoid M] (x : ℕ → M) (L : ℕ) (hper : x L = x 0) :
    ∏ i ∈ range L, x (i + 1) = ∏ i ∈ range L, x i := by
  cases L with
  | zero => simp
  | succ n =>
    rw [prod_range_succ (fun i => x (i + 1)), hper, prod_range_succ' x]

/-- Shifting a cyclic sum by one place. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] (x : ℕ → M) (L : ℕ) (hper : x L = x 0) :
    ∑ i ∈ range L, x (i + 1) = ∑ i ∈ range L, x i := by
  cases L with
  | zero => simp
  | succ n =>
    rw [sum_range_succ (fun i => x (i + 1)), hper, sum_range_succ' x]

/-- Around a cycle of nonzero values the ratios multiply to 1. -/
theorem prod_ratio_cycle {F : Type*} [Field F] (x : ℕ → F) (L : ℕ)
    (hx : ∀ i < L, x i ≠ 0) (hper : x L = x 0) :
    ∏ i ∈ range L, x (i + 1) / x i = 1 := by
  rw [prod_div_distrib, prod_shift x L hper]
  exact div_self (prod_ne_zero_iff.2 fun i hi => hx i (mem_range.1 hi))

/-- A general function on a finite cycle: if `x_{i+1} = m_i x_i` with all `x_i ≠ 0`, then
`∏ m_i = 1`. -/
theorem prod_mult_cycle {F : Type*} [Field F] (x m : ℕ → F) (L : ℕ)
    (hx : ∀ i < L, x i ≠ 0) (hper : x L = x 0) (hstep : ∀ i < L, x (i + 1) = m i * x i) :
    ∏ i ∈ range L, m i = 1 := by
  rw [← prod_ratio_cycle x L hx hper]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [hstep i hi, mul_div_assoc, div_self (hx i hi), mul_one]

/-- **Cycle product identity, polynomial form.**  Steps `2^(e i) x_{i+1} = 3 x_i + d` (odd-type)
or `x_i` (even-type), around a cycle: `∏_{odd}(3x_i + d) = 2^K ∏_{odd} x_i`, `K = ∑ e i`. -/
theorem cycle_poly {R : Type*} [CommRing R] [IsDomain R] (x : ℕ → R) (L : ℕ)
    (odd : ℕ → Prop) [DecidablePred odd] (e : ℕ → ℕ) (d : R)
    (hx : ∀ i < L, ¬ odd i → x i ≠ 0) (hper : x L = x 0)
    (hstep : ∀ i < L, 2 ^ e i * x (i + 1) = if odd i then 3 * x i + d else x i) :
    ∏ i ∈ (range L).filter odd, (3 * x i + d)
      = 2 ^ (∑ i ∈ range L, e i) * ∏ i ∈ (range L).filter odd, x i := by
  have h1 : ∏ i ∈ range L, (2 ^ e i * x (i + 1))
      = ∏ i ∈ range L, (if odd i then 3 * x i + d else x i) :=
    prod_congr rfl fun i hi => hstep i (mem_range.1 hi)
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_shift x L hper, prod_ite,
    ← prod_filter_mul_prod_filter_not (range L) odd] at h1
  have hB : ∏ i ∈ (range L).filter (fun i => ¬ odd i), x i ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => by
      rw [mem_filter, mem_range] at hi
      exact hx i hi.1 hi.2
  apply mul_right_cancel₀ hB
  linear_combination -h1

/-- **Cycle product identity.**  `∏_{odd} (1 + d/(3 x_i)) = 2^K / 3^J`, with `K = ∑ e i` the
total number of divisions by 2 and `J` the number of odd-type steps. -/
theorem cycle_product {F : Type*} [Field F] (x : ℕ → F) (L : ℕ)
    (odd : ℕ → Prop) [DecidablePred odd] (e : ℕ → ℕ) (d : F) (h3 : (3 : F) ≠ 0)
    (hx : ∀ i < L, x i ≠ 0) (hper : x L = x 0)
    (hstep : ∀ i < L, 2 ^ e i * x (i + 1) = if odd i then 3 * x i + d else x i) :
    ∏ i ∈ (range L).filter odd, (1 + d / (3 * x i))
      = 2 ^ (∑ i ∈ range L, e i) / 3 ^ ((range L).filter odd).card := by
  have hxo : ∀ i ∈ (range L).filter odd, x i ≠ 0 := fun i hi =>
    hx i (mem_range.1 (mem_filter.1 hi).1)
  have hA : ∏ i ∈ (range L).filter odd, x i ≠ 0 := prod_ne_zero_iff.2 hxo
  have hc : ∀ i ∈ (range L).filter odd, 1 + d / (3 * x i) = (3 * x i + d) / (3 * x i) :=
    fun i hi => by
      have := hxo i hi
      field_simp
  rw [prod_congr rfl hc, prod_div_distrib,
    cycle_poly x L odd e d (fun i hi _ => hx i hi) hper hstep, prod_mul_distrib, prod_const]
  field_simp

/-- The 3x+d map on ℤ: `x/2` (x even), `(3x+d)/2` (x odd). -/
def T (d x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

theorem two_mul_T {d : ℤ} (hd : Odd d) (x : ℤ) :
    2 * T d x = if x % 2 ≠ 0 then 3 * x + d else x := by
  obtain ⟨k, rfl⟩ := hd
  unfold T
  by_cases h : x % 2 = 0
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    exact Int.mul_ediv_cancel' (by omega)

/-- `T_d` cycle, polynomial form in ℤ: `∏_{odd x_i} (3 x_i + d) = 2^L ∏_{odd x_i} x_i`. -/
theorem T_cycle_poly {d : ℤ} (hd : Odd d) (x₀ : ℤ) (L : ℕ) (hper : (T d)^[L] x₀ = x₀)
    (hx : ∀ i < L, (T d)^[i] x₀ ≠ 0) :
    ∏ i ∈ (range L).filter (fun i => (T d)^[i] x₀ % 2 ≠ 0), (3 * (T d)^[i] x₀ + d)
      = 2 ^ L * ∏ i ∈ (range L).filter (fun i => (T d)^[i] x₀ % 2 ≠ 0), (T d)^[i] x₀ := by
  have := cycle_poly (fun i => (T d)^[i] x₀) L (fun i => (T d)^[i] x₀ % 2 ≠ 0) (fun _ => 1) d
    (fun i hi _ => hx i hi) (by simpa using hper)
    (fun i _ => by
      simp only [pow_one, Function.iterate_succ_apply']
      exact two_mul_T hd _)
  simpa using this

/-- **`T_d` cycle product identity** (root-pos §4): for a cycle of `T_d` (`d` odd) of length `L`
with `J` odd points, all nonzero, `∏_{odd x_i} (1 + d/(3 x_i)) = 2^L / 3^J` in ℚ. -/
theorem T_cycle_product {d : ℤ} (hd : Odd d) (x₀ : ℤ) (L : ℕ) (hper : (T d)^[L] x₀ = x₀)
    (hx : ∀ i < L, (T d)^[i] x₀ ≠ 0) :
    ∏ i ∈ (range L).filter (fun i => (T d)^[i] x₀ % 2 ≠ 0),
        (1 + (d : ℚ) / (3 * ((T d)^[i] x₀ : ℚ)))
      = 2 ^ L / 3 ^ ((range L).filter (fun i => (T d)^[i] x₀ % 2 ≠ 0)).card := by
  have := cycle_product (fun i => ((T d)^[i] x₀ : ℚ)) L (fun i => (T d)^[i] x₀ % 2 ≠ 0)
    (fun _ => 1) (d : ℚ) (by norm_num)
    (fun i hi => by exact_mod_cast hx i hi) (by show ((T d)^[L] x₀ : ℚ) = ((T d)^[0] x₀ : ℚ); rw [hper]; rfl)
    (fun i _ => by
      simp only [pow_one, Function.iterate_succ_apply']
      have h := two_mul_T hd ((T d)^[i] x₀)
      split_ifs at h ⊢ <;> exact_mod_cast h)
  simpa using this

/-! ## (B) The potential's denominator -/

/-- Partial sums `P t = e 0 + … + e (t-1)`. -/
def P (e : ℕ → ℕ) (t : ℕ) : ℕ := ∑ i ∈ range t, e i

/-- `D = 2^S − 3^K`, `S = P K`. -/
def D (e : ℕ → ℕ) (K : ℕ) : ℤ := 2 ^ P e K - 3 ^ K

/-- `L_0 = ∑_{t=1}^{K} c_t 3^{t−1} 2^{S−P_t}`. -/
def Lpot (e : ℕ → ℕ) (c : ℕ → ℤ) (K : ℕ) : ℤ :=
  ∑ t ∈ range K, c (t + 1) * 3 ^ t * 2 ^ (P e K - P e (t + 1))

/-- `ω_t = 3^t h^{P_t}` in `ZMod n` (`h` a half). -/
def omega {n : ℕ} (h : ZMod n) (e : ℕ → ℕ) (t : ℕ) : ZMod n := 3 ^ t * h ^ P e t

/-- `c·ω = ∑_{t<K} c_t ω_t` in `ZMod n`. -/
def dot {n : ℕ} (h : ZMod n) (e : ℕ → ℕ) (c : ℕ → ℤ) (K : ℕ) : ZMod n :=
  ∑ t ∈ range K, (c t : ZMod n) * omega h e t

theorem P_succ (e : ℕ → ℕ) (t : ℕ) : P e (t + 1) = P e t + e t := sum_range_succ _ _

theorem P_mono (e : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) : P e s ≤ P e t :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- **Potential formula** (denom §1.1, exact): `D λ_0 = L_0`. -/
theorem potential_formula (e : ℕ → ℕ) (c : ℕ → ℤ) (lam : ℕ → ℚ) (K : ℕ)
    (hrec : ∀ j < K, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1))
    (hper : lam K = lam 0) :
    (D e K : ℚ) * lam 0 = Lpot e c K := by
  set w : ℕ → ℚ := fun t => 3 ^ t / 2 ^ P e t with hw
  have key : ∀ t < K, (c (t + 1) : ℚ) * w (t + 1)
      = 3 * (lam t * w t - lam (t + 1) * w (t + 1)) := by
    intro t ht
    rw [hrec t ht, hw]
    simp only
    rw [P_succ, pow_add, pow_succ]
    field_simp
    ring
  have hsum : ∑ t ∈ range K, (c (t + 1) : ℚ) * w (t + 1) = 3 * (lam 0 * w 0 - lam K * w K) := by
    rw [sum_congr rfl fun t ht => key t (mem_range.1 ht), ← mul_sum,
      sum_range_sub' (fun t => lam t * w t)]
  have hterm : ∀ t ∈ range K, (c (t + 1) : ℚ) * 3 ^ t * 2 ^ (P e K - P e (t + 1))
      = (2 ^ P e K / 3) * ((c (t + 1) : ℚ) * w (t + 1)) := by
    intro t ht
    have hle : P e (t + 1) ≤ P e K := P_mono e (mem_range.1 ht)
    rw [pow_sub₀ _ (by norm_num) hle, hw]
    simp only
    rw [pow_succ]
    field_simp
  unfold Lpot D
  push_cast
  rw [sum_congr rfl hterm, ← mul_sum, hsum, hper, hw]
  simp only [P, range_zero, sum_empty, pow_zero, div_one]
  field_simp

/-- Mod `n ∣ D` with a half `h`: `L_0 ≡ 3^{K−1} ∑_{t=1}^{K} c_t ω_t`. -/
theorem Lpot_mod (e : ℕ → ℕ) (c : ℕ → ℤ) {K : ℕ} (hK : 1 ≤ K) {n : ℕ}
    (hn : (n : ℤ) ∣ D e K) {h : ZMod n} (h2 : 2 * h = 1) :
    (Lpot e c K : ZMod n) = 3 ^ (K - 1) * ∑ t ∈ range K, (c (t + 1) : ZMod n) * omega h e (t + 1) := by
  have hD : (2 : ZMod n) ^ P e K = 3 ^ K := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hn
    unfold D at this
    push_cast at this
    exact sub_eq_zero.1 this
  unfold Lpot
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hle : P e (t + 1) ≤ P e K := P_mono e (mem_range.1 ht)
  have h2p : (2 : ZMod n) ^ (P e K - P e (t + 1)) = 3 ^ K * h ^ P e (t + 1) := by
    calc (2 : ZMod n) ^ (P e K - P e (t + 1))
        = 2 ^ (P e K - P e (t + 1)) * (2 * h) ^ P e (t + 1) := by rw [h2, one_pow, mul_one]
      _ = 2 ^ (P e K - P e (t + 1) + P e (t + 1)) * h ^ P e (t + 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      _ = 3 ^ K * h ^ P e (t + 1) := by rw [Nat.sub_add_cancel hle, hD]
  rw [h2p, omega]
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- `ω_K = 1` mod `n ∣ D`. -/
theorem omega_K (e : ℕ → ℕ) {K n : ℕ} (hn : (n : ℤ) ∣ D e K) {h : ZMod n} (h2 : 2 * h = 1) :
    omega h e K = 1 := by
  have hD : (2 : ZMod n) ^ P e K = 3 ^ K := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hn
    unfold D at this
    push_cast at this
    exact sub_eq_zero.1 this
  rw [omega, ← hD, ← mul_pow, h2, one_pow]

/-- `L_0 ≡ 3^{K−1} (c·ω)` when `c_K = c_0`. -/
theorem Lpot_mod_dot (e : ℕ → ℕ) (c : ℕ → ℤ) {K : ℕ} (hK : 1 ≤ K) (hc : c K = c 0) {n : ℕ}
    (hn : (n : ℤ) ∣ D e K) {h : ZMod n} (h2 : 2 * h = 1) :
    (Lpot e c K : ZMod n) = 3 ^ (K - 1) * dot h e c K := by
  rw [Lpot_mod e c hK hn h2, dot,
    sum_shift (fun t => (c t : ZMod n) * omega h e t) K (by
      simp only [hc, omega_K e hn h2]; simp [omega, P])]

/-- Sum over a window of a `K`-periodic sequence. -/
theorem sum_window {M : Type*} [AddCommMonoid M] [IsRightCancelAdd M] (f : ℕ → M) (K : ℕ)
    (hf : ∀ i, f (i + K) = f i) (j : ℕ) :
    ∑ t ∈ range K, f (j + t) = ∑ t ∈ range K, f t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun t => f (j + t)) K
    have h2 := sum_range_succ' (fun t => f (j + t)) K
    rw [h1, hf j] at h2
    simp only [add_zero] at h2
    rw [show (fun t => f (j + 1 + t)) = fun t => f (j + (t + 1)) by
      funext t; rw [add_assoc, add_comm 1 t]]
    exact add_right_cancel h2.symm

theorem P_shift (e : ℕ → ℕ) (j t : ℕ) : P e (j + t) = P e j + P (fun i => e (j + i)) t :=
  sum_range_add _ _ _

theorem P_shift_K (e : ℕ → ℕ) {K : ℕ} (he : ∀ i, e (i + K) = e i) (j : ℕ) :
    P (fun i => e (j + i)) K = P e K := sum_window e K he j

theorem D_shift (e : ℕ → ℕ) {K : ℕ} (he : ∀ i, e (i + K) = e i) (j : ℕ) :
    D (fun i => e (j + i)) K = D e K := by
  unfold D; rw [P_shift_K e he]

/-- `D λ_j = L_j`, the potential formula at every coordinate (periodic data). -/
theorem potential_formula_shift (e : ℕ → ℕ) (c : ℕ → ℤ) (lam : ℕ → ℚ) (K : ℕ)
    (he : ∀ i, e (i + K) = e i) (hl : ∀ i, lam (i + K) = lam i)
    (hrec : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1)) (j : ℕ) :
    (D e K : ℚ) * lam j = Lpot (fun i => e (j + i)) (fun i => c (j + i)) K := by
  rw [← D_shift e he j]
  exact potential_formula (fun i => e (j + i)) (fun i => c (j + i)) (fun i => lam (j + i)) K
    (fun i _ => by simpa only [add_assoc] using hrec (j + i)) (by simpa using hl j)

/-- `ω_{j+t} = ω_j · ω'_t`, `ω'` built from the shifted word. -/
theorem omega_shift {n : ℕ} (h : ZMod n) (e : ℕ → ℕ) (j t : ℕ) :
    omega h e (j + t) = omega h e j * omega h (fun i => e (j + i)) t := by
  simp only [omega, P_shift, pow_add]; ring

theorem omega_periodic (e : ℕ → ℕ) {K n : ℕ} (he : ∀ i, e (i + K) = e i)
    (hn : (n : ℤ) ∣ D e K) {h : ZMod n} (h2 : 2 * h = 1) (s : ℕ) :
    omega h e (s + K) = omega h e s := by
  rw [omega_shift h e s K]
  have : omega h (fun i => e (s + i)) K = omega h e K := by simp only [omega, P_shift_K e he]
  rw [this, omega_K e hn h2, mul_one]

/-- **Denominator lemma** (denom §1.1): `ω_j · (D λ_j) ≡ 3^{K−1} (c·ω) (mod n)` for `n ∣ D`,
i.e. `Dλ ≡ 3^{K−1}(c·ω)ω^{−1}`; here `D λ_j = L_j` by `potential_formula_shift`. -/
theorem omega_mul_Lpot_shift (e : ℕ → ℕ) (c : ℕ → ℤ) {K : ℕ} (hK : 1 ≤ K)
    (he : ∀ i, e (i + K) = e i) (hc : ∀ i, c (i + K) = c i) {n : ℕ}
    (hn : (n : ℤ) ∣ D e K) {h : ZMod n} (h2 : 2 * h = 1) (j : ℕ) :
    omega h e j * (Lpot (fun i => e (j + i)) (fun i => c (j + i)) K : ZMod n)
      = 3 ^ (K - 1) * dot h e c K := by
  rw [Lpot_mod _ _ hK (by rw [D_shift e he]; exact hn) h2, mul_left_comm, mul_sum, dot]
  congr 1
  rw [← sum_window (fun t => (c t : ZMod n) * omega h e t) K
    (fun i => by rw [hc, omega_periodic e he hn h2]) (j + 1)]
  refine sum_congr rfl fun t _ => ?_
  rw [show j + 1 + t = j + (t + 1) by omega, omega_shift h e j (t + 1)]
  ring

theorem three_not_dvd_D (e : ℕ → ℕ) {K : ℕ} (hK : 1 ≤ K) : ¬ (3 : ℤ) ∣ D e K := by
  intro h3
  unfold D at h3
  have h3K : (3 : ℤ) ∣ 3 ^ K := dvd_pow_self 3 (by omega)
  have h32 : (3 : ℤ) ∣ 2 ^ P e K := by
    have := dvd_add h3 h3K; simpa using this
  have := Int.prime_three.dvd_of_dvd_pow h32
  omega

theorem isUnit_three (e : ℕ → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    IsUnit (3 : ZMod (D e K).natAbs) := by
  have hcop : Nat.Coprime 3 (D e K).natAbs := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    apply three_not_dvd_D e hK
    exact Int.dvd_natAbs.1 (by exact_mod_cast h)
  exact_mod_cast (ZMod.unitOfCoprime 3 hcop).isUnit

theorem isUnit_omega {n : ℕ} {h : ZMod n} (h2 : 2 * h = 1) (h3 : IsUnit (3 : ZMod n))
    (e : ℕ → ℕ) (t : ℕ) : IsUnit (omega h e t) :=
  (h3.pow t).mul (IsUnit.pow _ (⟨⟨h, 2, by rw [mul_comm]; exact h2, h2⟩, rfl⟩ : IsUnit h))

/-- Rational number `L/D` is an integer iff `D ∣ L`. -/
theorem exists_int_iff {D L : ℤ} (hD : D ≠ 0) (q : ℚ) (hq : (D : ℚ) * q = L) :
    (∃ z : ℤ, q = z) ↔ D ∣ L := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by exact_mod_cast hq.symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    push_cast at hq
    exact mul_left_cancel₀ hD' hq

/-- Coordinatewise: `λ_j ∈ ℤ ⇔ D ∣ c·ω` (`n = |D|`). -/
theorem int_coord_iff (e : ℕ → ℕ) (c : ℕ → ℤ) (lam : ℕ → ℚ) {K : ℕ} (hK : 1 ≤ K)
    (hD : D e K ≠ 0) (he : ∀ i, e (i + K) = e i) (hc : ∀ i, c (i + K) = c i)
    (hl : ∀ i, lam (i + K) = lam i)
    (hrec : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1))
    {h : ZMod (D e K).natAbs} (h2 : 2 * h = 1) (j : ℕ) :
    (∃ z : ℤ, lam j = z) ↔ dot h e c K = 0 := by
  have hn : ((D e K).natAbs : ℤ) ∣ D e K := Int.natAbs_dvd.2 dvd_rfl
  have : NeZero (D e K).natAbs := ⟨Int.natAbs_ne_zero.2 hD⟩
  rw [exists_int_iff hD _ (potential_formula_shift e c lam K he hl hrec j),
    ← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← (isUnit_omega h2 (isUnit_three e hK) e j).mul_right_eq_zero,
    omega_mul_Lpot_shift e c hK he hc hn h2 j]
  exact ((isUnit_three e hK).pow _).mul_right_eq_zero

/-- **`λ ∈ ℤ^K ⇔ D ∣ c·ω`.** -/
theorem int_iff (e : ℕ → ℕ) (c : ℕ → ℤ) (lam : ℕ → ℚ) {K : ℕ} (hK : 1 ≤ K)
    (hD : D e K ≠ 0) (he : ∀ i, e (i + K) = e i) (hc : ∀ i, c (i + K) = c i)
    (hl : ∀ i, lam (i + K) = lam i)
    (hrec : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1))
    {h : ZMod (D e K).natAbs} (h2 : 2 * h = 1) :
    (∀ j, ∃ z : ℤ, lam j = z) ↔ dot h e c K = 0 :=
  ⟨fun H => (int_coord_iff e c lam hK hD he hc hl hrec h2 0).1 (H 0),
    fun H j => (int_coord_iff e c lam hK hD he hc hl hrec h2 j).2 H⟩

/-- One integral coordinate makes the whole potential integral (the key lemma's conclusion). -/
theorem int_zero_iff (e : ℕ → ℕ) (c : ℕ → ℤ) (lam : ℕ → ℚ) {K : ℕ} (hK : 1 ≤ K)
    (hD : D e K ≠ 0) (he : ∀ i, e (i + K) = e i) (hc : ∀ i, c (i + K) = c i)
    (hl : ∀ i, lam (i + K) = lam i)
    (hrec : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1))
    {h : ZMod (D e K).natAbs} (h2 : 2 * h = 1) (j : ℕ) :
    (∃ z : ℤ, lam j = z) ↔ ∀ i, ∃ z : ℤ, lam i = z := by
  rw [int_coord_iff e c lam hK hD he hc hl hrec h2 j, int_iff e c lam hK hD he hc hl hrec h2]

/-- A half exists mod an odd modulus. -/
theorem exists_half {n : ℕ} (hn : Odd n) : ∃ h : ZMod n, 2 * h = 1 := by
  obtain ⟨k, rfl⟩ := hn
  refine ⟨(k + 1 : ℕ), ?_⟩
  have : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination this

theorem D_odd (e : ℕ → ℕ) {K : ℕ} (hS : 1 ≤ P e K) : Odd (D e K).natAbs := by
  rw [Int.natAbs_odd]
  unfold D
  obtain ⟨s, hs⟩ : ∃ s, P e K = s + 1 := ⟨P e K - 1, by omega⟩
  rw [hs, pow_succ]
  exact Even.sub_odd (even_two.mul_left _) (Odd.pow (by decide))

/-- If `Mx = 1` (`2^{e_j} x_{j+1} − 3 x_j = 1`) and `c = Mᵀλ`, then `c·x = ∑ λ`. -/
theorem dot_x_eq_sum (e : ℕ → ℕ) (c : ℕ → ℤ) (lam x : ℕ → ℚ) (K : ℕ)
    (hl : ∀ i, lam (i + K) = lam i) (hx : ∀ i, x (i + K) = x i) (hc : ∀ i, c (i + K) = c i)
    (hrec : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1))
    (hM : ∀ j, 2 ^ e j * x (j + 1) - 3 * x j = 1) :
    ∑ t ∈ range K, (c t : ℚ) * x t = ∑ t ∈ range K, lam t := by
  have hw := sum_window (fun t => (c t : ℚ) * x t) K (fun i => by rw [hc, hx]) 1
  rw [← hw]
  have key : ∀ t, (c (1 + t) : ℚ) * x (1 + t)
      = lam t + 3 * (lam t * x t - lam (t + 1) * x (t + 1)) := by
    intro t
    rw [add_comm 1 t, hrec t]
    have := hM t
    linear_combination lam t * this
  rw [sum_congr rfl fun t _ => key t, sum_add_distrib, ← mul_sum,
    sum_range_sub' (fun t => lam t * x t)]
  have h1 := hl 0
  have h2 := hx 0
  rw [zero_add] at h1 h2
  rw [h1, h2]; ring

/-- **Membership** (denom §1.1): `c ∈ I` (it has an integral potential with `∑ λ = 0`) iff
`c·x = 0` and `D ∣ c·ω`. Here `lam` is the (unique) rational potential of `c`. -/
theorem mem_I_iff (e : ℕ → ℕ) (c : ℕ → ℤ) (lam x : ℕ → ℚ) {K : ℕ} (hK : 1 ≤ K)
    (hD : D e K ≠ 0) (he : ∀ i, e (i + K) = e i) (hc : ∀ i, c (i + K) = c i)
    (hl : ∀ i, lam (i + K) = lam i) (hx : ∀ i, x (i + K) = x i)
    (hrec : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1))
    (hM : ∀ j, 2 ^ e j * x (j + 1) - 3 * x j = 1)
    {h : ZMod (D e K).natAbs} (h2 : 2 * h = 1) :
    ((∀ j, ∃ z : ℤ, lam j = z) ∧ ∑ t ∈ range K, lam t = 0)
      ↔ (∑ t ∈ range K, (c t : ℚ) * x t = 0 ∧ dot h e c K = 0) := by
  rw [dot_x_eq_sum e c lam x K hl hx hc hrec hM, int_iff e c lam hK hD he hc hl hrec h2, and_comm]

/-- Uniqueness of the potential: two periodic potentials of the same `c` agree (`D ≠ 0`). -/
theorem potential_unique (e : ℕ → ℕ) (c : ℕ → ℤ) (lam mu : ℕ → ℚ) {K : ℕ}
    (hD : D e K ≠ 0) (he : ∀ i, e (i + K) = e i)
    (hl : ∀ i, lam (i + K) = lam i) (hm : ∀ i, mu (i + K) = mu i)
    (hrl : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * lam j - 3 * lam (j + 1))
    (hrm : ∀ j, (c (j + 1) : ℚ) = 2 ^ e j * mu j - 3 * mu (j + 1)) (j : ℕ) :
    lam j = mu j := by
  have h1 := potential_formula_shift e c lam K he hl hrl j
  have h2 := potential_formula_shift e c mu K he hm hrm j
  exact mul_left_cancel₀ (by exact_mod_cast hD) (h1.trans h2.symm)

end CollatzConjecture.CycleProductIdentity

#print axioms CollatzConjecture.CycleProductIdentity.cycle_product
#print axioms CollatzConjecture.CycleProductIdentity.T_cycle_product
#print axioms CollatzConjecture.CycleProductIdentity.mem_I_iff
#print axioms CollatzConjecture.CycleProductIdentity.omega_mul_Lpot_shift
#print axioms CollatzConjecture.CycleProductIdentity.int_zero_iff
#print axioms CollatzConjecture.CycleProductIdentity.potential_unique
