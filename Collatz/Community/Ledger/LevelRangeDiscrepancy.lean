import Mathlib

/-!
# Level-range lemma via rotation discrepancy (two-relation §2, critic-87 item 3)

Abstract setting.  `K ≥ 1`, a "lifted level" `L : ℤ → ℤ` with drift `L (x + K) = L x - 1`,
a rotation step `q : ℤ` with `L (d + q) - L d ∈ {-1, 0}` for all `d`, and `n = 2k₀ + 1`.

* `label L z = L z - L (z - 1)` (K-periodic, `∑_{z<K} label = -1`), `totalVar K L = T = ∑_{z<K} |label z|`.
* `arcCount K q k₀ m d = #{k ∈ [-k₀, k₀] : (d - k q - 1) mod K < m}`: with `d = z - x` this is the
  number of `|k| ≤ k₀` with `z - k q ∈ (x, x + m]` mod `K`.
* `disc K q k₀ = max(0, max_{m ≤ K, 0 ≤ d < K} |arcCount m d - n m / K|)`: the rotation-by-`q` arc
  discrepancy `D(n)` (a finite, computable rational).

Main results (`m ≤ K`, any `x`):
* `sum_rise_ge`, `sum_rise_le`: `n·rise - k₀(k₀+1) ≤ ∑_{|k|≤k₀} rise(I + kq) ≤ n·rise + k₀(k₀+1)`.
* `sum_rise_eq`: `∑_{|k|≤k₀} rise(I + kq) = ∑_{z<K} label z · arcCount m (z - x)`.
* `sum_rise_le_disc`, `sum_rise_ge_disc`: that sum lies in `[-T·D - n m/K, T·D - n m/K]`.
* `rise_le`:  `L (x+m) - L x ≤ (T·D + k₀(k₀+1))/n - m/K`  (rise side, `R ≤ T D(n)/n + k₀(k₀+1)/n`).
* `fall_le`:  `L x - L (x+m) ≤ (T·D + k₀(k₀+1))/n + m/K`  (fall side, `+1` since `m ≤ K`).

Specialisation to {1,2}-words (two-relation §2): `L` is the residue-order level
(`L(d_i) = P_i - t_i`, lifted with `L(x+K) = L(x) - 1`), `q = 2K - S`, and
`L(d+q) - L(d) = e_{i(d)} - 2 ∈ {-1, 0}`; the labels are the jumps of `L`. No coprimality of
`q, K` and no `n ≤ K` is needed: `arcCount` counts `k` with multiplicity.
-/

namespace LevelRangeDiscrepancy

open Finset

/-- The label (jump) of the level function at `z`. -/
def label (L : ℤ → ℤ) (z : ℤ) : ℤ := L z - L (z - 1)

/-- `T = ∑_{z < K} |label z|`. -/
def totalVar (K : ℕ) (L : ℤ → ℤ) : ℤ := ∑ z ∈ range K, |label L z|

/-- Number of `k ∈ [-k₀, k₀]` with `(d - k q - 1) mod K < m`. -/
def arcCount (K : ℕ) (q : ℤ) (k₀ m : ℕ) (d : ℤ) : ℕ :=
  #{k ∈ Icc (-(k₀ : ℤ)) k₀ | (d - k * q - 1) % (K : ℤ) < m}

/-- The arc discrepancy `D(n)`, `n = 2k₀+1`, of the rotation by `q` on `ℤ/K`. -/
def disc (K : ℕ) (q : ℤ) (k₀ : ℕ) : ℚ :=
  (range (K + 1) ×ˢ range K).fold max 0
    (fun p => |(arcCount K q k₀ p.1 (p.2 : ℤ) : ℚ) - (2 * k₀ + 1) * p.1 / K|)

/-! ### Symmetric sums -/

theorem sum_Icc_symm (g : ℤ → ℤ) (k₀ : ℕ) :
    ∑ k ∈ Icc (-(k₀ : ℤ)) k₀, g k = g 0 + ∑ i ∈ range k₀, (g (i + 1) + g (-(i + 1))) := by
  induction k₀ with
  | zero => simp
  | succ k ih =>
    have h1 : Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
        = insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Icc (-(k : ℤ)) k)) := by
      rw [insert_Icc_right_eq_Icc_add_one (by omega)]
      have := insert_Icc_add_one_left_eq_Icc (a := -((k : ℤ) + 1)) (b := (k : ℤ) + 1) (by omega)
      rw [show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring] at this
      rw [this]; rfl
    rw [h1, sum_insert, sum_insert, ih, sum_range_succ]
    · ring
    · simp
    · simp only [mem_insert, mem_Icc]; omega

/-! ### Step 1–2: the telescoping lower/upper bound -/

section Rise

variable {L : ℤ → ℤ} {q : ℤ}

theorem step_le (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (x y k : ℤ) :
    |(L (y + (k + 1) * q) - L (x + (k + 1) * q)) - (L (y + k * q) - L (x + k * q))| ≤ 1 := by
  have ey : y + (k + 1) * q = (y + k * q) + q := by ring
  have ex : x + (k + 1) * q = (x + k * q) + q := by ring
  rw [ey, ex]
  have := hf (y + k * q); have := hf (x + k * q)
  rw [abs_le]; constructor <;> linarith

theorem dev_le (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (x y : ℤ) (i : ℕ) :
    |(L (y + i * q) - L (x + i * q)) - (L y - L x)| ≤ i ∧
      |(L (y + (-(i : ℤ)) * q) - L (x + (-(i : ℤ)) * q)) - (L y - L x)| ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have s1 := step_le hf x y i
    have s2 := step_le hf x y (-((i : ℤ) + 1))
    rw [show -((i : ℤ) + 1) + 1 = -(i : ℤ) by ring] at s2
    push_cast
    constructor
    · calc _ ≤ |(L (y + ((i : ℤ) + 1) * q) - L (x + ((i : ℤ) + 1) * q)) -
              (L (y + i * q) - L (x + i * q))| +
            |(L (y + i * q) - L (x + i * q)) - (L y - L x)| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
    · calc _ ≤ |(L (y + (-((i : ℤ) + 1)) * q) - L (x + (-((i : ℤ) + 1)) * q)) -
              (L (y + (-(i : ℤ)) * q) - L (x + (-(i : ℤ)) * q))| +
            |(L (y + (-(i : ℤ)) * q) - L (x + (-(i : ℤ)) * q)) - (L y - L x)| := abs_sub_le _ _ _
        _ ≤ _ := by rw [abs_sub_comm] at s2; linarith

theorem pair_bounds (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (x y : ℤ) (k₀ : ℕ) :
    2 * k₀ * (L y - L x) - k₀ * (k₀ + 1) ≤
        ∑ i ∈ range k₀, ((L (y + ((i : ℤ) + 1) * q) - L (x + ((i : ℤ) + 1) * q)) +
          (L (y + (-((i : ℤ) + 1)) * q) - L (x + (-((i : ℤ) + 1)) * q))) ∧
      ∑ i ∈ range k₀, ((L (y + ((i : ℤ) + 1) * q) - L (x + ((i : ℤ) + 1) * q)) +
          (L (y + (-((i : ℤ) + 1)) * q) - L (x + (-((i : ℤ) + 1)) * q))) ≤
        2 * k₀ * (L y - L x) + k₀ * (k₀ + 1) := by
  induction k₀ with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b⟩ := dev_le hf x y (k + 1)
    push_cast at a b
    rw [abs_le] at a b
    rw [sum_range_succ]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2, a.1, a.2, b.1, b.2]

/-- `∑_{|k|≤k₀} rise(I + kq) ≥ n·rise(I) - k₀(k₀+1)`. -/
theorem sum_rise_ge (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (x y : ℤ) (k₀ : ℕ) :
    (2 * k₀ + 1) * (L y - L x) - k₀ * (k₀ + 1) ≤
      ∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (L (y + k * q) - L (x + k * q)) := by
  rw [sum_Icc_symm (fun k => L (y + k * q) - L (x + k * q))]
  have := (pair_bounds hf x y k₀).1
  simp only [zero_mul, add_zero]
  linarith

/-- `∑_{|k|≤k₀} rise(I + kq) ≤ n·rise(I) + k₀(k₀+1)`. -/
theorem sum_rise_le (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (x y : ℤ) (k₀ : ℕ) :
    ∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (L (y + k * q) - L (x + k * q)) ≤
      (2 * k₀ + 1) * (L y - L x) + k₀ * (k₀ + 1) := by
  rw [sum_Icc_symm (fun k => L (y + k * q) - L (x + k * q))]
  have := (pair_bounds hf x y k₀).2
  simp only [zero_mul, add_zero]
  linarith

end Rise

/-! ### Step 3: the sum of rotated rises as a weighted label sum -/

theorem sum_shift (K : ℕ) (h : ℤ → ℤ) (hper : ∀ z, h (z + K) = h z) (c : ℤ) :
    ∑ j ∈ range K, h (c + j) = ∑ z ∈ range K, h z := by
  have step : ∀ c : ℤ, ∑ j ∈ range K, h (c + 1 + j) = ∑ j ∈ range K, h (c + j) := by
    intro c
    have e := sum_range_succ' (fun j : ℕ => h (c + j)) K
    rw [sum_range_succ] at e
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at e
    have e2 : ∀ j : ℕ, h (c + ((j : ℤ) + 1)) = h (c + 1 + j) := fun j => by ring_nf
    simp only [e2, hper] at e
    linarith
  have : ∀ c : ℤ, ∑ j ∈ range K, h (c + j) = ∑ j ∈ range K, h (0 + j) := by
    intro c
    induction c using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, ih]
    | pred i ih => rw [← ih, ← step]; ring_nf
  rw [this c]; simp

theorem rise_eq_sum_label (L : ℤ → ℤ) (x : ℤ) (m : ℕ) :
    L (x + m) - L x = ∑ j ∈ range m, label L (x + 1 + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    simp only [label]; push_cast
    rw [show x + 1 + (m : ℤ) - 1 = x + m by ring, show x + 1 + (m : ℤ) = x + (m + 1) by ring]
    ring

theorem label_periodic {K : ℕ} {L : ℤ → ℤ} (hL : ∀ x, L (x + K) = L x - 1) (z : ℤ) :
    label L (z + K) = label L z := by
  simp only [label]
  rw [show z + K - 1 = (z - 1) + K by ring, hL, hL]; ring

theorem sum_label {K : ℕ} {L : ℤ → ℤ} (hL : ∀ x, L (x + K) = L x - 1) :
    ∑ z ∈ range K, label L z = -1 := by
  have := rise_eq_sum_label L (-1) K
  rw [hL] at this
  simp only [neg_add_cancel, zero_add] at this
  linarith

theorem window_sum (K : ℕ) (g : ℤ → ℤ) (hg : ∀ z, g (z + K) = g z) (a : ℤ) {m : ℕ}
    (hm : m ≤ K) :
    ∑ j ∈ range m, g (a + 1 + j) =
      ∑ z ∈ range K, g z * (if ((z : ℤ) - a - 1) % (K : ℤ) < m then 1 else 0) := by
  set h : ℤ → ℤ := fun z => g z * (if (z - a - 1) % (K : ℤ) < m then 1 else 0) with hh
  have hper : ∀ z, h (z + K) = h z := by
    intro z; simp only [hh, hg]
    rw [show z + K - a - 1 = (z - a - 1) + K by ring, ← Int.emod_eq_add_self_emod]
  rw [show (∑ z ∈ range K, g z * (if ((z : ℤ) - a - 1) % (K : ℤ) < m then 1 else 0))
      = ∑ z ∈ range K, h z from rfl, ← sum_shift K h hper (a + 1)]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add]
  have e1 : ∀ j ∈ range m, h (a + 1 + j) = g (a + 1 + j) := by
    intro j hj
    simp only [hh, mem_range] at hj ⊢
    rw [show a + 1 + (j : ℤ) - a - 1 = j by ring,
      Int.emod_eq_of_lt (by positivity) (by omega)]
    simp [show (j : ℤ) < m by omega]
  have e2 : ∀ j ∈ range t, h (a + 1 + ((m + j : ℕ) : ℤ)) = 0 := by
    intro j hj
    simp only [hh, mem_range] at hj ⊢
    rw [show a + 1 + ((m + j : ℕ) : ℤ) - a - 1 = ((m + j : ℕ) : ℤ) by ring,
      Int.emod_eq_of_lt (by positivity) (by push_cast; omega)]
    simp
  rw [sum_congr rfl e1, sum_congr rfl e2]; simp

theorem arcCount_eq_sum (K : ℕ) (q : ℤ) (k₀ m : ℕ) (d : ℤ) :
    (arcCount K q k₀ m d : ℤ) =
      ∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (if (d - k * q - 1) % (K : ℤ) < m then (1 : ℤ) else 0) := by
  delta arcCount; rw [card_filter]; push_cast; rfl

/-- `∑_{|k|≤k₀} rise((x, x+m] + kq) = ∑_{z<K} label z · arcCount m (z - x)`. -/
theorem sum_rise_eq {K : ℕ} {L : ℤ → ℤ} (hL : ∀ x, L (x + K) = L x - 1) (q : ℤ) (k₀ : ℕ)
    (x : ℤ) {m : ℕ} (hm : m ≤ K) :
    ∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (L (x + m + k * q) - L (x + k * q)) =
      ∑ z ∈ range K, label L z * (arcCount K q k₀ m ((z : ℤ) - x) : ℤ) := by
  have e : ∀ k ∈ Icc (-(k₀ : ℤ)) k₀, L (x + m + k * q) - L (x + k * q) =
      ∑ z ∈ range K, label L z *
        (if ((z : ℤ) - x - k * q - 1) % (K : ℤ) < m then 1 else 0) := by
    intro k _
    rw [show x + m + k * q = (x + k * q) + m by ring, rise_eq_sum_label,
      window_sum K (label L) (label_periodic hL) _ hm]
    refine sum_congr rfl fun z _ => ?_
    rw [show (z : ℤ) - (x + k * q) - 1 = (z : ℤ) - x - k * q - 1 by ring]
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, arcCount_eq_sum]

/-! ### Step 4: the discrepancy count -/

theorem arcCount_emod (K : ℕ) (q : ℤ) (k₀ m : ℕ) (d : ℤ) :
    arcCount K q k₀ m (d % K) = arcCount K q k₀ m d := by
  delta arcCount
  congr 1
  refine filter_congr fun k _ => ?_
  have : d - k * q - 1 = (d % K - k * q - 1) + (K : ℤ) * (d / K) := by
    have := Int.mul_ediv_add_emod d K; linarith
  rw [this, Int.add_mul_emod_self_left]

theorem abs_arcCount_sub_le_disc (K : ℕ) (hK : 0 < K) (q : ℤ) (k₀ m : ℕ) (hm : m ≤ K)
    (d : ℤ) : |(arcCount K q k₀ m d : ℚ) - (2 * k₀ + 1) * m / K| ≤ disc K q k₀ := by
  have h0 : 0 ≤ d % K := Int.emod_nonneg _ (by omega)
  have h1 : d % K < K := Int.emod_lt_of_pos _ (by omega)
  have ht : ((d % K).toNat : ℤ) = d % K := Int.toNat_of_nonneg h0
  rw [← arcCount_emod, ← ht]
  delta disc
  rw [le_fold_max]
  right
  refine ⟨(m, (d % K).toNat), ?_, le_rfl⟩
  simp only [mem_product, mem_range]
  omega

/-- If every count deviation is at most `D` (and `0 ≤ D`), then `disc ≤ D`. -/
theorem disc_le (K : ℕ) (q : ℤ) (k₀ : ℕ) {D : ℚ} (hD0 : 0 ≤ D)
    (hD : ∀ m ≤ K, ∀ d : ℕ, d < K → |(arcCount K q k₀ m d : ℚ) - (2 * k₀ + 1) * m / K| ≤ D) :
    disc K q k₀ ≤ D := by
  delta disc
  rw [fold_max_le]
  refine ⟨hD0, fun p hp => ?_⟩
  simp only [mem_product, mem_range] at hp
  exact hD p.1 (by omega) p.2 hp.2

theorem disc_nonneg (K : ℕ) (q : ℤ) (k₀ : ℕ) : 0 ≤ disc K q k₀ := by
  delta disc; rw [le_fold_max]; left; exact le_rfl

section Main

variable {K : ℕ} {L : ℤ → ℤ} {q : ℤ}

theorem weighted_split (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1) (k₀ : ℕ) (x : ℤ) {m : ℕ}
    (hm : m ≤ K) :
    |((∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (L (x + m + k * q) - L (x + k * q)) : ℤ) : ℚ) +
        (2 * k₀ + 1) * m / K| ≤ (totalVar K L : ℚ) * disc K q k₀ := by
  rw [sum_rise_eq hL q k₀ x hm]
  have hs : ((∑ z ∈ range K, label L z : ℤ) : ℚ) = -1 := by rw [sum_label hL]; simp
  push_cast at hs ⊢
  have key : ∑ z ∈ range K, (label L z : ℚ) * (arcCount K q k₀ m ((z : ℤ) - x) : ℚ) +
      (2 * k₀ + 1) * m / K =
      ∑ z ∈ range K, (label L z : ℚ) *
        ((arcCount K q k₀ m ((z : ℤ) - x) : ℚ) - (2 * k₀ + 1) * m / K) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs]; ring
  rw [key]
  delta totalVar; push_cast
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_arcCount_sub_le_disc K hK q k₀ m hm _) (abs_nonneg _)

/-- Discrepancy side, upper: `∑_{|k|≤k₀} rise(I + kq) ≤ T·D(n) - n m / K`. -/
theorem sum_rise_le_disc (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1) (k₀ : ℕ) (x : ℤ)
    {m : ℕ} (hm : m ≤ K) :
    ((∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (L (x + m + k * q) - L (x + k * q)) : ℤ) : ℚ) ≤
      (totalVar K L : ℚ) * disc K q k₀ - (2 * k₀ + 1) * m / K := by
  have := (abs_le.mp (weighted_split (q := q) hK hL k₀ x hm)).2; linarith

/-- Discrepancy side, lower: `∑_{|k|≤k₀} rise(I + kq) ≥ -T·D(n) - n m / K`. -/
theorem sum_rise_ge_disc (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1) (k₀ : ℕ) (x : ℤ)
    {m : ℕ} (hm : m ≤ K) :
    -(totalVar K L : ℚ) * disc K q k₀ - (2 * k₀ + 1) * m / K ≤
      ((∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (L (x + m + k * q) - L (x + k * q)) : ℤ) : ℚ) := by
  have := (abs_le.mp (weighted_split (q := q) hK hL k₀ x hm)).1; linarith

/-- **Level-range lemma, rise side** (multiplied form):
`n·(L(x+m) - L x) ≤ T·D(n) + k₀(k₀+1) - n m / K`. -/
theorem rise_mul_le (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1)
    (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (k₀ : ℕ) (x : ℤ) {m : ℕ}
    (hm : m ≤ K) :
    (2 * k₀ + 1 : ℚ) * (L (x + m) - L x) ≤
      totalVar K L * disc K q k₀ + k₀ * (k₀ + 1) - (2 * k₀ + 1) * m / K := by
  have h1 := sum_rise_ge hf x (x + m) k₀
  have h2 := sum_rise_le_disc (q := q) hK hL k₀ x hm
  have h1' : ((2 * k₀ + 1) * (L (x + m) - L x) - k₀ * (k₀ + 1) : ℤ) ≤
      (∑ k ∈ Icc (-(k₀ : ℤ)) k₀, (L (x + m + k * q) - L (x + k * q)) : ℤ) := h1
  have h1q := (Int.cast_le (R := ℚ)).mpr h1'
  push_cast at h1q h2 ⊢
  linarith

/-- **Level-range lemma, fall side** (multiplied form):
`n·(L x - L(x+m)) ≤ T·D(n) + k₀(k₀+1) + n m / K`. -/
theorem fall_mul_le (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1)
    (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (k₀ : ℕ) (x : ℤ) {m : ℕ}
    (hm : m ≤ K) :
    (2 * k₀ + 1 : ℚ) * (L x - L (x + m)) ≤
      totalVar K L * disc K q k₀ + k₀ * (k₀ + 1) + (2 * k₀ + 1) * m / K := by
  have h1 := sum_rise_le hf x (x + m) k₀
  have h2 := sum_rise_ge_disc (q := q) hK hL k₀ x hm
  have h1q := (Int.cast_le (R := ℚ)).mpr h1
  push_cast at h1q h2 ⊢
  linarith

/-- **Level-range lemma, rise side**: for every arc `(x, x+m]`, `m ≤ K`,
`L(x+m) - L x ≤ (T·D(n) + k₀(k₀+1))/n - m/K`, `n = 2k₀+1`. -/
theorem rise_le (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1)
    (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (k₀ : ℕ) (x : ℤ) {m : ℕ}
    (hm : m ≤ K) :
    ((L (x + m) - L x : ℤ) : ℚ) ≤
      (totalVar K L * disc K q k₀ + k₀ * (k₀ + 1)) / (2 * k₀ + 1) - m / K := by
  have h := rise_mul_le hK hL hf k₀ x hm
  have hn : (0 : ℚ) < 2 * k₀ + 1 := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hn]
  push_cast
  have : (m : ℚ) / K * (2 * k₀ + 1) = (2 * k₀ + 1) * m / K := by ring
  nlinarith

/-- **Level-range lemma, fall side**: for every arc `(x, x+m]`, `m ≤ K`,
`L x - L(x+m) ≤ (T·D(n) + k₀(k₀+1))/n + m/K` (and `m/K ≤ 1`). -/
theorem fall_le (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1)
    (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (k₀ : ℕ) (x : ℤ) {m : ℕ}
    (hm : m ≤ K) :
    ((L x - L (x + m) : ℤ) : ℚ) ≤
      (totalVar K L * disc K q k₀ + k₀ * (k₀ + 1)) / (2 * k₀ + 1) + m / K := by
  have h := fall_mul_le hK hL hf k₀ x hm
  have hn : (0 : ℚ) < 2 * k₀ + 1 := by positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ hn]
  push_cast
  have : (m : ℚ) / K * (2 * k₀ + 1) = (2 * k₀ + 1) * m / K := by ring
  nlinarith

/-- Fall side in the note's form: `L x - L(x+m) ≤ (T·D(n) + k₀(k₀+1))/n + 1`. -/
theorem fall_le_add_one (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1)
    (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (k₀ : ℕ) (x : ℤ) {m : ℕ}
    (hm : m ≤ K) :
    ((L x - L (x + m) : ℤ) : ℚ) ≤
      (totalVar K L * disc K q k₀ + k₀ * (k₀ + 1)) / (2 * k₀ + 1) + 1 := by
  have h := fall_le hK hL hf k₀ x hm
  have : (m : ℚ) / K ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hm
  linarith

/-- Rise side in the note's form, with any `D ≥ disc` (e.g. an external bound on `D(n)`):
`L y - L x ≤ T·D/n + k₀(k₀+1)/n` for `x ≤ y ≤ x + K`. -/
theorem rise_le_of_disc_le (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1)
    (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (k₀ : ℕ) {D : ℚ}
    (hD : disc K q k₀ ≤ D) (x y : ℤ) (hxy : x ≤ y) (hyx : y ≤ x + K) :
    ((L y - L x : ℤ) : ℚ) ≤ totalVar K L * D / (2 * k₀ + 1) + k₀ * (k₀ + 1) / (2 * k₀ + 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, y = x + m := ⟨(y - x).toNat, by omega⟩
  subst hm
  have h := rise_le hK hL hf k₀ x (m := m) (by omega)
  have hT : (0 : ℚ) ≤ totalVar K L := by
    delta totalVar; push_cast; exact sum_nonneg fun _ _ => abs_nonneg _
  have hn : (0 : ℚ) < 2 * k₀ + 1 := by positivity
  have hmK : (0 : ℚ) ≤ m / K := by positivity
  have : totalVar K L * disc K q k₀ ≤ totalVar K L * D := mul_le_mul_of_nonneg_left hD hT
  have : (totalVar K L * disc K q k₀ + k₀ * (k₀ + 1)) / (2 * k₀ + 1) ≤
      (totalVar K L * D + k₀ * (k₀ + 1)) / (2 * k₀ + 1) := by gcongr
  rw [← add_div]
  linarith

/-- Fall side in the note's form, with any `D ≥ disc`. -/
theorem fall_le_of_disc_le (hK : 0 < K) (hL : ∀ x, L (x + K) = L x - 1)
    (hf : ∀ d, -1 ≤ L (d + q) - L d ∧ L (d + q) - L d ≤ 0) (k₀ : ℕ) {D : ℚ}
    (hD : disc K q k₀ ≤ D) (x y : ℤ) (hxy : x ≤ y) (hyx : y ≤ x + K) :
    ((L x - L y : ℤ) : ℚ) ≤
      totalVar K L * D / (2 * k₀ + 1) + k₀ * (k₀ + 1) / (2 * k₀ + 1) + 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, y = x + m := ⟨(y - x).toNat, by omega⟩
  subst hm
  have h := fall_le_add_one hK hL hf k₀ x (m := m) (by omega)
  have hT : (0 : ℚ) ≤ totalVar K L := by
    delta totalVar; push_cast; exact sum_nonneg fun _ _ => abs_nonneg _
  have hn : (0 : ℚ) < 2 * k₀ + 1 := by positivity
  have : totalVar K L * disc K q k₀ ≤ totalVar K L * D := mul_le_mul_of_nonneg_left hD hT
  have : (totalVar K L * disc K q k₀ + k₀ * (k₀ + 1)) / (2 * k₀ + 1) ≤
      (totalVar K L * D + k₀ * (k₀ + 1)) / (2 * k₀ + 1) := by gcongr
  rw [← add_div]
  linarith

end Main

end LevelRangeDiscrepancy

#print axioms LevelRangeDiscrepancy.rise_le
#print axioms LevelRangeDiscrepancy.fall_le
#print axioms LevelRangeDiscrepancy.rise_le_of_disc_le
#print axioms LevelRangeDiscrepancy.fall_le_of_disc_le
