import Mathlib

/-!
# Deep runs are forced (struct-budget Lemma A, critic-259 items 1–2), unique centre (Lemma C),
# run conjugacy (Lemma D algebra)

Three levels, R = 5 rows. A level pattern is `τ : Fin 5 → Fin 3`; row `j` has factor
`F j = 4 >> τ j ∈ {4, 2, 1}`. The forcing vector of world `3x + d` has the R − 2 = 3 entries
`c_r = d·((F r − F 0) − r·(F 1 − F 0))`, r = 2, 3, 4 (indexed here by `i : Fin 3`, r = i + 2),
exactly as in `scripts/struct-budget/coc2.c` and `scripts/critic-259/table.py`.
A carry state is `V : Fin 3 → ℤ`; a step with exponent `b` sends `V_r ↦ (3V_r + c_r)/2^b`
and is integral iff `2^b ∣ 3V_r + c_r` for every r. `τ` is diagonal iff all five levels agree.
-/

namespace CollatzConjecture.DeepRunForcing

/-- Row factor `F = 4 >> τ ∈ {4,2,1}`. -/
def F (x : Fin 3) : ℤ := match x with
  | 0 => 4
  | 1 => 2
  | 2 => 1

/-- Forcing entry for world `d = 1`, carry index `i` (row `r = i + 2`). -/
def c1 (τ : Fin 5 → Fin 3) (i : Fin 3) : ℤ :=
  (F (τ ⟨i.val + 2, by omega⟩) - F (τ 0)) - ((i.val : ℤ) + 2) * (F (τ 1) - F (τ 0))

/-- Forcing entry in world `3x + d`. -/
def c (d : ℤ) (τ : Fin 5 → Fin 3) (i : Fin 3) : ℤ := d * c1 τ i

/-- `τ` is diagonal: all five rows on the same level. -/
def Diagonal (τ : Fin 5 → Fin 3) : Prop := ∀ j, τ j = τ 0

instance (τ : Fin 5 → Fin 3) : Decidable (Diagonal τ) := by
  unfold Diagonal; infer_instance

/-- Admissible at a deep state with exponent `b`: `2^b ∣ c(τ)` entrywise. -/
def Adm (b : ℕ) (τ : Fin 5 → Fin 3) : Prop := ∀ i, (2 : ℤ) ^ b ∣ c1 τ i

instance (b : ℕ) (τ : Fin 5 → Fin 3) : Decidable (Adm b τ) := by
  unfold Adm; infer_instance

/-! ## The finite table (kernel `decide`) -/

/-- **The table.** Every non-diagonal `τ` (all 243 patterns, not only admissible ones) has a
forcing entry not divisible by 8, i.e. `c_r ≠ 0` and `v₂(c_r) ≤ 2`. -/
theorem forcing_table : ∀ τ : Fin 5 → Fin 3, ¬ Diagonal τ → ∃ i, ¬ (8 : ℤ) ∣ c1 τ i := by
  decide +kernel

/-- `c(τ) = 0 ⟺ τ` diagonal (d = 1). -/
theorem c1_eq_zero_iff : ∀ τ : Fin 5 → Fin 3, (∀ i, c1 τ i = 0) ↔ Diagonal τ := by
  decide +kernel

/-- The bound 2 is sharp: some non-diagonal `τ` has every forcing entry divisible by 4. -/
theorem forcing_table_sharp : ∃ τ : Fin 5 → Fin 3, ¬ Diagonal τ ∧ ∀ i, (4 : ℤ) ∣ c1 τ i := by
  decide +kernel

/-- critic-259's counts: 42 non-diagonal admissible patterns at b = 1, 2 at b = 2. -/
theorem card_adm_one :
    (Finset.univ.filter (fun τ : Fin 5 → Fin 3 => ¬ Diagonal τ ∧ Adm 1 τ)).card = 42 := by
  decide +kernel

theorem card_adm_two :
    (Finset.univ.filter (fun τ : Fin 5 → Fin 3 => ¬ Diagonal τ ∧ Adm 2 τ)).card = 2 := by
  decide +kernel

/-- `|c1| ≤ 15`, so `|c| ≤ 15|d|` (used for the offset bound `|k| ≤ 10t+1` at d = ±1). -/
theorem abs_c1_le : ∀ τ : Fin 5 → Fin 3, ∀ i, |c1 τ i| ≤ 15 := by
  decide +kernel

theorem abs_c_le (d : ℤ) (τ : Fin 5 → Fin 3) (i : Fin 3) : |c d τ i| ≤ 15 * |d| := by
  unfold c; rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_c1_le τ i) (abs_nonneg d)

/-! ## Any odd world -/

theorem not_eight_dvd_mul {d x : ℤ} (hd : Odd d) (hx : ¬ (8 : ℤ) ∣ x) : ¬ (8 : ℤ) ∣ d * x := by
  intro h
  apply hx
  have hc : IsCoprime (8 : ℤ) d := by
    have : IsCoprime (2 : ℤ) d := (Int.isCoprime_iff_gcd_eq_one).2 (by
      rcases hd with ⟨k, rfl⟩; simp [Int.gcd_comm])
    simpa using this.pow_left (m := 3)
  exact hc.dvd_of_dvd_mul_left h

theorem forcing_table_world {d : ℤ} (hd : Odd d) (τ : Fin 5 → Fin 3) (hτ : ¬ Diagonal τ) :
    ∃ i, c d τ i ≠ 0 ∧ ¬ (8 : ℤ) ∣ c d τ i := by
  obtain ⟨i, hi⟩ := forcing_table τ hτ
  refine ⟨i, ?_, not_eight_dvd_mul hd hi⟩
  intro h0; apply not_eight_dvd_mul hd hi; unfold c at h0; rw [h0]; exact dvd_zero _

theorem c_eq_zero_of_diagonal (d : ℤ) {τ : Fin 5 → Fin 3} (hτ : Diagonal τ) (i : Fin 3) :
    c d τ i = 0 := by
  simp [c, (c1_eq_zero_iff τ).2 hτ i]

/-! ## Lemma A: one step from a deep state -/

/-- Depth ≥ n: every carry is divisible by `2^n`. -/
def DepthGe (V : Fin 3 → ℤ) (n : ℕ) : Prop := ∀ i, (2 : ℤ) ^ n ∣ V i

/-- One integral step: `2^b V' = 3V + c`. -/
def Step (d : ℤ) (τ : Fin 5 → Fin 3) (b : ℕ) (V V' : Fin 3 → ℤ) : Prop :=
  ∀ i, (2 : ℤ) ^ b * V' i = 3 * V i + c d τ i

/-- At depth ≥ 3 (b ≤ 2) the step is integral iff `2^b ∣ c(τ)`. -/
theorem integral_iff_adm {d : ℤ} (hd : Odd d) {τ : Fin 5 → Fin 3} {b : ℕ} (hb : b ≤ 2)
    {V : Fin 3 → ℤ} (hV : DepthGe V 3) :
    (∀ i, (2 : ℤ) ^ b ∣ 3 * V i + c d τ i) ↔ Adm b τ := by
  have h8 : ∀ i, (2 : ℤ) ^ b ∣ 3 * V i :=
    fun i => (pow_dvd_pow 2 (by omega : b ≤ 3)).trans ((hV i).mul_left 3)
  have hc : IsCoprime ((2 : ℤ) ^ b) d := by
    have : IsCoprime (2 : ℤ) d := (Int.isCoprime_iff_gcd_eq_one).2 (by
      rcases hd with ⟨k, rfl⟩; simp [Int.gcd_comm])
    exact this.pow_left
  constructor
  · intro h i
    have := (dvd_add_right (h8 i)).1 (h i)
    exact hc.dvd_of_dvd_mul_left this
  · intro h i
    exact dvd_add (h8 i) ((h i).mul_left d)

/-- **Lemma A, non-diagonal case.** From depth ≥ 3, a non-diagonal integral step lands at
depth ≤ 2 − b: some carry is not divisible by `2^(3−b)`. -/
theorem lemmaA_nondiag {d : ℤ} (hd : Odd d) {τ : Fin 5 → Fin 3} (hτ : ¬ Diagonal τ) {b : ℕ}
    (hb : b ≤ 2) {V V' : Fin 3 → ℤ} (hV : DepthGe V 3) (hs : Step d τ b V V') :
    ∃ i, ¬ (2 : ℤ) ^ (3 - b) ∣ V' i := by
  obtain ⟨i, -, hi⟩ := forcing_table_world hd τ hτ
  refine ⟨i, fun h => hi ?_⟩
  have h1 : (8 : ℤ) ∣ 3 * V i + c d τ i := by
    rw [← hs i]
    have := mul_dvd_mul_left ((2 : ℤ) ^ b) h
    rwa [← pow_add, show b + (3 - b) = 3 by omega] at this
  exact (dvd_add_right ((hV i).mul_left 3)).1 (by simpa using h1)

/-- **Lemma A, diagonal case.** `V' = 3V/2^b`, and `2^n ∣ V'_r ↔ 2^(n+b) ∣ V_r` for every n:
the depth drops by exactly b. -/
theorem lemmaA_diag {d : ℤ} {τ : Fin 5 → Fin 3} (hτ : Diagonal τ) {b : ℕ}
    {V V' : Fin 3 → ℤ} (hs : Step d τ b V V') (i : Fin 3) (n : ℕ) :
    (2 : ℤ) ^ b * V' i = 3 * V i ∧ ((2 : ℤ) ^ n ∣ V' i ↔ (2 : ℤ) ^ (n + b) ∣ V i) := by
  have he : (2 : ℤ) ^ b * V' i = 3 * V i := by
    rw [hs i, c_eq_zero_of_diagonal d hτ i, add_zero]
  refine ⟨he, ?_⟩
  have hc : IsCoprime ((2 : ℤ) ^ (n + b)) 3 := by
    have : IsCoprime (2 : ℤ) 3 := (Int.isCoprime_iff_gcd_eq_one).2 (by norm_num)
    exact this.pow_left
  constructor
  · intro h
    have : (2 : ℤ) ^ (n + b) ∣ 3 * V i := by
      rw [← he, pow_add, mul_comm ((2:ℤ)^n)]; exact mul_dvd_mul_left _ h
    exact hc.dvd_of_dvd_mul_left this
  · intro h
    have h3 : (2 : ℤ) ^ b * 2 ^ n ∣ 2 ^ b * V' i := by
      rw [he, ← pow_add, add_comm]; exact h.mul_left 3
    exact (mul_dvd_mul_iff_left (pow_ne_zero b (by norm_num : (2 : ℤ) ≠ 0))).1 h3

/-- **Lemma A.** From a state of depth ≥ 3, an integral step with b ∈ {1,2} is either diagonal
(`2^b V' = 3V`, depth drops by exactly b) or lands at depth ≤ 2 − b ≤ 1. -/
theorem lemmaA {d : ℤ} (hd : Odd d) (τ : Fin 5 → Fin 3) {b : ℕ} (hb : b ≤ 2)
    {V V' : Fin 3 → ℤ} (hV : DepthGe V 3) (hs : Step d τ b V V') :
    (Diagonal τ ∧ ∀ i n, (2 : ℤ) ^ b * V' i = 3 * V i ∧
        ((2 : ℤ) ^ n ∣ V' i ↔ (2 : ℤ) ^ (n + b) ∣ V i)) ∨
    (¬ Diagonal τ ∧ ∃ i, ¬ (2 : ℤ) ^ (3 - b) ∣ V' i) := by
  by_cases hτ : Diagonal τ
  · exact Or.inl ⟨hτ, fun i n => lemmaA_diag hτ hs i n⟩
  · exact Or.inr ⟨hτ, lemmaA_nondiag hd hτ hb hV hs⟩

/-- Corollary with b ≥ 1: a non-diagonal step from depth ≥ 3 lands at depth ≤ 1
(some carry not divisible by 4). -/
theorem lemmaA_le_one {d : ℤ} (hd : Odd d) {τ : Fin 5 → Fin 3} (hτ : ¬ Diagonal τ) {b : ℕ}
    (hb1 : 1 ≤ b) (hb : b ≤ 2) {V V' : Fin 3 → ℤ} (hV : DepthGe V 3) (hs : Step d τ b V V') :
    ∃ i, ¬ (4 : ℤ) ∣ V' i := by
  obtain ⟨i, hi⟩ := lemmaA_nondiag hd hτ hb hV hs
  refine ⟨i, fun h => hi ((pow_dvd_pow 2 (by omega : 3 - b ≤ 2)).trans (by simpa using h))⟩

/-! ## Lemma C: unique centre -/

/-- **Lemma C (unique centre).** Two offsets with `|k|, |k'| ≤ B` that both make `X + k`
divisible by `2^e`, where `2^e > 2B + 1`, coincide. With `B = 10t + 1` this is the threshold
`2^e > 20t + 3`. -/
theorem lemmaC {X k k' B : ℤ} {e : ℕ} (hk : |k| ≤ B) (hk' : |k'| ≤ B)
    (he : 2 * B + 1 < (2 : ℤ) ^ e) (h1 : (2 : ℤ) ^ e ∣ X + k) (h2 : (2 : ℤ) ^ e ∣ X + k') :
    k = k' := by
  have hd : (2 : ℤ) ^ e ∣ k - k' := by
    have := dvd_sub h1 h2; rwa [show X + k - (X + k') = k - k' by ring] at this
  have hlt : |k - k'| < (2 : ℤ) ^ e := by
    have := abs_sub k k'; linarith
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  linarith

theorem lemmaC_time {X k k' : ℤ} {t e : ℕ} (hk : |k| ≤ 10 * t + 1) (hk' : |k'| ≤ 10 * t + 1)
    (he : 20 * (t : ℤ) + 3 < (2 : ℤ) ^ e) (h1 : (2 : ℤ) ^ e ∣ X + k)
    (h2 : (2 : ℤ) ^ e ∣ X + k') : k = k' :=
  lemmaC hk hk' (by linarith) h1 h2

/-- Vector form: the deep offset vector is unique (rowwise). -/
theorem lemmaC_vec {X k k' : Fin 3 → ℤ} {t e : ℕ} (hk : ∀ i, |k i| ≤ 10 * t + 1)
    (hk' : ∀ i, |k' i| ≤ 10 * t + 1) (he : 20 * (t : ℤ) + 3 < (2 : ℤ) ^ e)
    (h1 : DepthGe (X + k) e) (h2 : DepthGe (X + k') e) : k = k' :=
  funext fun i => lemmaC_time (hk i) (hk' i) he (h1 i) (h2 i)

/-! ## Lemma D: run conjugacy (one-step algebra) -/

/-- **Lemma D (one step).** Write `V = W + k̃` with `2^b W' = 3W` (the centre is still deep).
Then the step `2^b V' = 3V + c` is integral iff `2^b ∣ 3k̃ + c`, and then
`V' − W' = (3k̃ + c)/2^b`: the offsets run the environment-free (V = 0) dynamics. -/
theorem lemmaD {W W' kt c : ℤ} {b : ℕ} (hW : (2 : ℤ) ^ b * W' = 3 * W) :
    ((2 : ℤ) ^ b ∣ 3 * (W + kt) + c ↔ (2 : ℤ) ^ b ∣ 3 * kt + c) ∧
    ∀ V', (2 : ℤ) ^ b * V' = 3 * (W + kt) + c → (2 : ℤ) ^ b * (V' - W') = 3 * kt + c := by
  refine ⟨?_, fun V' h => by rw [mul_sub, h, hW]; ring⟩
  have : 3 * (W + kt) + c = 2 ^ b * W' + (3 * kt + c) := by rw [hW]; ring
  rw [this]; exact dvd_add_right (dvd_mul_right _ _)

end CollatzConjecture.DeepRunForcing
