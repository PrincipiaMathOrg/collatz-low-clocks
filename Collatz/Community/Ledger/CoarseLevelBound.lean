import Mathlib
import Collatz.Community.Ledger.BackwardChainEquidist

/-!
# Coarse- and fine-level binomial bound for the subtree count difference

W-weighted Lemma 2.2 (confirmed by critic-165 §2), in exact finite form, together with the
symmetric fine-level version (critic-165 §1) and the window decomposition.

* `L f y = ¾ (f (2y) + 1[y ≡ 2 (mod 3)] · f ((2y-1)/3))` is the backward transfer operator,
  `W n = Lⁿ 1`, `D n = W (n+1) - W n`.
* `W_eq`: `W n y = (3/4)ⁿ · N n y` with `N n y = #T^{-n}(y)` (lean-68's `preds`), and
  `D_eq`: `D n y = (3/4)ⁿ · B n y / 4` with lean-68's bias `B n y = 3 #₂ - N n`.
* `avg M k f y` is the mean of `f` over the `3^(M-k)` lifts `y + 3^k j` (`j < 3^(M-k)`), i.e.
  over the residues mod `3^M` in the class `y mod 3^k`; for `f` of period `3^M` this is the
  conditional expectation `E_k f`. `lev M k f = avg M k f - avg M (k-1) f` is the level-`k`
  martingale difference `Δ_k f`. Both are independent of the depth `M` once `f` has period
  `3^M` (`avg_depth`).

Main results:
* `lev_D_le` (**Lemma 2.2**): `|Δ_k D_n (y)| ≤ ½ (3/4)ⁿ C(n, k-1)` for all `k ≥ 1`, `y`.
* `lev_B_le` (B-language): `|Δ_k B_n (y)| ≤ 2 C(n, k-1)`;
  `lev_B_le_int`: the same with exact integer class sums
  `|3 Σ_{j<3^(M-k)} B_n(y + 3^k j) - Σ_{j<3^(M-k+1)} B_n(y + 3^(k-1) j)| ≤ 2 C(n,k-1) 3^(M-k+1)`.
* `lev_D_le_fine`, `lev_B_le_fine` (symmetric fine levels): `|Δ_{n+1-j} D_n| ≤ ½ (3/4)ⁿ C(n, j)`.
* `D_eq_sum_lev`: `D_n = Σ_{k=1}^{n+1} Δ_k D_n`; `D_window`: for `a ≤ b ≤ n+1`,
  `|D_n y - Σ_{a ≤ i < b} Δ_{i+1} D_n y| ≤ ½ (3/4)ⁿ (Σ_{i<a} C(n,i) + Σ_{i<n+1-b} C(n,i))`.
-/

namespace CollatzConjecture
namespace CoarseLevelBound

open Finset Function BackwardChainEquidist

/-! ## 1. Sums of periodic functions -/

theorem sum_shift {g : ℕ → ℚ} {Q : ℕ} (hg : Periodic g Q) (y : ℕ) :
    ∑ j ∈ range Q, g (y + j) = ∑ j ∈ range Q, g j := by
  induction y with
  | zero => simp
  | succ y ih =>
    have h1 := Finset.sum_range_succ (fun j => g (y + j)) Q
    have h2 := Finset.sum_range_succ' (fun j => g (y + j)) Q
    have h3 : g (y + Q) = g y := hg y
    simp only [add_zero] at h1 h2
    rw [← ih]
    have e : ∀ j, g (y + 1 + j) = g (y + (j + 1)) := fun j => by
      rw [add_assoc, add_comm 1 j]
    simp_rw [e]
    linarith

theorem sum_three_mul {g : ℕ → ℚ} {Q : ℕ} (hg : Periodic g Q) :
    ∑ j ∈ range (3 * Q), g j = 3 * ∑ j ∈ range Q, g j := by
  have e : 3 * Q = Q + (Q + Q) := by ring
  have h1 : ∀ x, g (Q + x) = g x := fun x => by rw [add_comm]; exact hg x
  rw [e, Finset.sum_range_add, Finset.sum_range_add]
  simp only [h1]
  ring

theorem sum_split3 (h : ℕ → ℚ) (Q : ℕ) :
    ∑ j ∈ range (3 * Q), h j = ∑ i ∈ range Q, (h (3 * i) + h (3 * i + 1) + h (3 * i + 2)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show 3 * (Q + 1) = 3 * Q + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show 3 * Q + 1 + 1 = 3 * Q + 2 by omega]
    ring

theorem sum_double {g : ℕ → ℚ} {Q : ℕ} (hg : Periodic g Q) (hQ : Odd Q) :
    ∑ j ∈ range Q, g (2 * j) = ∑ j ∈ range Q, g j := by
  have hQ0 : 0 < Q := hQ.pos
  obtain ⟨c, hc⟩ := hQ
  refine Finset.sum_nbij' (fun j => 2 * j % Q) (fun j => (c + 1) * j % Q) ?_ ?_ ?_ ?_ ?_
  · intro a _; simp only [mem_range]; exact Nat.mod_lt _ hQ0
  · intro a _; simp only [mem_range]; exact Nat.mod_lt _ hQ0
  · intro a ha
    simp only [mem_range] at ha
    show (c + 1) * (2 * a % Q) % Q = a
    rw [Nat.mul_mod_mod, show (c + 1) * (2 * a) = a + Q * a by rw [hc]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · intro a ha
    simp only [mem_range] at ha
    show 2 * ((c + 1) * a % Q) % Q = a
    rw [Nat.mul_mod_mod, show 2 * ((c + 1) * a) = a + Q * a by rw [hc]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · intro a _
    exact (hg.map_mod_nat _).symm

theorem periodic_mul {f : ℕ → ℚ} {c : ℕ} (hf : Periodic f c) (m x : ℕ) :
    f (x + m * c) = f x := by
  have := hf.nat_mul m x
  simpa using this

theorem periodic_mono {f : ℕ → ℚ} {P Q : ℕ} (hf : Periodic f (3 ^ P)) (h : P ≤ Q) :
    Periodic f (3 ^ Q) := by
  intro x
  have := periodic_mul hf (3 ^ (Q - P)) x
  rwa [← pow_add, Nat.sub_add_cancel h] at this

/-! ## 2. The operator, the orbit, and the level averages -/

/-- The backward transfer operator `𝓛 f (y) = ¾ (f (2y) + 1[y ≡ 2 (3)] f ((2y-1)/3))`. -/
def L (f : ℕ → ℚ) (y : ℕ) : ℚ :=
  3 / 4 * (f (2 * y) + if y % 3 = 2 then f ((2 * y - 1) / 3) else 0)

/-- `W n = 𝓛ⁿ 1`. -/
def W (n : ℕ) : ℕ → ℚ := L^[n] (fun _ => 1)

/-- `D n = W (n+1) - W n`. -/
def D (n : ℕ) : ℕ → ℚ := W (n + 1) - W n

/-- Level-`k` average computed at depth `M`: mean of `f` over the `3^(M-k)` points
`y + 3^k j`, `j < 3^(M-k)` (the residues mod `3^M` in the class of `y` mod `3^k`). -/
def avg (M k : ℕ) (f : ℕ → ℚ) (y : ℕ) : ℚ :=
  (∑ j ∈ range (3 ^ (M - k)), f (y + 3 ^ k * j)) / 3 ^ (M - k)

/-- The level-`k` martingale difference `Δ_k f = E_k f - E_{k-1} f` (at depth `M`). -/
def lev (M k : ℕ) (f : ℕ → ℚ) (y : ℕ) : ℚ := avg M k f y - avg M (k - 1) f y

theorem L_sub (f g : ℕ → ℚ) : L (f - g) = L f - L g := by
  funext y
  simp only [L, Pi.sub_apply]
  split_ifs <;> ring

theorem L_periodic {P : ℕ} {f : ℕ → ℚ} (hf : Periodic f (3 ^ P)) :
    Periodic (L f) (3 ^ (P + 1)) := by
  intro y
  unfold L
  have h2 : f (2 * (y + 3 ^ (P + 1))) = f (2 * y) := by
    rw [show 2 * (y + 3 ^ (P + 1)) = 2 * y + 6 * 3 ^ P by ring]
    exact periodic_mul hf 6 _
  have hm : (y + 3 ^ (P + 1)) % 3 = y % 3 := by
    rw [pow_succ, Nat.add_mul_mod_self_right]
  rw [h2, hm]
  by_cases hy : y % 3 = 2
  · have hv : (2 * (y + 3 ^ (P + 1)) - 1) / 3 = (2 * y - 1) / 3 + 2 * 3 ^ P := by
      rw [pow_succ]
      generalize 3 ^ P = t
      omega
    simp only [hy, ↓reduceIte, hv]
    rw [periodic_mul hf 2]
  · simp only [hy, ↓reduceIte]

theorem W_zero : W 0 = fun _ => 1 := rfl

theorem W_succ (n : ℕ) : W (n + 1) = L (W n) := Function.iterate_succ_apply' L n _

theorem W_periodic (n : ℕ) : Periodic (W n) (3 ^ n) := by
  induction n with
  | zero => intro y; rfl
  | succ n ih => rw [W_succ]; exact L_periodic ih

theorem D_periodic (n : ℕ) : Periodic (D n) (3 ^ (n + 1)) :=
  (W_periodic (n + 1)).sub (periodic_mono (W_periodic n) (Nat.le_succ n))

theorem D_succ (n : ℕ) : D (n + 1) = L (D n) := by
  rw [D, D, W_succ (n + 1), W_succ n, L_sub]

theorem D_zero_apply (y : ℕ) :
    D 0 y = 3 / 4 * (1 + if y % 3 = 2 then 1 else 0) - 1 := by
  simp only [D, Pi.sub_apply, W_succ, W_zero, L]

/-! ## 3. Elementary properties of the level averages -/

theorem avg_eq_self {M k : ℕ} {f : ℕ → ℚ} (hf : Periodic f (3 ^ k)) (y : ℕ) :
    avg M k f y = f y := by
  unfold avg
  have h : ∀ j, f (y + 3 ^ k * j) = f y := fun j => by rw [mul_comm]; exact periodic_mul hf j y
  simp only [h, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem avg_succ_depth {M k : ℕ} {f : ℕ → ℚ} (hf : Periodic f (3 ^ M)) (y : ℕ) :
    avg (M + 1) k f y = avg M k f y := by
  unfold avg
  rcases le_or_gt k M with hk | hk
  · have e : M + 1 - k = (M - k) + 1 := by omega
    have hg : Periodic (fun j => f (y + 3 ^ k * j)) (3 ^ (M - k)) := by
      intro j
      show f (y + 3 ^ k * (j + 3 ^ (M - k))) = f (y + 3 ^ k * j)
      rw [mul_add, ← pow_add, Nat.add_sub_cancel' hk, ← add_assoc]
      exact hf _
    rw [e, show 3 ^ (M - k + 1) = 3 * 3 ^ (M - k) by ring, sum_three_mul hg]
    rw [pow_succ]
    field_simp
  · rw [show M + 1 - k = 0 by omega, show M - k = 0 by omega]

theorem avg_depth {M M' k : ℕ} {f : ℕ → ℚ} (hf : Periodic f (3 ^ M)) (h : M ≤ M') (y : ℕ) :
    avg M' k f y = avg M k f y := by
  induction M', h using Nat.le_induction with
  | base => rfl
  | succ M' hM ih => rw [avg_succ_depth (periodic_mono hf hM), ih]

theorem lev_depth {M M' k : ℕ} {f : ℕ → ℚ} (hf : Periodic f (3 ^ M)) (h : M ≤ M') (y : ℕ) :
    lev M' k f y = lev M k f y := by
  unfold lev; rw [avg_depth hf h, avg_depth hf h]

theorem avg_const_mul (M k : ℕ) (c : ℚ) (f : ℕ → ℚ) (y : ℕ) :
    avg M k (fun x => c * f x) y = c * avg M k f y := by
  unfold avg; rw [← Finset.mul_sum]; ring

theorem lev_const_mul (M k : ℕ) (c : ℚ) (f : ℕ → ℚ) (y : ℕ) :
    lev M k (fun x => c * f x) y = c * lev M k f y := by
  unfold lev; rw [avg_const_mul, avg_const_mul]; ring

theorem lev_eq_zero_of_lt {M k : ℕ} (h : M < k) (f : ℕ → ℚ) (y : ℕ) : lev M k f y = 0 := by
  unfold lev avg
  rw [show M - k = 0 by omega, show M - (k - 1) = 0 by omega]
  simp

/-- The full average of a `3^M`-periodic function does not depend on the base point. -/
theorem avg_zero_eq {M : ℕ} {f : ℕ → ℚ} (hf : Periodic f (3 ^ M)) (y : ℕ) :
    avg M 0 f y = (∑ j ∈ range (3 ^ M), f j) / 3 ^ M := by
  unfold avg
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [sum_shift hf]

/-- **Lemma 2.1 at the level of averages**: for `1 ≤ k ≤ M` and `f` of period `3^(M-1)`,
`E_k (𝓛 f) (y) = ¾ (E_k f (2y) + 1[y ≡ 2] E_{k-1} f ((2y-1)/3))`. -/
theorem avg_L {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) {f : ℕ → ℚ}
    (hf : Periodic f (3 ^ (M - 1))) (y : ℕ) :
    avg M k (L f) y = 3 / 4 * (avg M k f (2 * y) +
      if y % 3 = 2 then avg M (k - 1) f ((2 * y - 1) / 3) else 0) := by
  have hf' : Periodic f (3 ^ M) := periodic_mono hf (Nat.sub_le M 1)
  have hodd : Odd (3 ^ (M - k)) := Odd.pow (by decide)
  have hk : 3 ^ k = 3 * 3 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hres : ∀ j, (y + 3 ^ k * j) % 3 = y % 3 := by
    intro j; rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
  have hg : Periodic (fun j => f (2 * y + 3 ^ k * j)) (3 ^ (M - k)) := by
    intro j
    show f (2 * y + 3 ^ k * (j + 3 ^ (M - k))) = f (2 * y + 3 ^ k * j)
    rw [mul_add, ← pow_add, show k + (M - k) = M by omega, ← add_assoc]
    exact hf' _
  have hE : ∑ j ∈ range (3 ^ (M - k)), f (2 * (y + 3 ^ k * j)) =
      ∑ j ∈ range (3 ^ (M - k)), f (2 * y + 3 ^ k * j) := by
    rw [← sum_double hg hodd]
    apply sum_congr rfl
    intro j _
    congr 1
    ring
  have hM1 : M - (k - 1) = M - k + 1 := by omega
  unfold avg L
  rw [hM1]
  simp only [hres]
  by_cases hy : y % 3 = 2
  · have hg2 : Periodic (fun j => f ((2 * y - 1) / 3 + 3 ^ (k - 1) * j)) (3 ^ (M - k)) := by
      intro j
      show f ((2 * y - 1) / 3 + 3 ^ (k - 1) * (j + 3 ^ (M - k))) =
        f ((2 * y - 1) / 3 + 3 ^ (k - 1) * j)
      rw [mul_add, ← pow_add, show k - 1 + (M - k) = M - 1 by omega, ← add_assoc]
      exact hf _
    have hO : ∑ j ∈ range (3 ^ (M - k)), f ((2 * (y + 3 ^ k * j) - 1) / 3) =
        ∑ j ∈ range (3 ^ (M - k)), f ((2 * y - 1) / 3 + 3 ^ (k - 1) * j) := by
      rw [← sum_double hg2 hodd]
      apply sum_congr rfl
      intro j _
      congr 1
      rw [hk]
      generalize 3 ^ (k - 1) = t
      rw [show 3 * t * j = 3 * (t * j) by ring, show t * (2 * j) = 2 * (t * j) by ring]
      generalize t * j = s
      omega
    simp only [hy, ↓reduceIte]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hE, hO,
      show 3 ^ (M - k + 1) = 3 * 3 ^ (M - k) by ring, sum_three_mul hg2]
    field_simp
    ring
  · simp only [hy, ↓reduceIte, add_zero]
    rw [← Finset.mul_sum, hE]
    ring

/-- `𝓛` preserves the Haar integral: `E_0 (𝓛 f) = E_0 f` for `f` of period `3^(M-1)`. -/
theorem avg_zero_L {M : ℕ} (hM : 1 ≤ M) {f : ℕ → ℚ} (hf : Periodic f (3 ^ (M - 1)))
    (y : ℕ) : avg M 0 (L f) y = avg M 0 f y := by
  have hf' : Periodic f (3 ^ M) := periodic_mono hf (Nat.sub_le M 1)
  have hLf : Periodic (L f) (3 ^ M) := by
    have := L_periodic hf
    rwa [Nat.sub_add_cancel hM] at this
  rw [avg_zero_eq hLf, avg_zero_eq hf']
  congr 1
  set Q := 3 ^ (M - 1) with hQ
  have h3 : 3 ^ M = 3 * Q := by rw [hQ, ← pow_succ']; congr 1; omega
  have hodd : Odd Q := Odd.pow (by decide)
  rw [h3, sum_split3, sum_three_mul hf]
  have hval : ∀ i, L f (3 * i) + L f (3 * i + 1) + L f (3 * i + 2) =
      3 / 4 * ((f (2 * (3 * i)) + f (2 * (3 * i + 1)) + f (2 * (3 * i + 2))) + f (1 + 2 * i)) := by
    intro i
    simp only [L]
    have e0 : 3 * i % 3 = 0 := by omega
    have e1 : (3 * i + 1) % 3 = 1 := by omega
    have e2 : (3 * i + 2) % 3 = 2 := by omega
    have e3 : (2 * (3 * i + 2) - 1) / 3 = 1 + 2 * i := by omega
    simp only [e0, e1, e2, e3]
    norm_num
    ring
  simp only [hval]
  have hf3 : Periodic f (3 * Q) := by rw [← h3]; exact hf'
  have hodd3 : Odd (3 * Q) := by rw [← h3]; exact Odd.pow (by decide)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← sum_split3 (fun j => f (2 * j)),
    sum_double hf3 hodd3]
  have hg : Periodic (fun i => f (1 + i)) Q := by
    intro i; show f (1 + (i + Q)) = f (1 + i); rw [← add_assoc]; exact hf _
  rw [show (∑ i ∈ range Q, f (1 + 2 * i)) = ∑ i ∈ range Q, (fun i => f (1 + i)) (2 * i) from rfl,
    sum_double hg hodd, sum_shift hf, sum_three_mul hf]
  ring

theorem D_mean {n M : ℕ} (h : n + 1 ≤ M) (y : ℕ) : avg M 0 (D n) y = 0 := by
  have hp : Periodic (W n) (3 ^ (M - 1)) := periodic_mono (W_periodic n) (by omega)
  have e : avg M 0 (D n) y = avg M 0 (W (n + 1)) y - avg M 0 (W n) y := by
    unfold avg D; simp only [Pi.sub_apply, Finset.sum_sub_distrib]; ring
  rw [e, W_succ, avg_zero_L (by omega) hp, sub_self]

/-! ## 4. The level recursion (W-weighted Lemma 2.1) -/

/-- **Lemma 2.1** (`k ≥ 2`): `Δ_k (𝓛 f) = ¾ (Δ_k f) ∘ 2 + ¾ J (Δ_{k-1} f)`. -/
theorem lev_L {M k : ℕ} (hk : 2 ≤ k) (hkM : k ≤ M) {f : ℕ → ℚ}
    (hf : Periodic f (3 ^ (M - 1))) (y : ℕ) :
    lev M k (L f) y = 3 / 4 * lev M k f (2 * y) +
      3 / 4 * (if y % 3 = 2 then lev M (k - 1) f ((2 * y - 1) / 3) else 0) := by
  unfold lev
  rw [avg_L (by omega) hkM hf, avg_L (by omega) (by omega) hf]
  split_ifs <;> ring

/-- Level `1` for mean-zero `f`: `Δ_1 (𝓛 f) = ¾ (Δ_1 f) ∘ 2`. -/
theorem lev_one_L {M : ℕ} (hM : 1 ≤ M) {f : ℕ → ℚ} (hf : Periodic f (3 ^ (M - 1)))
    (h0 : ∀ y, avg M 0 f y = 0) (y : ℕ) :
    lev M 1 (L f) y = 3 / 4 * lev M 1 f (2 * y) := by
  unfold lev
  rw [Nat.sub_self, avg_L le_rfl hM hf, avg_zero_L hM hf, Nat.sub_self]
  simp only [h0]
  split_ifs <;> ring

/-! ## 5. Lemma 2.2 -/

theorem lev_D_aux (M : ℕ) : ∀ n, n + 2 ≤ M → ∀ k, 1 ≤ k → ∀ y,
    |lev M k (D n) y| ≤ 1 / 2 * (3 / 4) ^ n * (n.choose (k - 1) : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro hM k hk y
    have hp : Periodic (D 0) (3 ^ 1) := D_periodic 0
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · unfold lev
      rw [Nat.sub_self, avg_eq_self hp, D_mean (by omega), D_zero_apply]
      split_ifs <;> norm_num [abs_of_nonneg, abs_of_nonpos]
    · unfold lev
      rw [avg_eq_self (periodic_mono hp (by omega)), avg_eq_self (periodic_mono hp (by omega)),
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ n ih =>
    intro hM k hk y
    have ih' := ih (by omega)
    have hp : Periodic (D n) (3 ^ (M - 1)) := periodic_mono (D_periodic n) (by omega)
    rw [D_succ]
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rw [lev_one_L (by omega) hp (D_mean (by omega)), abs_mul]
      have h1 := ih' 1 le_rfl (2 * y)
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h1 ⊢
      rw [abs_of_pos (by norm_num : (0 : ℚ) < 3 / 4), pow_succ]
      nlinarith
    · rcases le_or_gt k M with hkM | hkM
      · rw [lev_L hk2 hkM hp]
        have h1 := ih' k hk (2 * y)
        have h2 := ih' (k - 1) (by omega) ((2 * y - 1) / 3)
        have hite : |(if y % 3 = 2 then lev M (k - 1) (D n) ((2 * y - 1) / 3) else 0)| ≤
            1 / 2 * (3 / 4) ^ n * (n.choose (k - 1 - 1) : ℚ) := by
          split_ifs
          · exact h2
          · simp only [abs_zero]; positivity
        have hC : ((n + 1).choose (k - 1) : ℚ) = n.choose (k - 1 - 1) + n.choose (k - 1) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega,
            Nat.choose_succ_succ]
          push_cast; ring
        have ht := abs_add_le (3 / 4 * lev M k (D n) (2 * y))
          (3 / 4 * (if y % 3 = 2 then lev M (k - 1) (D n) ((2 * y - 1) / 3) else 0))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 3 / 4)] at ht
        rw [hC, pow_succ]
        nlinarith
      · rw [lev_eq_zero_of_lt hkM, abs_zero]
        positivity

/-- **W-weighted Lemma 2.2** (unconditional): for every `n`, every level `k ≥ 1`, every point
`y` and every depth `M ≥ n + 1` (where `D n` has period `3^(n+1)`),
`|Δ_k (W_{n+1} - W_n) (y)| ≤ ½ (3/4)ⁿ C(n, k-1)`. -/
theorem lev_D_le {n k M : ℕ} (hk : 1 ≤ k) (hM : n + 1 ≤ M) (y : ℕ) :
    |lev M k (D n) y| ≤ 1 / 2 * (3 / 4) ^ n * (n.choose (k - 1) : ℚ) := by
  have hp : Periodic (D n) (3 ^ M) := periodic_mono (D_periodic n) hM
  rw [← lev_depth hp (Nat.le_succ M)]
  exact lev_D_aux (M + 1) n (by omega) k hk y

/-- **Fine levels** (critic-165 §1): by `C(n, k-1) = C(n, n-k+1)`,
`|Δ_{n+1-j} D_n (y)| ≤ ½ (3/4)ⁿ C(n, j)`. -/
theorem lev_D_le_fine {n j M : ℕ} (hj : j ≤ n) (hM : n + 1 ≤ M) (y : ℕ) :
    |lev M (n + 1 - j) (D n) y| ≤ 1 / 2 * (3 / 4) ^ n * (n.choose j : ℚ) := by
  have h := lev_D_le (k := n + 1 - j) (by omega) hM y
  rwa [show n + 1 - j - 1 = n - j by omega, Nat.choose_symm hj] at h

/-! ## 6. Link with the backward tree counts `N` and the bias `B` (lean-68) -/

theorem preds_succ_eq (l y : ℕ) : preds (l + 1) y = (children y).biUnion (preds l) := by
  ext x
  simp only [mem_preds, Finset.mem_biUnion, mem_children, Function.iterate_succ_apply']
  constructor
  · intro hx; exact ⟨_, hx, rfl⟩
  · rintro ⟨u, hu, hx⟩; rw [hx]; exact hu

/-- Root recursion: `N_{l+1}(y) = N_l(2y) + 1[y ≡ 2] N_l((2y-1)/3)`. -/
theorem N_succ_root (l y : ℕ) :
    (N (l + 1) y : ℚ) = N l (2 * y) + if y % 3 = 2 then (N l ((2 * y - 1) / 3) : ℚ) else 0 := by
  have hcard : N (l + 1) y = ∑ u ∈ children y, N l u := by
    unfold N
    rw [preds_succ_eq, Finset.card_biUnion]
    intro u _ u' _ huu'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [mem_preds] at hx hx'
    exact huu' (hx.symm.trans hx')
  rw [hcard]
  unfold children
  by_cases hy : y % 3 = 2
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    push_cast; ring
  · simp only [hy, ↓reduceIte]
    simp

/-- `W_n = (3/4)ⁿ N_n`. -/
theorem W_eq (n y : ℕ) : W n y = (3 / 4) ^ n * N n y := by
  induction n generalizing y with
  | zero => simp [W_zero, N, preds]
  | succ n ih =>
    rw [W_succ, N_succ_root]
    simp only [L, ih]
    split_ifs <;> ring

/-- `W_{n+1} - W_n = (3/4)ⁿ B_n / 4`. -/
theorem D_eq (n y : ℕ) : D n y = (3 / 4) ^ n * (B n y : ℚ) / 4 := by
  have h3 := three_mul_N_succ n y
  have h3' : (3 : ℚ) * N (n + 1) y = 4 * N n y + (B n y : ℚ) := by exact_mod_cast h3
  simp only [D, Pi.sub_apply, W_eq]
  rw [pow_succ]
  linear_combination (3 / 4 : ℚ) ^ n / 4 * h3'

theorem B_eq_D (n : ℕ) : (fun y => (B n y : ℚ)) = fun y => (4 * (4 / 3) ^ n) * D n y := by
  funext y
  rw [D_eq]
  have : (4 / 3 : ℚ) ^ n * (3 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(B n y : ℚ)) * this

/-- `B_n` has period `3^(n+1)`, so `avg M k` at any depth `M ≥ n + 1` is its exact
conditional expectation on the classes mod `3^k`. -/
theorem B_periodic (n : ℕ) : Periodic (fun y => (B n y : ℚ)) (3 ^ (n + 1)) := by
  rw [B_eq_D]
  intro y
  simp only [D_periodic n y]

/-- **Lemma 2.2 in B-language**: the level-`k` part of `B_n = 3 #₂ - N_n` is at most
`2 C(n, k-1)` in absolute value, at every point and every depth `M ≥ n + 1`. -/
theorem lev_B_le {n k M : ℕ} (hk : 1 ≤ k) (hM : n + 1 ≤ M) (y : ℕ) :
    |lev M k (fun x => (B n x : ℚ)) y| ≤ 2 * (n.choose (k - 1) : ℚ) := by
  rw [B_eq_D, lev_const_mul, abs_mul, abs_of_pos (by positivity)]
  have h := lev_D_le (n := n) hk hM y
  have e : (4 / 3 : ℚ) ^ n * (3 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc 4 * (4 / 3) ^ n * |lev M k (D n) y|
      ≤ 4 * (4 / 3) ^ n * (1 / 2 * (3 / 4) ^ n * (n.choose (k - 1) : ℚ)) := by
        gcongr
    _ = 2 * (n.choose (k - 1) : ℚ) := by linear_combination 2 * (n.choose (k - 1) : ℚ) * e

theorem lev_B_le_fine {n j M : ℕ} (hj : j ≤ n) (hM : n + 1 ≤ M) (y : ℕ) :
    |lev M (n + 1 - j) (fun x => (B n x : ℚ)) y| ≤ 2 * (n.choose j : ℚ) := by
  have h := lev_B_le (n := n) (k := n + 1 - j) (by omega) hM y
  rwa [show n + 1 - j - 1 = n - j by omega, Nat.choose_symm hj] at h

/-- **Integer form.** With `S_k(y) = Σ_{j < 3^(M-k)} B_n(y + 3^k j)` (the sum of `B_n` over the
residues mod `3^M` in the class `y mod 3^k`), for `1 ≤ k ≤ M`, `n + 1 ≤ M`:
`|3 S_k(y) - S_{k-1}(y)| ≤ 2 C(n, k-1) 3^(M-k+1)`. -/
theorem lev_B_le_int {n k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) (hM : n + 1 ≤ M) (y : ℕ) :
    |3 * ∑ j ∈ range (3 ^ (M - k)), B n (y + 3 ^ k * j) -
        ∑ j ∈ range (3 ^ (M - k + 1)), B n (y + 3 ^ (k - 1) * j)| ≤
      2 * (n.choose (k - 1) : ℤ) * 3 ^ (M - k + 1) := by
  have h := lev_B_le (n := n) hk hM y
  unfold lev avg at h
  rw [show M - (k - 1) = M - k + 1 by omega] at h
  have hpos : (0 : ℚ) < 3 ^ (M - k + 1) := by positivity
  have e : (∑ j ∈ range (3 ^ (M - k)), (B n (y + 3 ^ k * j) : ℚ)) / 3 ^ (M - k) -
      (∑ j ∈ range (3 ^ (M - k + 1)), (B n (y + 3 ^ (k - 1) * j) : ℚ)) / 3 ^ (M - k + 1) =
      ((3 * ∑ j ∈ range (3 ^ (M - k)), (B n (y + 3 ^ k * j) : ℚ)) -
        ∑ j ∈ range (3 ^ (M - k + 1)), (B n (y + 3 ^ (k - 1) * j) : ℚ)) / 3 ^ (M - k + 1) := by
    rw [pow_succ]; field_simp; ring
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h
  have : (|3 * ∑ j ∈ range (3 ^ (M - k)), B n (y + 3 ^ k * j) -
        ∑ j ∈ range (3 ^ (M - k + 1)), B n (y + 3 ^ (k - 1) * j)| : ℚ) ≤
      ((2 * (n.choose (k - 1) : ℤ) * 3 ^ (M - k + 1) : ℤ) : ℚ) := by
    push_cast; exact h
  exact_mod_cast this

/-! ## 7. Telescoping and the coarse/fine window -/

/-- `D_n = Σ_{k=1}^{n+1} Δ_k D_n` (depth `n+1`; `E_0 D_n = 0`, `E_{n+1} D_n = D_n`). -/
theorem D_eq_sum_lev (n y : ℕ) :
    D n y = ∑ i ∈ range (n + 1), lev (n + 1) (i + 1) (D n) y := by
  have h := Finset.sum_range_sub (fun i => avg (n + 1) i (D n) y) (n + 1)
  rw [avg_eq_self (D_periodic n), D_mean le_rfl, sub_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rfl

theorem sum_choose_Ico_reflect {n b : ℕ} (hb : b ≤ n + 1) :
    ∑ i ∈ Ico b (n + 1), n.choose i = ∑ i ∈ range (n + 1 - b), n.choose i := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_range_reflect (fun j => n.choose j) (n + 1 - b))
  intro j hj
  simp only [mem_range] at hj
  show n.choose (b + j) = n.choose (n + 1 - b - 1 - j)
  rw [show n + 1 - b - 1 - j = n - (b + j) by omega, Nat.choose_symm (by omega)]

/-- **Window decomposition** (critic-165 §1): only the levels `a < k ≤ b` are left open;
the coarse levels `k ≤ a` and the fine levels `k > b` cost at most
`½ (3/4)ⁿ (Σ_{i<a} C(n,i) + Σ_{i<n+1-b} C(n,i))` together. -/
theorem D_window {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) (y : ℕ) :
    |D n y - ∑ i ∈ Ico a b, lev (n + 1) (i + 1) (D n) y| ≤
      1 / 2 * (3 / 4) ^ n *
        ((∑ i ∈ range a, (n.choose i : ℚ)) + ∑ i ∈ range (n + 1 - b), (n.choose i : ℚ)) := by
  have hsplit : D n y = (∑ i ∈ range a, lev (n + 1) (i + 1) (D n) y) +
      (∑ i ∈ Ico a b, lev (n + 1) (i + 1) (D n) y) +
      ∑ i ∈ Ico b (n + 1), lev (n + 1) (i + 1) (D n) y := by
    rw [D_eq_sum_lev, ← Finset.sum_range_add_sum_Ico _ (le_trans hab hb),
      ← Finset.sum_Ico_consecutive _ hab hb, add_assoc]
  have hb' : ∀ i, |lev (n + 1) (i + 1) (D n) y| ≤ 1 / 2 * (3 / 4) ^ n * (n.choose i : ℚ) := by
    intro i
    have := lev_D_le (n := n) (k := i + 1) (M := n + 1) (by omega) le_rfl y
    simpa using this
  have e2 : (∑ i ∈ range (n + 1 - b), (n.choose i : ℚ)) = ∑ i ∈ Ico b (n + 1), (n.choose i : ℚ) := by
    exact_mod_cast (sum_choose_Ico_reflect hb).symm
  rw [e2, hsplit, show ∀ p q r : ℚ, p + q + r - q = p + r from fun p q r => by ring, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  calc |(∑ i ∈ range a, lev (n + 1) (i + 1) (D n) y) +
        ∑ i ∈ Ico b (n + 1), lev (n + 1) (i + 1) (D n) y|
      ≤ |∑ i ∈ range a, lev (n + 1) (i + 1) (D n) y| +
          |∑ i ∈ Ico b (n + 1), lev (n + 1) (i + 1) (D n) y| := abs_add_le _ _
    _ ≤ (∑ i ∈ range a, |lev (n + 1) (i + 1) (D n) y|) +
          ∑ i ∈ Ico b (n + 1), |lev (n + 1) (i + 1) (D n) y| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun i _ => hb' i) (Finset.sum_le_sum fun i _ => hb' i)

end CoarseLevelBound
end CollatzConjecture

#print axioms CollatzConjecture.CoarseLevelBound.lev_D_le
#print axioms CollatzConjecture.CoarseLevelBound.lev_B_le
#print axioms CollatzConjecture.CoarseLevelBound.lev_B_le_int
#print axioms CollatzConjecture.CoarseLevelBound.lev_B_le_fine
#print axioms CollatzConjecture.CoarseLevelBound.D_window
