import Mathlib
import Collatz.Community.Ledger.ShellMechanicalPrefix
import Collatz.Community.Ledger.ShellOccupancyDecomposition

/-!
# The run-counting bound from the one-sided log gap

Sources: n-cdc16ee1ea and n-c6f5f149d2 (@bradley): "#starts in shell `k` with run `≥ m` is at most
`m (1 + 2^k / 3^(m-1))` when realizable words are mechanical"; mechanicality from the one-sided
log gap is `ShellMechanicalPrefix.E_eq_ceil` (n-afe7aebee8 §1, n-ee8924c8ed).

Setting. `f v : ℕ → ℕ` with `2 ^ v x * f x = 3x + 1` and `f x` odd for odd `x` (the Syracuse
odd map and its valuation). `ShellOccupancyDecomposition.starts f k m` is the set of odd `x` in
`[2^k, 2^(k+1))` whose first `m` iterates stay in the shell.

* `starts_card_le`: if the one-sided gap `Gap k (m - 1)` holds, then
  `#starts f k m ≤ m (1 + 2^k / 3^(m-1))`.
  Proof: each start's word is `E_j = ⌈j log₂ 3 - θ_x⌉` with `θ_x ∈ [0, 1)`; these words form a
  chain in `θ_x`, so at most `m` of them occur (fibres of `∑_{j ≤ m-1} E_j`); starts sharing a
  word with exponent sum `A` are congruent modulo `2^(A+1)` (odd endpoints), and
  `2^(A+1) > 3^(m-1)` because `3^(m-1) x ≤ 2^A f^(m-1) x` inside the shell (`three_pow_lt`); a
  residue class meets the shell in at most `2^k / 3^(m-1) + 1` points.
* `occ_le_of_gap`: with the gap through `R - 1`, entries `E(k) ≤ E` and run cap `R`, the
  occupancy bound `ShellOccupancyDecomposition.occ_le_sum_min` holds with no counting hypothesis.
* `syracuse_step`, `syracuse_starts_card_le`: the Syracuse odd map
  `x ↦ (3x+1) / 2^{v₂(3x+1)}` satisfies the step hypothesis, so the bound applies to it.

The word count is the mechanism of `SturmianPacking.sturmian_floor_card_le` (distinct mechanical
words number at most `r + 1`), here in ceiling form for full dyadic shells and combined with the
residue count. The gap `Gap k L` itself (exact
enclosures for each `k`, `L`) is not formalized here.
-/

namespace ShellCountingBound

open Finset

section Map

variable {f v : ℕ → ℕ}

/-- Odd points have odd iterates. -/
theorem iter_odd (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1) {x : ℕ}
    (hx : x % 2 = 1) : ∀ j, f^[j] x % 2 = 1 := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).2

theorem iter_step (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1) {x : ℕ}
    (hx : x % 2 = 1) (j : ℕ) : 2 ^ v (f^[j] x) * f^[j + 1] x = 3 * f^[j] x + 1 := by
  rw [Function.iterate_succ_apply']; exact (hf _ (iter_odd hf hx j)).1

/-- Two starts with the same first `L` valuations. -/
theorem two_word_cast (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {x x' L : ℕ} (hx : x % 2 = 1) (hx' : x' % 2 = 1) (hw : ∀ j < L, v (f^[j] x) = v (f^[j] x')) :
    ∀ j ≤ L, (3 : ℤ) ^ j * ((x : ℤ) - x') =
      2 ^ (∑ i ∈ range j, v (f^[i] x)) * ((f^[j] x : ℤ) - f^[j] x') := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : (2 : ℤ) ^ v (f^[j] x) * f^[j + 1] x = 3 * f^[j] x + 1 := by
      exact_mod_cast iter_step hf hx j
    have h2 : (2 : ℤ) ^ v (f^[j] x) * f^[j + 1] x' = 3 * f^[j] x' + 1 := by
      rw [hw j (by omega)]; exact_mod_cast iter_step hf hx' j
    rw [sum_range_succ, pow_add]
    linear_combination 3 * ih (by omega) - 2 ^ (∑ i ∈ range j, v (f^[i] x)) * (h1 - h2)

/-- Same word with odd endpoints: `2^(A+1) ∣ x - x'`. -/
theorem pow_dvd_of_word (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {x x' L : ℕ} (hx : x % 2 = 1) (hx' : x' % 2 = 1) (hw : ∀ j < L, v (f^[j] x) = v (f^[j] x')) :
    (2 : ℤ) ^ (∑ i ∈ range L, v (f^[i] x) + 1) ∣ (x : ℤ) - x' := by
  have hc := two_word_cast hf hx hx' hw L le_rfl
  have o1 := iter_odd hf hx L
  have o2 := iter_odd hf hx' L
  have hev : (2 : ℤ) ∣ (f^[L] x : ℤ) - f^[L] x' := by omega
  have h1 : (2 : ℤ) ^ (∑ i ∈ range L, v (f^[i] x) + 1) ∣ ((x : ℤ) - x') * 3 ^ L := by
    rw [mul_comm ((x : ℤ) - x'), hc, pow_succ]
    exact mul_dvd_mul_left _ hev
  have hcop : IsCoprime ((2 : ℤ) ^ (∑ i ∈ range L, v (f^[i] x) + 1)) ((3 : ℤ) ^ L) :=
    IsCoprime.pow ⟨-1, 1, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_right h1

end Map

/-- A set of naturals in `[a, a + N)` whose pairwise differences are divisible by `M` has at
most `(N - 1) / M + 1` elements. -/
theorem card_le_of_dvd {S : Finset ℕ} {a N M : ℕ}
    (hS : ∀ x ∈ S, a ≤ x ∧ x < a + N) (hd : ∀ x ∈ S, ∀ y ∈ S, (M : ℤ) ∣ (x : ℤ) - y) :
    S.card ≤ (N - 1) / M + 1 := by
  rcases S.eq_empty_or_nonempty with h | hne
  · simp [h]
  have hs0 : S.min' hne ∈ S := min'_mem S hne
  have hmin : ∀ x ∈ S, S.min' hne ≤ x := fun x hx => min'_le S x hx
  have key : ∀ x ∈ S, M ∣ x - S.min' hne := by
    intro x hx
    have h := hd x hx _ hs0
    rw [← Nat.cast_sub (hmin x hx)] at h
    exact_mod_cast h
  calc S.card ≤ (range ((N - 1) / M + 1)).card := by
        apply card_le_card_of_injOn (fun x => (x - S.min' hne) / M)
        · intro x hx
          have hx := mem_coe.mp hx
          simp only [coe_range, Set.mem_Iio]
          have h1 := hS x hx
          have h2 := hS _ hs0
          have h3 : x - S.min' hne ≤ N - 1 := by omega
          have := Nat.div_le_div_right (c := M) h3
          omega
        · intro x hx y hy hxy
          have hx := mem_coe.mp hx
          have hy := mem_coe.mp hy
          simp only at hxy
          have hx' := Nat.div_mul_cancel (key x hx)
          have hy' := Nat.div_mul_cancel (key y hy)
          have := hmin x hx
          have := hmin y hy
          have : x - S.min' hne = y - S.min' hne := by rw [← hx', ← hy', hxy]
          omega
    _ = (N - 1) / M + 1 := card_range _

section Counting

variable {f v : ℕ → ℕ} {k : ℕ}

/-- The one-sided log gap through `L` at shell `k`: the hypothesis `hgap` of
`ShellMechanicalPrefix.E_eq_ceil`. -/
def Gap (k L : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
    (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3

/-- Staying in the shell for `L` steps forces `3^L < 2^(A+1)`, `A = ∑_{i<L} v(f^i x)`. -/
theorem three_pow_lt (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {x L : ℕ} (hx : x % 2 = 1) (hsh : ∀ j ≤ L, 2 ^ k ≤ f^[j] x ∧ f^[j] x < 2 ^ (k + 1)) :
    3 ^ L < 2 ^ (∑ i ∈ range L, v (f^[i] x) + 1) := by
  have key : ∀ j, 3 ^ j * x ≤ 2 ^ (∑ i ∈ range j, v (f^[i] x)) * f^[j] x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := iter_step hf hx j
      have e1 : 3 ^ (j + 1) * x = 3 * (3 ^ j * x) := by ring
      have e2 : 2 ^ (∑ i ∈ range (j + 1), v (f^[i] x)) * f^[j + 1] x =
          2 ^ (∑ i ∈ range j, v (f^[i] x)) * (2 ^ v (f^[j] x) * f^[j + 1] x) := by
        rw [sum_range_succ, pow_add]; ring
      rw [e1, e2, h1]
      calc 3 * (3 ^ j * x) ≤ 3 * (2 ^ (∑ i ∈ range j, v (f^[i] x)) * f^[j] x) :=
            Nat.mul_le_mul_left 3 ih
        _ = 2 ^ (∑ i ∈ range j, v (f^[i] x)) * (3 * f^[j] x) := by ring
        _ ≤ 2 ^ (∑ i ∈ range j, v (f^[i] x)) * (3 * f^[j] x) +
            2 ^ (∑ i ∈ range j, v (f^[i] x)) := Nat.le_add_right _ _
        _ = 2 ^ (∑ i ∈ range j, v (f^[i] x)) * (3 * f^[j] x + 1) := by ring
  have h0 : 2 ^ k ≤ x := (hsh 0 (Nat.zero_le _)).1
  have hL := (hsh L le_rfl).2
  have h2 : 3 ^ L * 2 ^ k < 2 ^ (∑ i ∈ range L, v (f^[i] x) + 1) * 2 ^ k := by
    calc 3 ^ L * 2 ^ k ≤ 3 ^ L * x := Nat.mul_le_mul_left _ h0
      _ ≤ 2 ^ (∑ i ∈ range L, v (f^[i] x)) * f^[L] x := key L
      _ < 2 ^ (∑ i ∈ range L, v (f^[i] x)) * 2 ^ (k + 1) :=
          Nat.mul_lt_mul_of_pos_left hL (by positivity)
      _ = 2 ^ (∑ i ∈ range L, v (f^[i] x) + 1) * 2 ^ k := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

/-- `θ ∈ [0, 1)` for a start that stays in the shell, under the gap. -/
theorem theta_mem (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {x L : ℕ} (hx : x % 2 = 1) (hsh : ∀ j ≤ L, 2 ^ k ≤ f^[j] x ∧ f^[j] x < 2 ^ (k + 1))
    (hgap : Gap k L) :
    0 ≤ ShellMechanicalPrefix.theta (fun i => v (f^[i] x)) L ∧
      ShellMechanicalPrefix.theta (fun i => v (f^[i] x)) L < 1 := by
  have hS0 : ShellMechanicalPrefix.S (fun i => v (f^[i] x)) 0 = 0 := by
    simp [ShellMechanicalPrefix.S_def]
  have h0 : ShellMechanicalPrefix.S (fun i => v (f^[i] x)) 0 ≤
      ShellMechanicalPrefix.theta (fun i => v (f^[i] x)) L :=
    le_sup' (ShellMechanicalPrefix.S (fun i => v (f^[i] x))) (mem_range.mpr (by omega))
  have h1 : (range (L + 1)).inf' nonempty_range_add_one
      (ShellMechanicalPrefix.S (fun i => v (f^[i] x))) ≤
      ShellMechanicalPrefix.S (fun i => v (f^[i] x)) 0 :=
    inf'_le _ (mem_range.mpr (by omega))
  have h2 := ShellMechanicalPrefix.sup_sub_inf_lt_one (x := fun i => f^[i] x)
    (a := fun i => v (f^[i] x)) (fun j hj => (hsh j hj).1) (fun j hj => (hsh j hj).2)
    (fun i _ => iter_step hf hx i) hgap
  constructor <;> linarith

/-- The mechanical form of the exponent sums (`ShellMechanicalPrefix.E_eq_ceil`). -/
theorem E_mech (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {x L : ℕ} (hx : x % 2 = 1) (hsh : ∀ j ≤ L, 2 ^ k ≤ f^[j] x ∧ f^[j] x < 2 ^ (k + 1))
    (hgap : Gap k L) {j : ℕ} (hj : j ≤ L) :
    ((∑ i ∈ range j, v (f^[i] x) : ℕ) : ℤ) =
      ⌈(j : ℝ) * (Real.log 3 / Real.log 2) - ShellMechanicalPrefix.theta (fun i => v (f^[i] x)) L⌉ :=
  ShellMechanicalPrefix.E_eq_ceil (x := fun i => f^[i] x) (a := fun i => v (f^[i] x))
    (fun j hj => (hsh j hj).1) (fun j hj => (hsh j hj).2) (fun i _ => iter_step hf hx i) hgap hj

/-- Each exponent sum is `⌈j log₂ 3⌉` or one less. -/
theorem E_bounds (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {x L : ℕ} (hx : x % 2 = 1) (hsh : ∀ j ≤ L, 2 ^ k ≤ f^[j] x ∧ f^[j] x < 2 ^ (k + 1))
    (hgap : Gap k L) {j : ℕ} (hj : j ≤ L) :
    ⌈(j : ℝ) * (Real.log 3 / Real.log 2)⌉ - 1 ≤ ((∑ i ∈ range j, v (f^[i] x) : ℕ) : ℤ) ∧
      ((∑ i ∈ range j, v (f^[i] x) : ℕ) : ℤ) ≤ ⌈(j : ℝ) * (Real.log 3 / Real.log 2)⌉ := by
  rw [E_mech hf hx hsh hgap hj]
  obtain ⟨h0, h1⟩ := theta_mem hf hx hsh hgap
  constructor
  · rw [← Int.ceil_sub_one]
    exact Int.ceil_mono (by linarith)
  · exact Int.ceil_mono (by linarith)

/-- Two starts with `θ x ≤ θ y` and equal `D = ∑_{j<L} E_{j+1}` have equal exponent sums. -/
theorem E_eq_of_D_eq (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {x y L : ℕ} (hx : x % 2 = 1) (hshx : ∀ j ≤ L, 2 ^ k ≤ f^[j] x ∧ f^[j] x < 2 ^ (k + 1))
    (hy : y % 2 = 1) (hshy : ∀ j ≤ L, 2 ^ k ≤ f^[j] y ∧ f^[j] y < 2 ^ (k + 1))
    (hgap : Gap k L)
    (hθ : ShellMechanicalPrefix.theta (fun i => v (f^[i] x)) L ≤
      ShellMechanicalPrefix.theta (fun i => v (f^[i] y)) L)
    (hD : ∑ j ∈ range L, ((∑ i ∈ range (j + 1), v (f^[i] x) : ℕ) : ℤ) =
      ∑ j ∈ range L, ((∑ i ∈ range (j + 1), v (f^[i] y) : ℕ) : ℤ)) :
    ∀ j ≤ L, ∑ i ∈ range j, v (f^[i] x) = ∑ i ∈ range j, v (f^[i] y) := by
  have hle : ∀ j ≤ L, ((∑ i ∈ range j, v (f^[i] y) : ℕ) : ℤ) ≤
      ((∑ i ∈ range j, v (f^[i] x) : ℕ) : ℤ) := by
    intro j hj
    rw [E_mech hf hx hshx hgap hj, E_mech hf hy hshy hgap hj]
    exact Int.ceil_mono (by linarith)
  have hall := (sum_eq_sum_iff_of_le (s := range L)
    (fun j hj => hle (j + 1) (by have := mem_range.mp hj; omega))).mp hD.symm
  intro j hj
  rcases j with _ | j
  · simp
  · have := hall j (mem_range.mpr (by omega))
    exact_mod_cast this.symm

/-- **Counting bound.** Under the one-sided gap through `m - 1`, the odd points of shell `k`
whose first `m` iterates stay in the shell number at most `m (1 + 2^k / 3^(m-1))`. -/
theorem starts_card_le (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    {m : ℕ} (hm : 1 ≤ m) (hgap : Gap k (m - 1)) :
    ((ShellOccupancyDecomposition.starts f k m).card : ℝ) ≤ m * (1 + 2 ^ k / 3 ^ (m - 1)) := by
  obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hgap ⊢
  have hmem : ∀ x ∈ ShellOccupancyDecomposition.starts f k (L + 1), x % 2 = 1 ∧
      ∀ j ≤ L, 2 ^ k ≤ f^[j] x ∧ f^[j] x < 2 ^ (k + 1) := by
    intro x hx
    simp only [ShellOccupancyDecomposition.starts, mem_filter] at hx
    exact ⟨hx.2.1, fun j hj => hx.2.2 j (by omega)⟩
  -- the sum of the exponent sums, and its range
  let D : ℕ → ℤ := fun x => ∑ j ∈ range L, ((∑ i ∈ range (j + 1), v (f^[i] x) : ℕ) : ℤ)
  let D0 : ℤ := ∑ j ∈ range L, ⌈((j + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)⌉
  have hmaps : ∀ x ∈ ShellOccupancyDecomposition.starts f k (L + 1), D x ∈ Icc (D0 - L) D0 := by
    intro x hx
    obtain ⟨hodd, hsh⟩ := hmem x hx
    have hb : ∀ j ∈ range L, ⌈((j + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)⌉ - 1 ≤
          ((∑ i ∈ range (j + 1), v (f^[i] x) : ℕ) : ℤ) ∧
        ((∑ i ∈ range (j + 1), v (f^[i] x) : ℕ) : ℤ) ≤
          ⌈((j + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)⌉ :=
      fun j hj => E_bounds hf hodd hsh hgap (by have := mem_range.mp hj; omega)
    have hlo := sum_le_sum (fun j hj => (hb j hj).1)
    have hhi := sum_le_sum (fun j hj => (hb j hj).2)
    rw [sum_sub_distrib, sum_const, card_range] at hlo
    simp only [nsmul_eq_mul, mul_one] at hlo
    exact mem_Icc.mpr ⟨hlo, hhi⟩
  -- each fibre of `D` is one residue class modulo `2^(A+1) > 3^L`
  have hfib : ∀ b ∈ Icc (D0 - L) D0,
      ((ShellOccupancyDecomposition.starts f k (L + 1)).filter (fun x => D x = b)).card ≤
        (2 ^ k - 1) / 3 ^ L + 1 := by
    intro b _
    rcases ((ShellOccupancyDecomposition.starts f k (L + 1)).filter
      (fun x => D x = b)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he, card_empty]; exact Nat.zero_le _
    have hx0' := mem_filter.mp hx0
    obtain ⟨hodd0, hsh0⟩ := hmem x0 hx0'.1
    -- equal `D` gives equal exponent sums
    have hsame : ∀ x ∈ ShellOccupancyDecomposition.starts f k (L + 1),
        ∀ y ∈ ShellOccupancyDecomposition.starts f k (L + 1), D x = D y →
        ∀ j ≤ L, ∑ i ∈ range j, v (f^[i] x) = ∑ i ∈ range j, v (f^[i] y) := by
      intro x hx y hy hxy
      obtain ⟨hox, hsx⟩ := hmem x hx
      obtain ⟨hoy, hsy⟩ := hmem y hy
      rcases le_total (ShellMechanicalPrefix.theta (fun i => v (f^[i] x)) L)
          (ShellMechanicalPrefix.theta (fun i => v (f^[i] y)) L) with h | h
      · exact E_eq_of_D_eq hf hox hsx hoy hsy hgap h hxy
      · intro j hj
        exact (E_eq_of_D_eq hf hoy hsy hox hsx hgap h hxy.symm j hj).symm
    have hword : ∀ x ∈ ShellOccupancyDecomposition.starts f k (L + 1),
        ∀ y ∈ ShellOccupancyDecomposition.starts f k (L + 1), D x = D y →
        ∀ j < L, v (f^[j] x) = v (f^[j] y) := by
      intro x hx y hy hxy j hj
      have h1 := hsame x hx y hy hxy (j + 1) (by omega)
      have h2 := hsame x hx y hy hxy j (by omega)
      rw [sum_range_succ, sum_range_succ, h2] at h1
      omega
    set A := ∑ i ∈ range L, v (f^[i] x0) with hA
    have hM : 3 ^ L ≤ 2 ^ (A + 1) := (three_pow_lt hf hodd0 hsh0).le
    calc ((ShellOccupancyDecomposition.starts f k (L + 1)).filter (fun x => D x = b)).card
        ≤ (2 ^ k - 1) / 2 ^ (A + 1) + 1 := by
          apply card_le_of_dvd (a := 2 ^ k) (N := 2 ^ k)
          · intro x hx
            have hx' := mem_filter.mp hx
            have := (hmem x hx'.1).2 0 (Nat.zero_le _)
            simp only [Function.iterate_zero, id] at this
            rw [pow_succ] at this
            omega
          · intro x hx y hy
            have hx' := mem_filter.mp hx
            have hy' := mem_filter.mp hy
            have hxy : D x = D y := hx'.2.trans hy'.2.symm
            have hAx : ∑ i ∈ range L, v (f^[i] x) = A :=
              hsame x hx'.1 x0 hx0'.1 (hx'.2.trans hx0'.2.symm) L le_rfl
            have hd := pow_dvd_of_word hf (hmem x hx'.1).1 (hmem y hy'.1).1
              (hword x hx'.1 y hy'.1 hxy)
            rw [hAx] at hd
            exact_mod_cast hd
      _ ≤ (2 ^ k - 1) / 3 ^ L + 1 := by
          have := Nat.div_le_div_left (a := 2 ^ k - 1) hM (by positivity)
          omega
  have hcard := card_le_mul_card_image_of_maps_to hmaps _ hfib
  have hIcc : (Icc (D0 - L) D0).card = L + 1 := by
    rw [Int.card_Icc]; omega
  rw [hIcc] at hcard
  have hdiv : (((2 ^ k - 1) / 3 ^ L : ℕ) : ℝ) ≤ 2 ^ k / 3 ^ L := by
    calc (((2 ^ k - 1) / 3 ^ L : ℕ) : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) / ((3 ^ L : ℕ) : ℝ) :=
          Nat.cast_div_le
      _ ≤ 2 ^ k / 3 ^ L := by
          push_cast
          gcongr
          exact_mod_cast Nat.sub_le _ _
  calc ((ShellOccupancyDecomposition.starts f k (L + 1)).card : ℝ)
      ≤ ((((2 ^ k - 1) / 3 ^ L + 1) * (L + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((((2 ^ k - 1) / 3 ^ L : ℕ) : ℝ) + 1) * ((L + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (2 ^ k / 3 ^ L + 1) * ((L + 1 : ℕ) : ℝ) := by gcongr
    _ = ((L + 1 : ℕ) : ℝ) * (1 + 2 ^ k / 3 ^ L) := by ring

end Counting

section Occupancy

variable {f v : ℕ → ℕ} {x0 k T : ℕ}

/-- **Occupancy bound without the counting hypothesis.** For an odd, injective orbit prefix of the
map `f`, with entries `E(k) ≤ E`, run cap `R` and the one-sided gap through `R - 1`:
`occ ≤ ∑_{m=1}^{R} min(E, m (1 + 2^k / 3^(m-1)))`. -/
theorem occ_le_of_gap (hf : ∀ x, x % 2 = 1 → 2 ^ v x * f x = 3 * x + 1 ∧ f x % 2 = 1)
    (E R : ℕ) (hodd : ∀ t < T, f^[t] x0 % 2 = 1)
    (hinj : ∀ s < T, ∀ t < T, f^[s] x0 = f^[t] x0 → s = t)
    (hE : (ShellOccupancyDecomposition.entries f x0 k T).card ≤ E)
    (hR : ∀ t < T, ¬ ShellOccupancyDecomposition.RunGe f k (f^[t] x0) (R + 1))
    (hgap : Gap k (R - 1)) :
    (ShellRunStructure.occ (fun t => f^[t] x0) k T : ℚ) ≤
      ∑ m ∈ Icc 1 R, min (E : ℚ) (m * (1 + 2 ^ k / 3 ^ (m - 1))) := by
  apply ShellOccupancyDecomposition.occ_le_sum_min E R hodd hinj hE hR
  intro m hm
  obtain ⟨hm1, hmR⟩ := mem_Icc.mp hm
  have hg : Gap k (m - 1) := fun t ht1 ht hp => hgap t ht1 (by omega) hp
  have h := starts_card_le (v := v) hf hm1 hg
  have : (((ShellOccupancyDecomposition.starts f k m).card : ℚ) : ℝ) ≤
      (((m * (1 + 2 ^ k / 3 ^ (m - 1)) : ℚ)) : ℝ) := by push_cast; exact h
  exact_mod_cast this

end Occupancy

section Syracuse

/-- The Syracuse odd map `x ↦ (3x+1) / 2^{v₂(3x+1)}` and its valuation satisfy the step hypothesis
`hf` of this file. -/
theorem syracuse_step (x : ℕ) :
    2 ^ (3 * x + 1).factorization 2 * ((3 * x + 1) / 2 ^ (3 * x + 1).factorization 2) =
        3 * x + 1 ∧
      ((3 * x + 1) / 2 ^ (3 * x + 1).factorization 2) % 2 = 1 := by
  refine ⟨Nat.ordProj_mul_ordCompl_eq_self (3 * x + 1) 2, ?_⟩
  have h := Nat.coprime_ordCompl Nat.prime_two (by omega : 3 * x + 1 ≠ 0)
  exact Nat.odd_iff.mp (Nat.coprime_two_left.mp h)

/-- `starts_card_le` for the Syracuse odd map. -/
theorem syracuse_starts_card_le {k m : ℕ} (hm : 1 ≤ m) (hgap : Gap k (m - 1)) :
    ((ShellOccupancyDecomposition.starts
        (fun x => (3 * x + 1) / 2 ^ (3 * x + 1).factorization 2) k m).card : ℝ) ≤
      m * (1 + 2 ^ k / 3 ^ (m - 1)) :=
  starts_card_le (v := fun x => (3 * x + 1).factorization 2) (fun x _ => syracuse_step x) hm hgap

end Syracuse

#print axioms iter_odd
#print axioms two_word_cast
#print axioms pow_dvd_of_word
#print axioms card_le_of_dvd
#print axioms three_pow_lt
#print axioms theta_mem
#print axioms E_bounds
#print axioms E_eq_of_D_eq
#print axioms starts_card_le
#print axioms occ_le_of_gap
#print axioms syracuse_step
#print axioms syracuse_starts_card_le

end ShellCountingBound
