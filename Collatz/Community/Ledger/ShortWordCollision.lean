import Mathlib
import Collatz.Community.Ledger.OddHeavyTail

/-!
# Short-word collision bound for odd-heavy rows (assignment D of n-a9bd8a5d1a)

`T = shortcutStep`, any block length `ℓ > 0`. Rows whose `d` blocks have at least 61% odd
departures in total put at least `1/40` of their blocks on residues mod `2^ℓ` with at least 60%
odd departures. Those residues number at most `(3125/108)^(ℓ/5)`. Cauchy-Schwarz then bounds the
number of such rows by the collision sum of the block starts.
-/

namespace CollatzConjecture.ShortWordCollision

open Finset CollatzConjecture.SignedPrefixGate

/-- The first `ℓ` letters depend only on the residue mod `2^ℓ`. -/
theorem oddCount_add_mul : ∀ (ℓ x s : ℕ), oddCount ℓ (x + 2 ^ ℓ * s) = oddCount ℓ x
  | 0, x, s => by simp [oddCount]
  | ℓ + 1, x, s => by
    have e : x + 2 ^ (ℓ + 1) * s = x + 2 * (2 ^ ℓ * s) := by ring
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have h0 := AffineOddCount.ev ℓ x 0 0 hx
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      rw [AffineOddCount.ev ℓ x (2 ^ ℓ) s hx, h0, oddCount_add_mul ℓ]
    · have h0 := AffineOddCount.od ℓ x 0 0 hx
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      rw [AffineOddCount.od ℓ x (2 ^ ℓ) s hx, h0,
        show 3 * 2 ^ ℓ * s = 2 ^ ℓ * (3 * s) by ring, oddCount_add_mul ℓ]

theorem oddCount_mod (ℓ x : ℕ) : oddCount ℓ (x % 2 ^ ℓ) = oddCount ℓ x := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ ℓ)]
  exact (oddCount_add_mul ℓ _ _).symm

/-- Residues mod `2^ℓ` with at least 60% odd letters. -/
def heavy (ℓ : ℕ) : Finset ℕ := (range (2 ^ ℓ)).filter (fun b => 3 * ℓ ≤ 5 * oddCount ℓ b)

/-- `|heavy ℓ|^5 · 108^ℓ ≤ 3125^ℓ` for every `ℓ`: at most `(3125/108)^(ℓ/5)` heavy residues. -/
theorem heavy_card (ℓ : ℕ) : 108 ^ ℓ * (heavy ℓ).card ^ 5 ≤ 3125 ^ ℓ := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ^ 5 = 108 :=
    ⟨(108 : ℝ) ^ ((1 : ℝ) / 5), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  -- weight of a residue: 3^odd * 2^even
  have total : ∑ b ∈ range (2 ^ ℓ), (3 : ℝ) ^ oddCount ℓ b * 2 ^ (ℓ - oddCount ℓ b) = 5 ^ ℓ := by
    have hm : ∀ b ∈ range (2 ^ ℓ), oddCount ℓ b ∈ range (ℓ + 1) := fun b _ =>
      mem_range.mpr (Nat.lt_succ_of_le (oddCount_le ℓ b))
    rw [← sum_fiberwise_of_maps_to hm]
    have fib : ∀ a ∈ range (ℓ + 1),
        ∑ b ∈ (range (2 ^ ℓ)).filter (fun b => oddCount ℓ b = a),
          (3 : ℝ) ^ oddCount ℓ b * 2 ^ (ℓ - oddCount ℓ b) =
        3 ^ a * 2 ^ (ℓ - a) * (ℓ.choose a : ℝ) := by
      intro a _
      have h := AffineOddCount.exact_count_window ℓ 0 1 0 a rfl
      simp only [Nat.zero_add, Nat.one_mul, ← range_eq_Ico] at h
      rw [sum_congr rfl (g := fun _ => (3 : ℝ) ^ a * 2 ^ (ℓ - a))
        (fun b hb => by rw [(mem_filter.mp hb).2]), sum_const, h, nsmul_eq_mul]
      ring
    rw [sum_congr rfl fib, ← add_pow]
    norm_num
  have low : ∀ b ∈ heavy ℓ, c ^ ℓ ≤ (3 : ℝ) ^ oddCount ℓ b * 2 ^ (ℓ - oddCount ℓ b) := by
    intro b hb
    have h1 := (mem_filter.mp hb).2
    have h2 := oddCount_le ℓ b
    generalize oddCount ℓ b = a at h1 h2 ⊢
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    obtain ⟨e, he⟩ : ∃ e, 5 * a = 3 * ℓ + e := ⟨5 * a - 3 * ℓ, by omega⟩
    have h5 : 2 * ℓ = 5 * (ℓ - a) + e := by omega
    have p : (2 : ℝ) ^ e ≤ 3 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
    calc (c ^ ℓ) ^ 5 = 108 ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul, hc]
      _ = 3 ^ (3 * ℓ) * 2 ^ (2 * ℓ) := by
          rw [pow_mul, pow_mul, ← mul_pow]; norm_num
      _ = 3 ^ (3 * ℓ) * 2 ^ (5 * (ℓ - a)) * 2 ^ e := by rw [h5, pow_add]; ring
      _ ≤ 3 ^ (3 * ℓ) * 2 ^ (5 * (ℓ - a)) * 3 ^ e := by gcongr
      _ = 3 ^ (5 * a) * 2 ^ (5 * (ℓ - a)) := by rw [he, pow_add]; ring
      _ = (3 ^ a * 2 ^ (ℓ - a)) ^ 5 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm (ℓ - a)]
  have main : ((heavy ℓ).card : ℝ) * c ^ ℓ ≤ 5 ^ ℓ := by
    rw [← nsmul_eq_mul, ← sum_const, ← total]
    refine (sum_le_sum low).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have p5 := pow_le_pow_left₀ (by positivity) main 5
  have : (108 : ℝ) ^ ℓ * ((heavy ℓ).card : ℝ) ^ 5 ≤ 3125 ^ ℓ := by
    calc (108 : ℝ) ^ ℓ * ((heavy ℓ).card : ℝ) ^ 5 = (((heavy ℓ).card : ℝ) * c ^ ℓ) ^ 5 := by
          rw [mul_pow, ← pow_mul, mul_comm ℓ 5, pow_mul, hc]; ring
      _ ≤ (5 ^ ℓ) ^ 5 := p5
      _ = 3125 ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact_mod_cast this

/-- If `d` numbers `a j ≤ ℓ` sum to at least `0.61 d ℓ`, at least `d/40` are `≥ 0.6 ℓ`. -/
theorem heavy_blocks {ℓ d : ℕ} (hℓ : 0 < ℓ) (a : ℕ → ℕ) (ha : ∀ j, a j ≤ ℓ)
    (h : 61 * (d * ℓ) ≤ 100 * ∑ j ∈ range d, a j) :
    d ≤ 40 * ((range d).filter (fun j => 3 * ℓ ≤ 5 * a j)).card := by
  have b : ∑ j ∈ range d, 5 * a j ≤
      ∑ j ∈ range d, (3 * ℓ + if 3 * ℓ ≤ 5 * a j then 2 * ℓ else 0) := by
    refine sum_le_sum fun j _ => ?_
    have := ha j
    split_ifs <;> omega
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_filter, sum_const,
    smul_eq_mul] at b
  generalize ((range d).filter (fun j => 3 * ℓ ≤ 5 * a j)).card = H at b ⊢
  refine Nat.le_of_mul_le_mul_right (c := ℓ) ?_ hℓ
  nlinarith

/-- **Collision bound.** `P` is any finite set of (row, block) pairs containing all `d` blocks
of every row in `V`; `y i j` is the start of block `j` of row `i`. If each row of `V` has at
least 61% odd departures over its `d` blocks, then
`(|V| d)^2 ≤ 1600 · |heavy ℓ| · ∑_b N(b)^2`, with `N(b)` the number of pairs in `P` whose start
is `b mod 2^ℓ`. -/
theorem collision {ι : Type*} [DecidableEq ι] {ℓ d : ℕ} (hℓ : 0 < ℓ) (V : Finset ι)
    (P : Finset (ι × ℕ)) (y : ι → ℕ → ℕ) (hP : V ×ˢ range d ⊆ P)
    (hV : ∀ i ∈ V, 61 * (d * ℓ) ≤ 100 * ∑ j ∈ range d, oddCount ℓ (y i j)) :
    (V.card * d) ^ 2 ≤ 1600 * ((heavy ℓ).card *
      ∑ b ∈ range (2 ^ ℓ), (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card ^ 2) := by
  have s1 : V.card * d ≤
      40 * (P.filter (fun p => 3 * ℓ ≤ 5 * oddCount ℓ (y p.1 p.2))).card := by
    calc V.card * d = ∑ _i ∈ V, d := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ V, 40 * ((range d).filter (fun j => 3 * ℓ ≤ 5 * oddCount ℓ (y i j))).card :=
          sum_le_sum fun i hi => heavy_blocks hℓ _ (fun j => oddCount_le ℓ _) (hV i hi)
      _ = 40 * ((V ×ˢ range d).filter (fun p => 3 * ℓ ≤ 5 * oddCount ℓ (y p.1 p.2))).card := by
          rw [← mul_sum]; congr 1
          rw [card_filter, sum_product]
          exact sum_congr rfl fun i _ => by rw [card_filter]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hP))
  have s2 : (P.filter (fun p => 3 * ℓ ≤ 5 * oddCount ℓ (y p.1 p.2))).card ≤
      ∑ b ∈ heavy ℓ, (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card := by
    have hm : ∀ p ∈ P.filter (fun p => 3 * ℓ ≤ 5 * oddCount ℓ (y p.1 p.2)),
        y p.1 p.2 % 2 ^ ℓ ∈ heavy ℓ := by
      intro p hp
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      rw [oddCount_mod]; exact (mem_filter.mp hp).2
    rw [card_eq_sum_card_fiberwise hm]
    exact sum_le_sum fun b _ => card_le_card (filter_subset_filter _ (filter_subset _ _))
  have cs := sq_sum_le_card_mul_sum_sq (s := heavy ℓ)
    (f := fun b => (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card)
  have s3 : ∑ b ∈ heavy ℓ, (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card ^ 2 ≤
      ∑ b ∈ range (2 ^ ℓ), (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card ^ 2 :=
    sum_le_sum_of_subset (filter_subset _ _)
  calc (V.card * d) ^ 2
      ≤ (40 * ∑ b ∈ heavy ℓ, (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card) ^ 2 :=
        Nat.pow_le_pow_left (s1.trans (Nat.mul_le_mul_left _ s2)) 2
    _ = 1600 * (∑ b ∈ heavy ℓ, (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (cs.trans (Nat.mul_le_mul_left _ s3))

end CollatzConjecture.ShortWordCollision
