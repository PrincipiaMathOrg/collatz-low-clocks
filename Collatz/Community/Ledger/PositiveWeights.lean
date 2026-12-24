import Mathlib

/-! # Positive weights: denominators of any-order products of two blocks (Plasma AI)

Formalizes the proposition "Positive weights" (`prop_cycles_positive_weights`) of Plasma AI's
paper "Limit laws, the backward tree and orbit constraints for the Collatz map"
(github.com/plasma-ai/collatz, `paper/parts/p05_non_reaching_orbits/cycles.tex`, 2026; flagged for
us by @erichou's coordinator). The two-run case `a^m b^n` is Vaidman Prop. 5.2 / Pusalkar 18.1(2);
the proposition allows the blocks in any order.

Words are `List Bool` (`true` = an odd step). For a word `w` of length `l` with `k` ones:
* `D w = 2^l - 3^k`, `N w = ∑_j 2^{i_j} 3^{k-j}` over the positions `i_1 < … < i_k` of the ones
  (`N` is defined by the recursion `N (c :: w) = [c] 3^{ones w} + 2 N w`; `N_eq_sum` is the closed
  form), `q w = |D w| / gcd(N w, D w)` (the reduced denominator of the rational return `N/D`);
* `W a b = D a N b - N a D b`;
* for a block sequence `s` (`true` = block `a`, `false` = block `b`), `cat a b s` is the
  concatenation and `Xa`, `Xb` are Plasma's weight sums `Ξ_a = ∑_{B_j = a} μ_j`,
  `μ_j = 2^{|B_1⋯B_{j-1}|} 3^{|B_{j+1}⋯B_r|_1}` (defined by the same recursion).

Results (both blocks used, `W a b = ±2^i 3^j`):
* `decomp`: `(D, N)(cat a b s) = Ξ_a (D, N)(a) + Ξ_b (D, N)(b)`;
* `weights_dvd` (i): `g ∣ Ξ_a` and `g ∣ Ξ_b`, `g = gcd(N w, D w)`;
* `positive_weights` (ii): if `D a D b > 0` then
  `q w = |D a| (Ξ_a / g) + |D b| (Ξ_b / g) ≥ max 5 (|D a| + |D b| + 1)` and `q w` is prime to 6;
* `w0_q`: the irreducible in-range word `010101011010101101011` (blocks `01`, `01011` in the order
  `aababb`, n-e01cf08741) has `q = 1565711`.
Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.PositiveWeights

/-- `1` for an odd step, `0` for an even step. -/
def bn : Bool → ℕ
  | true => 1
  | false => 0

/-- Number of ones. -/
def ones : List Bool → ℕ
  | [] => 0
  | c :: w => bn c + ones w

/-- `D w = 2^{|w|} - 3^{ones w}`. -/
def D (w : List Bool) : ℤ := 2 ^ w.length - 3 ^ ones w

/-- `N w = ∑_j 2^{i_j} 3^{k-j}` (see `N_eq_sum`). -/
def N : List Bool → ℤ
  | [] => 0
  | c :: w => (bn c : ℤ) * 3 ^ ones w + 2 * N w

/-- The determinant `W a b = D a N b - N a D b`. -/
def W (a b : List Bool) : ℤ := D a * N b - N a * D b

/-- The block chosen by a letter. -/
def blk (a b : List Bool) : Bool → List Bool
  | true => a
  | false => b

/-- Concatenation of the blocks named by `s`. -/
def cat (a b : List Bool) : List Bool → List Bool
  | [] => []
  | x :: s => blk a b x ++ cat a b s

/-- `Ξ_a`: the sum of the weights of the copies of `a`. -/
def Xa (a b : List Bool) : List Bool → ℤ
  | [] => 0
  | x :: s => (bn x : ℤ) * 3 ^ ones (cat a b s) + 2 ^ (blk a b x).length * Xa a b s

/-- `Ξ_b`: the sum of the weights of the copies of `b`. -/
def Xb (a b : List Bool) : List Bool → ℤ
  | [] => 0
  | x :: s => (bn (!x) : ℤ) * 3 ^ ones (cat a b s) + 2 ^ (blk a b x).length * Xb a b s

/-- `gcd(N w, D w)`. -/
def gw (w : List Bool) : ℕ := Int.gcd (N w) (D w)

/-- The reduced denominator `|D w| / gcd(N w, D w)`. -/
def q (w : List Bool) : ℕ := (D w).natAbs / gw w

/-! ### Basic identities -/

theorem ones_append : ∀ a b : List Bool, ones (a ++ b) = ones a + ones b
  | [], b => by simp [ones]
  | c :: a, b => by simp only [List.cons_append, ones, ones_append a b, Nat.add_assoc]

/-- The closed form of `N`. -/
theorem N_eq_sum : ∀ w : List Bool,
    N w = ∑ i ∈ Finset.range w.length, (bn (w.getD i false) : ℤ) * 2 ^ i * 3 ^ ones (w.drop (i + 1))
  | [] => by simp [N]
  | c :: w => by
    have ih := N_eq_sum w
    have e1 : ∑ i ∈ Finset.range (c :: w).length,
        (bn ((c :: w).getD i false) : ℤ) * 2 ^ i * 3 ^ ones ((c :: w).drop (i + 1)) =
        ∑ i ∈ Finset.range w.length, (bn (w.getD i false) : ℤ) * 2 ^ (i + 1) * 3 ^ ones (w.drop (i + 1)) +
          (bn c : ℤ) * 3 ^ ones w := by
      rw [List.length_cons, Finset.sum_range_succ']
      simp
    rw [e1]
    simp only [N]
    rw [ih, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem D_append (a b : List Bool) : D (a ++ b) = 3 ^ ones b * D a + 2 ^ a.length * D b := by
  unfold D
  rw [List.length_append, ones_append, pow_add, pow_add]
  ring

/-- Plasma's concatenation lemma for `N`. -/
theorem N_append : ∀ a b : List Bool, N (a ++ b) = 3 ^ ones b * N a + 2 ^ a.length * N b
  | [], b => by simp [N]
  | c :: a, b => by
    simp only [List.cons_append, N, N_append a b, ones_append, List.length_cons, pow_add, pow_succ]
    ring

/-- `(D, N)(cat a b s) = Ξ_a (D, N)(a) + Ξ_b (D, N)(b)`. -/
theorem decomp (a b : List Bool) : ∀ s : List Bool,
    D (cat a b s) = Xa a b s * D a + Xb a b s * D b ∧
    N (cat a b s) = Xa a b s * N a + Xb a b s * N b
  | [] => by simp [cat, Xa, Xb, D, N, ones]
  | x :: s => by
    obtain ⟨h1, h2⟩ := decomp a b s
    cases x
    · simp only [cat, blk, Xa, Xb, bn, Bool.not_false, D_append, N_append, h1, h2]
      constructor <;> push_cast <;> ring
    · simp only [cat, blk, Xa, Xb, bn, Bool.not_true, D_append, N_append, h1, h2]
      constructor <;> push_cast <;> ring

theorem det_b (a b s : List Bool) :
    D a * N (cat a b s) - N a * D (cat a b s) = W a b * Xb a b s := by
  obtain ⟨h1, h2⟩ := decomp a b s
  rw [h1, h2]
  unfold W
  ring

theorem det_a (a b s : List Bool) :
    D b * N (cat a b s) - N b * D (cat a b s) = -(W a b * Xa a b s) := by
  obtain ⟨h1, h2⟩ := decomp a b s
  rw [h1, h2]
  unfold W
  ring

/-! ### Signs and sizes -/

theorem Xa_nonneg (a b : List Bool) : ∀ s, 0 ≤ Xa a b s
  | [] => by simp [Xa]
  | x :: s => by
    simp only [Xa]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (mul_nonneg (by positivity) (Xa_nonneg a b s))

theorem Xb_nonneg (a b : List Bool) : ∀ s, 0 ≤ Xb a b s
  | [] => by simp [Xb]
  | x :: s => by
    simp only [Xb]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (mul_nonneg (by positivity) (Xb_nonneg a b s))

theorem Xa_pos (a b : List Bool) : ∀ s, true ∈ s → 0 < Xa a b s
  | [], h => by simp at h
  | x :: s, h => by
    cases x
    · have hs : true ∈ s := by simpa using h
      simp only [Xa, bn, Nat.cast_zero, zero_mul, zero_add]
      exact mul_pos (by positivity) (Xa_pos a b s hs)
    · simp only [Xa, bn, Nat.cast_one, one_mul]
      exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) (Xa_nonneg a b s))

theorem Xb_pos (a b : List Bool) : ∀ s, false ∈ s → 0 < Xb a b s
  | [], h => by simp at h
  | x :: s, h => by
    cases x
    · simp only [Xb, Bool.not_false, bn, Nat.cast_one, one_mul]
      exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) (Xb_nonneg a b s))
    · have hs : false ∈ s := by simpa using h
      simp only [Xb, Bool.not_true, bn, Nat.cast_zero, zero_mul, zero_add]
      exact mul_pos (by positivity) (Xb_pos a b s hs)

theorem N_of_ones_zero : ∀ w : List Bool, ones w = 0 → N w = 0
  | [], _ => rfl
  | c :: w, h => by
    cases c
    · simp only [ones, bn, Nat.zero_add] at h
      simp only [N, bn, Nat.cast_zero, zero_mul, zero_add, N_of_ones_zero w h, mul_zero]
    · simp [ones, bn] at h

theorem le_cat_a (a b : List Bool) : ∀ s, true ∈ s →
    ones a ≤ ones (cat a b s) ∧ a.length ≤ (cat a b s).length
  | [], h => by simp at h
  | x :: s, h => by
    cases x
    · have hs : true ∈ s := by simpa using h
      obtain ⟨h1, h2⟩ := le_cat_a a b s hs
      simp only [cat, blk, ones_append, List.length_append]
      omega
    · simp only [cat, blk, ones_append, List.length_append]
      omega

theorem le_cat_b (a b : List Bool) : ∀ s, false ∈ s →
    ones b ≤ ones (cat a b s) ∧ b.length ≤ (cat a b s).length
  | [], h => by simp at h
  | x :: s, h => by
    cases x
    · simp only [cat, blk, ones_append, List.length_append]
      omega
    · have hs : false ∈ s := by simpa using h
      obtain ⟨h1, h2⟩ := le_cat_b a b s hs
      simp only [cat, blk, ones_append, List.length_append]
      omega

theorem D_not_two_dvd {w : List Bool} (hl : 1 ≤ w.length) : ¬ (2 : ℤ) ∣ D w := by
  unfold D
  intro h
  have h2 : (2 : ℤ) ∣ 2 ^ w.length := dvd_pow_self 2 (by omega)
  have h3 : (2 : ℤ) ∣ 3 ^ ones w := by
    have := dvd_sub h2 h
    rwa [show (2 : ℤ) ^ w.length - (2 ^ w.length - 3 ^ ones w) = 3 ^ ones w by ring] at this
  have := Prime.dvd_of_dvd_pow Int.prime_two h3
  norm_num at this

theorem D_not_three_dvd {w : List Bool} (hk : 1 ≤ ones w) : ¬ (3 : ℤ) ∣ D w := by
  unfold D
  intro h
  have h3 : (3 : ℤ) ∣ 3 ^ ones w := dvd_pow_self 3 (by omega)
  have h2 : (3 : ℤ) ∣ 2 ^ w.length := by
    have := dvd_add h h3
    rwa [show (2 : ℤ) ^ w.length - 3 ^ ones w + 3 ^ ones w = 2 ^ w.length by ring] at this
  have := Prime.dvd_of_dvd_pow Int.prime_three h2
  norm_num at this

theorem coprime_two {x : ℤ} (h : ¬ (2 : ℤ) ∣ x) : IsCoprime x 2 := by
  obtain ⟨m, hm⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
  exact ⟨1, -m, by rw [hm]; ring⟩

theorem coprime_three {x : ℤ} (h : ¬ (3 : ℤ) ∣ x) : IsCoprime x 3 := by
  by_cases h1 : x % 3 = 1
  · obtain ⟨m, hm⟩ : ∃ m, x = 3 * m + 1 := ⟨x / 3, by omega⟩
    exact ⟨1, -m, by rw [hm]; ring⟩
  · obtain ⟨m, hm⟩ : ∃ m, x = 3 * m + 2 := ⟨x / 3, by omega⟩
    exact ⟨-1, m + 1, by rw [hm]; ring⟩

theorem gw_dvd_N (w : List Bool) : (gw w : ℤ) ∣ N w := by
  unfold gw
  exact Int.gcd_dvd_left ..

theorem gw_dvd_D (w : List Bool) : (gw w : ℤ) ∣ D w := by
  unfold gw
  exact Int.gcd_dvd_right ..

/-- Consequences of `W a b ≠ 0` with both blocks used: the product has a one and is nonempty, and
both blocks are nonempty. -/
theorem shape {a b s : List Bool} (hsa : true ∈ s) (hsb : false ∈ s) (hW : W a b ≠ 0) :
    1 ≤ ones (cat a b s) ∧ 1 ≤ (cat a b s).length ∧ 1 ≤ a.length ∧ 1 ≤ b.length := by
  have ha : 1 ≤ a.length := by
    rcases a with _ | ⟨c, a⟩
    · exact absurd (by simp [W, D, N, ones]) hW
    · simp
  have hb : 1 ≤ b.length := by
    rcases b with _ | ⟨c, b⟩
    · exact absurd (by simp [W, D, N, ones]) hW
    · simp
  have hk : 1 ≤ ones a ∨ 1 ≤ ones b := by
    by_contra hc
    push_neg at hc
    have hNa := N_of_ones_zero a (by omega)
    have hNb := N_of_ones_zero b (by omega)
    exact hW (by unfold W; rw [hNa, hNb]; ring)
  obtain ⟨ka, la⟩ := le_cat_a a b s hsa
  obtain ⟨kb, lb⟩ := le_cat_b a b s hsb
  refine ⟨by omega, by omega, ha, hb⟩

/-! ### (i) The common divisor divides both weight sums -/

/-- **Positive weights (i).** -/
theorem weights_dvd {a b s : List Bool} (hsa : true ∈ s) (hsb : false ∈ s)
    (hW : ∃ i j : ℕ, W a b = 2 ^ i * 3 ^ j ∨ W a b = -(2 ^ i * 3 ^ j)) :
    (gw (cat a b s) : ℤ) ∣ Xa a b s ∧ (gw (cat a b s) : ℤ) ∣ Xb a b s := by
  obtain ⟨i, j, hij⟩ := hW
  have hW0 : W a b ≠ 0 := by
    have hp : (0 : ℤ) < 2 ^ i * 3 ^ j := by positivity
    rcases hij with h | h
    · rw [h]; exact hp.ne'
    · rw [h]; exact neg_ne_zero.mpr hp.ne'
  obtain ⟨hk, hl, -, -⟩ := shape hsa hsb hW0
  set w := cat a b s with hw
  set g : ℤ := (gw w : ℤ) with hg
  have c2 := coprime_two (D_not_two_dvd hl)
  have c3 := coprime_three (D_not_three_dvd hk)
  have cW0 : IsCoprime (D w) (2 ^ i * 3 ^ j) := c2.pow_right.mul_right c3.pow_right
  have cW : IsCoprime (D w) (W a b) := by
    rcases hij with h | h
    · rw [h]; exact cW0
    · rw [h]; exact cW0.neg_right
  have cg : IsCoprime g (W a b) := cW.of_isCoprime_of_dvd_left (gw_dvd_D w)
  have hN := gw_dvd_N w
  have hD := gw_dvd_D w
  have hb : g ∣ W a b * Xb a b s := by
    rw [← det_b a b s]
    exact dvd_sub (dvd_mul_of_dvd_right hN _) (dvd_mul_of_dvd_right hD _)
  have ha : g ∣ W a b * Xa a b s := by
    have : g ∣ -(W a b * Xa a b s) := by
      rw [← det_a a b s]
      exact dvd_sub (dvd_mul_of_dvd_right hN _) (dvd_mul_of_dvd_right hD _)
    exact (dvd_neg).mp this
  constructor
  · first
      | exact cg.dvd_of_dvd_mul_left ha
      | exact cg.dvd_of_dvd_mul_right (by rwa [mul_comm] at ha)
  · first
      | exact cg.dvd_of_dvd_mul_left hb
      | exact cg.dvd_of_dvd_mul_right (by rwa [mul_comm] at hb)

/-! ### (ii) The denominator formula and bound -/

/-- **Positive weights (ii).** For `W a b = ±2^i 3^j`, both blocks used and `D a D b > 0`:
`q = |D a| Ξ_a/g + |D b| Ξ_b/g ≥ max 5 (|D a| + |D b| + 1)`, and `q` is prime to 6. -/
theorem positive_weights {a b s : List Bool} (hsa : true ∈ s) (hsb : false ∈ s)
    (hW : ∃ i j : ℕ, W a b = 2 ^ i * 3 ^ j ∨ W a b = -(2 ^ i * 3 ^ j))
    (hsign : 0 < D a * D b) :
    (q (cat a b s) : ℤ) = |D a| * (Xa a b s / gw (cat a b s)) + |D b| * (Xb a b s / gw (cat a b s)) ∧
    max 5 (|D a| + |D b| + 1) ≤ (q (cat a b s) : ℤ) ∧ Nat.Coprime (q (cat a b s)) 6 := by
  obtain ⟨hga, hgb⟩ := weights_dvd hsa hsb hW
  have hW0 : W a b ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hW
    have hp : (0 : ℤ) < 2 ^ i * 3 ^ j := by positivity
    rcases hij with h | h
    · rw [h]; exact hp.ne'
    · rw [h]; exact neg_ne_zero.mpr hp.ne'
  obtain ⟨hk, hl, hla, hlb⟩ := shape hsa hsb hW0
  set w := cat a b s with hw
  set g : ℤ := (gw w : ℤ) with hg
  obtain ⟨xa, hxa⟩ := hga
  obtain ⟨xb, hxb⟩ := hgb
  have hD2 := D_not_two_dvd hl
  have hD3 := D_not_three_dvd hk
  have hDw0 : D w ≠ 0 := fun h => hD2 (by rw [h]; exact dvd_zero _)
  have hgpos : 0 < g := by
    have : gw w ≠ 0 := by
      unfold gw
      intro h
      exact hDw0 (Int.gcd_eq_zero_iff.mp h).2
    rw [hg]
    exact_mod_cast Nat.pos_of_ne_zero this
  have hg0 : g ≠ 0 := hgpos.ne'
  have hxa_pos : 0 < xa := by
    have := Xa_pos a b s hsa
    rw [hxa] at this
    by_contra hc
    push_neg at hc
    nlinarith
  have hxb_pos : 0 < xb := by
    have := Xb_pos a b s hsb
    rw [hxb] at this
    by_contra hc
    push_neg at hc
    nlinarith
  -- D w = g * T
  set T := xa * D a + xb * D b with hT
  have hDw : D w = g * T := by
    rw [(decomp a b s).1, hxa, hxb, hT]
    ring
  -- |T| = |D a| xa + |D b| xb
  have hDa0 : D a ≠ 0 := by
    intro h; rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign
  have habsT : |T| = |D a| * xa + |D b| * xb := by
    rcases lt_or_gt_of_ne hDa0 with hneg | hpos
    · have hDb : D b < 0 := by nlinarith
      have hTneg : T < 0 := by rw [hT]; nlinarith
      rw [abs_of_neg hTneg, abs_of_neg hneg, abs_of_neg hDb, hT]
      ring
    · have hDb : 0 < D b := by nlinarith
      have hTpos : 0 < T := by rw [hT]; nlinarith
      rw [abs_of_pos hTpos, abs_of_pos hpos, abs_of_pos hDb, hT]
      ring
  -- the value of q
  have hq : (q w : ℤ) = |T| := by
    unfold q
    rw [Int.natCast_div, Int.natCast_natAbs, hDw, abs_mul, abs_of_pos hgpos]
    exact Int.mul_ediv_cancel_left _ hg0
  have hdiva : Xa a b s / g = xa := by rw [hxa]; exact Int.mul_ediv_cancel_left _ hg0
  have hdivb : Xb a b s / g = xb := by rw [hxb]; exact Int.mul_ediv_cancel_left _ hg0
  -- oddness and coprimality to 3 of q
  have hq2 : ¬ (2 : ℤ) ∣ (q w : ℤ) := by
    rw [hq]
    intro h
    exact hD2 (by rw [hDw]; exact dvd_mul_of_dvd_right ((dvd_abs _ _).mp h) _)
  have hq3 : ¬ (3 : ℤ) ∣ (q w : ℤ) := by
    rw [hq]
    intro h
    exact hD3 (by rw [hDw]; exact dvd_mul_of_dvd_right ((dvd_abs _ _).mp h) _)
  have hDa2 : ¬ (2 : ℤ) ∣ |D a| := fun h => D_not_two_dvd hla ((dvd_abs _ _).mp h)
  have hDb2 : ¬ (2 : ℤ) ∣ |D b| := fun h => D_not_two_dvd hlb ((dvd_abs _ _).mp h)
  have hAa : 1 ≤ |D a| := by
    have := abs_pos.mpr hDa0
    omega
  have hDb0 : D b ≠ 0 := by
    intro h; rw [h, mul_zero] at hsign; exact lt_irrefl _ hsign
  have hAb : 1 ≤ |D b| := by
    have := abs_pos.mpr hDb0
    omega
  have hge : |D a| + |D b| ≤ (q w : ℤ) := by
    rw [hq, habsT]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hq, habsT, hdiva, hdivb]
  · have key : ∀ A B Q : ℤ, 1 ≤ A → 1 ≤ B → A + B ≤ Q → ¬ (2 : ℤ) ∣ A → ¬ (2 : ℤ) ∣ B →
        ¬ (2 : ℤ) ∣ Q → ¬ (3 : ℤ) ∣ Q → max 5 (A + B + 1) ≤ Q := by
      intro A B Q h1 h2 h3 h4 h5 h6 h7
      apply max_le <;> omega
    exact key _ _ _ hAa hAb hge hDa2 hDb2 hq2 hq3
  · have h2 : ¬ 2 ∣ q w := fun h => hq2 (by exact_mod_cast h)
    have h3 : ¬ 3 ∣ q w := fun h => hq3 (by exact_mod_cast h)
    have c2 : Nat.Coprime (q w) 2 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
    have c3 : Nat.Coprime (q w) 3 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
    exact Nat.Coprime.mul_right c2 c3

/-! ### The in-range irreducible example (n-e01cf08741) -/

/-- `010101011010101101011`. -/
def w0 : List Bool :=
  [false, true, false, true, false, true, false, true, true, false, true, false, true, false, true,
    true, false, true, false, true, true]

/-- `w0` is `a a b a b b` with `a = 01`, `b = 01011`. -/
theorem w0_cat :
    w0 = cat [false, true] [false, true, false, true, true] [true, true, false, true, false, false] := by
  decide

theorem w0_W : W [false, true] [false, true, false, true, true] = 2 ^ 4 * 3 ^ 1 := by decide

theorem w0_q : q w0 = 1565711 := by decide

end CollatzConjecture.PositiveWeights
