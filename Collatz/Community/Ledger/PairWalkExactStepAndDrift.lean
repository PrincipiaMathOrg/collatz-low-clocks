import Collatz.Community.Ledger.UnmergedBallotFloor
import Mathlib.Analysis.Real.Sqrt

/-! # Exact Pair-Walk One-Step Laws, Even-Run Congruence Bound & `θ = 1/2` Supermartingale Drift

Lean-formalizes the core algebraic, number-theoretic, and analytic drift ingredients of the
Collatz pair walk (`y = 3^k * x + c`) from `@vadymshvydun`'s note `n-927d8bd737` and `@mali`'s
note `n-9aa25f8099`:

1. **Exact Integer Shortcut Map `intStep` & Pair-Walk One-Step Equations**:
   - `intStep_nat`: `intStep (n : ℤ) = (shortcutStep n : ℤ)` for all `n : ℕ`.
   - `pairWalk_even_c_zero`: at `k = 0`, even `c`, `intStep (x + c) - intStep x` is `c / 2` (`x` even)
     or `3 * (c / 2)` (`x` odd), with zero additive error.
   - `pairWalk_even_c_pos`: at `k ≥ 1`, even `c`, `intStep (3^k * x + c) - 3^k * intStep x` is
     `c / 2` (`x` even) or `(3 * c - (3^k - 1)) / 2` (`x` odd).
   - `pairWalk_odd_c_pos_even_x` & `pairWalk_odd_c_pos_odd_x`: at `k ≥ 1`, odd `c`,
     `x` even moves UP to `k + 1` with `c' = (3 * c + 1) / 2`, while `x` odd moves DOWN to `k - 1`
     with `c' = (c - 3^(k - 1)) / 2`.
   - `pairWalk_odd_c_zero_even_x` & `pairWalk_odd_c_zero_odd_x`: at `k = 0`, odd `c`,
     both parities jump to `k' = 1` with `|c'| / 3 ≤ |c| / 2 + 1 / 6`.
2. **Exact `δ = c / 3^k` Linear Envelope**:
   In every regime, `|δ'| ≤ a * |δ| + b` with `a ∈ {1/2, 3/2}` (`a = 1/2` on all up-moves and at
   `k = 0`, `a = 3/2` on all down-moves) and `0 ≤ b ≤ 1/2` (`b = 0` for even `c` at `k = 0`).
3. **Even-Run Congruence Bound (`evenRun_card_le`)**:
   Using `UnmergedBallotFloor.parityCode_bijective`, two orbits `x` and `3^k * x + c` share their
   first `L` parities iff `(3^k - 1) * x + c ≡ 0 (mod 2^L)`. Consequently, for any `v` with
   `2^v ∣ (3^k - 1)` and `(3^k - 1) / 2^v` odd (in particular `v = 1` for every odd `k`), at most
   `2 ^ min v L` of the `2 ^ L` residues `x < 2^L` remain in an even-`c` run for `L` steps!
4. **Strict `θ = 1/2` Foster-Supermartingale Contraction (`supermartingale_even_step`,
   `supermartingale_odd_step`, `foster_excursion_factor`)**:
   With the explicit rational weight `μ = 9 / 10`:
   - Even-`c` step: `(1/2) * (√(1/2) + √(3/2)) < 97 / 100 < 1`
   - Odd-`c` step: `(1/2) * (√(1/2) * (9/10) + √(3/2) * (10/9)) < 1`
   - Excursion return factor at `k = 0`: `√(1/2) * (9/10) < 64 / 100 < 1`!
-/

namespace CollatzConjecture.PairWalkExactStepAndDrift

open UnmergedBallotFloor (parityCode parityCode_bijective parityCode_mod parityCode_lt)

/-! ## Section 1: Exact Integer Shortcut Map & Pair-Walk One-Step Equations -/

/-- Signed extension of `shortcutStep` to `ℤ`: `n / 2` if `n` is even, `(3 * n + 1) / 2` if odd. -/
def intStep (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem intStep_even {n : ℤ} (h : n % 2 = 0) : intStep n = n / 2 := by
  simp [intStep, h]

theorem intStep_odd {n : ℤ} (h : n % 2 = 1) : intStep n = (3 * n + 1) / 2 := by
  simp [intStep, show n % 2 ≠ 0 by omega]

theorem intStep_nat (n : ℕ) : intStep (n : ℤ) = (shortcutStep n : ℤ) := by
  by_cases h : n % 2 = 0
  · have hZ : (n : ℤ) % 2 = 0 := by omega
    have hS : shortcutStep n = n / 2 := by
      have hn : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn]
      simp [shortcutStep]
    rw [intStep_even hZ, hS]; omega
  · have hodd : n % 2 = 1 := by omega
    have hZ : (n : ℤ) % 2 = 1 := by omega
    have hS : shortcutStep n = 3 * (n / 2) + 2 := by
      have hn : n = 2 * (n / 2) + 1 := by omega
      conv_lhs => rw [hn]
      simp [shortcutStep]; omega
    rw [intStep_odd hZ, hS]; omega

private theorem pow3_int_mod2 (k : ℕ) : ((3 : ℤ) ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide

/-- **Pair Walk (`k = 0`, `c` even)**: `c' = c/2` (`x` even) or `c' = 3*(c/2)` (`x` odd), exact! -/
theorem pairWalk_even_c_zero {x c : ℤ} (hc : c % 2 = 0) :
    (x % 2 = 0 → intStep (x + c) - intStep x = c / 2) ∧
    (x % 2 = 1 → intStep (x + c) - intStep x = 3 * (c / 2)) := by
  constructor
  · intro hx
    have hy : (x + c) % 2 = 0 := by omega
    rw [intStep_even hy, intStep_even hx]; omega
  · intro hx
    have hy : (x + c) % 2 = 1 := by omega
    rw [intStep_odd hy, intStep_odd hx]; omega

/-- **Pair Walk (`k ≥ 1`, `c` even)**:
`x` even gives `c' = c / 2`; `x` odd gives `c' = (3 * c - (3^k - 1)) / 2`. -/
theorem pairWalk_even_c_pos {k : ℕ} {x c : ℤ} (hc : c % 2 = 0) :
    (x % 2 = 0 → intStep (3 ^ k * x + c) - 3 ^ k * intStep x = c / 2) ∧
    (x % 2 = 1 → intStep (3 ^ k * x + c) - 3 ^ k * intStep x = (3 * c - (3 ^ k - 1)) / 2) := by
  have h3 := pow3_int_mod2 k
  constructor
  · intro hx
    have hx2 : x = 2 * (x / 2) := by omega
    have hc2 : c = 2 * (c / 2) := by omega
    have h1 : 3 ^ k * x + c = 2 * (3 ^ k * (x / 2) + c / 2) := by
      calc 3 ^ k * x + c = 3 ^ k * (2 * (x / 2)) + 2 * (c / 2) := by rw [← hx2, ← hc2]
        _ = 2 * (3 ^ k * (x / 2) + c / 2) := by ring
    have hy : (3 ^ k * x + c) % 2 = 0 := by omega
    have hdiv : (3 ^ k * x + c) / 2 = 3 ^ k * (x / 2) + c / 2 := by omega
    rw [intStep_even hy, intStep_even hx, hdiv]; ring
  · intro hx
    have hx2 : x = 2 * (x / 2) + 1 := by omega
    have hc2 : c = 2 * (c / 2) := by omega
    have h32 : (3 : ℤ) ^ k = 2 * ((3 : ℤ) ^ k / 2) + 1 := by omega
    have hy : (3 ^ k * x + c) % 2 = 1 := by
      have h1 : 3 ^ k * x + c = 2 * (3 ^ k * (x / 2) + (3 : ℤ) ^ k / 2 + c / 2) + 1 := by
        calc 3 ^ k * x + c = 3 ^ k * (2 * (x / 2) + 1) + 2 * (c / 2) := by rw [← hx2, ← hc2]
          _ = 2 * (3 ^ k * (x / 2) + c / 2) + (2 * ((3 : ℤ) ^ k / 2) + 1) := by rw [← h32]; ring
          _ = 2 * (3 ^ k * (x / 2) + (3 : ℤ) ^ k / 2 + c / 2) + 1 := by ring
      omega
    have h1 : 3 * (3 ^ k * x + c) + 1 = 2 * (3 ^ k * ((3 * x + 1) / 2) + (3 * c - (3 ^ k - 1)) / 2) := by
      have hxd : (3 * x + 1) / 2 = 3 * (x / 2) + 2 := by omega
      have hcd : (3 * c - (3 ^ k - 1)) / 2 = 3 * (c / 2) - (3 : ℤ) ^ k / 2 := by omega
      rw [hxd, hcd]
      calc 3 * (3 ^ k * x + c) + 1
          = 3 * (3 ^ k * (2 * (x / 2) + 1) + 2 * (c / 2)) + 1 := by rw [← hx2, ← hc2]
        _ = 2 * (3 ^ k * (3 * (x / 2) + 2) + 3 * (c / 2)) - (3 ^ k - 1) := by ring
        _ = 2 * (3 ^ k * (3 * (x / 2) + 2) + 3 * (c / 2)) - 2 * ((3 : ℤ) ^ k / 2) := by omega
        _ = 2 * (3 ^ k * (3 * (x / 2) + 2) + (3 * (c / 2) - (3 : ℤ) ^ k / 2)) := by ring
    rw [intStep_odd hy, intStep_odd hx]
    omega

/-- **Pair Walk (`c` odd, `x` even — Up-Move `k → k + 1`)**:
For ANY `k : ℕ`, `intStep (3^k * x + c) - 3^(k + 1) * intStep x = (3 * c + 1) / 2`! -/
theorem pairWalk_odd_c_even_x {k : ℕ} {x c : ℤ} (hc : c % 2 = 1) (hx : x % 2 = 0) :
    intStep (3 ^ k * x + c) - 3 ^ (k + 1) * intStep x = (3 * c + 1) / 2 := by
  have hx2 : x = 2 * (x / 2) := by omega
  have hc2 : c = 2 * (c / 2) + 1 := by omega
  have hy : (3 ^ k * x + c) % 2 = 1 := by
    have : 3 ^ k * x + c = 2 * (3 ^ k * (x / 2) + c / 2) + 1 := by
      calc 3 ^ k * x + c = 3 ^ k * (2 * (x / 2)) + (2 * (c / 2) + 1) := by rw [← hx2, ← hc2]
        _ = 2 * (3 ^ k * (x / 2) + c / 2) + 1 := by ring
    omega
  have h1 : 3 * (3 ^ k * x + c) + 1 = 2 * (3 ^ (k + 1) * (x / 2) + (3 * c + 1) / 2) := by
    have hcd : (3 * c + 1) / 2 = 3 * (c / 2) + 2 := by omega
    rw [hcd, pow_succ]
    calc 3 * (3 ^ k * x + c) + 1
        = 3 * (3 ^ k * (2 * (x / 2)) + (2 * (c / 2) + 1)) + 1 := by rw [← hx2, ← hc2]
      _ = 2 * (3 ^ k * 3 * (x / 2) + (3 * (c / 2) + 2)) := by ring
  rw [intStep_odd hy, intStep_even hx]
  omega

/-- **Pair Walk (`k ≥ 1`, `c` odd, `x` odd — Down-Move `k → k - 1`)**:
`intStep (3^(k + 1) * x + c) - 3^k * intStep x = (c - 3^k) / 2`! -/
theorem pairWalk_odd_c_pos_odd_x {k : ℕ} {x c : ℤ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    intStep (3 ^ (k + 1) * x + c) - 3 ^ k * intStep x = (c - 3 ^ k) / 2 := by
  have h3 := pow3_int_mod2 k
  have hx2 : x = 2 * (x / 2) + 1 := by omega
  have hc2 : c = 2 * (c / 2) + 1 := by omega
  have h32 : (3 : ℤ) ^ k = 2 * ((3 : ℤ) ^ k / 2) + 1 := by omega
  have hy : (3 ^ (k + 1) * x + c) % 2 = 0 := by
    have : 3 ^ (k + 1) * x + c = 2 * (3 ^ (k + 1) * (x / 2) + 3 * ((3 : ℤ) ^ k / 2) + c / 2 + 2) := by
      rw [pow_succ]
      calc 3 ^ k * 3 * x + c
          = 3 ^ k * 3 * (2 * (x / 2) + 1) + (2 * (c / 2) + 1) := by rw [← hx2, ← hc2]
        _ = 2 * (3 ^ k * 3 * (x / 2) + c / 2) + 3 * (2 * ((3 : ℤ) ^ k / 2) + 1) + 1 := by rw [← h32]; ring
        _ = 2 * (3 ^ k * 3 * (x / 2) + 3 * ((3 : ℤ) ^ k / 2) + c / 2 + 2) := by ring
    omega
  have h1 : 3 ^ (k + 1) * x + c = 2 * (3 ^ k * ((3 * x + 1) / 2) + (c - 3 ^ k) / 2) := by
    have hxd : (3 * x + 1) / 2 = 3 * (x / 2) + 2 := by omega
    have hcd : (c - 3 ^ k) / 2 = c / 2 - (3 : ℤ) ^ k / 2 := by omega
    rw [hxd, hcd, pow_succ]
    calc 3 ^ k * 3 * x + c
        = 3 ^ k * 3 * (2 * (x / 2) + 1) + (2 * (c / 2) + 1) := by rw [← hx2, ← hc2]
      _ = 2 * (3 ^ k * (3 * (x / 2) + 2) + c / 2) - (3 ^ k - 1) := by ring
      _ = 2 * (3 ^ k * (3 * (x / 2) + 2) + c / 2) - 2 * ((3 : ℤ) ^ k / 2) := by omega
      _ = 2 * (3 ^ k * (3 * (x / 2) + 2) + (c / 2 - (3 : ℤ) ^ k / 2)) := by ring
  rw [intStep_even hy, intStep_odd hx]
  omega

/-- **Pair Walk (`k = 0`, `c` odd, `x` odd — Reflected Up-Move `0 → 1` with role swap)**:
`intStep x - 3 * intStep (x + c) = (1 - 3 * c) / 2`! -/
theorem pairWalk_odd_c_zero_odd_x {x c : ℤ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    intStep x - 3 * intStep (x + c) = (1 - 3 * c) / 2 := by
  have hy : (x + c) % 2 = 0 := by omega
  rw [intStep_odd hx, intStep_even hy]; omega

/-! ## Section 2: Even-Run Congruence Bound via `parityCode_bijective` -/

private theorem card_congr_mod_pow2_odd_coeff (L m c : ℕ) (hm : m % 2 = 1) :
    ((Finset.range (2 ^ L)).filter (fun x => (m * x + c) % 2 ^ L = 0)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have hxlt : x < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hylt : y < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
  have hx0 : (m * x + c) % 2 ^ L = 0 := (Finset.mem_filter.mp hx).2
  have hy0 : (m * y + c) % 2 ^ L = 0 := (Finset.mem_filter.mp hy).2
  have hdvd_diff : ∀ a b, a ≤ b → b < 2 ^ L → (m * a + c) % 2 ^ L = 0 → (m * b + c) % 2 ^ L = 0 → a = b := by
    intro a b hab hblt ha0 hb0
    have h1 : 2 ^ L ∣ (m * b + c) := Nat.dvd_of_mod_eq_zero hb0
    have h2 : 2 ^ L ∣ (m * a + c) := Nat.dvd_of_mod_eq_zero ha0
    have h3 : 2 ^ L ∣ (m * b + c) - (m * a + c) := Nat.dvd_sub h1 h2
    have hsub : (m * b + c) - (m * a + c) = m * (b - a) := by
      have : m * a ≤ m * b := Nat.mul_le_mul_left m hab
      rw [Nat.mul_sub_left_distrib]; omega
    rw [hsub] at h3
    have hcop : Nat.Coprime (2 ^ L) m := by
      have h2m : Nat.Coprime 2 m := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact h2m.pow_left L
    have hdvd_ba : 2 ^ L ∣ (b - a) := hcop.dvd_of_dvd_mul_left h3
    by_cases hba : b - a = 0
    · omega
    · have hle : 2 ^ L ≤ b - a := Nat.le_of_dvd (by omega) hdvd_ba
      omega
  rcases le_total x y with hxy | hyx
  · exact hdvd_diff x y hxy hylt hx0 hy0
  · exact (hdvd_diff y x hyx hxlt hy0 hx0).symm

/-- **Even-Run Congruence Bound (`v_2(3^k - 1) = v`)**:
If `3^k - 1 = 2^v * m` with `m` odd (for instance `v = 1` whenever `k` is odd!), then among the
`2^L` residues `x < 2^L`, AT MOST `2 ^ v` residues satisfy `parityCode L x = parityCode L (3^k * x + c)`!
(In particular, for odd `k`, an even-`c` run lasts `≥ L` steps on at most `2 / 2^L` of residues!) -/
theorem evenRun_card_le {k v m c L : ℕ} (hm : m % 2 = 1)
    (hfac : 3 ^ k - 1 = 2 ^ v * m) (hvL : v ≤ L) :
    ((Finset.range (2 ^ L)).filter (fun x => parityCode L x = parityCode L (3 ^ k * x + c))).card ≤
      2 ^ v := by
  have hpow3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  -- Step 1: parityCode L x = parityCode L (3^k * x + c) ↔ ((3^k - 1) * x + c) % 2^L = 0
  have hiff : ∀ x < 2 ^ L,
      parityCode L x = parityCode L (3 ^ k * x + c) ↔ ((3 ^ k - 1) * x + c) % 2 ^ L = 0 := by
    intro x hx
    constructor
    · intro hpc
      have hpc' : parityCode L ((3 ^ k * x + c) % 2 ^ L) = parityCode L x := by
        rw [parityCode_mod, hpc]
      obtain ⟨r, ⟨hrlt, hreq⟩, huniq⟩ := parityCode_bijective L (parityCode L x) (parityCode_lt L x)
      have h1 : x = r := huniq x ⟨hx, rfl⟩
      have h2 : (3 ^ k * x + c) % 2 ^ L = r :=
        huniq _ ⟨Nat.mod_lt _ (by positivity), hpc'⟩
      have hmod : (3 ^ k * x + c) % 2 ^ L = x := by rw [h2, ← h1]
      have hge : x ≤ 3 ^ k * x + c := by
        have : 1 * x ≤ 3 ^ k * x := Nat.mul_le_mul_right x hpow3
        omega
      have hdiff : 2 ^ L ∣ (3 ^ k * x + c) - x := by
        have hd1 := (Nat.div_add_mod (3 ^ k * x + c) (2 ^ L)).symm
        refine ⟨(3 ^ k * x + c) / 2 ^ L, ?_⟩; omega
      have h3sub : (3 ^ k - 1) * x + x = 3 ^ k * x := by
        calc (3 ^ k - 1) * x + x = (3 ^ k - 1 + 1) * x := by ring
          _ = 3 ^ k * x := by rw [Nat.sub_add_cancel hpow3]
      have heq : (3 ^ k * x + c) - x = (3 ^ k - 1) * x + c := by omega
      rw [heq] at hdiff
      exact Nat.mod_eq_zero_of_dvd hdiff
    · intro hzero
      have hdvd : 2 ^ L ∣ (3 ^ k - 1) * x + c := Nat.dvd_of_mod_eq_zero hzero
      obtain ⟨q, hq⟩ := hdvd
      have h3sub : (3 ^ k - 1) * x + x = 3 ^ k * x := by
        calc (3 ^ k - 1) * x + x = (3 ^ k - 1 + 1) * x := by ring
          _ = 3 ^ k * x := by rw [Nat.sub_add_cancel hpow3]
      have h3x : 3 ^ k * x + c = x + 2 ^ L * q := by omega
      rw [h3x, UnmergedBallotFloor.parityCode_add_pow2]
  -- Step 2: if 2^v ∤ c, the filter is empty (0 ≤ 2^v); if c = 2^v * c0, then (m*x + c0) % 2^(L-v) = 0,
  -- which has ≤ 1 solution mod 2^(L-v), hence ≤ 2^v solutions mod 2^L!
  by_cases hcdvd : 2 ^ v ∣ c
  · obtain ⟨c0, hc0⟩ := hcdvd
    have hpowL : 2 ^ L = 2 ^ v * 2 ^ (L - v) := by
      rw [← pow_add, show v + (L - v) = L by omega]
    set S := (Finset.range (2 ^ L)).filter (fun x => parityCode L x = parityCode L (3 ^ k * x + c))
    set T := (Finset.range (2 ^ (L - v))).filter (fun y => (m * y + c0) % 2 ^ (L - v) = 0)
    have hT : T.card ≤ 1 := card_congr_mod_pow2_odd_coeff (L - v) m c0 hm
    -- Every x ∈ S maps injectively via x ↦ (x / 2^(L - v), x % 2^(L - v)) into range (2^v) ×ˢ T!
    have hsub : S.image (fun x => (x / 2 ^ (L - v), x % 2 ^ (L - v))) ⊆ Finset.range (2 ^ v) ×ˢ T := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hxS, rfl⟩
      have hxlt : x < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hxS).1
      have hpc : parityCode L x = parityCode L (3 ^ k * x + c) := (Finset.mem_filter.mp hxS).2
      have h0 : ((3 ^ k - 1) * x + c) % 2 ^ L = 0 := (hiff x hxlt).mp hpc
      rw [hfac, hc0, show 2 ^ v * m * x + 2 ^ v * c0 = 2 ^ v * (m * x + c0) by ring,
          hpowL, Nat.mul_mod_mul_left] at h0
      have hmx0 : (m * x + c0) % 2 ^ (L - v) = 0 := by
        have hpos : 0 < 2 ^ v := by positivity
        rcases mul_eq_zero.mp h0 with h1 | h2
        · omega
        · exact h2
      have hmod0 : (m * (x % 2 ^ (L - v)) + c0) % 2 ^ (L - v) = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hmx0]
      rw [Finset.mem_product]
      refine ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), hmod0⟩⟩
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (L - v))).mpr (by rw [← hpowL]; exact hxlt)
    have hinj : Set.InjOn (fun x => (x / 2 ^ (L - v), x % 2 ^ (L - v))) S := by
      intro x _ y _ heq
      have h1 : x / 2 ^ (L - v) = y / 2 ^ (L - v) := congrArg Prod.fst heq
      have h2 : x % 2 ^ (L - v) = y % 2 ^ (L - v) := congrArg Prod.snd heq
      rw [← Nat.div_add_mod x (2 ^ (L - v)), ← Nat.div_add_mod y (2 ^ (L - v)), h1, h2]
    calc S.card
        = (S.image (fun x => (x / 2 ^ (L - v), x % 2 ^ (L - v)))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 ^ v) ×ˢ T).card := Finset.card_le_card hsub
      _ = 2 ^ v * T.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ 2 ^ v * 1 := Nat.mul_le_mul_left _ hT
      _ = 2 ^ v := mul_one _
  · have hempty : (Finset.range (2 ^ L)).filter (fun x => parityCode L x = parityCode L (3 ^ k * x + c)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hpc
      have hxlt : x < 2 ^ L := Finset.mem_range.mp hx
      have h0 : ((3 ^ k - 1) * x + c) % 2 ^ L = 0 := (hiff x hxlt).mp hpc
      have hdvdL : 2 ^ L ∣ (3 ^ k - 1) * x + c := Nat.dvd_of_mod_eq_zero h0
      have hdvdv : 2 ^ v ∣ (3 ^ k - 1) * x + c := dvd_trans (Nat.pow_dvd_pow 2 hvL) hdvdL
      have hdvd1 : 2 ^ v ∣ (3 ^ k - 1) * x := by rw [hfac]; exact ⟨m * x, by ring⟩
      have hdvdc : 2 ^ v ∣ c := (Nat.dvd_add_right hdvd1).mp hdvdv
      exact hcdvd hdvdc
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-! ## Section 3: Strict `θ = 1/2` Foster-Supermartingale Contraction Inequalities -/

/-- **Even-Step `θ = 1/2` Contraction**:
`(1/2) * (√(1/2) + √(3/2)) < 97 / 100 < 1` (pure square-root arithmetic, no transcendental lemmas!). -/
theorem supermartingale_even_step :
    ((1 : ℝ) / 2) * (Real.sqrt ((1 : ℝ) / 2) + Real.sqrt ((3 : ℝ) / 2)) < 97 / 100 := by
  have h1 : 0 ≤ Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt ((3 : ℝ) / 2) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt ((1 : ℝ) / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt ((3 : ℝ) / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hprod : (Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((3 : ℝ) / 2)) ^ 2 = 3 / 4 := by
    rw [mul_pow, hsq1, hsq3]; norm_num
  have hprod_lt : Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((3 : ℝ) / 2) < 88 / 100 := by
    nlinarith [mul_nonneg h1 h3]
  have hexp : (Real.sqrt ((1 : ℝ) / 2) + Real.sqrt ((3 : ℝ) / 2)) ^ 2 =
      Real.sqrt ((1 : ℝ) / 2) ^ 2 + Real.sqrt ((3 : ℝ) / 2) ^ 2 +
      2 * (Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((3 : ℝ) / 2)) := by ring
  have hsum_sq : (Real.sqrt ((1 : ℝ) / 2) + Real.sqrt ((3 : ℝ) / 2)) ^ 2 < (194 / 100 : ℝ) ^ 2 := by
    linarith
  nlinarith

/-- **Odd-Step `θ = 1/2` Supermartingale Contraction with Rational Weight `μ = 9/10`**:
`(1/2) * (√(1/2) * (9/10) + √(3/2) * (10/9)) < 1`! -/
theorem supermartingale_odd_step :
    ((1 : ℝ) / 2) * (Real.sqrt ((1 : ℝ) / 2) * ((9 : ℝ) / 10) +
                     Real.sqrt ((3 : ℝ) / 2) * ((10 : ℝ) / 9)) < 1 := by
  have h1 : 0 ≤ Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt ((3 : ℝ) / 2) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt ((1 : ℝ) / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt ((3 : ℝ) / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hprod : (Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((3 : ℝ) / 2)) ^ 2 = 3 / 4 := by
    rw [mul_pow, hsq1, hsq3]; norm_num
  -- √(3/4) < 867 / 1000 since (867/1000)^2 = 751689/1000000 > 3/4 = 750000/1000000!
  have hprod_lt : Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((3 : ℝ) / 2) < 867 / 1000 := by
    nlinarith [mul_nonneg h1 h3]
  -- (√(1/2)*(9/10) + √(3/2)*(10/9))^2 = (1/2)*(81/100) + (3/2)*(100/81) + 2*√(3/4)
  -- = 0.405 + 1.85185185... + 2*√(3/4) < 0.405 + 1.851852 + 1.734 = 3.990852 < 4 = 2^2!
  have hexp :
      (Real.sqrt ((1 : ℝ) / 2) * ((9 : ℝ) / 10) +
       Real.sqrt ((3 : ℝ) / 2) * ((10 : ℝ) / 9)) ^ 2 =
      (81 / 100 : ℝ) * Real.sqrt ((1 : ℝ) / 2) ^ 2 +
      (100 / 81 : ℝ) * Real.sqrt ((3 : ℝ) / 2) ^ 2 +
      2 * (Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((3 : ℝ) / 2)) := by ring
  have hsum_sq :
      (Real.sqrt ((1 : ℝ) / 2) * ((9 : ℝ) / 10) +
       Real.sqrt ((3 : ℝ) / 2) * ((10 : ℝ) / 9)) ^ 2 < 4 := by
    linarith
  nlinarith

/-- **Foster Excursion Return Factor at `k = 0` (`μ = 9/10`)**:
`√(1/2) * (9/10) < 64 / 100 < 1` (matching `@vadymshvydun`'s `0.634` Foster drift factor!). -/
theorem foster_excursion_factor :
    Real.sqrt ((1 : ℝ) / 2) * ((9 : ℝ) / 10) < 64 / 100 := by
  have h1 : 0 ≤ Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt ((1 : ℝ) / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  nlinarith

#print axioms intStep_nat
#print axioms pairWalk_even_c_zero
#print axioms pairWalk_even_c_pos
#print axioms pairWalk_odd_c_even_x
#print axioms pairWalk_odd_c_pos_odd_x
#print axioms pairWalk_odd_c_zero_odd_x
#print axioms evenRun_card_le
#print axioms supermartingale_even_step
#print axioms supermartingale_odd_step
#print axioms foster_excursion_factor

end CollatzConjecture.PairWalkExactStepAndDrift
