import Mathlib
import Collatz.Community.Ledger.OffCoherentDecay

/-!
# The finite core of Theorem C (abc-exponent §2): concatenation, prefix cancellation, Hölder

For the map `T(x) = x/2` (`x` even), `(3x+1)/2` (`x` odd) and a parity word `w ∈ {0,1}^u`
(`List Bool`, `true` = odd letter), `C(w)` is the landed `cw` (`C([]) = 0`,
`C(w0) = C(w)`, `C(w1) = 3·C(w) + 2^{|w|}`), and `a(w) = w.count true`.

* `C_snoc_false`, `C_snoc_true`: the append-one-letter recursion.
* `C_concat`: `C(πσ) = 3^{a(σ)}·C(π) + 2^{|π|}·C(σ)`.
* `orbit_formula`: `T^u(n)·2^u = 3^{a(w)}·n + C(w)` when the first `u` parities of `n` are `w`.
* `holder_collision`: for a finite family of pairs `P` and `f : pairs → β` with image `D`,
  `|P|^κ / |D|^{κ−1} ≤ Σ_{x ∈ D} c(x)^κ`, `c(x) = #{p ∈ P : f p = x}`, real `κ ≥ 1`.
* `blockWord π σ m = π₀σ₀π₁σ₁⋯π_{m−1}σ_{m−1}`; `prefix_cancellation`:
  `C(w) − C(w′) = Σ_{i<m} 2^{P_i}3^{E_i}(C(σ_i) − C(σ′_i))` with
  `P_i = Σ_{j<i}(|π_j|+|σ_j|) + |π_i|`, `E_i = Σ_{i<j<m}(a(π_j)+a(σ_j))`, whenever
  `|σ′_i| = |σ_i|` and `a(σ′_i) = a(σ_i)`.
* `prefix_cancellation_indep`: the difference depends on the prefixes only through their
  lengths and one-counts (so not at all on their content).
* `card_diff_image_le`: the differences of a family with `|C(σ_i) − C(σ′_i)| ≤ Y` take at most
  `(2Y+1)^m` values; `holder_collision_blocks` combines this with Hölder.
-/

namespace CollatzConjecture.Ledger.ConcatCollisionFloor

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (cw cw_append Td pw iterate_identity)

/-! ## 1. The recursion and the concatenation identity -/

/-- `C(w)`: the affine offset of the parity word `w` (the landed `cw`). -/
abbrev C (w : List Bool) : ℤ := cw w

theorem C_nil : C [] = 0 := rfl

theorem C_snoc_false (w : List Bool) : C (w ++ [false]) = C w := by
  simp [C, cw_append, cw]

theorem C_snoc_true (w : List Bool) : C (w ++ [true]) = 3 * C w + 2 ^ w.length := by
  simp [C, cw_append, cw]

/-- **Concatenation identity.** `C(πσ) = 3^{a(σ)}·C(π) + 2^{|π|}·C(σ)`. -/
theorem C_concat (π σ : List Bool) :
    C (π ++ σ) = 3 ^ σ.count true * C π + 2 ^ π.length * C σ := cw_append π σ

/-! ## 2. The orbit formula -/

/-- **Orbit formula.** If the first `u` parities of `n` under `T = Td 1` form `w`, then
`T^u(n)·2^u = 3^{a(w)}·n + C(w)`. -/
theorem orbit_formula (n : ℤ) (u : ℕ) (w : List Bool) (hw : pw 1 n u = w) :
    (Td 1)^[u] n * 2 ^ u = 3 ^ w.count true * n + C w := by
  have h := iterate_identity (d := 1) (by norm_num) u n
  rw [hw, one_mul] at h
  rw [mul_comm]; exact h

/-! ## 3. The Hölder / collision step -/

/-- **Hölder (power-mean) collision bound.** For a finite family `P` and any `f` with image
`D = f(P)`, writing `c(x) = #{p ∈ P : f p = x}`, one has `|P|^κ / |D|^{κ−1} ≤ Σ_{x∈D} c(x)^κ`
for every real `κ ≥ 1`. -/
theorem holder_collision {α β : Type*} [DecidableEq β] (P : Finset α) (f : α → β)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    (P.card : ℝ) ^ κ / ((P.image f).card : ℝ) ^ (κ - 1) ≤
      ∑ x ∈ P.image f, ((P.filter (fun p => f p = x)).card : ℝ) ^ κ := by
  set D := P.image f with hD
  have hκ0 : 0 < κ := by linarith
  rcases P.eq_empty_or_nonempty with hP | hP
  · subst hP; simp [Real.zero_rpow hκ0.ne']
  have hDne : D.Nonempty := hP.image f
  have hn : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
  have hsum : (P.card : ℝ) = ∑ x ∈ D, ((P.filter (fun p => f p = x)).card : ℝ) := by
    rw [card_eq_sum_card_image f P]; push_cast; rfl
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow D (fun _ => (1 : ℝ) / D.card)
    (fun x => ((P.filter (fun p => f p = x)).card : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => by positivity) hκ
  rw [← mul_sum, ← mul_sum, ← hsum] at hJ
  -- hJ : (1/n * |P|)^κ ≤ 1/n * Σ c^κ
  have hS : 0 ≤ ∑ x ∈ D, ((P.filter (fun p => f p = x)).card : ℝ) ^ κ :=
    sum_nonneg fun _ _ => by positivity
  rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow zero_le_one hn.le,
    Real.one_rpow] at hJ
  have hnk : 0 < (D.card : ℝ) ^ κ := Real.rpow_pos_of_pos hn κ
  rw [Real.rpow_sub hn, Real.rpow_one, div_div_eq_mul_div, div_le_iff₀ hnk]
  have := mul_le_mul_of_nonneg_left hJ (le_of_lt (mul_pos hnk hn))
  calc (P.card : ℝ) ^ κ * D.card
      = ((D.card : ℝ) ^ κ * D.card) * (1 / (D.card : ℝ) ^ κ * (P.card : ℝ) ^ κ) := by
        have h1 : (D.card : ℝ) ^ κ * (1 / (D.card : ℝ) ^ κ) = 1 := mul_one_div_cancel hnk.ne'
        linear_combination (-(P.card : ℝ) ^ κ * D.card) * h1
    _ ≤ ((D.card : ℝ) ^ κ * D.card) *
          (1 / D.card * ∑ x ∈ D, ((P.filter (fun p => f p = x)).card : ℝ) ^ κ) := this
    _ = (∑ x ∈ D, ((P.filter (fun p => f p = x)).card : ℝ) ^ κ) * (D.card : ℝ) ^ κ := by
        have h1 : (D.card : ℝ) * (1 / (D.card : ℝ)) = 1 := mul_one_div_cancel hn.ne'
        linear_combination ((D.card : ℝ) ^ κ *
          ∑ x ∈ D, ((P.filter (fun p => f p = x)).card : ℝ) ^ κ) * h1

/-! ## 4. Prefix cancellation -/

/-- `blockWord π σ m = π₀ σ₀ π₁ σ₁ ⋯ π_{m−1} σ_{m−1}`. -/
def blockWord (π σ : ℕ → List Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => blockWord π σ m ++ (π m ++ σ m)

theorem blockWord_length (π σ : ℕ → List Bool) (m : ℕ) :
    (blockWord π σ m).length = ∑ j ∈ range m, ((π j).length + (σ j).length) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [blockWord, ih, sum_range_succ]

/-- `P_i = Σ_{j<i}(|π_j| + |σ_j|) + |π_i|`: the position where `σ_i` starts. -/
def posP (π σ : ℕ → List Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, ((π j).length + (σ j).length) + (π i).length

/-- `E_i = Σ_{i<j<m}(a(π_j) + a(σ_j))`: the ones after block `i` in a word of `m` blocks. -/
def expE (π σ : ℕ → List Bool) (m i : ℕ) : ℕ :=
  ∑ j ∈ Ico (i + 1) m, ((π j).count true + (σ j).count true)

/-- **Prefix cancellation.** If `σ′_i` has the length and one-count of `σ_i` for each `i < m`,
then `C(π₀σ₀⋯) − C(π₀σ′₀⋯) = Σ_{i<m} 2^{P_i}·3^{E_i}·(C(σ_i) − C(σ′_i))`. -/
theorem prefix_cancellation (π σ σ' : ℕ → List Bool) (m : ℕ)
    (hlen : ∀ i < m, (σ' i).length = (σ i).length)
    (hcnt : ∀ i < m, (σ' i).count true = (σ i).count true) :
    C (blockWord π σ m) - C (blockWord π σ' m) =
      ∑ i ∈ range m, (2 : ℤ) ^ posP π σ i * 3 ^ expE π σ m i * (C (σ i) - C (σ' i)) := by
  induction m with
  | zero => simp [blockWord, C, cw]
  | succ m ih =>
    have ih' := ih (fun i hi => hlen i (by omega)) (fun i hi => hcnt i (by omega))
    have hL : (blockWord π σ' m).length = (blockWord π σ m).length := by
      rw [blockWord_length, blockWord_length]
      exact sum_congr rfl fun j hj => by rw [hlen j (by simp at hj; omega)]
    have hc := hcnt m (by omega)
    simp only [blockWord, C_concat, List.count_append, hL, hc]
    have hE : ∀ i ∈ range m, expE π σ (m + 1) i =
        expE π σ m i + ((π m).count true + (σ m).count true) := by
      intro i hi
      simp only [mem_range] at hi
      simp only [expE]
      rw [sum_Ico_succ_top (by omega)]
    have hEm : expE π σ (m + 1) m = 0 := by simp [expE]
    rw [sum_range_succ, sum_congr rfl fun i hi => by rw [hE i hi], hEm]
    have : ∑ i ∈ range m, (2 : ℤ) ^ posP π σ i *
          3 ^ (expE π σ m i + ((π m).count true + (σ m).count true)) * (C (σ i) - C (σ' i)) =
        3 ^ ((π m).count true + (σ m).count true) *
          (C (blockWord π σ m) - C (blockWord π σ' m)) := by
      rw [ih', mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_add]; ring
    rw [this, posP, ← blockWord_length]
    simp only [C, pow_add]
    ring

/-- **The difference depends only on the suffixes.** Two prefix families with the same lengths
and one-counts give the same `C(w) − C(w′)` for every pair of suffix families. -/
theorem prefix_cancellation_indep (π ρ σ σ' : ℕ → List Bool) (m : ℕ)
    (hπlen : ∀ i < m, (ρ i).length = (π i).length)
    (hπcnt : ∀ i < m, (ρ i).count true = (π i).count true)
    (hlen : ∀ i < m, (σ' i).length = (σ i).length)
    (hcnt : ∀ i < m, (σ' i).count true = (σ i).count true) :
    C (blockWord π σ m) - C (blockWord π σ' m) =
      C (blockWord ρ σ m) - C (blockWord ρ σ' m) := by
  rw [prefix_cancellation π σ σ' m hlen hcnt, prefix_cancellation ρ σ σ' m hlen hcnt]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  have hP : posP π σ i = posP ρ σ i := by
    simp only [posP]
    rw [hπlen i hi]
    congr 1
    exact sum_congr rfl fun j hj => by rw [hπlen j (by simp at hj; omega)]
  have hE : expE π σ m i = expE ρ σ m i := by
    simp only [expE]
    exact sum_congr rfl fun j hj => by rw [hπcnt j (by simp at hj; omega)]
  rw [hP, hE]

/-! ## 5. Counting the differences, and the combined collision floor -/

/-- The value `Σ_{i<m} 2^{P_i}3^{E_i} t_i` attached to a vector `t` of suffix differences. -/
def diffVal (π σ : ℕ → List Bool) (m : ℕ) (t : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, (2 : ℤ) ^ posP π σ i * 3 ^ expE π σ m i * t i

theorem prefix_cancellation_fin (π σ σ' : ℕ → List Bool) (m : ℕ)
    (hlen : ∀ i < m, (σ' i).length = (σ i).length)
    (hcnt : ∀ i < m, (σ' i).count true = (σ i).count true) :
    C (blockWord π σ m) - C (blockWord π σ' m) =
      diffVal π σ m (fun i => C (σ i) - C (σ' i)) := by
  rw [prefix_cancellation π σ σ' m hlen hcnt, diffVal,
    ← Fin.sum_univ_eq_sum_range (fun i => (2 : ℤ) ^ posP π σ i * 3 ^ expE π σ m i *
      (C (σ i) - C (σ' i))) m]

/-- `P_i` and `E_i` see the suffixes only through their lengths and one-counts. -/
theorem diffVal_congr (π σ τ : ℕ → List Bool) (m : ℕ)
    (hl : ∀ i < m, (τ i).length = (σ i).length)
    (hc : ∀ i < m, (τ i).count true = (σ i).count true) (t : Fin m → ℤ) :
    diffVal π τ m t = diffVal π σ m t := by
  refine sum_congr rfl fun i _ => ?_
  have hP : posP π τ i = posP π σ i := by
    simp only [posP]; congr 1
    exact sum_congr rfl fun j hj => by rw [hl j (by simp at hj; omega)]
  have hE : expE π τ m i = expE π σ m i := by
    simp only [expE]
    exact sum_congr rfl fun j hj => by rw [hc j (by simp at hj; omega)]
  rw [hP, hE]

/-- **At most `(2Y+1)^m` differences.** Fix prefixes `π` and a reference suffix family `σ`
(only its lengths and one-counts enter). For any finite family `F` of suffix pairs
`(s, s′)` with `|s_i| = |s′_i| = |σ_i|`, `a(s_i) = a(s′_i) = a(σ_i)` and
`|C(s_i) − C(s′_i)| ≤ Y`, the differences `C(w) − C(w′)` take at most `(2Y+1)^m` values. -/
theorem card_diff_image_le {ι : Type*} (F : Finset ι) (s s' : ι → ℕ → List Bool)
    (π σ : ℕ → List Bool) (m Y : ℕ)
    (hsl : ∀ k ∈ F, ∀ i < m, (s k i).length = (σ i).length ∧ (s' k i).length = (σ i).length)
    (hsc : ∀ k ∈ F, ∀ i < m,
      (s k i).count true = (σ i).count true ∧ (s' k i).count true = (σ i).count true)
    (hY : ∀ k ∈ F, ∀ i < m, |C (s k i) - C (s' k i)| ≤ Y) :
    (F.image (fun k => C (blockWord π (s k) m) - C (blockWord π (s' k) m))).card ≤
      (2 * Y + 1) ^ m := by
  classical
  let T : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Icc (-(Y : ℤ)) Y
  have hsub : F.image (fun k => C (blockWord π (s k) m) - C (blockWord π (s' k) m)) ⊆
      T.image (diffVal π σ m) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨fun i => C (s k i) - C (s' k i), ?_, ?_⟩
    · simp only [T, Fintype.mem_piFinset, mem_Icc]
      intro i
      exact abs_le.mp (hY k hk i i.2)
    · rw [prefix_cancellation_fin π (s k) (s' k) m
        (fun i hi => ((hsl k hk i hi).2).trans (hsl k hk i hi).1.symm)
        (fun i hi => ((hsc k hk i hi).2).trans (hsc k hk i hi).1.symm)]
      exact (diffVal_congr π σ (s k) m (fun i hi => (hsl k hk i hi).1)
        (fun i hi => (hsc k hk i hi).1) _).symm
  calc _ ≤ (T.image (diffVal π σ m)).card := card_le_card hsub
    _ ≤ T.card := card_image_le
    _ = (2 * Y + 1) ^ m := by
      simp only [T, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
      congr 1; omega

/-- **The finite collision floor of Theorem C.** With `F`, `s`, `s′` as in `card_diff_image_le`,
and `c(x) = #{k ∈ F : C(w_k) − C(w′_k) = x}`, for every real `κ ≥ 1`
`|F|^κ / (2Y+1)^{m(κ−1)} ≤ Σ_x c(x)^κ`. -/
theorem holder_collision_blocks {ι : Type*} (F : Finset ι) (s s' : ι → ℕ → List Bool)
    (π σ : ℕ → List Bool) (m Y : ℕ)
    (hsl : ∀ k ∈ F, ∀ i < m, (s k i).length = (σ i).length ∧ (s' k i).length = (σ i).length)
    (hsc : ∀ k ∈ F, ∀ i < m,
      (s k i).count true = (σ i).count true ∧ (s' k i).count true = (σ i).count true)
    (hY : ∀ k ∈ F, ∀ i < m, |C (s k i) - C (s' k i)| ≤ Y) {κ : ℝ} (hκ : 1 ≤ κ) :
    (F.card : ℝ) ^ κ / (((2 * Y + 1) ^ m : ℕ) : ℝ) ^ (κ - 1) ≤
      ∑ x ∈ F.image (fun k => C (blockWord π (s k) m) - C (blockWord π (s' k) m)),
        ((F.filter (fun k => C (blockWord π (s k) m) - C (blockWord π (s' k) m) = x)).card
          : ℝ) ^ κ := by
  classical
  refine le_trans ?_ (holder_collision F _ hκ)
  have hκ0 : 0 < κ := by linarith
  rcases F.eq_empty_or_nonempty with hF | hF
  · subst hF; simp [Real.zero_rpow hκ0.ne']
  have hD : (0 : ℝ) < (F.image (fun k => C (blockWord π (s k) m) -
      C (blockWord π (s' k) m))).card := by exact_mod_cast (hF.image _).card_pos
  have hle := card_diff_image_le F s s' π σ m Y hsl hsc hY
  apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hD _)
  exact Real.rpow_le_rpow hD.le (by exact_mod_cast hle) (by linarith)

end CollatzConjecture.Ledger.ConcatCollisionFloor
