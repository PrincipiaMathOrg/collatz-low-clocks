import Mathlib
import Collatz.Community.Ledger.CarryPhaseLattice

/-!
# Carry one-step bound (annealed-ld Lemma 2) and the worst-path majorant (Theorem D, majorant form)

Badness at depth `k` (ternary-runs, annealed-ld): a phase `x` is *bad at depth k* if
`‖x‖ < 3^{-k}`, i.e. `x` lies within `3^{-k}` of an integer.

* `bad_digit_unique` (annealed-ld Lemma 2, general form): if `s < k`, then for every
  `γ ∈ ℚ` at most one digit `d ∈ [0, 3^s)` makes `4(γ + d)/3^s` bad at depth `k`.
  (So for the walk steps `s ∈ {0,1,2}` every `k ≥ 3` works.)
* `card_bad_digits_le_one`: the same as a `Finset` count.
* `one_step_mass_le`: hence `¼·#₀ + ½·#₁/3 + ¼·#₂/9 ≤ 4/9` (the uniform bound `q(γ) ≤ 4/9`);
  `half_all_bad`: it is attained at `γ = ½` for every `k`.
* `k_two_fails`: the hypothesis is sharp: `k = 2, s = 2, γ = 1/8` has two bad digits `0, 2`.
* `child_bad_iff`: on the landed phase lattice, the child `(L−2, m+s)` is bad iff
  `4(β′ + d)/3^s` is bad (via `CarryPhaseLattice.phase_step_canonical`).
* `majorant_le` / `theoremD_majorant` (annealed-ld Theorem D, majorant form): for any
  nonnegative `G` on the `(i, j)` lattice with `G ≤ 1` on the base row and
  `G i j ≤ ¼ G(i+1,j) + ½ c(i,j) G(i+1,j+1) + ¼ G(i+1,j+2)`, `c ≤ 1`, `c ≤ c₀` at good
  nodes: `G 0 0 ≤ ((1+c₀)/2)^{g₀}` whenever every path has `≥ g₀` good nodes.
  `abs_cos_le_of_good`: at a good node `|cos πβ| ≤ cos(π/3^k)`, which gives `c₀ = cos(π/3^k)`.
  The link `|g_n(ξ)| ≤ G` (carry-bit Lemma 4, two-step merge) is NOT formalised here.
-/

namespace CollatzConjecture.CarryOneStep

open CollatzConjecture.CarryPhaseLattice

/-- Bad at depth `k`: within `3^{-k}` of an integer. -/
def Bad (k : ℕ) (x : ℚ) : Prop := ∃ q : ℤ, |x - q| < 1 / 3 ^ k

theorem bad_add_int (k : ℕ) (x : ℚ) (z : ℤ) : Bad k (x + z) ↔ Bad k x := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q - z, by push_cast; rwa [show x - ((q : ℚ) - z) = x + z - q by ring]⟩
  · rintro ⟨q, hq⟩
    exact ⟨q + z, by push_cast; rwa [show x + z - ((q : ℚ) + z) = x - q by ring]⟩

theorem bad_fract_iff (k : ℕ) (x : ℚ) : Bad k (Int.fract x) ↔ Bad k x := by
  have h : x = Int.fract x + (⌊x⌋ : ℤ) := by rw [Int.fract]; ring
  conv_rhs => rw [h]
  exact (bad_add_int k _ _).symm

/-- annealed-ld Lemma 2: at most one fresh digit makes the child bad (needs `s < k`). -/
theorem bad_digit_unique {k s : ℕ} (hsk : s < k) (γ : ℚ) {d d' : ℤ}
    (hd0 : 0 ≤ d) (hd : d < 3 ^ s) (hd0' : 0 ≤ d') (hd' : d' < 3 ^ s)
    (hb : Bad k (4 * (γ + d) / 3 ^ s)) (hb' : Bad k (4 * (γ + d') / 3 ^ s)) : d = d' := by
  obtain ⟨q, hq⟩ := hb
  obtain ⟨q', hq'⟩ := hb'
  set N : ℤ := 4 * (d - d') - 3 ^ s * (q - q') with hN
  have h3s : (0 : ℚ) < 3 ^ s := by positivity
  have hNq : (N : ℚ) = 3 ^ s * ((4 * (γ + d) / 3 ^ s - q) - (4 * (γ + d') / 3 ^ s - q')) := by
    rw [hN]; push_cast; field_simp; ring
  have hk : (3 : ℚ) ^ k = 3 ^ s * 3 ^ (k - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hsk.le]
  have hks : (3 : ℚ) ≤ 3 ^ (k - s) := by
    calc (3 : ℚ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (k - s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have habs : |(N : ℚ)| < 1 := by
    rw [hNq, abs_mul, abs_of_pos h3s]
    have h1 : |(4 * (γ + d) / 3 ^ s - q) - (4 * (γ + d') / 3 ^ s - q')| < 2 / 3 ^ k := by
      calc _ ≤ |4 * (γ + d) / 3 ^ s - q| + |4 * (γ + d') / 3 ^ s - q'| := abs_sub _ _
        _ < 1 / 3 ^ k + 1 / 3 ^ k := add_lt_add hq hq'
        _ = 2 / 3 ^ k := by ring
    calc 3 ^ s * |_| < 3 ^ s * (2 / 3 ^ k) := mul_lt_mul_of_pos_left h1 h3s
      _ = 2 / 3 ^ (k - s) := by rw [hk]; field_simp
      _ ≤ 2 / 3 := by gcongr
      _ < 1 := by norm_num
  have hN0 : N = 0 := by
    have : |N| < 1 := by exact_mod_cast habs
    rw [abs_lt] at this; omega
  have hdvd : (3 : ℤ) ^ s ∣ 4 * (d - d') := ⟨q - q', by linarith⟩
  have hcop : IsCoprime ((3 : ℤ) ^ s) 4 :=
    IsCoprime.pow_left (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  have hdvd' : (3 : ℤ) ^ s ∣ d - d' := hcop.dvd_of_dvd_mul_left hdvd
  have : d - d' = 0 := Int.eq_zero_of_abs_lt_dvd hdvd' (by rw [abs_lt]; constructor <;> linarith)
  linarith

open Classical in
/-- Count form of Lemma 2. -/
theorem card_bad_digits_le_one {k s : ℕ} (hsk : s < k) (γ : ℚ) :
    ((Finset.Ico (0 : ℤ) ((3 : ℤ) ^ s)).filter (fun d : ℤ => Bad k (4 * (γ + d) / 3 ^ s))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
  exact bad_digit_unique hsk γ ha.1.1 ha.1.2 hb.1.1 hb.1.2 ha.2 hb.2

open Classical in
/-- Uniform one-step bound: with step law `(¼, ½, ¼)` and uniform fresh digits,
`P(child bad) ≤ 4/9` from every phase `γ`, for every `k ≥ 3`. -/
theorem one_step_mass_le {k : ℕ} (hk : 3 ≤ k) (γ : ℚ) :
    (1 / 4 : ℚ) * ((Finset.Ico (0 : ℤ) ((3 : ℤ) ^ 0)).filter
        (fun d : ℤ => Bad k (4 * (γ + d) / 3 ^ 0))).card
      + (1 / 2) * ((Finset.Ico (0 : ℤ) ((3 : ℤ) ^ 1)).filter
        (fun d : ℤ => Bad k (4 * (γ + d) / 3 ^ 1))).card / 3
      + (1 / 4) * ((Finset.Ico (0 : ℤ) ((3 : ℤ) ^ 2)).filter
        (fun d : ℤ => Bad k (4 * (γ + d) / 3 ^ 2))).card / 9 ≤ 4 / 9 := by
  have h0 : (((Finset.Ico (0 : ℤ) ((3 : ℤ) ^ 0)).filter
      (fun d : ℤ => Bad k (4 * (γ + d) / 3 ^ 0))).card : ℚ) ≤ 1 := by
    exact_mod_cast card_bad_digits_le_one (by omega) γ
  have h1 : (((Finset.Ico (0 : ℤ) ((3 : ℤ) ^ 1)).filter
      (fun d : ℤ => Bad k (4 * (γ + d) / 3 ^ 1))).card : ℚ) ≤ 1 := by
    exact_mod_cast card_bad_digits_le_one (by omega) γ
  have h2 : (((Finset.Ico (0 : ℤ) ((3 : ℤ) ^ 2)).filter
      (fun d : ℤ => Bad k (4 * (γ + d) / 3 ^ 2))).card : ℚ) ≤ 1 := by
    exact_mod_cast card_bad_digits_le_one (by omega) γ
  linarith

theorem bad_of_int (k : ℕ) (z : ℤ) : Bad k z := ⟨z, by simp⟩

/-- Sharpness of `4/9`: at `γ = ½`, each step `s = 0, 1, 2` has a bad digit (`0, 1, 4`),
for every depth `k`. -/
theorem half_all_bad (k : ℕ) :
    Bad k (4 * ((1 / 2 : ℚ) + (0 : ℤ)) / 3 ^ 0) ∧ Bad k (4 * ((1 / 2 : ℚ) + (1 : ℤ)) / 3 ^ 1) ∧
      Bad k (4 * ((1 / 2 : ℚ) + (4 : ℤ)) / 3 ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · convert bad_of_int k 2 using 1; norm_num

/-- Sharpness of `s < k`: at `k = s = 2`, `γ = 1/8`, both digits `0` and `2` are bad. -/
theorem k_two_fails :
    Bad 2 (4 * ((1 / 8 : ℚ) + (0 : ℤ)) / 3 ^ 2) ∧ Bad 2 (4 * ((1 / 8 : ℚ) + (2 : ℤ)) / 3 ^ 2) :=
  ⟨⟨0, by norm_num [abs_of_pos]⟩, ⟨1, by norm_num [abs_of_neg]⟩⟩

/-- On the landed phase lattice: the child is bad iff `4(β′ + d)/3^s` is bad. -/
theorem child_bad_iff {δ d : ℤ} {L m s k : ℕ} (hL : 2 ≤ L)
    (hd : (3 : ℤ) ^ (m + s) ∣
      δ + 2 ^ L * (((3 : ℤ) ^ m * resid δ L m - δ) / 2 ^ L + 3 ^ m * d)) :
    Bad k (phase δ (L - 2) (m + s)) ↔ Bad k (4 * (phase δ L m + d) / 3 ^ s) := by
  rw [phase_step_canonical hL hd, bad_fract_iff]

/-! ## Theorem D, majorant form -/

/-- Minimum, over the lattice paths of `r` nodes starting at `(i, j)` (steps `j ↦ j + s`,
`s ∈ {0,1,2}`), of the number of good nodes on the path. -/
def minGood (good : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, i, j => (if good i j then 1 else 0) +
      min (minGood good r (i + 1) j) (min (minGood good r (i + 1) (j + 1))
        (minGood good r (i + 1) (j + 2)))

theorem majorant_le (good : ℕ → ℕ → Bool) (G c : ℕ → ℕ → ℝ) (c₀ : ℝ) (I : ℕ)
    (hG : ∀ i j, 0 ≤ G i j) (hbase : ∀ j, G I j ≤ 1)
    (hrec : ∀ i j, i < I →
      G i j ≤ G (i + 1) j / 4 + c i j * G (i + 1) (j + 1) / 2 + G (i + 1) (j + 2) / 4)
    (hc1 : ∀ i j, c i j ≤ 1)
    (hgood : ∀ i j, good i j = true → c i j ≤ c₀) (hc₀0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1) :
    ∀ r i j, i + r = I → G i j ≤ ((1 + c₀) / 2) ^ minGood good r i j := by
  set ρ := (1 + c₀) / 2 with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρdef]; linarith
  intro r
  induction r with
  | zero => intro i j h; simp only [minGood, pow_zero]; rw [add_zero] at h; subst h; exact hbase j
  | succ r ih =>
    intro i j hij
    have hi : i < I := by omega
    have h' : i + 1 + r = I := by omega
    set μ := min (minGood good r (i + 1) j)
      (min (minGood good r (i + 1) (j + 1)) (minGood good r (i + 1) (j + 2))) with hμ
    have hmono : ∀ x, μ ≤ x → ρ ^ x ≤ ρ ^ μ := fun x hx => pow_le_pow_of_le_one hρ0 hρ1 hx
    have ha : G (i + 1) j ≤ ρ ^ μ := (ih _ _ h').trans (hmono _ (min_le_left _ _))
    have hb : G (i + 1) (j + 1) ≤ ρ ^ μ :=
      (ih _ _ h').trans (hmono _ ((min_le_right _ _).trans (min_le_left _ _)))
    have he : G (i + 1) (j + 2) ≤ ρ ^ μ :=
      (ih _ _ h').trans (hmono _ ((min_le_right _ _).trans (min_le_right _ _)))
    have hrec' := hrec i j hi
    by_cases hg : good i j = true
    · have hcb : c i j * G (i + 1) (j + 1) ≤ c₀ * ρ ^ μ :=
        mul_le_mul (hgood i j hg) hb (hG _ _) hc₀0
      have : minGood good (r + 1) i j = μ + 1 := by
        simp only [minGood, hg, ite_true, hμ]; ring
      rw [this, pow_succ]
      calc G i j ≤ ρ ^ μ / 4 + c₀ * ρ ^ μ / 2 + ρ ^ μ / 4 := by linarith
        _ = ρ ^ μ * ρ := by rw [hρdef]; ring
    · have hgf : good i j = false := by simpa using hg
      have : minGood good (r + 1) i j = μ := by
        simp only [minGood, hgf, Bool.false_eq_true, ite_false, zero_add, hμ]
      rw [this]
      have hcb : c i j * G (i + 1) (j + 1) ≤ ρ ^ μ :=
        (mul_le_of_le_one_left (hG _ _) (hc1 i j)).trans hb
      linarith

/-- annealed-ld Theorem D (majorant form): if every path of `I` nodes from the root has at
least `g₀` good nodes, then `G 0 0 ≤ ((1 + c₀)/2)^{g₀}`. -/
theorem theoremD_majorant (good : ℕ → ℕ → Bool) (G c : ℕ → ℕ → ℝ) (c₀ : ℝ) (I g₀ : ℕ)
    (hG : ∀ i j, 0 ≤ G i j) (hbase : ∀ j, G I j ≤ 1)
    (hrec : ∀ i j, i < I →
      G i j ≤ G (i + 1) j / 4 + c i j * G (i + 1) (j + 1) / 2 + G (i + 1) (j + 2) / 4)
    (hc1 : ∀ i j, c i j ≤ 1)
    (hgood : ∀ i j, good i j = true → c i j ≤ c₀) (hc₀0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1)
    (hpath : g₀ ≤ minGood good I 0 0) :
    G 0 0 ≤ ((1 + c₀) / 2) ^ g₀ :=
  (majorant_le good G c c₀ I hG hbase hrec hc1 hgood hc₀0 hc₀ I 0 0 (zero_add I)).trans
    (pow_le_pow_of_le_one (by positivity) (by linarith) hpath)

/-- At a good node (`β` not bad at depth `k`), `|cos πβ| ≤ cos(π/3^k)`. -/
theorem abs_cos_le_of_good {k : ℕ} {β : ℚ} (hβ : ¬ Bad k β) :
    |Real.cos (Real.pi * β)| ≤ Real.cos (Real.pi / 3 ^ k) := by
  set z : ℤ := round β
  set y : ℚ := β - z
  have hy : |y| ≤ 1 / 2 := abs_sub_round β
  have hyk : 1 / 3 ^ k ≤ |y| := by
    by_contra h; exact hβ ⟨z, lt_of_not_ge h⟩
  have hcos : |Real.cos (Real.pi * β)| = Real.cos (Real.pi * |(y : ℝ)|) := by
    have : Real.pi * (β : ℝ) = Real.pi * y + z * Real.pi := by
      simp only [y]; push_cast; ring
    rw [this, Real.cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    rw [← Real.cos_abs (Real.pi * y), abs_mul, abs_of_pos Real.pi_pos]
    exact abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by
      nlinarith [Real.pi_pos, abs_nonneg (y : ℝ)]) (by
      have : |(y : ℝ)| ≤ 1 / 2 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hy; push_cast at h; exact h
      nlinarith [Real.pi_pos]))
  rw [hcos]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · have : |(y : ℝ)| ≤ 1 / 2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hy; push_cast at h; exact h
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) / 3 ^ k ≤ |(y : ℝ)| := by
      have h := (Rat.cast_le (K := ℝ)).mpr hyk; push_cast at h; exact h
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left this Real.pi_pos.le

end CollatzConjecture.CarryOneStep

#print axioms CollatzConjecture.CarryOneStep.bad_digit_unique
#print axioms CollatzConjecture.CarryOneStep.card_bad_digits_le_one
#print axioms CollatzConjecture.CarryOneStep.one_step_mass_le
#print axioms CollatzConjecture.CarryOneStep.half_all_bad
#print axioms CollatzConjecture.CarryOneStep.k_two_fails
#print axioms CollatzConjecture.CarryOneStep.child_bad_iff
#print axioms CollatzConjecture.CarryOneStep.theoremD_majorant
#print axioms CollatzConjecture.CarryOneStep.abs_cos_le_of_good
