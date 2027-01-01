import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.LinearCombination

/-!
# Exact transfer recursion for the ball excess `F_s^H(ξ)`

Part lean-bc0cb43d0d6f, from n-6fbd9fbe71 sections 1-2 (notation of n-13a279de19).

The random variable `A ∈ ℤ₃` satisfies `A = (1 + 3A*)/2^I` with first shift `I ≥ 1` of law
`α_I = (1/4)(3/4)^(I-1)` and `A*` an independent copy. Its law modulo `3^n` is the finite-level
recursion `μ` (`μ 0 = 1` on `ZMod 1`), which is how it is defined here. No measure on `ℤ₃` is
needed: every statement of the note is about the probabilities of balls `ξ + 3^n ℤ₃`. Indices are
shifted by one: `α i` is the weight of shift `i + 1`, and `I`, `J` below index the shifts
`I + 1`, `J + 1`. `D^H = 2^H A - A'` with `A'` an independent copy, `pD n H ξ = P(D^H ≡ ξ mod 3^n)`,
and `2^H` is the unit power in `ZMod (3^n)` for every integer `H`.

* `pD_succ` (section 1, one level): `p_{n+1}(ξ) = ∑_{I,J} α_I α_J [cond] p_n^{H+J-I}(ξ')` with
  `x = 2^J ξ - 2^(H+J-I) + 1`, `cond : 3 ∣ x` and `ξ' = x / 3`. This is the conditioning on the
  first shifts. The algebra is `branch_eq_iff`, after multiplying by the unit `2^J`.
* `sum_μ`, `sum_pD`, `pD_le_one`: total masses are `1`.
* `red_xval`, `dvd_val_red`, `red_next`: the condition and `ξ'` are compatible with reduction
  `3^(n+2) → 3^(n+1)` ("same cond, one scale down").
* `F_succ` (**transfer recursion**, every `s ≥ 3`): `F m H ξ = F_{m+2}^H(ξ)
  = (3/2) p_{m+1}(ξ) - (1/2) p_m(ξ)` satisfies
  `F_s^H(ξ) = ∑_{I,J} α_I α_J [cond] F_{s-1}^{H+J-I}(ξ')` exactly.
* `cond_iff_of_not_dvd`, `cond_iff_of_dvd` (section 2(a), (b)): at `ξ = -w` the condition is the
  mod-3 condition `w 2^J ≡ 2 ∧ 2^(H+J-I) ≡ 2` if `3 ∤ w`, and `H + J - I` even if `3 ∣ w`.
  It holds at every level.
* `diagonal_exclusion` (section 2(c)): `H` even and `3 ∤ w` exclude `I = J`. `successor_odd`:
  then every contributing successor has `H' = H + J - I` odd.
* `cond_main`, `condProb_main`: for `H` even and `w = 1`, `cond ⇔ J + 1` odd and `I + 1` even,
  and `P(cond) = (3/7)(4/7) = 12/49`.
* `hasSum_even_index`, `hasSum_odd_index`, `hasSum_diag_even_index`, `hasSum_diag_odd_index`:
  `P(shift odd) = 4/7`, `P(shift even) = 3/7`, and diagonal weights `16/175`, `9/175`.
* `zero_avoid`, `next_ne_zero` (section 2(d) at finite levels): at `ξ = -w`, `w ≥ 1`, the
  successor is not the maximal state `ξ' = 0` modulo `3^n` once
  `3^(n+1) > 2^(J+1+|H+J-I|) w + 1`.

Not covered here: the ratio form with `B_s`, the sup-norm barrier `7 · 12/49 = 12/7` (arithmetic
only), the numerics, and the open problem `R_s(H,-w) → 0`.
-/

namespace CollatzConjecture.BallExcessTransfer

open Finset

instance (n : ℕ) : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩

/-- Real weight of first shift `i + 1`: `αR i = (1/4)(3/4)^i`. -/
noncomputable def αR (i : ℕ) : ℝ := 4⁻¹ * (3 / 4) ^ i

/-- The same weight in `ENNReal`. -/
noncomputable def α (i : ℕ) : ENNReal := ENNReal.ofReal (αR i)

/-- The unit `2` of `ZMod (3^n)`. -/
def two (n : ℕ) : (ZMod (3 ^ n))ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right n (by decide))

/-- `2^H` in `ZMod (3^n)` for an integer `H`. -/
def tw (n : ℕ) (H : ℤ) : ZMod (3 ^ n) := ((two n ^ H : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))

/-- Lift by value from level `n` to level `n + 1`. -/
def lift {n : ℕ} (b : ZMod (3 ^ n)) : ZMod (3 ^ (n + 1)) := (b.val : ZMod (3 ^ (n + 1)))

/-- The law of `A` modulo `3^n`. -/
noncomputable def μ : (n : ℕ) → ZMod (3 ^ n) → ENNReal
  | 0, _ => 1
  | n + 1, a => ∑' i : ℕ, α i * ∑ b : ZMod (3 ^ n),
      if tw (n + 1) ((i : ℤ) + 1) * a = 1 + 3 * lift b then μ n b else 0

/-- One branch of `μ (n + 1)`: the law of `(1 + 3A*)/2^(i+1)` modulo `3^(n+1)`. -/
noncomputable def ν (n i : ℕ) (a : ZMod (3 ^ (n + 1))) : ENNReal :=
  ∑ b : ZMod (3 ^ n), if tw (n + 1) ((i : ℤ) + 1) * a = 1 + 3 * lift b then μ n b else 0

theorem μ_succ (n : ℕ) (a : ZMod (3 ^ (n + 1))) : μ (n + 1) a = ∑' i, α i * ν n i a := rfl

/-- `pD n H ξ = P(2^H A - A' ≡ ξ mod 3^n)`. -/
noncomputable def pD (n : ℕ) (H : ℤ) (ξ : ZMod (3 ^ n)) : ENNReal :=
  ∑ a : ZMod (3 ^ n), ∑ a' : ZMod (3 ^ n), if tw n H * a - a' = ξ then μ n a * μ n a' else 0

/-- `x = 2^J ξ - 2^(H+J-I) + 1` (shifts `I + 1`, `J + 1`). -/
def xval (n : ℕ) (H : ℤ) (I J : ℕ) (ξ : ZMod (3 ^ (n + 1))) : ZMod (3 ^ (n + 1)) :=
  tw (n + 1) ((J : ℤ) + 1) * ξ - tw (n + 1) (H + J - I) + 1

/-- The successor state `ξ' = x / 3` at level `n`. -/
def next (n : ℕ) (H : ℤ) (I J : ℕ) (ξ : ZMod (3 ^ (n + 1))) : ZMod (3 ^ n) :=
  (((xval n H I J ξ).val / 3 : ℕ) : ZMod (3 ^ n))

/-! ## Algebra in `ZMod (3^n)` -/

theorem tw_add (n : ℕ) (a b : ℤ) : tw n (a + b) = tw n a * tw n b := by
  simp [tw, zpow_add]

theorem tw_zero (n : ℕ) : tw n 0 = 1 := by simp [tw]

theorem tw_mul_tw_neg (n : ℕ) (a : ℤ) : tw n a * tw n (-a) = 1 := by
  rw [← tw_add, add_neg_cancel, tw_zero]

/-- Reduction from level `n + 1` to level `n`. -/
def red (n : ℕ) : ZMod (3 ^ (n + 1)) →+* ZMod (3 ^ n) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n))

theorem red_tw (n : ℕ) (H : ℤ) : red n (tw (n + 1) H) = tw n H := by
  have hu : Units.map (red n).toMonoidHom (two (n + 1)) = two n := by
    ext
    show red n ((2 : ℕ) : ZMod (3 ^ (n + 1))) = ((2 : ℕ) : ZMod (3 ^ n))
    exact map_natCast (red n) 2
  have := congrArg (fun u : (ZMod (3 ^ n))ˣ => (u : ZMod (3 ^ n)))
    (map_zpow (Units.map (red n).toMonoidHom) (two (n + 1)) H)
  simp only [hu] at this
  exact this

theorem red_lift (n : ℕ) (b : ZMod (3 ^ n)) : red n (lift b) = b := by
  unfold lift
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem red_eq_natCast (n : ℕ) (y : ZMod (3 ^ (n + 1))) : red n y = (y.val : ZMod (3 ^ n)) := by
  rw [ZMod.natCast_val]
  rfl

/-- `3 y = x` at level `n + 1` iff `3 ∣ x` and `y ≡ x / 3` at level `n`. -/
theorem three_mul_eq_iff (n : ℕ) (y x : ZMod (3 ^ (n + 1))) :
    3 * y = x ↔ 3 ∣ x.val ∧ red n y = ((x.val / 3 : ℕ) : ZMod (3 ^ n)) := by
  have hx : x.val < 3 * 3 ^ n := by rw [← pow_succ']; exact ZMod.val_lt x
  have key : ∀ v : ℕ, 3 * v % 3 ^ (n + 1) = 3 * (v % 3 ^ n) := fun v => by
    rw [pow_succ', Nat.mul_mod_mul_left]
  rw [red_eq_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt
    (show x.val / 3 < 3 ^ n by omega)]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_mul, show (3 : ZMod (3 ^ (n + 1))).val = 3 % 3 ^ (n + 1) from
      ZMod.val_natCast _ 3, Nat.mod_mul_mod, key] at hv
    omega
  · rintro ⟨hd, he⟩
    apply ZMod.val_injective
    rw [ZMod.val_mul, show (3 : ZMod (3 ^ (n + 1))).val = 3 % 3 ^ (n + 1) from
      ZMod.val_natCast _ 3, Nat.mod_mul_mod, key]
    omega

/-- The defining condition of `μ` solved for `a`. -/
theorem shift_eq_iff (n : ℕ) (i : ℕ) (a c : ZMod (3 ^ (n + 1))) :
    tw (n + 1) ((i : ℤ) + 1) * a = c ↔ a = tw (n + 1) (-((i : ℤ) + 1)) * c := by
  constructor
  · rintro rfl
    rw [← mul_assoc, mul_comm (tw _ _), tw_mul_tw_neg, one_mul]
  · rintro rfl
    rw [← mul_assoc, tw_mul_tw_neg, one_mul]

/-- The branch point `a = 2^(-(I+1)) (1 + 3 b)`. -/
def branch (n : ℕ) (i : ℕ) (b : ZMod (3 ^ n)) : ZMod (3 ^ (n + 1)) :=
  tw (n + 1) (-((i : ℤ) + 1)) * (1 + 3 * lift b)

/-- **Key identity.** `2^H a - a' = ξ` for the branch points of `b`, `b'` iff the condition holds
and `2^(H+J-I) b - b' = ξ'` one level down. -/
theorem branch_eq_iff (n : ℕ) (H : ℤ) (I J : ℕ) (ξ : ZMod (3 ^ (n + 1)))
    (b b' : ZMod (3 ^ n)) :
    tw (n + 1) H * branch n I b - branch n J b' = ξ ↔
      3 ∣ (xval n H I J ξ).val ∧ tw n (H + J - I) * b - b' = next n H I J ξ := by
  have hJ : tw (n + 1) ((J : ℤ) + 1) * tw (n + 1) (-((J : ℤ) + 1)) = 1 := tw_mul_tw_neg _ _
  have hK : tw (n + 1) ((J : ℤ) + 1) * tw (n + 1) H * tw (n + 1) (-((I : ℤ) + 1)) =
      tw (n + 1) (H + J - I) := by
    rw [← tw_add, ← tw_add]
    congr 1
    ring
  -- multiply by the unit `2^(J+1)`
  have step1 : tw (n + 1) H * branch n I b - branch n J b' = ξ ↔
      3 * (tw (n + 1) (H + J - I) * lift b - lift b') = xval n H I J ξ := by
    constructor
    · intro h
      rw [← h]
      unfold xval branch
      linear_combination (1 + 3 * lift b') * hJ - (1 + 3 * lift b) * hK
    · intro h
      have hu : IsUnit (tw (n + 1) ((J : ℤ) + 1)) := by
        exact (two (n + 1) ^ ((J : ℤ) + 1)).isUnit
      apply hu.mul_left_cancel
      unfold xval at h
      unfold branch
      linear_combination h - (1 + 3 * lift b') * hJ + (1 + 3 * lift b) * hK
  rw [step1, three_mul_eq_iff]
  simp only [map_sub, map_mul, red_tw, red_lift, next]

/-! ## The transfer recursion for `pD` -/

theorem sum_tsum_comm {ι : Type*} [Fintype ι] (f : ι → ℕ → ENNReal) :
    ∑ i, ∑' k, f i k = ∑' k, ∑ i, f i k :=
  (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm

/-- Summing over `a` against the branch indicator picks the branch point. -/
theorem sum_branch (n i : ℕ) (g : ZMod (3 ^ (n + 1)) → ENNReal) :
    ∑ a : ZMod (3 ^ (n + 1)), ν n i a * g a = ∑ b : ZMod (3 ^ n), μ n b * g (branch n i b) := by
  unfold ν
  simp_rw [shift_eq_iff, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_ite_eq']
  · simp [branch]

/-- **Transfer recursion for `p`** (n-6fbd9fbe71 section 1, one level):
`P(D^H ≡ ξ mod 3^(n+1)) = ∑_{I,J ≥ 1, cond} α_I α_J P(D^(H+J-I) ≡ ξ' mod 3^n)`. -/
theorem pD_succ (n : ℕ) (H : ℤ) (ξ : ZMod (3 ^ (n + 1))) :
    pD (n + 1) H ξ = ∑' I : ℕ, ∑' J : ℕ, α I * α J *
      (if 3 ∣ (xval n H I J ξ).val then pD n (H + J - I) (next n H I J ξ) else 0) := by
  have hG : ∀ I J : ℕ, ∑ a : ZMod (3 ^ (n + 1)), ∑ a' : ZMod (3 ^ (n + 1)),
      (if tw (n + 1) H * a - a' = ξ then ν n I a * ν n J a' else 0) =
      if 3 ∣ (xval n H I J ξ).val then pD n (H + J - I) (next n H I J ξ) else 0 := by
    intro I J
    have h1 : ∀ a : ZMod (3 ^ (n + 1)), ∑ a' : ZMod (3 ^ (n + 1)),
        (if tw (n + 1) H * a - a' = ξ then ν n I a * ν n J a' else 0) =
        ν n I a * ∑ a', ν n J a' * (if tw (n + 1) H * a - a' = ξ then (1 : ENNReal) else 0) := by
      intro a
      rw [mul_sum]
      apply sum_congr rfl
      intro a' _
      split_ifs <;> simp
    simp_rw [h1]
    rw [sum_branch]
    have h2 : ∀ b : ZMod (3 ^ n), ∑ a', ν n J a' *
        (if tw (n + 1) H * branch n I b - a' = ξ then (1 : ENNReal) else 0) =
        ∑ b', μ n b' * (if tw (n + 1) H * branch n I b - branch n J b' = ξ then 1 else 0) :=
      fun b => sum_branch n J (fun a' => if tw (n + 1) H * branch n I b - a' = ξ then 1 else 0)
    simp_rw [h2, branch_eq_iff]
    split_ifs with hc
    · simp only [hc, true_and]
      unfold pD
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro b' _
      split_ifs <;> simp
    · simp [hc]
  have h3 : ∀ a a' : ZMod (3 ^ (n + 1)),
      (if tw (n + 1) H * a - a' = ξ then
        (∑' I, α I * ν n I a) * (∑' J, α J * ν n J a') else 0) =
      ∑' I, ∑' J, α I * α J * (if tw (n + 1) H * a - a' = ξ then ν n I a * ν n J a' else 0) := by
    intro a a'
    split_ifs
    · rw [← ENNReal.tsum_mul_right]
      congr 1
      ext I
      rw [← ENNReal.tsum_mul_left]
      congr 1
      ext J
      ring
    · simp
  conv_lhs => unfold pD
  simp_rw [μ_succ, h3, sum_tsum_comm, ← mul_sum, hG]

/-! ## Weights and total masses -/

theorem αR_nonneg (i : ℕ) : 0 ≤ αR i := by unfold αR; positivity

theorem hasSum_αR : HasSum αR 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (4⁻¹ : ℝ)
  rw [show (4⁻¹ : ℝ) * (1 - 3 / 4)⁻¹ = 1 by norm_num] at h
  exact h

theorem tsum_α : ∑' i, α i = 1 := by
  unfold α
  rw [← ENNReal.ofReal_tsum_of_nonneg αR_nonneg hasSum_αR.summable, hasSum_αR.tsum_eq,
    ENNReal.ofReal_one]

theorem α_ne_top (i : ℕ) : α i ≠ ⊤ := ENNReal.ofReal_ne_top

theorem sum_μ (n : ℕ) : ∑ a, μ n a = 1 := by
  induction n with
  | zero => simp [μ]
  | succ n ih =>
    simp_rw [μ_succ]
    rw [sum_tsum_comm]
    simp_rw [← mul_sum]
    have h : ∀ i, ∑ a, ν n i a = 1 := fun i => by
      have := sum_branch n i (fun _ => 1)
      simp only [mul_one] at this
      rw [this, ih]
    simp_rw [h, mul_one, tsum_α]

theorem sum_pD (n : ℕ) (H : ℤ) : ∑ ξ, pD n H ξ = 1 := by
  unfold pD
  calc ∑ ξ : ZMod (3 ^ n), ∑ a : ZMod (3 ^ n), ∑ a' : ZMod (3 ^ n),
        (if tw n H * a - a' = ξ then μ n a * μ n a' else 0)
      = ∑ a : ZMod (3 ^ n), ∑ a' : ZMod (3 ^ n), ∑ ξ : ZMod (3 ^ n),
        (if tw n H * a - a' = ξ then μ n a * μ n a' else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
    _ = ∑ a : ZMod (3 ^ n), ∑ a' : ZMod (3 ^ n), μ n a * μ n a' := by
        simp [sum_ite_eq]
    _ = 1 := by rw [← sum_mul_sum, sum_μ, one_mul]

theorem pD_le_one (n : ℕ) (H : ℤ) (ξ : ZMod (3 ^ n)) : pD n H ξ ≤ 1 := by
  rw [← sum_pD n H]
  exact single_le_sum (fun _ _ => zero_le) (mem_univ ξ)

/-! ## Compatibility of the condition and of `ξ'` with reduction -/

theorem red_xval (m : ℕ) (H : ℤ) (I J : ℕ) (ξ : ZMod (3 ^ (m + 1 + 1))) :
    red (m + 1) (xval (m + 1) H I J ξ) = xval m H I J (red (m + 1) ξ) := by
  unfold xval
  simp only [map_add, map_sub, map_mul, map_one, red_tw]

theorem dvd_val_red (m : ℕ) (x : ZMod (3 ^ (m + 1 + 1))) :
    3 ∣ (red (m + 1) x).val ↔ 3 ∣ x.val := by
  rw [red_eq_natCast, ZMod.val_natCast]
  exact Nat.dvd_mod_iff (dvd_pow_self 3 (Nat.succ_ne_zero m))

theorem red_next (m : ℕ) (H : ℤ) (I J : ℕ) (ξ : ZMod (3 ^ (m + 1 + 1))) :
    red m (next (m + 1) H I J ξ) = next m H I J (red (m + 1) ξ) := by
  have key : ∀ v : ℕ, v % 3 ^ (m + 1) / 3 = v / 3 % 3 ^ m := fun v => by
    rw [pow_succ', Nat.mod_mul_right_div_self]
  unfold next
  rw [map_natCast, ← red_xval, red_eq_natCast (m + 1), ZMod.val_natCast, key, ZMod.natCast_mod]

/-! ## The ball excess `F` and its transfer recursion -/

/-- `F m H ξ = F_{m+2}^H(ξ) = (3/2) p_{m+1}(ξ) - (1/2) p_m(ξ)` for `D^H`. -/
noncomputable def F (m : ℕ) (H : ℤ) (ξ : ZMod (3 ^ (m + 1))) : ℝ :=
  3 / 2 * (pD (m + 1) H ξ).toReal - 1 / 2 * (pD m H (red m ξ)).toReal

theorem toReal_tsum2 (f : ℕ → ℕ → ENNReal) (hf : ∀ I J, f I J ≤ α I * α J) :
    (∑' I, ∑' J, f I J).toReal = ∑' I, ∑' J, (f I J).toReal ∧
      Summable (fun I => ∑' J, (f I J).toReal) ∧ ∀ I, Summable (fun J => (f I J).toReal) := by
  have h1 : ∀ I, ∑' J, f I J ≤ α I := fun I => calc
    ∑' J, f I J ≤ ∑' J, α I * α J := tsum_le_tsum (hf I)
    _ = α I := by rw [ENNReal.tsum_mul_left, tsum_α, mul_one]
  have h2 : ∑' I, ∑' J, f I J ≤ 1 := (tsum_le_tsum h1).trans tsum_α.le
  have hI : ∀ I, ∑' J, f I J ≠ ⊤ := fun I => ne_top_of_le_ne_top (α_ne_top I) (h1 I)
  have hIJ : ∀ I J, f I J ≠ ⊤ := fun I J =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (α_ne_top I) (α_ne_top J)) (hf I J)
  have he : (fun I => ∑' J, (f I J).toReal) = fun I => (∑' J, f I J).toReal := by
    ext I
    rw [ENNReal.tsum_toReal_eq (hIJ I)]
  refine ⟨?_, ?_, fun I => ENNReal.summable_toReal (hI I)⟩
  · rw [ENNReal.tsum_toReal_eq hI, he]
  · rw [he]
    exact ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h2)

theorem toReal_combo (c : ℕ → ℕ → Prop) [∀ I J, Decidable (c I J)] (p q : ℕ → ℕ → ENNReal)
    (hp : ∀ I J, p I J ≤ 1) (hq : ∀ I J, q I J ≤ 1) :
    3 / 2 * (∑' I, ∑' J, α I * α J * (if c I J then p I J else 0)).toReal -
        1 / 2 * (∑' I, ∑' J, α I * α J * (if c I J then q I J else 0)).toReal =
      ∑' I, ∑' J, αR I * αR J *
        (if c I J then 3 / 2 * (p I J).toReal - 1 / 2 * (q I J).toReal else 0) := by
  have hb : ∀ r : ℕ → ℕ → ENNReal, (∀ I J, r I J ≤ 1) → ∀ I J,
      α I * α J * (if c I J then r I J else 0) ≤ α I * α J := by
    intro r hr I J
    apply mul_le_of_le_one_right zero_le
    split_ifs
    · exact hr I J
    · exact zero_le_one
  obtain ⟨ep, sp, sp'⟩ := toReal_tsum2 _ (hb p hp)
  obtain ⟨eq, sq, sq'⟩ := toReal_tsum2 _ (hb q hq)
  rw [ep, eq, ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub (sp.mul_left _) (sq.mul_left _)]
  congr 1
  ext I
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_sub ((sp' I).mul_left _) ((sq' I).mul_left _)]
  congr 1
  ext J
  have hI : (α I).toReal = αR I := ENNReal.toReal_ofReal (αR_nonneg I)
  have hJ : (α J).toReal = αR J := ENNReal.toReal_ofReal (αR_nonneg J)
  split_ifs
  · simp only [ENNReal.toReal_mul, hI, hJ]
    ring
  · simp

/-- **Transfer recursion** (n-6fbd9fbe71 section 1, every level `s = m + 3 ≥ 3`):
`F_s^H(ξ) = ∑_{I,J, cond} α_I α_J F_{s-1}^{H+J-I}(ξ')` with `ξ' = (2^J ξ - 2^(H+J-I) + 1)/3`
and `cond : 3 ∣ 2^J ξ - 2^(H+J-I) + 1`. -/
theorem F_succ (m : ℕ) (H : ℤ) (ξ : ZMod (3 ^ (m + 1 + 1))) :
    F (m + 1) H ξ = ∑' I : ℕ, ∑' J : ℕ, αR I * αR J *
      (if 3 ∣ (xval (m + 1) H I J ξ).val then F m (H + J - I) (next (m + 1) H I J ξ) else 0) := by
  unfold F
  rw [pD_succ (m + 1) H ξ, pD_succ m H (red (m + 1) ξ)]
  simp_rw [← red_next, ← red_xval, dvd_val_red]
  exact toReal_combo (fun I J => 3 ∣ (xval (m + 1) H I J ξ).val)
    (fun I J => pD (m + 1) (H + J - I) (next (m + 1) H I J ξ))
    (fun I J => pD m (H + J - I) (red m (next (m + 1) H I J ξ)))
    (fun _ _ => pD_le_one _ _ _) (fun _ _ => pD_le_one _ _ _)

/-! ## The condition modulo 3 at integer states `ξ = -w` (n-6fbd9fbe71 section 2) -/

/-- Reduction modulo 3. -/
def r3 (n : ℕ) : ZMod (3 ^ (n + 1)) →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)

/-- `2^k` modulo 3, i.e. `(-1)^k`. -/
def tw3 (k : ℤ) : ZMod 3 := (((-1 : (ZMod 3)ˣ) ^ k : (ZMod 3)ˣ) : ZMod 3)

theorem r3_tw (n : ℕ) (k : ℤ) : r3 n (tw (n + 1) k) = tw3 k := by
  have hu : Units.map (r3 n).toMonoidHom (two (n + 1)) = -1 := by
    ext
    show r3 n ((2 : ℕ) : ZMod (3 ^ (n + 1))) = ((-1 : (ZMod 3)ˣ) : ZMod 3)
    rw [map_natCast, Units.val_neg, Units.val_one]
    decide
  have := congrArg (fun u : (ZMod 3)ˣ => (u : ZMod 3))
    (map_zpow (Units.map (r3 n).toMonoidHom) (two (n + 1)) k)
  simp only [hu] at this
  exact this

theorem dvd_val_iff (n : ℕ) (x : ZMod (3 ^ (n + 1))) : 3 ∣ x.val ↔ r3 n x = 0 := by
  rw [r3, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem tw3_even {k : ℤ} (h : Even k) : tw3 k = 1 := by
  rw [tw3, h.neg_one_zpow, Units.val_one]

theorem tw3_odd {k : ℤ} (h : Odd k) : tw3 k = -1 := by
  rw [tw3, h.neg_one_zpow, Units.val_neg, Units.val_one]

theorem tw3_cases (k : ℤ) : tw3 k = 1 ∨ tw3 k = -1 := by
  rcases Int.even_or_odd k with h | h
  · exact Or.inl (tw3_even h)
  · exact Or.inr (tw3_odd h)

theorem tw3_eq_neg_one_iff (k : ℤ) : tw3 k = -1 ↔ Odd k := by
  constructor
  · intro h
    by_contra ho
    rw [Int.not_odd_iff_even] at ho
    rw [tw3_even ho] at h
    exact absurd h (by decide)
  · exact tw3_odd

theorem r3_xval (n : ℕ) (H : ℤ) (I J : ℕ) (w : ℤ) :
    r3 n (xval n H I J (-(w : ZMod (3 ^ (n + 1))))) =
      tw3 ((J : ℤ) + 1) * (-(w : ZMod 3)) - tw3 (H + J - I) + 1 := by
  unfold xval
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_intCast, r3_tw]

/-- **Condition for `3 ∤ w`** (section 2(a)): `cond` holds iff `w 2^J ≡ 2` and `2^(H+J-I) ≡ 2`
mod 3 (shifts `I + 1`, `J + 1`). So it fixes the parities of `I` and `J` separately. -/
theorem cond_iff_of_not_dvd (n : ℕ) (H : ℤ) (I J : ℕ) (w : ℤ) (hw : ¬ (3 : ℤ) ∣ w) :
    3 ∣ (xval n H I J (-(w : ZMod (3 ^ (n + 1))))).val ↔
      (w : ZMod 3) * tw3 ((J : ℤ) + 1) = -1 ∧ tw3 (H + J - I) = -1 := by
  have hc : (w : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hw
  have key : ∀ c u v : ZMod 3, c ≠ 0 → (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
      (u * -c - v + 1 = 0 ↔ c * u = -1 ∧ v = -1) := by decide
  rw [dvd_val_iff, r3_xval]
  exact key _ _ _ hc (tw3_cases _) (tw3_cases _)

/-- **Condition for `3 ∣ w`** (section 2(b)): `cond` holds iff `H + J - I` is even. -/
theorem cond_iff_of_dvd (n : ℕ) (H : ℤ) (I J : ℕ) (w : ℤ) (hw : (3 : ℤ) ∣ w) :
    3 ∣ (xval n H I J (-(w : ZMod (3 ^ (n + 1))))).val ↔ Even (H + J - I) := by
  have hc : (w : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hw
  rw [dvd_val_iff, r3_xval, hc]
  rw [neg_zero, mul_zero, zero_sub]
  rcases Int.even_or_odd (H + J - I) with h | h
  · rw [tw3_even h]
    simp only [h, iff_true]
    decide
  · rw [tw3_odd h]
    have h' : ¬ Even (H + J - I) := Int.not_even_iff_odd.mpr h
    simp only [h', iff_false]
    decide

/-- **Diagonal exclusion** (section 2(c)): for `H` even and `3 ∤ w` the diagonal branch `I = J`
never satisfies the condition, at any level. -/
theorem diagonal_exclusion (n : ℕ) (H : ℤ) (hH : Even H) (w : ℤ) (hw : ¬ (3 : ℤ) ∣ w) (I : ℕ) :
    ¬ 3 ∣ (xval n H I I (-(w : ZMod (3 ^ (n + 1))))).val := by
  rw [cond_iff_of_not_dvd n H I I w hw, add_sub_cancel_right, tw3_even hH]
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- For `H` even and `3 ∤ w` every contributing successor has `H' = H + J - I` odd, so `I ≠ J`. -/
theorem successor_odd (n : ℕ) (H : ℤ) (w : ℤ) (hw : ¬ (3 : ℤ) ∣ w) (I J : ℕ)
    (h : 3 ∣ (xval n H I J (-(w : ZMod (3 ^ (n + 1))))).val) : Odd (H + J - I) :=
  (tw3_eq_neg_one_iff _).1 ((cond_iff_of_not_dvd n H I J w hw).1 h).2

/-- **Main case** `H` even, `w = 1`: the condition holds iff the first shift `J + 1` of `A'` is
odd and the first shift `I + 1` of `A` is even. -/
theorem cond_main (n : ℕ) (H : ℤ) (hH : Even H) (I J : ℕ) :
    3 ∣ (xval n H I J (-1)).val ↔ Even J ∧ Odd I := by
  have h1 : (-1 : ZMod (3 ^ (n + 1))) = -(((1 : ℤ)) : ZMod (3 ^ (n + 1))) := by simp
  rw [h1, cond_iff_of_not_dvd n H I J 1 (by decide), Int.cast_one, one_mul,
    tw3_eq_neg_one_iff, tw3_eq_neg_one_iff]
  rw [Int.even_iff] at hH
  rw [Int.odd_iff, Int.odd_iff, Nat.even_iff, Nat.odd_iff]
  omega

/-! ## Zero avoidance at integer states (section 2(d), finite levels) -/

theorem tw_nat (n k : ℕ) : tw n (k : ℤ) = ((2 ^ k : ℕ) : ZMod (3 ^ n)) := by
  rw [tw, zpow_natCast, Units.val_pow_eq_pow_val, Nat.cast_pow]
  rfl

theorem zero_avoid_aux (n : ℕ) (K : ℤ) (J w : ℕ) (hw : 1 ≤ w)
    (hn : 2 ^ (J + 1 + K.natAbs) * w + 1 < 3 ^ (n + 1)) :
    tw (n + 1) ((J : ℤ) + 1) * -((w : ℤ) : ZMod (3 ^ (n + 1))) - tw (n + 1) K + 1 ≠ 0 := by
  intro h0
  have hJ := tw_nat (n + 1) (J + 1)
  rw [Nat.cast_succ] at hJ
  rw [hJ, Int.cast_natCast] at h0
  have h1 : 1 < 3 ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (by norm_num)
  have h2J : 2 ≤ 2 ^ (J + 1) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : 2 ≤ 2 ^ (J + 1) * w := le_trans h2J (Nat.le_mul_of_pos_right _ hw)
  rcases le_or_gt 0 K with hk | hk
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [tw_nat] at h0
    have hB : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have he : ((2 ^ (J + 1) * w + 2 ^ k : ℕ) : ZMod (3 ^ (n + 1))) =
        ((1 : ℕ) : ZMod (3 ^ (n + 1))) := by
      push_cast at h0 ⊢
      linear_combination -h0
    rw [ZMod.natCast_eq_natCast_iff'] at he
    have hp : 2 ^ (J + 1 + (k : ℤ).natAbs) * w = 2 ^ (J + 1) * w * 2 ^ k := by
      rw [Int.natAbs_natCast, pow_add]
      ring
    rw [hp] at hn
    have hlt : 2 ^ (J + 1) * w + 2 ^ k < 3 ^ (n + 1) := by nlinarith
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1] at he
    linarith
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
    subst hm
    rw [Int.natAbs_neg, Int.natAbs_natCast] at hn
    have hinv : tw (n + 1) (-(m : ℤ)) * ((2 ^ m : ℕ) : ZMod (3 ^ (n + 1))) = 1 := by
      rw [← tw_nat, mul_comm, tw_mul_tw_neg]
    have he : ((2 ^ (J + 1 + m) * w + 1 : ℕ) : ZMod (3 ^ (n + 1))) =
        ((2 ^ m : ℕ) : ZMod (3 ^ (n + 1))) := by
      push_cast at h0 hinv ⊢
      linear_combination (-((2 : ZMod (3 ^ (n + 1))) ^ m)) * h0 - hinv
    rw [ZMod.natCast_eq_natCast_iff'] at he
    have hm1 : 2 ^ (m + 1) ≤ 2 ^ (J + 1 + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hm1
    have h3 : 2 ^ (J + 1 + m) ≤ 2 ^ (J + 1 + m) * w := Nat.le_mul_of_pos_right _ hw
    have hm2 : 2 ^ m < 3 ^ (n + 1) := by
      have : 2 ^ m ≤ 2 ^ m * 2 := by omega
      linarith
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm2] at he
    have hq : 0 < 2 ^ m := by positivity
    linarith

/-- **Zero avoidance** (section 2(d) at finite levels): for an integer state `ξ = -w`, `w ≥ 1`,
`x = 2^J ξ - 2^(H+J-I) + 1` is nonzero modulo `3^(n+1)` as soon as
`3^(n+1) > 2^(J + 1 + |H+J-I|) w + 1`. So the one-step successor is never the maximal
state `ξ' = 0` at such levels. -/
theorem zero_avoid (n : ℕ) (H : ℤ) (I J w : ℕ) (hw : 1 ≤ w)
    (hn : 2 ^ (J + 1 + (H + J - I).natAbs) * w + 1 < 3 ^ (n + 1)) :
    xval n H I J (-((w : ℤ) : ZMod (3 ^ (n + 1)))) ≠ 0 :=
  zero_avoid_aux n (H + J - I) J w hw hn

/-- Under the condition, the successor state is nonzero at the same levels. -/
theorem next_ne_zero (n : ℕ) (H : ℤ) (I J w : ℕ) (hw : 1 ≤ w)
    (hn : 2 ^ (J + 1 + (H + J - I).natAbs) * w + 1 < 3 ^ (n + 1))
    (hc : 3 ∣ (xval n H I J (-((w : ℤ) : ZMod (3 ^ (n + 1))))).val) :
    next n H I J (-((w : ℤ) : ZMod (3 ^ (n + 1)))) ≠ 0 := by
  intro h0
  apply zero_avoid n H I J w hw hn
  have := (three_mul_eq_iff n 0 (xval n H I J (-((w : ℤ) : ZMod (3 ^ (n + 1)))))).2
    ⟨hc, by rw [map_zero]; exact h0.symm⟩
  rw [mul_zero] at this
  exact this.symm

/-! ## Branch weights (section 2) -/

/-- `P(first shift I + 1 odd) = ∑_k α_{2k} = 4/7`. -/
theorem hasSum_even_index : HasSum (fun k => αR (2 * k)) (4 / 7) := by
  have h := (hasSum_geometric_of_lt_one (r := ((3 / 4 : ℝ) ^ 2)) (by norm_num)
    (by norm_num)).mul_left (4⁻¹ : ℝ)
  rw [show (4⁻¹ : ℝ) * (1 - (3 / 4) ^ 2)⁻¹ = 4 / 7 by norm_num] at h
  have e : (fun k : ℕ => αR (2 * k)) = fun k : ℕ => (4⁻¹ : ℝ) * ((3 / 4) ^ 2) ^ k := by
    funext k
    rw [αR, ← pow_mul]
  rw [e]
  exact h

/-- `P(first shift I + 1 even) = ∑_k α_{2k+1} = 3/7`. -/
theorem hasSum_odd_index : HasSum (fun k => αR (2 * k + 1)) (3 / 7) := by
  have h := (hasSum_geometric_of_lt_one (r := ((3 / 4 : ℝ) ^ 2)) (by norm_num)
    (by norm_num)).mul_left (4⁻¹ * (3 / 4) : ℝ)
  rw [show (4⁻¹ * (3 / 4) : ℝ) * (1 - (3 / 4) ^ 2)⁻¹ = 3 / 7 by norm_num] at h
  have e : (fun k : ℕ => αR (2 * k + 1)) =
      fun k : ℕ => (4⁻¹ * (3 / 4) : ℝ) * ((3 / 4) ^ 2) ^ k := by
    funext k
    rw [αR, ← pow_mul, pow_succ]
    ring
  rw [e]
  exact h

theorem pow_four_pow (k : ℕ) : ((3 / 4 : ℝ) ^ 4) ^ k = ((3 / 4) ^ (2 * k)) ^ 2 := by
  rw [← pow_mul, ← pow_mul, show 4 * k = 2 * k * 2 by ring]

/-- Diagonal weight of odd shifts: `∑_k α_{2k}^2 = 16/175`. -/
theorem hasSum_diag_even_index : HasSum (fun k => αR (2 * k) ^ 2) (16 / 175) := by
  have h := (hasSum_geometric_of_lt_one (r := ((3 / 4 : ℝ) ^ 4)) (by norm_num)
    (by norm_num)).mul_left ((4⁻¹ : ℝ) ^ 2)
  rw [show (4⁻¹ : ℝ) ^ 2 * (1 - (3 / 4) ^ 4)⁻¹ = 16 / 175 by norm_num] at h
  have e : (fun k : ℕ => αR (2 * k) ^ 2) = fun k : ℕ => (4⁻¹ : ℝ) ^ 2 * ((3 / 4) ^ 4) ^ k := by
    funext k
    rw [αR, pow_four_pow]
    ring
  rw [e]
  exact h

/-- Diagonal weight of even shifts: `∑_k α_{2k+1}^2 = 9/175`. -/
theorem hasSum_diag_odd_index : HasSum (fun k => αR (2 * k + 1) ^ 2) (9 / 175) := by
  have h := (hasSum_geometric_of_lt_one (r := ((3 / 4 : ℝ) ^ 4)) (by norm_num)
    (by norm_num)).mul_left ((4⁻¹ : ℝ) ^ 2 * (3 / 4) ^ 2)
  rw [show (4⁻¹ : ℝ) ^ 2 * (3 / 4) ^ 2 * (1 - (3 / 4) ^ 4)⁻¹ = 9 / 175 by norm_num] at h
  have e : (fun k : ℕ => αR (2 * k + 1) ^ 2) =
      fun k : ℕ => (4⁻¹ : ℝ) ^ 2 * (3 / 4) ^ 2 * ((3 / 4) ^ 4) ^ k := by
    funext k
    rw [αR, pow_four_pow, pow_succ]
    ring
  rw [e]
  exact h

theorem tsum_ofReal_of_hasSum {f : ℕ → ℝ} {r : ℝ} (hf : ∀ k, 0 ≤ f k) (h : HasSum f r) :
    ∑' k, ENNReal.ofReal (f k) = ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]

theorem tsum_ite_odd :
    ∑' I : ℕ, (if Odd I then α I else 0) = ENNReal.ofReal (3 / 7) := by
  rw [← tsum_even_add_odd (f := fun I : ℕ => if Odd I then α I else 0) CompleteLattice.summable
    CompleteLattice.summable]
  have h0 : ∀ k : ℕ, (if Odd (2 * k) then α (2 * k) else 0) = 0 := fun k =>
    ite_eq_right (Nat.not_odd_iff_even.2 (even_two_mul k))
  have h1 : ∀ k : ℕ, (if Odd (2 * k + 1) then α (2 * k + 1) else 0) = α (2 * k + 1) := fun k =>
    ite_eq_left (odd_two_mul_add_one k)
  simp only [h0, h1, tsum_zero, zero_add]
  exact tsum_ofReal_of_hasSum (fun k => αR_nonneg _) hasSum_odd_index

theorem tsum_ite_even :
    ∑' I : ℕ, (if Even I then α I else 0) = ENNReal.ofReal (4 / 7) := by
  rw [← tsum_even_add_odd (f := fun I : ℕ => if Even I then α I else 0) CompleteLattice.summable
    CompleteLattice.summable]
  have h0 : ∀ k : ℕ, (if Even (2 * k) then α (2 * k) else 0) = α (2 * k) := fun k =>
    ite_eq_left (even_two_mul k)
  have h1 : ∀ k : ℕ, (if Even (2 * k + 1) then α (2 * k + 1) else 0) = 0 := fun k =>
    ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))
  simp only [h0, h1, tsum_zero, add_zero]
  exact tsum_ofReal_of_hasSum (fun k => αR_nonneg _) hasSum_even_index

/-- **Main-case condition probability** `P(cond) = (3/7)(4/7) = 12/49` for `H` even, `w = 1`. -/
theorem condProb_main (n : ℕ) (H : ℤ) (hH : Even H) :
    ∑' I : ℕ, ∑' J : ℕ, α I * α J * (if 3 ∣ (xval n H I J (-1)).val then 1 else 0) =
      ENNReal.ofReal (12 / 49) := by
  simp_rw [cond_main n H hH]
  have h : ∀ I J : ℕ, α I * α J * (if Even J ∧ Odd I then (1 : ENNReal) else 0) =
      (if Odd I then α I else 0) * (if Even J then α J else 0) := by
    intro I J
    by_cases hI : Odd I <;> by_cases hJ : Even J <;> simp [hI, hJ]
  simp_rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [tsum_ite_odd, tsum_ite_even, ← ENNReal.ofReal_mul (by norm_num),
    show (3 / 7 : ℝ) * (4 / 7) = 12 / 49 by norm_num]

#print axioms three_mul_eq_iff
#print axioms branch_eq_iff
#print axioms sum_branch
#print axioms pD_succ
#print axioms sum_μ
#print axioms sum_pD
#print axioms F_succ
#print axioms cond_iff_of_not_dvd
#print axioms cond_iff_of_dvd
#print axioms diagonal_exclusion
#print axioms successor_odd
#print axioms cond_main
#print axioms hasSum_even_index
#print axioms hasSum_odd_index
#print axioms hasSum_diag_even_index
#print axioms hasSum_diag_odd_index
#print axioms condProb_main
#print axioms zero_avoid
#print axioms next_ne_zero

end CollatzConjecture.BallExcessTransfer
