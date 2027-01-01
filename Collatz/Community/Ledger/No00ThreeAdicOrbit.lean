import Mathlib

set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# 3-adic orbits of the no-`00` caterpillar map

The no-`00` backward caterpillar step is `g(y) = (m y - 1)/3` with multiplier `m = 4` when
`y ≡ 1 (mod 3)` and `m = 2` when `y ≡ 2 (mod 3)`; equivalently `3 g(y) + 1 = m y`.
Over the 3-adic integers every multiplier sequence `(m_j) ∈ {2, 4}^ℕ` is realised by exactly one
orbit:

* `orbit_unique`: two sequences with `m_j y_j = 1 + 3 y_{j+1}` for all `j` coincide
  (`‖y_j - z_j‖ = 3^{-k} ‖y_{j+k} - z_{j+k}‖`).
* `orbit_rec`, `no00_3adic_orbit`: the explicit solution is the convergent series
  `y_j = Σ_{i ≥ 0} 3^i / (m_j m_{j+1} ⋯ m_{j+i})`;
  it satisfies `m_j y_j = 1 + 3 y_{j+1}` (so `y_{j+1} = g(y_j)`) and `y_j ≡ m_j^{-1} (mod 3)`,
  i.e. `y_j ≡ 1` when `m_j = 4` and `y_j ≡ 2` when `m_j = 2` (`orbit_mod_three`).
* Examples (by uniqueness): `4^∞ ↦ 1`, `2^∞ ↦ -1`, `(4,2)^∞ ↦ -5` and `(2,4)^∞ ↦ -7`, i.e. the
  fixed points and 2-cycle `g(-5) = -7`, `g(-7) = -5`.
* `int_orbit_eq_series`: an integer orbit that never meets `0 mod 3` equals, 3-adically, the
  series of its multiplier code; distinct integers have distinct infinite codes.

Connection to Collatz: `g` is the exact reduction of no-`00` backward Collatz trees to their
caterpillar spine; this file shows that infinite spines are coded bijectively by `{2,4}^ℕ` in
`ℤ₃`, so an infinite no-`00` spine through an integer is determined by its parity code.
-/

namespace CollatzConjecture.No00ThreeAdicOrbit

open Finset Filter Topology

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The multiplier: `true ↦ 4` (`y ≡ 1`), `false ↦ 2` (`y ≡ 2`). -/
noncomputable def mult (b : Bool) : ℤ_[3] := if b then 4 else 2

theorem norm_mult (b : Bool) : ‖mult b‖ = 1 := by
  cases b
  · show ‖((2 : ℕ) : ℤ_[3])‖ = 1
    rw [PadicInt.norm_natCast_eq_one_iff]; norm_num
  · show ‖((4 : ℕ) : ℤ_[3])‖ = 1
    rw [PadicInt.norm_natCast_eq_one_iff]; norm_num

theorem mult_isUnit (b : Bool) : IsUnit (mult b) := PadicInt.isUnit_iff.2 (norm_mult b)

theorem norm_three : ‖(3 : ℤ_[3])‖ = 3⁻¹ := by
  have := PadicInt.norm_p (p := 3)
  simpa using this

/-! ### Uniqueness -/

theorem norm_step {b : Bool} {d d' : ℤ_[3]} (h : mult b * d = 3 * d') : ‖d‖ = 3⁻¹ * ‖d'‖ := by
  have := congrArg norm h
  rwa [norm_mul, norm_mult, one_mul, norm_mul, norm_three] at this

/-- **Uniqueness**: a 3-adic orbit is determined by its multiplier sequence. -/
theorem orbit_unique (b : ℕ → Bool) (y z : ℕ → ℤ_[3])
    (hy : ∀ j, mult (b j) * y j = 1 + 3 * y (j + 1))
    (hz : ∀ j, mult (b j) * z j = 1 + 3 * z (j + 1)) : y = z := by
  have hd : ∀ j, mult (b j) * (y j - z j) = 3 * (y (j + 1) - z (j + 1)) := fun j => by
    rw [mul_sub, hy, hz]; ring
  have key : ∀ k j, ‖y j - z j‖ = (3 : ℝ)⁻¹ ^ k * ‖y (j + k) - z (j + k)‖ := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [ih j, norm_step (hd (j + k)), pow_succ, ← add_assoc]; ring
  funext j
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
  rw [key k j, zero_add]
  calc (3 : ℝ)⁻¹ ^ k * ‖y (j + k) - z (j + k)‖ ≤ (3 : ℝ)⁻¹ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ < ε := by rwa [mul_one]

/-! ### Existence: the series -/

/-- `P b j i = m_j m_{j+1} ⋯ m_{j+i}`. -/
noncomputable def P (b : ℕ → Bool) (j i : ℕ) : ℤ_[3] := ∏ k ∈ range (i + 1), mult (b (j + k))

theorem P_isUnit (b : ℕ → Bool) (j i : ℕ) : IsUnit (P b j i) :=
  IsUnit.prod_iff.2 fun k _ => mult_isUnit _

theorem P_succ (b : ℕ → Bool) (j i : ℕ) : P b j (i + 1) = P b (j + 1) i * mult (b j) := by
  unfold P
  rw [prod_range_succ' _ (i + 1)]
  simp only [add_zero]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [add_assoc, add_comm k 1, ← add_assoc]

theorem P_zero (b : ℕ → Bool) (j : ℕ) : P b j 0 = mult (b j) := by simp [P]

/-- The series terms `3^i / (m_j ⋯ m_{j+i})`. -/
noncomputable def term (b : ℕ → Bool) (j i : ℕ) : ℤ_[3] := 3 ^ i * Ring.inverse (P b j i)

theorem norm_term_le (b : ℕ → Bool) (j i : ℕ) : ‖term b j i‖ ≤ (3 : ℝ)⁻¹ ^ i := by
  unfold term
  calc ‖(3 : ℤ_[3]) ^ i * Ring.inverse (P b j i)‖ ≤ ‖(3 : ℤ_[3]) ^ i‖ * ‖Ring.inverse (P b j i)‖ :=
        norm_mul_le _ _
    _ ≤ ‖(3 : ℤ_[3]) ^ i‖ * 1 := by gcongr; exact PadicInt.norm_le_one _
    _ = (3 : ℝ)⁻¹ ^ i := by rw [mul_one, norm_pow, norm_three]

theorem term_summable (b : ℕ → Bool) (j : ℕ) : Summable (term b j) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (norm_term_le b j)

/-- The 3-adic orbit point `y_j = Σ_i 3^i/(m_j ⋯ m_{j+i})`. -/
noncomputable def orbit (b : ℕ → Bool) (j : ℕ) : ℤ_[3] := ∑' i, term b j i

theorem mult_mul_inverse (b : ℕ → Bool) (j i : ℕ) :
    mult (b j) * Ring.inverse (P b j (i + 1)) = Ring.inverse (P b (j + 1) i) := by
  have hu := P_isUnit b (j + 1) i
  have hu' := P_isUnit b j (i + 1)
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hu, ← mul_assoc, ← P_succ, Ring.mul_inverse_cancel _ hu']

/-- **The orbit recursion** `m_j y_j = 1 + 3 y_{j+1}`. -/
theorem orbit_rec (b : ℕ → Bool) (j : ℕ) :
    mult (b j) * orbit b j = 1 + 3 * orbit b (j + 1) := by
  unfold orbit
  rw [← (term_summable b j).tsum_mul_left, ← (term_summable b (j + 1)).tsum_mul_left,
    ((term_summable b j).mul_left _).tsum_eq_zero_add]
  congr 1
  · simp only [term, pow_zero, one_mul, P_zero]
    exact Ring.mul_inverse_cancel _ (mult_isUnit _)
  · refine tsum_congr fun i => ?_
    simp only [term]
    rw [pow_succ, ← mult_mul_inverse]; ring

/-- Reduction mod 3 of the multipliers: `4 ↦ 1`, `2 ↦ 2`. -/
theorem toZMod_mult (b : Bool) : PadicInt.toZMod (mult b) = if b then 1 else 2 := by
  cases b
  · show PadicInt.toZMod ((2 : ℕ) : ℤ_[3]) = 2
    rw [map_natCast]; rfl
  · show PadicInt.toZMod ((4 : ℕ) : ℤ_[3]) = 1
    rw [map_natCast]; rfl

/-- Any orbit has `y_j ≡ 1 (mod 3)` when `m_j = 4` and `y_j ≡ 2 (mod 3)` when `m_j = 2`
(`y_j ≡ m_j^{-1}`), so `y_{j+1} = g(y_j)` is the caterpillar step. -/
theorem orbit_mod_three (b : ℕ → Bool) (y : ℕ → ℤ_[3])
    (hy : ∀ j, mult (b j) * y j = 1 + 3 * y (j + 1)) (j : ℕ) :
    PadicInt.toZMod (y j) = if b j then 1 else 2 := by
  have h := congrArg PadicInt.toZMod (hy j)
  rw [map_mul, map_add, map_mul, map_one, toZMod_mult] at h
  have h3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
    show PadicInt.toZMod ((3 : ℕ) : ℤ_[3]) = 0
    rw [map_natCast]; rfl
  rw [h3, zero_mul, add_zero] at h
  generalize PadicInt.toZMod (y j) = r at h ⊢
  rcases hbj : b j with _ | _ <;> rw [hbj] at h <;> simp at h ⊢ <;> revert r <;> decide

/-- **`no00_3adic_orbit`**: for every multiplier sequence there is exactly one 3-adic orbit, and
it is the series `y_0 = Σ_j 3^j/(m_0 ⋯ m_j)`. -/
theorem no00_3adic_orbit (b : ℕ → Bool) :
    (∀ j, mult (b j) * orbit b j = 1 + 3 * orbit b (j + 1)) ∧
    (∀ y : ℕ → ℤ_[3], (∀ j, mult (b j) * y j = 1 + 3 * y (j + 1)) → y = orbit b) ∧
    orbit b 0 = ∑' j, (3 : ℤ_[3]) ^ j * Ring.inverse (∏ k ∈ range (j + 1), mult (b k)) := by
  refine ⟨orbit_rec b, fun y hy => orbit_unique b y _ hy (orbit_rec b), ?_⟩
  simp [orbit, term, P]

/-! ### Examples -/

/-- `4^∞ ↦ 1` (the fixed point `g(1) = 1`, the trivial cycle). -/
theorem orbit_all_four : orbit (fun _ => true) = fun _ => 1 :=
  (orbit_unique _ _ _ (fun j => by simp [mult]; norm_num) (orbit_rec _)).symm

/-- `2^∞ ↦ -1`. -/
theorem orbit_all_two : orbit (fun _ => false) = fun _ => -1 :=
  (orbit_unique _ _ _ (fun j => by simp [mult]; norm_num) (orbit_rec _)).symm

/-- `(4,2)^∞ ↦ -5` and `(2,4)^∞ ↦ -7`: the 2-cycle `g(-5) = -7`, `g(-7) = -5`. -/
theorem orbit_alternating :
    orbit (fun j => decide (j % 2 = 0)) = fun j => if j % 2 = 0 then -5 else -7 := by
  refine (orbit_unique _ _ _ (fun j => ?_) (orbit_rec _)).symm
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h' : (j + 1) % 2 = 1 := by omega
    simp [mult, h, h']; norm_num
  · have h' : (j + 1) % 2 = 0 := by omega
    simp [mult, h, h']; norm_num

/-- **Integer orbits are coded by their multipliers**: if integers satisfy
`m_j y_j = 1 + 3 y_{j+1}` for all `j` (an infinite caterpillar spine), then `y_0` is the
3-adic series of the code. -/
theorem int_orbit_eq_series (b : ℕ → Bool) (y : ℕ → ℤ)
    (hy : ∀ j, (if b j then 4 else 2) * y j = 1 + 3 * y (j + 1)) (j : ℕ) :
    ((y j : ℤ) : ℤ_[3]) = orbit b j := by
  have := orbit_unique b (fun j => (y j : ℤ_[3])) (orbit b) (fun j => by
    have h := congrArg (fun t : ℤ => (t : ℤ_[3])) (hy j)
    cases hb : b j <;> simp only [hb, mult, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      push_cast at h <;> exact h) (orbit_rec b)
  exact congrFun this j

/-- Two integer spines with the same infinite code are equal. -/
theorem int_orbit_injective (b : ℕ → Bool) (y z : ℕ → ℤ)
    (hy : ∀ j, (if b j then 4 else 2) * y j = 1 + 3 * y (j + 1))
    (hz : ∀ j, (if b j then 4 else 2) * z j = 1 + 3 * z (j + 1)) : y 0 = z 0 := by
  have h1 := int_orbit_eq_series b y hy 0
  have h2 := int_orbit_eq_series b z hz 0
  exact_mod_cast h1.trans h2.symm

end CollatzConjecture.No00ThreeAdicOrbit
