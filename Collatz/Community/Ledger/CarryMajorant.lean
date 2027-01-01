import Mathlib
import Collatz.Community.Ledger.TwoAdicSyracDecay
import Collatz.Community.Ledger.CarryOneStep

/-!
# Carry majorant: carry-bit Lemma 4 from `g_succ`, and Theorem D for `g_n`

Uses only the landed `TwoAdicSyracDecay` (`g`, `g_succ`, `red`, `inv3`, `red_red`, `red_inv3`,
`norm_stdAddChar`) and `CarryOneStep` (`Bad`, `minGood`, `theoremD_majorant`, `abs_cos_le_of_good`).

* `g_two_step`: exact two-step merge `g_{t+2}(ξ) = ¼g_t(ξ) + ¼(e(u mod 2^{t+2}) + e(u))g_t(ξ/3)
  + ¼(phase)g_t(ξ/9)`, `u = ξ·3^{-1} ∈ ℤ/2^{t+3}` (frequencies reduced mod `2^{t+1}`).
* `norm_phase_pair`: `|e(u mod 2^{t+2}) + e(u)| = 2|cos πβ′|`, `β′ = u.val/2^{t+3}`.
* `norm_g_two_step_le` (carry-bit Lemma 4): `|g_{t+2}(ξ)| ≤ ¼|g_t(ξ)| + ½|cos πβ′||g_t(ξ/3)| + ¼|g_t(ξ/9)|`.
* Lattice: node `(i, j)` is `F i j = |g_{t₀+2(I−i)}(x·3^{-j})|` (`x : ℤ`); `F_rec` is the
  `(¼, ½c, ¼)` recursion of `theoremD_majorant` with `c = |cos πβ′|` at each node.
* `norm_g_le_supersolution`: `|g_n(x)| ≤ G(0,0)` for every supersolution `G` with `G(I, ·) ≥ 1`.
* `theoremD_g` (end-to-end Theorem D): if good nodes have non-`k`-bad phase (`k ≥ 1`) and every
  path of `I` nodes has `≥ g₀` good nodes, then `|g_{t₀+2I}(x)| ≤ ((1 + cos(π/3^k))/2)^{g₀}`.
-/

open CollatzConjecture.TwoAdicSyracDecay CollatzConjecture.CarryOneStep

namespace CollatzConjecture.CarryMajorant

noncomputable section

/-- `|1 + e^{iθ}| = 2|cos(θ/2)|`. -/
lemma norm_one_add_exp (θ : ℝ) :
    ‖1 + Complex.exp (θ * Complex.I)‖ = 2 * |Real.cos (θ / 2)| := by
  have h : 1 + Complex.exp (θ * Complex.I) =
      Complex.exp ((θ / 2 : ℝ) * Complex.I) * (2 * (Real.cos (θ / 2) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_div_assoc', mul_div_cancel_left₀ _ two_ne_zero,
      mul_add, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
    rw [Complex.exp_zero]
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real]
  norm_num

/-- The two phases of the merged middle branch: `|e(u) + e(u mod 2^{t+2})| = 2|cos π β|`
with `β = u.val / 2^{t+3}`. -/
lemma norm_phase_pair (t : ℕ) (u : ZMod (2 ^ (t + 3))) :
    ‖ZMod.stdAddChar (red (by omega : t + 2 ≤ t + 3) u) + ZMod.stdAddChar u‖ =
      2 * |Real.cos (Real.pi * (((u.val : ℚ) / 2 ^ (t + 3) : ℚ) : ℝ))| := by
  set v : ℕ := u.val with hv
  have hu : u = ((v : ℤ) : ZMod (2 ^ (t + 3))) := by simp [hv]
  have hr : red (by omega : t + 2 ≤ t + 3) u = ((v : ℤ) : ZMod (2 ^ (t + 2))) := by
    rw [hu, map_intCast]
  rw [hr, hu, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  set θ : ℝ := 2 * Real.pi * (v : ℝ) / 2 ^ (t + 3) with hθ
  have e1 : Complex.exp (2 * Real.pi * Complex.I * ((v : ℤ) : ℂ) /
      ((2 ^ (t + 2) : ℕ) : ℂ)) = Complex.exp (θ * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [hθ]; push_cast; rw [pow_succ]; field_simp; ring
  have e2 : Complex.exp (2 * Real.pi * Complex.I * ((v : ℤ) : ℂ) /
      ((2 ^ (t + 3) : ℕ) : ℂ)) = Complex.exp (θ * Complex.I) := by
    congr 1; rw [hθ]; push_cast; ring
  rw [e1, e2, show Complex.exp (θ * Complex.I) ^ 2 + Complex.exp (θ * Complex.I) =
      Complex.exp (θ * Complex.I) * (1 + Complex.exp (θ * Complex.I)) by ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_one_add_exp]
  congr 3
  rw [hθ]; push_cast; ring

/-- `|g_t| ≤ 1`. -/
lemma norm_g_le_one (t : ℕ) (ξ : ZMod (2 ^ (t + 1))) : ‖g t ξ‖ ≤ 1 := by
  rw [g, norm_mul]
  have hs : ‖∑ ε : Fin t → Bool, ZMod.stdAddChar (ξ * A t ε)‖ ≤ 2 ^ t := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_stdAddChar, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  rw [norm_inv, norm_pow, Complex.norm_ofNat]
  calc ((2 : ℝ) ^ t)⁻¹ * ‖∑ ε : Fin t → Bool, ZMod.stdAddChar (ξ * A t ε)‖
      ≤ ((2 : ℝ) ^ t)⁻¹ * 2 ^ t := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := by field_simp

/-- **carry-bit Lemma 4 (two-step merge), exact form.** With `u = ξ·3^{-1} ∈ ℤ/2^{t+3}`,
`g_{t+2}(ξ) = ¼ g_t(ξ) + ¼ (e(u mod 2^{t+2}) + e(u)) g_t(ξ/3) + ¼ e(u)e(·) g_t(ξ/9)`. -/
theorem g_two_step (t : ℕ) (ξ : ZMod (2 ^ (t + 3))) :
    g (t + 2) ξ = (1 / 4 : ℂ) * g t (red (by omega) ξ) +
      (1 / 4 : ℂ) * (ZMod.stdAddChar (red (by omega : t + 2 ≤ t + 3) (ξ * inv3 (t + 3))) +
        ZMod.stdAddChar (ξ * inv3 (t + 3))) * g t (red (by omega) (ξ * inv3 (t + 3))) +
      (1 / 4 : ℂ) * (ZMod.stdAddChar (ξ * inv3 (t + 3)) *
        ZMod.stdAddChar (red (by omega : t + 2 ≤ t + 3) (ξ * inv3 (t + 3)) * inv3 (t + 2))) *
        g t (red (by omega) (ξ * inv3 (t + 3) * inv3 (t + 3))) := by
  rw [g_succ (t + 1) ξ, g_succ t, g_succ t]
  have h1 : red (by omega : t + 2 ≤ t + 3) ξ * inv3 (t + 2) =
      red (by omega : t + 2 ≤ t + 3) (ξ * inv3 (t + 3)) := by
    rw [map_mul, red_inv3]
  have h2 : red (by omega : t + 2 ≤ t + 3) (ξ * inv3 (t + 3)) * inv3 (t + 2) =
      red (by omega : t + 2 ≤ t + 3) (ξ * inv3 (t + 3) * inv3 (t + 3)) := by
    rw [map_mul (red _) (ξ * inv3 (t + 3)), red_inv3]
  rw [h1, h2, red_red, red_red, red_red]
  ring

/-- **carry-bit Lemma 4 (two-step merge majorant).**
`|g_{t+2}(ξ)| ≤ ¼|g_t(ξ)| + ½|cos πβ′|·|g_t(ξ/3)| + ¼|g_t(ξ/9)|`, `β′ = (ξ·3^{-1} mod 2^{t+3})/2^{t+3}`. -/
theorem norm_g_two_step_le (t : ℕ) (ξ : ZMod (2 ^ (t + 3))) :
    ‖g (t + 2) ξ‖ ≤ ‖g t (red (by omega) ξ)‖ / 4 +
      |Real.cos (Real.pi * ((((ξ * inv3 (t + 3)).val : ℚ) / 2 ^ (t + 3) : ℚ) : ℝ))| *
        ‖g t (red (by omega) (ξ * inv3 (t + 3)))‖ / 2 +
      ‖g t (red (by omega) (ξ * inv3 (t + 3) * inv3 (t + 3)))‖ / 4 := by
  rw [g_two_step]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_phase_pair]
  simp only [norm_mul, norm_stdAddChar]
  norm_num
  linarith

/-! ## The frequency tree `x·3^{-j} mod 2^{t+1}` -/

/-- Tree frequency `x·3^{-j}` in `ℤ/2^{t+1}` (`x` an integer frequency). -/
def nu (t : ℕ) (x : ℤ) (j : ℕ) : ZMod (2 ^ (t + 1)) := (x : ZMod (2 ^ (t + 1))) * inv3 (t + 1) ^ j

lemma red_nu {s t : ℕ} (h : s + 1 ≤ t + 1) (x : ℤ) (j : ℕ) : red h (nu t x j) = nu s x j := by
  rw [nu, nu, map_mul, map_pow, map_intCast, red_inv3]

/-- `|g_t|` at the tree node `(t, j)`. -/
def N (x : ℤ) (t j : ℕ) : ℝ := ‖g t (nu t x j)‖

/-- Phase `β′` of the middle branch at the node `(t + 2, j)`. -/
def beta (x : ℤ) (t j : ℕ) : ℚ := ((nu (t + 2) x (j + 1)).val : ℚ) / 2 ^ (t + 3)

/-- The merge majorant along the frequency tree. -/
theorem N_two_step_le (x : ℤ) (t j : ℕ) :
    N x (t + 2) j ≤ N x t j / 4 + |Real.cos (Real.pi * (beta x t j : ℝ))| * N x t (j + 1) / 2 +
      N x t (j + 2) / 4 := by
  have h := norm_g_two_step_le t (nu (t + 2) x j)
  have e1 : nu (t + 2) x j * inv3 (t + 3) = nu (t + 2) x (j + 1) := by rw [nu, nu]; ring
  have e2 : nu (t + 2) x j * inv3 (t + 3) * inv3 (t + 3) = nu (t + 2) x (j + 2) := by
    rw [nu, nu]; ring
  rw [e2, e1, red_nu, red_nu, red_nu] at h
  exact h

lemma N_nonneg (x : ℤ) (t j : ℕ) : 0 ≤ N x t j := norm_nonneg _

lemma N_le_one (x : ℤ) (t j : ℕ) : N x t j ≤ 1 := norm_g_le_one _ _

lemma N_root (x : ℤ) (t : ℕ) : N x t 0 = ‖g t (x : ZMod (2 ^ (t + 1)))‖ := by
  simp [N, nu]

/-! ## The `(i, j)` lattice: node `(i, j)` is `g_{t₀ + 2(I - i)}` at frequency `x·3^{-j}` -/

/-- `F i j = |g_{t₀+2(I-i)}(x·3^{-j})|`. -/
def F (x : ℤ) (t₀ I : ℕ) (i j : ℕ) : ℝ := N x (t₀ + 2 * (I - i)) j

/-- `c i j = |cos π β′|` at node `(i, j)` (for `i < I`). -/
def cnode (x : ℤ) (t₀ I : ℕ) (i j : ℕ) : ℝ :=
  |Real.cos (Real.pi * (beta x (t₀ + 2 * (I - (i + 1))) j : ℝ))|

/-- **`|g|` on the lattice satisfies the `(¼, ½c, ¼)` recursion of `theoremD_majorant`.** -/
theorem F_rec (x : ℤ) (t₀ I : ℕ) (i j : ℕ) (hi : i < I) :
    F x t₀ I i j ≤ F x t₀ I (i + 1) j / 4 + cnode x t₀ I i j * F x t₀ I (i + 1) (j + 1) / 2 +
      F x t₀ I (i + 1) (j + 2) / 4 := by
  have h : t₀ + 2 * (I - i) = t₀ + 2 * (I - (i + 1)) + 2 := by omega
  simp only [F, cnode]
  rw [h]
  exact N_two_step_le x _ j

theorem F_root (x : ℤ) (t₀ I : ℕ) :
    F x t₀ I 0 0 = ‖g (t₀ + 2 * I) (x : ZMod (2 ^ (t₀ + 2 * I + 1)))‖ := by
  rw [F, Nat.sub_zero, N_root]

/-- **carry-bit Lemma 4, comparison form: `|g_n(ξ)| ≤ G(root)`** for every supersolution `G`
of the `(¼, ½c, ¼)` recursion with `c = |cos πβ′|` at each node and `G ≥ 1` on level `I`. -/
theorem norm_g_le_supersolution (x : ℤ) (t₀ I : ℕ) (G : ℕ → ℕ → ℝ)
    (hbase : ∀ j, 1 ≤ G I j)
    (hrec : ∀ i j, i < I → G (i + 1) j / 4 + cnode x t₀ I i j * G (i + 1) (j + 1) / 2 +
      G (i + 1) (j + 2) / 4 ≤ G i j) :
    ‖g (t₀ + 2 * I) (x : ZMod (2 ^ (t₀ + 2 * I + 1)))‖ ≤ G 0 0 := by
  have key : ∀ r i j, i + r = I → F x t₀ I i j ≤ G i j := by
    intro r
    induction r with
    | zero => intro i j h; rw [add_zero] at h; subst h; exact (N_le_one _ _ _).trans (hbase j)
    | succ r ih =>
      intro i j h
      have hi : i < I := by omega
      have h' : i + 1 + r = I := by omega
      have hc : 0 ≤ cnode x t₀ I i j := abs_nonneg _
      have := ih (i + 1) (j + 1) h'
      have hm : cnode x t₀ I i j * F x t₀ I (i + 1) (j + 1) ≤ cnode x t₀ I i j * G (i + 1) (j + 1) :=
        mul_le_mul_of_nonneg_left this hc
      linarith [F_rec x t₀ I i j hi, ih (i + 1) j h', ih (i + 1) (j + 2) h', hrec i j hi]
  rw [← F_root]
  exact key I 0 0 (zero_add I)

/-- **End-to-end Theorem D for `g_n`.** Let `n = t₀ + 2I`. If a node `(i, j)` (`i < I`) is
declared good only when its middle phase `β′` is not `k`-bad, and every lattice path of `I`
nodes from the root meets at least `g₀` good nodes, then
`|g_n(x)| ≤ ((1 + cos(π/3^k))/2)^{g₀}`. -/
theorem theoremD_g (x : ℤ) (t₀ I k g₀ : ℕ) (hk : 1 ≤ k) (good : ℕ → ℕ → Bool)
    (hgood : ∀ i j, i < I → good i j = true → ¬ Bad k (beta x (t₀ + 2 * (I - (i + 1))) j))
    (hpath : g₀ ≤ minGood good I 0 0) :
    ‖g (t₀ + 2 * I) (x : ZMod (2 ^ (t₀ + 2 * I + 1)))‖ ≤
      ((1 + Real.cos (Real.pi / 3 ^ k)) / 2) ^ g₀ := by
  have hc₀0 : 0 ≤ Real.cos (Real.pi / 3 ^ k) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ Real.pi / 3 ^ k := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
      calc (2 : ℝ) ≤ 3 := by norm_num
        _ = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  let c : ℕ → ℕ → ℝ := fun i j => if i < I then cnode x t₀ I i j else 0
  rw [← F_root]
  refine theoremD_majorant good (F x t₀ I) c (Real.cos (Real.pi / 3 ^ k)) I g₀
    (fun i j => N_nonneg _ _ _) (fun j => N_le_one _ _ _) ?_ ?_ ?_ hc₀0 (Real.cos_le_one _) hpath
  · intro i j hi
    simp only [c, hi, ite_true]
    exact F_rec x t₀ I i j hi
  · intro i j
    simp only [c]
    split_ifs
    · exact Real.abs_cos_le_one _
    · norm_num
  · intro i j hg
    simp only [c]
    split_ifs with hi
    · exact abs_cos_le_of_good (hgood i j hi hg)
    · exact hc₀0

end

end CollatzConjecture.CarryMajorant

#print axioms CollatzConjecture.CarryMajorant.g_two_step
#print axioms CollatzConjecture.CarryMajorant.norm_g_two_step_le
#print axioms CollatzConjecture.CarryMajorant.N_two_step_le
#print axioms CollatzConjecture.CarryMajorant.norm_g_le_supersolution
#print axioms CollatzConjecture.CarryMajorant.theoremD_g
