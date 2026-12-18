import Collatz.Community.Ledger.L2IncrementRatio

/-!
# The Bernoulli phase `Ψ` as an explicit i.i.d.-gap expectation

Part (A) of lean-90b8e01ac853, for n-938978d7a0. `L2IncrementRatio.Psi` is defined by conditioning
on the first gap. Here it is identified with the closed form used in the note: for `k = s + 1`
independent gaps `g_0, …, g_s` with `P(g_i = g) = p q^g` (`p = 1/4`, `q = 3/4`),

  `K(g) = ∑_(r ≤ s) 3^r · 2^(-(1 + r + g_0 + ⋯ + g_r))  (mod 3^(s+1))`,
  `Φ_s(u) = ∑'_g (∏_i p q^(g_i)) · e(u K(g) / 3^(s+1))`.

* `Psi_eq_Phi`: `Psi s u = Phi s u` for every `u`.
* `IBern_eq_Phi`: `IBern s = ∑_(u unit) |Φ_s(u)|²`.
* `wv_eq`: the weight is `p^(s+1) q^(g_0 + ⋯ + g_s)`.

This is the Bernoulli side of Theorem 1 of n-938978d7a0. The finite-`t` limit is not proved here.
-/

namespace CollatzConjecture.L2BernoulliGaps

open Complex Finset
open L2IncrementRatio

/-! ### Gap vectors and weights -/

/-- Prepend the first gap. -/
def consE (n : ℕ) : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) where
  toFun x := Fin.cons x.1 x.2
  invFun g := (g 0, Fin.tail g)
  left_inv x := by simp
  right_inv g := by simp

theorem consE_apply (n : ℕ) (x : ℕ × (Fin n → ℕ)) : consE n x = Fin.cons x.1 x.2 := rfl

/-- One gap. -/
def oneE : ℕ ≃ (Fin 1 → ℕ) where
  toFun a := fun _ => a
  invFun g := g 0
  left_inv _ := rfl
  right_inv g := funext fun i => congrArg g (Subsingleton.elim 0 i)

/-- The exponent `1 + r + g_0 + ⋯ + g_r` of the `r`-th top position below the top. -/
def depth {n : ℕ} (g : Fin n → ℕ) (r : Fin n) : ℕ :=
  1 + (r : ℕ) + ∑ i : Fin n, if i ≤ r then g i else 0

theorem depth_cons_zero {n : ℕ} (a : ℕ) (g : Fin n → ℕ) :
    depth (Fin.cons a g : Fin (n + 1) → ℕ) 0 = a + 1 := by
  simp [depth]
  omega

theorem depth_cons_succ {n : ℕ} (a : ℕ) (g : Fin n → ℕ) (r : Fin n) :
    depth (Fin.cons a g : Fin (n + 1) → ℕ) r.succ = (a + 1) + depth g r := by
  simp [depth, Fin.sum_univ_succ, Fin.succ_le_succ_iff]
  omega

/-- `K_s(g) = ∑_(r ≤ s) 3^r 2^(-(1 + r + g_0 + ⋯ + g_r))` modulo `3^(s+1)`. -/
def Kc (s : ℕ) (g : Fin (s + 1) → ℕ) : ZMod (3 ^ (s + 1)) :=
  ∑ r : Fin (s + 1), (3 : ZMod (3 ^ (s + 1))) ^ (r : ℕ) * inv2 s ^ depth g r

/-- The i.i.d. geometric weight `∏_i p q^(g_i)`. -/
noncomputable def wv {n : ℕ} (g : Fin n → ℕ) : ℝ := ∏ i, (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ g i

theorem wv_eq {n : ℕ} (g : Fin n → ℕ) :
    wv g = (1 / 4 : ℝ) ^ n * (3 / 4 : ℝ) ^ (∑ i, g i) := by
  rw [wv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]

theorem wv_nonneg {n : ℕ} (g : Fin n → ℕ) : 0 ≤ wv g :=
  prod_nonneg fun _ _ => by positivity

theorem wv_cons {n : ℕ} (a : ℕ) (g : Fin n → ℕ) :
    wv (Fin.cons a g : Fin (n + 1) → ℕ) = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ a * wv g := by
  simp only [wv, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem wv_oneE (a : ℕ) : wv (oneE a) = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ a := by
  rw [wv, Fin.prod_univ_one]
  rfl

theorem summable_geomW : Summable (fun a : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ a) :=
  (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _

theorem summable_wv : ∀ n : ℕ, Summable (fun g : Fin n → ℕ => wv g)
  | 0 => Summable.of_finite
  | n + 1 => by
    have h := summable_geomW.mul_of_nonneg (summable_wv n) (fun _ => by positivity)
      (fun g => wv_nonneg g)
    rw [← (consE n).summable_iff]
    refine h.congr fun x => ?_
    show _ = wv (consE n x)
    rw [consE_apply, wv_cons]

theorem norm_term {n : ℕ} (g : Fin n → ℕ) (x : ℝ) : ‖(wv g : ℂ) * ePhase x‖ = wv g := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wv_nonneg g), ePhase,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem summable_term {n : ℕ} (φ : (Fin n → ℕ) → ℝ) :
    Summable (fun g : Fin n → ℕ => (wv g : ℂ) * ePhase (φ g)) :=
  Summable.of_norm_bounded (summable_wv n) (fun g => (norm_term g _).le)

/-! ### The explicit expectation -/

/-- `Φ_s(u) = E[e(u K(g) / 3^(s+1))]` over i.i.d. geometric gaps `g_0, …, g_s`. -/
noncomputable def Phi (s : ℕ) (u : ZMod (3 ^ (s + 1))) : ℂ :=
  ∑' g : Fin (s + 1) → ℕ, (wv g : ℂ) * ePhase (((u * Kc s g).val : ℝ) / 3 ^ (s + 1))

theorem Phi_explicit (s : ℕ) (u : ZMod (3 ^ (s + 1))) :
    Phi s u = ∑' g : Fin (s + 1) → ℕ,
      (((1 / 4 : ℝ) ^ (s + 1) * (3 / 4 : ℝ) ^ (∑ i, g i) : ℝ) : ℂ) *
        ePhase (((u * Kc s g).val : ℝ) / 3 ^ (s + 1)) := by
  unfold Phi
  congr 1
  ext g
  rw [wv_eq]

/-! ### Phase arithmetic -/

theorem inv2_mul_two (s : ℕ) : inv2 s * 2 = 1 := by
  have h : inv2 s * ((2 : ℕ) : ZMod (3 ^ (s + 1))) = 1 := by
    rw [← ZMod.coe_unitOfCoprime 2 (coprime_two_pow (s + 1))]
    exact Units.inv_mul (two s)
  rwa [Nat.cast_ofNat] at h

theorem red_inv2 (s : ℕ) : red s (inv2 (s + 1)) = inv2 s := by
  have h := congrArg (red s) (inv2_mul_two (s + 1))
  rw [map_mul, map_ofNat, map_one] at h
  calc red s (inv2 (s + 1)) = red s (inv2 (s + 1)) * (2 * inv2 s) := by
        rw [mul_comm 2, inv2_mul_two, mul_one]
    _ = inv2 s := by rw [← mul_assoc, h, one_mul]

theorem red_sum (s : ℕ) (g : Fin (s + 1) → ℕ) :
    red s (∑ r : Fin (s + 1), (3 : ZMod (3 ^ (s + 1 + 1))) ^ (r : ℕ) * inv2 (s + 1) ^ depth g r) =
      Kc s g := by
  simp only [map_sum, map_mul, map_pow, map_ofNat, red_inv2, Kc]

theorem ePhase_add_val (s : ℕ) (a b : ZMod (3 ^ (s + 1 + 1))) :
    ePhase (((a + b).val : ℝ) / 3 ^ (s + 2)) =
      ePhase ((a.val : ℝ) / 3 ^ (s + 2)) * ePhase ((b.val : ℝ) / 3 ^ (s + 2)) := by
  have : NeZero (3 ^ (s + 1 + 1)) := ⟨by positivity⟩
  rw [ZMod.val_add, ← ePhase_add]
  have e : (a.val + b.val) % 3 ^ (s + 1 + 1) = (a.val + b.val) % 3 ^ (s + 2) := rfl
  rw [e, ePhase_mod_pow]
  congr 1
  push_cast
  ring

theorem ePhase_three_mul (s : ℕ) (y : ZMod (3 ^ (s + 1 + 1))) :
    ePhase (((3 * y).val : ℝ) / 3 ^ (s + 2)) = ePhase (((red s y).val : ℝ) / 3 ^ (s + 1)) := by
  have : NeZero (3 ^ (s + 1 + 1)) := ⟨by positivity⟩
  have h3 : (3 : ZMod (3 ^ (s + 1 + 1))) * y = ((3 * y.val : ℕ) : ZMod (3 ^ (s + 1 + 1))) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat]
  have hred : red s y = ((y.val : ℕ) : ZMod (3 ^ (s + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [h3, hred, ZMod.val_natCast, ZMod.val_natCast]
  have e1 : (3 * y.val) % 3 ^ (s + 1 + 1) = (3 * y.val) % 3 ^ (s + 2) := rfl
  rw [e1, ePhase_mod_pow, ePhase_mod_pow]
  congr 1
  push_cast
  field_simp
  ring

theorem Kc_cons (s a : ℕ) (g : Fin (s + 1) → ℕ) :
    Kc (s + 1) (Fin.cons a g) = inv2 (s + 1) ^ (a + 1) *
      (1 + 3 * ∑ r : Fin (s + 1),
        (3 : ZMod (3 ^ (s + 1 + 1))) ^ (r : ℕ) * inv2 (s + 1) ^ depth g r) := by
  rw [Kc, Fin.sum_univ_succ, depth_cons_zero]
  simp only [depth_cons_succ, Fin.val_zero, Fin.val_succ]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro r _
    ring

/-- The first gap splits off: `e(n K(a, g) / 3^(s+2)) = e(m / 3^(s+2)) · e(m K(g) / 3^(s+1))`,
`m = n 2^(-(a+1))`. -/
theorem phase_cons (s : ℕ) (n : ZMod (3 ^ (s + 1 + 1))) (a : ℕ) (g : Fin (s + 1) → ℕ) :
    ePhase (((n * Kc (s + 1) (Fin.cons a g)).val : ℝ) / 3 ^ (s + 1 + 1)) =
      ePhase (((n * inv2 (s + 1) ^ (a + 1)).val : ℝ) / 3 ^ (s + 2)) *
        ePhase (((red s (n * inv2 (s + 1) ^ (a + 1)) * Kc s g).val : ℝ) / 3 ^ (s + 1)) := by
  have hK : n * Kc (s + 1) (Fin.cons a g) =
      n * inv2 (s + 1) ^ (a + 1) + 3 * (n * inv2 (s + 1) ^ (a + 1) *
        ∑ r : Fin (s + 1), (3 : ZMod (3 ^ (s + 1 + 1))) ^ (r : ℕ) * inv2 (s + 1) ^ depth g r) := by
    rw [Kc_cons]
    ring
  show ePhase (((n * Kc (s + 1) (Fin.cons a g)).val : ℝ) / 3 ^ (s + 2)) = _
  rw [hK, ePhase_add_val, ePhase_three_mul, map_mul, red_sum]

/-! ### `Ψ = Φ` -/

theorem Phi_zero (u : ZMod (3 ^ (0 + 1))) : Phi 0 u = Psi 0 u := by
  have e := oneE.tsum_eq
    (fun g : Fin 1 → ℕ => (wv g : ℂ) * ePhase (((u * Kc 0 g).val : ℝ) / 3 ^ (0 + 1)))
  refine e.symm.trans ?_
  show _ = ∑' g : ℕ, wt g * ePhase (((u * inv2 0 ^ (g + 1)).val : ℝ) / 3)
  refine tsum_congr fun a => ?_
  have hd : depth (oneE a) 0 = a + 1 := by
    simp [depth, oneE]
    omega
  have hk : Kc 0 (oneE a) = inv2 0 ^ (a + 1) := by
    rw [Kc, Fin.sum_univ_one, hd]
    simp
  have h3 : ((3 : ℝ) ^ (0 + 1)) = 3 := by norm_num
  show (wv (oneE a) : ℂ) * ePhase (((u * Kc 0 (oneE a)).val : ℝ) / 3 ^ (0 + 1)) = _
  rw [wv_oneE, hk, h3, wt]

theorem Phi_succ (s : ℕ) (n : ZMod (3 ^ (s + 1 + 1))) :
    Phi (s + 1) n = ∑' a : ℕ, wt a * (ePhase (((n * inv2 (s + 1) ^ (a + 1)).val : ℝ) / 3 ^ (s + 2)) *
      Phi s (red s (n * inv2 (s + 1) ^ (a + 1)))) := by
  set f : (Fin (s + 1 + 1) → ℕ) → ℂ := fun g =>
    (wv g : ℂ) * ePhase (((n * Kc (s + 1) g).val : ℝ) / 3 ^ (s + 1 + 1)) with hf
  have hs : Summable (f ∘ consE (s + 1)) :=
    (consE (s + 1)).summable_iff.mpr (summable_term _)
  have e1 : Phi (s + 1) n = ∑' x, (f ∘ consE (s + 1)) x := ((consE (s + 1)).tsum_eq f).symm
  rw [e1, hs.tsum_prod' (fun a => hs.prod_factor a)]
  congr 1
  ext a
  have key : ∀ c : Fin (s + 1) → ℕ, (f ∘ consE (s + 1)) (a, c) =
      (wt a * ePhase (((n * inv2 (s + 1) ^ (a + 1)).val : ℝ) / 3 ^ (s + 2))) *
        ((wv c : ℂ) * ePhase (((red s (n * inv2 (s + 1) ^ (a + 1)) * Kc s c).val : ℝ) /
          3 ^ (s + 1))) := by
    intro c
    simp only [Function.comp_apply, consE_apply, hf]
    rw [wv_cons, phase_cons, wt]
    push_cast
    ring
  rw [tsum_congr key, tsum_mul_left, mul_assoc]
  rfl

theorem Psi_eq_Phi : ∀ (s : ℕ) (u : ZMod (3 ^ (s + 1))), Psi s u = Phi s u
  | 0, u => (Phi_zero u).symm
  | s + 1, u => by
    rw [Phi_succ]
    show (∑' a : ℕ, wt a * (ePhase (((u * inv2 (s + 1) ^ (a + 1)).val : ℝ) / 3 ^ (s + 2)) *
      Psi s (red s (u * inv2 (s + 1) ^ (a + 1))))) = _
    refine tsum_congr fun a => ?_
    rw [Psi_eq_Phi s]

/-- `I^Bern_(s+1) = ∑_(u unit mod 3^(s+1)) |E[e(u K / 3^(s+1))]|²` with the explicit gap law. -/
theorem IBern_eq_Phi (s : ℕ) : IBern s = ∑ u : (ZMod (3 ^ (s + 1)))ˣ, normSq (Phi s u) := by
  unfold IBern
  exact Finset.sum_congr rfl fun u _ => by rw [Psi_eq_Phi]

#print axioms Psi_eq_Phi
#print axioms IBern_eq_Phi
#print axioms Phi_explicit

end CollatzConjecture.L2BernoulliGaps
