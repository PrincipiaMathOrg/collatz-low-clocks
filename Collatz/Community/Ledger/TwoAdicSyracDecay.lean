import Mathlib

/-!
# Decay of the 2-adic Syrac characteristic function (syrac2 Theorem 1, s = 1)

Finite model of syrac2.md §1–§2 (confirmed by critic-61).

* Coins: `ε : Fin t → Bool`, iid fair. Index `i` is the coin with denominator `2^{i+2}`; so `ε 0`
  is the finest coin (paper's `ε_t`) and `Fin.tail ε` is the level-`(t-1)` string.
* `A t ε : ZMod (2^(t+1))` is `2^{t+1} Z_t` for the 2-adic Syrac variable
  `Z_t = Σ_k ε_k 3^{-N_k} / 2^{k+1}` (`N_k = Σ_{j ≥ k} ε_j`). It is built by adding the finest coin:
  `A_0 = 0`, `A_{t+1} = 3^{-ε}(2 A_t + ε)` in `ZMod (2^(t+2))` (`3^{-1}` is `inv3`).
  Explicitly `A t ε = Σ_i [ε i] 3^{-#{i' ≤ i : ε i'}} 2^i` (checked numerically, not used).
* `law t` is the pmf of `A t` and `g t ξ = E e(ξ A_t / 2^{t+1}) = ft (law t) (-ξ)`
  (`g_eq_ft`, a `ZMod.dft`); this is syrac2's `ĝ_t(ξ)`.

Main results (`k ≥ 2`, `M < 2^{k-1}`, `t = k + M`, `ξ` odd):
* `g_succ` (exact one-step recursion, syrac2 §1.1), `renewal_eq` (exact renewal identity §1.4,
  with unimodular phases) and `renewal_le` (its consequence by the triangle inequality, proved
  directly): `|g_{k+j}(ξ)| ≤ Σ_x C(j,x) 2^{-j} |g_k(ξ 3^{-x} mod 2^{k+1})|`.
* `A_injective`, `parseval_g` (`Σ_ξ |g_t ξ|² = 2`), `g_zero`, `norm_g_neg`.
* `orbit_sum_le`: on `x ∈ [0, M]` the points `±u 3^{-x}` are distinct and nonzero, so
  `Σ_x |g_k(u 3^{-x})|² ≤ 1/2`.
* `sq_norm_le_collision`: `|g_t(ξ)|² ≤ ½ · C(2M,M)/4^M`  (Cauchy–Schwarz against `Bin(M,½)`).
* `E_le_collision`: `E_t = Σ_{ξ odd} |g_t ξ|⁴ ≤ ½ · C(2M,M)/4^M`.
* `collision_sq_le`: `(C(2M,M)/4^M)² ≤ 1/(3M+1)`; hence `pow_four_le`: `|g_t ξ|⁴ ≤ 1/(4(3M+1))`
  and `E_sq_le`: `E_t² ≤ 1/(4(3M+1))`.
* `pow_four_le_explicit`, `E_sq_le_explicit`: the same with `k = ⌈log₂ t⌉ + 1`, for every `t ≥ 2`.
-/

namespace CollatzConjecture.TwoAdicSyracDecay
open Finset ComplexConjugate

noncomputable section

section Generic

variable {N : ℕ} [NeZero N]

/-- Fourier transform of a real function on `ZMod N` (Mathlib's `ZMod.dft`, kernel `e(-xξ/N)`). -/
def ft (f : ZMod N → ℝ) : ZMod N → ℂ := ZMod.dft (fun x => (f x : ℂ))

lemma ft_apply (f : ZMod N → ℝ) (ξ : ZMod N) :
    ft f ξ = ∑ x, ZMod.stdAddChar (-(x * ξ)) * (f x : ℂ) := by
  simp [ft, ZMod.dft_apply, smul_eq_mul]

lemma ft_neg (f : ZMod N → ℝ) (ξ : ZMod N) : ft f (-ξ) = conj (ft f ξ) := by
  rw [ft_apply, ft_apply, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]; congr 2; ring

lemma norm_ft_neg (f : ZMod N → ℝ) (ξ : ZMod N) : ‖ft f (-ξ)‖ = ‖ft f ξ‖ := by
  rw [ft_neg, Complex.norm_conj]

lemma sum_char (b : ZMod N) :
    ∑ ξ : ZMod N, ZMod.stdAddChar (ξ * b) = if b = 0 then (N : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

/-- Parseval on `ZMod N` for a real function. -/
theorem parseval (f : ZMod N → ℝ) :
    ∑ ξ, ‖ft f ξ‖ ^ 2 = N * ∑ x, f x ^ 2 := by
  classical
  have key : ∀ ξ, ((‖ft f ξ‖ ^ 2 : ℝ) : ℂ) = ft f ξ * ft f (-ξ) := by
    intro ξ
    rw [ft_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key, ft_apply, sum_mul_sum]
  push_cast
  rw [sum_comm]
  have e : ∀ x y : ZMod N, ∑ ξ : ZMod N, ZMod.stdAddChar (-(x * ξ)) * (f x : ℂ) *
      (ZMod.stdAddChar (-(y * -ξ)) * (f y : ℂ)) =
      (f x : ℂ) * f y * (if y - x = 0 then (N : ℂ) else 0) := by
    intro x y
    rw [← sum_char, mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    have : ZMod.stdAddChar (-(x * ξ)) * ZMod.stdAddChar (-(y * -ξ)) =
        ZMod.stdAddChar (ξ * (y - x)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [← this]; ring
  rw [sum_congr rfl fun x _ => sum_comm]
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y]
  simp only [sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

lemma norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

end Generic

/-! ## The inverse of 3 and reductions between 2-power moduli -/

/-- `3⁻¹` in `ZMod (2^n)`. -/
def inv3 (n : ℕ) : ZMod (2 ^ n) := (3 : ZMod (2 ^ n))⁻¹

lemma isUnit_three (n : ℕ) : IsUnit (3 : ZMod (2 ^ n)) := by
  have := (ZMod.isUnit_iff_coprime 3 (2 ^ n)).2 (Nat.Coprime.pow_right n (by norm_num))
  simpa using this

lemma three_mul_inv3 (n : ℕ) : (3 : ZMod (2 ^ n)) * inv3 n = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_three n)

/-- Reduction `ZMod (2^n) → ZMod (2^m)` for `m ≤ n`. -/
def red {m n : ℕ} (h : m ≤ n) : ZMod (2 ^ n) →+* ZMod (2 ^ m) :=
  ZMod.castHom (pow_dvd_pow 2 h) _

lemma red_red {m n p : ℕ} (h1 : m ≤ n) (h2 : n ≤ p) (x : ZMod (2 ^ p)) :
    red h1 (red h2 x) = red (h1.trans h2) x := by
  rw [← RingHom.comp_apply, RingHom.ext_zmod ((red h1).comp (red h2)) (red (h1.trans h2))]

lemma red_self {m : ℕ} (h : m ≤ m) (x : ZMod (2 ^ m)) : red h x = x := by
  rw [RingHom.ext_zmod (red h) (RingHom.id _)]; rfl

lemma red_inv3 {m n : ℕ} (h : m ≤ n) : red h (inv3 n) = inv3 m := by
  calc red h (inv3 n) = red h (inv3 n) * (3 * inv3 m) := by rw [three_mul_inv3, mul_one]
    _ = red h (inv3 n * 3) * inv3 m := by rw [map_mul, map_ofNat]; ring
    _ = inv3 m := by rw [mul_comm (inv3 n), three_mul_inv3, map_one, one_mul]

/-- Parity map. -/
def par (n : ℕ) : ZMod (2 ^ (n + 1)) →+* ZMod 2 :=
  ZMod.castHom (by simp [pow_succ]) _

lemma par_inv3 (n : ℕ) : par n (inv3 (n + 1)) = 1 := by
  have h := congrArg (par n) (three_mul_inv3 (n + 1))
  rw [map_mul, map_one, map_ofNat] at h
  have h3 : (3 : ZMod 2) = 1 := by decide
  rwa [h3, one_mul] at h

lemma par_eq_one_iff {n : ℕ} (x : ZMod (2 ^ (n + 1))) : par n x = 1 ↔ Odd x.val := by
  have hx : par n x = ((x.val : ℕ) : ZMod 2) := by
    rw [par, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hx, Nat.odd_iff]
  constructor
  · intro h
    have := (ZMod.natCast_eq_natCast_iff' x.val 1 2).1 (by simpa using h)
    simpa using this
  · intro h
    rw [ZMod.natCast_eq_iff]
    exact ⟨x.val / 2, by simp [ZMod.val_one]; omega⟩

/-! ## The coin model -/

/-- Doubling `ZMod (2^(t+1)) → ZMod (2^(t+2))`, `a ↦ 2a`. -/
def dbl (t : ℕ) (a : ZMod (2 ^ (t + 1))) : ZMod (2 ^ (t + 2)) := ((2 * a.val : ℕ) : ZMod (2 ^ (t + 2)))

/-- `A t ε = 2^{t+1} Z_t`, built by adding the finest coin `ε 0`: `A_{t+1} = 3^{-ε}(2A_t + ε)`. -/
def A : (t : ℕ) → (Fin t → Bool) → ZMod (2 ^ (t + 1))
  | 0, _ => 0
  | t + 1, ε => (if ε 0 then inv3 (t + 2) else 1) *
      (dbl t (A t (Fin.tail ε)) + if ε 0 then 1 else 0)

/-- The law of `A t` (a pmf on `ZMod (2^(t+1))`). -/
def law (t : ℕ) (y : ZMod (2 ^ (t + 1))) : ℝ :=
  (2 ^ t : ℝ)⁻¹ * ∑ ε : Fin t → Bool, if A t ε = y then 1 else 0

/-- `g t ξ = E e(ξ Z_t) = 2^{-t} Σ_ε e(ξ A_t(ε) / 2^{t+1})` (syrac2's `ĝ_t`). -/
def g (t : ℕ) (ξ : ZMod (2 ^ (t + 1))) : ℂ :=
  (2 ^ t : ℂ)⁻¹ * ∑ ε : Fin t → Bool, ZMod.stdAddChar (ξ * A t ε)

/-- `g t` is the DFT of the pmf `law t` (at `-ξ`, since `ZMod.dft` has kernel `e(-xξ/N)`). -/
theorem g_eq_ft (t : ℕ) (ξ : ZMod (2 ^ (t + 1))) : g t ξ = ft (law t) (-ξ) := by
  classical
  rw [g, ft_apply]
  unfold law
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sum,
    apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat]
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun ε _ => ?_
  rw [sum_ite_eq]
  simp only [mem_univ, ite_true]
  rw [show -(A t ε * -ξ) = ξ * A t ε by ring]; ring

lemma g_zero (t : ℕ) : g t 0 = 1 := by
  simp [g]

lemma norm_g_neg (t : ℕ) (ξ : ZMod (2 ^ (t + 1))) : ‖g t (-ξ)‖ = ‖g t ξ‖ := by
  rw [g_eq_ft, g_eq_ft, neg_neg, norm_ft_neg]

lemma stdAddChar_dbl (t : ℕ) (ξ : ZMod (2 ^ (t + 2))) (a : ZMod (2 ^ (t + 1))) :
    ZMod.stdAddChar (ξ * dbl t a) = ZMod.stdAddChar (red (by omega : t + 1 ≤ t + 2) ξ * a) := by
  have h1 : ξ * dbl t a = (((ξ.val * (2 * a.val) : ℕ) : ℤ) : ZMod (2 ^ (t + 2))) := by
    rw [dbl]; push_cast; rw [ZMod.natCast_zmod_val]
  have h2 : red (by omega : t + 1 ≤ t + 2) ξ * a =
      (((ξ.val * a.val : ℕ) : ℤ) : ZMod (2 ^ (t + 1))) := by
    rw [red, ZMod.castHom_apply, ZMod.cast_eq_val]; push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [show (2 : ℂ) ^ (t + 2) = 2 ^ (t + 1) * 2 by ring]
  field_simp

/-- **Exact one-step recursion** (syrac2 §1.1, `s = 1`). -/
theorem g_succ (t : ℕ) (ξ : ZMod (2 ^ (t + 2))) :
    g (t + 1) ξ = (1 / 2 : ℂ) * (g t (red (by omega) ξ) +
      ZMod.stdAddChar (ξ * inv3 (t + 2)) * g t (red (by omega) (ξ * inv3 (t + 2)))) := by
  rw [g, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, A, Fin.cons_zero, Fin.tail_cons, ite_true,
    Bool.false_eq_true, ite_false, one_mul, add_zero]
  rw [g, g, mul_sum, mul_sum]
  have e1 : ∀ ε : Fin t → Bool, ZMod.stdAddChar (ξ * (inv3 (t + 2) * (dbl t (A t ε) + 1))) =
      ZMod.stdAddChar (ξ * inv3 (t + 2)) *
        ZMod.stdAddChar (red (by omega : t + 1 ≤ t + 2) (ξ * inv3 (t + 2)) * A t ε) := by
    intro ε
    rw [← stdAddChar_dbl, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [e1, stdAddChar_dbl, ← mul_sum]
  rw [pow_succ]
  ring

/-! ## Injectivity of the coin map and Parseval -/

lemma dbl_injective (t : ℕ) : Function.Injective (dbl t) := by
  intro a b h
  rw [dbl, dbl, ZMod.natCast_eq_natCast_iff'] at h
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hp : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact ZMod.val_injective _ (by omega)

lemma par_A_succ (t : ℕ) (ε : Fin (t + 1) → Bool) :
    par (t + 1) (A (t + 1) ε) = if ε 0 then 1 else 0 := by
  have hd : par (t + 1) (dbl t (A t (Fin.tail ε))) = 0 := by
    rw [dbl, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  simp only [A]
  rw [map_mul, map_add, hd, zero_add]
  split_ifs <;> simp [par_inv3]

theorem A_injective (t : ℕ) : Function.Injective (A t) := by
  induction t with
  | zero => intro a b _; funext i; exact i.elim0
  | succ t ih =>
    intro ε ε' h
    have h0 : ε 0 = ε' 0 := by
      have := congrArg (par (t + 1)) h
      rw [par_A_succ, par_A_succ] at this
      cases h1 : ε 0 <;> cases h2 : ε' 0 <;> simp_all
    have ht : Fin.tail ε = Fin.tail ε' := by
      apply ih
      apply dbl_injective
      simp only [A] at h
      rw [h0] at h
      cases hb : ε' 0
      · simpa [hb] using h
      · simp only [hb, ite_true] at h
        have := congrArg (fun x => 3 * x) h
        simp only [← mul_assoc, three_mul_inv3, one_mul] at this
        simpa using this
    rw [← Fin.cons_self_tail ε, ← Fin.cons_self_tail ε', h0, ht]

lemma card_coins (t : ℕ) : (Fintype.card (Fin t → Bool) : ℝ) = 2 ^ t := by
  simp

/-- `Σ_y law(y)² = 2^{-t}` (the coin map is injective). -/
lemma sum_law_sq (t : ℕ) : ∑ y, law t y ^ 2 = (2 ^ t : ℝ)⁻¹ := by
  classical
  set c : ZMod (2 ^ (t + 1)) → ℝ := fun y => ∑ ε : Fin t → Bool, if A t ε = y then 1 else 0
  have hc : ∀ y, c y ^ 2 = c y := by
    intro y
    have : c y = ((univ.filter fun ε => A t ε = y).card : ℝ) := by
      simp [c, Finset.sum_boole]
    have hle : (univ.filter fun ε => A t ε = y).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => A_injective t (by
        simp only [mem_filter] at ha hb; rw [ha.2, hb.2])
    rw [this]
    interval_cases (univ.filter fun ε => A t ε = y).card <;> simp
  have hsum : ∑ y, c y = 2 ^ t := by
    simp only [c]; rw [sum_comm]; simp [sum_ite_eq]
  have : ∀ y, law t y ^ 2 = ((2 ^ t : ℝ)⁻¹) ^ 2 * c y := by
    intro y; rw [law, mul_pow, hc]
  rw [sum_congr rfl fun y _ => this y, ← mul_sum, hsum]
  field_simp

/-- **Parseval**: `Σ_ξ |g_t ξ|² = 2`. -/
theorem parseval_g (t : ℕ) : ∑ ξ, ‖g t ξ‖ ^ 2 = 2 := by
  have : ∑ ξ, ‖g t ξ‖ ^ 2 = ∑ ξ, ‖ft (law t) ξ‖ ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod (2 ^ (t + 1))))]
    refine sum_congr rfl fun ξ _ => ?_
    simp [g_eq_ft]
  rw [this, parseval, sum_law_sq]
  push_cast
  rw [pow_succ]; field_simp

/-- `Σ_{ξ ≠ 0} |g_t ξ|² = 1`. -/
theorem sum_erase_zero (t : ℕ) : ∑ ξ ∈ univ.erase 0, ‖g t ξ‖ ^ 2 = 1 := by
  have := parseval_g t
  rw [← Finset.add_sum_erase _ _ (mem_univ 0), g_zero, norm_one] at this
  linarith

/-! ## Renewal (syrac2 §1.4, after the triangle inequality) -/

lemma pascal_sum (a : ℕ → ℝ) (j : ℕ) :
    ∑ x ∈ range (j + 2), ((j + 1).choose x : ℝ) * a x =
      ∑ x ∈ range (j + 1), (j.choose x : ℝ) * a x +
        ∑ x ∈ range (j + 1), (j.choose x : ℝ) * a (x + 1) := by
  rw [sum_range_succ' _ (j + 1)]
  simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib]
  have h1 : ∑ x ∈ range (j + 1), (j.choose (x + 1) : ℝ) * a (x + 1) + ((j + 1).choose 0 : ℝ) * a 0 =
      ∑ x ∈ range (j + 1), (j.choose x : ℝ) * a x := by
    rw [sum_range_succ, Nat.choose_succ_self, sum_range_succ' (fun x => (j.choose x : ℝ) * a x)]
    simp
  linarith [h1]

/-- Number of heads of a coin string. -/
def heads {j : ℕ} (F : Fin j → Bool) : ℕ := ∑ i, (F i).toNat

lemma heads_cons {j : ℕ} (b : Bool) (F : Fin j → Bool) :
    heads (Fin.cons b F : Fin (j + 1) → Bool) = heads F + b.toNat := by
  simp only [heads, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

/-- **Renewal identity** (syrac2 §1.4, exact). With `t = k + j`, splitting off the `j` fine coins
`F`, `ĝ_t(ξ) = E_F[c_F · ĝ_k(ξ 3^{-O(F)} mod 2^{k+1})]` with unimodular phases `c_F`
(`= e(ξ Z^F)`) and `O(F)` the number of heads of `F`. -/
theorem renewal_eq (k : ℕ) : ∀ (j t : ℕ) (h : k + j = t) (ξ : ZMod (2 ^ (t + 1))),
    ∃ c : (Fin j → Bool) → ℂ, (∀ F, ‖c F‖ = 1) ∧
      g t ξ = (2 ^ j : ℂ)⁻¹ * ∑ F : Fin j → Bool,
        c F * g k (red (by omega : k + 1 ≤ t + 1) (ξ * inv3 (t + 1) ^ heads F)) := by
  intro j
  induction j with
  | zero =>
    intro t h ξ
    obtain rfl : t = k := by omega
    refine ⟨fun _ => 1, fun _ => norm_one, ?_⟩
    simp [red_self, heads]
  | succ j ih =>
    intro t h ξ
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h' : k + j = t := by omega
    obtain ⟨c1, hc1, e1⟩ := ih t h' (red (by omega : t + 1 ≤ t + 2) ξ)
    obtain ⟨c2, hc2, e2⟩ := ih t h' (red (by omega : t + 1 ≤ t + 2) (ξ * inv3 (t + 2)))
    have r1 : ∀ x, red (by omega : k + 1 ≤ t + 1) (red (by omega : t + 1 ≤ t + 2) ξ * inv3 (t + 1) ^ x)
        = red (by omega : k + 1 ≤ t + 2) (ξ * inv3 (t + 2) ^ x) := by
      intro x
      rw [← red_inv3 (show t + 1 ≤ t + 2 by omega), ← map_pow, ← map_mul, red_red]
    have r2 : ∀ x, red (by omega : k + 1 ≤ t + 1)
        (red (by omega : t + 1 ≤ t + 2) (ξ * inv3 (t + 2)) * inv3 (t + 1) ^ x)
        = red (by omega : k + 1 ≤ t + 2) (ξ * inv3 (t + 2) ^ (x + 1)) := by
      intro x
      rw [← red_inv3 (show t + 1 ≤ t + 2 by omega), ← map_pow, ← map_mul, red_red]
      congr 1; ring
    simp only [r1] at e1
    simp only [r2] at e2
    refine ⟨fun F => if F 0 then ZMod.stdAddChar (ξ * inv3 (t + 2)) * c2 (Fin.tail F)
      else c1 (Fin.tail F), ?_, ?_⟩
    · intro F
      dsimp only
      split_ifs
      · rw [norm_mul, norm_stdAddChar, one_mul, hc2]
      · exact hc1 _
    · rw [g_succ, e1, e2, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, ite_true,
        Bool.false_eq_true, ite_false, heads_cons, Bool.toNat_true, Bool.toNat_false, add_zero]
      simp_rw [mul_assoc (ZMod.stdAddChar (ξ * inv3 (t + 2))), ← mul_sum]
      rw [show (2 : ℂ) ^ (j + 1) = 2 ^ j * 2 by ring]
      ring

/-- **Renewal bound.** Splitting the `t = k + j` coins into the `k` coarse ones and the `j` fine
ones, the coarse block is `3^{-O}` times an independent level-`k` copy (`O` = number of fine
heads), so `|g_t(ξ)| ≤ E|g_k(ξ 3^{-O} mod 2^{k+1})|` with `O ~ Bin(j, ½)`. -/
theorem renewal_le (k : ℕ) : ∀ (j t : ℕ) (h : k + j = t) (ξ : ZMod (2 ^ (t + 1))),
    ‖g t ξ‖ ≤ (2 ^ j : ℝ)⁻¹ * ∑ x ∈ range (j + 1),
      (j.choose x : ℝ) * ‖g k (red (by omega : k + 1 ≤ t + 1) (ξ * inv3 (t + 1) ^ x))‖ := by
  intro j
  induction j with
  | zero =>
    intro t h ξ
    obtain rfl : t = k := by omega
    simp [red_self]
  | succ j ih =>
    intro t h ξ
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h' : k + j = t := by omega
    have b1 := ih t h' (red (by omega : t + 1 ≤ t + 2) ξ)
    have b2 := ih t h' (red (by omega : t + 1 ≤ t + 2) (ξ * inv3 (t + 2)))
    have e1 : ∀ x, red (by omega : k + 1 ≤ t + 1) (red (by omega : t + 1 ≤ t + 2) ξ * inv3 (t + 1) ^ x)
        = red (by omega : k + 1 ≤ t + 2) (ξ * inv3 (t + 2) ^ x) := by
      intro x
      rw [← red_inv3 (show t + 1 ≤ t + 2 by omega), ← map_pow, ← map_mul, red_red]
    have e2 : ∀ x, red (by omega : k + 1 ≤ t + 1)
        (red (by omega : t + 1 ≤ t + 2) (ξ * inv3 (t + 2)) * inv3 (t + 1) ^ x)
        = red (by omega : k + 1 ≤ t + 2) (ξ * inv3 (t + 2) ^ (x + 1)) := by
      intro x
      rw [← red_inv3 (show t + 1 ≤ t + 2 by omega), ← map_pow, ← map_mul, red_red]
      congr 1; ring
    simp only [e1] at b1
    simp only [e2] at b2
    set a : ℕ → ℝ := fun x => ‖g k (red (by omega : k + 1 ≤ t + 2) (ξ * inv3 (t + 2) ^ x))‖
      with ha
    have hstep : ‖g (t + 1) ξ‖ ≤ (1 / 2) * ‖g t (red (by omega : t + 1 ≤ t + 2) ξ)‖ +
        (1 / 2) * ‖g t (red (by omega : t + 1 ≤ t + 2) (ξ * inv3 (t + 2)))‖ := by
      rw [g_succ, norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
      rw [norm_mul, norm_stdAddChar, one_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith
    refine hstep.trans ?_
    have hp := pascal_sum a j
    calc (1 / 2) * ‖g t (red (by omega : t + 1 ≤ t + 2) ξ)‖ +
          (1 / 2) * ‖g t (red (by omega : t + 1 ≤ t + 2) (ξ * inv3 (t + 2)))‖
        ≤ (1 / 2) * ((2 ^ j : ℝ)⁻¹ * ∑ x ∈ range (j + 1), (j.choose x : ℝ) * a x) +
          (1 / 2) * ((2 ^ j : ℝ)⁻¹ * ∑ x ∈ range (j + 1), (j.choose x : ℝ) * a (x + 1)) := by
          gcongr
      _ = (2 ^ (j + 1) : ℝ)⁻¹ * ∑ x ∈ range (j + 1 + 1), ((j + 1).choose x : ℝ) * a x := by
          rw [hp, pow_succ]; field_simp

/-! ## The 3-orbit mod `2^{k+1}`: distinct points, and `±` never meet -/

lemma int_three_pow (j : ℕ) : ∃ u : ℤ, (3 : ℤ) ^ (2 ^ (j + 1)) = 1 + 2 ^ (j + 3) * (2 * u + 1) := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u + 2 ^ (j + 1) * (2 * u + 1) ^ 2, ?_⟩
    rw [show 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 by ring, pow_mul, hu]
    ring

lemma two_pow_eq_zero (n : ℕ) : (2 : ZMod (2 ^ n)) ^ n = 0 := by
  have := ZMod.natCast_self (2 ^ n)
  push_cast at this
  exact this

lemma three_pow_two_pow (j : ℕ) : (3 : ZMod (2 ^ (j + 2 + 1))) ^ (2 ^ (j + 1)) = 1 := by
  obtain ⟨u, hu⟩ := int_three_pow j
  have := congrArg (fun z : ℤ => (z : ZMod (2 ^ (j + 2 + 1)))) hu
  push_cast at this
  rw [this, show j + 3 = j + 2 + 1 by ring, two_pow_eq_zero]
  ring

lemma three_pow_two_pow_ne (j : ℕ) : ¬ (3 : ZMod (2 ^ (j + 2 + 1))) ^ (2 ^ j) = 1 := by
  cases j with
  | zero => decide
  | succ i =>
    intro h
    obtain ⟨u, hu⟩ := int_three_pow i
    have hz : ((((3 : ℤ) ^ (2 ^ (i + 1)) - 1 : ℤ)) : ZMod (2 ^ (i + 1 + 2 + 1))) = 0 := by
      push_cast; rw [h, sub_self]
    rw [hu, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    push_cast at hz
    rw [show (1 : ℤ) + 2 ^ (i + 3) * (2 * u + 1) - 1 = 2 ^ (i + 3) * (2 * u + 1) by ring,
      show (2 : ℤ) ^ (i + 1 + 2 + 1) = 2 ^ (i + 3) * 2 by ring] at hz
    have := (mul_dvd_mul_iff_left (pow_ne_zero (i + 3) (two_ne_zero' ℤ))).1 hz
    omega

lemma orderOf_three (j : ℕ) : orderOf (3 : ZMod (2 ^ (j + 2 + 1))) = 2 ^ (j + 1) :=
  orderOf_eq_prime_pow (three_pow_two_pow_ne j) (three_pow_two_pow j)

lemma eq_zero_of_three_pow (j d : ℕ) (hd : d < 2 ^ (j + 1))
    (h : (3 : ZMod (2 ^ (j + 2 + 1))) ^ d = 1) : d = 0 :=
  Nat.eq_zero_of_dvd_of_lt (orderOf_three j ▸ orderOf_dvd_of_pow_eq_one h) hd

lemma three_pow_ne_neg_one_eight (d : ℕ) : (3 : ZMod 8) ^ d ≠ -1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
  · rw [pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide, one_pow]; decide
  · rw [pow_succ, pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide, one_pow]; decide

/-- Cancelling a unit `u` and `3^{-x}`: `u 3^{-x} = c · u 3^{-(x+d)}` forces `3^d = c`. -/
lemma cancel {n x d : ℕ} {u c : ZMod (2 ^ n)} (hu : IsUnit u)
    (h : u * inv3 n ^ x = c * (u * inv3 n ^ (x + d))) : (3 : ZMod (2 ^ n)) ^ d = c := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hA : (3 : ZMod (2 ^ n)) ^ x * inv3 n ^ x = 1 := by
    rw [← mul_pow, three_mul_inv3, one_pow]
  have hB : (3 : ZMod (2 ^ n)) ^ d * 3 ^ x * inv3 n ^ (x + d) = 1 := by
    rw [← pow_add, add_comm d x, ← mul_pow, three_mul_inv3, one_pow]
  linear_combination ((3 : ZMod (2 ^ n)) ^ d * 3 ^ x * v) * h - ((3 : ZMod (2 ^ n)) ^ d * u * v) * hA
    - (3 : ZMod (2 ^ n)) ^ d * hv + (c * u * v) * hB + c * hv

lemma isUnit_of_odd {n : ℕ} (u : ZMod (2 ^ n)) (hu : Odd u.val) : IsUnit u := by
  have := (ZMod.isUnit_iff_coprime u.val (2 ^ n)).2
    (Nat.Coprime.pow_right n (Nat.coprime_two_right.2 hu))
  rwa [ZMod.natCast_zmod_val] at this

lemma par_orbit {k : ℕ} (u : ZMod (2 ^ (k + 1))) (hu : Odd u.val) (x : ℕ) :
    par k (u * inv3 (k + 1) ^ x) = 1 := by
  rw [map_mul, map_pow, par_inv3, one_pow, mul_one, par_eq_one_iff]; exact hu

/-- **Orbit mass.** For `k ≥ 2`, `M < 2^{k-1}` and `u` odd, the `2(M+1)` points `±u 3^{-x}`
(`x ≤ M`) are distinct and nonzero mod `2^{k+1}`, so by Parseval and `|g(-η)| = |g(η)|`,
`Σ_{x ≤ M} |g_k(u 3^{-x})|² ≤ 1/2`. -/
theorem orbit_sum_le (k M : ℕ) (hk : 2 ≤ k) (hM : M < 2 ^ (k - 1)) (u : ZMod (2 ^ (k + 1)))
    (hu : Odd u.val) :
    ∑ x ∈ range (M + 1), ‖g k (u * inv3 (k + 1) ^ x)‖ ^ 2 ≤ 1 / 2 := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hM' : M < 2 ^ (j + 1) := by simpa using hM
  have hU := isUnit_of_odd u hu
  set η : ℕ → ZMod (2 ^ (j + 2 + 1)) := fun x => u * inv3 (j + 2 + 1) ^ x with hη
  have hinj : Set.InjOn η (range (M + 1)) := by
    have key : ∀ x y, x ≤ y → y ≤ M → η x = η y → x = y := by
      intro x y hxy hy h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      have := cancel (c := 1) hU (by rw [one_mul]; exact h)
      have := eq_zero_of_three_pow j d (by omega) this
      omega
    intro x hx y hy h
    simp only [coe_range, Set.mem_Iio] at hx hy
    rcases le_total x y with hxy | hxy
    · exact key x y hxy (by omega) h
    · exact (key y x hxy (by omega) h.symm).symm
  have hneg : ∀ x y, η x ≠ -η y := by
    have key : ∀ x y, x ≤ y → η x ≠ -η y := by
      intro x y hxy h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      have h3 := cancel (c := -1) hU (by rw [neg_one_mul]; exact h)
      have h8 : (8 : ℕ) ∣ 2 ^ (j + 2 + 1) := by
        rw [show 2 ^ (j + 2 + 1) = 8 * 2 ^ j by ring]; exact dvd_mul_right _ _
      have := congrArg (ZMod.castHom h8 (ZMod 8)) h3
      rw [map_pow, map_neg, map_one, map_ofNat] at this
      exact three_pow_ne_neg_one_eight d this
    intro x y h
    rcases le_total x y with hxy | hxy
    · exact key x y hxy h
    · exact key y x hxy (by rw [h, neg_neg])
  have hinj' : Set.InjOn (fun x => -η x) (range (M + 1)) :=
    fun x hx y hy h => hinj hx hy (neg_inj.1 h)
  have hdisj : Disjoint ((range (M + 1)).image η) ((range (M + 1)).image fun x => -η x) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [mem_image] at hz1 hz2
    obtain ⟨x, -, rfl⟩ := hz1
    obtain ⟨y, -, hy⟩ := hz2
    exact hneg x y hy.symm
  have hne : ∀ x, η x ≠ 0 := by
    intro x h
    have := par_orbit u hu x
    rw [show u * inv3 (j + 2 + 1) ^ x = η x from rfl, h, map_zero] at this
    exact absurd this (by decide)
  have hsub : (range (M + 1)).image η ∪ (range (M + 1)).image (fun x => -η x) ⊆ univ.erase 0 := by
    intro z hz
    simp only [mem_union, mem_image] at hz
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    rcases hz with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
    · exact hne x
    · exact neg_ne_zero.2 (hne x)
  have s1 : ∑ x ∈ range (M + 1), ‖g (j + 2) (η x)‖ ^ 2 =
      ∑ z ∈ (range (M + 1)).image η, ‖g (j + 2) z‖ ^ 2 := (sum_image (f := fun z => ‖g (j + 2) z‖ ^ 2) hinj).symm
  have s2 : ∑ x ∈ range (M + 1), ‖g (j + 2) (η x)‖ ^ 2 =
      ∑ z ∈ (range (M + 1)).image (fun x => -η x), ‖g (j + 2) z‖ ^ 2 := by
    rw [sum_image hinj']; simp only [norm_g_neg]
  have hu2 := sum_union hdisj (f := fun z => ‖g (j + 2) z‖ ^ 2)
  have hle := sum_le_sum_of_subset_of_nonneg hsub (f := fun z => ‖g (j + 2) z‖ ^ 2)
    (fun _ _ _ => by positivity)
  have h1 := sum_erase_zero (j + 2)
  show ∑ x ∈ range (M + 1), ‖g (j + 2) (η x)‖ ^ 2 ≤ 1 / 2
  linarith

/-! ## The theorem -/

/-- **Theorem 1 (syrac2, `s = 1`), collision form.** For `k ≥ 2`, `M < 2^{k-1}`, `t = k + M`
and odd `ξ`: `|ĝ_t(ξ)|² ≤ ½ · P(Bin(M,½) = Bin'(M,½)) = ½ · C(2M,M)/4^M`. -/
theorem sq_norm_le_collision (k M t : ℕ) (hk : 2 ≤ k) (hM : M < 2 ^ (k - 1)) (ht : k + M = t)
    (ξ : ZMod (2 ^ (t + 1))) (hξ : Odd ξ.val) :
    ‖g t ξ‖ ^ 2 ≤ ((2 * M).choose M / 4 ^ M : ℝ) / 2 := by
  have hr := renewal_le k M t ht ξ
  set u := red (by omega : k + 1 ≤ t + 1) ξ with hu_def
  have hu : Odd u.val := by
    rw [← par_eq_one_iff]
    have hc : (par k).comp (red (by omega : k + 1 ≤ t + 1)) = par t := RingHom.ext_zmod _ _
    have : par k u = par t ξ := by rw [hu_def, ← RingHom.comp_apply, hc]
    rw [this, par_eq_one_iff]; exact hξ
  have e : ∀ x, red (by omega : k + 1 ≤ t + 1) (ξ * inv3 (t + 1) ^ x) = u * inv3 (k + 1) ^ x := by
    intro x; rw [map_mul, map_pow, red_inv3]
  simp only [e] at hr
  set a : ℕ → ℝ := fun x => ‖g k (u * inv3 (k + 1) ^ x)‖ with ha
  have cs := sum_mul_sq_le_sq_mul_sq (range (M + 1)) (fun x => (M.choose x : ℝ)) a
  have hcoll : ∑ x ∈ range (M + 1), (M.choose x : ℝ) ^ 2 = ((2 * M).choose M : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq M
  have horb : ∑ x ∈ range (M + 1), a x ^ 2 ≤ 1 / 2 := orbit_sum_le k M hk hM u hu
  have hS : (∑ x ∈ range (M + 1), (M.choose x : ℝ) * a x) ^ 2 ≤ ((2 * M).choose M : ℝ) * (1 / 2) := by
    refine cs.trans ?_
    rw [hcoll]
    exact mul_le_mul_of_nonneg_left horb (by positivity)
  calc ‖g t ξ‖ ^ 2 ≤ ((2 ^ M : ℝ)⁻¹ * ∑ x ∈ range (M + 1), (M.choose x : ℝ) * a x) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hr 2
    _ = ((2 ^ M : ℝ)⁻¹) ^ 2 * (∑ x ∈ range (M + 1), (M.choose x : ℝ) * a x) ^ 2 := mul_pow _ _ _
    _ ≤ ((2 ^ M : ℝ)⁻¹) ^ 2 * (((2 * M).choose M : ℝ) * (1 / 2)) := by gcongr
    _ = ((2 * M).choose M / 4 ^ M : ℝ) / 2 := by
        rw [show (4 : ℝ) ^ M = (2 ^ M) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp

/-- The 2-adic Syrac energy `E_t = Σ_{ξ odd} |ĝ_t(ξ)|⁴`. -/
def E (t : ℕ) : ℝ := ∑ ξ ∈ univ.filter (fun ξ : ZMod (2 ^ (t + 1)) => Odd ξ.val), ‖g t ξ‖ ^ 4

lemma E_nonneg (t : ℕ) : 0 ≤ E t := sum_nonneg fun _ _ => by positivity

/-- `E_t ≤ sup_{ξ odd} |ĝ_t(ξ)|² · Σ_{ξ odd} |ĝ_t|² ≤ sup²`. -/
theorem E_le_of_sq_le {t : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ξ : ZMod (2 ^ (t + 1)), Odd ξ.val → ‖g t ξ‖ ^ 2 ≤ B) : E t ≤ B := by
  classical
  have hsub : univ.filter (fun ξ : ZMod (2 ^ (t + 1)) => Odd ξ.val) ⊆ univ.erase 0 := by
    intro ξ hξ
    simp only [mem_filter] at hξ
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    rintro rfl
    simp [ZMod.val_zero] at hξ
  have h1 : ∑ ξ ∈ univ.filter (fun ξ : ZMod (2 ^ (t + 1)) => Odd ξ.val), ‖g t ξ‖ ^ 2 ≤ 1 := by
    rw [← sum_erase_zero t]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  calc E t = ∑ ξ ∈ univ.filter (fun ξ : ZMod (2 ^ (t + 1)) => Odd ξ.val),
        ‖g t ξ‖ ^ 2 * ‖g t ξ‖ ^ 2 := by
        unfold E; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ ξ ∈ univ.filter (fun ξ : ZMod (2 ^ (t + 1)) => Odd ξ.val), B * ‖g t ξ‖ ^ 2 := by
        refine sum_le_sum fun ξ hξ => ?_
        exact mul_le_mul_of_nonneg_right (h ξ (mem_filter.1 hξ).2) (by positivity)
    _ = B * ∑ ξ ∈ univ.filter (fun ξ : ZMod (2 ^ (t + 1)) => Odd ξ.val), ‖g t ξ‖ ^ 2 := by
        rw [mul_sum]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left h1 hB
    _ = B := mul_one B

/-- **Corollary (a), collision form.** `E_t ≤ ½ · C(2M,M)/4^M`. -/
theorem E_le_collision (k M t : ℕ) (hk : 2 ≤ k) (hM : M < 2 ^ (k - 1)) (ht : k + M = t) :
    E t ≤ ((2 * M).choose M / 4 ^ M : ℝ) / 2 :=
  E_le_of_sq_le (by positivity) fun ξ hξ => sq_norm_le_collision k M t hk hM ht ξ hξ

/-! ## The binomial collision bound `(C(2M,M)/4^M)² ≤ 1/(3M+1)` -/

lemma centralBinom_sq_mul_le (M : ℕ) : Nat.centralBinom M ^ 2 * (3 * M + 1) ≤ 16 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 := Nat.succ_mul_centralBinom_succ M
    have hpoly : (2 * M + 1) ^ 2 * (3 * M + 4) ≤ 4 * (M + 1) ^ 2 * (3 * M + 1) := by
      ring_nf; nlinarith
    have key : (M + 1) ^ 2 * (Nat.centralBinom (M + 1) ^ 2 * (3 * (M + 1) + 1)) ≤
        (M + 1) ^ 2 * 16 ^ (M + 1) := by
      calc (M + 1) ^ 2 * (Nat.centralBinom (M + 1) ^ 2 * (3 * (M + 1) + 1))
          = 4 * ((2 * M + 1) ^ 2 * (3 * M + 4)) * Nat.centralBinom M ^ 2 := by
            rw [← mul_assoc, ← mul_pow, h1]; ring
        _ ≤ 4 * (4 * (M + 1) ^ 2 * (3 * M + 1)) * Nat.centralBinom M ^ 2 := by gcongr
        _ = 16 * (M + 1) ^ 2 * (Nat.centralBinom M ^ 2 * (3 * M + 1)) := by ring
        _ ≤ 16 * (M + 1) ^ 2 * 16 ^ M := by gcongr
        _ = (M + 1) ^ 2 * 16 ^ (M + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- **Stage 3.** `P(Bin(M,½) = Bin'(M,½))² = (C(2M,M)/4^M)² ≤ 1/(3M+1)`. -/
theorem collision_sq_le (M : ℕ) : ((2 * M).choose M / 4 ^ M : ℝ) ^ 2 ≤ 1 / (3 * M + 1) := by
  have h := centralBinom_sq_mul_le M
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : (((2 * M).choose M : ℕ) : ℝ) ^ 2 * (3 * M + 1) ≤ (16 : ℝ) ^ M := by exact_mod_cast h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), ← pow_mul,
    show (4 : ℝ) ^ (M * 2) = 16 ^ M by rw [pow_mul']; norm_num]
  linarith

/-- `|ĝ_t(ξ)|⁴ ≤ 1/(4(3M+1))` for odd `ξ` (`k ≥ 2`, `M < 2^{k-1}`, `t = k + M`). -/
theorem pow_four_le (k M t : ℕ) (hk : 2 ≤ k) (hM : M < 2 ^ (k - 1)) (ht : k + M = t)
    (ξ : ZMod (2 ^ (t + 1))) (hξ : Odd ξ.val) :
    ‖g t ξ‖ ^ 4 ≤ 1 / (4 * (3 * M + 1)) := by
  have h := sq_norm_le_collision k M t hk hM ht ξ hξ
  have hc := collision_sq_le M
  calc ‖g t ξ‖ ^ 4 = (‖g t ξ‖ ^ 2) ^ 2 := by ring
    _ ≤ (((2 * M).choose M / 4 ^ M : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = ((2 * M).choose M / 4 ^ M : ℝ) ^ 2 / 4 := by ring
    _ ≤ (1 / (3 * M + 1)) / 4 := by gcongr
    _ = 1 / (4 * (3 * M + 1)) := by field_simp

/-- `E_t² ≤ 1/(4(3M+1))`. -/
theorem E_sq_le (k M t : ℕ) (hk : 2 ≤ k) (hM : M < 2 ^ (k - 1)) (ht : k + M = t) :
    E t ^ 2 ≤ 1 / (4 * (3 * M + 1)) := by
  have h := E_le_collision k M t hk hM ht
  have hc := collision_sq_le M
  calc E t ^ 2 ≤ (((2 * M).choose M / 4 ^ M : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (E_nonneg t) h 2
    _ = ((2 * M).choose M / 4 ^ M : ℝ) ^ 2 / 4 := by ring
    _ ≤ (1 / (3 * M + 1)) / 4 := by gcongr
    _ = 1 / (4 * (3 * M + 1)) := by field_simp

/-! ## Explicit rate: `k = ⌈log₂ t⌉ + 1` -/

lemma explicit_choice (t : ℕ) (ht : 2 ≤ t) :
    2 ≤ Nat.clog 2 t + 1 ∧ t - (Nat.clog 2 t + 1) < 2 ^ (Nat.clog 2 t + 1 - 1) ∧
      Nat.clog 2 t + 1 + (t - (Nat.clog 2 t + 1)) = t := by
  have h1 : 0 < Nat.clog 2 t := Nat.clog_pos (by norm_num) (by omega)
  have h2 : t ≤ 2 ^ Nat.clog 2 t := Nat.le_pow_clog (by norm_num) t
  have h3 : Nat.clog 2 t ≤ t - 1 := by
    apply Nat.clog_le_of_le_pow
    have := Nat.lt_two_pow_self (n := t - 1)
    omega
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.add_sub_cancel]
  omega

/-- **Explicit rate.** For `t ≥ 2` and odd `ξ`, with `M = t - ⌈log₂ t⌉ - 1`:
`|ĝ_t(ξ)|⁴ ≤ 1/(4(3M+1))`, i.e. `|ĝ_t(ξ)| ≪ t^{-1/4}`. -/
theorem pow_four_le_explicit (t : ℕ) (ht : 2 ≤ t) (ξ : ZMod (2 ^ (t + 1))) (hξ : Odd ξ.val) :
    ‖g t ξ‖ ^ 4 ≤ 1 / (4 * (3 * ((t - (Nat.clog 2 t + 1) : ℕ) : ℝ) + 1)) := by
  obtain ⟨h1, h2, h3⟩ := explicit_choice t ht
  exact pow_four_le _ _ t h1 h2 h3 ξ hξ

/-- **Explicit rate for the energy.** For `t ≥ 2`, `E_t² ≤ 1/(4(3M+1))`, `M = t - ⌈log₂ t⌉ - 1`. -/
theorem E_sq_le_explicit (t : ℕ) (ht : 2 ≤ t) :
    E t ^ 2 ≤ 1 / (4 * (3 * ((t - (Nat.clog 2 t + 1) : ℕ) : ℝ) + 1)) := by
  obtain ⟨h1, h2, h3⟩ := explicit_choice t ht
  exact E_sq_le _ _ t h1 h2 h3

end

end CollatzConjecture.TwoAdicSyracDecay
