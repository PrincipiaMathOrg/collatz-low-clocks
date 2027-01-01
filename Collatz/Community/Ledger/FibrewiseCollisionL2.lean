import Collatz.Community.Ledger.TritMixingPowers

/-!
# Fibrewise L² bound for the affine collision density (specific-point §3.1)

For `α` a unit of `ℤ/3^m` write `Q_m(α, β) = 3^m · P(X − α X' = β)` with `X, X'` independent
copies of the Syracuse variable `syracPMF m` (Mazur's port; Tao's `X_m mod 3^m`), and
`φ_m = ZMod.dft (pmfComplexMass (syracPMF m))` its characteristic function, which equals
`TaoFourier.Schi m ξ` at primitive `ξ` (`TritMixingPowers.pmf_character`).

* `fibre_mean_eq` (finite Parseval):
  `3^{-m} Σ_β Q_m(α,β)² = Σ_ξ |φ_m(ξ)|² |φ_m(αξ)|²`  (any `α`).
* `fibre_mean_le_fourth` (Cauchy–Schwarz, `α` a unit): `≤ Σ_ξ |φ_m(ξ)|⁴`.
* `fourth_split`: `Σ_{ξ mod 3^{n+1}} |φ_{n+1}|⁴ = Σ_{ξ primitive} |φ_{n+1}|⁴ + Σ_{η mod 3^n} |φ_n|⁴`.
* `sum_sq_phi_eq_tritEnergy`: `Σ_ξ |φ_m(ξ)|² = TritCollision.tritEnergy m`.
* `fourth_moment_bounded`: `∃ C, ∀ m, Σ_ξ |φ_m(ξ)|⁴ ≤ C`, from `tao_prop117`
  (via `TritMixingPowers.arbitrary_primitive`) and `TritCollision.trit_energy_bound`.
* `fibre_mean_bounded`: `∃ C, ∀ m (α unit), 3^{-m} Σ_β Q_m(α,β)² ≤ C`, uniformly in `m` and `α`.

The generic part (`ft`, `parseval`, `ft_diffLaw`, `diffLaw_parseval`, `sum_mul_unit_le`) holds for any
real function on any `ZMod N`. Nothing here is about a specific point `β` of a fibre.
-/

namespace CollatzConjecture.FibrewiseCollisionL2
open Finset ComplexConjugate
open Erdos1135.Tao CollatzConjecture.TaoDensity CollatzConjecture.Ceiling.TritCollision
open CollatzConjecture.Ceiling.TritMixingPowers

section Generic

variable {N : ℕ} [NeZero N]

/-- Fourier transform of a real function on `ZMod N` (Mathlib's `ZMod.dft`, kernel `e(-xξ/N)`). -/
noncomputable def ft (f : ZMod N → ℝ) : ZMod N → ℂ := ZMod.dft (fun x => (f x : ℂ))

lemma ft_apply (f : ZMod N → ℝ) (ξ : ZMod N) :
    ft f ξ = ∑ x, ZMod.stdAddChar (-(x * ξ)) * (f x : ℂ) := by
  simp [ft, ZMod.dft_apply, smul_eq_mul]

lemma ft_neg (f : ZMod N → ℝ) (ξ : ZMod N) : ft f (-ξ) = conj (ft f ξ) := by
  rw [ft_apply, ft_apply, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]; congr 2; ring

lemma norm_ft_neg (f : ZMod N → ℝ) (ξ : ZMod N) : ‖ft f (-ξ)‖ = ‖ft f ξ‖ := by
  rw [ft_neg, Complex.norm_conj]

/-- Orthogonality of the characters of `ZMod N`. -/
lemma sum_char (b : ZMod N) :
    ∑ ξ : ZMod N, ZMod.stdAddChar (ξ * b) = if b = 0 then (N : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

/-- **Parseval** on `ZMod N` for a real function. -/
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

/-- The law of `X − α X'` for independent `X, X'` with mass `f` (unnormalised). -/
noncomputable def diffLaw (f : ZMod N → ℝ) (α β : ZMod N) : ℝ :=
  ∑ x, ∑ y, if x - α * y = β then f x * f y else 0

/-- `\hat{law(X − αX')}(ξ) = φ(ξ) φ(−αξ)`. -/
theorem ft_diffLaw (f : ZMod N → ℝ) (α ξ : ZMod N) :
    ft (diffLaw f α) ξ = ft f ξ * ft f (-(α * ξ)) := by
  classical
  rw [ft_apply, ft_apply, ft_apply, sum_mul_sum]
  unfold diffLaw
  simp only [Complex.ofReal_sum, apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_mul,
    Complex.ofReal_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  have : ZMod.stdAddChar (-((x - α * y) * ξ)) =
      ZMod.stdAddChar (-(x * ξ)) * ZMod.stdAddChar (-(y * -(α * ξ))) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [this]; ring

/-- **Fibre identity.** `N Σ_β diffLaw(β)² = Σ_ξ |φ(ξ)|² |φ(αξ)|²`. -/
theorem diffLaw_parseval (f : ZMod N → ℝ) (α : ZMod N) :
    N * ∑ β, diffLaw f α β ^ 2 = ∑ ξ, ‖ft f ξ‖ ^ 2 * ‖ft f (α * ξ)‖ ^ 2 := by
  rw [← parseval]
  refine sum_congr rfl fun ξ _ => ?_
  rw [ft_diffLaw, norm_mul, norm_ft_neg, mul_pow]

/-- Cauchy–Schwarz along the bijection `ξ ↦ αξ`. -/
theorem sum_mul_unit_le (a : ZMod N → ℝ) (α : (ZMod N)ˣ) :
    ∑ ξ, a ξ ^ 2 * a (α * ξ) ^ 2 ≤ ∑ ξ, a ξ ^ 4 := by
  have hperm : ∑ ξ, a (α * ξ) ^ 4 = ∑ ξ, a ξ ^ 4 :=
    Fintype.sum_equiv (Units.mulLeft α) _ _ (fun _ => rfl)
  have : ∀ ξ, a ξ ^ 2 * a (α * ξ) ^ 2 ≤ (a ξ ^ 4 + a (α * ξ) ^ 4) / 2 := fun ξ => by
    nlinarith [sq_nonneg (a ξ ^ 2 - a (α * ξ) ^ 2)]
  calc ∑ ξ, a ξ ^ 2 * a (α * ξ) ^ 2 ≤ ∑ ξ, (a ξ ^ 4 + a (α * ξ) ^ 4) / 2 := sum_le_sum fun ξ _ => this ξ
    _ = ∑ ξ, a ξ ^ 4 := by rw [← sum_div, sum_add_distrib, hperm]; ring

end Generic

section Syracuse

open scoped Classical

variable {n m : ℕ}

/-- The characteristic function `φ_m` of the Syracuse variable mod `3^m`. -/
noncomputable def phi (m : ℕ) : ZMod (3 ^ m) → ℂ := ft (syracPMFMassVector m)

lemma phi_eq_dft (m : ℕ) (ξ : ZMod (3 ^ m)) :
    phi m ξ = ZMod.dft (pmfComplexMass (syracPMF m)) ξ := rfl

/-- At primitive frequencies `φ_m` is Tao's `S_χ(m)` (`pmf_character`, fabianfranz). -/
lemma phi_eq_Schi (hm : 1 ≤ m) {ξ : ZMod (3 ^ m)} (hξ : zmodThreePrimitive m ξ) :
    phi m ξ = TaoFourier.Schi m ξ := pmf_character hm hξ

/-- `Q_m(α, β) = 3^m · P(X − α X' = β)`, the ball density of `law(X − αX')` at depth `m`. -/
noncomputable def Q (m : ℕ) (α β : ZMod (3 ^ m)) : ℝ :=
  3 ^ m * diffLaw (syracPMFMassVector m) α β

/-- **Fibre identity** (specific-point §3.1, first line): for every `α`,
`mean_β Q_m(α,β)² = Σ_ξ |φ_m(ξ)|² |φ_m(αξ)|²`. -/
theorem fibre_mean_eq (m : ℕ) (α : ZMod (3 ^ m)) :
    (∑ β, Q m α β ^ 2) / 3 ^ m = ∑ ξ, ‖phi m ξ‖ ^ 2 * ‖phi m (α * ξ)‖ ^ 2 := by
  rw [phi, ← diffLaw_parseval]
  simp only [Q, mul_pow, ← mul_sum]
  push_cast
  field_simp

/-- **Fibrewise Cauchy–Schwarz**: for a unit `α`, `mean_β Q_m(α,β)² ≤ Σ_ξ |φ_m(ξ)|⁴`. -/
theorem fibre_mean_le_fourth (m : ℕ) (α : (ZMod (3 ^ m))ˣ) :
    (∑ β, Q m α β ^ 2) / 3 ^ m ≤ ∑ ξ, ‖phi m ξ‖ ^ 4 := by
  rw [fibre_mean_eq]
  exact sum_mul_unit_le (fun ξ => ‖phi m ξ‖) α

lemma sum_mass (m : ℕ) : ∑ x, syracPMFMassVector m x = 1 := by
  change ∑ x, (syracPMF m x).toReal = 1
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _, ← tsum_fintype (L := .unconditional _),
    PMF.tsum_coe, ENNReal.toReal_one]

lemma phi_zero (m : ℕ) : phi m 0 = 1 := by
  rw [phi, ft_apply]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
  rw [← Complex.ofReal_sum, sum_mass, Complex.ofReal_one]

/-- `Σ_ξ |φ_m(ξ)|²` is the landed trit energy `TritCollision.tritEnergy m`. -/
theorem sum_sq_phi_eq_tritEnergy (m : ℕ) : ∑ ξ, ‖phi m ξ‖ ^ 2 = tritEnergy m := by
  rw [phi, parseval, show tritEnergy m = (∑ z ∈ range (3 ^ m), (h m z) ^ 2) / (3 : ℝ) ^ m from rfl]
  have e : ∑ z ∈ range (3 ^ m), (h m z) ^ 2 =
      ∑ u : ZMod (3 ^ m), (3 ^ m * syracPMFMassVector m u) ^ 2 :=
    sum_range_zmod m (fun u => (3 ^ m * syracPMFMassVector m u) ^ 2)
  rw [e]
  simp only [mul_pow, ← mul_sum]
  push_cast
  field_simp

/-- The law of `X_n mod 3^r` is that of `X_r`, in summation form. -/
lemma sum_proj {r : ℕ} (hrn : r ≤ n) (g : ZMod (3 ^ r) → ℂ) :
    ∑ x, g (taoZModThreeProjection hrn x) * (syracPMFMassVector n x : ℂ) =
      ∑ y, g y * (syracPMFMassVector r y : ℂ) := by
  have hP : ∀ y, syracPMFMassVector r y =
      ∑ x, if y = taoZModThreeProjection hrn x then syracPMFMassVector n x else 0 := by
    intro y
    change ((syracPMF r) y).toReal = ∑ x, if y = taoZModThreeProjection hrn x then
      ((syracPMF n) x).toReal else 0
    rw [← syracPMF_map_taoZModThreeProjection_eq_of_le hrn, pmf_map_apply_toReal_tsum,
      tsum_fintype (L := .unconditional _)]
  simp_rw [hP, Complex.ofReal_sum, apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, mul_sum,
    mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

lemma three_pow_val_lt (η : ZMod (3 ^ n)) : 3 * η.val < 3 ^ (n + 1) := by
  have := ZMod.val_lt η; rw [pow_succ]; omega

/-- The embedding `ℤ/3^n → 3·ℤ/3^{n+1}`, `η ↦ 3η`. -/
def iota (n : ℕ) (η : ZMod (3 ^ n)) : ZMod (3 ^ (n + 1)) := 3 * (η.val : ZMod (3 ^ (n + 1)))

lemma iota_val (η : ZMod (3 ^ n)) : (iota n η).val = 3 * η.val := by
  rw [iota, show (3 : ZMod (3 ^ (n + 1))) * (η.val : ZMod (3 ^ (n + 1))) =
    ((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))) by push_cast; ring]
  exact ZMod.val_cast_of_lt (three_pow_val_lt η)

lemma iota_injective (n : ℕ) : Function.Injective (iota n) := by
  intro a b hab
  have := congrArg ZMod.val hab
  rw [iota_val, iota_val] at this
  exact ZMod.val_injective _ (by omega)

lemma not_primitive_iff (ξ : ZMod (3 ^ (n + 1))) :
    ¬ zmodThreePrimitive (n + 1) ξ ↔ ∃ η, iota n η = ξ := by
  change ¬¬ (∃ e : ZMod (3 ^ (n + 1)), ξ = 3 * e) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨(e.val : ZMod (3 ^ n)), ?_⟩
    rw [iota, ZMod.val_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val e]
    have hm : 3 * (e.val % 3 ^ n) ≡ 3 * e.val [MOD 3 ^ (n + 1)] := by
      have := Nat.ModEq.mul_left' 3 (Nat.mod_modEq e.val (3 ^ n)); rwa [← pow_succ'] at this
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    push_cast at this
    exact this
  · rintro ⟨η, rfl⟩
    exact ⟨_, rfl⟩

/-- Splitting `ℤ/3^{n+1}` into primitive frequencies and `3·(ℤ/3^n)`. -/
lemma sum_split (F : ZMod (3 ^ (n + 1)) → ℝ) :
    ∑ ξ, F ξ = ∑ ξ ∈ univ.filter (zmodThreePrimitive (n + 1)), F ξ + ∑ η, F (iota n η) := by
  rw [← sum_filter_add_sum_filter_not univ (zmodThreePrimitive (n + 1))]
  congr 1
  have hs : univ.filter (fun ξ => ¬ zmodThreePrimitive (n + 1) ξ) = univ.image (iota n) := by
    ext ξ; simp [not_primitive_iff]
  rw [hs, sum_image fun a _ b _ hab => iota_injective n hab]

/-- `φ_{n+1}(3η) = φ_n(η)`. -/
theorem phi_iota (n : ℕ) (η : ZMod (3 ^ n)) : phi (n + 1) (iota n η) = phi n η := by
  have hle : n ≤ n + 1 := Nat.le_succ n
  rw [phi, phi, ft_apply, ft_apply, ← sum_proj hle (fun y => ZMod.stdAddChar (-(y * η)))]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, taoZModThreeProjection_natCast]
  have e1 : -((x.val : ZMod (3 ^ (n + 1))) * iota n η) =
      ((-(3 * x.val * η.val : ℕ) : ℤ) : ZMod (3 ^ (n + 1))) := by
    rw [iota]; push_cast; ring
  have e2 : -((x.val : ZMod (3 ^ n)) * η) = ((-(x.val * η.val : ℕ) : ℤ) : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val η]
    push_cast; ring
  rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [show ((3 : ℂ) ^ (n + 1)) = 3 * 3 ^ n by ring]
  field_simp

/-- `Σ_{ξ mod 3^{n+1}} |φ_{n+1}|⁴ = Σ_{primitive ξ} |φ_{n+1}|⁴ + Σ_{η mod 3^n} |φ_n|⁴`. -/
theorem fourth_split (n : ℕ) :
    ∑ ξ, ‖phi (n + 1) ξ‖ ^ 4 =
      ∑ ξ ∈ univ.filter (zmodThreePrimitive (n + 1)), ‖phi (n + 1) ξ‖ ^ 4 +
        ∑ η, ‖phi n η‖ ^ 4 := by
  rw [sum_split]; simp only [phi_iota]

lemma fourth_zero : ∑ ξ, ‖phi 0 ξ‖ ^ 4 = 1 := by
  have : Subsingleton (ZMod (3 ^ 0)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [ZMod.card]; norm_num)
  rw [Fintype.sum_subsingleton _ 0, phi_zero]; simp

/-- Primitive part: `Σ_{ξ primitive} |φ_m|⁴ ≤ B² · tritEnergy m` when `|φ_m| ≤ B` there. -/
lemma primitive_fourth_le {B : ℝ}
    (hB : ∀ ξ : ZMod (3 ^ m), zmodThreePrimitive m ξ → ‖phi m ξ‖ ≤ B) :
    ∑ ξ ∈ univ.filter (zmodThreePrimitive m), ‖phi m ξ‖ ^ 4 ≤ B ^ 2 * tritEnergy m := by
  rw [← sum_sq_phi_eq_tritEnergy, mul_sum]
  calc ∑ ξ ∈ univ.filter (zmodThreePrimitive m), ‖phi m ξ‖ ^ 4
      ≤ ∑ ξ ∈ univ.filter (zmodThreePrimitive m), B ^ 2 * ‖phi m ξ‖ ^ 2 := by
        refine sum_le_sum fun ξ hξ => ?_
        have h1 := hB ξ (mem_filter.mp hξ).2
        have h0 := norm_nonneg (phi m ξ)
        have : ‖phi m ξ‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 h1 2
        nlinarith [sq_nonneg ‖phi m ξ‖]
    _ ≤ ∑ ξ, B ^ 2 * ‖phi m ξ‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- **Uniform fourth moment** (specific-point §3.1, second line):
`sup_m Σ_ξ |φ_m(ξ)|⁴ < ∞`. Inputs: `tao_prop117` (through `arbitrary_primitive 2`) and
`trit_energy_bound`. -/
theorem fourth_moment_bounded : ∃ C : ℝ, ∀ m : ℕ, ∑ ξ, ‖phi m ξ‖ ^ 4 ≤ C := by
  obtain ⟨C, hC, hd⟩ := arbitrary_primitive 2
  set K : ℝ := 9 * C ^ 2
  have hK : 0 ≤ K := by positivity
  have hU : ∀ k : ℕ, 1 ≤ k →
      ∑ ξ ∈ univ.filter (zmodThreePrimitive k), ‖phi k ξ‖ ^ 4 ≤ K / (k : ℝ) ^ 2 := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine (primitive_fourth_le (B := C / (k : ℝ) ^ 2) fun ξ hξ => ?_).trans ?_
    · rw [phi_eq_dft]; exact_mod_cast hd.apply hk hξ
    · have hE := trit_energy_bound k
      have h9 : (2 * (k : ℝ) + 1) * (k + 2) ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
      have hkpos : (0 : ℝ) < k := by linarith
      rw [div_pow, ← pow_mul]
      calc C ^ 2 / (k : ℝ) ^ (2 * 2) * tritEnergy k ≤ C ^ 2 / (k : ℝ) ^ (2 * 2) * (9 * k ^ 2) :=
            mul_le_mul_of_nonneg_left (hE.trans h9) (by positivity)
        _ = K / (k : ℝ) ^ 2 := by simp only [K]; field_simp
  have hstep : ∀ n : ℕ, ∑ ξ, ‖phi (n + 1) ξ‖ ^ 4 ≤ 1 + K * (2 - 1 / ((n : ℝ) + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [fourth_split, fourth_zero]
      have := hU 1 le_rfl
      norm_num at this ⊢; linarith
    | succ n ih =>
      rw [fourth_split]
      have := hU (n + 2) (by omega)
      push_cast at this ih ⊢
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have key : K / ((n : ℝ) + 2) ^ 2 ≤ K * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1)) := by
        rw [div_eq_mul_one_div K]
        apply mul_le_mul_of_nonneg_left _ hK
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      have : K * (2 - 1 / ((n : ℝ) + 1)) + K * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1)) =
          K * (2 - 1 / ((n : ℝ) + 1 + 1)) := by ring
      linarith
  refine ⟨1 + 2 * K, fun m => ?_⟩
  cases m with
  | zero => rw [fourth_zero]; linarith
  | succ n =>
    refine (hstep n).trans ?_
    have : 0 ≤ K * (1 / ((n : ℝ) + 1)) := by positivity
    nlinarith

/-- **Fibrewise L² bound** (specific-point §3.1, critic-47 item 3): there is one constant `C`
with `mean_β Q_m(α,β)² ≤ C` for every depth `m` and every unit `α` of `ℤ/3^m`; in particular
in the fibre `α = 4^k` of `A_k`. -/
theorem fibre_mean_bounded :
    ∃ C : ℝ, ∀ (m : ℕ) (α : (ZMod (3 ^ m))ˣ), (∑ β, Q m α β ^ 2) / 3 ^ m ≤ C := by
  obtain ⟨C, hC⟩ := fourth_moment_bounded
  exact ⟨C, fun m α => (fibre_mean_le_fourth m α).trans (hC m)⟩

end Syracuse

end CollatzConjecture.FibrewiseCollisionL2
