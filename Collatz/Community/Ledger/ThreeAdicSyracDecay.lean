import Mathlib

/-!
# Renewal decay of the 3-adic Syrac characteristic function (tau-explicit §3)

The 3-adic twin of `TwoAdicSyracDecay` (lean-36). Statement (tau-explicit.md §3): for `l, k ≥ 1`,
`3 ∤ ξ` and `L = 2·3^{l-1}`,

  `|φ_{l+k}(ξ)| ≤ √(E_l · C_k(L))`,  `C_k(L) = Σ_{r mod L} P(A_k ≡ r mod L)²`,

where `φ_n(ξ) = E e(ξ Syrac_n / 3^n)`, `E_l = Σ_{ξ ∈ (ℤ/3^l)ˣ} |φ_l(ξ)|²` and `A_k = a₁ + … + a_k`.

## Model
* Digit law: any `ν : ℕ → ℝ`, `ν ≥ 0`, summable (Tao's case is `geom`, `Geom(2)` on `{1,2,…}`,
  with `∑' ν = 1`; the decay lemma itself uses neither the shape of `ν` nor its total mass).
* `law n : ZMod (3^n) → ℝ` is the law of `Syrac_n = Σ_{j ≤ n} 3^{j-1} 2^{-a_{[1,j]}} mod 3^n`, built
  by the exact recursion `X_0 = 0`, `X_{n+1} = 2^{-a}(1 + 3 X_n)` (`step`), where `a = a₁` and `X_n`
  is built from `a₂, a₃, …` (independent). Agreement with Tao's word formula is checked numerically
  in `scripts/lean-43/check.py`, not used.
* `phi n ξ = Σ_x law n x · e(ξ x / 3^n)`, `E l = Σ_{u : (ZMod (3^l))ˣ} ‖phi l u‖²`.
* `mult l k : (ZMod (3^l))ˣ → ℝ` is the law of `2^{-A_k} mod 3^l`; `C l k = Σ_v (mult l k v)²`.
* `gap L k : ZMod L → ℝ` is the law of `A_k mod L`.

## Main results
* `orderOf_two`, `isPrimitiveRoot_two`, `two_pow_bijective`: `2` is a primitive root mod `3^(n+1)`;
  `r ↦ 2^{-r}` is a bijection `ZMod (2·3^n) ≃ (ZMod (3^(n+1)))ˣ` (reusable).
* `phi_succ` (exact one-step recursion), `norm_phi_succ_le`, `renewal_le`:
  `‖φ_{l+k}(ξ)‖ ≤ Σ_v mult l k v · ‖φ_l(ξ̄ v)‖` (the renewal split).
* `decay`: `‖φ_{l+k}(ξ)‖ ≤ √(E_l · C l k)` for every unit `ξ` (all `l, k`; Cauchy–Schwarz).
* `C_eq_gap`: `C (l+1) k = Σ_{r : ZMod (2·3^l)} (gap (2·3^l) k r)²` (primitive root).
* `decay_gap`, `decay_geom`: the statement of tau-explicit §3 verbatim, the latter for `Geom(2)`.
-/

namespace CollatzConjecture.ThreeAdicSyracDecay
open Finset

noncomputable section

/-! ## 2 is a primitive root modulo `3^(n+1)` -/

/-- LTE at `p = 3`, elementary form: `4^(3^n) = 1 + 3^(n+1) c` with `3 ∤ c`. -/
theorem four_pow_three_pow (n : ℕ) :
    ∃ c : ℤ, (4:ℤ) ^ (3 ^ n) = 1 + 3 ^ (n+1) * c ∧ ¬ (3:ℤ) ∣ c := by
  induction n with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨c, hc, h3⟩ := ih
    refine ⟨c + (3 ^ (n+1) * c ^ 2 + 3 ^ (2*n+1) * c ^ 3), ?_, ?_⟩
    · rw [pow_succ 3 n, pow_mul, hc]; ring
    · intro hd
      apply h3
      have h1 : (3:ℤ) ∣ 3 ^ (n+1) * c ^ 2 + 3 ^ (2*n+1) * c ^ 3 :=
        dvd_add (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
          (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
      simpa using dvd_sub hd h1

/-- **`2` has order exactly `2·3^n` modulo `3^(n+1)`.** -/
theorem orderOf_two (n : ℕ) : orderOf (2 : ZMod (3 ^ (n+1))) = 2 * 3 ^ n := by
  have key : ∀ k : ℕ, (2 : ZMod (3 ^ (n+1))) ^ k = 1 ↔ (2:ℤ) ^ k ≡ 1 [ZMOD (3 ^ (n+1) : ℕ)] := by
    intro k
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rfl
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [key, pow_mul]
    obtain ⟨c, hc, -⟩ := four_pow_three_pow n
    norm_num [hc, Int.modEq_iff_dvd]
  · intro p hp hpd
    have hp23 : p = 2 ∨ p = 3 := by
      rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    rw [Ne, key]
    rcases hp23 with rfl | rfl
    · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      intro h
      have h3 : (2:ℤ) ^ 3 ^ n ≡ 1 [ZMOD 3] :=
        Int.ModEq.of_mul_left (3 ^ n) (by rw [← pow_succ]; exact_mod_cast h)
      obtain ⟨k, hk⟩ : Odd (3 ^ n) := Odd.pow (by decide)
      rw [hk, pow_succ, pow_mul] at h3
      have h4 : (2:ℤ) ^ 2 ≡ 1 [ZMOD 3] := by decide
      have := (h4.pow k).mul_right 2
      have := this.symm.trans h3
      norm_num [Int.ModEq] at this
    · rcases n with _ | n
      · norm_num at hpd
      · rw [show 2 * 3 ^ (n+1) / 3 = 2 * 3 ^ n by rw [pow_succ]; omega, pow_mul]
        obtain ⟨c, hc, h3⟩ := four_pow_three_pow n
        norm_num only [hc]
        intro h
        apply h3
        rw [Int.modEq_iff_dvd] at h
        push_cast at h
        have : (3:ℤ) ^ (n+1) * 3 ∣ 3 ^ (n+1) * c := by
          rw [← pow_succ]; simpa using h
        exact (mul_dvd_mul_iff_left (by positivity)).mp this

/-- `2` is a primitive `2·3^n`-th root of unity in `ZMod (3^(n+1))`. -/
theorem isPrimitiveRoot_two (n : ℕ) : IsPrimitiveRoot (2 : ZMod (3 ^ (n+1))) (2 * 3 ^ n) := by
  rw [← orderOf_two]; exact IsPrimitiveRoot.orderOf _

/-- `2` as a unit of `ZMod (3^n)`. -/
def two (n : ℕ) : (ZMod (3 ^ n))ˣ := ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right n (by norm_num))

@[simp] lemma coe_two (n : ℕ) : ((two n : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) = 2 := by
  simp [two]

lemma orderOf_two_unit (n : ℕ) : orderOf (two (n+1)) = 2 * 3 ^ n := by
  rw [← orderOf_units, coe_two, orderOf_two]

lemma orderOf_two_inv (n : ℕ) : orderOf (two (n+1))⁻¹ = 2 * 3 ^ n := by
  rw [orderOf_inv, orderOf_two_unit]

lemma card_units (n : ℕ) : Fintype.card (ZMod (3 ^ (n+1)))ˣ = 2 * 3 ^ n := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_three (by omega),
    Nat.add_sub_cancel]
  ring

/-- **Primitive root, bijective form.** `r ↦ 2^{-r}` is a bijection from `ZMod (2·3^n)` onto the
units of `ZMod (3^(n+1))`. -/
theorem two_pow_bijective (n : ℕ) :
    Function.Bijective (fun r : ZMod (2 * 3 ^ n) => (two (n+1))⁻¹ ^ r.val) := by
  have inj : Function.Injective (fun r : ZMod (2 * 3 ^ n) => (two (n+1))⁻¹ ^ r.val) := by
    intro r s h
    have h' := pow_inj_mod.mp h
    rw [orderOf_two_inv, Nat.mod_eq_of_lt (ZMod.val_lt r), Nat.mod_eq_of_lt (ZMod.val_lt s)] at h'
    exact ZMod.val_injective _ h'
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
  rw [ZMod.card, card_units]

/-! ## Generic pushforward and tsum bookkeeping -/

section Push

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Pushforward of a weight function along `f`. -/
def push (f : α → β) (μ : α → ℝ) (y : β) : ℝ := ∑ x, μ x * if f x = y then 1 else 0

omit [Fintype β] in
lemma push_apply (f : α → β) (μ : α → ℝ) (y : β) :
    push f μ y = ∑ x, μ x * if f x = y then 1 else 0 := rfl

/-- `Σ_y (push f μ y) G(y) = Σ_x μ(x) G(f x)`. -/
lemma sum_push_mul {M : Type*} [CommRing M] (cast : ℝ →+* M) (f : α → β) (μ : α → ℝ)
    (G : β → M) : ∑ y, cast (push f μ y) * G y = ∑ x, cast (μ x) * G (f x) := by
  simp only [push_apply, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma sum_abs_push_le (f : α → β) (μ : α → ℝ) : ∑ y, |push f μ y| ≤ ∑ x, |μ x| := by
  calc ∑ y, |push f μ y| ≤ ∑ y, ∑ x, |μ x| * (if f x = y then 1 else 0) := by
        refine sum_le_sum fun y _ => ?_
        rw [push_apply]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
        split_ifs <;> simp
    _ = ∑ x, |μ x| := by
        have := sum_push_mul (RingHom.id ℝ) f (fun x => |μ x|) (fun _ => 1)
        simp only [RingHom.id_apply, mul_one] at this
        rw [← this]; rfl

omit [Fintype β] in
lemma push_nonneg (f : α → β) {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (y : β) : 0 ≤ push f μ y :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (by split_ifs <;> norm_num)

lemma push_push {γ : Type*} [Fintype γ] [DecidableEq γ] (f : α → β) (g : β → γ) (μ : α → ℝ)
    (z : γ) : push g (push f μ) z = push (g ∘ f) μ z := by
  have := sum_push_mul (RingHom.id ℝ) f μ (fun y => if g y = z then (1:ℝ) else 0)
  simpa [push_apply] using this

/-- Pushforward along a bijection preserves the collision sum `Σ μ²`. -/
lemma sum_sq_push_of_bijective (f : α → β) (hf : Function.Bijective f) (μ : α → ℝ) :
    ∑ y, push f μ y ^ 2 = ∑ x, μ x ^ 2 := by
  have h : ∀ x, push f μ (f x) = μ x := by
    intro x
    rw [push_apply, sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hf.1.ne hx']
    · simp
  rw [← (Equiv.ofBijective f hf).sum_comp]
  exact sum_congr rfl fun x _ => by simp [h]

end Push

section Tsum

variable {ν : ℕ → ℝ}

lemma summable_mul_of_bound (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) {f : ℕ → ℝ} {B : ℝ}
    (hf : ∀ a, |f a| ≤ B) : Summable fun a => ν a * f a :=
  Summable.of_norm_bounded (hνs.mul_right B) fun a => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hν0 a)]
    exact mul_le_mul_of_nonneg_left (hf a) (hν0 a)

lemma summable_mul_of_bound_C (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) {f : ℕ → ℂ} {B : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ B) : Summable fun a => (ν a : ℂ) * f a :=
  Summable.of_norm_bounded (hνs.mul_right B) fun a => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hν0 a)]
    exact mul_le_mul_of_nonneg_left (hf a) (hν0 a)

/-- Swap a tsum of pushforwards with a finite sum against a test function. -/
lemma sum_tsum_push {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (f : ℕ → α → β) (μ : α → ℝ) (G : β → ℝ) :
    ∑ y, (∑' a, ν a * push (f a) μ y) * G y = ∑' a, ν a * ∑ x, μ x * G (f a x) := by
  have hs : ∀ y, Summable fun a => ν a * push (f a) μ y * G y := by
    intro y
    have := summable_mul_of_bound hν0 hνs (f := fun a => push (f a) μ y * G y)
      (B := (∑ x, |μ x|) * |G y|) fun a => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (single_le_sum (f := fun y => |push (f a) μ y|) (fun _ _ => abs_nonneg _)
          (mem_univ y)).trans (sum_abs_push_le _ _)
    simpa [mul_assoc] using this
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun y _ => hs y]
  refine tsum_congr fun a => ?_
  have := sum_push_mul (RingHom.id ℝ) (f a) μ G
  simp only [RingHom.id_apply] at this
  rw [← this, mul_sum]
  exact sum_congr rfl fun y _ => by ring

end Tsum

/-! ## The model -/

variable (ν : ℕ → ℝ)

/-- Reduction `ZMod (3^n) → ZMod (3^m)` for `m ≤ n`. -/
def red {m n : ℕ} (h : m ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ m) :=
  ZMod.castHom (pow_dvd_pow 3 h) _

lemma red_red {m n p : ℕ} (h1 : m ≤ n) (h2 : n ≤ p) (x : ZMod (3 ^ p)) :
    red h1 (red h2 x) = red (h1.trans h2) x := by
  rw [← RingHom.comp_apply, RingHom.ext_zmod ((red h1).comp (red h2)) (red (h1.trans h2))]

lemma red_self {m : ℕ} (h : m ≤ m) (x : ZMod (3 ^ m)) : red h x = x := by
  rw [RingHom.ext_zmod (red h) (RingHom.id _)]; rfl

lemma red_two_inv {m n : ℕ} (h : m ≤ n) :
    red h ((two n)⁻¹ : (ZMod (3 ^ n))ˣ) = ((two m)⁻¹ : (ZMod (3 ^ m))ˣ) := by
  have e : Units.map (red h).toMonoidHom (two n) = two m := by
    ext; simpa using map_ofNat (red h) 2
  rw [← e, ← map_inv]; rfl

/-- `3·x̃ ∈ ZMod (3^(n+1))` for `x ∈ ZMod (3^n)` (well defined). -/
def lift3 (n : ℕ) (x : ZMod (3 ^ n)) : ZMod (3 ^ (n+1)) := 3 * (x.val : ZMod (3 ^ (n+1)))

/-- One Syrac step: `x ↦ 2^{-a}(1 + 3x)`. -/
def step (n a : ℕ) (x : ZMod (3 ^ n)) : ZMod (3 ^ (n+1)) :=
  (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : ZMod (3 ^ (n+1))) * (1 + lift3 n x)

/-- The law of `Syrac_n` on `ZMod (3^n)` with iid digits of law `ν`. -/
def law : (n : ℕ) → ZMod (3 ^ n) → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => fun y => ∑' a, ν a * push (step n a) (law n) y

lemma law_zero (x : ZMod (3 ^ 0)) : law ν 0 x = if x = 0 then 1 else 0 := rfl

lemma law_succ (n : ℕ) (y : ZMod (3 ^ (n+1))) :
    law ν (n+1) y = ∑' a, ν a * push (step n a) (law ν n) y := rfl

/-- `φ_n(ξ) = E e(ξ Syrac_n / 3^n)`. -/
def phi (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ := ∑ x, (law ν n x : ℂ) * ZMod.stdAddChar (ξ * x)

lemma phi_apply (n : ℕ) (ξ : ZMod (3 ^ n)) :
    phi ν n ξ = ∑ x, (law ν n x : ℂ) * ZMod.stdAddChar (ξ * x) := rfl

/-- Level energy `E_l = Σ_{ξ ∈ (ℤ/3^l)ˣ} |φ_l(ξ)|²`. -/
def E (l : ℕ) : ℝ := ∑ u : (ZMod (3 ^ l))ˣ, ‖phi ν l u‖ ^ 2

/-- Law of the multiplier `2^{-A_k} mod 3^l`. -/
def mult (l : ℕ) : ℕ → (ZMod (3 ^ l))ˣ → ℝ
  | 0 => fun v => if v = 1 then 1 else 0
  | k + 1 => fun w => ∑' a, ν a * push (fun v => (two l)⁻¹ ^ a * v) (mult l k) w

lemma mult_succ (l k : ℕ) (w : (ZMod (3 ^ l))ˣ) :
    mult ν l (k+1) w = ∑' a, ν a * push (fun v => (two l)⁻¹ ^ a * v) (mult ν l k) w := rfl

/-- Collision probability of `2^{-A_k} mod 3^l`. -/
def C (l k : ℕ) : ℝ := ∑ v, mult ν l k v ^ 2

/-- Law of `A_k mod L`. -/
def gap (L : ℕ) [NeZero L] : ℕ → ZMod L → ℝ
  | 0 => fun r => if r = 0 then 1 else 0
  | k + 1 => fun r => ∑' a, ν a * push (fun s => s + (a : ZMod L)) (gap L k) r

lemma gap_succ (L : ℕ) [NeZero L] (k : ℕ) (r : ZMod L) :
    gap ν L (k+1) r = ∑' a, ν a * push (fun s => s + (a : ZMod L)) (gap ν L k) r := rfl

/-- `Tao's digit law`: `P(a = j) = 2^{-j}`, `j ≥ 1`. -/
def geom (a : ℕ) : ℝ := if a = 0 then 0 else (1/2) ^ a

lemma geom_nonneg (a : ℕ) : 0 ≤ geom a := by
  unfold geom; split_ifs <;> positivity

lemma geom_summable : Summable geom :=
  summable_geometric_two.of_nonneg_of_le geom_nonneg fun a => by
    unfold geom
    split_ifs
    · positivity
    · exact le_rfl

lemma tsum_geom : ∑' a, geom a = 1 := by
  rw [geom_summable.tsum_eq_zero_add]
  have : ∀ b : ℕ, geom (b+1) = (1/2) * (1/2) ^ b := fun b => by
    unfold geom; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [pow_succ]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_two]; unfold geom; norm_num

/-! ## The one-step recursion -/

variable {ν}

lemma norm_phi_le (n : ℕ) (ξ : ZMod (3 ^ n)) : ‖phi ν n ξ‖ ≤ ∑ x, |law ν n x| := by
  rw [phi_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ZMod.stdAddChar_apply, Circle.norm_coe,
    mul_one]

/-- `e(c·3x̃/3^(n+1)) = e(c̄ x/3^n)`. -/
lemma char_lift3 (n : ℕ) (c : ZMod (3 ^ (n+1))) (x : ZMod (3 ^ n)) :
    ZMod.stdAddChar (c * lift3 n x) = ZMod.stdAddChar (red (Nat.le_succ n) c * x) := by
  have h1 : c * lift3 n x = ((((c.val : ℤ) * x.val * 3 : ℤ)) : ZMod (3 ^ (n+1))) := by
    unfold lift3
    push_cast
    rw [ZMod.natCast_zmod_val]; ring
  have h2 : red (Nat.le_succ n) c * x = ((((c.val : ℤ) * x.val : ℤ)) : ZMod (3 ^ n)) := by
    unfold red
    push_cast
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val]
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp
  ring

/-- **Exact one-step recursion** `φ_{n+1}(ξ) = E_a e(ξ2^{-a}/3^{n+1}) φ_n(ξ2^{-a} mod 3^n)`. -/
theorem phi_succ (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (n : ℕ) (ξ : ZMod (3 ^ (n+1))) :
    phi ν (n+1) ξ = ∑' a, (ν a : ℂ) *
      (ZMod.stdAddChar (ξ * (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : ZMod (3 ^ (n+1)))) *
        phi ν n (red (Nat.le_succ n)
          (ξ * (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : ZMod (3 ^ (n+1)))))) := by
  set u : ℕ → ZMod (3 ^ (n+1)) := fun a => (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : _)
  -- summability in each output point
  have hs : ∀ y, Summable fun a => (ν a : ℂ) * ((push (step n a) (law ν n) y : ℝ) : ℂ) *
      ZMod.stdAddChar (ξ * y) := by
    intro y
    have := summable_mul_of_bound_C hν0 hνs
      (f := fun a => ((push (step n a) (law ν n) y : ℝ) : ℂ) * ZMod.stdAddChar (ξ * y))
      (B := ∑ x, |law ν n x|) fun a => by
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        exact (single_le_sum (f := fun y => |push (step n a) (law ν n) y|)
          (fun _ _ => abs_nonneg _) (mem_univ y)).trans (sum_abs_push_le _ _)
    simpa [mul_assoc] using this
  have e1 : phi ν (n+1) ξ = ∑ y, ∑' a, (ν a : ℂ) * ((push (step n a) (law ν n) y : ℝ) : ℂ) *
      ZMod.stdAddChar (ξ * y) := by
    rw [phi_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [law_succ, Complex.ofReal_tsum, ← tsum_mul_right]
    exact tsum_congr fun a => by push_cast; ring
  rw [e1, ← Summable.tsum_finsetSum fun y _ => hs y]
  refine tsum_congr fun a => ?_
  have := sum_push_mul Complex.ofRealHom (step n a) (law ν n) (fun y => ZMod.stdAddChar (ξ * y))
  simp only [Complex.ofRealHom_eq_coe] at this
  simp_rw [mul_assoc]
  rw [← mul_sum, this]
  congr 1
  rw [phi_apply, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have : ξ * step n a x = ξ * u a + ξ * u a * lift3 n x := by
    show ξ * ((u a) * (1 + lift3 n x)) = _; ring
  rw [this, AddChar.map_add_eq_mul, char_lift3]
  ring

/-- Triangle inequality on `phi_succ`. -/
theorem norm_phi_succ_le (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (n : ℕ)
    (ξ : ZMod (3 ^ (n+1))) :
    ‖phi ν (n+1) ξ‖ ≤ ∑' a, ν a * ‖phi ν n (red (Nat.le_succ n)
      (ξ * (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : ZMod (3 ^ (n+1)))))‖ := by
  rw [phi_succ hν0 hνs]
  have hn : ∀ a, ‖(ν a : ℂ) *
      (ZMod.stdAddChar (ξ * (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : ZMod (3 ^ (n+1)))) *
        phi ν n (red (Nat.le_succ n)
          (ξ * (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : ZMod (3 ^ (n+1))))))‖ =
      ν a * ‖phi ν n (red (Nat.le_succ n)
          (ξ * (((two (n+1))⁻¹ ^ a : (ZMod (3 ^ (n+1)))ˣ) : ZMod (3 ^ (n+1)))))‖ := by
    intro a
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hν0 a),
      ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr hn))
  simp_rw [hn]
  exact summable_mul_of_bound hν0 hνs fun a => by
    rw [abs_norm]; exact norm_phi_le n _

/-! ## The renewal split -/

lemma mult_nonneg (hν0 : ∀ a, 0 ≤ ν a) (l : ℕ) : ∀ k v, 0 ≤ mult ν l k v
  | 0, v => by show 0 ≤ (if v = 1 then (1:ℝ) else 0); split_ifs <;> norm_num
  | k + 1, w => by
    rw [mult_succ]
    exact tsum_nonneg fun a => mul_nonneg (hν0 a) (push_nonneg _ (mult_nonneg hν0 l k) _)

/-- **Renewal split.** `‖φ_{l+k}(ξ)‖ ≤ Σ_v P(2^{-A_k} ≡ v) ‖φ_l(ξ̄ v)‖`. -/
theorem renewal_le (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (l : ℕ) :
    ∀ (k : ℕ) (ξ : ZMod (3 ^ (l+k))), ‖phi ν (l+k) ξ‖ ≤
      ∑ v : (ZMod (3 ^ l))ˣ, mult ν l k v * ‖phi ν l (red (Nat.le_add_right l k) ξ * v)‖
  | 0, ξ => by
    rw [sum_eq_single 1]
    · simp [mult, red_self]
    · intro v _ hv; simp [mult, hv]
    · simp
  | k + 1, ξ => by
    set G : (ZMod (3 ^ l))ˣ → ℝ := fun v =>
      ‖phi ν l (red (Nat.le_add_right l (k+1)) ξ * v)‖ with hG
    have hred : ∀ a, red (Nat.le_add_right l k) (red (Nat.le_succ (l+k))
        (ξ * (((two (l+k+1))⁻¹ ^ a : (ZMod (3 ^ (l+k+1)))ˣ) : ZMod (3 ^ (l+k+1))))) =
        red (Nat.le_add_right l (k+1)) ξ * (((two l)⁻¹ ^ a : (ZMod (3 ^ l))ˣ) : ZMod (3 ^ l)) := by
      intro a
      rw [red_red, map_mul, Units.val_pow_eq_pow_val, map_pow, red_two_inv,
        ← Units.val_pow_eq_pow_val]
    have hstep := norm_phi_succ_le hν0 hνs (l+k) ξ
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, ‖phi ν l x‖ ≤ B :=
      ⟨∑ x, |law ν l x|, fun x => norm_phi_le l x⟩
    have hsum2 : Summable fun a => ν a * ∑ v : (ZMod (3 ^ l))ˣ, mult ν l k v *
        G ((two l)⁻¹ ^ a * v) := by
      refine summable_mul_of_bound hν0 hνs (B := ∑ v : (ZMod (3 ^ l))ˣ, mult ν l k v * B)
        fun a => ?_
      rw [abs_of_nonneg (sum_nonneg fun v _ =>
        mul_nonneg (mult_nonneg hν0 l k v) (norm_nonneg _))]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hB _) (mult_nonneg hν0 l k v)
    calc ‖phi ν (l+(k+1)) ξ‖
        ≤ ∑' a, ν a * ‖phi ν (l+k) (red (Nat.le_succ (l+k))
          (ξ * (((two (l+k+1))⁻¹ ^ a : (ZMod (3 ^ (l+k+1)))ˣ) : ZMod (3 ^ (l+k+1)))))‖ := hstep
      _ ≤ ∑' a, ν a * ∑ v : (ZMod (3 ^ l))ˣ, mult ν l k v * G ((two l)⁻¹ ^ a * v) := by
          refine Summable.tsum_le_tsum (fun a => ?_) ?_ hsum2
          · refine mul_le_mul_of_nonneg_left ((renewal_le hν0 hνs l k _).trans
              (le_of_eq (sum_congr rfl fun v _ => ?_))) (hν0 a)
            rw [hG, hred]; simp only [Units.val_mul]; rw [mul_assoc]
          · exact summable_mul_of_bound hν0 hνs fun a => by
              rw [abs_norm]; exact norm_phi_le (l+k) _
      _ = ∑ w : (ZMod (3 ^ l))ˣ, mult ν l (k+1) w * G w := by
          simp_rw [mult_succ]
          exact (sum_tsum_push hν0 hνs _ _ G).symm

/-! ## Cauchy–Schwarz: the decay lemma -/

/-- **3-adic renewal decay.** For every unit `ξ` mod `3^(l+k)`: `‖φ_{l+k}(ξ)‖ ≤ √(E_l · C_k)`,
where `C_k = Σ_v P(2^{-A_k} ≡ v mod 3^l)²`. -/
theorem decay (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (l k : ℕ) (ξ : ZMod (3 ^ (l+k)))
    (hξ : IsUnit ξ) : ‖phi ν (l+k) ξ‖ ≤ Real.sqrt (E ν l * C ν l k) := by
  obtain ⟨w, hw⟩ := hξ.map (red (Nat.le_add_right l k))
  refine (renewal_le hν0 hνs l k ξ).trans ?_
  rw [← hw]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hE : ∑ v : (ZMod (3 ^ l))ˣ, ‖phi ν l ((w : ZMod (3 ^ l)) * v)‖ ^ 2 = E ν l := by
    rw [E]
    simp only [← Units.val_mul]
    exact Equiv.sum_comp (Equiv.mulLeft w) (fun u : (ZMod (3 ^ l))ˣ => ‖phi ν l u‖ ^ 2)
  rw [hE, C, Real.sqrt_mul' _ (sum_nonneg fun v _ => sq_nonneg _), mul_comm]

/-! ## The `A_k mod L` form (primitive root) -/

/-- The multiplier law is the pushforward of the gap law along `r ↦ 2^{-r}`. -/
lemma mult_eq_push_gap (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (l : ℕ) :
    ∀ k w, mult ν (l+1) k w =
      push (fun r : ZMod (2 * 3 ^ l) => (two (l+1))⁻¹ ^ r.val) (gap ν (2 * 3 ^ l) k) w
  | 0, w => by
    rw [push_apply, sum_eq_single 0]
    · simp [mult, gap, eq_comm]
    · intro r _ hr; simp [gap, hr]
    · simp
  | k + 1, w => by
    have hg : ∀ x : ℕ, (two (l+1))⁻¹ ^ (x % (2 * 3 ^ l)) = (two (l+1))⁻¹ ^ x := by
      intro x
      have := pow_mod_orderOf (two (l+1))⁻¹ x
      rwa [orderOf_two_inv] at this
    rw [mult_succ]
    set g := (two (l+1))⁻¹
    have hp : ∀ (a : ℕ) (s : ZMod (2 * 3 ^ l)), g ^ (s + (a : ZMod (2 * 3 ^ l))).val =
        g ^ a * g ^ s.val := by
      intro a s
      rw [ZMod.val_add, hg, ZMod.val_natCast, pow_add g, hg, mul_comm]
    have e : ∀ a : ℕ, push (fun v => g ^ a * v) (mult ν (l+1) k) w =
        push (fun s : ZMod (2 * 3 ^ l) => g ^ (s + (a : ZMod (2 * 3 ^ l))).val)
          (gap ν (2 * 3 ^ l) k) w := by
      intro a
      rw [show mult ν (l+1) k = push (fun r : ZMod (2 * 3 ^ l) => g ^ r.val)
          (gap ν (2 * 3 ^ l) k) from funext (mult_eq_push_gap hν0 hνs l k), push_push]
      congr 1
      funext s; simp [hp]
    simp_rw [e]
    have := sum_tsum_push hν0 hνs (fun a (s : ZMod (2 * 3 ^ l)) => s + (a : ZMod (2 * 3 ^ l)))
      (gap ν (2 * 3 ^ l) k) (fun r => if g ^ r.val = w then (1:ℝ) else 0)
    beta_reduce at this
    rw [push_apply]
    simp_rw [gap_succ]
    rw [this]
    refine tsum_congr fun a => ?_
    rw [push_apply]

/-- **Collision sums agree**: `Σ_v P(2^{-A_k} ≡ v mod 3^(l+1))² = Σ_{r mod 2·3^l} P(A_k ≡ r)²`. -/
theorem C_eq_gap (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (l k : ℕ) :
    C ν (l+1) k = ∑ r : ZMod (2 * 3 ^ l), gap ν (2 * 3 ^ l) k r ^ 2 := by
  rw [C, funext (mult_eq_push_gap hν0 hνs l k)]
  exact sum_sq_push_of_bijective _ (two_pow_bijective l) _

/-- **tau-explicit §3, verbatim** (with `l+1` for the note's `l ≥ 1`, `L = 2·3^l`):
`|φ_{l+1+k}(ξ)| ≤ √(E_{l+1} · Σ_{r mod L} P(A_k ≡ r mod L)²)` for every unit `ξ`. -/
theorem decay_gap (hν0 : ∀ a, 0 ≤ ν a) (hνs : Summable ν) (l k : ℕ)
    (ξ : ZMod (3 ^ (l+1+k))) (hξ : IsUnit ξ) :
    ‖phi ν (l+1+k) ξ‖ ≤
      Real.sqrt (E ν (l+1) * ∑ r : ZMod (2 * 3 ^ l), gap ν (2 * 3 ^ l) k r ^ 2) := by
  rw [← C_eq_gap hν0 hνs]
  exact decay hν0 hνs (l+1) k ξ hξ

/-- The same for Tao's Syracuse variable (`a_i` iid `Geom(2)` on `{1,2,…}`). -/
theorem decay_geom (l k : ℕ) (ξ : ZMod (3 ^ (l+1+k))) (hξ : IsUnit ξ) :
    ‖phi geom (l+1+k) ξ‖ ≤
      Real.sqrt (E geom (l+1) * ∑ r : ZMod (2 * 3 ^ l), gap geom (2 * 3 ^ l) k r ^ 2) :=
  decay_gap geom_nonneg geom_summable l k ξ hξ

/-- Primitive residues: `ξ mod 3^(n+1)` is a unit iff `3 ∤ ξ`. -/
lemma isUnit_iff_not_dvd (n : ℕ) (ξ : ℕ) : IsUnit (ξ : ZMod (3 ^ (n+1))) ↔ ¬ 3 ∣ ξ := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three]

end

end CollatzConjecture.ThreeAdicSyracDecay
