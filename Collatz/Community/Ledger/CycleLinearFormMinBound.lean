import Mathlib

/-!
# Linear forms in `log 2`, `log 3` bound the minimum of a cycle

A cycle of the odd Collatz map is modelled exactly as in `CycleFinsetOrbitBound`:
a finite set `A` of positive integers, a map `f` sending `A` injectively into `A`,
and exponents `e` with `3 x + 1 = 2 ^ e x * f x` on `A`.
Write `K = A.card`, `S = ∑ e`, `Λ = S log 2 - K log 3`, and let `m ≤ x` on `A`.

* `prod_identity` : `∏ (3x+1) = 2^S ∏ x`.
* `three_pow_lt_two_pow` : `3^K < 2^S` (so `K < S`).
* `lambda_pos`, `lambda_le` : `0 < Λ ≤ K / (3 m)`.
* `min_le_of_linearForm` : any outside lower bound `C * S^(-κ) ≤ Λ`
  (Rhin: `κ = 13.3`; the homogeneous case of a bound such as Bondareva–Luchin–Salikhov
  would give `κ = 4.116201`) yields `3 C m ≤ K S^κ`.
* `min_le_of_linearFormBound` : the same with the outside theorem packaged as the
  hypothesis `LinearFormBound κ C H₀`.

No outside result is assumed anywhere except as an explicit hypothesis.
-/

namespace CollatzConjecture.CycleLinearFormMinBound

open Finset Real

variable {A : Finset ℕ} {f e : ℕ → ℕ}

theorem prod_map_eq (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A) :
    ∏ x ∈ A, f x = ∏ x ∈ A, x := by
  classical
  have himg : A.image f = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hmap x hx
    · rw [Finset.card_image_of_injOn hinj]
  calc ∏ x ∈ A, f x = ∏ y ∈ A.image f, y := by rw [Finset.prod_image hinj]
    _ = ∏ x ∈ A, x := by rw [himg]

/-- The product identity of a cycle: `∏ (3x+1) = 2^S ∏ x`. -/
theorem prod_identity (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    ∏ x ∈ A, (3 * x + 1) = 2 ^ (∑ x ∈ A, e x) * ∏ x ∈ A, x := by
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    prod_map_eq hmap hinj]

/-- `3^K < 2^S` for a nonempty cycle of positive integers. -/
theorem three_pow_lt_two_pow (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    3 ^ A.card < 2 ^ (∑ x ∈ A, e x) := by
  have hP : 0 < ∏ x ∈ A, x := Finset.prod_pos hpos
  have hlt : ∏ x ∈ A, (3 * x) < ∏ x ∈ A, (3 * x + 1) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun x hx => by have := hpos x hx; omega)
      (fun x _ => Nat.lt_succ_self _) hne
  rw [Finset.prod_mul_distrib, Finset.prod_const, prod_identity hmap hinj hstep] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem card_lt_sum (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    A.card < ∑ x ∈ A, e x := by
  have h := three_pow_lt_two_pow hpos hne hmap hinj hstep
  by_contra hle
  push Not at hle
  have h1 : 2 ^ (∑ x ∈ A, e x) ≤ 2 ^ A.card := Nat.pow_le_pow_right (by norm_num) hle
  have h2 : 2 ^ A.card ≤ 3 ^ A.card := Nat.pow_le_pow_left (by norm_num) _
  omega

/-- `2^S ≤ (3 + 1/m)^K` when `m ≤ x` on `A`. -/
theorem two_pow_le (hm : 0 < m) (hmin : ∀ x ∈ A, m ≤ x)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    (2 : ℝ) ^ (∑ x ∈ A, e x) ≤ (3 + 1 / (m : ℝ)) ^ A.card := by
  have hxpos : ∀ x ∈ A, (0 : ℝ) < x := fun x hx => by
    have := hmin x hx; exact_mod_cast (lt_of_lt_of_le hm this)
  have hid : ((∏ x ∈ A, (3 * x + 1) : ℕ) : ℝ) = ((2 ^ (∑ x ∈ A, e x) * ∏ x ∈ A, x : ℕ) : ℝ) := by
    rw [prod_identity hmap hinj hstep]
  push_cast at hid
  have hPpos : (0 : ℝ) < ∏ x ∈ A, (x : ℝ) := Finset.prod_pos hxpos
  have h2S : (2 : ℝ) ^ (∑ x ∈ A, e x) = ∏ x ∈ A, ((3 * (x : ℝ) + 1) / x) := by
    rw [Finset.prod_div_distrib, hid, mul_div_assoc, div_self hPpos.ne', mul_one]
  rw [h2S, ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro x hx; exact (div_pos (by linarith [hxpos x hx]) (hxpos x hx)).le
  · intro x hx
    have hx0 := hxpos x hx
    have hmx : (m : ℝ) ≤ x := by exact_mod_cast hmin x hx
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [add_div, mul_div_assoc, div_self hx0.ne', mul_one]
    have : 1 / (x : ℝ) ≤ 1 / m := one_div_le_one_div_of_le hm0 hmx
    linarith

/-- `Λ = S log 2 - K log 3 > 0`. -/
theorem lambda_pos (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    0 < ((∑ x ∈ A, e x : ℕ) : ℝ) * Real.log 2 - (A.card : ℝ) * Real.log 3 := by
  have h : ((3 ^ A.card : ℕ) : ℝ) < ((2 ^ (∑ x ∈ A, e x) : ℕ) : ℝ) := by
    exact_mod_cast three_pow_lt_two_pow hpos hne hmap hinj hstep
  push_cast at h
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl ⊢
  linarith

/-- `Λ ≤ K / (3 m)`. -/
theorem lambda_le (hm : 0 < m) (hmin : ∀ x ∈ A, m ≤ x)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    ((∑ x ∈ A, e x : ℕ) : ℝ) * Real.log 2 - (A.card : ℝ) * Real.log 3
      ≤ (A.card : ℝ) / (3 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := two_pow_le hm hmin hmap hinj hstep
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  have hsplit : (3 : ℝ) + 1 / m = 3 * (1 + 1 / (3 * m)) := by field_simp
  have hy : (0 : ℝ) < 1 + 1 / (3 * m) := by positivity
  have hlog : Real.log (3 + 1 / (m : ℝ)) ≤ Real.log 3 + 1 / (3 * m) := by
    rw [hsplit, Real.log_mul (by norm_num) hy.ne']
    have := Real.log_le_sub_one_of_pos hy
    linarith
  have hK : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hlog hK
  push_cast at hl ⊢
  have hdiv : (A.card : ℝ) * (1 / (3 * m)) = A.card / (3 * m) := by ring
  nlinarith [this, hl, hdiv]

/-- **Main theorem.** An outside lower bound `C * S^(-κ) ≤ Λ` gives `3 C m ≤ K S^κ`. -/
theorem min_le_of_linearForm {κ C : ℝ} (hC : 0 < C) (hm : 0 < m) (hmin : ∀ x ∈ A, m ≤ x)
    (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x)
    (hlin : C * ((∑ x ∈ A, e x : ℕ) : ℝ) ^ (-κ)
      ≤ ((∑ x ∈ A, e x : ℕ) : ℝ) * Real.log 2 - (A.card : ℝ) * Real.log 3) :
    3 * C * m ≤ (A.card : ℝ) * ((∑ x ∈ A, e x : ℕ) : ℝ) ^ κ := by
  set S : ℝ := ((∑ x ∈ A, e x : ℕ) : ℝ) with hSdef
  have hSpos : 0 < S := by
    have := card_lt_sum hpos hne hmap hinj hstep
    rw [hSdef]; exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) this)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hup := lambda_le hm hmin hmap hinj hstep
  have hk : 0 < S ^ κ := Real.rpow_pos_of_pos hSpos κ
  have h1 : C * (S ^ κ)⁻¹ ≤ (A.card : ℝ) / (3 * m) := by
    rw [← Real.rpow_neg hSpos.le]; exact le_trans hlin hup
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 * m * S ^ κ)
  have e1 : C * (S ^ κ)⁻¹ * (3 * m * S ^ κ) = 3 * C * m := by
    field_simp
  have e2 : (A.card : ℝ) / (3 * m) * (3 * m * S ^ κ) = A.card * S ^ κ := by
    field_simp
  linarith [e1, e2, h2]

/-- An outside two-logarithm lower bound, homogeneous case: for all `p q` with
`max p q ≥ H₀` and `p log 2 - q log 3 > 0`, it is at least `C * (max p q)^(-κ)`. -/
def LinearFormBound (κ C : ℝ) (H₀ : ℕ) : Prop :=
  ∀ p q : ℕ, H₀ ≤ max p q → 0 < (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 →
    C * ((max p q : ℕ) : ℝ) ^ (-κ) ≤ (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3

/-- **Packaged form.** Under `LinearFormBound κ C H₀`, every cycle with `S ≥ H₀`
has minimum `m ≤ K S^κ / (3C)`, stated as `3 C m ≤ K S^κ`. -/
theorem min_le_of_linearFormBound {κ C : ℝ} {H₀ : ℕ} (hB : LinearFormBound κ C H₀)
    (hC : 0 < C) (hm : 0 < m) (hmin : ∀ x ∈ A, m ≤ x)
    (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x)
    (hS : H₀ ≤ ∑ x ∈ A, e x) :
    3 * C * m ≤ (A.card : ℝ) * ((∑ x ∈ A, e x : ℕ) : ℝ) ^ κ := by
  have hlt := card_lt_sum hpos hne hmap hinj hstep
  have hmax : max (∑ x ∈ A, e x) A.card = ∑ x ∈ A, e x := max_eq_left hlt.le
  have h := hB (∑ x ∈ A, e x) A.card (by rw [hmax]; exact hS)
    (lambda_pos hpos hne hmap hinj hstep)
  rw [hmax] at h
  exact min_le_of_linearForm hC hm hmin hpos hne hmap hinj hstep h

end CollatzConjecture.CycleLinearFormMinBound
