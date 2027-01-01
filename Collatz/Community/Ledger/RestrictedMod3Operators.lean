import Mathlib

/-!
# Restricted backward Collatz operators modulo `3^r`: spectra at every level

For a finite "suffix state" set `σ` and step data (which even / odd preimages a state allows,
with weights), `op D r` acts on functions `ZMod (3^r) × σ → ℂ` by
`(T g)(a, c) = w_e · g(2a, c_e) + w_o · Σ_{3y = 2a - 1} g(y, c_o)`
(the backward Collatz step `a ↦ 2a` and `a ↦ (2a - 1)/3` read modulo `3^r`).

The fiber-sum projection `ZMod (3^(r+1)) → ZMod (3^r)` intertwines level `r + 1` with level `r`
(`proj_op`) and is surjective, and on its kernel only the even branch survives
(`op_of_proj_eq_zero`). A polynomial `f` killing the kernel then gives (`hasEig_descend`,
`hasEig_lift`): every eigenvalue at level `r + 1` is an eigenvalue at level `r` or a root of `f`,
and every level-`r` eigenvalue that is not a root of `f` lifts. Induction from the one-point
level `r = 0` gives the whole tower.

Main results (all levels `r`, eigenvalues of `op` in `ℂ`):
* `no00_spectrum_golden`: no-`00` (no two consecutive even steps, weights `1/2`):
  exactly `{φ/2, ψ/2}`, plus `0` iff `r ≥ 1`; `no00_spectral_gap`: all others have modulus
  `≤ (φ - 1)/2`.
* `no111_spectrum`: no-`111`: the roots of `8Λ³ = 4Λ² + 2Λ + 1` at every level, `0` from level
  `1` on, and otherwise only `ζ/2` with `ζ^(2·3^s) = 1`, `s < r`; `no111_dominant`: the real
  root `Λ ≈ 0.9196` is strictly dominant, all other eigenvalues have modulus `≤ 1/2`.
* `count_spectrum`: the counting family `A_Z` (weights `1`, `1/3`): exactly the roots of
  `3λ^(Z+1) = 1 + λ + ⋯ + λ^Z`, plus `0` iff `r ≥ 1`; `count_one_spectrum` (`(1 ± √13)/6`),
  `count_two_spectrum` (`1` and the roots of `3λ² + 2λ + 1`, of modulus `1/√3`).
* `no00_mod3_stationary`: the forward no-`00` chain on `(2 mod 3, odd)`, `(1 mod 3, even)` has
  stationary law `((5 + √5)/10, (5 - √5)/10)`.

Connection to Collatz: these are the transfer operators of parity-restricted backward Collatz
trees read modulo `3^r`; the spectra are independent of `r` up to `0` and roots of unity, so
the residue class of the root carries no extra growth.
-/

set_option linter.unusedSectionVars false

namespace CollatzConjecture.RestrictedMod3Operators

open Finset Polynomial

/-! ### Abstract lifting through an intertwining surjection -/

section Abstract

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

theorem iterate_intertwine (T : Module.End ℂ E) (S : Module.End ℂ F) (π : E →ₗ[ℂ] F)
    (hint : ∀ v, π (T v) = S (π v)) (n : ℕ) (v : E) : π ((T ^ n) v) = (S ^ n) (π v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hint]

theorem aeval_intertwine (T : Module.End ℂ E) (S : Module.End ℂ F) (π : E →ₗ[ℂ] F)
    (hint : ∀ v, π (T v) = S (π v)) (p : ℂ[X]) (v : E) :
    π (aeval T p v) = aeval S p (π v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul,
      iterate_intertwine T S π hint]

theorem aeval_eigen (T : Module.End ℂ E) {μ : ℂ} {v : E} (hv : T v = μ • v) (p : ℂ[X]) :
    aeval T p v = p.eval μ • v := by
  have hn : ∀ n : ℕ, (T ^ n) v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ,
        mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial n a =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, hn, smul_smul,
      eval_monomial]

/-- **Descent of eigenvalues.** An eigenvalue of `T` either survives in the quotient (`S`), or
kills the polynomial `f` that annihilates `ker π`. -/
theorem eigen_descend (T : Module.End ℂ E) (S : Module.End ℂ F) (π : E →ₗ[ℂ] F)
    (hint : ∀ v, π (T v) = S (π v)) (f : ℂ[X]) (hf : ∀ v, π v = 0 → aeval T f v = 0)
    {μ : ℂ} {g : E} (hg : g ≠ 0) (hT : T g = μ • g) :
    (π g ≠ 0 ∧ S (π g) = μ • π g) ∨ f.eval μ = 0 := by
  by_cases hπ : π g = 0
  · right
    have h := hf g hπ
    rw [aeval_eigen T hT] at h
    exact (smul_eq_zero.mp h).resolve_right hg
  · left
    exact ⟨hπ, by rw [← hint, hT, map_smul]⟩

/-- **Lifting of eigenvalues.** An eigenvalue `μ` of `S` with `f μ ≠ 0` is an eigenvalue of `T`,
with an eigenvector over the given one. -/
theorem eigen_lift (T : Module.End ℂ E) (S : Module.End ℂ F) (π : E →ₗ[ℂ] F)
    (hsurj : Function.Surjective π) (hint : ∀ v, π (T v) = S (π v)) (f : ℂ[X])
    (hf : ∀ v, π v = 0 → aeval T f v = 0) {μ : ℂ} (hμ : f.eval μ ≠ 0) {h : F} (hh : h ≠ 0)
    (hS : S h = μ • h) : ∃ g : E, g ≠ 0 ∧ T g = μ • g ∧ π g = h := by
  obtain ⟨g0, rfl⟩ := hsurj h
  obtain ⟨e, he_def⟩ : ∃ e, e = T g0 - μ • g0 := ⟨_, rfl⟩
  have he : π e = 0 := by rw [he_def, map_sub, hint, hS, map_smul, sub_self]
  obtain ⟨Q, hQ⟩ : X - C μ ∣ f - C (f.eval μ) := X_sub_C_dvd_sub_C_eval
  set k := (f.eval μ)⁻¹ • aeval T Q e with hk
  have hTk : T (aeval T Q e) - μ • aeval T Q e = - (f.eval μ • e) := by
    have h1 : aeval T (f - C (f.eval μ)) e = aeval T ((X - C μ) * Q) e := by rw [hQ]
    simp only [map_sub, map_mul, aeval_C, aeval_X, LinearMap.sub_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply, hf e he, zero_sub] at h1
    rw [h1]
  have hπk : π k = 0 := by
    rw [hk, map_smul, aeval_intertwine T S π hint, he, map_zero, smul_zero]
  refine ⟨g0 + k, ?_, ?_, ?_⟩
  · intro h0
    apply hh
    have := congrArg π h0
    rwa [map_add, hπk, add_zero, map_zero] at this
  · have : T k - μ • k = -e := by
      rw [hk, map_smul, smul_comm μ, ← smul_sub, hTk, smul_neg, smul_smul,
        inv_mul_cancel₀ hμ, one_smul]
    rw [map_add, smul_add]
    rw [he_def] at this
    linear_combination (norm := module) this
  · rw [map_add, hπk, add_zero]

end Abstract

/-! ### Constrained backward operators on `ZMod (3^r) × σ` -/

/-- A backward step on states `σ`: the even preimage (weight `we`) is allowed when `ev s` is
`some s'` and moves to state `s'`; the odd preimages (weight `wo` each) likewise with `od`. -/
structure StepData (σ : Type*) where
  ev : σ → Option σ
  od : σ → Option σ
  we : ℂ
  wo : ℂ

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `2⁻¹` modulo `3^r`. -/
def two (r : ℕ) : (ZMod (3 ^ r))ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right _ (by norm_num))

/-- The inverse of `2` modulo `3^r`. -/
def inv2 (r : ℕ) : ZMod (3 ^ r) := ((two r)⁻¹ : (ZMod (3 ^ r))ˣ)

theorem inv2_mul (r : ℕ) : inv2 r * 2 = 1 := by
  have h : ((two r : (ZMod (3 ^ r))ˣ) : ZMod (3 ^ r)) = 2 := by
    simp [two, ZMod.coe_unitOfCoprime]
  rw [inv2, ← h]; exact Units.inv_mul _

/-- Sum of `g` over the odd preimages `y` (`3y = 2a - 1`) of `a` modulo `3^r`. -/
def oddSum (r : ℕ) (g : ZMod (3 ^ r) → ℂ) (a : ZMod (3 ^ r)) : ℂ :=
  ∑ y ∈ univ.filter (fun y : ZMod (3 ^ r) => 3 * y = 2 * a - 1), g y

theorem oddSum_add (r : ℕ) (g h : ZMod (3 ^ r) → ℂ) (a : ZMod (3 ^ r)) :
    oddSum r (fun y => g y + h y) a = oddSum r g a + oddSum r h a := by
  simp [oddSum, Finset.sum_add_distrib]

theorem oddSum_mul (r : ℕ) (c : ℂ) (g : ZMod (3 ^ r) → ℂ) (a : ZMod (3 ^ r)) :
    oddSum r (fun y => c * g y) a = c * oddSum r g a := by
  simp [oddSum, Finset.mul_sum]

/-- The constrained backward transfer operator at level `r`. -/
def opFun (D : StepData σ) (r : ℕ) (g : ZMod (3 ^ r) × σ → ℂ) (x : ZMod (3 ^ r) × σ) : ℂ :=
  (D.ev x.2).elim 0 (fun s => D.we * g (2 * x.1, s)) +
    (D.od x.2).elim 0 (fun s => D.wo * oddSum r (fun y => g (y, s)) x.1)

def op (D : StepData σ) (r : ℕ) : Module.End ℂ (ZMod (3 ^ r) × σ → ℂ) where
  toFun := opFun D r
  map_add' g h := by
    funext x
    simp only [opFun, Pi.add_apply]
    cases D.ev x.2 <;> cases D.od x.2 <;> simp only [Option.elim, oddSum_add] <;> ring
  map_smul' c g := by
    funext x
    simp only [opFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases D.ev x.2 <;> cases D.od x.2 <;> simp only [Option.elim, oddSum_mul] <;> ring

omit [Fintype σ] [DecidableEq σ] in
theorem op_apply (D : StepData σ) (r : ℕ) (g : ZMod (3 ^ r) × σ → ℂ) (x : ZMod (3 ^ r) × σ) :
    op D r g x = (D.ev x.2).elim 0 (fun s => D.we * g (2 * x.1, s)) +
      (D.od x.2).elim 0 (fun s => D.wo * oddSum r (fun y => g (y, s)) x.1) := rfl

/-- Reduction `ZMod (3^(r+1)) → ZMod (3^r)`. -/
abbrev castL (r : ℕ) : ZMod (3 ^ (r + 1)) →+* ZMod (3 ^ r) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ r)) _

/-- Fiber summation from level `r + 1` to level `r`. -/
def proj (σ : Type*) [Fintype σ] [DecidableEq σ] (r : ℕ) :
    (ZMod (3 ^ (r + 1)) × σ → ℂ) →ₗ[ℂ] (ZMod (3 ^ r) × σ → ℂ) where
  toFun g x := ∑ a ∈ univ.filter (fun a => castL r a = x.1), g (a, x.2)
  map_add' g h := by funext x; simp [Finset.sum_add_distrib]
  map_smul' c g := by funext x; simp [Finset.mul_sum]

theorem proj_apply (r : ℕ) (g : ZMod (3 ^ (r + 1)) × σ → ℂ) (x : ZMod (3 ^ r) × σ) :
    proj σ r g x = ∑ a ∈ univ.filter (fun a => castL r a = x.1), g (a, x.2) := rfl

theorem castL_natCast (r k : ℕ) : castL r (k : ZMod (3 ^ (r + 1))) = k := map_natCast _ _

/-- Elements in the kernel of the reduction are killed by `3`. -/
theorem three_mul_of_castL_eq_zero {r : ℕ} {x : ZMod (3 ^ (r + 1))} (hx : castL r x = 0) :
    3 * x = 0 := by
  rw [← ZMod.natCast_zmod_val x, castL_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [← ZMod.natCast_zmod_val x, hk]
  have : ((3 * (3 ^ r * k) : ℕ) : ZMod (3 ^ (r + 1))) = 0 := by
    rw [← mul_assoc, ← pow_succ', Nat.cast_mul, ZMod.natCast_self, zero_mul]
  simpa using this

theorem three_mul_eq_of_castL_eq {r : ℕ} {x y : ZMod (3 ^ (r + 1))} (h : castL r x = castL r y) :
    3 * x = 3 * y := by
  have := three_mul_of_castL_eq_zero (x := x - y) (by rw [map_sub, h, sub_self])
  linear_combination this

/-- On the kernel of the fiber summation, the odd-preimage sum vanishes. -/
theorem oddSum_eq_zero {r : ℕ} {f : ZMod (3 ^ (r + 1)) → ℂ}
    (hf : ∀ b, ∑ a ∈ univ.filter (fun a => castL r a = b), f a = 0) (a : ZMod (3 ^ (r + 1))) :
    oddSum (r + 1) f a = 0 := by
  unfold oddSum
  rw [← Finset.sum_fiberwise _ (castL r) f]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hex : ∃ y0, castL r y0 = b ∧ 3 * y0 = 2 * a - 1
  · obtain ⟨y0, hy0b, hy0⟩ := hex
    rw [← hf b, Finset.filter_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hy
      exact ⟨by rw [three_mul_eq_of_castL_eq (hy.trans hy0b.symm), hy0], hy⟩
  · apply Finset.sum_eq_zero
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    exact absurd ⟨y, hy.2, hy.1⟩ hex

/-- Even part of the intertwining: doubling maps fibers to fibers. -/
theorem sum_fiber_double (r : ℕ) (f : ZMod (3 ^ (r + 1)) → ℂ) (b : ZMod (3 ^ r)) :
    ∑ a ∈ univ.filter (fun a => castL r a = b), f (2 * a) =
      ∑ a ∈ univ.filter (fun a => castL r a = 2 * b), f a := by
  have hu := inv2_mul (r + 1)
  have hu' : castL r (inv2 (r + 1)) * 2 = 1 := by
    have := congrArg (castL r) hu
    rwa [map_mul, map_ofNat, map_one] at this
  apply Finset.sum_nbij' (fun a => 2 * a) (fun a => inv2 (r + 1) * a)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [map_mul, map_ofNat, ha]
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [map_mul, ha, ← mul_assoc, hu', one_mul]
  · intro a _
    linear_combination a * hu
  · intro a _
    linear_combination a * hu
  · intro a _; rfl

theorem ite_sum_zero {ι : Type*} (t : Finset ι) (p : Prop) [Decidable p] (g : ι → ℂ) :
    (if p then ∑ i ∈ t, g i else 0) = ∑ i ∈ t, if p then g i else 0 := by
  split_ifs <;> simp

/-- Odd part of the intertwining. -/
theorem sum_fiber_oddSum (r : ℕ) (f : ZMod (3 ^ (r + 1)) → ℂ) (b : ZMod (3 ^ r)) :
    ∑ a ∈ univ.filter (fun a => castL r a = b), oddSum (r + 1) f a =
      oddSum r (fun y' => ∑ y ∈ univ.filter (fun y => castL r y = y'), f y) b := by
  have hu := inv2_mul (r + 1)
  have hc : castL r (inv2 (r + 1)) * 2 = 1 := by
    have := congrArg (castL r) hu
    rwa [map_mul, map_ofNat, map_one] at this
  have key : ∀ a x : ZMod (3 ^ (r + 1)), (3 * a = 2 * x - 1) ↔ x = inv2 (r + 1) * (3 * a + 1) := by
    intro a x
    constructor
    · intro h; rw [h]; linear_combination (-x) * hu
    · intro h; rw [h]; linear_combination (-(3 * a + 1)) * hu
  unfold oddSum
  simp_rw [Finset.sum_filter, ite_sum_zero]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
    (f := fun y' y => if 3 * y' = 2 * b - 1 then (if castL r y = y' then f y else 0) else 0)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (inv2 (r + 1) * (3 * a + 1)), Finset.sum_eq_single (castL r a)]
  · simp only [key, ite_true]
    by_cases h : castL r (inv2 (r + 1) * (3 * a + 1)) = b
    · rw [ite_eq_left h, ite_eq_left]
      rw [← h, map_mul, map_add, map_mul, map_ofNat, map_one]
      linear_combination (-(3 * castL r a + 1)) * hc
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      apply h
      have : 3 * castL r a + 1 = 2 * b := by linear_combination h'
      rw [map_mul, map_add, map_mul, map_ofNat, map_one, this]
      linear_combination b * hc
  · intro y' _ hy'
    rw [ite_eq_right (Ne.symm hy'), ite_self]
  · intro h; exact absurd (mem_univ _) h
  · intro x _ hx
    simp only [show ¬ (3 * a = 2 * x - 1) from fun h => hx ((key a x).mp h), ite_false,
      ite_self]
  · intro h; exact absurd (mem_univ _) h

/-- **Fiber summation intertwines** the level-`(r+1)` and level-`r` operators. -/
theorem proj_op (D : StepData σ) (r : ℕ) (g : ZMod (3 ^ (r + 1)) × σ → ℂ) :
    proj σ r (op D (r + 1) g) = op D r (proj σ r g) := by
  funext x
  rw [proj_apply, op_apply]
  simp only [op_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  · cases D.ev x.2 with
    | none => simp
    | some s =>
      simp only [Option.elim, ← Finset.mul_sum, proj_apply]
      rw [sum_fiber_double r (fun a => g (a, s))]
  · cases D.od x.2 with
    | none => simp
    | some s =>
      simp only [Option.elim, ← Finset.mul_sum, proj_apply]
      rw [sum_fiber_oddSum r (fun a => g (a, s))]

/-- A section of the reduction. -/
theorem castL_val (r : ℕ) (b : ZMod (3 ^ r)) :
    castL r ((b.val : ℕ) : ZMod (3 ^ (r + 1))) = b := by
  rw [castL_natCast, ZMod.natCast_zmod_val]

theorem proj_surjective (r : ℕ) : Function.Surjective (proj σ r) := by
  intro h
  refine ⟨fun x => if x.1 = ((castL r x.1).val : ZMod _) then h (castL r x.1, x.2) else 0, ?_⟩
  funext x
  rw [proj_apply]
  rw [Finset.sum_eq_single ((x.1.val : ℕ) : ZMod (3 ^ (r + 1)))]
  · show (if _ = _ then _ else _) = _
    rw [castL_val, ite_eq_left rfl]
  · intro a ha hne
    simp only [mem_filter, mem_univ, true_and] at ha
    show (if _ = _ then _ else _) = _
    rw [ha, ite_eq_right hne]
  · intro hn
    exact absurd (by simp only [mem_filter, mem_univ, true_and]; exact castL_val r x.1) hn

/-- On `ker (proj)`, only the even branch survives. -/
theorem op_of_proj_eq_zero (D : StepData σ) (r : ℕ) {g : ZMod (3 ^ (r + 1)) × σ → ℂ}
    (hg : proj σ r g = 0) (x : ZMod (3 ^ (r + 1)) × σ) :
    op D (r + 1) g x = (D.ev x.2).elim 0 (fun s => D.we * g (2 * x.1, s)) := by
  rw [op_apply]
  cases D.od x.2 with
  | none => simp
  | some s =>
    simp only [Option.elim]
    rw [oddSum_eq_zero (f := fun y => g (y, s)), mul_zero, add_zero]
    intro b
    have := congrFun hg (b, s)
    rwa [proj_apply] at this

theorem proj_op_of_proj_eq_zero (D : StepData σ) (r : ℕ) {g : ZMod (3 ^ (r + 1)) × σ → ℂ}
    (hg : proj σ r g = 0) : proj σ r (op D (r + 1) g) = 0 := by
  rw [proj_op, hg, map_zero]

/-- Eigenvalue predicate at level `r`. -/
def HasEig (D : StepData σ) (r : ℕ) (μ : ℂ) : Prop :=
  ∃ g : ZMod (3 ^ r) × σ → ℂ, g ≠ 0 ∧ op D r g = μ • g

theorem hasEig_descend (D : StepData σ) (r : ℕ) (f : ℂ[X])
    (hf : ∀ g, proj σ r g = 0 → aeval (op D (r + 1)) f g = 0) {μ : ℂ}
    (h : HasEig D (r + 1) μ) : HasEig D r μ ∨ f.eval μ = 0 := by
  obtain ⟨g, hg, hT⟩ := h
  rcases eigen_descend (op D (r + 1)) (op D r) (proj σ r) (proj_op D r) f hf hg hT with h | h
  · exact Or.inl ⟨_, h.1, h.2⟩
  · exact Or.inr h

theorem hasEig_lift (D : StepData σ) (r : ℕ) (f : ℂ[X])
    (hf : ∀ g, proj σ r g = 0 → aeval (op D (r + 1)) f g = 0) {μ : ℂ} (hμ : f.eval μ ≠ 0)
    (h : HasEig D r μ) : HasEig D (r + 1) μ := by
  obtain ⟨h, hh, hS⟩ := h
  obtain ⟨g, hg, hT, -⟩ := eigen_lift (op D (r + 1)) (op D r) (proj σ r) (proj_surjective r)
    (proj_op D r) f hf hμ hh hS
  exact ⟨g, hg, hT⟩

/-! ### Level `0` and generic helpers -/

instance : Subsingleton (ZMod (3 ^ 0)) := by
  show Subsingleton (Fin 1); infer_instance

theorem op_zero_apply (D : StepData σ) (g : ZMod (3 ^ 0) × σ → ℂ) (x : ZMod (3 ^ 0) × σ) :
    op D 0 g x = (D.ev x.2).elim 0 (fun s => D.we * g (0, s)) +
      (D.od x.2).elim 0 (fun s => D.wo * g (0, s)) := by
  rw [op_apply]
  have h2 : 2 * x.1 = 0 := Subsingleton.elim _ _
  have ho : ∀ f : ZMod (3 ^ 0) → ℂ, oddSum 0 f x.1 = f 0 := by
    intro f
    unfold oddSum
    rw [Finset.filter_true_of_mem (fun y _ => Subsingleton.elim _ _)]
    exact Fintype.sum_subsingleton f 0
  rw [h2]
  simp only [ho]

theorem ne_zero_level0 {g : ZMod (3 ^ 0) × σ → ℂ} (hg : g ≠ 0) : ∃ s, g (0, s) ≠ 0 := by
  by_contra h
  push Not at h
  apply hg
  funext x
  rw [show x = (0, x.2) from Prod.ext (Subsingleton.elim _ _) rfl]
  exact h x.2

theorem proj_iterate_eq_zero (D : StepData σ) (r k : ℕ) {g : ZMod (3 ^ (r + 1)) × σ → ℂ}
    (hg : proj σ r g = 0) : proj σ r ((op D (r + 1) ^ k) g) = 0 := by
  rw [iterate_intertwine _ _ _ (proj_op D r), hg, map_zero]

/-- The power of `3` that vanishes modulo `3^r` but not modulo `3^(r+1)`. -/
theorem castL_pow (r : ℕ) : castL r ((3 ^ r : ℕ) : ZMod (3 ^ (r + 1))) = 0 := by
  rw [castL_natCast, ZMod.natCast_self]

theorem pow_ne_zero_mod (r : ℕ) : ((3 ^ r : ℕ) : ZMod (3 ^ (r + 1))) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  omega

/-- A nonzero vector in `ker (proj)` that is supported on one state. -/
def kerVec (r : ℕ) (s0 : σ) : ZMod (3 ^ (r + 1)) × σ → ℂ := fun x =>
  if x.2 = s0 then (if x.1 = 0 then 1 else 0) - (if x.1 = ((3 ^ r : ℕ) : ZMod _) then 1 else 0)
  else 0

theorem kerVec_ne_zero (r : ℕ) (s0 : σ) : kerVec r s0 ≠ 0 := by
  intro h
  have := congrFun h (0, s0)
  simp only [kerVec, ite_true, Pi.zero_apply] at this
  rw [ite_eq_right (Ne.symm (pow_ne_zero_mod r))] at this
  norm_num at this

theorem proj_kerVec (r : ℕ) (s0 : σ) : proj σ r (kerVec r s0) = 0 := by
  funext x
  rw [proj_apply]
  simp only [kerVec, Pi.zero_apply]
  split_ifs with h
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [mem_filter, mem_univ, true_and, map_zero, castL_pow, sub_self]
  · simp

theorem kerVec_apply_ne (r : ℕ) {s0 s : σ} (h : s ≠ s0) (a : ZMod (3 ^ (r + 1))) :
    kerVec r s0 (a, s) = 0 := by
  simp [kerVec, h]

/-! ### The no-`00` backward operator -/

/-- No two consecutive even steps: from `(a, p)` (`p` = next parity is odd), the even preimage
is allowed only when `p = true`; odd preimages always (residue permitting). -/
noncomputable def no00 : StepData Bool where
  ev p := if p then some false else none
  od _ := some true
  we := 1 / 2
  wo := 1 / 2

theorem no00_level0 (μ : ℂ) : HasEig no00 0 μ ↔ 4 * μ ^ 2 = 2 * μ + 1 := by
  constructor
  · rintro ⟨g, hg, hT⟩
    have h0 := congrFun hT (0, false)
    have h1 := congrFun hT (0, true)
    simp only [op_zero_apply, no00, Option.elim, Pi.smul_apply, smul_eq_mul, ite_true,
      Bool.false_eq_true, ite_false] at h0 h1
    obtain ⟨s, hs⟩ := ne_zero_level0 hg
    have hf : g (0, false) ≠ 0 := by
      intro hf0
      rw [hf0, mul_zero, zero_add] at h0 h1
      cases s
      · exact hs hf0
      · apply hs
        have : g (0, true) = 0 := by linear_combination 2 * h0
        exact this
    apply mul_left_cancel₀ hf
    linear_combination (2 - 4 * μ) * h0 + (-2) * h1
  · intro h
    refine ⟨fun x => if x.2 then 2 * μ else 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 (0, false)
      simp at this
    · funext x
      obtain ⟨a, b⟩ := x
      rw [op_zero_apply]
      cases b <;> simp [no00]
      linear_combination (-1 / 2) * h

theorem aeval_sq_apply {M : Type*} [AddCommGroup M] [Module ℂ M] (T : Module.End ℂ M) (v : M) :
    aeval T ((X : ℂ[X]) ^ 2) v = T (T v) := by
  rw [aeval_X_pow, sq, mul_apply_eq_comp]

/-- On `ker (proj)` the no-`00` operator squares to zero. -/
theorem no00_sq_ker (r : ℕ) {g : ZMod (3 ^ (r + 1)) × Bool → ℂ} (hg : proj Bool r g = 0) :
    op no00 (r + 1) (op no00 (r + 1) g) = 0 := by
  funext x
  rw [op_of_proj_eq_zero no00 r (proj_op_of_proj_eq_zero no00 r hg)]
  obtain ⟨a, b⟩ := x
  cases b
  · simp [no00]
  · show (1 / 2 : ℂ) * op no00 (r + 1) g (2 * a, false) = 0
    rw [op_of_proj_eq_zero no00 r hg]
    simp [no00]

theorem no00_ann (r : ℕ) (g : ZMod (3 ^ (r + 1)) × Bool → ℂ) (hg : proj Bool r g = 0) :
    aeval (op no00 (r + 1)) ((X : ℂ[X]) ^ 2) g = 0 := by
  rw [aeval_sq_apply]; exact no00_sq_ker r hg

theorem no00_mem : ∀ (r : ℕ) {μ : ℂ}, HasEig no00 r μ → 4 * μ ^ 2 = 2 * μ + 1 ∨ μ = 0
  | 0, μ, h => Or.inl ((no00_level0 μ).mp h)
  | r + 1, μ, h => by
    rcases hasEig_descend no00 r _ (no00_ann r) h with h' | h'
    · exact no00_mem r h'
    · right; simpa using h'

theorem no00_lift {μ : ℂ} (hμ : 4 * μ ^ 2 = 2 * μ + 1) : ∀ r, HasEig no00 r μ
  | 0 => (no00_level0 μ).mpr hμ
  | r + 1 => hasEig_lift no00 r _ (no00_ann r)
      (by simp only [eval_pow, eval_X]; rintro h; rw [pow_eq_zero_iff two_ne_zero] at h
          subst h; norm_num at hμ) (no00_lift hμ r)

theorem no00_zero (r : ℕ) : HasEig no00 (r + 1) 0 := by
  refine ⟨kerVec r true, kerVec_ne_zero r true, ?_⟩
  rw [zero_smul]
  funext x
  rw [op_of_proj_eq_zero no00 r (proj_kerVec r true)]
  obtain ⟨a, b⟩ := x
  cases b
  · simp [no00]
  · simp [no00, kerVec_apply_ne r (show false ≠ true by decide)]

/-- **Spectrum of the no-`00` backward operator at every level `3^r`:** the nonzero eigenvalues
are exactly the roots of `4μ² = 2μ + 1`, and `0` is an eigenvalue exactly when `r ≥ 1`. -/
theorem no00_spectrum (r : ℕ) (μ : ℂ) :
    HasEig no00 r μ ↔ 4 * μ ^ 2 = 2 * μ + 1 ∨ (μ = 0 ∧ 1 ≤ r) := by
  constructor
  · intro h
    rcases no00_mem r h with h' | h'
    · exact Or.inl h'
    · right
      refine ⟨h', ?_⟩
      rcases r with _ | r
      · subst h'; have := (no00_level0 0).mp h; norm_num at this
      · omega
  · rintro (h | ⟨rfl, hr⟩)
    · exact no00_lift h r
    · obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact no00_zero r

open scoped goldenRatio in
theorem quad_golden (μ : ℂ) :
    4 * μ ^ 2 = 2 * μ + 1 ↔ μ = (φ : ℂ) / 2 ∨ μ = (ψ : ℂ) / 2 := by
  have h1 : ((φ : ℝ) : ℂ) + (ψ : ℂ) = 1 := by exact_mod_cast Real.goldenRatio_add_goldenConj
  have h2 : ((φ : ℝ) : ℂ) * (ψ : ℂ) = -1 := by exact_mod_cast Real.goldenRatio_mul_goldenConj
  have key : 4 * μ ^ 2 - (2 * μ + 1) = 4 * ((μ - (φ : ℂ) / 2) * (μ - (ψ : ℂ) / 2)) := by
    linear_combination (2 * μ) * h1 - h2
  rw [← sub_eq_zero, key, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_num

open scoped goldenRatio in
/-- **No-`00` spectrum in closed form**, for every `r`: `{φ/2, ψ/2}`, plus `0` once `r ≥ 1`.
`φ/2 ≈ 0.809` is strictly dominant: every other eigenvalue has modulus at most `(φ - 1)/2`. -/
theorem no00_spectrum_golden (r : ℕ) (μ : ℂ) :
    HasEig no00 r μ ↔ μ = (φ : ℂ) / 2 ∨ μ = (ψ : ℂ) / 2 ∨ (μ = 0 ∧ 1 ≤ r) := by
  rw [no00_spectrum, quad_golden, or_assoc]

open scoped goldenRatio in
theorem no00_spectral_gap {r : ℕ} {μ : ℂ} (h : HasEig no00 r μ) :
    μ = (φ : ℂ) / 2 ∨ ‖μ‖ ≤ (φ - 1) / 2 := by
  have hφ := Real.one_lt_goldenRatio
  rcases (no00_spectrum_golden r μ).mp h with h | h | ⟨h, -⟩
  · exact Or.inl h
  · right
    rw [h, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two,
      abs_of_neg Real.goldenConj_neg]
    linarith [Real.one_sub_goldenRatio]
  · right; rw [h, norm_zero]; linarith

/-! ### The no-`111` backward operator -/

/-- No three consecutive odd steps: states `c ∈ {0,1,2}` count leading odd steps; the even
preimage is always allowed (to `c = 0`), odd preimages only when `c ≤ 1` (to `c + 1`). -/
noncomputable def no111 : StepData (Fin 3) where
  ev _ := some 0
  od c := if c.val ≤ 1 then some (c + 1) else none
  we := 1 / 2
  wo := 1 / 2

theorem no111_level0 (μ : ℂ) : HasEig no111 0 μ ↔ 8 * μ ^ 3 = 4 * μ ^ 2 + 2 * μ + 1 := by
  constructor
  · rintro ⟨g, hg, hT⟩
    have h0 := congrFun hT (0, 0)
    have h1 := congrFun hT (0, 1)
    have h2 := congrFun hT (0, 2)
    simp only [op_zero_apply] at h0 h1 h2
    simp [no111] at h0 h1 h2
    norm_num at h0 h1 h2
    obtain ⟨s, hs⟩ := ne_zero_level0 hg
    have hf : g (0, 0) ≠ 0 := by
      intro hf0
      rw [hf0] at h0 h1 h2
      have e1 : g (0, 1) = 0 := by linear_combination 2 * h0
      have e2 : g (0, 2) = 0 := by linear_combination 2 * h1 + 2 * μ * e1
      fin_cases s <;> simp_all
    apply mul_left_cancel₀ hf
    linear_combination (-8 * μ ^ 2) * h0 + (-4 * μ) * h1 + (-2) * h2
  · intro h
    refine ⟨fun x => if x.2 = 0 then 1 else if x.2 = 1 then 2 * μ - 1 else 4 * μ ^ 2 - 2 * μ - 1,
      ?_, ?_⟩
    · intro h0
      have := congrFun h0 (0, 0)
      simp at this
    · funext x
      obtain ⟨a, c⟩ := x
      rw [op_zero_apply]
      fin_cases c <;> simp [no111] <;> norm_num
      all_goals first | ring1 | linear_combination (-1 / 2) * h

/-- `2` has order dividing `2·3^r` modulo `3^(r+1)`. -/
theorem two_pow_mod (r : ℕ) : (2 : ZMod (3 ^ (r + 1))) ^ (2 * 3 ^ r) = 1 := by
  have hd : ∀ r : ℕ, (3 : ℤ) ^ (r + 1) ∣ 4 ^ (3 ^ r) - 1 := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      have h3 : (3 : ℤ) ∣ 4 ^ (3 ^ r) - 1 := (dvd_pow_self 3 (by omega)).trans ih
      have e : (4 : ℤ) ^ (3 ^ (r + 1)) - 1 =
          (4 ^ (3 ^ r) - 1) * ((4 ^ (3 ^ r) - 1) ^ 2 + 3 * 4 ^ (3 ^ r)) := by
        rw [pow_succ, pow_mul]; ring
      have h4 : (3 : ℤ) ∣ (4 ^ (3 ^ r) - 1) ^ 2 + 3 * 4 ^ (3 ^ r) :=
        dvd_add (dvd_pow h3 two_ne_zero) (dvd_mul_right 3 _)
      rw [e, pow_succ]
      exact mul_dvd_mul ih h4
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 ^ (3 ^ r) - 1) (3 ^ (r + 1))).mpr
    (by exact_mod_cast hd r)
  push_cast at this
  rw [pow_mul]
  linear_combination this

theorem no111_iter_ker (r : ℕ) {g : ZMod (3 ^ (r + 1)) × Fin 3 → ℂ} (hg : proj (Fin 3) r g = 0)
    (k : ℕ) (a : ZMod (3 ^ (r + 1))) (c : Fin 3) :
    ((op no111 (r + 1)) ^ (k + 1)) g (a, c) = (1 / 2) ^ (k + 1) * g (2 ^ (k + 1) * a, 0) := by
  induction k generalizing a c with
  | zero =>
    rw [zero_add, pow_one, op_of_proj_eq_zero no111 r hg]
    simp [no111]
  | succ k ih =>
    rw [pow_succ' (op no111 (r + 1)) (k + 1), mul_apply_eq_comp,
      op_of_proj_eq_zero no111 r (proj_iterate_eq_zero no111 r (k + 1) hg)]
    show (1 / 2 : ℂ) * ((op no111 (r + 1)) ^ (k + 1)) g (2 * a, 0) = _
    rw [ih]
    ring_nf

/-- The polynomial killing the no-`111` operator on `ker (proj)` at level `r + 1`. -/
noncomputable def no111Poly (r : ℕ) : ℂ[X] :=
  X ^ (2 * 3 ^ r + 1) - C ((1 / 2 : ℂ) ^ (2 * 3 ^ r)) * X

theorem no111_ann (r : ℕ) (g : ZMod (3 ^ (r + 1)) × Fin 3 → ℂ) (hg : proj (Fin 3) r g = 0) :
    aeval (op no111 (r + 1)) (no111Poly r) g = 0 := by
  funext x
  obtain ⟨a, c⟩ := x
  simp only [no111Poly, map_sub, map_mul, aeval_X_pow, aeval_C, aeval_X, LinearMap.sub_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  have h1 := no111_iter_ker r hg 0 a c
  rw [zero_add, pow_one] at h1
  rw [no111_iter_ker r hg, h1, pow_succ 2, mul_assoc, two_pow_mod, one_mul]
  ring_nf

theorem eval_no111Poly (r : ℕ) (μ : ℂ) :
    (no111Poly r).eval μ = μ * ((μ ^ (2 * 3 ^ r)) - (1 / 2) ^ (2 * 3 ^ r)) := by
  simp [no111Poly]; ring

/-- A root of `ν³ = ν² + ν + 1` is never a root of unity. -/
theorem trib_ne_root_of_unity {ν : ℂ} (h : ν ^ 3 = ν ^ 2 + ν + 1) {n : ℕ} (hn : n ≠ 0) :
    ν ^ n ≠ 1 := by
  intro hpow
  have hn1 : ‖ν‖ = 1 := by
    have := congrArg norm hpow
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this
  set w := (starRingEnd ℂ) ν with hw
  have hp : ν * w = 1 := by
    rw [hw, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1]; norm_num
  have hc : w ^ 3 = w ^ 2 + w + 1 := by
    have := congrArg (starRingEnd ℂ) h
    simpa [map_add, map_pow] using this
  have e1 : ν + ν ^ 2 + ν ^ 3 = 1 := by
    linear_combination (-ν ^ 3) * hc + ((ν ^ 2 * w ^ 2 + ν * w + 1) - ν * (ν * w + 1) - ν ^ 2) * hp
  have e2 : ν * (ν + 1) = 0 := by linear_combination (-1 / 2) * h + (1 / 2) * e1
  rcases mul_eq_zero.mp e2 with h0 | h0
  · rw [h0] at h; norm_num at h
  · rw [show ν = -1 by linear_combination h0] at h; norm_num at h

theorem no111_mem : ∀ (r : ℕ) {μ : ℂ}, HasEig no111 r μ →
    8 * μ ^ 3 = 4 * μ ^ 2 + 2 * μ + 1 ∨ μ = 0 ∨ ∃ s < r, (2 * μ) ^ (2 * 3 ^ s) = 1
  | 0, μ, h => Or.inl ((no111_level0 μ).mp h)
  | r + 1, μ, h => by
    rcases hasEig_descend no111 r _ (no111_ann r) h with h' | h'
    · rcases no111_mem r h' with h'' | h'' | ⟨s, hs, h''⟩
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr ⟨s, by omega, h''⟩)
    · rw [eval_no111Poly] at h'
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact Or.inr (Or.inl h0)
      · refine Or.inr (Or.inr ⟨r, by omega, ?_⟩)
        rw [mul_pow, sub_eq_zero.mp h0, ← mul_pow]; norm_num

theorem no111_lift {μ : ℂ} (hμ : 8 * μ ^ 3 = 4 * μ ^ 2 + 2 * μ + 1) : ∀ r, HasEig no111 r μ
  | 0 => (no111_level0 μ).mpr hμ
  | r + 1 => by
    refine hasEig_lift no111 r _ (no111_ann r) ?_ (no111_lift hμ r)
    rw [eval_no111Poly]
    have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at hμ
    have hν : (2 * μ) ^ 3 = (2 * μ) ^ 2 + 2 * μ + 1 := by linear_combination hμ
    have := trib_ne_root_of_unity hν (n := 2 * 3 ^ r) (by positivity)
    refine mul_ne_zero hμ0 (sub_ne_zero.mpr fun h => this ?_)
    rw [mul_pow, h, ← mul_pow]; norm_num

theorem no111_zero (r : ℕ) : HasEig no111 (r + 1) 0 := by
  refine ⟨kerVec r 2, kerVec_ne_zero r 2, ?_⟩
  rw [zero_smul]
  funext x
  rw [op_of_proj_eq_zero no111 r (proj_kerVec r 2)]
  simp [no111, kerVec_apply_ne r (show (0 : Fin 3) ≠ 2 by decide)]

/-- **Spectrum of the no-`111` backward operator at level `3^r`**: the eigenvalues are the three
roots of `8μ³ = 4μ² + 2μ + 1` (present at every level), `0` (present from level `1` on), and
otherwise only halves of roots of unity of order dividing `2·3^s` for some `s < r`. -/
theorem no111_spectrum (r : ℕ) (μ : ℂ) :
    (HasEig no111 r μ → 8 * μ ^ 3 = 4 * μ ^ 2 + 2 * μ + 1 ∨ μ = 0 ∨
      ∃ s < r, (2 * μ) ^ (2 * 3 ^ s) = 1) ∧
    (8 * μ ^ 3 = 4 * μ ^ 2 + 2 * μ + 1 ∨ (μ = 0 ∧ 1 ≤ r) → HasEig no111 r μ) := by
  refine ⟨no111_mem r, ?_⟩
  rintro (h | ⟨rfl, hr⟩)
  · exact no111_lift h r
  · obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact no111_zero r

/-- The tribonacci constant: the real root of `t³ = t² + t + 1`, with `1.839 < t < 1.84`. -/
theorem trib_exists : ∃ t : ℝ, t ^ 3 = t ^ 2 + t + 1 ∧ 1.839 < t ∧ t < 1.84 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) (Set.Icc 1.839 1.84) := by
    fun_prop
  have := intermediate_value_Ioo (by norm_num : (1.839 : ℝ) ≤ 1.84) hc
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.839)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.84) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := this h0
  exact ⟨t, by simp only at ht; linarith, ht1, ht2⟩

/-- The two other roots of the tribonacci cubic have modulus `< 1`. -/
theorem trib_other_roots {t : ℝ} (ht : t ^ 3 = t ^ 2 + t + 1) (h1 : 1.839 < t) (h2 : t < 1.84)
    {ν : ℂ} (hν : ν ^ 3 = ν ^ 2 + ν + 1) : ν = t ∨ ‖ν‖ < 1 := by
  by_cases hνt : ν = t
  · exact Or.inl hνt
  right
  have hq : ν ^ 2 + ((t : ℂ) - 1) * ν + ((t : ℂ) ^ 2 - t - 1) = 0 := by
    have htc : (t : ℂ) ^ 3 = (t : ℂ) ^ 2 + t + 1 := by exact_mod_cast ht
    have : (ν - t) * (ν ^ 2 + ((t : ℂ) - 1) * ν + ((t : ℂ) ^ 2 - t - 1)) = 0 := by
      linear_combination hν - htc
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hνt)
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  have hn : ‖ν‖ ^ 2 = ν.re ^ 2 + ν.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlt : ‖ν‖ ^ 2 < 1 := by
    rw [hn]
    by_cases hy : ν.im = 0
    · rw [hy] at hre
      nlinarith [sq_nonneg (ν.re + (t - 1) / 2)]
    · have hx : 2 * ν.re + (t - 1) = 0 := by
        apply mul_left_cancel₀ hy
        linear_combination him
      nlinarith [sq_nonneg (ν.re + (t - 1) / 2)]
  nlinarith [norm_nonneg ν]

/-- **Strict dominance for no-`111`**: there is a real `Λ = t/2 ≈ 0.9196` (`t` the tribonacci
constant) that is an eigenvalue at every level `3^r`, and every other eigenvalue at every
level has modulus at most `1/2`. -/
theorem no111_dominant : ∃ Λ : ℝ, 8 * Λ ^ 3 = 4 * Λ ^ 2 + 2 * Λ + 1 ∧ 0.9195 < Λ ∧ Λ < 0.92 ∧
    (∀ r, HasEig no111 r Λ) ∧ ∀ r (μ : ℂ), HasEig no111 r μ → μ = Λ ∨ ‖μ‖ ≤ 1 / 2 := by
  obtain ⟨t, ht, h1, h2⟩ := trib_exists
  have hΛ : 8 * (t / 2) ^ 3 = 4 * (t / 2) ^ 2 + 2 * (t / 2) + 1 := by linear_combination ht
  refine ⟨t / 2, hΛ, by linarith, by linarith, fun r => no111_lift (by exact_mod_cast hΛ) r, ?_⟩
  intro r μ h
  rcases no111_mem r h with h' | h' | ⟨s, -, h'⟩
  · have hν : (2 * μ) ^ 3 = (2 * μ) ^ 2 + 2 * μ + 1 := by linear_combination h'
    rcases trib_other_roots ht h1 h2 hν with h'' | h''
    · left; push_cast; linear_combination h'' / 2
    · right
      rw [norm_mul, Complex.norm_two] at h''
      linarith
  · right; rw [h', norm_zero]; norm_num
  · right
    have := congrArg norm h'
    rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity),
      norm_mul, Complex.norm_two] at this
    linarith

/-! ### The counting family `A_Z` (no-`0^{Z+1}` counting, weights `1` and `1/3`) -/

/-- States `c ∈ {0,…,Z}` count the trailing even steps; an even preimage is allowed only while
`c < Z` (to `c + 1`), an odd preimage always (to `0`), with weight `1/3`. -/
noncomputable def count (Z : ℕ) : StepData (Fin (Z + 1)) where
  ev c := if h : c.val < Z then some ⟨c.val + 1, by omega⟩ else none
  od _ := some 0
  we := 1
  wo := 1 / 3

theorem count_op0 (Z : ℕ) (g : ZMod (3 ^ 0) × Fin (Z + 1) → ℂ) (c : ℕ) (hc : c < Z + 1) :
    op (count Z) 0 g (0, ⟨c, hc⟩) =
      (if h : c < Z then g (0, ⟨c + 1, by omega⟩) else 0) + g (0, 0) / 3 := by
  rw [op_zero_apply]
  simp only [count]
  split_ifs <;> simp <;> ring

theorem geomS_succ (μ : ℂ) (c : ℕ) :
    ∑ i ∈ range (c + 1), μ ^ i = μ * ∑ i ∈ range c, μ ^ i + 1 := by
  rw [sum_range_succ', mul_sum, pow_zero]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem count_level0 (Z : ℕ) (μ : ℂ) :
    HasEig (count Z) 0 μ ↔ 3 * μ ^ (Z + 1) = ∑ i ∈ range (Z + 1), μ ^ i := by
  constructor
  · rintro ⟨g, hg, hT⟩
    set u := g (0, 0) / 3 with hu
    have heq : ∀ c (hc : c < Z + 1), op (count Z) 0 g (0, ⟨c, hc⟩) = μ * g (0, ⟨c, hc⟩) :=
      fun c hc => by simpa using congrFun hT (0, ⟨c, hc⟩)
    have hform : ∀ c (hc : c < Z + 1),
        g (0, ⟨c, hc⟩) = u * (3 * μ ^ c - ∑ i ∈ range c, μ ^ i) := by
      intro c
      induction c with
      | zero => intro hc; simp [hu]
      | succ c ih =>
        intro hc
        have h := heq c (by omega)
        rw [count_op0, dite_eq_left (by omega)] at h
        rw [show g (0, ⟨c + 1, hc⟩) = μ * g (0, ⟨c, by omega⟩) - u by
          rw [← hu] at h; linear_combination h, ih (by omega), geomS_succ, pow_succ]
        ring
    have hlast := heq Z (by omega)
    rw [count_op0, dite_eq_right (lt_irrefl Z), zero_add, ← hu, hform] at hlast
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hg
      funext x
      obtain ⟨a, c⟩ := x
      have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      rw [show c = ⟨c.val, c.isLt⟩ from rfl, hform, hu0, zero_mul]
      rfl
    apply mul_left_cancel₀ hu0
    rw [geomS_succ, pow_succ]
    linear_combination (-1 : ℂ) * hlast
  · intro h
    refine ⟨fun x => 3 * μ ^ x.2.val - ∑ i ∈ range x.2.val, μ ^ i, ?_, ?_⟩
    · intro h0
      have := congrFun h0 (0, 0)
      simp at this
    · funext x
      obtain ⟨a, c, hc⟩ := x
      have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      rw [count_op0]
      simp only [Fin.val_zero, pow_zero, range_zero, sum_empty, sub_zero, Pi.smul_apply,
        smul_eq_mul]
      split_ifs with hcZ
      · rw [geomS_succ, pow_succ]
        ring
      · obtain rfl : c = Z := by omega
        rw [geomS_succ, pow_succ] at h
        linear_combination (-1 : ℂ) * h

/-- On `ker (proj)` the counting operator only shifts the counter up, so `Z + 1` steps kill it. -/
theorem count_iter_ker (Z r : ℕ) {g : ZMod (3 ^ (r + 1)) × Fin (Z + 1) → ℂ}
    (hg : proj (Fin (Z + 1)) r g = 0) (k : ℕ) :
    ∀ (a : ZMod (3 ^ (r + 1))) (c : Fin (Z + 1)), Z < c.val + k →
      ((op (count Z) (r + 1)) ^ k) g (a, c) = 0 := by
  induction k with
  | zero => intro a c hc; omega
  | succ k ih =>
    intro a c hc
    rw [pow_succ' (op (count Z) (r + 1)) k, mul_apply_eq_comp,
      op_of_proj_eq_zero (count Z) r (proj_iterate_eq_zero (count Z) r k hg)]
    simp only [count]
    split_ifs with h
    · simp only [Option.elim, one_mul]
      exact ih _ _ (by simp; omega)
    · rfl

theorem count_ann (Z r : ℕ) (g : ZMod (3 ^ (r + 1)) × Fin (Z + 1) → ℂ)
    (hg : proj (Fin (Z + 1)) r g = 0) :
    aeval (op (count Z) (r + 1)) ((X : ℂ[X]) ^ (Z + 1)) g = 0 := by
  rw [aeval_X_pow]
  funext x
  exact count_iter_ker Z r hg (Z + 1) x.1 x.2 (by omega)

theorem count_mem (Z : ℕ) : ∀ (r : ℕ) {μ : ℂ}, HasEig (count Z) r μ →
    3 * μ ^ (Z + 1) = ∑ i ∈ range (Z + 1), μ ^ i ∨ μ = 0
  | 0, μ, h => Or.inl ((count_level0 Z μ).mp h)
  | r + 1, μ, h => by
    rcases hasEig_descend (count Z) r _ (count_ann Z r) h with h' | h'
    · exact count_mem Z r h'
    · right; simpa using h'

theorem count_lift (Z : ℕ) {μ : ℂ} (hμ : 3 * μ ^ (Z + 1) = ∑ i ∈ range (Z + 1), μ ^ i) :
    ∀ r, HasEig (count Z) r μ
  | 0 => (count_level0 Z μ).mpr hμ
  | r + 1 => hasEig_lift (count Z) r _ (count_ann Z r)
      (by
        simp only [eval_pow, eval_X]
        intro h
        rw [pow_eq_zero_iff (Nat.succ_ne_zero Z)] at h
        subst h
        rw [sum_range_succ'] at hμ
        simp at hμ) (count_lift Z hμ r)

theorem count_zero (Z r : ℕ) : HasEig (count Z) (r + 1) 0 := by
  refine ⟨kerVec r 0, kerVec_ne_zero r 0, ?_⟩
  rw [zero_smul]
  funext x
  rw [op_of_proj_eq_zero (count Z) r (proj_kerVec r 0)]
  obtain ⟨a, c⟩ := x
  simp only [count]
  split_ifs with h
  · simp only [Option.elim, Pi.zero_apply]
    rw [kerVec_apply_ne r (fun h' => by simpa using congrArg Fin.val h'), mul_zero]
  · rfl

/-- **Spectrum of the counting operator `A_Z` at every level `3^r`**: the eigenvalues are exactly
the roots of `3λ^{Z+1} = 1 + λ + ⋯ + λ^Z`, together with `0` once `r ≥ 1`. -/
theorem count_spectrum (Z r : ℕ) (μ : ℂ) :
    HasEig (count Z) r μ ↔ 3 * μ ^ (Z + 1) = ∑ i ∈ range (Z + 1), μ ^ i ∨ (μ = 0 ∧ 1 ≤ r) := by
  constructor
  · intro h
    rcases count_mem Z r h with h' | h'
    · exact Or.inl h'
    · right
      refine ⟨h', ?_⟩
      rcases r with _ | r
      · subst h'
        have := (count_level0 Z 0).mp h
        rw [sum_range_succ'] at this
        simp at this
      · omega
  · rintro (h | ⟨rfl, hr⟩)
    · exact count_lift Z h r
    · obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact count_zero Z r

/-- `Z = 1`: the nonzero eigenvalues are `(1 ± √13)/6`. -/
theorem count_one_spectrum (r : ℕ) (μ : ℂ) :
    HasEig (count 1) r μ ↔ μ = ((1 + √13) / 6 : ℝ) ∨ μ = ((1 - √13) / 6 : ℝ) ∨
      (μ = 0 ∧ 1 ≤ r) := by
  rw [count_spectrum, ← or_assoc]
  apply or_congr_left
  have hs : ((√13 : ℝ) : ℂ) ^ 2 = 13 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have key : 3 * μ ^ (1 + 1) - ∑ i ∈ range (1 + 1), μ ^ i =
      3 * ((μ - ((1 + √13) / 6 : ℝ)) * (μ - ((1 - √13) / 6 : ℝ))) := by
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one]
    push_cast
    linear_combination (1 / 12 : ℂ) * hs
  rw [← sub_eq_zero, key, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_num

/-- `Z = 2`: `3λ³ - λ² - λ - 1 = (λ - 1)(3λ² + 2λ + 1)`; the eigenvalue `1` is dominant and the
other two, `(-1 ± i√2)/3`, have modulus exactly `1/√3`. -/
theorem count_two_spectrum (r : ℕ) (μ : ℂ) :
    HasEig (count 2) r μ ↔ μ = 1 ∨ 3 * μ ^ 2 + 2 * μ + 1 = 0 ∨ (μ = 0 ∧ 1 ≤ r) := by
  rw [count_spectrum, ← or_assoc]
  apply or_congr_left
  have key : 3 * μ ^ (2 + 1) - ∑ i ∈ range (2 + 1), μ ^ i = (μ - 1) * (3 * μ ^ 2 + 2 * μ + 1) := by
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one]
    ring
  rw [← sub_eq_zero, key, mul_eq_zero, sub_eq_zero]

theorem count_two_other_norm {μ : ℂ} (h : 3 * μ ^ 2 + 2 * μ + 1 = 0) : ‖μ‖ ^ 2 = 1 / 3 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  by_cases hy : μ.im = 0
  · rw [hy] at hre; nlinarith [sq_nonneg (3 * μ.re + 1)]
  · have hx : 3 * μ.re + 1 = 0 := by
      apply mul_left_cancel₀ hy
      linear_combination him / 2
    have hx' : μ.re = -1 / 3 := by linarith
    rw [hx'] at hre ⊢
    nlinarith

/-! ### The forward no-`00` mod-3 chain -/

/-- After an odd step `n ↦ (3n+1)/2` the value is `≡ 2 (mod 3)`. -/
theorem odd_step_mod3 (n : ℕ) (hn : n % 2 = 1) : (3 * n + 1) / 2 % 3 = 2 := by omega

/-- In a no-`00` word an even step is preceded by an odd one, so it halves a value `≡ 2 (mod 3)`,
landing on `≡ 1 (mod 3)`; in particular `0 (mod 3)` is never visited after the first odd step. -/
theorem even_after_odd_mod3 (m : ℕ) (hm : m % 3 = 2) (he : m % 2 = 0) : m / 2 % 3 = 1 := by omega

open scoped goldenRatio in
/-- **Stationary law of the forward no-`00` chain** on its recurrent states `A = (2 mod 3, odd)`
and `B = (1 mod 3, even)` under the Parry probabilities `Pr(1|1) = φ⁻¹`, `Pr(0|1) = φ⁻²`,
`Pr(1|0) = 1`: the unique stationary distribution is `((5 + √5)/10, (5 - √5)/10)`. -/
theorem no00_mod3_stationary (x y : ℝ) :
    (x + y = 1 ∧ x = x * φ⁻¹ + y ∧ y = x * φ⁻¹ ^ 2) ↔
      (x = (5 + √5) / 10 ∧ y = (5 - √5) / 10) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv : φ⁻¹ = (√5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  rw [hinv]
  constructor
  · rintro ⟨h1, h2, -⟩
    have hy : y = 1 - x := by linarith
    subst hy
    have : x * (5 - √5) = (5 + √5) / 10 * (5 - √5) := by nlinarith
    have hne : (5 - √5) ≠ 0 := by
      have : √5 < 5 := by nlinarith [Real.sqrt_nonneg 5]
      linarith
    have hx := mul_right_cancel₀ hne this
    exact ⟨hx, by rw [hx]; ring⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, by linear_combination (-(1 : ℝ) / 20) * h5, ?_⟩
    linear_combination (-(√5 + 3) / 40) * h5

end CollatzConjecture.RestrictedMod3Operators
