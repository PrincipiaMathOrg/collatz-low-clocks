import Mathlib

/-!
# Abstract potential-drift impossibility + exponential growth
(delegate lean-4d71ae9e2784)

Source: thinking-c note n-98900e13db (no boundedly-equivalent
potential `Phi ~ U` with pointwise block drift, any state
dependence; exponential `v`-penalty necessary).

Abstract statements only, standalone: `X` is an arbitrary state
space, `U Phi : X -> Real`, and `T` is an abstract block operator
on functions `X -> Real`, assumed monotone and homogeneous
(`T (a * f) = a * T f` pointwise) -- the two properties of a
Markov kernel / conditional-expectation block operator used in
the paper proof (tower property). Census numbers and Sigma
realizability are NOT formalized; witness existence is an
explicit hypothesis, exactly as delegated.

Proved in full:
(1) Core iteration `iter_le`: pointwise drift `T Phi <= rho * Phi`
    (`0 <= rho`) iterates to `T^[k] Phi <= rho^k * Phi` pointwise.
(2) `c_le_pow_mul`: if additionally `c * U <= Phi <= C * U`
    pointwise and a witness sequence `S k` satisfies
    `U (S k) > 0`, `T^[k] U (S k) = U (S k)` (equal-step
    martingale property, hypothesis) and
    `c * U (S k) <= T^[k] Phi (S k)`, then `c <= rho^k * C`
    for every `k`.
(3) `bounded_potential_impossible`: with `0 < c <= C` and
    `0 <= rho < 1`, (2) is contradictory for large `k`; no such
    boundedly-equivalent drifting potential exists on any state
    space carrying the witness sequence.
(4) Growth: dropping the upper bound `Phi <= C * U`, keeping
    `Phi >= c * U` (only the witness lower bound
    `c * U (S k) <= T^[k] Phi (S k)` is used) and drift, gives
    `c * U (S k) <= rho^k * Phi (S k)` (`growth_mul`), hence for
    `0 < rho`, `c * (rho^k)^-1 <= Phi (S k) / U (S k)`
    (`growth_ratio`): the potential ratio must grow at least
    exponentially, like `rho^-k`, along the witness family.

Not claimed: Sigma/census realizability of witnesses, Lambda or
Lambda+ drift, iterability, `L_I` tail, S cover / StepOnS,
pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.PotentialDriftImpossibility

variable {X : Type*} {T : (X → ℝ) → (X → ℝ)} {U Phi : X → ℝ}
  {rho c C : ℝ}

/-- (1) Core iteration: pointwise drift `T Phi <= rho * Phi`
iterates to `T^[k] Phi <= rho^k * Phi` pointwise, using only
monotonicity and homogeneity of the block operator `T`. -/
theorem iter_le (hmono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) →
      ∀ x, T f x ≤ T g x)
    (hsmul : ∀ (a : ℝ) (f : X → ℝ),
      T (fun x => a * f x) = fun x => a * T f x)
    (hrho : 0 ≤ rho) (hdrift : ∀ x, T Phi x ≤ rho * Phi x)
    (k : ℕ) (x : X) :
    T^[k] Phi x ≤ rho ^ k * Phi x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hpow : (0 : ℝ) ≤ rho ^ k := pow_nonneg hrho k
    calc T^[k + 1] Phi x = T (T^[k] Phi) x := by
          rw [Function.iterate_succ_apply']
      _ ≤ T (fun y => rho ^ k * Phi y) x :=
          hmono _ _ (fun y => ih y) x
      _ = rho ^ k * T Phi x := by rw [hsmul]
      _ ≤ rho ^ k * (rho * Phi x) :=
          mul_le_mul_of_nonneg_left (hdrift x) hpow
      _ = rho ^ (k + 1) * Phi x := by ring

/-- (2) The witness inequality `c <= rho^k * C` for every `k`:
bounded equivalence `c * U <= Phi <= C * U`, drift, and a witness
sequence with the equal-step martingale property
`T^[k] U (S k) = U (S k) > 0` and
`c * U (S k) <= T^[k] Phi (S k)` (explicit hypotheses). -/
theorem c_le_pow_mul (hmono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) →
      ∀ x, T f x ≤ T g x)
    (hsmul : ∀ (a : ℝ) (f : X → ℝ),
      T (fun x => a * f x) = fun x => a * T f x)
    (hrho : 0 ≤ rho) (hdrift : ∀ x, T Phi x ≤ rho * Phi x)
    (hPhiU : ∀ x, Phi x ≤ C * U x)
    (S : ℕ → X) (hUpos : ∀ k, 0 < U (S k))
    (_hUmart : ∀ k, T^[k] U (S k) = U (S k))
    (hwit : ∀ k, c * U (S k) ≤ T^[k] Phi (S k)) (k : ℕ) :
    c ≤ rho ^ k * C := by
  have hpow : (0 : ℝ) ≤ rho ^ k := pow_nonneg hrho k
  have h1 : c * U (S k) ≤ rho ^ k * Phi (S k) :=
    le_trans (hwit k) (iter_le hmono hsmul hrho hdrift k (S k))
  have h2 : rho ^ k * Phi (S k) ≤ rho ^ k * (C * U (S k)) :=
    mul_le_mul_of_nonneg_left (hPhiU (S k)) hpow
  have h3 : c * U (S k) ≤ (rho ^ k * C) * U (S k) := by
    have := le_trans h1 h2
    calc c * U (S k) ≤ rho ^ k * (C * U (S k)) := this
      _ = (rho ^ k * C) * U (S k) := by ring
  exact le_of_mul_le_mul_right h3 (hUpos k)

/-- (3) Impossibility: with `0 < c <= C` and `0 <= rho < 1`, no
boundedly-equivalent potential `c * U <= Phi <= C * U` with
pointwise drift `T Phi <= rho * Phi` exists on a state space
carrying a witness sequence as in (2) -- `c <= rho^k * C` for all
`k` contradicts `rho^k -> 0`. -/
theorem bounded_potential_impossible
    (hmono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) →
      ∀ x, T f x ≤ T g x)
    (hsmul : ∀ (a : ℝ) (f : X → ℝ),
      T (fun x => a * f x) = fun x => a * T f x)
    (hc : 0 < c) (hcC : c ≤ C)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (_hUPhi : ∀ x, c * U x ≤ Phi x) (hPhiU : ∀ x, Phi x ≤ C * U x)
    (hdrift : ∀ x, T Phi x ≤ rho * Phi x)
    (S : ℕ → X) (hUpos : ∀ k, 0 < U (S k))
    (_hUmart : ∀ k, T^[k] U (S k) = U (S k))
    (hwit : ∀ k, c * U (S k) ≤ T^[k] Phi (S k)) :
    False := by
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hex : ∃ k : ℕ, rho ^ k < c / C :=
    exists_pow_lt_of_lt_one (div_pos hc hC) hrho1
  obtain ⟨k, hk⟩ := hex
  have hle : c ≤ rho ^ k * C :=
    c_le_pow_mul hmono hsmul hrho0 hdrift hPhiU S hUpos _hUmart hwit k
  have hlt : rho ^ k * C < c := by
    have := mul_lt_mul_of_pos_right hk hC
    rwa [div_mul_cancel₀ c (ne_of_gt hC)] at this
  exact absurd hle (not_le_of_gt hlt)

/-- (4a) Growth, multiplied form: dropping the upper bound, drift
plus the witness lower bound alone force
`c * U (S k) <= rho^k * Phi (S k)` for every `k`. -/
theorem growth_mul (hmono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) →
      ∀ x, T f x ≤ T g x)
    (hsmul : ∀ (a : ℝ) (f : X → ℝ),
      T (fun x => a * f x) = fun x => a * T f x)
    (hrho : 0 ≤ rho) (hdrift : ∀ x, T Phi x ≤ rho * Phi x)
    (S : ℕ → X) (hwit : ∀ k, c * U (S k) ≤ T^[k] Phi (S k))
    (k : ℕ) :
    c * U (S k) ≤ rho ^ k * Phi (S k) :=
  le_trans (hwit k) (iter_le hmono hsmul hrho hdrift k (S k))

/-- (4b) Growth, ratio form: for `0 < rho`, the potential ratio
along the witness family grows at least exponentially:
`c * (rho^k)^-1 <= Phi (S k) / U (S k)`, i.e. `Phi / U >= c * rho^-k`.
Only `Phi >= c * U` (via the witness lower bound) and drift are
used; no upper bound on `Phi`. -/
theorem growth_ratio (hmono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) →
      ∀ x, T f x ≤ T g x)
    (hsmul : ∀ (a : ℝ) (f : X → ℝ),
      T (fun x => a * f x) = fun x => a * T f x)
    (hrho : 0 < rho) (hdrift : ∀ x, T Phi x ≤ rho * Phi x)
    (S : ℕ → X) (hUpos : ∀ k, 0 < U (S k))
    (hwit : ∀ k, c * U (S k) ≤ T^[k] Phi (S k)) (k : ℕ) :
    c * (rho ^ k)⁻¹ ≤ Phi (S k) / U (S k) := by
  have h := growth_mul hmono hsmul (le_of_lt hrho) hdrift S hwit k
  have hpow : (0 : ℝ) < rho ^ k := pow_pos hrho k
  rw [le_div_iff₀ (hUpos k)]
  have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hpow))
  have h3 : (rho ^ k)⁻¹ * (rho ^ k * Phi (S k)) = Phi (S k) := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow), one_mul]
  rw [h3] at h2
  calc c * (rho ^ k)⁻¹ * U (S k) = (rho ^ k)⁻¹ * (c * U (S k)) := by ring
    _ ≤ Phi (S k) := h2

#print axioms iter_le
#print axioms c_le_pow_mul
#print axioms bounded_potential_impossible
#print axioms growth_mul
#print axioms growth_ratio

end CollatzConjecture.PotentialDriftImpossibility
