import Mathlib

/- Q(B) 4-phase optimality, STAGE 1: affine block maps
(lean-a1ad7c370e95 sharp c, thinking-e; generic-c stage, supersedes b19d).
Abstract exact arithmetic only. A step v |-> (3^q * v + c_t)/2 with
(q, c_t) = (0,-2) for A=B0, (0,c) for C=G0, (1,c) for D=G1,
(1,-2) for E=B1 is the affine map v |-> P*v + (1-P)*f with
(P,f) = (1/2,-2), (1/2,c), (3/2,-c), (3/2,2) respectively.
Iterating such a map n times gives v |-> P^n*v + (1-P^n)*f, and
affine maps of this shape compose. This is stage 1 only: the
sequence consolidation, local-opt permutation comparisons, the
4-phase optimality statement itself, and any Q(B)/ChartAsk or
Collatz conclusion are NOT established here. -/

namespace SharpFourPhaseBlockMaps

/-- Affine map x |-> P*x + (1-P)*f (fixed point f when P ≠ 1). -/
def aff (P f x : ℝ) : ℝ := P * x + (1 - P) * f

/-- Iterating an affine map: n-fold iterate is
x |-> P^n*x + (1-P^n)*f. -/
theorem aff_iterate (P f x : ℝ) (n : ℕ) :
    (fun y => aff P f y)^[n] x = aff (P ^ n) f x := by
  induction n with
  | zero => simp [aff]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold aff
    rw [pow_succ]
    ring

/-- Composition of affine maps of this shape. -/
theorem aff_comp (P₁ f₁ P₂ f₂ x : ℝ) :
    aff P₂ f₂ (aff P₁ f₁ x)
      = (P₂ * P₁) * x + (P₂ * (1 - P₁) * f₁ + (1 - P₂) * f₂) := by
  unfold aff
  ring

/-- Block parameters: A = B0 step v |-> (v - 2)/2. -/
theorem step_A (v : ℝ) : (v - 2) / 2 = aff (1 / 2) (-2) v := by
  unfold aff
  ring

/-- Block parameters: C = G0 step v |-> (v + c)/2. -/
theorem step_C (c v : ℝ) : (v + c) / 2 = aff (1 / 2) c v := by
  unfold aff
  ring

/-- Block parameters: D = G1 step v |-> (3*v + c)/2. -/
theorem step_D (c v : ℝ) : (3 * v + c) / 2 = aff (3 / 2) (-c) v := by
  unfold aff
  ring

/-- Block parameters: E = B1 step v |-> (3*v - 2)/2. -/
theorem step_E (v : ℝ) : (3 * v - 2) / 2 = aff (3 / 2) 2 v := by
  unfold aff
  ring

/-- A block of a A-steps: v |-> (1/2)^a * v + (1 - (1/2)^a)*(-2). -/
theorem block_A (v : ℝ) (a : ℕ) :
    (fun y => (y - 2) / 2)^[a] v = aff ((1 / 2 : ℝ) ^ a) (-2) v := by
  have h : (fun y => (y - 2) / 2) = (fun y => aff (1 / 2) (-2) y) := by
    funext y
    exact step_A y
  rw [h]
  exact aff_iterate (1 / 2) (-2) v a

/-- A block of g C-steps. -/
theorem block_C (c v : ℝ) (g : ℕ) :
    (fun y => (y + c) / 2)^[g] v = aff ((1 / 2 : ℝ) ^ g) c v := by
  have h : (fun y => (y + c) / 2) = (fun y => aff (1 / 2) c y) := by
    funext y
    exact step_C c y
  rw [h]
  exact aff_iterate (1 / 2) c v g

/-- A block of d D-steps. -/
theorem block_D (c v : ℝ) (d : ℕ) :
    (fun y => (3 * y + c) / 2)^[d] v = aff ((3 / 2 : ℝ) ^ d) (-c) v := by
  have h : (fun y => (3 * y + c) / 2) = (fun y => aff (3 / 2) (-c) y) := by
    funext y
    exact step_D c y
  rw [h]
  exact aff_iterate (3 / 2) (-c) v d

/-- A block of e E-steps. -/
theorem block_E (v : ℝ) (e : ℕ) :
    (fun y => (3 * y - 2) / 2)^[e] v = aff ((3 / 2 : ℝ) ^ e) 2 v := by
  have h : (fun y => (3 * y - 2) / 2) = (fun y => aff (3 / 2) 2 y) := by
    funext y
    exact step_E y
  rw [h]
  exact aff_iterate (3 / 2) 2 v e

/-- The 4-phase ACDE value from v0 = 0, in closed affine form:
apply A^a' then C^g' then D^d' then E^s to 0. -/
theorem four_phase_value (c : ℝ) (a' g' d' s : ℕ) :
    aff ((3 / 2 : ℝ) ^ s) 2
        (aff ((3 / 2 : ℝ) ^ d') (-c)
          (aff ((1 / 2 : ℝ) ^ g') c
            (aff ((1 / 2 : ℝ) ^ a') (-2) 0)))
      = (3 / 2 : ℝ) ^ s
          * ((3 / 2 : ℝ) ^ d'
            * ((1 / 2 : ℝ) ^ g' * ((1 - (1 / 2 : ℝ) ^ a') * (-2))
              + (1 - (1 / 2 : ℝ) ^ g') * c)
            + (1 - (3 / 2 : ℝ) ^ d') * (-c))
        + (1 - (3 / 2 : ℝ) ^ s) * 2 := by
  unfold aff
  ring

end SharpFourPhaseBlockMaps
