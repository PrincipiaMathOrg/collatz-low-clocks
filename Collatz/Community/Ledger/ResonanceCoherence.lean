import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Resonance coherence for exceptional characters (part
`lean-c7854bcb5e5f`, triage classification `n-0b16f3c3b0`).

For a nonempty list of phases (in cycles) lying in a centred arc of
length `arc < 1/2`, the normalized characteristic energy
`E = |average exp(2πi x)|^2` satisfies `E ≥ cos^2 (π * arc)`.
In particular this applies to an exceptional character
`v = eps / 2^a` (`eps = ±1`) whenever every phase `v * n` in the list
lies in the arc.  Translating every phase by a common sibling shift
(in particular by `9841` cycles) multiplies the average by a unit
complex number, so the energy, and hence the dissipation
`E - cos^2 (π * arc)`, is unchanged.

Instantiating the phase list at the actual UF-mix/SG sibling data and
deriving any `(E)`/StepOnS consequence remain explicit external
inputs.  No callback is discharged.
-/

namespace ResonanceCoherence

noncomputable section

/-- Normalized characteristic average over a list of phases in cycles. -/
def avg (xs : List Real) : Complex :=
  ((xs.map fun x =>
    Complex.exp (((2 * Real.pi * x : Real) : Complex) * Complex.I)).sum)
    / (xs.length : Real)

/-- Characteristic energy `E = |average exp(2πi x)|^2`. -/
def energy (xs : List Real) : Real :=
  Complex.normSq (avg xs)

/-- Dissipation above the coherence floor `cos^2 (π * arc)`. -/
def dissipation (arc : Real) (xs : List Real) : Real :=
  energy xs - Real.cos (Real.pi * arc) ^ 2

/-- Exceptional character phases `v * n` with `v = eps / 2^a`. -/
def exceptionalPhases (eps : Real) (a : Nat) (ns : List Real) : List Real :=
  ns.map fun n => eps / 2 ^ a * n

theorem sum_re_map (xs : List Real) :
    (xs.map fun x =>
      Complex.exp (((2 * Real.pi * x : Real) : Complex)
        * Complex.I)).sum.re
      = (xs.map fun x => Real.cos (2 * Real.pi * x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re, ih,
      Complex.exp_ofReal_mul_I_re]

theorem mul_sum_map (c : Complex) (xs : List Real) :
    (xs.map (fun x => c *
      Complex.exp (((2 * Real.pi * x : Real) : Complex)
        * Complex.I))).sum
      = c * (xs.map fun x =>
          Complex.exp (((2 * Real.pi * x : Real) : Complex)
            * Complex.I)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem re_exp_phase (x : Real) :
    (Complex.exp (((2 * Real.pi * x : Real) : Complex) * Complex.I)).re
      = Real.cos (2 * Real.pi * x) := by
  rw [Complex.exp_ofReal_mul_I_re]

/-- Real part of the average is the average of the cosines. -/
theorem re_avg (xs : List Real) :
    (avg xs).re
      = (xs.map fun x => Real.cos (2 * Real.pi * x)).sum / xs.length := by
  unfold avg
  simp only [Complex.div_ofReal_re]
  congr 1
  exact sum_re_map xs

/-- Coherence floor: phases in a centred arc of length `arc < 1/2`
have energy at least `cos^2 (π * arc)`. -/
theorem energy_ge_cos_sq {xs : List Real} {arc : Real}
    (hne : xs ≠ []) (harc0 : 0 ≤ arc) (harc : arc < 1 / 2)
    (hmem : ∀ x ∈ xs, |x| ≤ arc / 2) :
    Real.cos (Real.pi * arc) ^ 2 ≤ energy xs := by
  have hlen : (0 : Real) < xs.length := by
    exact_mod_cast List.length_pos_of_ne_nil hne
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * arc) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have hpi := Real.pi_pos
      nlinarith
    · have hpi := Real.pi_pos
      nlinarith
  have hterm : ∀ x ∈ xs,
      Real.cos (Real.pi * arc) ≤ Real.cos (2 * Real.pi * x) := by
    intro x hx
    have hxabs := hmem x hx
    have h1 : |2 * Real.pi * x| ≤ Real.pi * arc := by
      have hpi := Real.pi_pos
      rw [abs_mul, abs_of_pos (by positivity : (0 : Real) < 2 * Real.pi)]
      nlinarith [abs_nonneg x]
    have h2 : Real.cos (2 * Real.pi * x) = Real.cos |2 * Real.pi * x| := by
      rw [← Real.cos_abs]
    rw [h2]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · have hpi := Real.pi_pos
      nlinarith
    · exact h1
  have hsum : xs.length * Real.cos (Real.pi * arc)
      ≤ (xs.map fun x => Real.cos (2 * Real.pi * x)).sum := by
    have h := List.sum_le_sum hterm
    simpa using h
  have hre : Real.cos (Real.pi * arc) ≤ (avg xs).re := by
    rw [re_avg, le_div_iff₀ hlen]
    calc Real.cos (Real.pi * arc) * xs.length
        = xs.length * Real.cos (Real.pi * arc) := by ring
      _ ≤ _ := hsum
  unfold energy
  rw [Complex.normSq_apply]
  have hsq : Real.cos (Real.pi * arc) ^ 2 ≤ (avg xs).re ^ 2 :=
    pow_le_pow_left₀ hcos_nonneg hre 2
  nlinarith [sq_nonneg (avg xs).im]

/-- Exceptional-character form: `v = eps / 2^a`, `eps = ±1`, phases in
an arc of length `< 1/2` give the same coherence floor. -/
theorem exceptional_energy_ge_cos_sq {eps arc : Real} {a : Nat}
    {ns : List Real} (hne : ns ≠ []) (harc0 : 0 ≤ arc)
    (harc : arc < 1 / 2)
    (hmem : ∀ n ∈ ns, |eps / 2 ^ a * n| ≤ arc / 2) :
    Real.cos (Real.pi * arc) ^ 2 ≤ energy (exceptionalPhases eps a ns) := by
  refine energy_ge_cos_sq (xs := exceptionalPhases eps a ns) ?_ harc0 harc ?_
  · simp [exceptionalPhases, hne]
  · intro x hx
    simp only [exceptionalPhases, List.mem_map] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    exact hmem n hn

/-- Sibling translation: shifting every phase by a common `t`
multiplies the average by the unit `exp(2πi t)`. -/
theorem avg_translate (xs : List Real) (t : Real) :
    avg (xs.map (· + t))
      = Complex.exp (((2 * Real.pi * t : Real) : Complex) * Complex.I)
        * avg xs := by
  unfold avg
  rw [List.length_map]
  rw [List.map_map]
  have hterm : ∀ x : Real,
      Complex.exp (((2 * Real.pi * (x + t) : Real) : Complex) * Complex.I)
        = Complex.exp (((2 * Real.pi * t : Real) : Complex) * Complex.I)
          * Complex.exp (((2 * Real.pi * x : Real) : Complex)
            * Complex.I) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmap : (xs.map ((fun x =>
        Complex.exp (((2 * Real.pi * x : Real) : Complex) * Complex.I))
        ∘ (· + t)))
      = xs.map (fun x =>
        Complex.exp (((2 * Real.pi * t : Real) : Complex) * Complex.I)
          * Complex.exp (((2 * Real.pi * x : Real) : Complex)
            * Complex.I)) :=
    List.map_congr_left (fun x _ => hterm x)
  rw [hmap, mul_sum_map]
  rw [mul_div_assoc]

/-- Energy is invariant under any common sibling translation. -/
theorem energy_translate (xs : List Real) (t : Real) :
    energy (xs.map (· + t)) = energy xs := by
  unfold energy
  rw [avg_translate, Complex.normSq_mul]
  have hunit :
      Complex.normSq
          (Complex.exp (((2 * Real.pi * t : Real) : Complex)
            * Complex.I)) = 1 := by
    simp [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  rw [hunit, one_mul]

/-- The `9841`-cycle sibling translation dissipation identity:
energy, hence dissipation above the coherence floor, is unchanged. -/
theorem dissipation_translate_9841 (arc : Real) (xs : List Real) :
    dissipation arc (xs.map (· + 9841)) = dissipation arc xs := by
  unfold dissipation
  rw [energy_translate]

/-- Dissipation is nonnegative on an arc of length `< 1/2`. -/
theorem dissipation_nonneg {xs : List Real} {arc : Real}
    (hne : xs ≠ []) (harc0 : 0 ≤ arc) (harc : arc < 1 / 2)
    (hmem : ∀ x ∈ xs, |x| ≤ arc / 2) :
    0 ≤ dissipation arc xs := by
  unfold dissipation
  have h := energy_ge_cos_sq hne harc0 harc hmem
  linarith

#print axioms energy_ge_cos_sq
#print axioms exceptional_energy_ge_cos_sq
#print axioms energy_translate
#print axioms dissipation_translate_9841
#print axioms dissipation_nonneg

end

end ResonanceCoherence
