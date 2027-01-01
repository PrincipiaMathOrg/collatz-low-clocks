import Mathlib
import Collatz.Community.Ledger.ParityBinomialReduction

/-!
# Dilation identity for the energy of the parity correlation (corrected)

With `corr`/`signF` from `ParityBinomialReduction`
(`corr k a z = 2^(-(k+1)) * ∑ x < 2^(k+1), signF k x * signF k (a*x+z)`),
for odd `a` the two-branch recursion at level `m+1` is

* `corr (m+1) a (2*z) = (corr m a z + corr m a (3*z + (1-a)/2)) / 2`,
* `corr (m+1) a (2*w+1) = (corr m (3*a) (3*w+2) + corr m α (w + (1-α)/2)) / 2`

where `α` satisfies `3*α ≡ a (mod 2^(m+2))`.

CORRECTION to the delegated statement: `α = a * 3⁻¹` must be taken modulo
`2^(k+1)` (here `2^(m+2)`), not modulo `2^k`.  The delegated mod-`2^k`
form is false: at `k=1, a=1, w=0` (so `α = 1` mod `2`) the left side is
`0` and the delegated right side is `1` (kernel counterexample below).
The lift of `α` modulo `2^(k+1)` matters through the shift `(1-α)/2`,
even though `corr (k-1) α ·` only sees `α` modulo `2^k`.

Consequence (energy identity): with
`energy k a = 2^(-(k+1)) * ∑ z < 2^(k+1), corr k a z ^ 2`,
`energy (m+1) a = (2 * energy m a + energy m (3*a) + energy m α) / 8
  + (crossX m a + crossY m a α) / 4`,
where `crossX`/`crossY` are the explicit cross terms below.
-/

namespace ParityEnergyDilation

open ParityBinomialReduction

/-- Energy `E_k(a) = 2^(-(k+1)) * ∑ z < 2^(k+1), corr k a z ^ 2`. -/
def energy (k : ℕ) (a : ℤ) : ℚ :=
  (2 ^ (k + 1) : ℚ)⁻¹ *
    ∑ z ∈ Finset.range (2 ^ (k + 1)), corr k a (z : ℤ) ^ 2

/-- Cross term `X(a)` at level `m+1` (delegated `2^(-k) ∑_z …`, `k = m+1`). -/
def crossX (m : ℕ) (a : ℤ) : ℚ :=
  (2 ^ (m + 1) : ℚ)⁻¹ *
    ∑ z ∈ Finset.range (2 ^ (m + 1)),
      corr m a (z : ℤ) * corr m a (3 * (z : ℤ) + (1 - a) / 2)

/-- Cross term `Y(a)` at level `m+1`, with `α` a lift of `a/3` mod `2^(m+2)`. -/
def crossY (m : ℕ) (a α : ℤ) : ℚ :=
  (2 ^ (m + 1) : ℚ)⁻¹ *
    ∑ w ∈ Finset.range (2 ^ (m + 1)),
      corr m (3 * a) (3 * (w : ℤ) + 2) * corr m α ((w : ℤ) + (1 - α) / 2)

theorem signF_succ (m : ℕ) (x : ℤ) :
    signF (m + 1) x = signF m (step x) := by
  simp only [signF, Function.iterate_succ_apply]
  rfl

theorem step_two_mul (t : ℤ) : step (2 * t) = t := by
  unfold step
  rw [if_pos (even_two_mul t)]
  omega

theorem step_two_mul_add_one (t : ℤ) : step (2 * t + 1) = 3 * t + 2 := by
  unfold step
  rw [if_neg (Int.not_even_iff_odd.mpr ⟨t, rfl⟩)]
  omega

/-- Split `corr (m+1) a z` over even/odd `x = 2*t`, `x = 2*t+1`. -/
theorem corr_succ_split (m : ℕ) (a z : ℤ) :
    corr (m + 1) a z
      = (2 ^ (m + 2) : ℚ)⁻¹ *
        ((∑ t ∈ Finset.range (2 ^ (m + 1)),
            signF m (step (2 * (t : ℤ))) *
              signF m (step (a * (2 * (t : ℤ)) + z)))
          + ∑ t ∈ Finset.range (2 ^ (m + 1)),
            signF m (step (2 * (t : ℤ) + 1)) *
              signF m (step (a * (2 * (t : ℤ) + 1) + z))) := by
  have hN : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
  unfold corr
  rw [hN, sum_range_mul_decomp (by norm_num : 0 < 2)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.sum_range_zero, zero_add]
  have h0 : (∑ t ∈ Finset.range (2 ^ (m + 1)),
        signF (m + 1) ((2 * t : ℕ) : ℤ) *
          signF (m + 1) (a * ((2 * t : ℕ) : ℤ) + z))
      = ∑ t ∈ Finset.range (2 ^ (m + 1)),
          signF m (step (2 * (t : ℤ))) * signF m (step (a * (2 * (t : ℤ)) + z)) := by
    apply Finset.sum_congr rfl
    intro t _
    have hcast : ((2 * t : ℕ) : ℤ) = 2 * (t : ℤ) := by push_cast; ring
    rw [hcast, signF_succ, signF_succ]
  have h1 : (∑ t ∈ Finset.range (2 ^ (m + 1)),
        signF (m + 1) ((1 + 2 * t : ℕ) : ℤ) *
          signF (m + 1) (a * ((1 + 2 * t : ℕ) : ℤ) + z))
      = ∑ t ∈ Finset.range (2 ^ (m + 1)),
          signF m (step (2 * (t : ℤ) + 1)) *
            signF m (step (a * (2 * (t : ℤ) + 1) + z)) := by
    apply Finset.sum_congr rfl
    intro t _
    have hcast : ((1 + 2 * t : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by push_cast; ring
    rw [hcast, signF_succ, signF_succ]
  rw [h0, h1]

/-- Reindex a `2^(m+1)`-periodic function of `corr m` along an affine map
with slope coprime to the period. -/
theorem sum_range_affine_corr {m : ℕ} {D C : ℤ} (hD : IsCoprime D (2 ^ (m + 1) : ℤ))
    {G : ℤ → ℚ} (hG : ∀ x t : ℤ, G (x + 2 ^ (m + 1) * t) = G x) :
    ∑ t ∈ Finset.range (2 ^ (m + 1)), G (C + D * (t : ℤ))
      = ∑ u ∈ Finset.range (2 ^ (m + 1)), G (u : ℤ) := by
  have h := sum_range_affine_periodic (P := 2 ^ (m + 1)) (by positivity)
    (D := D) (C := C) (G := G) (by exact_mod_cast hD) (by
      intro x t
      have hcast : ((2 ^ (m + 1) : ℕ) : ℤ) = 2 ^ (m + 1) := by push_cast; ring
      rw [hcast]
      exact hG x t)
  exact h

theorem corr_periodic_G (m : ℕ) (a z : ℤ) :
    ∀ x t : ℤ, (fun y => signF m y * signF m (a * y + z)) (x + 2 ^ (m + 1) * t)
      = (fun y => signF m y * signF m (a * y + z)) x := by
  intro x t
  simp only
  have h2 : a * (x + 2 ^ (m + 1) * t) + z = (a * x + z) + 2 ^ (m + 1) * (a * t) := by
    ring
  rw [h2, signF_add_period_mul, signF_add_period_mul]

/-- Even branch, `a = 2*b+1` form. -/
theorem corr_succ_even_aux (m : ℕ) (b z : ℤ) :
    corr (m + 1) (2 * b + 1) (2 * z)
      = (corr m (2 * b + 1) z + corr m (2 * b + 1) (3 * z - b)) / 2 := by
  rw [corr_succ_split]
  have heven : ∀ t : ℕ,
      signF m (step (2 * (t : ℤ))) *
          signF m (step ((2 * b + 1) * (2 * (t : ℤ)) + 2 * z))
        = signF m (t : ℤ) * signF m ((2 * b + 1) * (t : ℤ) + z) := by
    intro t
    have harg : (2 * b + 1) * (2 * (t : ℤ)) + 2 * z
        = 2 * ((2 * b + 1) * (t : ℤ) + z) := by ring
    rw [step_two_mul, harg, step_two_mul]
  have hodd : ∀ t : ℕ,
      signF m (step (2 * (t : ℤ) + 1)) *
          signF m (step ((2 * b + 1) * (2 * (t : ℤ) + 1) + 2 * z))
        = (fun y => signF m y * signF m ((2 * b + 1) * y + (3 * z - b)))
            (2 + 3 * (t : ℤ)) := by
    intro t
    have harg : (2 * b + 1) * (2 * (t : ℤ) + 1) + 2 * z
        = 2 * ((2 * b + 1) * (t : ℤ) + b + z) + 1 := by ring
    simp only
    rw [step_two_mul_add_one, harg, step_two_mul_add_one]
    have harg2 : 3 * ((2 * b + 1) * (t : ℤ) + b + z) + 2
        = (2 * b + 1) * (2 + 3 * (t : ℤ)) + (3 * z - b) := by ring
    rw [harg2]
    congr 1
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun t _ => heven t),
    Finset.sum_congr rfl (fun t _ => hodd t),
    sum_range_affine_corr (m := m) (D := 3) (C := 2)
      (G := fun y => signF m y * signF m ((2 * b + 1) * y + (3 * z - b)))
      ((by norm_num : IsCoprime (3 : ℤ) 2).pow_right)
      (corr_periodic_G m (2 * b + 1) (3 * z - b))]
  unfold corr
  field_simp
  ring

/-- Odd branch, `a = 2*b+1`, `α = 2*c+1`, `3*α - a = 2^(m+2) * u` form. -/
theorem corr_succ_odd_aux (m : ℕ) (b c w u : ℤ)
    (hu : 3 * (2 * c + 1) - (2 * b + 1) = 2 ^ (m + 2) * u) :
    corr (m + 1) (2 * b + 1) (2 * w + 1)
      = (corr m (3 * (2 * b + 1)) (3 * w + 2)
          + corr m (2 * c + 1) (w - c)) / 2 := by
  rw [corr_succ_split]
  have heven : ∀ t : ℕ,
      signF m (step (2 * (t : ℤ))) *
          signF m (step ((2 * b + 1) * (2 * (t : ℤ)) + (2 * w + 1)))
        = signF m (t : ℤ) *
            signF m (3 * (2 * b + 1) * (t : ℤ) + (3 * w + 2)) := by
    intro t
    have harg : (2 * b + 1) * (2 * (t : ℤ)) + (2 * w + 1)
        = 2 * ((2 * b + 1) * (t : ℤ) + w) + 1 := by ring
    rw [step_two_mul, harg, step_two_mul_add_one]
    have harg2 : 3 * ((2 * b + 1) * (t : ℤ) + w) + 2
        = 3 * (2 * b + 1) * (t : ℤ) + (3 * w + 2) := by ring
    rw [harg2]
  have hodd : ∀ t : ℕ,
      signF m (step (2 * (t : ℤ) + 1)) *
          signF m (step ((2 * b + 1) * (2 * (t : ℤ) + 1) + (2 * w + 1)))
        = (fun y => signF m y * signF m ((2 * c + 1) * y + (w - c)))
            (2 + 3 * (t : ℤ)) := by
    intro t
    have harg : (2 * b + 1) * (2 * (t : ℤ) + 1) + (2 * w + 1)
        = 2 * ((2 * b + 1) * (t : ℤ) + b + w + 1) := by ring
    simp only
    rw [step_two_mul_add_one, harg, step_two_mul]
    -- arguments differ by a multiple of the period `2^(m+1)`
    have hdiff : (2 * c + 1) * (2 + 3 * (t : ℤ)) + (w - c)
        = ((2 * b + 1) * (t : ℤ) + b + w + 1)
          + 2 ^ (m + 1) * (2 * u * (t : ℤ) + u) := by
      have h2 : 3 * c - b + 1 = 2 ^ (m + 1) * u := by
        have hu2 : 3 * (2 * c + 1) - (2 * b + 1) = 2 * (2 ^ (m + 1) * u) := by
          rw [hu]; ring
        omega
      linear_combination (t : ℤ) * hu + h2
    rw [hdiff, signF_add_period_mul]
    congr 1
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun t _ => heven t),
    Finset.sum_congr rfl (fun t _ => hodd t),
    sum_range_affine_corr (m := m) (D := 3) (C := 2)
      (G := fun y => signF m y * signF m ((2 * c + 1) * y + (w - c)))
      ((by norm_num : IsCoprime (3 : ℤ) 2).pow_right)
      (corr_periodic_G m (2 * c + 1) (w - c))]
  unfold corr
  field_simp
  ring

/-- Even branch for odd `a`. -/
theorem corr_succ_even (m : ℕ) {a : ℤ} (ha : Odd a) (z : ℤ) :
    corr (m + 1) a (2 * z)
      = (corr m a z + corr m a (3 * z + (1 - a) / 2)) / 2 := by
  obtain ⟨b, hb⟩ := ha
  have ha' : a = 2 * b + 1 := by omega
  subst ha'
  rw [corr_succ_even_aux]
  congr 2
  congr 1
  omega

/-- Odd branch for odd `a`, with `α` a lift of `a/3` modulo `2^(m+2)`
(corrected modulus; see module docstring). -/
theorem corr_succ_odd (m : ℕ) {a α : ℤ} (ha : Odd a) (hα : Odd α)
    (hu : ∃ u : ℤ, 3 * α - a = 2 ^ (m + 2) * u) (w : ℤ) :
    corr (m + 1) a (2 * w + 1)
      = (corr m (3 * a) (3 * w + 2) + corr m α (w + (1 - α) / 2)) / 2 := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨c, hc⟩ := hα
  obtain ⟨u, hu⟩ := hu
  have ha' : a = 2 * b + 1 := by omega
  have hα' : α = 2 * c + 1 := by omega
  subst ha'
  subst hα'
  rw [corr_succ_odd_aux m b c w u hu]
  congr 2
  congr 1
  omega

/-- The delegated mod-`2^k` form is false: `k=1, a=1, w=0`, `α = 1` mod `2`. -/
theorem delegated_mod_form_counterexample :
    corr 1 1 1 = 0 ∧ (corr 0 3 2 + corr 0 1 0) / 2 = 1 := by
  decide +kernel

/-- Sum of squares of `corr m a` along an affine map with unit slope. -/
theorem sum_corr_sq_affine {m : ℕ} {a D C : ℤ}
    (hD : IsCoprime D (2 ^ (m + 1) : ℤ)) :
    ∑ t ∈ Finset.range (2 ^ (m + 1)), corr m a (C + D * (t : ℤ)) ^ 2
      = ∑ u ∈ Finset.range (2 ^ (m + 1)), corr m a (u : ℤ) ^ 2 := by
  exact sum_range_affine_corr hD (G := fun y => corr m a y ^ 2) (by
    intro x t
    show corr m a (x + 2 ^ (m + 1) * t) ^ 2 = corr m a x ^ 2
    rw [corr_add_period_mul_z])

theorem sum_sq_half_add {ι : Type*} (s : Finset ι) (A B : ι → ℚ) :
    ∑ i ∈ s, ((A i + B i) / 2) ^ 2
      = ((∑ i ∈ s, A i ^ 2) + (∑ i ∈ s, B i ^ 2)
          + 2 * ∑ i ∈ s, A i * B i) / 4 := by
  rw [Finset.sum_congr rfl (fun i _ => by ring :
    ∀ i ∈ s, ((A i + B i) / 2) ^ 2 = (A i ^ 2 + B i ^ 2 + 2 * (A i * B i)) / 4),
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- Energy (dilation) identity at level `m+1`, corrected modulus for `α`. -/
theorem energy_succ (m : ℕ) {a α : ℤ} (ha : Odd a) (hα : Odd α)
    (hu : ∃ u : ℤ, 3 * α - a = 2 ^ (m + 2) * u) :
    energy (m + 1) a
      = (2 * energy m a + energy m (3 * a) + energy m α) / 8
        + (crossX m a + crossY m a α) / 4 := by
  have hN : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
  have hsplit : ∑ z ∈ Finset.range (2 ^ (m + 1 + 1)), corr (m + 1) a (z : ℤ) ^ 2
      = (∑ z ∈ Finset.range (2 ^ (m + 1)), corr (m + 1) a (2 * (z : ℤ)) ^ 2)
        + ∑ w ∈ Finset.range (2 ^ (m + 1)), corr (m + 1) a (2 * (w : ℤ) + 1) ^ 2 := by
    rw [hN, sum_range_mul_decomp (by norm_num : 0 < 2)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, zero_add]
    have h0 : (∑ t ∈ Finset.range (2 ^ (m + 1)),
          corr (m + 1) a ((2 * t : ℕ) : ℤ) ^ 2)
        = ∑ t ∈ Finset.range (2 ^ (m + 1)), corr (m + 1) a (2 * (t : ℤ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _
      have hcast : ((2 * t : ℕ) : ℤ) = 2 * (t : ℤ) := by push_cast; ring
      rw [hcast]
    have h1 : (∑ t ∈ Finset.range (2 ^ (m + 1)),
          corr (m + 1) a ((1 + 2 * t : ℕ) : ℤ) ^ 2)
        = ∑ t ∈ Finset.range (2 ^ (m + 1)),
            corr (m + 1) a (2 * (t : ℤ) + 1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _
      have hcast : ((1 + 2 * t : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by push_cast; ring
      rw [hcast]
    rw [h0, h1]
  have hcop3 : IsCoprime (3 : ℤ) (2 ^ (m + 1) : ℤ) :=
    (by norm_num : IsCoprime (3 : ℤ) 2).pow_right
  have heven : ∑ z ∈ Finset.range (2 ^ (m + 1)), corr (m + 1) a (2 * (z : ℤ)) ^ 2
      = (2 * (∑ z ∈ Finset.range (2 ^ (m + 1)), corr m a (z : ℤ) ^ 2)
          + 2 * ∑ z ∈ Finset.range (2 ^ (m + 1)),
              corr m a (z : ℤ) * corr m a (3 * (z : ℤ) + (1 - a) / 2)) / 4 := by
    have hB : ∑ z ∈ Finset.range (2 ^ (m + 1)),
          corr m a (3 * (z : ℤ) + (1 - a) / 2) ^ 2
        = ∑ z ∈ Finset.range (2 ^ (m + 1)), corr m a (z : ℤ) ^ 2 := by
      have h := sum_corr_sq_affine (m := m) (a := a) (D := 3) (C := (1 - a) / 2) hcop3
      rw [← h]
      apply Finset.sum_congr rfl
      intro z _
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun z _ => by rw [corr_succ_even m ha (z : ℤ)]),
      sum_sq_half_add, hB]
    ring
  have hodd : ∑ w ∈ Finset.range (2 ^ (m + 1)), corr (m + 1) a (2 * (w : ℤ) + 1) ^ 2
      = ((∑ w ∈ Finset.range (2 ^ (m + 1)), corr m (3 * a) (w : ℤ) ^ 2)
          + (∑ w ∈ Finset.range (2 ^ (m + 1)), corr m α (w : ℤ) ^ 2)
          + 2 * ∑ w ∈ Finset.range (2 ^ (m + 1)),
              corr m (3 * a) (3 * (w : ℤ) + 2)
                * corr m α ((w : ℤ) + (1 - α) / 2)) / 4 := by
    have hA : ∑ w ∈ Finset.range (2 ^ (m + 1)),
          corr m (3 * a) (3 * (w : ℤ) + 2) ^ 2
        = ∑ w ∈ Finset.range (2 ^ (m + 1)), corr m (3 * a) (w : ℤ) ^ 2 := by
      have h := sum_corr_sq_affine (m := m) (a := 3 * a) (D := 3) (C := 2) hcop3
      rw [← h]
      apply Finset.sum_congr rfl
      intro w _
      congr 2
      ring
    have hB : ∑ w ∈ Finset.range (2 ^ (m + 1)),
          corr m α ((w : ℤ) + (1 - α) / 2) ^ 2
        = ∑ w ∈ Finset.range (2 ^ (m + 1)), corr m α (w : ℤ) ^ 2 := by
      have h := sum_corr_sq_affine (m := m) (a := α) (D := 1) (C := (1 - α) / 2)
        (⟨1, 0, by ring⟩ : IsCoprime (1 : ℤ) (2 ^ (m + 1) : ℤ))
      rw [← h]
      apply Finset.sum_congr rfl
      intro w _
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun w _ => by rw [corr_succ_odd m ha hα hu (w : ℤ)]),
      sum_sq_half_add, hA, hB]
  unfold energy crossX crossY
  rw [hsplit, heven, hodd]
  have hne : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
  field_simp
  ring

end ParityEnergyDilation
