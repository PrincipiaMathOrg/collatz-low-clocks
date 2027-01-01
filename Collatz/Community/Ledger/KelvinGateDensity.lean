import Mathlib

/-!
# One-gate licence density bound and Kelvin gate tail (abstract core)

Part `lean-b76db1fc6b18`, from note `n-497f60596b`.

Abstract core formalized here:

1. Congruence solution count: for `A > 0`, the number of residues
   `t < A` with `A ∣ B * t` equals `Nat.gcd B A`.  Hence a solvable
   licence congruence `B * h ≡ c (mod A)` has exactly `Nat.gcd B A`
   solution classes mod `A`, of density `Nat.gcd B A / A`; under the
   explicit hypothesis `Nat.gcd B A * 3 ^ k ≤ A` the density is
   `≤ 3 ^ (-k)`.  (In the note, `B = 2 ^ (m+a+5) * 3 ^ 4` and
   `v3(A) = m + o + q + 2`, giving `k = m + o + q - 2` once the
   remaining factors of `A` are accounted for; that accounting is an
   explicit hypothesis here, not proved.)
2. Price ratio identity from `β = 9 * S * 3 ^ o / 2 ^ L`.
3. Kelvin gate tail: finite partial sums
   `∑_{k < N} (1/3) ^ (61 + k) < 1 / 3 ^ 60`, i.e. per-licence
   densities `≤ 3 ^ (-(m+21))` summed over `m ≥ 40` total `< 3 ^ (-60)`.
   The licence inputs (priced solvable licences have `m ≥ 40`,
   `a ≡ 24 (mod 54)`, per-licence density bound) are explicit
   hypotheses of the application, not proved here.
-/

namespace CollatzConjecture.KelvinGate

open Finset

/-- Number of residues `t < A` killed by multiplication by `B` mod `A`
equals `Nat.gcd B A`. -/
theorem card_dvd_mul_range (A B : ℕ) (hA : 0 < A) :
    ((Finset.range A).filter (fun t => A ∣ B * t)).card
      = Nat.gcd B A := by
  set g := Nat.gcd B A with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right B hA
  obtain ⟨b', hb'⟩ : g ∣ B := Nat.gcd_dvd_left B A
  obtain ⟨a', ha'⟩ : g ∣ A := Nat.gcd_dvd_right B A
  have ha'pos : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h, mul_zero] at ha'; omega
    · exact h
  have hcop : Nat.Coprime b' a' := by
    have h := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right B hA)
    have hBg : B / g = b' := by
      rw [hb']; exact Nat.mul_div_cancel_left b' hgpos
    have hAg : A / g = a' := by
      rw [ha']; exact Nat.mul_div_cancel_left a' hgpos
    rw [hBg, hAg] at h
    exact h
  have hiff : ∀ t : ℕ, A ∣ B * t ↔ a' ∣ t := by
    intro t
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h
      rw [ha', hb'] at hk
      have h2 : a' ∣ b' * t := by
        refine ⟨k, ?_⟩
        exact Nat.mul_left_cancel hgpos (calc
          g * (b' * t) = g * b' * t := by ring
          _ = g * a' * k := hk
          _ = g * (a' * k) := by ring)
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h2
    · intro h
      obtain ⟨k, hk⟩ := h
      rw [ha', hb', hk]
      use b' * k
      ring
  have hset : (Finset.range A).filter (fun t => A ∣ B * t)
      = (Finset.range g).image (fun i => a' * i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨htA, ht⟩
      obtain ⟨k, hk⟩ := (hiff t).mp ht
      refine ⟨k, ?_, hk.symm⟩
      rw [ha', hk] at htA
      have : a' * k < a' * g := by
        have := htA; rwa [mul_comm g a'] at this
      exact Nat.lt_of_mul_lt_mul_left this
    · rintro ⟨i, hi, rfl⟩
      constructor
      · rw [ha']
        calc a' * i < a' * g := by
              exact (Nat.mul_lt_mul_left ha'pos).mpr hi
          _ = g * a' := by ring
      · exact (hiff _).mpr (Dvd.intro i rfl)
  rw [hset, Finset.card_image_of_injective _ (fun x y hxy =>
    Nat.mul_left_cancel ha'pos hxy), Finset.card_range]

/-- Density corollary: under `Nat.gcd B A * 3 ^ k ≤ A`, the solution
density of a solvable licence congruence is at most `3 ^ (-k)`. -/
theorem density_le (A B k : ℕ) (hA : 0 < A)
    (h : Nat.gcd B A * 3 ^ k ≤ A) :
    (Nat.gcd B A : ℚ) / A ≤ 1 / 3 ^ k := by
  rw [div_le_iff₀ (by exact_mod_cast hA : (0 : ℚ) < A),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ k)]
  have h' : (Nat.gcd B A : ℚ) * 3 ^ k ≤ A := by exact_mod_cast h
  calc (Nat.gcd B A : ℚ) * 3 ^ k ≤ A := h'
    _ = 1 * A := by ring

/-- Price ratio identity from `β = 9 * S * 3 ^ o / 2 ^ L`. -/
theorem price_ratio (S β : ℚ) (L m a o : ℕ) (hS : S ≠ 0)
    (hβ : β = 9 * S * 3 ^ o / 2 ^ L) :
    (2 : ℚ) ^ (L + m + a) / 3 ^ (m + o)
      = 2 ^ (m + a) * (9 * S) / (β * 3 ^ m) := by
  rw [hβ]
  field_simp
  rw [pow_add, pow_add, pow_add]
  ring

/-- Kelvin gate tail: partial sums of `3 ^ (-(m+21))` over `m ≥ 40`
are `< 3 ^ (-60)`. -/
theorem kelvin_tail (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 3 : ℚ) ^ (61 + k) < 1 / 3 ^ 60 := by
  have hgeom : ∑ k ∈ Finset.range N, (1 / 3 : ℚ) ^ (61 + k)
      = (1 / 3) ^ 61 * ∑ k ∈ Finset.range N, (1 / 3 : ℚ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [hgeom]
  have hsum : ∑ k ∈ Finset.range N, (1 / 3 : ℚ) ^ k < 3 / 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 3 : ℚ) ≠ 1)]
    have hpos : (0 : ℚ) < (1 / 3) ^ N := by positivity
    have heq : ((1 / 3 : ℚ) ^ N - 1) / (1 / 3 - 1)
        = (1 - (1 / 3) ^ N) / (2 / 3) := by field_simp; ring
    rw [heq, div_lt_iff₀ (by norm_num : (0 : ℚ) < 2 / 3)]
    linarith
  have h61 : (0 : ℚ) < (1 / 3) ^ 61 := by positivity
  calc (1 / 3 : ℚ) ^ 61 * ∑ k ∈ Finset.range N, (1 / 3 : ℚ) ^ k
      < (1 / 3) ^ 61 * (3 / 2) := by
        exact mul_lt_mul_of_pos_left hsum h61
    _ = 1 / (2 * 3 ^ 60) := by
        rw [pow_succ]
        field_simp
    _ < 1 / 3 ^ 60 := by
        apply one_div_lt_one_div_of_lt (by positivity)
        have : (0 : ℚ) < 3 ^ 60 := by positivity
        linarith

#print axioms card_dvd_mul_range
#print axioms density_le
#print axioms price_ratio
#print axioms kelvin_tail

end CollatzConjecture.KelvinGate
