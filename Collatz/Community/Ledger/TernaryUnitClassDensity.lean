import Mathlib
import Collatz.Community.Ledger.BasinOneMass
import Collatz.Community.Ledger.MonksArithmetic

set_option maxHeartbeats 2000000

/- Component: UnitClassTransportArithmetic.lean -/
/-!
Bounded power-of-two transport between ternary unit classes. The primitive-root
input is the accepted MonksArithmetic order theorem; no new generation theorem
is assumed or reproved here.
-/

namespace CollatzConjecture.UnitClassDensity

/-- Every pair of unit classes modulo 3^j is related by a power of two whose
exponent lies in one full, explicitly bounded unit-group period. -/
theorem bounded_two_power_unit_multiple (j u b : ℕ) (hj : 1 ≤ j)
    (hu : ¬3 ∣ u) (hb : ¬3 ∣ b) :
    ∃ i : ℕ, i < 2 * 3 ^ (j - 1) ∧ Nat.ModEq (3 ^ j) (2 ^ i * u) b := by
  cases j with
  | zero => omega
  | succ n =>
    obtain ⟨k, _, hk⟩ := Monks.two_power_unit_multiple (n + 1) u b 0 hu hb
    let v : (ZMod (3 ^ (n + 1)))ˣ := ZMod.unitOfCoprime 2
      ((show Nat.Coprime 2 3 by decide).pow_right (n + 1))
    have hv : (v : ZMod (3 ^ (n + 1))) = 2 := ZMod.coe_unitOfCoprime _ _
    have horder : orderOf v = 2 * 3 ^ n := Monks.order_two_ternary n
    have hpow : Nat.ModEq (3 ^ (n + 1)) (2 ^ (k % (2 * 3 ^ n))) (2 ^ k) := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have h := congrArg
        (fun z : (ZMod (3 ^ (n + 1)))ˣ => (z : ZMod (3 ^ (n + 1))))
        (pow_mod_orderOf v k)
      simpa only [Units.val_pow_eq_pow_val, horder, hv] using h
    refine ⟨k % (2 * 3 ^ n), ?_, (hpow.mul_right u).trans hk⟩
    simpa using Nat.mod_lt k (show 0 < 2 * 3 ^ n by positivity)

end CollatzConjecture.UnitClassDensity

/- Component: UnitClassTransportCount.lean -/
/-! Finite physical transport from odd unit cores into one residue class. -/

namespace CollatzConjecture.UnitClassDensity

open Finset

attribute [local instance] Classical.propDecidable

/-- Every actual positive source in the designated congruence class that reaches one. -/
noncomputable def classSources (m b N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => Nat.ModEq m n b ∧ ReachesOne n

theorem mem_classSources {m b N n : ℕ} :
    n ∈ classSources m b N ↔ 1 ≤ n ∧ n ≤ N ∧ Nat.ModEq m n b ∧ ReachesOne n := by
  simp [classSources, and_assoc]

/-- Removing an arbitrary initial block of halvings preserves reaching one. -/
theorem reachesOne_two_pow_mul_iff (i u : ℕ) : ReachesOne (2 ^ i * u) ↔ ReachesOne u := by
  induction i with
  | zero => simp
  | succ i ih =>
    simpa only [pow_succ', mul_assoc] using
      (BasinOneMass.reachesOne_double_iff (2 ^ i * u)).trans ih

/-- Equality of two dyadic lifts of odd cores forces equality of the cores,
even when their lifting exponents were selected independently. -/
theorem odd_core_eq_of_two_pow_mul_eq {u v i j : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ i * u = 2 ^ j * v) : u = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      have htwo : u = 2 * (2 ^ j * v) := by
        simp only [pow_zero, one_mul, pow_succ] at h
        nlinarith only [h]
      have he : Even u := ⟨2 ^ j * v, by omega⟩
      exact ((Nat.not_even_iff_odd.mpr hu) he).elim
  | succ i ih =>
    cases j with
    | zero =>
      have htwo : v = 2 * (2 ^ i * u) := by
        simp only [pow_zero, one_mul, pow_succ] at h
        nlinarith only [h]
      have he : Even v := ⟨2 ^ i * u, by omega⟩
      exact ((Nat.not_even_iff_odd.mpr hv) he).elim
    | succ j =>
      apply ih
      apply Nat.mul_left_cancel (by decide : 0 < (2 : ℕ))
      calc
        2 * (2 ^ i * u) = 2 ^ (i + 1) * u := by rw [pow_succ]; ring
        _ = 2 ^ (j + 1) * v := h
        _ = 2 * (2 ^ j * v) := by rw [pow_succ]; ring

/-- A bounded power-of-two choice for EACH actual odd unit source produces
distinct actual reaching-one starts in the specified enlarged residue class.
No injection or orbit-invariance premise is assumed. -/
theorem card_oddUnitSources_le_classSources (M T m b : ℕ)
    (hselect : ∀ u ∈ OddUnitCounting.oddUnitSources ReachesOne M,
      ∃ i : ℕ, i < T ∧ Nat.ModEq m (2 ^ i * u) b) :
    (OddUnitCounting.oddUnitSources ReachesOne M).card ≤
      (classSources m b (2 ^ T * M)).card := by
  classical
  let S := OddUnitCounting.oddUnitSources ReachesOne M
  let k (u : ℕ) : ℕ := if h : u ∈ S then (hselect u h).choose else 0
  let f (u : ℕ) : ℕ := 2 ^ k u * u
  have hk (u : ℕ) (hu : u ∈ S) : k u < T ∧ Nat.ModEq m (2 ^ k u * u) b := by
    simpa only [k, dite_eq_left hu] using (hselect u hu).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    obtain ⟨hu1, huM, huodd, huunit, hreach⟩ :=
      (OddUnitCounting.mem_oddUnitSources ReachesOne M u).mp hu
    apply mem_classSources.mpr
    have hupos : 0 < u := by omega
    refine ⟨?_, ?_, (hk u hu).2, (reachesOne_two_pow_mul_iff (k u) u).2 hreach⟩
    · change 1 ≤ 2 ^ k u * u
      have hpos : 0 < 2 ^ k u * u := Nat.mul_pos (by positivity) hupos
      omega
    · change 2 ^ k u * u ≤ 2 ^ T * M
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (Nat.le_of_lt (hk u hu).1)) huM
  · intro u hu v hv heq
    have huodd := ((OddUnitCounting.mem_oddUnitSources ReachesOne M u).mp hu).2.2.1
    have hvodd := ((OddUnitCounting.mem_oddUnitSources ReachesOne M v).mp hv).2.2.1
    exact odd_core_eq_of_two_pow_mul_eq huodd hvodd heq

end CollatzConjecture.UnitClassDensity

/- Component: DensityDilation.lean -/
/-! A finite dilation of a positive-density population retains positive lower
density at every sufficiently large cutoff, rather than only at multiples. -/

namespace CollatzConjecture.UnitClassDensity

/-- Once `N ≥ D`, its natural quotient by `D` is at least half the real
quotient.  This retains the floor loss explicitly. -/
theorem half_quotient_le_nat_div {D N : ℕ} (hD : 0 < D) (hDN : D ≤ N) :
    (N : ℝ) / (2 * (D : ℝ)) ≤ ((N / D : ℕ) : ℝ) := by
  have hrem : N % D < D := Nat.mod_lt N hD
  have hdecomp : N % D + D * (N / D) = N := Nat.mod_add_div N D
  have hq : 0 < N / D := Nat.div_pos hDN hD
  have hmul : D ≤ D * (N / D) := by
    simpa using Nat.mul_le_mul_left D (show 1 ≤ N / D by omega)
  have htwo : N ≤ 2 * (D * (N / D)) := by omega
  have hreal : (N : ℝ) ≤ 2 * ((D : ℝ) * ((N / D : ℕ) : ℝ)) := by
    exact_mod_cast htwo
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D : ℝ))).mpr
  nlinarith only [hreal]

/-- Explicit all-cutoff lower bound from finite count transport at cutoffs
`D*M`.  Both populations are natural-valued counts. -/
theorem lower_bound_of_dilated_transport
    (sourceCount classCount : ℕ → ℕ) (D M₀ : ℕ) (δ₀ : ℝ)
    (hD : 0 < D) (hδ : 0 < δ₀)
    (hsource : ∀ M ≥ M₀, δ₀ * M ≤ (sourceCount M : ℝ))
    (htransport : ∀ M, sourceCount M ≤ classCount (D * M))
    (hmono : Monotone classCount) :
    ∀ N ≥ D * (M₀ + 1) + D,
      (δ₀ / (2 * (D : ℝ))) * N ≤ (classCount N : ℝ) := by
  intro N hN
  have hDN : D ≤ N := by omega
  have hbase : M₀ * D ≤ N := by
    have hh : M₀ * D ≤ D * (M₀ + 1) + D := by nlinarith
    exact hh.trans hN
  have hM : M₀ ≤ N / D := (Nat.le_div_iff_mul_le hD).mpr hbase
  have hscale : D * (N / D) ≤ N := by
    have hh := Nat.mod_add_div N D
    omega
  have hfloor := half_quotient_le_nat_div hD hDN
  have hc0 := hsource (N / D) hM
  have hc1 : (sourceCount (N / D) : ℝ) ≤ (classCount (D * (N / D)) : ℝ) := by
    exact_mod_cast htransport (N / D)
  have hc2 : (classCount (D * (N / D)) : ℝ) ≤ (classCount N : ℝ) := by
    exact_mod_cast hmono hscale
  calc
    (δ₀ / (2 * (D : ℝ))) * N = δ₀ * ((N : ℝ) / (2 * (D : ℝ))) := by ring
    _ ≤ δ₀ * ((N / D : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hfloor hδ.le
    _ ≤ (sourceCount (N / D) : ℝ) := hc0
    _ ≤ (classCount (D * (N / D)) : ℝ) := hc1
    _ ≤ (classCount N : ℝ) := hc2

/-- Existential lower-density consumer, with explicit positive constant and
threshold supplied by the preceding theorem. -/
theorem positive_lower_density_of_dilated_transport
    (sourceCount classCount : ℕ → ℕ) (D M₀ : ℕ) (δ₀ : ℝ)
    (hD : 0 < D) (hδ : 0 < δ₀)
    (hsource : ∀ M ≥ M₀, δ₀ * M ≤ (sourceCount M : ℝ))
    (htransport : ∀ M, sourceCount M ≤ classCount (D * M))
    (hmono : Monotone classCount) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ * N ≤ (classCount N : ℝ) := by
  refine ⟨δ₀ / (2 * (D : ℝ)), ?_, D * (M₀ + 1) + D, ?_⟩
  · have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  · exact lower_bound_of_dilated_transport sourceCount classCount D M₀ δ₀
      hD hδ hsource htransport hmono

end CollatzConjecture.UnitClassDensity

#print axioms CollatzConjecture.UnitClassDensity.half_quotient_le_nat_div
#print axioms CollatzConjecture.UnitClassDensity.lower_bound_of_dilated_transport
#print axioms CollatzConjecture.UnitClassDensity.positive_lower_density_of_dilated_transport

/- Component: UnitClassBasinDensity.lean -/
/-!
# Positive convergence density in ternary unit classes

The constants can be chosen uniformly over all unit classes at a fixed
modulus. This is a lower bound on the actual basin of one; it does not bound
the complementary population or settle either open Collatz obligation.
-/

namespace CollatzConjecture.UnitClassDensity

open Finset

attribute [local instance] Classical.propDecidable

theorem classSources_card_mono (m b : ℕ) :
    Monotone (fun N => (classSources m b N).card) := by
  intro N N' hNN'
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn1, hnN, hmod, hreach⟩ := mem_classSources.mp hn
  exact mem_classSources.mpr ⟨hn1, hnN.trans hNN', hmod, hreach⟩

/-- For each fixed power of three, the same positive density constant and
cutoff work for every unit residue class. -/
theorem unit_classes_uniform_lower_density (j : ℕ) (hj : 1 ≤ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ b : ℕ, ¬3 ∣ b → ∀ N ≥ N₀,
      δ * N ≤ (((Icc 1 N).filter
        (fun n => n % 3 ^ j = b % 3 ^ j ∧ ReachesOne n)).card : ℝ) := by
  obtain ⟨δ₀, hδ₀, M₀, hsource⟩ := BasinOneMass.oddUnit_basin_lower_density
  let T := 2 * 3 ^ (j - 1)
  let D := 2 ^ T
  have hD : 0 < D := by dsimp [D]; positivity
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨δ₀ / (2 * (D : ℝ)), by positivity, D * (M₀ + 1) + D, ?_⟩
  intro b hb N hN
  have htransport : ∀ M,
      (OddUnitCounting.oddUnitSources ReachesOne M).card ≤
        (classSources (3 ^ j) b (D * M)).card := by
    intro M
    apply card_oddUnitSources_le_classSources M T (3 ^ j) b
    intro u hu
    have huunit := ((OddUnitCounting.mem_oddUnitSources ReachesOne M u).mp hu).2.2.2.1
    exact bounded_two_power_unit_multiple j u b hj huunit hb
  have hcount := lower_bound_of_dilated_transport
    (fun M => (OddUnitCounting.oddUnitSources ReachesOne M).card)
    (fun N => (classSources (3 ^ j) b N).card) D M₀ δ₀ hD hδ₀ hsource
    htransport (classSources_card_mono (3 ^ j) b) N hN
  have hsets : classSources (3 ^ j) b N =
      (Icc 1 N).filter
        (fun n => n % 3 ^ j = b % 3 ^ j ∧ ReachesOne n) := by
    ext n
    simp only [mem_classSources, Finset.mem_filter, Finset.mem_Icc, Nat.ModEq,
      and_assoc]
  rw [hsets] at hcount
  exact hcount

/-- The exact requested per-class positive lower-density statement. -/
theorem unit_class_basin_lower_density (j b : ℕ) (hj : 1 ≤ j) (hb : ¬3 ∣ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ * N ≤ (((Icc 1 N).filter
        (fun n => n % 3 ^ j = b % 3 ^ j ∧ ReachesOne n)).card : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := unit_classes_uniform_lower_density j hj
  exact ⟨δ, hδ, N₀, h b hb⟩

end CollatzConjecture.UnitClassDensity

#print axioms CollatzConjecture.UnitClassDensity.unit_classes_uniform_lower_density
#print axioms CollatzConjecture.UnitClassDensity.unit_class_basin_lower_density
