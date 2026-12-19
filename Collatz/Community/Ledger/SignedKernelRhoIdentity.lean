import Mathlib

/-!
# Signed kernel `rho` identity (abstract core)

Part `lean-fd0f850e3477`. For a signed kernel `K` on a finite index
set, define `rho` as its total signed mass. Then:

* `rho` is the positive part minus the negative part;
* `|rho|` is at most the total variation `∑ |K i|`;
* if every kernel entry is bounded by `c` in absolute value, then
  `|rho| ≤ card * c`;
* a residual `Res` equal to `rho` plus an error term inherits the
  bound `|Res| ≤ total variation + |error|`;
* scaling the kernel scales `rho`.

No Row314 kernel definition, count-steering estimate, or Collatz
instantiation is claimed; those are separate inputs.
-/

namespace SignedKernelRhoIdentity

open Finset

variable {ι : Type*} {s : Finset ι} {K : ι → ℝ}

/-- Total signed mass of the kernel. -/
def rho (s : Finset ι) (K : ι → ℝ) : ℝ := ∑ i ∈ s, K i

/-- Positive part of the kernel mass. -/
def rhoPos (s : Finset ι) (K : ι → ℝ) : ℝ :=
  ∑ i ∈ s, max (K i) 0

/-- Negative part of the kernel mass (as a nonnegative quantity). -/
def rhoNeg (s : Finset ι) (K : ι → ℝ) : ℝ :=
  ∑ i ∈ s, max (-K i) 0

/-- Total variation of the kernel. -/
def totalVariation (s : Finset ι) (K : ι → ℝ) : ℝ :=
  ∑ i ∈ s, |K i|

/-- The signed kernel identity: `rho = rhoPos - rhoNeg`. -/
theorem rho_eq_pos_sub_neg : rho s K = rhoPos s K - rhoNeg s K := by
  rw [rho, rhoPos, rhoNeg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (K i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : (0:ℝ) ≤ -K i)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith : (-K i) ≤ 0)]
    ring

/-- Total variation splits as positive plus negative parts. -/
theorem totalVariation_eq_pos_add_neg :
    totalVariation s K = rhoPos s K + rhoNeg s K := by
  rw [totalVariation, rhoPos, rhoNeg, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (K i) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h,
      max_eq_left (by linarith : (0:ℝ) ≤ -K i)]
    ring
  · rw [abs_of_nonneg h, max_eq_left h,
      max_eq_right (by linarith : (-K i) ≤ 0)]
    ring

/-- Both parts are nonnegative, so `|rho| ≤ total variation`. -/
theorem abs_rho_le_totalVariation :
    |rho s K| ≤ totalVariation s K := by
  rw [rho_eq_pos_sub_neg, totalVariation_eq_pos_add_neg]
  have hpos : 0 ≤ rhoPos s K :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  have hneg : 0 ≤ rhoNeg s K :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  rw [abs_le]
  constructor <;> linarith

/-- Entrywise bound gives the cardinality bound on `rho`. -/
theorem abs_rho_le_card_mul {c : ℝ}
    (hK : ∀ i ∈ s, |K i| ≤ c) :
    |rho s K| ≤ s.card * c := by
  refine le_trans abs_rho_le_totalVariation ?_
  rw [totalVariation]
  calc ∑ i ∈ s, |K i| ≤ ∑ _i ∈ s, c :=
        Finset.sum_le_sum hK
    _ = s.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Residual assembly: `Res = rho + error` inherits the bound. -/
theorem abs_res_le {Res err : ℝ}
    (hRes : Res = rho s K + err) :
    |Res| ≤ totalVariation s K + |err| := by
  rw [hRes]
  exact le_trans (abs_add_le _ _)
    (add_le_add abs_rho_le_totalVariation le_rfl)

/-- Scaling the kernel scales `rho`. -/
theorem rho_smul (a : ℝ) :
    rho s (fun i => a * K i) = a * rho s K := by
  rw [rho, rho, Finset.mul_sum]

/-- A nonnegative kernel has nonnegative `rho`, equal to its total
variation: the unsigned special case. -/
theorem rho_nonneg_of_nonneg (hK : ∀ i ∈ s, 0 ≤ K i) :
    0 ≤ rho s K ∧ rho s K = totalVariation s K := by
  constructor
  · exact Finset.sum_nonneg hK
  · rw [rho, totalVariation]
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (hK i hi)]

end SignedKernelRhoIdentity
