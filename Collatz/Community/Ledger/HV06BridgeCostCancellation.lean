import Mathlib
import Collatz.Community.Ledger.HV06BridgeSpacing

/-!
# HV06: polynomial lattice loss and bridge-cost cancellation

Supporting arithmetic for existing HV06 (m-4d5251f32f34) in the existing
Last Exit work. The parent holder explicitly assigned this finite input;
this file introduces no route, task or claim of full HV06 closure.

For unequal bridge pairs (s,u) != (t,v), the accepted exact lattice step m
obeys 3^(j+max(u,v)) <= 3*(max(s,t)+1)*m. The missing equal-odd-count case
uses Mathlib's proved lifting-the-exponent theorem at three. Consequently,
3^(j+u)*(c-1) <= 3*(max(s,t)+1)*W for c distinct compatible entrance labels
in diameter W. The exponential bridge enumeration factor is paid in this
bulk term, and the singleton endpoint term is retained explicitly.

Actual-word consumers use the prior accepted paired-word trace interface
unchanged. They count image labels, not all original-source certificates.
Source fibers, physical pairing marginals, script enumeration, early cuts
and the all-C capacity conclusion belong to separate coordinated work.
No external theorem or desired conclusion is added as an axiom.
-/

set_option maxHeartbeats 2000000

/-! Component: ThreePowerValuation -/

/-! # Polynomial control of the ternary part of a dyadic difference

This file uses Mathlib's lifting-the-exponent theorem at the odd prime three.
All bounds are unconditional integer arithmetic; no trajectory or asymptotic
counting input is assumed.
-/

namespace CollatzConjecture.HV06BridgeSpacing

/-- The exact LTE formula for the even-exponent case. -/
theorem multiplicity_three_four_pow_sub_one {k : ℕ} (hk : 0 < k) :
    multiplicity 3 (4 ^ k - 1 : ℕ) = 1 + multiplicity 3 k := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : multiplicity (3 : ℕ) 3 = 1 := by
    simp
  have h := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide : Odd (3 : ℕ)) (by decide : 1 < (4 : ℕ))
    (by decide : (3 : ℕ) ∣ 4 - 1) (by decide : ¬ (3 : ℕ) ∣ 4) hk.ne'
  simpa [hbase] using h

/-- Odd dyadic exponents produce no factor of three. -/
theorem multiplicity_three_two_pow_sub_one_of_odd {n : ℕ} (hn : Odd n) :
    multiplicity 3 (2 ^ n - 1 : ℕ) = 0 := by
  have hmod : 2 ^ n % 3 = 2 := by
    obtain ⟨k, rfl⟩ := hn
    rw [pow_add, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  apply multiplicity_eq_zero_of_not_dvd
  intro hdiv
  have hd : (2 ^ n - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hpos : 1 ≤ (2 : ℕ) ^ n := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  omega

/-- The complete power of three dividing `2^n-1` has only linear size in
the positive exponent. This removes exponential valuation losses. -/
theorem three_pow_multiplicity_two_pow_sub_one_le {n : ℕ} (hn : 0 < n) :
    3 ^ multiplicity 3 (2 ^ n - 1 : ℕ) ≤ 3 * n := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨k, rfl⟩ := heven
    have hk : 0 < k := by omega
    have hpow : (2 : ℕ) ^ (k + k) = 4 ^ k := by
      rw [show k + k = 2 * k by omega, pow_mul]
      norm_num
    rw [hpow, multiplicity_three_four_pow_sub_one hk]
    have hsmall : 3 ^ multiplicity (3 : ℕ) k ≤ k :=
      Nat.le_of_dvd hk (pow_multiplicity_dvd 3 k)
    calc
      3 ^ (1 + multiplicity (3 : ℕ) k) = 3 * 3 ^ multiplicity (3 : ℕ) k := by
        rw [pow_add]
        norm_num
      _ ≤ 3 * k := Nat.mul_le_mul_left 3 hsmall
      _ ≤ 3 * (k + k) := by omega
  · rw [multiplicity_three_two_pow_sub_one_of_odd hodd, pow_zero]
    omega

end CollatzConjecture.HV06BridgeSpacing

/-! Component: BridgeCostArithmetic -/

/-! Arithmetic input to the existing HV06 unequal-bridge witness count.
No source multiplicity or pair-mass estimate is asserted here. -/

namespace CollatzConjecture.HV06BridgeSpacing

theorem three_pow_le_multiplicity_mul_of_dvd {n a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdiv : 3 ^ n ∣ a * b) :
    3 ^ n ≤ 3 ^ multiplicity 3 a * b := by
  have hfin : FiniteMultiplicity (3 : ℕ) (a * b) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos ha hb⟩
  have hn := hfin.pow_dvd_iff_le_multiplicity.mp hdiv
  rw [multiplicity_mul Nat.prime_three.prime hfin] at hn
  calc
    3 ^ n ≤ 3 ^ (multiplicity 3 a + multiplicity 3 b) :=
      Nat.pow_le_pow_right (by decide) hn
    _ = 3 ^ multiplicity 3 a * 3 ^ multiplicity 3 b := pow_add _ _ _
    _ ≤ 3 ^ multiplicity 3 a * b :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hb (pow_multiplicity_dvd 3 b))

/-- With equal odd counts and ordered clocks, removing the shared ternary
factor and the binary unit leaves just `2^(t-s)-1`. -/
theorem equal_count_spacing_reduced {j s t u : ℕ} {δ : ℤ}
    (hst : s ≤ t)
    (hdiv : (3 : ℤ) ^ (j + u + u) ∣
      (2 ^ s * 3 ^ u - 2 ^ t * 3 ^ u) * δ) :
    (3 : ℤ) ^ (j + u) ∣ (2 ^ (t - s) - 1) * δ := by
  have hpower : (2 : ℤ) ^ t = 2 ^ s * 2 ^ (t - s) := by
    rw [← pow_add, Nat.add_sub_of_le hst]
  have hmul : (3 : ℤ) ^ (j + u) ∣
      2 ^ s * ((2 ^ (t - s) - 1) * δ) := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero u (by norm_num : (3 : ℤ) ≠ 0))).mp
    convert dvd_neg.mpr hdiv using 1 <;> (try rw [hpower]) <;>
      (try simp only [pow_add]) <;> ring
  have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ s) :=
    (show IsCoprime (3 : ℤ) 2 from by decide).pow_right
  exact (hcop.pow_left (m := j + u)).dvd_of_dvd_mul_left hmul

/-- The exact lattice itself is a valid difference satisfying its product
congruence. This lets arithmetic cancellation apply without endpoint data. -/
theorem bridgeIndex_product_dvd (j s t u v : ℕ) :
    (3 : ℤ) ^ (j + u + v) ∣
      (2 ^ s * 3 ^ v - 2 ^ t * 3 ^ u) * (bridgeIndex j s t u v : ℤ) := by
  apply (dvd_mul_iff_latticeStep_dvd
    (by positivity : 0 < (3 : ℕ) ^ (j + u + v)) _ _).mpr
  exact dvd_refl _

/-- Unequal odd counts already give the stronger, loss-free bound. -/
theorem three_pow_le_bridgeIndex_of_unequal_counts {j s t u v : ℕ}
    (hne : u ≠ v) : 3 ^ (j + u) ≤ bridgeIndex j s t u v := by
  have hd := three_pow_dvd_spacing_of_unequal_counts hne
    (bridgeIndex_product_dvd j s t u v)
  have hdN : (3 : ℕ) ^ (j + max u v) ∣ bridgeIndex j s t u v := by
    exact_mod_cast hd
  calc
    3 ^ (j + u) ≤ 3 ^ (j + max u v) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.le_max_left u v) j)
    _ ≤ bridgeIndex j s t u v := Nat.le_of_dvd (bridgeIndex_pos j s t u v) hdN

/-- Equal odd counts and distinct ordered clocks lose at most three times
their clock difference; the exponential ternary factor is retained. -/
theorem equal_count_bridgeIndex_bound_of_lt {j s t u : ℕ} (hst : s < t) :
    3 ^ (j + u) ≤ (3 * (t - s)) * bridgeIndex j s t u u := by
  have hd := equal_count_spacing_reduced hst.le (bridgeIndex_product_dvd j s t u u)
  have hpow : 1 ≤ (2 : ℕ) ^ (t - s) := Nat.one_le_pow _ _ (by decide)
  have hcast : (((2 : ℕ) ^ (t - s) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (t - s) - 1 := by
    rw [Nat.cast_sub hpow]
    norm_cast
  rw [← hcast] at hd
  have hdN : (3 : ℕ) ^ (j + u) ∣
      ((2 : ℕ) ^ (t - s) - 1) * bridgeIndex j s t u u := by
    exact_mod_cast hd
  have hp : 0 < (2 : ℕ) ^ (t - s) - 1 := by
    apply Nat.sub_pos_of_lt
    exact Nat.one_lt_pow (by omega) (by decide)
  exact (three_pow_le_multiplicity_mul_of_dvd hp (bridgeIndex_pos j s t u u) hdN).trans
    (Nat.mul_le_mul_right _ (three_pow_multiplicity_two_pow_sub_one_le (by omega)))

/-- Swapping the two bridge pairs changes only the coefficient's sign. -/
theorem bridgeIndex_swap (j s t u v : ℕ) :
    bridgeIndex j t s v u = bridgeIndex j s t u v := by
  simp only [bridgeIndex, latticeStep]
  have hc : (2 : ℤ) ^ t * 3 ^ u - 2 ^ s * 3 ^ v =
      -((2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u) := by ring
  rw [hc, Int.natAbs_neg, show j + v + u = j + u + v by omega]

/-- Every unequal `(clock,odd-count)` pair retains the ternary spacing
needed to pay the bridge-enumeration factor, with a polynomial clock loss. -/
theorem bridgeIndex_polynomial_loss {j s t u v : ℕ}
    (hne : (s, u) ≠ (t, v)) :
    3 ^ (j + u) ≤ 3 * (max s t + 1) * bridgeIndex j s t u v := by
  by_cases huv : u = v
  · subst v
    have hst : s ≠ t := by intro h; subst t; exact hne rfl
    rcases lt_or_gt_of_ne hst with hst | hts
    · exact (equal_count_bridgeIndex_bound_of_lt (j := j) (u := u) hst).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega)))
    · have hb := equal_count_bridgeIndex_bound_of_lt (j := j) (u := u) hts
      rw [bridgeIndex_swap] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega)))
  · exact (three_pow_le_bridgeIndex_of_unequal_counts
      (j := j) (s := s) (t := t) huv).trans
      (by
        have hpos : 1 ≤ 3 * (max s t + 1) := by omega
        simpa only [one_mul] using
          (Nat.mul_le_mul_right (bridgeIndex j s t u v) hpos))

/-- The same estimate can pay either bridge's ternary factor. -/
theorem bridgeIndex_polynomial_loss_max {j s t u v : ℕ}
    (hne : (s, u) ≠ (t, v)) :
    3 ^ (j + max u v) ≤ 3 * (max s t + 1) * bridgeIndex j s t u v := by
  rcases le_total u v with huv | hvu
  · have hb := bridgeIndex_polynomial_loss (j := j) hne.symm
    rw [bridgeIndex_swap, max_comm t s] at hb
    simpa only [max_eq_right huv] using hb
  · simpa only [max_eq_left hvu] using bridgeIndex_polynomial_loss (j := j) hne

end CollatzConjecture.HV06BridgeSpacing

/-! Component: BridgePaidCounting -/

/-! # Paying for finite bridge-label cardinality with clock cost

The only additional arithmetic premise is a uniform bound for the accepted
bridge lattice index.  Every count is a count of distinct entrance labels;
no count of original sources, histories, or their multiplicities is asserted.
-/

namespace CollatzConjecture.HV06BridgeSpacing

/-- Clear a natural-number lattice count without losing the endpoint term.
The subtraction is truncated, so empty and singleton sets need no exception. -/
theorem paid_cardinality_of_lattice_bound {N B m W c : ℕ}
    (hcard : c ≤ W / m + 1) (hbound : N ≤ B * m) :
    N * (c - 1) ≤ B * W := by
  have hc : c - 1 ≤ W / m := Nat.sub_le_iff_le_add.mpr hcard
  have hspacing : m * (c - 1) ≤ W :=
    (Nat.mul_le_mul_left m hc).trans (Nat.mul_div_le W m)
  calc
    N * (c - 1) ≤ (B * m) * (c - 1) := Nat.mul_le_mul_right _ hbound
    _ = B * (m * (c - 1)) := by ring
    _ ≤ B * W := Nat.mul_le_mul_left B hspacing

/-- Compatible signed endpoints obey the paid finite-cardinality bound
under the uniform arithmetic index bound. -/
theorem paid_compatible_endpoints_cardinality (S : Finset ℤ)
    {j s t u v W : ℕ} {c d δ : ℤ}
    (hS : ∀ z ∈ S, CompatibleEndpoint j s t u v c d δ z)
    (hdiam : ∀ z ∈ S, ∀ z' ∈ S, (z - z').natAbs ≤ W)
    (hbound : (3 : ℕ) ^ (j + u) ≤
      3 * (max s t + 1) * bridgeIndex j s t u v) :
    (3 : ℕ) ^ (j + u) * (S.card - 1) ≤ 3 * (max s t + 1) * W := by
  exact paid_cardinality_of_lattice_bound
    (card_compatible_endpoints_le S hS hdiam) hbound

/-- The actual-word version retains the image cardinality: repeated
certificates for the same bridge label contribute only once.  The matched
words may vary across the family with the accepted fixed skeleton data. -/
theorem paid_actual_bridge_entrances_cardinality {ι : Type*}
    (F : Finset ι) (A B : ι → List ℕ) (U V : List ℕ) (p q : ℕ)
    (r : ∀ i, PairedWordTrace (A i) U V (B i) p q)
    (j h k W : ℕ)
    (hA : ∀ i ∈ F, (A i).length = j)
    (hBclock : ∀ i ∈ F, (B i).sum = h)
    (hBodds : ∀ i ∈ F, (B i).length = k)
    (hdiam : ∀ i ∈ F, ∀ i' ∈ F,
      ((r i).z - (r i').z : ℤ).natAbs ≤ W)
    (hbound : (3 : ℕ) ^ (j + U.length) ≤
      3 * (max U.sum V.sum + 1) *
        bridgeIndex j U.sum V.sum U.length V.length) :
    (3 : ℕ) ^ (j + U.length) *
        ((F.image (fun i => ((r i).z : ℤ))).card - 1) ≤
      3 * (max U.sum V.sum + 1) * W := by
  exact paid_cardinality_of_lattice_bound
    (card_actual_bridge_entrances_le F A B U V p q r j h k W
      hA hBclock hBodds hdiam) hbound

end CollatzConjecture.HV06BridgeSpacing

/-! Component: BridgeCostConsumers -/

namespace CollatzConjecture.HV06BridgeSpacing

/-- A finite compatible endpoint count with the ternary bridge cost paid.
Unequal bridge pairs supply the lattice bound; there is no extra valuation
or asymptotic premise. The subtraction retains the singleton endpoint cost. -/
theorem paid_compatible_endpoints_cardinality_of_pairs_ne (S : Finset ℤ)
    {j s t u v W : ℕ} {c d δ : ℤ}
    (hS : ∀ z ∈ S, CompatibleEndpoint j s t u v c d δ z)
    (hdiam : ∀ z ∈ S, ∀ z' ∈ S, (z - z').natAbs ≤ W)
    (hne : (s, u) ≠ (t, v)) :
    (3 : ℕ) ^ (j + u) * (S.card - 1) ≤ 3 * (max s t + 1) * W :=
  paid_compatible_endpoints_cardinality S hS hdiam (bridgeIndex_polynomial_loss hne)

/-- The same bound with its endpoint term displayed as an addition. -/
theorem paid_compatible_endpoints_cardinality_with_endpoint (S : Finset ℤ)
    {j s t u v W : ℕ} {c d δ : ℤ}
    (hS : ∀ z ∈ S, CompatibleEndpoint j s t u v c d δ z)
    (hdiam : ∀ z ∈ S, ∀ z' ∈ S, (z - z').natAbs ≤ W)
    (hne : (s, u) ≠ (t, v)) :
    (3 : ℕ) ^ (j + u) * S.card ≤
      3 * (max s t + 1) * W + 3 ^ (j + u) := by
  have hc := paid_compatible_endpoints_cardinality_of_pairs_ne S hS hdiam hne
  have hcard : S.card ≤ S.card - 1 + 1 := by omega
  have hm := Nat.mul_le_mul_left ((3 : ℕ) ^ (j + u)) hcard
  nlinarith

/-- Word clocks and odd counts directly instantiate the unconditional
arithmetic bound for every pair of unequal word shapes. -/
theorem word_bridgeIndex_polynomial_loss (j : ℕ) (U V : List ℕ)
    (hne : (U.sum, U.length) ≠ (V.sum, V.length)) :
    (3 : ℕ) ^ (j + U.length) ≤ 3 * (max U.sum V.sum + 1) *
      bridgeIndex j U.sum V.sum U.length V.length :=
  bridgeIndex_polynomial_loss hne

/-- Actual-word family consumer: the words in the two common runs may vary
with fixed shapes; only distinct second-run entrance labels are counted.
Arbitrary original-source multiplicities are not discarded or bounded here. -/
theorem paid_actual_bridge_entrances_cardinality_of_pairs_ne {ι : Type*}
    (F : Finset ι) (A B : ι → List ℕ) (U V : List ℕ) (p q : ℕ)
    (r : ∀ i, PairedWordTrace (A i) U V (B i) p q)
    (j h k W : ℕ)
    (hA : ∀ i ∈ F, (A i).length = j)
    (hBclock : ∀ i ∈ F, (B i).sum = h)
    (hBodds : ∀ i ∈ F, (B i).length = k)
    (hdiam : ∀ i ∈ F, ∀ i' ∈ F,
      ((r i).z - (r i').z : ℤ).natAbs ≤ W)
    (hne : (U.sum, U.length) ≠ (V.sum, V.length)) :
    (3 : ℕ) ^ (j + U.length) *
        ((F.image (fun i => ((r i).z : ℤ))).card - 1) ≤
      3 * (max U.sum V.sum + 1) * W :=
  paid_actual_bridge_entrances_cardinality F A B U V p q r j h k W
    hA hBclock hBodds hdiam (word_bridgeIndex_polynomial_loss j U V hne)

end CollatzConjecture.HV06BridgeSpacing
