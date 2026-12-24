import Collatz.Community.Ledger.TriplingMersenneAdditiveCore
import Collatz.Community.Ledger.TriplingMersenneSupport

namespace CollatzConjecture.TriplingMersenneAdditiveArithmetic

/-- An explicit member of the single residue class at the requested overhead. -/
theorem family_seed (L : ℕ) :
    2^(L+2) ∣ 125+2187*(familyIndex L) := by
  rw [family_d_eq]
  exact pow_dvd_pow 2 (show L+2 ≤ familyQ L by unfold familyQ; omega)

/-- The explicit logarithmic family itself supplies arbitrarily large indices
for every fixed additive clock overhead. -/
theorem family_cofinal (L N : ℕ) : ∃ j, N ≤ j ∧ 2^(L+2) ∣ 125+2187*j := by
  let n := L+2187*N+125
  refine ⟨familyIndex n, ?_, ?_⟩
  · have big : 125+2187*N ≤ familyQ n := by
      dsimp [familyQ,n]
      omega
    have gp := Nat.lt_two_pow_self (n := familyQ n)
    rw [←family_d_eq] at gp
    omega
  · rw [family_d_eq]
    exact pow_dvd_pow 2 (show L+2 ≤ familyQ n by dsimp [familyQ,n]; omega)

#print axioms family_seed
#print axioms family_cofinal
end CollatzConjecture.TriplingMersenneAdditiveArithmetic

/-! The fixed-allowance divisibility test selects a single dyadic residue class. -/
namespace CollatzConjecture.TriplingMersenneIndexClass

/-- Given one passing index, the passing indices are exactly its residue class. -/
theorem condition_iff_modEq {L j₀ : ℕ}
    (start : 2^(L+2) ∣ 125+2187*j₀) (j : ℕ) :
    2^(L+2) ∣ 125+2187*j ↔ j ≡ j₀ [MOD 2^(L+2)] := by
  have cop : Nat.Coprime (2^(L+2)) 2187 :=
    (show Nat.Coprime 2 2187 by decide).pow_left (L+2)
  constructor
  · intro good
    have eqn := good.modEq_zero_nat.trans start.modEq_zero_nat.symm
    exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' 125 eqn)
  · intro h
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((h.mul_left 2187).add_left 125).trans start.modEq_zero_nat

#print axioms condition_iff_modEq
end CollatzConjecture.TriplingMersenneIndexClass

/-! # An additive lower bound on independent meeting clocks for actual sparse parents

The starting values are u and 81u. Their clocks may be chosen independently.
The sparse support is the 18,822-ray predicate from the one-family certificate.
-/
namespace CollatzConjecture.TriplingMersenneAdditiveClock

open TriplingMersenneArithmetic TriplingMersenneAdditiveArithmetic
open TriplingMersenneCenters TriplingMersenneCenterShadow
open TriplingMersenneStableCross TriplingMersenneEarlyLate

/-- Compare all four possible placements of the two clocks around J+4. -/
theorem through_center {J L u i g : ℕ} (large : 2*L+128 ≤ J)
    (start : 3*u+17=2^(J+4)) (res : 3^(J-3) ≡ 1 [MOD 2^(L+5)])
    (hi : i≤J+4+L) (hg : g≤J+4+L) : shortcutStep^[i] u ≠ shortcutStep^[g] (81*u) := by
  let x := 3^(J-3)
  have hx : x % 2^(L+5) = 1 := by
    have modulus : 1 < (2:ℕ)^(L+5) := one_lt_pow₀ (by decide) (by omega)
    exact Eq.trans (show x % 2^(L+5) = 1 % 2^(L+5) from res) (Nat.mod_eq_of_lt modulus)
  have x32 : x % 32 = 1 := res.of_dvd (show 32 ∣ 2^(L+5) from pow_dvd_pow 2 (by omega : 5≤L+5))
  have pc := center_pair (by omega) start
  have lc {d : ℕ} : shortcutStep^[d+(J+4)] u = shortcutStep^[d] (27*x-1) := by
    rw [Function.iterate_add_apply,pc.1]
  have rc {d : ℕ} : shortcutStep^[d+(J+4)] (81*u) = shortcutStep^[d] (x-1) := by
    rw [Function.iterate_add_apply,pc.2]
  by_cases il : i≤J+4
  · by_cases gl : g≤J+4
    · exact pre_separated (by omega) start il gl
    · let d := g-(J+4)
      have gd : g=d+(J+4) := by dsimp [d]; omega
      have hd : d≤L := by dsimp [d]; omega
      rw [gd,rc]
      by_cases stable : 4 ≤ i
      · exact left_pre_ne_right_post (by omega) il rfl x32 (left_prefix start stable il) (post_right hx hd)
      · exact (early_lt_post large start (by omega) (by rfl : 3^(J-3)-1 ≤ x-1) (by omega) hd).ne
  · let d := i-(J+4)
    have id' : i=d+(J+4) := by dsimp [d]; omega
    have hd : d≤L := by dsimp [d]; omega
    rw [id',lc]
    by_cases gl : g≤J+4
    · by_cases stable : 12 ≤ g
      · have h := left_tests hx hd
        exact left_post_ne_right_pre (by omega) gl rfl x32 (right_prefix start stable gl) h.1 h.2.1 h.2.2
      · exact (early_lt_post large start (le_refl (81*u)) (by dsimp [x]; omega : 3^(J-3)-1 ≤ 27*x-1) (by omega) hd).ne'
    · let e := g-(J+4)
      have ge : g=e+(J+4) := by dsimp [e]; omega
      rw [ge,rc]
      exact post_separate hx hd (by dsimp [e]; omega)

theorem sparse_clock_of_dvd {L j : ℕ} (h : 2^(L+2) ∣ 125+2187*j) :
    TriplingMersenneSupport.S (10+144*parentIndex j) ∧
    ∀ i≤exponent j+4+L, ∀ g≤exponent j+4+L,
      shortcutStep^[i] (5+72*parentIndex j) ≠ shortcutStep^[g] (81*(5+72*parentIndex j)) :=
  ⟨TriplingMersenneSupport.in_sparse j,
   fun _ hi _ hg => through_center (large_of_dvd h) (start_eq j) (center_mod_of_dvd h) hi hg⟩

/-- On the explicit q=69+1458n family the additional clock is log₂(J−3)−3. -/
theorem logarithmic_clock (n : ℕ) :
    let j := familyIndex n
    let L := Nat.log2 (exponent j-3)-3
    TriplingMersenneSupport.S (10+144*parentIndex j) ∧
    ∀ i≤exponent j+4+L, ∀ g≤exponent j+4+L,
      shortcutStep^[i] (5+72*parentIndex j) ≠ shortcutStep^[g] (81*(5+72*parentIndex j)) :=
  sparse_clock_of_dvd (family_dvd_log n)

/-- For every allowance, an entire residue class of actual paper parents avoids a meeting. -/
theorem clock_on_class (L j : ℕ) (hj : j ≡ familyIndex L [MOD 2^(L+2)]) :
    TriplingMersenneSupport.S (10+144*parentIndex j) ∧
    ∀ i≤exponent j+4+L, ∀ g≤exponent j+4+L,
      shortcutStep^[i] (5+72*parentIndex j) ≠ shortcutStep^[g] (81*(5+72*parentIndex j)) :=
  sparse_clock_of_dvd ((TriplingMersenneIndexClass.condition_iff_modEq (family_seed L) j).mpr hj)

/-- Every fixed additive allowance misses infinitely many sparse Mersenne indices. -/
theorem cofinal_sparse_clock (L N : ℕ) : ∃ j, N ≤ j ∧
    TriplingMersenneSupport.S (10+144*parentIndex j) ∧
    ∀ i≤exponent j+4+L, ∀ g≤exponent j+4+L,
      shortcutStep^[i] (5+72*parentIndex j) ≠ shortcutStep^[g] (81*(5+72*parentIndex j)) := by
  obtain ⟨j, large, test⟩ := family_cofinal L N
  exact ⟨j,large,sparse_clock_of_dvd test⟩

#print axioms clock_on_class
#print axioms cofinal_sparse_clock
#print axioms through_center
#print axioms sparse_clock_of_dvd
#print axioms logarithmic_clock
end CollatzConjecture.TriplingMersenneAdditiveClock
