import Collatz.Ledger.ShortcutForkTerminalRuns

/-! # Joint dyadic and ternary phases in an odd rise -/

namespace CollatzConjecture

open Function Finset
open scoped BigOperators

/-- At an odd-run offset, the odd inputs before and after that offset give
coprime power divisors of the same shifted height. -/
theorem shortcutRun_jointPhase_of_interior {n r j p q : ℕ}
    (ho : AllOddShortcutPrefix (r+1) n) (hp : p ≤ j) (hq : j+q ≤ r) :
    3^p * 2^(q+1) ∣ shortcutStep^[j] n + 1 := by
  have hpre : AllOddShortcutPrefix j n := fun i hi => ho i (by omega)
  have hpost : AllOddShortcutPrefix (q+1) (shortcutStep^[j] n) := by
    intro i hi
    rw [← iterate_add_apply]
    exact ho (i+j) (by omega)
  have hthree : 3^p ∣ shortcutStep^[j] n+1 :=
    (pow_dvd_pow 3 hp).trans (three_pow_dvd_shortcutIterate_add_one_of_allOdd hpre)
  have htwo : 2^(q+1) ∣ shortcutStep^[j] n+1 := by
    have hcop : Nat.Coprime (2^(q+1)) (3^(q+1)) :=
      ((show Nat.Coprime 2 3 by decide).pow_left (q+1)).pow_right (q+1)
    apply hcop.dvd_of_dvd_mul_left
    rw [← shortcutIterate_add_one_of_allOdd hpost]
    exact dvd_mul_right _ _
  have hcop : Nat.Coprime (3^p) (2^(q+1)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left p).pow_right (q+1)
  exact hcop.mul_dvd_of_dvd_of_dvd hthree htwo

/-- Arrivals in one odd run whose shifted heights miss the prescribed
joint phase. The endpoint is included and the initial label is omitted. -/
def shortcutRunPhaseExceptions (n r p q : ℕ) : Finset ℕ :=
  (Icc 1 r).filter fun j => ¬ 3^p * 2^(q+1) ∣ shortcutStep^[j] n + 1

/-- Only the first and last offsets of a rise can miss the joint phase. -/
theorem shortcutRunPhaseExceptions_card_le {n r p q : ℕ}
    (ho : AllOddShortcutPrefix (r+1) n) :
    (shortcutRunPhaseExceptions n r p q).card ≤ p-1+q := by
  have hsub : shortcutRunPhaseExceptions n r p q ⊆ Ico 1 p ∪ Ioc (r-q) r := by
    intro j hj
    have h := mem_filter.mp hj
    have hj' := mem_Icc.mp h.1
    rw [mem_union, mem_Ico, mem_Ioc]
    by_cases hp : p ≤ j
    · right
      refine ⟨?_, hj'.2⟩
      by_contra hn
      exact h.2 (shortcutRun_jointPhase_of_interior ho hp (by omega))
    · exact Or.inl ⟨hj'.1, by omega⟩
  calc
    _ ≤ (Ico 1 p ∪ Ioc (r-q) r).card := card_le_card hsub
    _ ≤ (Ico 1 p).card + (Ioc (r-q) r).card := card_union_le _ _
    _ ≤ p-1+q := by rw [Nat.card_Ico, Nat.card_Ioc]; omega

/-- Each exceptional arrival may carry at most one increment of size B.
This applies to increments of the capped logarithmic running maximum. -/
theorem shortcutRunPhaseExceptions_weight_le {n r p q : ℕ}
    (ho : AllOddShortcutPrefix (r+1) n) (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j ∈ shortcutRunPhaseExceptions n r p q, w j ≤ B) :
    (∑ j ∈ shortcutRunPhaseExceptions n r p q, w j) ≤ ((p-1+q : ℕ) : ℝ) * B := by
  calc
    _ ≤ ∑ _j ∈ shortcutRunPhaseExceptions n r p q, B := sum_le_sum hw
    _ = ((shortcutRunPhaseExceptions n r p q).card : ℝ) * B := by
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast (shortcutRunPhaseExceptions_card_le (p := p) (q := q) ho)) hB

/-- A non-one gap preserving the shifted ternary phase requires a division
exponent at least one plus the full ternary order. -/
theorem shortcutOddGap_phaseRetention_forces_division {x y p e : ℕ}
    (hp : 0 < p) (he : 1 < e) (hy : 0 < y) (ha : 2^e * y = 3*x+1)
    (hx₃ : 3^(p-1) ∣ x+1) (hy₃ : 3^p ∣ y+1) :
    2*3^(p-1) ∣ e-1 ∧ 2^(1+2*3^(p-1)) ≤ 3*x+1 := by
  have hpx : 3^p ∣ 3*(x+1) := by
    have heq : (3:ℕ)^p = 3*3^(p-1) := by
      calc
        _ = 3^(p-1+1) := congrArg (fun j : ℕ => (3:ℕ)^j) (by omega)
        _ = _ := by rw [pow_succ, mul_comm]
    rw [heq]
    exact mul_dvd_mul_left _ hx₃
  have hpy : 3^p ∣ 2^e*(y+1) := dvd_mul_of_dvd_right hy₃ _
  have hd := Nat.dvd_sub hpy hpx
  have hsub : 2^e*(y+1)-3*(x+1) = 2^e-2 := by
    rw [Nat.mul_add, Nat.mul_one, ha]
    omega
  rw [hsub] at hd
  have hpow : (2:ℕ)^e = 2*2^(e-1) := by
    calc
      _ = 2^(e-1+1) := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
      _ = _ := by rw [pow_succ, mul_comm]
  have hdiff : (2:ℕ)^e-2 = 2*(2^(e-1)-1) := by
    rw [hpow]
    omega
  rw [hdiff] at hd
  have hcop : Nat.Coprime (3^p) 2 := (show Nat.Coprime 3 2 by decide).pow_left p
  have ho := two_mul_three_pow_pred_dvd_of_three_pow_dvd_two_pow_sub_one hp
    (show 0 < e-1 by omega) (hcop.dvd_of_dvd_mul_left hd)
  refine ⟨ho, ?_⟩
  have hle := Nat.le_of_dvd (show 0 < e-1 by omega) ho
  rw [← ha]
  exact (Nat.pow_le_pow_right (by decide) (show 1+2*3^(p-1) ≤ e by omega)).trans
    (Nat.le_mul_of_pos_right _ hy)

#print axioms shortcutRun_jointPhase_of_interior
#print axioms shortcutRunPhaseExceptions_card_le
#print axioms shortcutRunPhaseExceptions_weight_le
#print axioms shortcutOddGap_phaseRetention_forces_division

end CollatzConjecture
