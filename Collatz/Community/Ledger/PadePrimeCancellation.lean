import Collatz.Community.Ledger.PadeAdjacentSwitch
import Collatz.Community.Ledger.PadePrimeCells

/-!
The coefficient-divisor step of rStation Collatz paper 277, section 1.
Original Padé/prime-cell argument: cassian_mahler / Arden Vael; independent
analytic audit: Sven Ullrich, Principia n-a2b70ebbcf.

This imports the coefficient core of PadePrimeCells (Principia n-a4d42b92f3)
and proves its uniform cell, adjacent-degree, finite product and actual P/Q
evaluation adapters. Explicit Chebyshev bounds and analytic growth are not assumed.
The two adjacent pairs must each satisfy the floor-defect condition.
-/
namespace CollatzConjecture.PadePrimeCancellation
open Finset

/-! The coefficient core is imported from PadePrimeCells (n-a4d42b92f3).
These private wrappers only translate c=N-p-1 into the source notation. -/
private theorem numerator_coefficient_dvd {ell N p q : ℕ} (hell : ell.Prime)
    (hp : p < N)
    (hdefect : p/ell + q/ell + (N-p-1)/ell + 2 ≤ (N+q)/ell)
    {j : ℕ} (hj : j ≤ p) :
    ell ∣ (p+q-j).choose q * (N+q).choose j := by
  have hsum : p+q+(N-p-1)+1 = N+q := by omega
  have h := PadePrimeCells.numerator_coefficient_dvd (c:=N-p-1) hell hj (by rwa [hsum])
  simpa only [hsum] using h

private theorem denominator_coefficient_dvd {ell N p q : ℕ} (hell : ell.Prime)
    (hp : p < N)
    (hdefect : p/ell + q/ell + (N-p-1)/ell + 2 ≤ (N+q)/ell)
    {j : ℕ} (hj : j ≤ q) :
    ell ∣ (p+q-j).choose p * (N-p-1+j).choose j := by
  have hsum : p+q+(N-p-1)+1 = N+q := by omega
  exact PadePrimeCells.denominator_coefficient_dvd (c:=N-p-1) hell hj (by rwa [hsum])

/-- The finite cell's common quotient bounds imply the defect for both adjacent pairs. -/
theorem cell_defects {ell N p q A B C : ℕ} (hp : p+1 < N)
    (hA : (p+1)/ell ≤ A) (hB : q/ell ≤ B)
    (hC : (N-p-1)/ell ≤ C) (hupper : A+B+C+2 ≤ (N+q)/ell) :
    (p/ell + q/ell + (N-p-1)/ell + 2 ≤ (N+q)/ell) ∧
    ((p+1)/ell + q/ell + (N-(p+1)-1)/ell + 2 ≤ (N+q)/ell) := by
  have hpdiv : p/ell ≤ (p+1)/ell := Nat.div_le_div_right (by omega)
  have hC' : (N-(p+1)-1)/ell ≤ (N-p-1)/ell :=
    Nat.div_le_div_right (by omega)
  omega

/-- The cell supplies a divisor of all four adjacent coefficient families. -/
theorem cell_adjacent_coefficients {ell N p q A B C : ℕ} (hell : ell.Prime)
    (hp : p+1 < N) (hA : (p+1)/ell ≤ A) (hB : q/ell ≤ B)
    (hC : (N-p-1)/ell ≤ C) (hupper : A+B+C+2 ≤ (N+q)/ell) :
    (∀ j ≤ p, ell ∣ (p+q-j).choose q * (N+q).choose j) ∧
    (∀ j ≤ q, ell ∣ (p+q-j).choose p * (N-p-1+j).choose j) ∧
    (∀ j ≤ p+1, ell ∣ (p+1+q-j).choose q * (N+q).choose j) ∧
    (∀ j ≤ q, ell ∣ (p+1+q-j).choose (p+1) * (N-(p+1)-1+j).choose j) := by
  obtain ⟨hd0, hd1⟩ := cell_defects hp hA hB hC hupper
  exact ⟨fun _ hj => numerator_coefficient_dvd hell (by omega) hd0 hj,
    fun _ hj => denominator_coefficient_dvd hell (by omega) hd0 hj,
    fun _ hj => numerator_coefficient_dvd hell hp hd1 hj,
    fun _ hj => denominator_coefficient_dvd hell hp hd1 hj⟩

/-- Coefficient cancellation applies to the actual signed numerator at every integer argument. -/
theorem prime_dvd_numerator {ell N p q : ℕ} (hell : ell.Prime)
    (hp : p < N)
    (hdefect : p/ell + q/ell + (N-p-1)/ell + 2 ≤ (N+q)/ell) (z : ℤ) :
    (ell : ℤ) ∣ PadeAdjacentSwitch.numerator N p q z := by
  unfold PadeAdjacentSwitch.numerator
  apply Finset.dvd_sum
  intro j hj
  have h := numerator_coefficient_dvd hell hp hdefect (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz : (ell : ℤ) ∣ ((p+q-j).choose q : ℤ) * ((N+q).choose j : ℤ) := by
    exact_mod_cast h
  convert dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hz (z^j)) ((-1 : ℤ)^j) using 1
  ring

/-- The denominator has the same uniform coefficient divisor. -/
theorem prime_dvd_denominator {ell N p q : ℕ} (hell : ell.Prime)
    (hp : p < N)
    (hdefect : p/ell + q/ell + (N-p-1)/ell + 2 ≤ (N+q)/ell) (z : ℤ) :
    (ell : ℤ) ∣ PadeAdjacentSwitch.denominator N p q z := by
  unfold PadeAdjacentSwitch.denominator
  apply Finset.dvd_sum
  intro j hj
  have h := denominator_coefficient_dvd hell hp hdefect (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz : (ell : ℤ) ∣ ((p+q-j).choose p : ℤ) * ((N-p-1+j).choose j : ℤ) := by
    exact_mod_cast h
  exact dvd_mul_of_dvd_left hz _

/-- Distinct primes each dividing an integer give the squarefree product divisor. -/
theorem prime_product_dvd (S : Finset ℕ) (hS : ∀ ell ∈ S, ell.Prime)
    {x : ℤ} (hx : ∀ ell ∈ S, (ell : ℤ) ∣ x) :
    ((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ x := by
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact Int.isCoprime_iff_nat_coprime.mpr
      ((Nat.coprime_primes (hS a ha) (hS b hb)).mpr hab)
  · exact hx

/-- A complete prime-cell list supplies D for both actual adjacent Padé pairs. -/
theorem common_prime_product {N p q : ℕ} (hp : p+1 < N)
    (S : Finset ℕ) (hS : ∀ ell ∈ S, ell.Prime)
    (hdefect : ∀ ell ∈ S,
      p/ell + q/ell + (N-p-1)/ell + 2 ≤ (N+q)/ell)
    (hdefect' : ∀ ell ∈ S,
      (p+1)/ell + q/ell + (N-(p+1)-1)/ell + 2 ≤ (N+q)/ell) (z : ℤ) :
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.numerator N p q z) ∧
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.denominator N p q z) ∧
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.numerator N (p+1) q z) ∧
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.denominator N (p+1) q z) := by
  exact ⟨prime_product_dvd S hS (fun ell h => prime_dvd_numerator (hS ell h) (by omega) (hdefect ell h) z),
    prime_product_dvd S hS (fun ell h => prime_dvd_denominator (hS ell h) (by omega) (hdefect ell h) z),
    prime_product_dvd S hS (fun ell h => prime_dvd_numerator (hS ell h) hp (hdefect' ell h) z),
    prime_product_dvd S hS (fun ell h => prime_dvd_denominator (hS ell h) hp (hdefect' ell h) z)⟩

/-- The common cancellation divisor contains neither two nor three. -/
theorem prime_product_coprime_six (S : Finset ℕ)
    (hS : ∀ ell ∈ S, ell.Prime) (hlarge : ∀ ell ∈ S, 5 ≤ ell) :
    (∏ ell ∈ S, ell).Coprime 6 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro ell h
  have h2 := (Nat.coprime_primes (hS ell h) Nat.prime_two).mpr (by have := hlarge ell h; omega)
  have h3 := (Nat.coprime_primes (hS ell h) Nat.prime_three).mpr (by have := hlarge ell h; omega)
  exact h2.mul_right h3

noncomputable section

/-- The exact lower endpoint used by the paper's prime cells. -/
def cellLower (a b : ℝ) (nstar A B C : ℕ) : ℝ :=
  max ((a+1/(nstar:ℝ))/((A:ℝ)+1))
    (max (b/((B:ℝ)+1)) ((1-a)/((C:ℝ)+1)))

/-- The exact upper endpoint, including the floor-error margin. -/
def cellUpper (_a b : ℝ) (nstar A B C : ℕ) : ℝ :=
  (1+b-1/(nstar:ℝ))/((A:ℝ)+(B:ℝ)+(C:ℝ)+2)

private theorem quotient_le_of_cast_lt {n ell A : ℕ} (hell : 0 < ell)
    (h : (n:ℝ) < ((A:ℝ)+1)*(ell:ℝ)) : n/ell ≤ A := by
  have hn : n < (A+1)*ell := by exact_mod_cast h
  have hq := (Nat.div_lt_iff_lt_mul hell).mpr hn
  omega

/-- Primitive real endpoint inequalities imply every quotient bound needed by both pairs. -/
theorem quotient_bounds_of_endpoints {a b : ℝ} {nstar N p q ell A B C : ℕ}
    (hnstar : 0 < nstar) (hN : nstar ≤ N) (hell : 0 < ell) (hp : p < N)
    (hp0 : (p:ℝ) ≤ a*N) (hp1 : a*N < (p:ℝ)+1)
    (hq0 : (q:ℝ) ≤ b*N) (hq1 : b*N < (q:ℝ)+1)
    (hA : (a+1/(nstar:ℝ))*N < ((A:ℝ)+1)*ell)
    (hB : b*N < ((B:ℝ)+1)*ell)
    (hC : (1-a)*N < ((C:ℝ)+1)*ell)
    (hU : ((A:ℝ)+(B:ℝ)+(C:ℝ)+2)*ell ≤ (1+b-1/(nstar:ℝ))*N) :
    (p+1)/ell ≤ A ∧ q/ell ≤ B ∧ (N-p-1)/ell ≤ C ∧
      A+B+C+2 ≤ (N+q)/ell := by
  have hnstarR : (0:ℝ) < nstar := by exact_mod_cast hnstar
  have hNR : (nstar:ℝ) ≤ N := by exact_mod_cast hN
  have hmargin : (1:ℝ) ≤ (1/(nstar:ℝ))*N := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hnstarR).mpr (by simpa using hNR)
  have hM : ((N-p-1:ℕ):ℝ) = (N:ℝ)-p-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N-p), Nat.cast_sub (by omega : p ≤ N)]
    norm_num
  refine ⟨quotient_le_of_cast_lt hell ?_, quotient_le_of_cast_lt hell (hq0.trans_lt hB),
    quotient_le_of_cast_lt hell ?_, ?_⟩
  · push_cast
    nlinarith
  · rw [hM]
    nlinarith
  · apply (Nat.le_div_iff_mul_le hell).mpr
    have h : ((A:ℝ)+(B:ℝ)+(C:ℝ)+2)*ell ≤ (N:ℝ)+q := by nlinarith
    exact_mod_cast h

/-- A closed-right/open-left prime cell has the advertised floor bounds.
The margin 1/nstar works uniformly for every N>=nstar. -/
theorem cell_quotient_bounds {a b : ℝ} {nstar N p q ell A B C : ℕ}
    (hnstar : 0 < nstar) (hN : nstar ≤ N) (hell : 0 < ell) (hp : p < N)
    (hp0 : (p:ℝ) ≤ a*N) (hp1 : a*N < (p:ℝ)+1)
    (hq0 : (q:ℝ) ≤ b*N) (hq1 : b*N < (q:ℝ)+1)
    (hleft : cellLower a b nstar A B C * N < ell)
    (hright : (ell:ℝ) ≤ cellUpper a b nstar A B C * N) :
    (p+1)/ell ≤ A ∧ q/ell ≤ B ∧ (N-p-1)/ell ≤ C ∧
      A+B+C+2 ≤ (N+q)/ell := by
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hA0 : (0:ℝ) < (A:ℝ)+1 := by positivity
  have hB0 : (0:ℝ) < (B:ℝ)+1 := by positivity
  have hC0 : (0:ℝ) < (C:ℝ)+1 := by positivity
  have hU0 : (0:ℝ) < (A:ℝ)+(B:ℝ)+(C:ℝ)+2 := by positivity
  have hAlow : (a+1/(nstar:ℝ))/((A:ℝ)+1) ≤ cellLower a b nstar A B C := le_max_left _ _
  have hBlow : b/((B:ℝ)+1) ≤ cellLower a b nstar A B C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hClow : (1-a)/((C:ℝ)+1) ≤ cellLower a b nstar A B C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hA := (mul_le_mul_of_nonneg_right hAlow hN0).trans_lt hleft
  have hB := (mul_le_mul_of_nonneg_right hBlow hN0).trans_lt hleft
  have hC := (mul_le_mul_of_nonneg_right hClow hN0).trans_lt hleft
  rw [div_mul_eq_mul_div] at hA hB hC
  have hA' := (div_lt_iff₀ hA0).mp hA
  have hB' := (div_lt_iff₀ hB0).mp hB
  have hC' := (div_lt_iff₀ hC0).mp hC
  unfold cellUpper at hright
  rw [div_mul_eq_mul_div] at hright
  have hU := (le_div_iff₀ hU0).mp hright
  apply quotient_bounds_of_endpoints hnstar hN hell hp hp0 hp1 hq0 hq1
  · nlinarith only [hA']
  · nlinarith only [hB']
  · nlinarith only [hC']
  · nlinarith only [hU]

/-- Membership in one prime cell proves divisibility of all adjacent coefficients. -/
theorem cell_divides_adjacent {a b : ℝ} {nstar N p q ell A B C : ℕ}
    (hnstar : 0 < nstar) (hN : nstar ≤ N) (hell : ell.Prime) (hp : p+1 < N)
    (hp0 : (p:ℝ) ≤ a*N) (hp1 : a*N < (p:ℝ)+1)
    (hq0 : (q:ℝ) ≤ b*N) (hq1 : b*N < (q:ℝ)+1)
    (hleft : cellLower a b nstar A B C * N < ell)
    (hright : (ell:ℝ) ≤ cellUpper a b nstar A B C * N) :
    (∀ j ≤ p, ell ∣ (p+q-j).choose q * (N+q).choose j) ∧
    (∀ j ≤ q, ell ∣ (p+q-j).choose p * (N-p-1+j).choose j) ∧
    (∀ j ≤ p+1, ell ∣ (p+1+q-j).choose q * (N+q).choose j) ∧
    (∀ j ≤ q, ell ∣ (p+1+q-j).choose (p+1) * (N-(p+1)-1+j).choose j) := by
  obtain ⟨hA,hB,hC,hU⟩ := cell_quotient_bounds hnstar hN hell.pos (by omega) hp0 hp1 hq0 hq1 hleft hright
  exact cell_adjacent_coefficients hell hp hA hB hC hU

/-- The paper's degree margin guarantees a valid adjacent numerator degree at every scale. -/
theorem adjacent_degree_of_margin {a : ℝ} {nstar N p : ℕ}
    (hnstar : 0 < nstar) (hN : nstar ≤ N)
    (hp0 : (p:ℝ) ≤ a*N) (hmargin : (2:ℝ) ≤ (1-a)*nstar) : p+1 < N := by
  have hnstarR : (0:ℝ) < nstar := by exact_mod_cast hnstar
  have hNR : (nstar:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 ≤ 1-a := by
    by_contra h
    have hmul := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge h)) hnstarR.le
    linarith
  have hmarginN := hmargin.trans (mul_le_mul_of_nonneg_left hNR hpos)
  have hpN : (p:ℝ)+1 < N := by nlinarith
  exact_mod_cast hpN

/-- A cell's lower endpoint keeps every prime in it away from two and three. -/
theorem cell_prime_ge_five {a b : ℝ} {nstar N ell A B C : ℕ}
    (hnstar : 0 < nstar) (hN : nstar ≤ N)
    (hlower : (5:ℝ) ≤ cellLower a b nstar A B C * nstar)
    (hleft : cellLower a b nstar A B C * N < ell) : 5 ≤ ell := by
  have hnstarR : (0:ℝ) < nstar := by exact_mod_cast hnstar
  have hNR : (nstar:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 ≤ cellLower a b nstar A B C := by
    by_contra h
    have hmul := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge h)) hnstarR.le
    linarith
  have hscale := mul_le_mul_of_nonneg_left hNR hpos
  have h : (5:ℝ) ≤ ell := (hlower.trans hscale).trans hleft.le
  exact_mod_cast h

/-- Complete cancellation input for the paper's actual floor-defined degrees.
Each prime may come from any listed cell; a Finset avoids double-counting
overlapping cells. Disjointness is needed separately for an additive log saving. -/
theorem common_prime_product_of_cells {a b : ℝ} {nstar N p q : ℕ}
    (hnstar : 0 < nstar) (hN : nstar ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpdef : p = ⌊a*(N:ℝ)⌋₊) (hqdef : q = ⌊b*(N:ℝ)⌋₊)
    (hdegree : (2:ℝ) ≤ (1-a)*nstar)
    (S : Finset ℕ) (hS : ∀ ell ∈ S, ell.Prime)
    (hcells : ∀ ell ∈ S, ∃ A B C : ℕ,
      (5:ℝ) ≤ cellLower a b nstar A B C * nstar ∧
      cellLower a b nstar A B C * N < ell ∧
      (ell:ℝ) ≤ cellUpper a b nstar A B C * N) (z : ℤ) :
    0 < (∏ ell ∈ S, ell) ∧ (∏ ell ∈ S, ell).Coprime 6 ∧
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.numerator N p q z) ∧
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.denominator N p q z) ∧
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.numerator N (p+1) q z) ∧
    (((∏ ell ∈ S, ell : ℕ) : ℤ) ∣ PadeAdjacentSwitch.denominator N (p+1) q z) := by
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hp0 : (p:ℝ) ≤ a*N := by rw [hpdef]; exact Nat.floor_le (mul_nonneg ha hN0)
  have hp1 : a*N < (p:ℝ)+1 := by rw [hpdef]; exact Nat.lt_floor_add_one _
  have hq0 : (q:ℝ) ≤ b*N := by rw [hqdef]; exact Nat.floor_le (mul_nonneg hb hN0)
  have hq1 : b*N < (q:ℝ)+1 := by rw [hqdef]; exact Nat.lt_floor_add_one _
  have hp := adjacent_degree_of_margin hnstar hN hp0 hdegree
  have hboth (ell : ℕ) (hell : ell ∈ S) :
      (p/ell + q/ell + (N-p-1)/ell + 2 ≤ (N+q)/ell) ∧
      ((p+1)/ell + q/ell + (N-(p+1)-1)/ell + 2 ≤ (N+q)/ell) := by
    obtain ⟨A,B,C,_,hleft,hright⟩ := hcells ell hell
    obtain ⟨hA,hB,hC,hU⟩ := cell_quotient_bounds hnstar hN (hS ell hell).pos
      (by omega) hp0 hp1 hq0 hq1 hleft hright
    exact cell_defects hp hA hB hC hU
  have hlarge (ell : ℕ) (hell : ell ∈ S) : 5 ≤ ell := by
    obtain ⟨A,B,C,hlower,hleft,_⟩ := hcells ell hell
    exact cell_prime_ge_five hnstar hN hlower hleft
  obtain ⟨hP,hQ,hP',hQ'⟩ := common_prime_product hp S hS
    (fun ell h => (hboth ell h).1) (fun ell h => (hboth ell h).2) z
  exact ⟨Finset.prod_pos (fun ell h => (hS ell h).pos),
    prime_product_coprime_six S hS hlarge, hP,hQ,hP',hQ'⟩

/-- Dividing by D preserves either place's prime-power divisibility. -/
theorem prime_power_survives_cancellation {D base : ℕ} {F : ℤ}
    (hcop : D.Coprime 6) (hbase : base ∣ 6) (hD : (D:ℤ) ∣ F)
    (k : ℕ) (hpower : (base:ℤ)^k ∣ F) : (base:ℤ)^k ∣ F/(D:ℤ) := by
  have hnat : (base^k).Coprime D := ((hcop.of_dvd_right hbase).pow_right k).symm
  have hint : IsCoprime ((base:ℤ)^k) (D:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hnat
  have hfactor : (D:ℤ)*(F/(D:ℤ)) = F := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel hD
  apply hint.dvd_of_dvd_mul_left
  rwa [hfactor]

/-- The nonzero reduced form has the required integer size at either place. -/
theorem reduced_form_abs_lower_bound {D base : ℕ} {F : ℤ}
    (hcop : D.Coprime 6) (hbase : base ∣ 6) (hD : (D:ℤ) ∣ F) (hne : F ≠ 0)
    (k : ℕ) (hpower : (base:ℤ)^k ∣ F) : (base:ℤ)^k ≤ |F/(D:ℤ)| := by
  have hquot : F/(D:ℤ) ≠ 0 := by
    intro hz
    apply hne
    rw [← Int.ediv_mul_cancel hD, hz, zero_mul]
  exact Int.le_abs_of_dvd hquot (prime_power_survives_cancellation hcop hbase hD k hpower)

/-- One pair's condition cannot silently be transferred to its adjacent degree. -/
theorem one_defect_is_not_enough :
    (4/5 + 4/5 + (9-4-1)/5 + 2 ≤ (9+4)/5) ∧
    ¬(5 ∣ (5+4).choose 4 * (9+4).choose 0) := by decide

/-- Weakening the required defect from two to one is invalid. -/
theorem defect_one_not_enough :
    (1/3 + 1/3 + (3-1-1)/3 + 1 ≤ (3+1)/3) ∧
    ¬(3 ∣ (1+1).choose 1 * (3+1).choose 0) := by decide

/-- The cell's left endpoint must stay strict, even for a nonempty interval. -/
theorem closed_left_endpoint_is_unsound :
    cellLower (4/7) (5/7) 7 0 0 0 * 7 = (5:ℝ) ∧
    cellUpper (4/7) (5/7) 7 0 0 0 * 7 = (11/2:ℝ) ∧
    ¬(5 ∣ (4+5).choose 5 * (7+5).choose 0) := by
  norm_num [cellLower,cellUpper]
  decide

#print axioms numerator_coefficient_dvd
#print axioms denominator_coefficient_dvd
#print axioms cell_adjacent_coefficients
#print axioms common_prime_product
#print axioms prime_product_coprime_six
#print axioms cell_divides_adjacent
#print axioms common_prime_product_of_cells
#print axioms reduced_form_abs_lower_bound
#print axioms one_defect_is_not_enough
#print axioms defect_one_not_enough
#print axioms closed_left_endpoint_is_unsound
end
end CollatzConjecture.PadePrimeCancellation



/-!
Exact rational geometry of the original paper277 unrestricted-forward third
tier. Geometry checks do not assert the Chebyshev saving or Padé size rates.
Original data/mathematics: cassian_mahler / Arden Vael, CC-BY-4.0.
-/
namespace CollatzConjecture.PadePrimeGeometry
open PadePrimeCancellation

structure Cell where
  A : ℕ
  B : ℕ
  C : ℕ
  deriving DecidableEq, Repr

structure Row where
  a : ℚ
  b : ℚ
  cells : List Cell
  deriving DecidableEq, Repr

def nstar : ℕ := 625000000

def lowerQ (r : Row) (c : Cell) : ℚ :=
  max ((r.a+1/(nstar:ℚ))/((c.A:ℚ)+1))
    (max (r.b/((c.B:ℚ)+1)) ((1-r.a)/((c.C:ℚ)+1)))

def upperQ (r : Row) (c : Cell) : ℚ :=
  (1+r.b-1/(nstar:ℚ))/((c.A:ℚ)+(c.B:ℚ)+(c.C:ℚ)+2)

def checkCells (r : Row) : ℚ → List Cell → Bool
  | _, [] => true
  | previous, c::rest =>
      decide (previous ≤ lowerQ r c ∧ lowerQ r c < upperQ r c ∧
        5 ≤ lowerQ r c * nstar) && checkCells r (upperQ r c) rest

def checkRow (r : Row) : Bool :=
  decide (0 ≤ r.a ∧ 0 ≤ r.b ∧ r.b ≤ 3 ∧ 2 ≤ (1-r.a)*nstar ∧
    1 ≤ r.a*nstar ∧ 1 ≤ r.b*nstar) && checkCells r 0 r.cells

theorem checkCells_sound {r : Row} {previous : ℚ} {cs : List Cell}
    (h : checkCells r previous cs = true) {c : Cell} (hc : c ∈ cs) :
    previous ≤ lowerQ r c ∧ lowerQ r c < upperQ r c ∧ 5 ≤ lowerQ r c*nstar := by
  induction cs generalizing previous with
  | nil => simp at hc
  | cons d ds ih =>
    simp only [checkCells, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hc with he | ht
    · subst c
      exact h.1
    · obtain ⟨hprev,hrange,hlower⟩ := ih h.2 ht
      exact ⟨h.1.1.trans (h.1.2.1.le.trans hprev),hrange,hlower⟩

theorem checkCells_disjoint {r : Row} {previous : ℚ} {cs : List Cell}
    (h : checkCells r previous cs = true) :
    cs.Pairwise (fun c d => upperQ r c ≤ lowerQ r d) := by
  induction cs generalizing previous with
  | nil => simp
  | cons d ds ih =>
    simp only [checkCells, Bool.and_eq_true, decide_eq_true_eq] at h
    apply List.pairwise_cons.mpr
    exact ⟨fun c hc => (checkCells_sound h.2 hc).1, ih h.2⟩

theorem lowerQ_cast (r : Row) (c : Cell) :
    ((lowerQ r c:ℚ):ℝ) = cellLower r.a r.b nstar c.A c.B c.C := by
  simp [lowerQ,cellLower]

theorem upperQ_cast (r : Row) (c : Cell) :
    ((upperQ r c:ℚ):ℝ) = cellUpper r.a r.b nstar c.A c.B c.C := by
  simp [upperQ,cellUpper]

theorem row_guards {r : Row} (h : checkRow r = true) :
    (0:ℝ) ≤ r.a ∧ (0:ℝ) ≤ r.b ∧ (r.b:ℝ) ≤ 3 ∧
    (2:ℝ) ≤ (1-(r.a:ℝ))*nstar := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hb3,hdegree,_,_⟩ := h.1
  exact_mod_cast (show 0 ≤ r.a ∧ 0 ≤ r.b ∧ r.b ≤ 3 ∧ 2 ≤ (1-r.a)*nstar from
    ⟨ha,hb,hb3,hdegree⟩)

theorem degree_domain {r : Row} (h : checkRow r = true) {N : ℕ} (hN : nstar ≤ N) :
    1 ≤ ⌊(r.a:ℝ)*(N:ℝ)⌋₊ ∧ 1 ≤ ⌊(r.b:ℝ)*(N:ℝ)⌋₊ ∧
      ⌊(r.a:ℝ)*(N:ℝ)⌋₊+1 < N := by
  obtain ⟨ha,hb,_,hd⟩ := row_guards h
  have hg := h
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨_,_,_,_,han,hbn⟩ := hg.1
  have haR : (1:ℝ) ≤ (r.a:ℝ)*nstar := by exact_mod_cast han
  have hbR : (1:ℝ) ≤ (r.b:ℝ)*nstar := by exact_mod_cast hbn
  have hNR : (nstar:ℝ) ≤ N := by exact_mod_cast hN
  have haN := haR.trans (mul_le_mul_of_nonneg_left hNR ha)
  have hbN := hbR.trans (mul_le_mul_of_nonneg_left hNR hb)
  have hp0 : (⌊(r.a:ℝ)*(N:ℝ)⌋₊:ℝ) ≤ (r.a:ℝ)*N :=
    Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _))
  have hp1 := Nat.lt_floor_add_one ((r.a:ℝ)*(N:ℝ))
  have hq1 := Nat.lt_floor_add_one ((r.b:ℝ)*(N:ℝ))
  have hpPos : 0 < ⌊(r.a:ℝ)*(N:ℝ)⌋₊ := by
    exact_mod_cast (show (0:ℝ) < (⌊(r.a:ℝ)*(N:ℝ)⌋₊:ℝ) by linarith)
  have hqPos : 0 < ⌊(r.b:ℝ)*(N:ℝ)⌋₊ := by
    exact_mod_cast (show (0:ℝ) < (⌊(r.b:ℝ)*(N:ℝ)⌋₊:ℝ) by linarith)
  exact ⟨hpPos,hqPos,adjacent_degree_of_margin (by decide : 0 < nstar) hN hp0 hd⟩

theorem row_cell_guards {r : Row} (h : checkRow r = true) {c : Cell} (hc : c ∈ r.cells) :
    (5:ℝ) ≤ cellLower r.a r.b nstar c.A c.B c.C*nstar ∧
    cellLower r.a r.b nstar c.A c.B c.C < cellUpper r.a r.b nstar c.A c.B c.C := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs := checkCells_sound h.2 hc
  rw [←lowerQ_cast,←upperQ_cast]
  exact_mod_cast (show 5 ≤ lowerQ r c*nstar ∧ lowerQ r c < upperQ r c from ⟨hs.2.2,hs.2.1⟩)

theorem upperQ_le_two {r : Row} (h : checkRow r = true) (c : Cell) : upperQ r c ≤ 2 := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,_,hb,_⟩ := h.1
  unfold upperQ
  apply (div_le_iff₀ (by positivity : (0:ℚ) < (c.A:ℚ)+(c.B:ℚ)+(c.C:ℚ)+2)).mpr
  have hA : (0:ℚ) ≤ c.A := Nat.cast_nonneg _
  have hB : (0:ℚ) ≤ c.B := Nat.cast_nonneg _
  have hC : (0:ℚ) ≤ c.C := Nat.cast_nonneg _
  have he : (0:ℚ) ≤ 1/(nstar:ℚ) := by positivity
  nlinarith

/-- A finite, exact definition of ALL primes in this row's cells at scale N.
The 2N bound loses none, by upperQ_le_two. No enumeration of this set is
needed by the uniform theorem. -/
def primeSet (r : Row) (N : ℕ) : Finset ℕ :=
  (Finset.range (2*N+1)).filter fun ell => ell.Prime ∧
    ∃ c ∈ r.cells, lowerQ r c*N < ell ∧ (ell:ℚ) ≤ upperQ r c*N

theorem mem_primeSet_iff {r : Row} (h : checkRow r = true) (N ell : ℕ) :
    ell ∈ primeSet r N ↔ ell.Prime ∧
      ∃ c ∈ r.cells, lowerQ r c*N < ell ∧ (ell:ℚ) ≤ upperQ r c*N := by
  constructor
  · intro hm
    exact (Finset.mem_filter.mp hm).2
  · intro hm
    apply Finset.mem_filter.mpr
    refine ⟨?_,hm⟩
    obtain ⟨_,c,_,_,hupper⟩ := hm
    have hU := (upperQ_le_two h c)
    have hN0 : (0:ℚ) ≤ N := Nat.cast_nonneg _
    have hEll : (ell:ℚ) ≤ 2*N := hupper.trans (mul_le_mul_of_nonneg_right hU hN0)
    have hEllN : ell ≤ 2*N := by exact_mod_cast hEll
    exact Finset.mem_range.mpr (by omega)

def divisor (r : Row) (N : ℕ) : ℕ := ∏ ell ∈ primeSet r N, ell

def CancellationAt (r : Row) (N : ℕ) (z : ℤ) : Prop :=
  let p := ⌊(r.a:ℝ)*(N:ℝ)⌋₊
  let q := ⌊(r.b:ℝ)*(N:ℝ)⌋₊
  let D := divisor r N
  0 < D ∧ D.Coprime 6 ∧
    ((D:ℤ) ∣ PadeAdjacentSwitch.numerator N p q z) ∧
    ((D:ℤ) ∣ PadeAdjacentSwitch.denominator N p q z) ∧
    ((D:ℤ) ∣ PadeAdjacentSwitch.numerator N (p+1) q z) ∧
    ((D:ℤ) ∣ PadeAdjacentSwitch.denominator N (p+1) q z)

/-- Checking a row's finite geometry establishes its genuine uniform
integer cancellation divisor, with no assumed primes or floor defects. -/
theorem checked_row_cancellation {r : Row} (h : checkRow r = true)
    {N : ℕ} (hN : nstar ≤ N) (z : ℤ) : CancellationAt r N z := by
  obtain ⟨ha,hb,_,hd⟩ := row_guards h
  unfold CancellationAt divisor
  apply common_prime_product_of_cells (by decide : 0 < nstar) hN ha hb rfl rfl hd
  · intro ell hell
    exact ((mem_primeSet_iff h N ell).mp hell).1
  · intro ell hell
    obtain ⟨_,c,hc,hleft,hright⟩ := (mem_primeSet_iff h N ell).mp hell
    refine ⟨c.A,c.B,c.C,(row_cell_guards h hc).1,?_,?_⟩
    · rw [←lowerQ_cast]
      exact_mod_cast hleft
    · rw [←upperQ_cast]
      exact_mod_cast hright

set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- 104 distinct geometries shared by all 182 high-tier forward rate rows. -/
def geometries : List Row := [
  ⟨13/25, 13/25, [⟨20,20,19⟩, ⟨20,20,18⟩, ⟨19,19,18⟩, ⟨18,18,17⟩, ⟨17,17,16⟩, ⟨16,16,15⟩, ⟨15,15,14⟩, ⟨14,14,13⟩, ⟨13,13,12⟩, ⟨12,12,11⟩, ⟨11,11,11⟩, ⟨11,11,10⟩, ⟨10,10,10⟩, ⟨10,10,9⟩, ⟨9,9,9⟩, ⟨9,9,8⟩, ⟨8,8,8⟩, ⟨8,8,7⟩, ⟨7,7,7⟩, ⟨7,7,6⟩, ⟨6,6,6⟩, ⟨5,5,5⟩, ⟨4,4,4⟩, ⟨3,3,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨3/5, 2/5, [⟨23,15,15⟩, ⟨22,14,14⟩, ⟨21,14,14⟩, ⟨20,13,13⟩, ⟨19,12,12⟩, ⟨18,12,12⟩, ⟨17,11,11⟩, ⟨16,10,10⟩, ⟨15,10,10⟩, ⟨14,9,9⟩, ⟨13,8,8⟩, ⟨12,8,8⟩, ⟨11,7,7⟩, ⟨10,6,6⟩, ⟨9,6,6⟩, ⟨8,5,5⟩, ⟨7,4,4⟩, ⟨6,4,4⟩, ⟨5,3,3⟩, ⟨4,2,2⟩, ⟨3,2,2⟩, ⟨2,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 11/25, [⟨22,17,17⟩, ⟨21,16,16⟩, ⟨20,15,15⟩, ⟨19,15,15⟩, ⟨19,14,14⟩, ⟨18,14,14⟩, ⟨17,13,13⟩, ⟨16,12,12⟩, ⟨15,12,12⟩, ⟨15,11,11⟩, ⟨14,11,11⟩, ⟨13,10,10⟩, ⟨12,9,9⟩, ⟨11,8,8⟩, ⟨10,8,8⟩, ⟨10,7,7⟩, ⟨9,7,7⟩, ⟨8,6,6⟩, ⟨7,5,5⟩, ⟨6,4,4⟩, ⟨5,4,4⟩, ⟨5,3,3⟩, ⟨4,3,3⟩, ⟨3,2,2⟩, ⟨2,1,1⟩, ⟨1,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 12/25, [⟨20,18,18⟩, ⟨19,17,17⟩, ⟨18,17,17⟩, ⟨18,16,16⟩, ⟨17,16,16⟩, ⟨17,15,15⟩, ⟨16,15,15⟩, ⟨16,14,14⟩, ⟨15,14,14⟩, ⟨15,13,13⟩, ⟨14,13,13⟩, ⟨14,12,12⟩, ⟨13,12,12⟩, ⟨12,11,11⟩, ⟨11,10,10⟩, ⟨10,9,9⟩, ⟨9,8,8⟩, ⟨8,7,7⟩, ⟨7,6,6⟩, ⟨6,5,5⟩, ⟨5,5,5⟩, ⟨5,4,4⟩, ⟨4,4,4⟩, ⟨4,3,3⟩, ⟨3,3,3⟩, ⟨3,2,2⟩, ⟨2,2,2⟩, ⟨2,1,1⟩, ⟨1,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 11/25, [⟨20,17,19⟩, ⟨19,16,18⟩, ⟨18,15,17⟩, ⟨17,14,16⟩, ⟨16,14,15⟩, ⟨15,13,14⟩, ⟨14,12,13⟩, ⟨13,11,12⟩, ⟨12,10,11⟩, ⟨11,9,10⟩, ⟨10,8,9⟩, ⟨9,7,8⟩, ⟨7,6,7⟩, ⟨6,5,6⟩, ⟨5,4,5⟩, ⟨4,3,4⟩, ⟨3,3,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 2/5, [⟨21,15,16⟩, ⟨20,14,16⟩, ⟨18,13,14⟩, ⟨17,12,13⟩, ⟨16,11,12⟩, ⟨15,10,11⟩, ⟨14,10,11⟩, ⟨13,9,10⟩, ⟨12,8,9⟩, ⟨10,7,8⟩, ⟨9,6,7⟩, ⟨8,6,6⟩, ⟨7,5,5⟩, ⟨6,4,5⟩, ⟨4,3,3⟩, ⟨3,2,2⟩, ⟨2,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 2/5, [⟨20,15,18⟩, ⟨19,14,17⟩, ⟨18,14,17⟩, ⟨17,13,16⟩, ⟨16,12,15⟩, ⟨15,12,14⟩, ⟨14,11,13⟩, ⟨13,10,12⟩, ⟨12,9,11⟩, ⟨11,9,10⟩, ⟨11,8,10⟩, ⟨10,8,9⟩, ⟨9,7,8⟩, ⟨8,6,8⟩, ⟨8,6,7⟩, ⟨7,5,6⟩, ⟨6,4,5⟩, ⟨5,4,5⟩, ⟨4,3,4⟩, ⟨3,2,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 12/25, [⟨18,18,20⟩, ⟨17,17,19⟩, ⟨17,17,18⟩, ⟨16,16,18⟩, ⟨16,16,17⟩, ⟨15,15,17⟩, ⟨15,15,16⟩, ⟨14,14,16⟩, ⟨14,14,15⟩, ⟨13,13,15⟩, ⟨13,13,14⟩, ⟨12,12,14⟩, ⟨12,12,13⟩, ⟨11,11,12⟩, ⟨10,10,11⟩, ⟨9,9,10⟩, ⟨8,8,9⟩, ⟨7,7,8⟩, ⟨6,6,7⟩, ⟨5,5,6⟩, ⟨5,5,5⟩, ⟨4,4,5⟩, ⟨4,4,4⟩, ⟨3,3,4⟩, ⟨3,3,3⟩, ⟨2,2,3⟩, ⟨2,2,2⟩, ⟨1,1,2⟩, ⟨1,1,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 11/25, [⟨17,17,22⟩, ⟨16,16,21⟩, ⟨15,15,20⟩, ⟨15,15,19⟩, ⟨14,14,19⟩, ⟨14,14,18⟩, ⟨13,13,17⟩, ⟨12,12,16⟩, ⟨12,12,15⟩, ⟨11,11,15⟩, ⟨11,11,14⟩, ⟨10,10,13⟩, ⟨9,9,12⟩, ⟨8,8,11⟩, ⟨8,8,10⟩, ⟨7,7,10⟩, ⟨7,7,9⟩, ⟨6,6,8⟩, ⟨5,5,7⟩, ⟨4,4,6⟩, ⟨4,4,5⟩, ⟨3,3,5⟩, ⟨3,3,4⟩, ⟨2,2,3⟩, ⟨1,1,2⟩, ⟨1,1,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 2/5, [⟨18,15,20⟩, ⟨17,14,19⟩, ⟨17,14,18⟩, ⟨16,13,17⟩, ⟨15,12,16⟩, ⟨14,12,15⟩, ⟨13,11,14⟩, ⟨12,10,13⟩, ⟨11,9,12⟩, ⟨10,9,11⟩, ⟨10,8,11⟩, ⟨9,8,10⟩, ⟨8,7,9⟩, ⟨8,6,8⟩, ⟨7,6,8⟩, ⟨6,5,7⟩, ⟨5,4,6⟩, ⟨5,4,5⟩, ⟨4,3,4⟩, ⟨3,2,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 2/5, [⟨16,15,21⟩, ⟨16,14,20⟩, ⟨14,13,18⟩, ⟨13,12,17⟩, ⟨12,11,16⟩, ⟨11,10,15⟩, ⟨11,10,14⟩, ⟨10,9,13⟩, ⟨9,8,12⟩, ⟨8,7,10⟩, ⟨7,6,9⟩, ⟨6,6,8⟩, ⟨5,5,7⟩, ⟨5,4,6⟩, ⟨3,3,4⟩, ⟨2,2,3⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 9/25, [⟨18,13,19⟩, ⟨17,12,18⟩, ⟨16,12,18⟩, ⟨16,12,17⟩, ⟨15,11,17⟩, ⟨15,11,16⟩, ⟨14,10,15⟩, ⟨13,10,14⟩, ⟨12,9,13⟩, ⟨11,8,12⟩, ⟨10,8,11⟩, ⟨10,7,11⟩, ⟨9,7,10⟩, ⟨9,6,9⟩, ⟨8,6,9⟩, ⟨7,5,8⟩, ⟨6,4,6⟩, ⟨5,3,5⟩, ⟨4,3,5⟩, ⟨4,3,4⟩, ⟨3,2,4⟩, ⟨3,2,3⟩, ⟨2,1,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 9/25, [⟨17,14,22⟩, ⟨16,13,21⟩, ⟨15,12,20⟩, ⟨15,12,19⟩, ⟨14,12,18⟩, ⟨14,11,18⟩, ⟨13,11,17⟩, ⟨13,10,16⟩, ⟨12,10,16⟩, ⟨11,9,15⟩, ⟨11,9,14⟩, ⟨10,8,13⟩, ⟨9,7,12⟩, ⟨9,7,11⟩, ⟨8,6,10⟩, ⟨7,6,9⟩, ⟨6,5,8⟩, ⟨5,4,7⟩, ⟨4,3,6⟩, ⟨4,3,5⟩, ⟨3,3,4⟩, ⟨3,2,4⟩, ⟨2,2,3⟩, ⟨2,1,2⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 2/5, [⟨15,15,23⟩, ⟨14,14,22⟩, ⟨14,14,21⟩, ⟨13,13,20⟩, ⟨12,12,19⟩, ⟨12,12,18⟩, ⟨11,11,17⟩, ⟨10,10,16⟩, ⟨10,10,15⟩, ⟨9,9,14⟩, ⟨8,8,13⟩, ⟨8,8,12⟩, ⟨7,7,11⟩, ⟨6,6,10⟩, ⟨6,6,9⟩, ⟨5,5,8⟩, ⟨4,4,7⟩, ⟨4,4,6⟩, ⟨3,3,5⟩, ⟨2,2,4⟩, ⟨2,2,3⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 9/25, [⟨15,14,23⟩, ⟨15,13,22⟩, ⟨14,12,21⟩, ⟨13,12,20⟩, ⟨13,11,19⟩, ⟨12,11,19⟩, ⟨12,11,18⟩, ⟨11,10,17⟩, ⟨10,9,16⟩, ⟨10,9,15⟩, ⟨9,8,14⟩, ⟨8,7,13⟩, ⟨8,7,12⟩, ⟨7,7,11⟩, ⟨7,6,11⟩, ⟨6,5,9⟩, ⟨5,5,8⟩, ⟨5,4,7⟩, ⟨4,3,6⟩, ⟨3,3,5⟩, ⟨3,2,4⟩, ⟨2,2,4⟩, ⟨2,2,3⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 9/25, [⟨14,14,25⟩, ⟨13,13,24⟩, ⟨12,12,23⟩, ⟨12,12,22⟩, ⟨11,11,21⟩, ⟨11,11,20⟩, ⟨10,10,19⟩, ⟨10,10,18⟩, ⟨9,9,17⟩, ⟨9,9,16⟩, ⟨8,8,15⟩, ⟨7,7,14⟩, ⟨7,7,13⟩, ⟨6,6,12⟩, ⟨6,6,11⟩, ⟨5,5,10⟩, ⟨5,5,9⟩, ⟨4,4,8⟩, ⟨3,3,7⟩, ⟨3,3,6⟩, ⟨2,2,5⟩, ⟨2,2,4⟩, ⟨1,1,3⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 8/25, [⟨14,12,25⟩, ⟨13,12,24⟩, ⟨13,11,23⟩, ⟨12,11,22⟩, ⟨12,10,21⟩, ⟨11,10,20⟩, ⟨11,9,19⟩, ⟨10,9,19⟩, ⟨10,9,18⟩, ⟨10,8,17⟩, ⟨9,8,17⟩, ⟨9,8,16⟩, ⟨8,7,15⟩, ⟨7,6,13⟩, ⟨6,5,11⟩, ⟨5,4,9⟩, ⟨4,4,8⟩, ⟨4,3,7⟩, ⟨3,3,6⟩, ⟨3,2,5⟩, ⟨2,2,4⟩, ⟨2,1,3⟩, ⟨1,1,3⟩, ⟨1,1,2⟩, ⟨1,0,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨8/25, 8/25, [⟨12,12,27⟩, ⟨12,12,26⟩, ⟨11,11,25⟩, ⟨11,11,24⟩, ⟨10,10,23⟩, ⟨10,10,22⟩, ⟨9,9,21⟩, ⟨9,9,20⟩, ⟨8,8,19⟩, ⟨8,8,18⟩, ⟨7,7,16⟩, ⟨7,7,15⟩, ⟨6,6,14⟩, ⟨6,6,13⟩, ⟨5,5,12⟩, ⟨5,5,11⟩, ⟨4,4,10⟩, ⟨4,4,9⟩, ⟨3,3,8⟩, ⟨3,3,7⟩, ⟨2,2,6⟩, ⟨2,2,5⟩, ⟨1,1,4⟩, ⟨1,1,3⟩, ⟨0,0,2⟩, ⟨0,0,1⟩]⟩,
  ⟨7/25, 7/25, [⟨10,10,28⟩, ⟨10,10,27⟩, ⟨9,9,25⟩, ⟨9,9,24⟩, ⟨8,8,23⟩, ⟨8,8,22⟩, ⟨8,8,21⟩, ⟨7,7,20⟩, ⟨7,7,19⟩, ⟨6,6,17⟩, ⟨6,6,16⟩, ⟨5,5,15⟩, ⟨5,5,14⟩, ⟨4,4,12⟩, ⟨4,4,11⟩, ⟨3,3,10⟩, ⟨3,3,9⟩, ⟨2,2,7⟩, ⟨2,2,6⟩, ⟨1,1,5⟩, ⟨1,1,4⟩, ⟨1,1,3⟩, ⟨0,0,2⟩, ⟨0,0,1⟩]⟩,
  ⟨6/25, 6/25, [⟨9,9,30⟩, ⟨8,8,28⟩, ⟨8,8,27⟩, ⟨7,7,25⟩, ⟨7,7,24⟩, ⟨7,7,23⟩, ⟨6,6,22⟩, ⟨6,6,21⟩, ⟨6,6,20⟩, ⟨5,5,18⟩, ⟨5,5,17⟩, ⟨4,4,15⟩, ⟨4,4,14⟩, ⟨3,3,12⟩, ⟨3,3,11⟩, ⟨2,2,9⟩, ⟨2,2,8⟩, ⟨2,2,7⟩, ⟨1,1,6⟩, ⟨1,1,5⟩, ⟨1,1,4⟩, ⟨0,0,3⟩, ⟨0,0,2⟩, ⟨0,0,1⟩]⟩,
  ⟨3/5, 11/25, [⟨23,17,15⟩, ⟨22,16,15⟩, ⟨21,15,14⟩, ⟨20,15,13⟩, ⟨20,14,13⟩, ⟨18,13,12⟩, ⟨17,13,11⟩, ⟨17,12,11⟩, ⟨16,11,10⟩, ⟨15,11,10⟩, ⟨14,10,9⟩, ⟨13,9,8⟩, ⟨12,9,8⟩, ⟨11,8,7⟩, ⟨10,7,7⟩, ⟨10,7,6⟩, ⟨8,6,5⟩, ⟨7,5,5⟩, ⟨6,4,4⟩, ⟨5,4,3⟩, ⟨5,3,3⟩, ⟨3,2,2⟩, ⟨2,2,1⟩, ⟨2,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨7/25, 8/25, [⟨11,12,28⟩, ⟨10,12,27⟩, ⟨10,11,26⟩, ⟨9,11,25⟩, ⟨9,10,24⟩, ⟨8,10,22⟩, ⟨8,9,22⟩, ⟨8,9,21⟩, ⟨7,8,20⟩, ⟨7,8,19⟩, ⟨6,7,17⟩, ⟨6,7,16⟩, ⟨5,6,15⟩, ⟨5,6,14⟩, ⟨4,5,12⟩, ⟨4,4,10⟩, ⟨3,4,9⟩, ⟨3,3,8⟩, ⟨2,3,7⟩, ⟨2,2,6⟩, ⟨1,2,4⟩, ⟨1,1,4⟩, ⟨1,1,3⟩, ⟨0,0,2⟩, ⟨0,0,1⟩]⟩,
  ⟨2/5, 11/25, [⟨15,17,23⟩, ⟨15,16,22⟩, ⟨14,15,21⟩, ⟨13,15,20⟩, ⟨13,14,20⟩, ⟨12,13,18⟩, ⟨11,13,17⟩, ⟨11,12,17⟩, ⟨10,11,16⟩, ⟨10,11,15⟩, ⟨9,10,14⟩, ⟨8,9,13⟩, ⟨8,9,12⟩, ⟨7,8,11⟩, ⟨7,7,10⟩, ⟨6,7,10⟩, ⟨5,6,8⟩, ⟨5,5,7⟩, ⟨4,4,6⟩, ⟨3,4,5⟩, ⟨3,3,5⟩, ⟨2,2,3⟩, ⟨1,2,2⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 2/5, [⟨13,15,24⟩, ⟨13,14,23⟩, ⟨12,14,22⟩, ⟨12,13,21⟩, ⟨11,12,20⟩, ⟨10,11,18⟩, ⟨9,10,17⟩, ⟨9,10,16⟩, ⟨8,9,15⟩, ⟨7,8,14⟩, ⟨7,8,13⟩, ⟨6,7,12⟩, ⟨6,7,11⟩, ⟨6,6,10⟩, ⟨5,6,10⟩, ⟨4,5,8⟩, ⟨4,4,7⟩, ⟨3,4,6⟩, ⟨3,3,5⟩, ⟨2,2,4⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨8/25, 9/25, [⟨12,14,27⟩, ⟨11,12,24⟩, ⟨10,11,22⟩, ⟨9,10,20⟩, ⟨8,9,18⟩, ⟨7,8,16⟩, ⟨6,7,14⟩, ⟨5,6,12⟩, ⟨4,5,10⟩, ⟨3,3,7⟩, ⟨2,2,5⟩, ⟨1,1,3⟩, ⟨0,0,1⟩]⟩,
  ⟨14/25, 14/25, [⟨22,22,17⟩, ⟨21,21,17⟩, ⟨21,21,16⟩, ⟨20,20,16⟩, ⟨19,19,15⟩, ⟨18,18,14⟩, ⟨17,17,14⟩, ⟨17,17,13⟩, ⟨16,16,13⟩, ⟨16,16,12⟩, ⟨15,15,12⟩, ⟨14,14,11⟩, ⟨13,13,10⟩, ⟨12,12,10⟩, ⟨12,12,9⟩, ⟨11,11,9⟩, ⟨10,10,8⟩, ⟨9,9,7⟩, ⟨8,8,7⟩, ⟨8,8,6⟩, ⟨7,7,6⟩, ⟨7,7,5⟩, ⟨6,6,5⟩, ⟨5,5,4⟩, ⟨4,4,3⟩, ⟨3,3,3⟩, ⟨3,3,2⟩, ⟨2,2,2⟩, ⟨2,2,1⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 13/25, [⟨19,20,20⟩, ⟨18,20,20⟩, ⟨18,19,19⟩, ⟨17,18,18⟩, ⟨16,17,17⟩, ⟨15,16,16⟩, ⟨14,15,15⟩, ⟨13,14,14⟩, ⟨12,13,13⟩, ⟨11,12,12⟩, ⟨11,11,11⟩, ⟨10,11,11⟩, ⟨10,10,10⟩, ⟨9,10,10⟩, ⟨9,9,9⟩, ⟨8,9,9⟩, ⟨8,8,8⟩, ⟨7,8,8⟩, ⟨7,7,7⟩, ⟨6,7,7⟩, ⟨6,6,6⟩, ⟨5,5,5⟩, ⟨4,4,4⟩, ⟨3,3,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 11/25, [⟨19,17,20⟩, ⟨18,16,19⟩, ⟨17,15,18⟩, ⟨16,14,17⟩, ⟨15,14,16⟩, ⟨14,13,15⟩, ⟨13,12,14⟩, ⟨12,11,13⟩, ⟨11,10,12⟩, ⟨10,9,11⟩, ⟨9,8,10⟩, ⟨8,7,9⟩, ⟨7,6,7⟩, ⟨6,5,6⟩, ⟨5,4,5⟩, ⟨4,3,4⟩, ⟨3,3,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨8/25, 2/5, [⟨12,15,26⟩, ⟨11,14,25⟩, ⟨11,14,24⟩, ⟨10,13,23⟩, ⟨10,13,22⟩, ⟨10,12,21⟩, ⟨9,12,20⟩, ⟨9,11,19⟩, ⟨8,11,18⟩, ⟨8,10,18⟩, ⟨8,10,17⟩, ⟨7,9,16⟩, ⟨6,8,14⟩, ⟨5,7,12⟩, ⟨5,6,11⟩, ⟨4,5,9⟩, ⟨3,4,8⟩, ⟨3,4,7⟩, ⟨2,3,6⟩, ⟨2,3,5⟩, ⟨2,2,4⟩, ⟨1,2,3⟩, ⟨1,1,2⟩, ⟨0,1,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 11/25, [⟨14,17,25⟩, ⟨13,16,24⟩, ⟨12,15,22⟩, ⟨12,14,21⟩, ⟨11,14,20⟩, ⟨10,12,18⟩, ⟨9,11,17⟩, ⟨9,11,16⟩, ⟨8,10,15⟩, ⟨7,9,13⟩, ⟨7,8,12⟩, ⟨6,7,11⟩, ⟨5,6,9⟩, ⟨4,5,8⟩, ⟨3,4,6⟩, ⟨3,3,5⟩, ⟨2,3,4⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 12/25, [⟨17,19,22⟩, ⟨17,18,21⟩, ⟨16,18,21⟩, ⟨16,17,20⟩, ⟨15,16,19⟩, ⟨14,16,18⟩, ⟨14,15,18⟩, ⟨13,15,17⟩, ⟨13,14,17⟩, ⟨12,13,16⟩, ⟨12,13,15⟩, ⟨11,12,15⟩, ⟨11,12,14⟩, ⟨10,11,13⟩, ⟨9,10,12⟩, ⟨8,9,11⟩, ⟨8,9,10⟩, ⟨7,8,9⟩, ⟨6,7,8⟩, ⟨6,6,7⟩, ⟨5,6,7⟩, ⟨5,5,6⟩, ⟨4,4,5⟩, ⟨3,4,4⟩, ⟨3,3,4⟩, ⟨2,3,3⟩, ⟨2,2,3⟩, ⟨1,1,2⟩, ⟨1,1,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 12/25, [⟨22,19,17⟩, ⟨21,18,17⟩, ⟨21,18,16⟩, ⟨20,17,16⟩, ⟨19,16,15⟩, ⟨18,16,14⟩, ⟨18,15,14⟩, ⟨17,15,13⟩, ⟨17,14,13⟩, ⟨16,13,12⟩, ⟨15,13,12⟩, ⟨15,12,11⟩, ⟨14,12,11⟩, ⟨13,11,10⟩, ⟨12,10,9⟩, ⟨11,9,8⟩, ⟨10,9,8⟩, ⟨9,8,7⟩, ⟨8,7,6⟩, ⟨7,6,6⟩, ⟨7,6,5⟩, ⟨6,5,5⟩, ⟨5,4,4⟩, ⟨4,4,3⟩, ⟨4,3,3⟩, ⟨3,3,2⟩, ⟨3,2,2⟩, ⟨2,1,1⟩, ⟨1,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 12/25, [⟨15,19,23⟩, ⟨15,18,23⟩, ⟨14,17,22⟩, ⟨14,17,21⟩, ⟨13,16,20⟩, ⟨13,15,19⟩, ⟨12,15,19⟩, ⟨12,14,18⟩, ⟨11,14,17⟩, ⟨11,13,17⟩, ⟨10,12,16⟩, ⟨10,12,15⟩, ⟨9,11,14⟩, ⟨8,10,13⟩, ⟨8,10,12⟩, ⟨7,9,11⟩, ⟨7,8,10⟩, ⟨6,7,9⟩, ⟨5,7,8⟩, ⟨5,6,8⟩, ⟨4,5,7⟩, ⟨4,5,6⟩, ⟨3,4,5⟩, ⟨3,3,4⟩, ⟨2,3,4⟩, ⟨2,2,3⟩, ⟨1,2,2⟩, ⟨1,1,2⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 12/25, [⟨14,19,25⟩, ⟨13,18,24⟩, ⟨13,17,23⟩, ⟨12,17,22⟩, ⟨12,16,22⟩, ⟨11,15,21⟩, ⟨11,15,20⟩, ⟨11,14,19⟩, ⟨10,14,19⟩, ⟨10,13,18⟩, ⟨9,13,17⟩, ⟨9,12,17⟩, ⟨9,12,16⟩, ⟨8,11,15⟩, ⟨7,10,13⟩, ⟨7,9,12⟩, ⟨6,8,11⟩, ⟨5,7,10⟩, ⟨5,7,9⟩, ⟨4,6,8⟩, ⟨4,5,7⟩, ⟨3,5,6⟩, ⟨3,4,6⟩, ⟨2,3,5⟩, ⟨2,3,4⟩, ⟨2,2,3⟩, ⟨1,2,3⟩, ⟨1,1,2⟩, ⟨0,1,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨3/5, 3/5, [⟨23,23,15⟩, ⟨22,22,15⟩, ⟨21,21,14⟩, ⟨20,20,13⟩, ⟨19,19,13⟩, ⟨18,18,12⟩, ⟨17,17,11⟩, ⟨16,16,11⟩, ⟨15,15,10⟩, ⟨14,14,9⟩, ⟨13,13,9⟩, ⟨12,12,8⟩, ⟨11,11,7⟩, ⟨10,10,7⟩, ⟨9,9,6⟩, ⟨8,8,5⟩, ⟨7,7,5⟩, ⟨6,6,4⟩, ⟨5,5,3⟩, ⟨4,4,3⟩, ⟨3,3,2⟩, ⟨2,2,1⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 14/25, [⟨18,21,20⟩, ⟨17,20,19⟩, ⟨16,19,18⟩, ⟨15,17,16⟩, ⟨14,16,15⟩, ⟨13,15,14⟩, ⟨12,14,13⟩, ⟨11,13,12⟩, ⟨10,12,11⟩, ⟨9,11,10⟩, ⟨8,10,9⟩, ⟨7,8,8⟩, ⟨6,7,7⟩, ⟨5,6,6⟩, ⟨4,5,5⟩, ⟨3,3,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 14/25, [⟨17,22,22⟩, ⟨17,21,21⟩, ⟨16,21,21⟩, ⟨16,20,20⟩, ⟨15,19,19⟩, ⟨14,18,18⟩, ⟨14,17,17⟩, ⟨13,17,17⟩, ⟨13,16,16⟩, ⟨12,16,16⟩, ⟨12,15,15⟩, ⟨11,14,14⟩, ⟨10,13,13⟩, ⟨10,12,12⟩, ⟨9,12,12⟩, ⟨9,11,11⟩, ⟨8,10,10⟩, ⟨7,9,9⟩, ⟨7,8,8⟩, ⟨6,8,8⟩, ⟨6,7,7⟩, ⟨5,7,7⟩, ⟨5,6,6⟩, ⟨4,5,5⟩, ⟨3,4,4⟩, ⟨3,3,3⟩, ⟨2,3,3⟩, ⟨2,2,2⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨3/5, 14/25, [⟨23,22,15⟩, ⟨23,21,15⟩, ⟨22,20,14⟩, ⟨21,20,14⟩, ⟨20,19,13⟩, ⟨19,17,12⟩, ⟨18,17,12⟩, ⟨17,16,11⟩, ⟨16,15,11⟩, ⟨15,14,10⟩, ⟨14,13,9⟩, ⟨13,12,9⟩, ⟨13,12,8⟩, ⟨12,11,8⟩, ⟨11,11,7⟩, ⟨11,10,7⟩, ⟨10,9,6⟩, ⟨9,8,6⟩, ⟨8,8,5⟩, ⟨8,7,5⟩, ⟨7,6,4⟩, ⟨6,6,4⟩, ⟨5,5,3⟩, ⟨4,3,2⟩, ⟨3,3,2⟩, ⟨2,2,1⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 3/5, [⟨20,23,18⟩, ⟨19,22,18⟩, ⟨18,21,17⟩, ⟨17,20,16⟩, ⟨17,19,15⟩, ⟨16,19,15⟩, ⟨15,18,14⟩, ⟨14,17,13⟩, ⟨14,16,13⟩, ⟨13,16,12⟩, ⟨13,15,12⟩, ⟨12,14,11⟩, ⟨11,13,10⟩, ⟨10,12,9⟩, ⟨9,10,8⟩, ⟨8,9,7⟩, ⟨7,8,6⟩, ⟨6,7,6⟩, ⟨5,6,5⟩, ⟨4,5,4⟩, ⟨4,4,3⟩, ⟨3,4,3⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨1,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 13/25, [⟨22,20,17⟩, ⟨21,19,16⟩, ⟨20,18,15⟩, ⟨19,18,15⟩, ⟨18,17,14⟩, ⟨17,16,13⟩, ⟨16,15,13⟩, ⟨15,14,12⟩, ⟨14,13,11⟩, ⟨13,12,10⟩, ⟨12,11,10⟩, ⟨12,11,9⟩, ⟨11,10,9⟩, ⟨11,10,8⟩, ⟨10,9,8⟩, ⟨9,9,7⟩, ⟨9,8,7⟩, ⟨8,8,6⟩, ⟨8,7,6⟩, ⟨7,6,5⟩, ⟨6,5,4⟩, ⟨5,5,4⟩, ⟨4,4,3⟩, ⟨3,3,2⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 13/25, [⟨17,20,22⟩, ⟨16,19,21⟩, ⟨15,18,20⟩, ⟨15,18,19⟩, ⟨14,17,18⟩, ⟨13,16,17⟩, ⟨13,15,16⟩, ⟨12,14,15⟩, ⟨11,13,14⟩, ⟨10,12,13⟩, ⟨10,11,12⟩, ⟨9,11,12⟩, ⟨9,10,11⟩, ⟨8,10,11⟩, ⟨8,9,10⟩, ⟨7,9,9⟩, ⟨7,8,9⟩, ⟨6,8,8⟩, ⟨6,7,8⟩, ⟨5,6,7⟩, ⟨4,5,6⟩, ⟨4,5,5⟩, ⟨3,4,4⟩, ⟨2,3,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 13/25, [⟨15,20,23⟩, ⟨15,19,22⟩, ⟨14,18,21⟩, ⟨13,18,20⟩, ⟨13,17,20⟩, ⟨12,16,19⟩, ⟨12,16,18⟩, ⟨11,15,17⟩, ⟨11,14,16⟩, ⟨10,13,15⟩, ⟨9,12,14⟩, ⟨9,11,13⟩, ⟨8,11,13⟩, ⟨8,10,12⟩, ⟨7,10,11⟩, ⟨7,9,11⟩, ⟨6,8,10⟩, ⟨6,8,9⟩, ⟨5,7,8⟩, ⟨5,6,7⟩, ⟨4,5,6⟩, ⟨3,5,5⟩, ⟨3,4,5⟩, ⟨2,3,4⟩, ⟨2,3,3⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 13/25, [⟨14,20,25⟩, ⟨13,20,24⟩, ⟨13,19,24⟩, ⟨12,18,22⟩, ⟨12,17,21⟩, ⟨11,16,20⟩, ⟨10,15,19⟩, ⟨10,15,18⟩, ⟨9,14,17⟩, ⟨9,13,16⟩, ⟨8,12,15⟩, ⟨8,11,14⟩, ⟨7,11,13⟩, ⟨7,10,13⟩, ⟨6,9,12⟩, ⟨6,9,11⟩, ⟨6,8,10⟩, ⟨5,8,10⟩, ⟨5,7,9⟩, ⟨4,7,8⟩, ⟨4,6,8⟩, ⟨3,5,6⟩, ⟨3,4,5⟩, ⟨2,3,4⟩, ⟨1,2,3⟩, ⟨1,2,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 16/25, [⟨20,25,19⟩, ⟨19,23,17⟩, ⟨18,22,16⟩, ⟨17,21,16⟩, ⟨16,20,15⟩, ⟨16,19,14⟩, ⟨15,19,14⟩, ⟨14,18,13⟩, ⟨14,17,13⟩, ⟨13,17,12⟩, ⟨13,16,12⟩, ⟨12,15,11⟩, ⟨11,14,10⟩, ⟨10,13,9⟩, ⟨10,12,9⟩, ⟨9,11,8⟩, ⟨8,10,8⟩, ⟨8,10,7⟩, ⟨7,9,7⟩, ⟨7,8,6⟩, ⟨6,8,6⟩, ⟨6,7,5⟩, ⟨5,6,4⟩, ⟨4,5,4⟩, ⟨3,4,3⟩, ⟨3,3,2⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨1,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 3/5, [⟨18,23,20⟩, ⟨18,22,19⟩, ⟨17,21,18⟩, ⟨16,20,17⟩, ⟨15,19,17⟩, ⟨15,19,16⟩, ⟨14,18,15⟩, ⟨13,17,14⟩, ⟨13,16,14⟩, ⟨12,16,13⟩, ⟨12,15,13⟩, ⟨11,14,12⟩, ⟨10,13,11⟩, ⟨9,12,10⟩, ⟨8,10,9⟩, ⟨7,9,8⟩, ⟨6,8,7⟩, ⟨6,7,6⟩, ⟨5,6,5⟩, ⟨4,5,4⟩, ⟨3,4,4⟩, ⟨3,4,3⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨1,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 14/25, [⟨15,22,23⟩, ⟨15,21,23⟩, ⟨14,20,22⟩, ⟨14,20,21⟩, ⟨13,19,20⟩, ⟨12,17,19⟩, ⟨12,17,18⟩, ⟨11,16,17⟩, ⟨11,15,16⟩, ⟨10,14,15⟩, ⟨9,13,14⟩, ⟨9,12,13⟩, ⟨8,12,13⟩, ⟨8,11,12⟩, ⟨7,11,11⟩, ⟨7,10,11⟩, ⟨6,9,10⟩, ⟨6,8,9⟩, ⟨5,8,8⟩, ⟨5,7,8⟩, ⟨4,6,7⟩, ⟨4,6,6⟩, ⟨3,5,5⟩, ⟨2,3,4⟩, ⟨2,3,3⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 18/25, [⟨22,28,17⟩, ⟨21,27,16⟩, ⟨20,26,16⟩, ⟨20,25,15⟩, ⟨19,25,15⟩, ⟨18,24,14⟩, ⟨18,23,14⟩, ⟨17,22,13⟩, ⟨16,21,13⟩, ⟨16,20,12⟩, ⟨15,20,12⟩, ⟨14,19,11⟩, ⟨14,18,11⟩, ⟨13,17,10⟩, ⟨12,16,9⟩, ⟨12,15,9⟩, ⟨11,14,8⟩, ⟨10,13,8⟩, ⟨10,12,7⟩, ⟨9,12,7⟩, ⟨8,11,6⟩, ⟨8,10,6⟩, ⟨7,9,5⟩, ⟨6,8,5⟩, ⟨6,7,4⟩, ⟨5,7,4⟩, ⟨4,6,3⟩, ⟨4,5,3⟩, ⟨3,4,2⟩, ⟨2,3,2⟩, ⟨2,2,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 3/5, [⟨21,22,16⟩, ⟨20,21,15⟩, ⟨19,21,15⟩, ⟨18,20,14⟩, ⟨18,19,14⟩, ⟨17,18,13⟩, ⟨16,17,12⟩, ⟨15,16,12⟩, ⟨14,15,11⟩, ⟨13,14,10⟩, ⟨12,13,10⟩, ⟨12,13,9⟩, ⟨11,12,9⟩, ⟨10,11,8⟩, ⟨10,10,7⟩, ⟨9,10,7⟩, ⟨8,9,6⟩, ⟨7,7,5⟩, ⟨6,6,4⟩, ⟨5,6,4⟩, ⟨4,5,3⟩, ⟨4,4,3⟩, ⟨3,3,2⟩, ⟨2,2,1⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 14/25, [⟨20,21,18⟩, ⟨19,20,17⟩, ⟨18,19,16⟩, ⟨16,17,15⟩, ⟨15,16,14⟩, ⟨14,15,13⟩, ⟨13,14,12⟩, ⟨12,13,11⟩, ⟨11,12,10⟩, ⟨10,11,9⟩, ⟨9,10,8⟩, ⟨8,8,7⟩, ⟨7,7,6⟩, ⟨6,6,5⟩, ⟨5,5,4⟩, ⟨3,3,3⟩, ⟨2,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 3/5, [⟨15,23,23⟩, ⟨15,22,22⟩, ⟨14,21,21⟩, ⟨13,20,20⟩, ⟨13,19,19⟩, ⟨12,18,18⟩, ⟨11,17,17⟩, ⟨11,16,16⟩, ⟨10,15,15⟩, ⟨9,14,14⟩, ⟨9,13,13⟩, ⟨8,12,12⟩, ⟨7,11,11⟩, ⟨7,10,10⟩, ⟨6,9,9⟩, ⟨5,8,8⟩, ⟨5,7,7⟩, ⟨4,6,6⟩, ⟨3,5,5⟩, ⟨3,4,4⟩, ⟨2,3,3⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 14/25, [⟨14,22,25⟩, ⟨13,21,24⟩, ⟨13,20,23⟩, ⟨12,19,22⟩, ⟨11,18,20⟩, ⟨11,17,20⟩, ⟨10,16,19⟩, ⟨10,16,18⟩, ⟨9,15,17⟩, ⟨9,14,16⟩, ⟨8,13,15⟩, ⟨8,12,14⟩, ⟨7,12,13⟩, ⟨7,11,13⟩, ⟨6,10,12⟩, ⟨6,10,11⟩, ⟨5,8,10⟩, ⟨5,8,9⟩, ⟨4,7,8⟩, ⟨4,6,7⟩, ⟨3,6,6⟩, ⟨3,5,6⟩, ⟨2,4,4⟩, ⟨2,3,4⟩, ⟨1,2,3⟩, ⟨1,2,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 17/25, [⟨20,26,18⟩, ⟨19,25,18⟩, ⟨18,24,17⟩, ⟨18,23,16⟩, ⟨17,23,16⟩, ⟨16,21,15⟩, ⟨15,20,14⟩, ⟨14,19,13⟩, ⟨13,18,12⟩, ⟨13,17,12⟩, ⟨12,16,11⟩, ⟨11,15,10⟩, ⟨11,14,10⟩, ⟨10,13,9⟩, ⟨9,12,9⟩, ⟨9,12,8⟩, ⟨8,11,8⟩, ⟨8,10,7⟩, ⟨7,9,6⟩, ⟨6,8,6⟩, ⟨5,7,5⟩, ⟨5,6,4⟩, ⟨4,6,4⟩, ⟨3,4,3⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 16/25, [⟨22,25,17⟩, ⟨21,24,16⟩, ⟨20,23,16⟩, ⟨19,22,15⟩, ⟨18,21,14⟩, ⟨17,20,13⟩, ⟨17,19,13⟩, ⟨16,18,12⟩, ⟨15,17,12⟩, ⟨14,16,11⟩, ⟨13,15,10⟩, ⟨12,14,10⟩, ⟨12,14,9⟩, ⟨11,13,9⟩, ⟨11,12,8⟩, ⟨10,12,8⟩, ⟨9,11,7⟩, ⟨9,10,7⟩, ⟨8,10,6⟩, ⟨8,9,6⟩, ⟨7,8,6⟩, ⟨7,8,5⟩, ⟨6,7,5⟩, ⟨5,6,4⟩, ⟨4,5,3⟩, ⟨3,4,2⟩, ⟨3,3,2⟩, ⟨2,2,1⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 16/25, [⟨19,25,20⟩, ⟨17,23,19⟩, ⟨16,22,18⟩, ⟨16,21,17⟩, ⟨15,20,16⟩, ⟨14,19,16⟩, ⟨14,19,15⟩, ⟨13,18,14⟩, ⟨13,17,14⟩, ⟨12,17,13⟩, ⟨12,16,13⟩, ⟨11,15,12⟩, ⟨10,14,11⟩, ⟨9,13,10⟩, ⟨9,12,10⟩, ⟨8,11,9⟩, ⟨8,10,8⟩, ⟨7,10,8⟩, ⟨7,9,7⟩, ⟨6,8,7⟩, ⟨6,8,6⟩, ⟨5,7,6⟩, ⟨4,6,5⟩, ⟨4,5,4⟩, ⟨3,4,3⟩, ⟨2,3,3⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨1,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 16/25, [⟨17,25,22⟩, ⟨16,24,21⟩, ⟨16,23,20⟩, ⟨15,22,19⟩, ⟨14,21,18⟩, ⟨13,20,17⟩, ⟨13,19,17⟩, ⟨12,18,16⟩, ⟨12,17,15⟩, ⟨11,16,14⟩, ⟨10,15,13⟩, ⟨10,14,12⟩, ⟨9,14,12⟩, ⟨9,13,11⟩, ⟨8,12,11⟩, ⟨8,12,10⟩, ⟨7,11,9⟩, ⟨7,10,9⟩, ⟨6,10,8⟩, ⟨6,9,8⟩, ⟨6,8,7⟩, ⟨5,8,7⟩, ⟨5,7,6⟩, ⟨4,6,5⟩, ⟨3,5,4⟩, ⟨2,4,3⟩, ⟨2,3,3⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 3/5, [⟨16,22,21⟩, ⟨15,21,20⟩, ⟨15,21,19⟩, ⟨14,20,18⟩, ⟨14,19,18⟩, ⟨13,18,17⟩, ⟨12,17,16⟩, ⟨12,16,15⟩, ⟨11,15,14⟩, ⟨10,14,13⟩, ⟨10,13,12⟩, ⟨9,13,12⟩, ⟨9,12,11⟩, ⟨8,11,10⟩, ⟨7,10,10⟩, ⟨7,10,9⟩, ⟨6,9,8⟩, ⟨5,7,7⟩, ⟨4,6,6⟩, ⟨4,6,5⟩, ⟨3,5,4⟩, ⟨3,4,4⟩, ⟨2,3,3⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 18/25, [⟨20,28,19⟩, ⟨19,27,18⟩, ⟨19,26,17⟩, ⟨18,25,17⟩, ⟨17,24,16⟩, ⟨17,23,15⟩, ⟨16,23,15⟩, ⟨15,21,14⟩, ⟨15,20,13⟩, ⟨14,20,13⟩, ⟨13,19,12⟩, ⟨13,18,12⟩, ⟨12,17,11⟩, ⟨11,16,10⟩, ⟨11,15,10⟩, ⟨10,14,9⟩, ⟨9,13,9⟩, ⟨9,13,8⟩, ⟨9,12,8⟩, ⟨8,11,7⟩, ⟨7,10,7⟩, ⟨7,10,6⟩, ⟨6,9,6⟩, ⟨6,8,5⟩, ⟨5,7,5⟩, ⟨4,6,4⟩, ⟨4,5,3⟩, ⟨3,5,3⟩, ⟨2,3,2⟩, ⟨2,2,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 17/25, [⟨22,27,17⟩, ⟨21,25,16⟩, ⟨20,24,15⟩, ⟨19,23,15⟩, ⟨18,22,14⟩, ⟨17,21,13⟩, ⟨16,19,12⟩, ⟨14,17,11⟩, ⟨13,16,10⟩, ⟨12,15,9⟩, ⟨12,14,9⟩, ⟨11,13,8⟩, ⟨10,12,8⟩, ⟨9,11,7⟩, ⟨8,10,6⟩, ⟨7,8,5⟩, ⟨6,7,4⟩, ⟨5,6,4⟩, ⟨4,5,3⟩, ⟨3,4,2⟩, ⟨2,2,1⟩, ⟨0,0,0⟩]⟩,
  ⟨3/5, 17/25, [⟨23,27,15⟩, ⟨23,26,15⟩, ⟨22,25,15⟩, ⟨21,24,14⟩, ⟨20,23,13⟩, ⟨19,21,12⟩, ⟨18,21,12⟩, ⟨17,20,11⟩, ⟨17,19,11⟩, ⟨16,18,10⟩, ⟨15,17,10⟩, ⟨14,16,9⟩, ⟨13,15,9⟩, ⟨13,14,8⟩, ⟨12,14,8⟩, ⟨11,13,7⟩, ⟨11,12,7⟩, ⟨10,11,6⟩, ⟨9,10,6⟩, ⟨8,10,5⟩, ⟨8,9,5⟩, ⟨7,8,5⟩, ⟨6,7,4⟩, ⟨5,6,3⟩, ⟨4,4,2⟩, ⟨3,4,2⟩, ⟨2,3,1⟩, ⟨2,2,1⟩, ⟨1,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨3/5, 16/25, [⟨23,25,15⟩, ⟨22,23,14⟩, ⟨21,23,14⟩, ⟨20,22,13⟩, ⟨20,21,13⟩, ⟨19,20,12⟩, ⟨18,19,12⟩, ⟨17,19,11⟩, ⟨17,18,11⟩, ⟨16,17,11⟩, ⟨16,17,10⟩, ⟨15,16,10⟩, ⟨14,15,9⟩, ⟨13,14,9⟩, ⟨12,13,8⟩, ⟨11,12,7⟩, ⟨10,11,7⟩, ⟨10,10,6⟩, ⟨9,10,6⟩, ⟨8,9,5⟩, ⟨8,8,5⟩, ⟨7,7,4⟩, ⟨6,7,4⟩, ⟨5,6,3⟩, ⟨5,5,3⟩, ⟨4,4,2⟩, ⟨3,3,2⟩, ⟨2,3,1⟩, ⟨2,2,1⟩, ⟨1,1,1⟩, ⟨1,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 17/25, [⟨18,26,20⟩, ⟨18,25,19⟩, ⟨17,24,18⟩, ⟨16,23,18⟩, ⟨16,23,17⟩, ⟨15,21,16⟩, ⟨14,20,15⟩, ⟨13,19,14⟩, ⟨12,18,13⟩, ⟨12,17,13⟩, ⟨11,16,12⟩, ⟨10,15,11⟩, ⟨10,14,11⟩, ⟨9,13,10⟩, ⟨9,12,9⟩, ⟨8,12,9⟩, ⟨8,11,8⟩, ⟨7,10,8⟩, ⟨6,9,7⟩, ⟨6,8,6⟩, ⟨5,7,5⟩, ⟨4,6,5⟩, ⟨4,6,4⟩, ⟨3,4,3⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 3/5, [⟨13,23,24⟩, ⟨13,22,24⟩, ⟨12,21,22⟩, ⟨11,19,21⟩, ⟨11,19,20⟩, ⟨10,17,18⟩, ⟨9,16,17⟩, ⟨9,15,16⟩, ⟨8,14,15⟩, ⟨8,13,14⟩, ⟨7,12,13⟩, ⟨6,11,12⟩, ⟨6,10,11⟩, ⟨5,9,10⟩, ⟨4,8,8⟩, ⟨4,7,8⟩, ⟨3,6,6⟩, ⟨2,4,5⟩, ⟨2,4,4⟩, ⟨1,2,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 16/25, [⟨14,25,25⟩, ⟨13,24,24⟩, ⟨13,23,23⟩, ⟨12,22,22⟩, ⟨12,21,21⟩, ⟨11,20,20⟩, ⟨11,19,19⟩, ⟨10,19,19⟩, ⟨10,18,18⟩, ⟨10,17,17⟩, ⟨9,17,17⟩, ⟨9,16,16⟩, ⟨8,15,15⟩, ⟨8,14,14⟩, ⟨7,13,13⟩, ⟨7,12,12⟩, ⟨6,11,11⟩, ⟨6,10,10⟩, ⟨5,10,10⟩, ⟨5,9,9⟩, ⟨5,8,8⟩, ⟨4,8,8⟩, ⟨4,7,7⟩, ⟨3,6,6⟩, ⟨3,5,5⟩, ⟨2,4,4⟩, ⟨2,3,3⟩, ⟨1,3,3⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 18/25, [⟨19,28,20⟩, ⟨18,27,19⟩, ⟨17,26,19⟩, ⟨17,25,18⟩, ⟨16,24,17⟩, ⟨15,23,17⟩, ⟨15,23,16⟩, ⟨14,21,15⟩, ⟨13,20,15⟩, ⟨13,20,14⟩, ⟨12,19,13⟩, ⟨12,18,13⟩, ⟨11,17,12⟩, ⟨10,16,11⟩, ⟨10,15,11⟩, ⟨9,14,10⟩, ⟨9,13,9⟩, ⟨8,13,9⟩, ⟨8,12,9⟩, ⟨7,11,8⟩, ⟨7,10,7⟩, ⟨6,10,7⟩, ⟨6,9,6⟩, ⟨5,8,6⟩, ⟨5,7,5⟩, ⟨4,6,4⟩, ⟨3,5,4⟩, ⟨3,5,3⟩, ⟨2,3,2⟩, ⟨1,2,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 18/25, [⟨17,28,22⟩, ⟨16,27,21⟩, ⟨16,26,20⟩, ⟨15,25,20⟩, ⟨15,25,19⟩, ⟨14,24,18⟩, ⟨14,23,18⟩, ⟨13,22,17⟩, ⟨13,21,16⟩, ⟨12,20,16⟩, ⟨12,20,15⟩, ⟨11,19,14⟩, ⟨11,18,14⟩, ⟨10,17,13⟩, ⟨9,16,12⟩, ⟨9,15,12⟩, ⟨8,14,11⟩, ⟨8,13,10⟩, ⟨7,12,10⟩, ⟨7,12,9⟩, ⟨6,11,8⟩, ⟨6,10,8⟩, ⟨5,9,7⟩, ⟨5,8,6⟩, ⟨4,7,6⟩, ⟨4,7,5⟩, ⟨3,6,4⟩, ⟨3,5,4⟩, ⟨2,4,3⟩, ⟨2,3,2⟩, ⟨1,2,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 16/25, [⟨15,25,23⟩, ⟨14,23,22⟩, ⟨14,23,21⟩, ⟨13,22,20⟩, ⟨13,21,20⟩, ⟨12,20,19⟩, ⟨12,19,18⟩, ⟨11,19,17⟩, ⟨11,18,17⟩, ⟨11,17,16⟩, ⟨10,17,16⟩, ⟨10,16,15⟩, ⟨9,15,14⟩, ⟨9,14,13⟩, ⟨8,13,12⟩, ⟨7,12,11⟩, ⟨7,11,10⟩, ⟨6,10,10⟩, ⟨6,10,9⟩, ⟨5,9,8⟩, ⟨5,8,8⟩, ⟨4,7,7⟩, ⟨4,7,6⟩, ⟨3,6,5⟩, ⟨3,5,5⟩, ⟨2,4,4⟩, ⟨2,3,3⟩, ⟨1,3,2⟩, ⟨1,2,2⟩, ⟨1,1,1⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 17/25, [⟨15,27,23⟩, ⟨15,26,23⟩, ⟨15,25,22⟩, ⟨14,24,21⟩, ⟨13,23,20⟩, ⟨12,21,19⟩, ⟨12,21,18⟩, ⟨11,20,17⟩, ⟨11,19,17⟩, ⟨10,18,16⟩, ⟨10,17,15⟩, ⟨9,16,14⟩, ⟨9,15,13⟩, ⟨8,14,13⟩, ⟨8,14,12⟩, ⟨7,13,11⟩, ⟨7,12,11⟩, ⟨6,11,10⟩, ⟨6,10,9⟩, ⟨5,10,8⟩, ⟨5,9,8⟩, ⟨5,8,7⟩, ⟨4,7,6⟩, ⟨3,6,5⟩, ⟨2,4,4⟩, ⟨2,4,3⟩, ⟨1,3,2⟩, ⟨1,2,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 19/25, [⟨20,29,18⟩, ⟨19,28,18⟩, ⟨18,27,17⟩, ⟨18,26,16⟩, ⟨17,25,16⟩, ⟨16,24,15⟩, ⟨15,23,14⟩, ⟨15,22,14⟩, ⟨14,21,13⟩, ⟨13,20,12⟩, ⟨13,19,12⟩, ⟨12,18,11⟩, ⟨11,17,10⟩, ⟨11,16,10⟩, ⟨10,15,10⟩, ⟨10,15,9⟩, ⟨9,13,8⟩, ⟨8,12,8⟩, ⟨8,12,7⟩, ⟨7,11,7⟩, ⟨7,10,6⟩, ⟨6,9,6⟩, ⟨5,8,5⟩, ⟨5,7,4⟩, ⟨4,6,4⟩, ⟨3,5,3⟩, ⟨2,4,2⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 19/25, [⟨18,29,20⟩, ⟨18,28,19⟩, ⟨17,27,18⟩, ⟨16,26,18⟩, ⟨16,25,17⟩, ⟨15,24,16⟩, ⟨14,23,15⟩, ⟨14,22,15⟩, ⟨13,21,14⟩, ⟨12,20,13⟩, ⟨12,19,13⟩, ⟨11,18,12⟩, ⟨10,17,11⟩, ⟨10,16,11⟩, ⟨10,15,10⟩, ⟨9,15,10⟩, ⟨8,13,9⟩, ⟨8,12,8⟩, ⟨7,12,8⟩, ⟨7,11,7⟩, ⟨6,10,7⟩, ⟨6,9,6⟩, ⟨5,8,5⟩, ⟨4,7,5⟩, ⟨4,6,4⟩, ⟨3,5,3⟩, ⟨2,4,2⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 19/25, [⟨17,30,22⟩, ⟨17,29,21⟩, ⟨16,28,21⟩, ⟨15,26,19⟩, ⟨14,25,18⟩, ⟨13,23,17⟩, ⟨13,22,16⟩, ⟨12,21,15⟩, ⟨11,20,14⟩, ⟨11,19,14⟩, ⟨10,18,13⟩, ⟨9,16,12⟩, ⟨9,15,11⟩, ⟨8,14,10⟩, ⟨7,13,9⟩, ⟨7,12,9⟩, ⟨6,11,8⟩, ⟨6,10,7⟩, ⟨5,9,7⟩, ⟨4,7,5⟩, ⟨3,6,4⟩, ⟨2,4,3⟩, ⟨2,3,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 4/5, [⟨20,31,18⟩, ⟨19,30,18⟩, ⟨19,29,17⟩, ⟨18,28,17⟩, ⟨17,27,16⟩, ⟨16,25,15⟩, ⟨16,24,14⟩, ⟨15,24,14⟩, ⟨14,22,13⟩, ⟨13,21,12⟩, ⟨13,20,12⟩, ⟨12,19,11⟩, ⟨11,18,10⟩, ⟨11,17,10⟩, ⟨10,16,10⟩, ⟨10,16,9⟩, ⟨9,14,8⟩, ⟨8,13,8⟩, ⟨8,12,7⟩, ⟨7,11,6⟩, ⟨6,10,6⟩, ⟨6,9,5⟩, ⟨5,8,5⟩, ⟨4,7,4⟩, ⟨3,5,3⟩, ⟨3,4,2⟩, ⟨2,4,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 4/5, [⟨18,31,20⟩, ⟨18,30,19⟩, ⟨17,29,19⟩, ⟨17,28,18⟩, ⟨16,27,17⟩, ⟨15,25,16⟩, ⟨14,24,16⟩, ⟨14,24,15⟩, ⟨13,22,14⟩, ⟨12,21,13⟩, ⟨12,20,13⟩, ⟨11,19,12⟩, ⟨10,18,11⟩, ⟨10,17,11⟩, ⟨10,16,10⟩, ⟨9,16,10⟩, ⟨8,14,9⟩, ⟨8,13,8⟩, ⟨7,12,8⟩, ⟨6,11,7⟩, ⟨6,10,6⟩, ⟨5,9,6⟩, ⟨5,8,5⟩, ⟨4,7,4⟩, ⟨3,5,3⟩, ⟨2,4,3⟩, ⟨2,4,2⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 4/5, [⟨16,30,21⟩, ⟨16,29,20⟩, ⟨15,28,20⟩, ⟨15,28,19⟩, ⟨14,26,18⟩, ⟨13,25,17⟩, ⟨13,24,17⟩, ⟨12,23,16⟩, ⟨12,22,15⟩, ⟨11,21,15⟩, ⟨11,21,14⟩, ⟨11,20,14⟩, ⟨10,19,13⟩, ⟨9,17,12⟩, ⟨9,16,11⟩, ⟨8,15,10⟩, ⟨7,14,9⟩, ⟨7,13,9⟩, ⟨6,12,8⟩, ⟨5,10,7⟩, ⟨5,9,6⟩, ⟨4,8,6⟩, ⟨4,8,5⟩, ⟨3,7,4⟩, ⟨3,6,4⟩, ⟨2,5,3⟩, ⟨2,4,3⟩, ⟨1,3,2⟩, ⟨1,2,1⟩, ⟨0,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 19/25, [⟨15,30,23⟩, ⟨15,29,23⟩, ⟨15,28,22⟩, ⟨14,27,21⟩, ⟨13,26,20⟩, ⟨13,25,20⟩, ⟨12,24,19⟩, ⟨12,23,18⟩, ⟨11,22,17⟩, ⟨10,20,16⟩, ⟨10,19,15⟩, ⟨9,18,14⟩, ⟨9,17,13⟩, ⟨8,16,13⟩, ⟨8,16,12⟩, ⟨8,15,12⟩, ⟨7,15,11⟩, ⟨7,14,11⟩, ⟨7,13,10⟩, ⟨6,12,10⟩, ⟨6,12,9⟩, ⟨5,11,8⟩, ⟨5,10,8⟩, ⟨5,9,7⟩, ⟨4,8,6⟩, ⟨3,7,5⟩, ⟨3,6,5⟩, ⟨2,5,4⟩, ⟨2,4,3⟩, ⟨1,3,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 18/25, [⟨15,28,23⟩, ⟨14,26,22⟩, ⟨14,25,21⟩, ⟨13,25,20⟩, ⟨13,24,20⟩, ⟨13,23,19⟩, ⟨12,22,18⟩, ⟨11,21,17⟩, ⟨11,20,17⟩, ⟨10,19,16⟩, ⟨10,18,15⟩, ⟨9,17,14⟩, ⟨9,16,13⟩, ⟨8,15,13⟩, ⟨8,15,12⟩, ⟨7,14,11⟩, ⟨7,13,11⟩, ⟨7,12,10⟩, ⟨6,12,10⟩, ⟨6,11,9⟩, ⟨5,10,8⟩, ⟨4,8,7⟩, ⟨4,8,6⟩, ⟨4,7,6⟩, ⟨3,7,5⟩, ⟨3,6,5⟩, ⟨3,5,4⟩, ⟨2,4,3⟩, ⟨1,3,2⟩, ⟨1,2,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 18/25, [⟨14,28,25⟩, ⟨13,27,24⟩, ⟨13,26,23⟩, ⟨12,25,23⟩, ⟨12,25,22⟩, ⟨12,24,21⟩, ⟨11,23,21⟩, ⟨11,23,20⟩, ⟨10,21,19⟩, ⟨10,20,18⟩, ⟨9,19,17⟩, ⟨9,18,16⟩, ⟨8,17,15⟩, ⟨8,16,14⟩, ⟨7,15,14⟩, ⟨7,15,13⟩, ⟨6,13,12⟩, ⟨6,13,11⟩, ⟨6,12,11⟩, ⟨5,11,10⟩, ⟨5,10,9⟩, ⟨4,9,8⟩, ⟨4,8,7⟩, ⟨3,7,7⟩, ⟨3,7,6⟩, ⟨3,6,5⟩, ⟨2,5,5⟩, ⟨2,5,4⟩, ⟨1,3,3⟩, ⟨1,3,2⟩, ⟨1,2,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨9/25, 17/25, [⟨14,27,25⟩, ⟨13,26,24⟩, ⟨13,25,24⟩, ⟨12,24,22⟩, ⟨12,23,22⟩, ⟨11,22,20⟩, ⟨11,21,20⟩, ⟨10,20,19⟩, ⟨10,19,18⟩, ⟨9,18,17⟩, ⟨9,17,16⟩, ⟨8,16,15⟩, ⟨8,15,14⟩, ⟨7,14,14⟩, ⟨7,14,13⟩, ⟨7,13,12⟩, ⟨6,12,12⟩, ⟨6,12,11⟩, ⟨5,10,10⟩, ⟨5,10,9⟩, ⟨4,9,8⟩, ⟨4,8,8⟩, ⟨3,7,6⟩, ⟨3,6,6⟩, ⟨2,5,4⟩, ⟨2,4,4⟩, ⟨1,3,3⟩, ⟨1,2,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 22/25, [⟨22,35,17⟩, ⟨21,33,16⟩, ⟨20,32,16⟩, ⟨20,31,15⟩, ⟨19,31,15⟩, ⟨19,30,15⟩, ⟨19,29,14⟩, ⟨18,29,14⟩, ⟨17,27,13⟩, ⟨16,25,12⟩, ⟨15,24,12⟩, ⟨15,23,11⟩, ⟨14,23,11⟩, ⟨14,22,11⟩, ⟨13,21,10⟩, ⟨12,19,9⟩, ⟨11,18,9⟩, ⟨11,17,8⟩, ⟨10,16,8⟩, ⟨10,15,7⟩, ⟨9,15,7⟩, ⟨9,14,7⟩, ⟨8,13,6⟩, ⟨7,11,5⟩, ⟨6,10,5⟩, ⟨6,9,4⟩, ⟨5,9,4⟩, ⟨5,8,4⟩, ⟨5,7,3⟩, ⟨4,7,3⟩, ⟨3,5,2⟩, ⟨2,4,2⟩, ⟨2,3,1⟩, ⟨1,2,1⟩, ⟨1,1,0⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 22/25, [⟨20,34,18⟩, ⟨19,33,18⟩, ⟨19,32,17⟩, ⟨18,31,17⟩, ⟨18,30,16⟩, ⟨17,29,16⟩, ⟨16,28,15⟩, ⟨15,26,14⟩, ⟨14,25,13⟩, ⟨14,24,13⟩, ⟨13,23,12⟩, ⟨13,22,12⟩, ⟨12,21,11⟩, ⟨11,20,10⟩, ⟨11,19,10⟩, ⟨10,18,9⟩, ⟨10,17,9⟩, ⟨9,16,9⟩, ⟨9,16,8⟩, ⟨9,15,8⟩, ⟨8,14,8⟩, ⟨8,14,7⟩, ⟨7,12,6⟩, ⟨6,11,6⟩, ⟨6,10,5⟩, ⟨5,9,5⟩, ⟨5,8,4⟩, ⟨4,8,4⟩, ⟨4,7,4⟩, ⟨3,6,3⟩, ⟨2,4,2⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 21/25, [⟨19,33,20⟩, ⟨18,32,20⟩, ⟨18,31,19⟩, ⟨17,30,18⟩, ⟨16,29,18⟩, ⟨16,28,17⟩, ⟨15,27,17⟩, ⟨15,27,16⟩, ⟨15,26,16⟩, ⟨14,25,15⟩, ⟨13,24,14⟩, ⟨13,23,14⟩, ⟨12,22,13⟩, ⟨12,21,13⟩, ⟨11,20,12⟩, ⟨10,19,11⟩, ⟨10,18,11⟩, ⟨9,17,10⟩, ⟨9,16,10⟩, ⟨9,15,9⟩, ⟨8,15,9⟩, ⟨7,13,8⟩, ⟨7,12,7⟩, ⟨6,11,7⟩, ⟨6,10,6⟩, ⟨5,9,5⟩, ⟨4,8,5⟩, ⟨4,7,4⟩, ⟨3,6,4⟩, ⟨3,6,3⟩, ⟨3,5,3⟩, ⟨2,4,2⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 21/25, [⟨17,33,22⟩, ⟨17,32,21⟩, ⟨16,31,21⟩, ⟨15,29,19⟩, ⟨14,28,18⟩, ⟨14,27,18⟩, ⟨14,26,17⟩, ⟨13,26,17⟩, ⟨12,24,16⟩, ⟨12,23,15⟩, ⟨11,22,15⟩, ⟨11,22,14⟩, ⟨11,21,14⟩, ⟨10,20,13⟩, ⟨9,18,12⟩, ⟨9,17,11⟩, ⟨8,16,11⟩, ⟨8,16,10⟩, ⟨8,15,10⟩, ⟨7,14,9⟩, ⟨6,13,8⟩, ⟨6,12,8⟩, ⟨6,11,7⟩, ⟨5,11,7⟩, ⟨5,10,7⟩, ⟨4,8,5⟩, ⟨3,7,4⟩, ⟨3,6,4⟩, ⟨3,5,3⟩, ⟨2,5,3⟩, ⟨1,3,2⟩, ⟨1,2,1⟩, ⟨0,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 23/25, [⟨20,36,19⟩, ⟨20,35,18⟩, ⟨18,33,17⟩, ⟨17,31,16⟩, ⟨16,29,15⟩, ⟨15,27,14⟩, ⟨14,26,13⟩, ⟨14,25,13⟩, ⟨13,24,12⟩, ⟨13,23,12⟩, ⟨12,22,11⟩, ⟨11,20,10⟩, ⟨10,18,9⟩, ⟨9,16,8⟩, ⟨8,15,8⟩, ⟨8,14,7⟩, ⟨7,13,7⟩, ⟨7,12,6⟩, ⟨6,11,6⟩, ⟨5,10,5⟩, ⟨4,8,4⟩, ⟨3,6,3⟩, ⟨2,5,2⟩, ⟨2,4,2⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨14/25, 21/25, [⟨22,33,17⟩, ⟨21,32,17⟩, ⟨21,31,16⟩, ⟨19,29,15⟩, ⟨18,28,14⟩, ⟨18,27,14⟩, ⟨17,26,14⟩, ⟨17,26,13⟩, ⟨16,24,12⟩, ⟨15,23,12⟩, ⟨15,22,11⟩, ⟨14,22,11⟩, ⟨14,21,11⟩, ⟨13,20,10⟩, ⟨12,18,9⟩, ⟨11,17,9⟩, ⟨11,16,8⟩, ⟨10,16,8⟩, ⟨10,15,8⟩, ⟨9,14,7⟩, ⟨8,13,6⟩, ⟨8,12,6⟩, ⟨7,11,6⟩, ⟨7,11,5⟩, ⟨7,10,5⟩, ⟨5,8,4⟩, ⟨4,7,3⟩, ⟨4,6,3⟩, ⟨3,5,3⟩, ⟨3,5,2⟩, ⟨2,3,1⟩, ⟨1,2,1⟩, ⟨1,1,0⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 22/25, [⟨18,34,20⟩, ⟨18,33,19⟩, ⟨17,32,19⟩, ⟨17,31,18⟩, ⟨16,30,18⟩, ⟨16,29,17⟩, ⟨15,28,16⟩, ⟨14,26,15⟩, ⟨13,25,14⟩, ⟨13,24,14⟩, ⟨12,23,13⟩, ⟨12,22,13⟩, ⟨11,21,12⟩, ⟨10,20,11⟩, ⟨10,19,11⟩, ⟨9,18,10⟩, ⟨9,17,10⟩, ⟨9,16,9⟩, ⟨8,16,9⟩, ⟨8,15,9⟩, ⟨8,14,8⟩, ⟨7,14,8⟩, ⟨6,12,7⟩, ⟨6,11,6⟩, ⟨5,10,6⟩, ⟨5,9,5⟩, ⟨4,8,5⟩, ⟨4,8,4⟩, ⟨4,7,4⟩, ⟨3,6,3⟩, ⟨2,4,2⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 21/25, [⟨20,33,19⟩, ⟨20,32,18⟩, ⟨19,31,18⟩, ⟨18,30,17⟩, ⟨18,29,16⟩, ⟨17,28,16⟩, ⟨17,27,15⟩, ⟨16,27,15⟩, ⟨16,26,15⟩, ⟨15,25,14⟩, ⟨14,24,13⟩, ⟨14,23,13⟩, ⟨13,22,12⟩, ⟨13,21,12⟩, ⟨12,20,11⟩, ⟨11,19,10⟩, ⟨11,18,10⟩, ⟨10,17,9⟩, ⟨10,16,9⟩, ⟨9,15,9⟩, ⟨9,15,8⟩, ⟨8,13,7⟩, ⟨7,12,7⟩, ⟨7,11,6⟩, ⟨6,10,6⟩, ⟨5,9,5⟩, ⟨5,8,4⟩, ⟨4,7,4⟩, ⟨4,6,3⟩, ⟨3,6,3⟩, ⟨3,5,3⟩, ⟨2,4,2⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 22/25, [⟨17,35,22⟩, ⟨16,33,21⟩, ⟨16,32,20⟩, ⟨15,31,20⟩, ⟨15,31,19⟩, ⟨15,30,19⟩, ⟨14,29,19⟩, ⟨14,29,18⟩, ⟨13,27,17⟩, ⟨12,25,16⟩, ⟨12,24,15⟩, ⟨11,23,15⟩, ⟨11,23,14⟩, ⟨11,22,14⟩, ⟨10,21,13⟩, ⟨9,19,12⟩, ⟨9,18,11⟩, ⟨8,17,11⟩, ⟨8,16,10⟩, ⟨7,15,10⟩, ⟨7,15,9⟩, ⟨7,14,9⟩, ⟨6,13,8⟩, ⟨5,11,7⟩, ⟨5,10,6⟩, ⟨4,9,6⟩, ⟨4,9,5⟩, ⟨4,8,5⟩, ⟨3,7,5⟩, ⟨3,7,4⟩, ⟨2,5,3⟩, ⟨2,4,2⟩, ⟨1,3,2⟩, ⟨1,2,1⟩, ⟨0,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 24/25, [⟨20,38,19⟩, ⟨20,37,18⟩, ⟨19,36,18⟩, ⟨19,35,17⟩, ⟨18,34,17⟩, ⟨18,33,16⟩, ⟨17,32,16⟩, ⟨17,31,15⟩, ⟨16,30,15⟩, ⟨16,29,14⟩, ⟨15,29,14⟩, ⟨15,28,14⟩, ⟨15,27,13⟩, ⟨14,27,13⟩, ⟨14,26,13⟩, ⟨14,25,12⟩, ⟨13,25,12⟩, ⟨12,23,11⟩, ⟨11,21,10⟩, ⟨10,19,9⟩, ⟨9,17,8⟩, ⟨8,15,7⟩, ⟨7,14,7⟩, ⟨7,13,6⟩, ⟨6,12,6⟩, ⟨6,11,5⟩, ⟨5,10,5⟩, ⟨5,9,4⟩, ⟨4,8,4⟩, ⟨4,7,3⟩, ⟨3,7,3⟩, ⟨3,6,3⟩, ⟨3,5,2⟩, ⟨2,5,2⟩, ⟨2,4,2⟩, ⟨2,3,1⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨1,1,0⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 23/25, [⟨19,36,20⟩, ⟨18,35,20⟩, ⟨17,33,18⟩, ⟨16,31,17⟩, ⟨15,29,16⟩, ⟨14,27,15⟩, ⟨13,26,14⟩, ⟨13,25,14⟩, ⟨12,24,13⟩, ⟨12,23,13⟩, ⟨11,22,12⟩, ⟨10,20,11⟩, ⟨9,18,10⟩, ⟨8,16,9⟩, ⟨8,15,8⟩, ⟨7,14,8⟩, ⟨7,13,7⟩, ⟨6,12,7⟩, ⟨6,11,6⟩, ⟨5,10,5⟩, ⟨4,8,4⟩, ⟨3,6,3⟩, ⟨2,5,2⟩, ⟨2,4,2⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 23/25, [⟨17,36,22⟩, ⟨17,35,21⟩, ⟨16,35,21⟩, ⟨15,32,19⟩, ⟨14,31,18⟩, ⟨14,30,18⟩, ⟨13,29,17⟩, ⟨13,28,17⟩, ⟨13,27,16⟩, ⟨12,26,16⟩, ⟨12,25,15⟩, ⟨11,24,15⟩, ⟨11,24,14⟩, ⟨11,23,14⟩, ⟨10,22,13⟩, ⟨9,20,12⟩, ⟨9,19,11⟩, ⟨8,18,11⟩, ⟨8,17,10⟩, ⟨7,16,9⟩, ⟨7,15,9⟩, ⟨6,14,8⟩, ⟨6,13,8⟩, ⟨6,12,7⟩, ⟨5,12,7⟩, ⟨5,11,7⟩, ⟨4,9,5⟩, ⟨3,8,4⟩, ⟨3,7,4⟩, ⟨2,6,3⟩, ⟨2,5,3⟩, ⟨2,4,2⟩, ⟨1,3,2⟩, ⟨1,2,1⟩, ⟨0,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 24/25, [⟨19,38,20⟩, ⟨18,37,20⟩, ⟨18,36,19⟩, ⟨17,35,19⟩, ⟨17,34,18⟩, ⟨16,33,18⟩, ⟨16,32,17⟩, ⟨15,31,17⟩, ⟨15,30,16⟩, ⟨14,29,16⟩, ⟨14,29,15⟩, ⟨14,28,15⟩, ⟨13,27,15⟩, ⟨13,27,14⟩, ⟨13,26,14⟩, ⟨12,25,14⟩, ⟨12,25,13⟩, ⟨11,23,12⟩, ⟨10,21,11⟩, ⟨9,19,10⟩, ⟨8,17,9⟩, ⟨7,15,8⟩, ⟨7,14,7⟩, ⟨6,13,7⟩, ⟨6,12,6⟩, ⟨5,11,6⟩, ⟨5,10,5⟩, ⟨4,9,5⟩, ⟨4,8,4⟩, ⟨3,7,4⟩, ⟨3,7,3⟩, ⟨3,6,3⟩, ⟨2,5,3⟩, ⟨2,5,2⟩, ⟨2,4,2⟩, ⟨1,3,2⟩, ⟨1,3,1⟩, ⟨1,2,1⟩, ⟨0,1,1⟩, ⟨0,1,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 26/25, [⟨19,41,20⟩, ⟨18,40,20⟩, ⟨18,39,19⟩, ⟨17,38,19⟩, ⟨17,37,18⟩, ⟨16,36,18⟩, ⟨16,35,17⟩, ⟨15,33,16⟩, ⟨14,31,15⟩, ⟨13,29,14⟩, ⟨12,27,13⟩, ⟨11,25,12⟩, ⟨11,23,11⟩, ⟨10,23,11⟩, ⟨10,22,11⟩, ⟨10,21,10⟩, ⟨9,21,10⟩, ⟨9,20,10⟩, ⟨9,19,9⟩, ⟨8,19,9⟩, ⟨8,18,9⟩, ⟨8,17,8⟩, ⟨7,16,8⟩, ⟨7,15,7⟩, ⟨6,14,7⟩, ⟨6,13,6⟩, ⟨5,12,6⟩, ⟨5,11,5⟩, ⟨4,10,5⟩, ⟨4,9,4⟩, ⟨3,7,3⟩, ⟨2,5,2⟩, ⟨1,3,1⟩, ⟨0,1,0⟩]⟩,
  ⟨12/25, 1, [⟨18,39,20⟩, ⟨16,34,17⟩, ⟨15,32,16⟩, ⟨14,30,15⟩, ⟨13,28,14⟩, ⟨12,26,13⟩, ⟨11,24,12⟩, ⟨10,22,11⟩, ⟨9,20,10⟩, ⟨8,18,9⟩, ⟨7,16,8⟩, ⟨6,14,7⟩, ⟨5,11,5⟩, ⟨4,9,4⟩, ⟨3,7,3⟩, ⟨2,5,2⟩, ⟨1,3,1⟩, ⟨0,1,0⟩]⟩,
  ⟨3/5, 9/25, [⟨23,14,15⟩, ⟨22,13,15⟩, ⟨21,12,14⟩, ⟨20,12,13⟩, ⟨19,11,13⟩, ⟨19,11,12⟩, ⟨18,11,12⟩, ⟨17,10,11⟩, ⟨16,9,10⟩, ⟨15,9,10⟩, ⟨14,8,9⟩, ⟨13,7,8⟩, ⟨12,7,8⟩, ⟨11,7,7⟩, ⟨11,6,7⟩, ⟨9,5,6⟩, ⟨8,5,5⟩, ⟨7,4,5⟩, ⟨6,3,4⟩, ⟨5,3,3⟩, ⟨4,2,3⟩, ⟨4,2,2⟩, ⟨3,2,2⟩, ⟨2,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 28/25, [⟨19,44,20⟩, ⟨18,43,20⟩, ⟨18,42,19⟩, ⟨17,41,19⟩, ⟨17,40,18⟩, ⟨16,38,17⟩, ⟨15,36,16⟩, ⟨15,35,16⟩, ⟨14,34,16⟩, ⟨14,34,15⟩, ⟨14,33,15⟩, ⟨13,32,14⟩, ⟨13,31,14⟩, ⟨12,30,13⟩, ⟨12,29,13⟩, ⟨11,27,12⟩, ⟨11,26,12⟩, ⟨10,25,11⟩, ⟨10,24,11⟩, ⟨9,23,10⟩, ⟨9,22,10⟩, ⟨8,20,9⟩, ⟨7,18,8⟩, ⟨7,17,8⟩, ⟨7,16,7⟩, ⟨6,15,7⟩, ⟨6,14,6⟩, ⟨5,13,6⟩, ⟨5,12,5⟩, ⟨4,11,5⟩, ⟨4,10,4⟩, ⟨3,8,4⟩, ⟨3,8,3⟩, ⟨3,7,3⟩, ⟨2,6,3⟩, ⟨2,6,2⟩, ⟨2,5,2⟩, ⟨1,4,1⟩, ⟨1,3,1⟩, ⟨0,2,0⟩, ⟨0,1,0⟩]⟩,
  ⟨12/25, 29/25, [⟨19,46,20⟩, ⟨18,45,20⟩, ⟨17,41,18⟩, ⟨16,40,18⟩, ⟨16,39,17⟩, ⟨15,37,16⟩, ⟨14,35,15⟩, ⟨14,34,15⟩, ⟨13,33,14⟩, ⟨13,32,14⟩, ⟨12,31,13⟩, ⟨12,30,13⟩, ⟨11,28,12⟩, ⟨11,27,12⟩, ⟨10,26,11⟩, ⟨10,25,11⟩, ⟨9,23,10⟩, ⟨8,21,9⟩, ⟨8,20,9⟩, ⟨8,19,8⟩, ⟨7,18,8⟩, ⟨7,17,7⟩, ⟨6,16,7⟩, ⟨6,15,6⟩, ⟨5,13,6⟩, ⟨5,12,5⟩, ⟨4,11,5⟩, ⟨4,10,4⟩, ⟨3,8,3⟩, ⟨2,6,3⟩, ⟨2,6,2⟩, ⟨2,5,2⟩, ⟨1,4,1⟩, ⟨1,3,1⟩, ⟨0,2,0⟩, ⟨0,1,0⟩]⟩,
  ⟨14/25, 9/25, [⟨22,14,17⟩, ⟨21,13,16⟩, ⟨20,12,15⟩, ⟨19,12,15⟩, ⟨18,12,14⟩, ⟨18,11,14⟩, ⟨17,11,13⟩, ⟨16,10,13⟩, ⟨16,10,12⟩, ⟨15,9,11⟩, ⟨14,9,11⟩, ⟨13,8,10⟩, ⟨12,7,9⟩, ⟨11,7,9⟩, ⟨10,6,8⟩, ⟨9,6,7⟩, ⟨8,5,6⟩, ⟨7,4,5⟩, ⟨6,3,4⟩, ⟨5,3,4⟩, ⟨4,3,3⟩, ⟨4,2,3⟩, ⟨3,2,2⟩, ⟨2,1,2⟩, ⟨2,1,1⟩, ⟨1,0,0⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 9/25, [⟨19,13,18⟩, ⟨18,12,17⟩, ⟨18,12,16⟩, ⟨17,12,16⟩, ⟨17,11,15⟩, ⟨16,11,15⟩, ⟨15,10,14⟩, ⟨14,10,13⟩, ⟨13,9,12⟩, ⟨12,8,11⟩, ⟨11,8,10⟩, ⟨11,7,10⟩, ⟨10,7,9⟩, ⟨9,6,9⟩, ⟨9,6,8⟩, ⟨8,5,7⟩, ⟨6,4,6⟩, ⟨5,3,5⟩, ⟨5,3,4⟩, ⟨4,3,4⟩, ⟨4,2,3⟩, ⟨3,2,3⟩, ⟨2,1,2⟩, ⟨1,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨13/25, 8/25, [⟨20,12,19⟩, ⟨20,12,18⟩, ⟨19,11,17⟩, ⟨18,11,17⟩, ⟨17,10,16⟩, ⟨16,10,15⟩, ⟨16,9,14⟩, ⟨15,9,14⟩, ⟨14,9,13⟩, ⟨14,8,13⟩, ⟨13,8,12⟩, ⟨12,7,11⟩, ⟨11,7,10⟩, ⟨10,6,9⟩, ⟨9,5,8⟩, ⟨7,4,7⟩, ⟨7,4,6⟩, ⟨6,3,5⟩, ⟨5,3,5⟩, ⟨4,2,4⟩, ⟨3,2,3⟩, ⟨3,1,2⟩, ⟨2,1,2⟩, ⟨1,1,1⟩, ⟨1,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 4/5, [⟨15,31,23⟩, ⟨14,29,22⟩, ⟨14,28,21⟩, ⟨13,27,20⟩, ⟨12,25,19⟩, ⟨12,24,18⟩, ⟨11,23,17⟩, ⟨10,21,16⟩, ⟨10,20,15⟩, ⟨9,19,14⟩, ⟨8,17,13⟩, ⟨8,16,12⟩, ⟨7,15,11⟩, ⟨6,13,10⟩, ⟨6,12,9⟩, ⟨5,11,8⟩, ⟨4,9,7⟩, ⟨4,8,6⟩, ⟨3,7,5⟩, ⟨2,5,4⟩, ⟨2,4,3⟩, ⟨1,3,2⟩, ⟨0,1,1⟩, ⟨0,0,0⟩]⟩,
  ⟨11/25, 17/25, [⟨17,27,22⟩, ⟨16,25,21⟩, ⟨15,24,20⟩, ⟨15,23,19⟩, ⟨14,22,18⟩, ⟨13,21,17⟩, ⟨12,19,16⟩, ⟨11,17,14⟩, ⟨10,16,13⟩, ⟨9,15,12⟩, ⟨9,14,12⟩, ⟨8,13,11⟩, ⟨8,12,10⟩, ⟨7,11,9⟩, ⟨6,10,8⟩, ⟨5,8,7⟩, ⟨4,7,6⟩, ⟨4,6,5⟩, ⟨3,5,4⟩, ⟨2,4,3⟩, ⟨1,2,2⟩, ⟨0,0,0⟩]⟩,
  ⟨12/25, 8/25, [⟨19,12,20⟩, ⟨18,12,20⟩, ⟨17,11,19⟩, ⟨17,11,18⟩, ⟨16,10,17⟩, ⟨15,10,16⟩, ⟨14,9,16⟩, ⟨14,9,15⟩, ⟨13,9,14⟩, ⟨13,8,14⟩, ⟨12,8,13⟩, ⟨11,7,12⟩, ⟨10,7,11⟩, ⟨9,6,10⟩, ⟨8,5,9⟩, ⟨7,4,7⟩, ⟨6,4,7⟩, ⟨5,3,6⟩, ⟨5,3,5⟩, ⟨4,2,4⟩, ⟨3,2,3⟩, ⟨2,1,3⟩, ⟨2,1,2⟩, ⟨1,1,1⟩, ⟨1,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨2/5, 8/25, [⟨15,12,23⟩, ⟨14,11,22⟩, ⟨14,11,21⟩, ⟨13,11,20⟩, ⟨13,10,20⟩, ⟨12,9,18⟩, ⟨11,9,17⟩, ⟨11,8,16⟩, ⟨10,8,16⟩, ⟨10,8,15⟩, ⟨9,7,14⟩, ⟨8,6,12⟩, ⟨7,6,11⟩, ⟨7,5,10⟩, ⟨6,5,10⟩, ⟨5,4,8⟩, ⟨4,3,7⟩, ⟨4,3,6⟩, ⟨3,3,5⟩, ⟨3,2,5⟩, ⟨2,1,3⟩, ⟨1,1,2⟩, ⟨1,0,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨8/25, 11/25, [⟨12,17,27⟩, ⟨12,17,26⟩, ⟨11,15,24⟩, ⟨10,14,23⟩, ⟨10,14,22⟩, ⟨9,13,20⟩, ⟨9,12,19⟩, ⟨8,12,18⟩, ⟨8,11,18⟩, ⟨8,11,17⟩, ⟨7,10,16⟩, ⟨6,9,14⟩, ⟨6,8,13⟩, ⟨5,7,12⟩, ⟨5,7,11⟩, ⟨4,6,10⟩, ⟨4,6,9⟩, ⟨4,5,8⟩, ⟨3,4,7⟩, ⟨2,3,6⟩, ⟨2,3,5⟩, ⟨1,2,3⟩, ⟨1,1,2⟩, ⟨0,1,1⟩, ⟨0,0,1⟩, ⟨0,0,0⟩]⟩,
  ⟨7/25, 9/25, [⟨10,13,27⟩, ⟨10,12,25⟩, ⟨9,12,25⟩, ⟨9,12,24⟩, ⟨9,11,23⟩, ⟨8,11,22⟩, ⟨8,10,21⟩, ⟨7,9,19⟩, ⟨6,8,17⟩, ⟨6,8,16⟩, ⟨6,7,15⟩, ⟨5,7,15⟩, ⟨5,7,14⟩, ⟨5,6,13⟩, ⟨4,6,12⟩, ⟨4,5,11⟩, ⟨3,4,9⟩, ⟨3,3,7⟩, ⟨2,3,7⟩, ⟨2,3,6⟩, ⟨2,2,5⟩, ⟨1,2,4⟩, ⟨1,1,3⟩, ⟨0,0,1⟩]⟩
]

def placeTwoIndices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
def placeThreeIndices : List ℕ := [92, 1, 2, 20, 31, 25, 0, 39, 3, 52, 38, 43, 47, 51, 34, 56, 67, 71, 84, 70, 89, 86, 93, 94, 90, 95, 5, 87, 96, 26, 83, 80, 85, 97, 48, 6, 60, 68, 72, 4, 35, 66, 64, 69, 63, 62, 74, 36, 53, 44, 54, 98, 73, 7, 55, 49, 65, 99, 76, 11, 100, 27, 75, 9, 8, 40, 12, 14, 13, 10, 30, 22, 32, 41, 45, 33, 61, 101, 29, 15, 16, 23, 102, 17, 28, 24, 103, 18, 21, 19]

/-- Ordinary Lean kernel reduction, not native_decide. -/
theorem all_geometry_valid : geometries.all checkRow = true := by decide +kernel

theorem geometry_count : geometries.length = 104 := by decide
theorem rate_counts : placeTwoIndices.length = 92 ∧ placeThreeIndices.length = 90 := by decide

theorem source_cell_count :
    ((placeTwoIndices ++ placeThreeIndices).map (fun i =>
      ((geometries.getD i ⟨0,0,[]⟩).cells.length))).sum = 5122 := by decide

theorem source_indices_valid :
    (placeTwoIndices ++ placeThreeIndices).all (fun i => decide (i < geometries.length)) = true := by decide

/-- The full uniform divisor theorem for every geometry in the actual frozen table. -/
theorem frozen_row_cancellation {r : Row} (hr : r ∈ geometries)
    {N : ℕ} (hN : nstar ≤ N) (z : ℤ) : CancellationAt r N z := by
  apply checked_row_cancellation _ hN z
  exact List.all_eq_true.mp all_geometry_valid r hr

#print axioms all_geometry_valid
#print axioms frozen_row_cancellation


end CollatzConjecture.PadePrimeGeometry
