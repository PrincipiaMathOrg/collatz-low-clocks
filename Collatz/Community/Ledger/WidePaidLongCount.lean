import Mathlib
import Collatz.Community.Ledger.WidePaidResidues
import Collatz.Community.Ledger.WidePaidEnumeration

/-! Uniform estimates for summing the late-clock rotation bound of n-d6da3a4496. -/
namespace CollatzConjecture.WidePaidLongCount
open Finset

/-- One rational-grid bound costs at most 6/H^6 of the parent progression. -/
theorem grid_budget {H J E q Q N : ℝ} (hH : 1 ≤ H) (hJ : 1 ≤ J)
    (density : E * H^6 ≤ J) (grid : J * H^6 ≤ q)
    (leQ : q ≤ Q) (population : Q^2 ≤ N) :
    E/J + 2*J/Q + 2*J/q + Q/N ≤ 6/H^6 := by
  have hpos : 0 < H^6 := by positivity
  have den := (le_mul_of_one_le_left hpos.le hJ).trans grid
  have qp : 0 < q := hpos.trans_le den
  have Qp : 0 < Q := qp.trans_le leQ
  have Np : 0 < N := (sq_pos_of_pos Qp).trans_le population
  have mass : E/J ≤ 1/H^6 := (div_le_div_iff₀ (by linarith) hpos).mpr (by simpa using density)
  have gridq : J/q ≤ 1/H^6 := (div_le_div_iff₀ qp hpos).mpr (by simpa using grid)
  have gridQ : J/Q ≤ 1/H^6 := (div_le_div_iff₀ Qp hpos).mpr (by simpa using grid.trans leQ)
  have rem : Q/N ≤ 1/H^6 := (div_le_div_iff₀ Np hpos).mpr (by simpa [pow_two] using (mul_le_mul_of_nonneg_left (den.trans leQ) Qp.le).trans (by simpa [pow_two] using population))
  simp only [div_eq_mul_inv, one_mul, mul_assoc] at mass gridq gridQ rem ⊢
  linarith only [mass, gridq, gridQ, rem]

/-- Summing the grid bounds over all clock, odd-count and offset triples costs at most 1%. -/
theorem union_budget {ι : Type*} (keys : Finset ι) (visitors : ι → Finset ℕ) {H N : ℕ}
    (large : 32 ≤ H) (many : keys.card ≤ (2*H+1)^3)
    (each : ∀ i ∈ keys, (visitors i).card * H^6 ≤ 6*N) :
    100 * (keys.biUnion visitors).card ≤ N := by
  have union := card_biUnion_le (s := keys) (t := visitors)
  have summed := sum_le_sum each
  rw [← sum_mul, sum_const, nsmul_eq_mul] at summed
  have bound := (Nat.mul_le_mul_right (H^6) union).trans summed
  have cube : (2*H+1)^3 ≤ (3*H)^3 := Nat.pow_le_pow_left (by omega) 3
  have high : 16200 ≤ H^3 := (by decide : 16200 ≤ (32:ℕ)^3).trans (Nat.pow_le_pow_left large 3)
  have budget : 100*keys.card*6 ≤ H^6 := calc
    100*keys.card*6 ≤ 100*(3*H)^3*6 := by gcongr; exact many.trans cube
    _ = 16200*H^3 := by ring
    _ ≤ H^3*H^3 := Nat.mul_le_mul_right _ high
    _ = H^6 := by ring
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < H^6)
  calc
    100 * (keys.biUnion visitors).card * H^6 = 100*((keys.biUnion visitors).card*H^6) := by ring
    _ ≤ 100*(keys.card*(6*N)) := Nat.mul_le_mul_left _ bound
    _ = (100*keys.card*6)*N := by ring
    _ ≤ H^6*N := Nat.mul_le_mul_right _ budget
    _ = N*H^6 := Nat.mul_comm ..

/-- Translate the grid-discrepancy conclusion for one set of parent indices into cardinalities. -/
theorem one_grid {H J E q Q N V : ℕ} (hH : 1 ≤ H) (hJ : 1 ≤ J)
    (density : E*H^6 ≤ J) (grid : J*H^6 ≤ q) (leQ : q ≤ Q) (population : Q^2 ≤ N)
    (disc : (V : ℝ) ≤ N * ((E:ℝ)/J + 2*(J:ℝ)/Q + 2*(J:ℝ)/q) + q) :
    V * H^6 ≤ 6*N := by
  have qpos : 0 < q := (Nat.mul_pos (by omega : 0 < J) (by positivity : 0 < H^6)).trans_le grid
  have Qpos : 0 < Q := qpos.trans_le leQ
  have Npos : 0 < N := (by positivity : 0 < Q^2).trans_le population
  have Nreal : (0:ℝ) < N := by exact_mod_cast Npos
  have Hreal : (0:ℝ) < (H:ℝ)^6 := by positivity
  have budget := grid_budget (H := (H:ℝ)) (J := (J:ℝ)) (E := (E:ℝ)) (q := (q:ℝ)) (Q := (Q:ℝ)) (N := (N:ℝ)) (by exact_mod_cast hH) (by exact_mod_cast hJ) (by exact_mod_cast density) (by exact_mod_cast grid) (by exact_mod_cast leQ) (by exact_mod_cast population)
  have upper := mul_le_mul_of_nonneg_left budget Nreal.le
  rw [mul_add, mul_comm (N:ℝ) ((Q:ℝ)/N), div_mul_cancel₀ _ Nreal.ne'] at upper
  have Vle : (V:ℝ) ≤ N*(6/(H:ℝ)^6) := by linarith only [disc, upper, (by exact_mod_cast leQ : (q:ℝ) ≤ Q)]
  rw [← mul_div_assoc] at Vle
  have cleared := (le_div_iff₀ Hreal).mp Vle
  exact_mod_cast (by simpa only [mul_comm (N:ℝ) 6] using cleared : (V:ℝ)*(H:ℝ)^6 ≤ 6*(N:ℝ))

private theorem grid_size {H : ℕ} (hH : 1024 ≤ H) :
    2^(WidePaidResidues.prefixLength H) * H^6 ≤ H^220 := by
  have shell := Nat.log2_self_le (by omega : H ≠ 0)
  have bins : 2^(WidePaidResidues.prefixLength H) ≤ (2*H)^192 := by
    unfold WidePaidResidues.prefixLength
    rw [Nat.mul_comm 192, pow_mul, pow_succ (2:ℕ) H.log2]
    apply Nat.pow_le_pow_left
    omega
  have constant : 2^192 ≤ H^22 := (by decide +kernel : 2^192 ≤ (1024:ℕ)^22).trans (Nat.pow_le_pow_left hH 22)
  calc
    2^(WidePaidResidues.prefixLength H) * H^6 ≤ (2*H)^192 * H^6 := Nat.mul_le_mul_right _ bins
    _ = 2^192*H^198 := by rw [mul_pow]; ring
    _ ≤ H^22*H^198 := Nat.mul_le_mul_right _ constant
    _ = H^220 := by rw [← pow_add]

def triples (H : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (2*H+1)).product ((range (2*H+1)).product (range (2*H+1)))

/-- For the full family, estimates for individual rotations give a bound on the
number of distinct late visitors, including parents counted on several clocks. -/
theorem late_union_bound {m : ℕ} (hm : 33 ≤ m) (vis : ℕ × ℕ × ℕ → Finset ℕ) :
    let H := 1000*m
    let N := WidePaidEnumeration.count m
    let Q : ℕ := 2^(100*m)
    let k := WidePaidResidues.prefixLength H
    let J : ℕ := 2^k
    (∀ i ∈ triples H, vis i = ∅ ∨ ∃ q : ℕ, H^220 ≤ q ∧ q ≤ Q ∧
      ((vis i).card : ℝ) ≤ N * (((WidePaidResidues.eligible k).card : ℝ)/J +
        2*(J:ℝ)/Q + 2*(J:ℝ)/q) + q) →
    100 * ((triples H).biUnion vis).card ≤ N := by
  intro H N Q k J cover
  apply union_budget (triples H) vis (H := H) (by dsimp [H]; omega)
  · simp [triples, pow_succ, Nat.mul_assoc]
  intro i hi
  rcases cover i hi with empty | ⟨q, lo, top, disc⟩
  · simp [empty]
  have size := grid_size (H := H) (by dsimp [H]; omega)
  have population : Q^2 ≤ N := by
    dsimp [Q,N]
    rw [← pow_mul, show 100*m*2=200*m by ring]
    exact WidePaidEnumeration.count_lower (by omega)
  exact one_grid (H := H) (J := J) (by change 1 ≤ 1000*m; omega) (by change 1 ≤ 2^k; exact Nat.one_le_two_pow) (WidePaidResidues.card_bound_at_height H) (size.trans lo) top population disc

#print axioms grid_budget
#print axioms union_budget
#print axioms one_grid
#print axioms late_union_bound

end CollatzConjecture.WidePaidLongCount
