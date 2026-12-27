import Collatz.Ledger.MixedAffinePeriods
import Collatz.Ledger.PowerPigeonBits

/-!
# Summing the costs of nearby exponent gaps

Two solutions of a·3^i ≡ b modulo 2^(j+3) are at least 2^j apart.
Counting by powers of two keeps the total linear in the width and bit budget.
-/
namespace CollatzConjecture.MixedAffine
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

variable {a b i j w k : ℕ}

def layers (a b k i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, if b ≡ a*3^i [MOD 2^(j+1)] then 1 else 0

def census (a b w j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w, if b ≡ a*3^i [MOD 2^(j+1)] then 1 else 0

def diff (a b i : ℕ) : ℤ := (a:ℤ)*3^i-b

theorem test_dvd (a b i j : ℕ) :
    b ≡ a*3^i [MOD 2^j] ↔ (2:ℤ)^j ∣ diff a b i := by
  rw [Nat.modEq_iff_dvd,diff]
  push_cast
  rfl

theorem exact_layers (u : ¬ b ≡ a*3^i [MOD 2^k]) :
    Exact (layers a b k i) (diff a b i) := by
  induction k with
  | zero => exact False.elim (u (by simp [Nat.ModEq];omega))
  | succ k ih =>
    rw [layers,Finset.sum_range_succ,ite_eq_right u,add_zero]
    by_cases h : b ≡ a*3^i [MOD 2^k]
    · have z : ∀ j ∈ Finset.range k, b ≡ a*3^i [MOD 2^(j+1)] :=
        fun j hj => h.of_dvd (pow_dvd_pow _ (Finset.mem_range.mp hj))
      rw [Finset.sum_congr rfl (g:=fun _=> (1:ℕ)) fun j hj=>ite_eq_left (z j hj)]
      simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
      exact ⟨(test_dvd ..).mp h, fun e => u ((test_dvd ..).mpr e)⟩
    exact ih h

theorem layers_pos (o : a%2=1) (v : b%2=1)
    (u : ¬ b ≡ a*3^i [MOD 2^k]) : 0 < layers a b k i := by
  by_contra h
  have e := (exact_layers u).2
  rw [show layers a b k i=0 by omega] at e
  apply e
  rw [←test_dvd]
  unfold Nat.ModEq
  rw [Nat.mul_mod]
  norm_num [o,v,Arm.pow_odd]

theorem unique_slot (o : a%2=1) {s t : ℕ} (c : s ≤ t)
    (l : b ≡ a*3^s [MOD 2^(j+3)]) (r : b ≡ a*3^t [MOD 2^(j+3)])
    (e : s/2^j=t/2^j) : s=t := by
  have p : a*3^s%2=1 := by rw [Nat.mul_mod,o,Arm.pow_odd]
  have m : a*3^s*3^0 ≡ a*3^s*3^(t-s) [MOD 2^(j+3)] := by
    rw [pow_zero,mul_one,Nat.mul_assoc,←pow_add,Nat.add_sub_of_le c]
    exact l.symm.trans r
  have f : t-s < 2^j := by
    have a₁ := Nat.div_add_mod s (2^j)
    rw [e] at a₁
    have a₂ := Nat.div_add_mod t (2^j)
    have := Nat.mod_lt t (by positivity : 0 < 2^j)
    omega
  have := PowerPigeon.power_injective (Nat.zero_le _) f (PowerPigeon.cancelOdd p m)
  omega

theorem crude (a b w j : ℕ) : census a b w j ≤ w := by
  rw [census,Finset.sum_boole,Nat.cast_id]
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

theorem spaced (o : a%2=1) (b w j : ℕ) : census a b w (j+2) ≤ w/2^j+1 := by
  rw [census,Finset.sum_boole,Nat.cast_id,←Finset.card_range (w/2^j+1)]
  apply Finset.card_le_card_of_injOn (fun i => i/2^j)
  · intro i h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp h).1).le))
  intro i hi l hl e
  have u:= (Finset.mem_filter.mp hi).2
  have v:= (Finset.mem_filter.mp hl).2
  rcases le_total i l with c|c
  · exact unique_slot o c u v e
  exact (unique_slot o c v u e.symm).symm

theorem geometric (w k : ℕ) : (∑ i ∈ Finset.range k, w/2^i) ≤ 2*w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ' (2:ℕ),←Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    have := ih (w/2)
    omega

theorem layer_total (o : a%2=1) (b w k : ℕ) :
    (∑ i ∈ Finset.range w, layers a b k i) ≤ 4*w+k := by
  unfold layers
  rw [Finset.sum_comm]
  change (∑ j ∈ Finset.range k, census a b w j) ≤ _
  have r : (∑ j ∈ Finset.range k, census a b w (j+2)) ≤ 2*w+k := by
    apply (Finset.sum_le_sum (fun j _ => spaced o b w j)).trans
    rw [Finset.sum_add_distrib]
    simpa using Nat.add_le_add_right (geometric w k) k
  have h : (∑ j ∈ Finset.range k, census a b w j) ≤
      ∑ j ∈ Finset.range (k+2), census a b w j := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    omega
  rw [Finset.sum_range_succ',Finset.sum_range_succ'] at h
  change (∑ j ∈ Finset.range k, census a b w j) ≤
      (∑ j ∈ Finset.range k, census a b w (j+2)) + census a b w 1 + census a b w 0 at h
  have := crude a b w 0
  have := crude a b w 1
  omega

#print axioms exact_layers
#print axioms spaced
#print axioms layer_total
end CollatzConjecture.MixedAffine
