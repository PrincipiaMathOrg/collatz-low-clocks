import Mathlib
namespace CollatzConjecture.TriplingClockNineWeakTightBudget
set_option maxHeartbeats 6500000

/-- The weak signed bridge at d=2,D=5 pays the helper (32v-2)/3. -/
def helper (v : ℕ) := (32*v-2)/3
def wallet (B : ℕ) := (81*B+20)/64

theorem physical_ray {B v : ℕ} (ad : B%9=1) (shape : 243*B=4+2048*v)
    (deep : 256∣v+1) : ∃ k : ℕ, B=2263276+4718592*k ∧
      v=268543+559872*k ∧ helper v=2864458+5971968*k := by
  obtain ⟨t,ht⟩:=deep
  have cv : v=268543+559872*(v/559872) := by omega
  exact ⟨v/559872,by omega,cv,by unfold helper;omega⟩

theorem exact {B v : ℕ} (ad : B%9=1) (shape : 243*B=4+2048*v)
    (deep : 256∣v+1) : 81*B=64*helper v+44 ∧ wallet B=helper v+1 := by
  obtain ⟨k,b,_,c⟩:=physical_ray ad shape deep
  unfold wallet
  omega

/-- Exact least integer budget for strict purchase at the helper's face value. -/
theorem affordable_iff {B v r : ℕ} (ad : B%9=1) (shape : 243*B=4+2048*v)
    (deep : 256∣v+1) : helper v < r ↔ wallet B ≤ r := by
  have h:=(exact ad shape deep).2
  omega

/-- Every lower asymptotic slope misses an entire tail of these parents,
even if its numerator has a fixed additive credit. -/
theorem tail_obstruction {p q : ℕ} (qpos : 0 < q) (low : 64*p < 81*q) (credit : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      (p*(2263276+4718592*k)+credit)/q ≤ helper (268543+559872*k) := by
  have diff : 4718592*p+1 ≤ 5971968*q := by omega
  refine ⟨2263276*p+credit,?_⟩
  intro k hk
  have gap := Nat.mul_le_mul_right k diff
  have c : helper (268543+559872*k)=2864458+5971968*k := by unfold helper;omega
  rw [c]
  apply Nat.le_trans (Nat.div_le_div_right (c:=q) (show p*(2263276+4718592*k)+credit ≤ (2864458+5971968*k)*q by
    simp only [Nat.add_mul,Nat.one_mul] at gap
    rw [Nat.mul_add,Nat.add_mul]
    have eq₁ : p*(4718592*k)=4718592*p*k := by ring
    have eq₂ : 5971968*k*q=5971968*q*k := by ring
    have eq₃ : p*2263276=2263276*p := Nat.mul_comm .. 
    omega))
  simp [Nat.mul_div_cancel _ qpos]

#print axioms physical_ray
#print axioms affordable_iff
#print axioms tail_obstruction
end CollatzConjecture.TriplingClockNineWeakTightBudget
