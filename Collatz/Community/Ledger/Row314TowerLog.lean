import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314TowerLog
open Row314OwnOneFullGradeTable (grades grade)
open Row314FlexiblePrice (own_cap)
open Row314TwoFamilyIndependentPointed (fee)
set_option maxHeartbeats 70000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8192

/-- For each ternary unit choose the clock in [84,245] sending it to
50 modulo 243. The same clock plus 47 sends it to 70. -/
def clocks : Array ℕ := #[
  0, 209, 208, 0, 207, 186, 0, 139, 206, 0, 185, 88, 0, 201, 138, 0, 205, 176, 0, 215, 184, 0, 87, 144, 0, 163, 200,
  0, 137, 172, 0, 189, 204, 0, 175, 116, 0, 113, 214, 0, 183, 156, 0, 241, 86, 0, 143, 148, 0, 231, 162, 0, 199, 110,
  0, 227, 136, 0, 171, 222, 0, 211, 188, 0, 203, 178, 0, 165, 174, 0, 115, 158, 0, 233, 112, 0, 213, 180, 0, 235, 182,
  0, 155, 100, 0, 153, 240, 0, 85, 98, 0, 131, 142, 0, 147, 192, 0, 151, 230, 0, 161, 238, 0, 195, 198, 0, 109, 92,
  0, 245, 226, 0, 135, 96, 0, 121, 170, 0, 221, 106, 0, 129, 210, 0, 187, 140, 0, 89, 202, 0, 177, 216, 0, 145, 164,
  0, 173, 190, 0, 117, 114, 0, 157, 242, 0, 149, 232, 0, 111, 228, 0, 223, 212, 0, 179, 166, 0, 159, 234, 0, 181, 236,
  0, 101, 154, 0, 99, 132, 0, 193, 152, 0, 239, 196, 0, 93, 84, 0, 97, 122, 0, 107, 130, 0, 141, 90, 0, 217, 146,
  0, 191, 118, 0, 243, 150, 0, 229, 224, 0, 167, 160, 0, 237, 102, 0, 133, 194, 0, 197, 94, 0, 123, 108, 0, 91, 218,
  0, 119, 244, 0, 225, 168, 0, 103, 134, 0, 95, 124, 0, 219, 120, 0, 169, 104, 0, 125, 220, 0, 105, 126, 0, 127, 128]

def atUnit (t : ℕ) : ℕ := clocks.getD t 0

theorem pick_both (w : ℕ) (unit : w%3≠0) :
    ∃ i, 84 ≤ i ∧ i ≤ 245 ∧ (2^i*w)%243=50 ∧ (2^(i+47)*w)%243=70 := by
  have tab : ∀ t : Fin 243, t.val%3≠0 →
      84 ≤ atUnit t.val ∧ atUnit t.val ≤ 245 ∧
        (2^(atUnit t.val)*t.val)%243=50 := by decide +kernel
  have small : (w%243)%3≠0 := by omega
  obtain ⟨lo,hi,e⟩ := tab ⟨w%243,Nat.mod_lt _ (by decide)⟩ small
  let i := atUnit (w%243)
  have point : (2^i*w)%243=50 := by
    have same : (2^i*(w%243))%243=(2^i*w)%243 := Nat.mul_mod_mod _ _ _
    exact same.symm.trans e
  refine ⟨i,lo,hi,point,?_⟩
  rw [pow_add,Nat.mul_comm (2^i),Nat.mul_assoc,Nat.mul_mod,point]
  decide

theorem upper (q : ℕ) : grade q ≤ 8 := by
  have every : ∀ i : Fin 729, grades.getD i.val 0 ≤ 8 := by decide +kernel
  exact every ⟨q%729,Nat.mod_lt _ (by decide)⟩

theorem cap {c : ℕ} (one : c%576=82) : fee c ≤ 2^352 := by
  rw [fee,Row314TwoFamilyPrice.off_six grade (by omega)]
  refine (own_cap grade one).trans ?_
  unfold Row314FootRank.factor
  apply Nat.pow_le_pow_right (by decide)
  have := (Nat.min_le_right 15 _).trans (upper (Row314FootRank.idx c))
  omega

#print axioms pick_both
#print axioms upper
#print axioms cap
end CollatzConjecture.Row314TowerLog
