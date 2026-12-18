import Collatz.Community.Ledger.Row314LowerAnchor

namespace CollatzConjecture.Row314ShortUnitAnchor
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314CostedPointed (K)
open Row314PositiveFloor (Pool)
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

/-- The residue needed by the actual original six-gate purchase has a
representative on the interval whose negative endpoint admits a ten-step slide. -/
theorem pick (w : ℕ) (unit : w%3 ≠ 0) :
    ∃ i, 34 ≤ i ∧ i ≤ 195 ∧ (2^i*w)%243=50 := by
  obtain ⟨j,jlo,jhi,hit,_⟩ := Row314TowerLog.pick_both w unit
  by_cases small : j ≤ 195
  · exact ⟨j,by omega,small,hit⟩
  let i := j-162
  have eq : j=i+162 := by dsimp [i]; omega
  refine ⟨i,by dsimp [i]; omega,by dsimp [i]; omega,?_⟩
  rwa [eq,pow_add,Nat.mul_right_comm (2^i) (2^162) w,Nat.mul_mod (2^i*w) (2^162),
    show (2:ℕ)^162%243=1 by decide +kernel,Nat.mul_one,Nat.mod_mod] at hit

variable {P : ℕ → Prop} {w R : ℕ}

/-- The six-gate ticket is followed by five ten-step slides and one descent,
all under the original pool. -/
theorem anchor (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (unit : w%3 ≠ 0)
    (reserve : K*(2^616*w) ≤ R) : P w ↔ P (2^86*w-1) := by
  obtain ⟨i,lo,hi,res⟩ := pick w unit
  have budget {a : ℕ} (le : a ≤ 2^616) : K*(a*w) ≤ R :=
    (Nat.mul_le_mul_left K (Nat.mul_le_mul_right w le)).trans reserve
  have initial : K*(2^416*(32*(2^i*w))) ≤ R := by
    rw [show 2^416*(32*(2^i*w))=2^(421+i)*w by rw [pow_add]; ring]
    exact budget (Nat.pow_le_pow_right (by decide) (by omega))
  have slide {j : ℕ} (jl : 36 ≤ j) (jh : j+10 ≤ 247) :
      P (2^j*w-1) ↔ P (2^(j+10)*w-1) := by
    apply (Row314MinusSpan.slide inv pool wp jl ?_).symm
    rw [show L*(36864*(2^(j+10)*w))=K*((2^30*36864*2^(j+10))*w) by unfold L; ring]
    apply budget
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) jh)).trans
      (by decide +kernel : (2:ℕ)^30*36864*2^247 ≤ 2^616)
  let j := i+2
  have jl : 36 ≤ j := by dsimp [j]; omega
  have jh : j ≤ 197 := by dsimp [j]; omega
  have first := Row314LowerAnchor.lift_zero inv pool wp (by omega : 1 ≤ i) res initial
  have h := first.trans (Row314TowerZero.minus_line inv j w wp).symm
  have endpt := (slide (j:=j) jl (by omega)).trans
    ((slide (j:=j+10) (by omega) (by omega)).trans
    ((slide (j:=j+20) (by omega) (by omega)).trans
    ((slide (j:=j+30) (by omega) (by omega)).trans
     (slide (j:=j+40) (by omega) (by omega)))))
  apply h.trans (endpt.trans (Row314MinusSpan.descend inv pool wp (by omega : 86 ≤ j+50) ?_))
  rw [← Nat.mul_assoc (2^68),← pow_add]
  exact budget (Nat.pow_le_pow_right (by decide) (by omega))

/-- Both absolute high signs now read the original unit at the reserve of the
positive-to-negative bridge. -/
theorem high (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (unit : w%3 ≠ 0)
    (reserve : K*(2^645*w) ≤ R) :
    (P (3^86*w-1) ↔ P w) ∧ (P (1+3^65*w) ↔ P w) := by
  have fit : K*(2^616*w) ≤ R :=
    (Nat.mul_le_mul_left K (Nat.mul_le_mul_right w
      (by decide +kernel : (2:ℕ)^616 ≤ 2^645))).trans reserve
  have base := (anchor inv pool wp unit fit).symm
  exact ⟨(Row314TowerZero.minus_line inv 86 w wp).symm.trans base,
    (Row314SignBridge.joined inv pool wp unit reserve).trans base⟩

#print axioms pick
#print axioms anchor
#print axioms high
end CollatzConjecture.Row314ShortUnitAnchor
