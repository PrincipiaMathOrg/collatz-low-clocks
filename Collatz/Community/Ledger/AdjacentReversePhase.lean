import Collatz.Community.Ledger.PredecessorMixedPhase
import Collatz.Community.Ledger.AdjacentEighteen
namespace CollatzConjecture.AdjacentReversePhase
open private b0 from Collatz.Community.Ledger.AdjacentEighteen
open private evaluate sound from Collatz.Community.Ledger.PredecessorMixedPhase
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def first : ℕ := 7965782359839744237279463881841199383268762025693261338906497834219505462493646
def step : ℕ := 3^168
def index (i : ℕ) := first+step*i

private theorem base : (2:ℕ)^(781+54*first) ≡ 70247 [MOD 3^172] := by
  have h:=sound (3^172) 274 (781+54*first) (by decide +kernel)
  have e : evaluate (3^172) 274 (781+54*first)=70247 := by decide_cbv
  rw [e] at h;exact h.symm

private theorem cycle : (2:ℕ)^(54*step) ≡ 1 [MOD 3^172] := by
  have h:=sound (3^172) 274 (54*step) (by decide +kernel)
  have e : evaluate (3^172) 274 (54*step)=1 := by decide_cbv
  rw [e] at h;exact h.symm

theorem residue (i : ℕ) : (2:ℕ)^(781+54*index i) ≡ 70247 [MOD 3^172] := by
  rw [show 781+54*index i=(781+54*first)+(54*step)*i by unfold index;ring,pow_add,pow_mul]
  simpa using base.mul (cycle.pow i)

theorem divides (i : ℕ) : 3^172 ∣ (2:ℕ)^(781+54*index i)-70247 := by
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 17 ≤ 781+54*index i by omega)
  exact (Nat.modEq_iff_dvd' (show 70247≤(2:ℕ)^(781+54*index i) by omega)).mp (residue i).symm

/-- Every residue class of the 18-step forward certificate contains arbitrarily large bought inputs. -/
theorem every (r : Fin 32768) (N : ℕ) : ∃ i,N < index i ∧ index i%32768=r.val := by
  let j:=(25057*(32768+r.val-first%32768))%32768
  have hi:=r.isLt
  have fp : first%32768=16846 := by decide +kernel
  have sp : step%32768=8737 := by decide +kernel
  have outcome : index (j+32768*(N+1))%32768=r.val := by
    unfold index
    rw [Nat.add_mod,Nat.mul_mod,fp,sp]
    dsimp only [j]
    rw [fp]
    omega
  refine ⟨j+32768*(N+1),?_,outcome⟩
  have atleast : 1 ≤ step := by decide +kernel
  have lb:=Nat.mul_le_mul_right (j+32768*(N+1)) atleast
  unfold index;omega

def wall (u : ℕ) := index (334834+360448*u)

theorem wall_row (u : ℕ) : wall u%32768=0 ∧ wall u%11=2 ∧ 112≤wall u := by
  have f0 : first%32768=16846 := by decide +kernel
  have f1 : first%11=10 := by decide +kernel
  have s0 : step%32768=8737 := by decide +kernel
  have s1 : step%11=5 := by decide +kernel
  have big : 112≤first := by decide +kernel
  unfold wall index
  constructor
  · rw [Nat.add_mod,Nat.mul_mod,f0,s0];omega
  constructor
  · rw [Nat.add_mod,Nat.mul_mod,f1,s1];omega
  omega

theorem misses (u : ℕ) : AdjacentPhaseTree.passes AdjacentEighteen.chart (wall u)=false := by
  have zero:=(wall_row u).1
  unfold AdjacentEighteen.chart
  simp only [AdjacentPhaseTree.passes,
    ite_eq_left (show wall u%2=0 by omega),ite_eq_left (show wall u/2%2=0 by omega),
    ite_eq_left (show wall u/2/2%2=0 by omega),ite_eq_left (show wall u/2/2/2%2=0 by omega),
    ite_eq_left (show wall u/2/2/2/2%2=0 by omega)]
  have oddzero (v : ℕ) (hz : v%1024=0) :
      AdjacentPhaseTree.passes b0 v=false := by
    unfold b0
    simp only [AdjacentPhaseTree.passes,
      ite_eq_left (show v%2=0 by omega),ite_eq_left (show v/2%2=0 by omega),
      ite_eq_left (show v/2/2%2=0 by omega),ite_eq_left (show v/2/2/2%2=0 by omega),
      ite_eq_left (show v/2/2/2/2%2=0 by omega),ite_eq_left (show v/2/2/2/2/2%2=0 by omega),
      ite_eq_left (show v/2/2/2/2/2/2%2=0 by omega),ite_eq_left (show v/2/2/2/2/2/2/2%2=0 by omega),
      ite_eq_left (show v/2/2/2/2/2/2/2/2%2=0 by omega),ite_eq_left (show v/2/2/2/2/2/2/2/2/2%2=0 by omega)]
  exact oddzero _ (by omega)

#print axioms divides
#print axioms every
#print axioms misses
end CollatzConjecture.AdjacentReversePhase
