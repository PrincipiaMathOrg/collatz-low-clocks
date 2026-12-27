import Collatz.Community.Ledger.SignedPairSeparation
import Collatz.Community.Ledger.OriginalTwoRowWords
import Collatz.Community.Ledger.ReverseTypedFrontier

namespace CollatzConjecture.OriginalTwoRowWall
open Function OriginalTwoRowWords SignedOrbitRatio
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def b303 : List (ℕ×ℕ) := [(2101,18910),(3151,9455),(4726,14182),(2363,7091),(3544,10636),(1772,5318),(886,2659),(443,3988),(664,1994),(332,997),(166,1495),(83,2242),(124,1121),(62,1681),(31,2521),(46,3781),(23,5671),(34,8506),(17,4253),(25,6379),(37,9568),(55,4784),(82,2392),(41,1196),(61,598),(91,299),(136,448),(68,224),(34,112),(17,56),(25,28),(37,14),(55,7),(82,10),(41,5),(61,7),(91,10),(136,5),(68,7),(34,10),(17,5),(25,7),(37,10),(55,5),(82,7),(41,10),(61,5),(91,7),(136,10),(68,5),(34,7),(17,10),(25,5),(37,7),(55,10),(82,5),(41,7),(61,10),(91,5),(136,7),(68,10),(34,5),(17,7),(25,10),(37,5)]
private def b314 : List (ℕ×ℕ) := [(11470,103231),(5735,154846),(8602,77423),(4301,116134),(6451,58067),(9676,87100),(4838,43550),(2419,21775),(3628,32662),(1814,16331),(907,24496),(1360,12248),(680,6124),(340,3062),(170,1531),(85,2296),(127,1148),(190,574),(95,287),(142,430),(71,215),(106,322),(53,161),(79,241),(118,361),(59,541),(88,811),(44,1216),(22,608),(11,304),(16,152),(8,76),(4,38),(2,19),(1,28),(1,14),(1,7),(1,10),(1,5)]

private theorem signed (r : Bool) (j : ℕ) :
    neg^[j] (seed r)≤160000 ∧ neg^[j] (9*seed r+1)≤160000 ∧ neg^[j] (seed r)≠neg^[j] (9*seed r+1) := by
  cases r
  · exact SignedPairSeparation.orbit (book:=b303) (by decide +kernel) (by decide +kernel) j
  exact SignedPairSeparation.orbit (book:=b314) (by decide +kernel) (by decide +kernel) j

theorem shape (r : Bool) (t : ℕ) : value r t+seed r=2^(exponent t) := by
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t by unfold exponent;omega)
  cases r <;> simp only [value,seed,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem horizon (r : Bool) (t : ℕ) : IndependentParentEndpoints.horizon (value r t)<exponent t := by
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t by unfold exponent;omega)
  have form:=shape r t
  have sp : 0<seed r ∧ seed r≤11470 := by cases r <;> decide
  have log : (value r t).log2<exponent t := (Nat.log2_lt (by omega)).mpr (by omega)
  unfold IndependentParentEndpoints.horizon exponent at *;omega

theorem bound {r : Bool} {t j : ℕ} (lim : j≤exponent t) : value r t ≤ seed r*shortcutStep^[j] (value r t) := by
  apply ExactGateReflection.bound (by cases r <;> decide)
  rw [shape];exact pow_dvd_pow 2 lim

theorem apart (r : Bool) (t j : ℕ) (lim : j≤exponent t) :
    shortcutStep^[j] (value r t)≠shortcutStep^[j] (9*value r t-1) := by
  obtain ⟨lo,hi,miss⟩:=signed r (exponent t)
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 42≤exponent t by unfold exponent;omega)
  have form:=shape r t
  have sp : 0<seed r ∧ seed r≤11470 := by cases r <;> decide
  exact SignedPairSeparation.apart sp.1 form (by omega) lo hi miss lim

def witness (t : ℕ) := AllDyadicPhysicalGates.gate (exponent t-10)

theorem geometry (r : Bool) (t : ℕ) :
    value r t ≤ 8*witness t ∧ witness t<196609*ReverseTypedFrontier.size (value r t) := by
  let x:=value r t
  let H:=IndependentParentEndpoints.horizon x
  let z:=(2:ℕ)^(exponent t-10)
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t-10 by unfold exponent;omega)
  have split : (2:ℕ)^(exponent t)=1024*z := by
    dsimp [z];rw [show (1024:ℕ)=2^10 by decide,←pow_add];congr 1;unfold exponent;omega
  have eq:=shape r t
  have w : witness t=243*z-1430 := rfl
  obtain ⟨j,lim,small⟩:=IndependentParentEndpoints.attains x H
  have upto : H<exponent t := horizon r t
  have floor:=bound (r:=r) (t:=t) (lim.trans upto.le)
  change x ≤ seed r*shortcutStep^[j] x at floor
  rw [small] at floor
  have past : IndependentParentEndpoints.least x H≤ReverseTypedFrontier.size x := le_max_left .. 
  change x+seed r=2^(exponent t) at eq
  change x≤8*witness t ∧ witness t<196609*ReverseTypedFrontier.size x
  cases r <;> simp only [seed,Bool.false_eq_true,ite_false,ite_true] at floor eq <;> omega

#print axioms bound
#print axioms apart
#print axioms geometry
end CollatzConjecture.OriginalTwoRowWall
