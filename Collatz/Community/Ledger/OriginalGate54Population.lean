import Collatz.Community.Ledger.OriginalGate54Band
import Collatz.Community.Ledger.FundedPopulationHorizon
namespace CollatzConjecture.OriginalGate54Population
open Finset FundedPopulationStrip
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
def lowP (m : ℕ) := a m+E m+66
def gate (p : ℕ) := 243*2^p-1430
def narrow (m : ℕ) := OriginalGate54Band.kept (3^(lower m)*K) 1 (3^(upper m)*K) 10 (9*m)
theorem exponent (m : ℕ) : lowP m=852+1512*m := by unfold lowP a E;omega

private theorem cut_eq (m : ℕ) : MixedParityMesh.cut (9*m)=E m := by unfold MixedParityMesh.cut E;omega

theorem many {m : ℕ} (large : 2^30≤9*m) : 2^(E m)≤16384*(narrow m).card := by
  have k : Odd K := by decide
  rw [←cut_eq]
  unfold narrow
  exact OriginalGate54Band.many ((Odd.pow (by decide : Odd (3:ℕ))).mul k)
    ((Odd.pow (by decide : Odd (3:ℕ))).mul k) 1 10 large

theorem info {m v : ℕ} (hit : v∈narrow m) :
    v∈FundedPopulationHorizon.good m ∧ 256*v<193*2^(E m) := by
  obtain ⟨inside,free⟩:=mem_sdiff.mp hit
  obtain ⟨hi,lo,extra,phase⟩:=mem_filter.mp inside
  refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,lo,phase⟩,free⟩,?_⟩
  rwa [cut_eq] at extra

private theorem linear {Z S : ℕ} (pos : 1500<S) (lo : 3*S≤4*Z) (hi : Z<S) :
    let B:=23698162860765431943225*Z-101
    let w:=243*(73786976294838206464*S)-1430
    let u:=486*(73786976294838206464*S)-1430
    w<2*B+1430 ∧ B≤u ∧ u=2*w+1430 ∧ (256*Z<193*S → B≤w) := by
  dsimp
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem windows {m v : ℕ} (np : 0 < m) (hit : v∈FundedPopulationHorizon.good m) :
    let p:=lowP m
    let B:=b m v
    gate p<2*B+1430 ∧ B≤gate (p+1) ∧ gate (p+1)=2*gate p+1430 ∧
      (256*v<193*2^(E m) → B≤gate p) := by
  obtain ⟨hi,lo,_,_⟩:=FundedPopulationHorizon.info np hit
  let Z:=2^(a m)*v
  let S:=2^(a m+E m)
  have rep : S=2^(a m)*2^(E m) := pow_add .. 
  have aPos:=Nat.two_pow_pos (a m)
  have big : 1500<S := (by decide : 1500<(2:ℕ)^11).trans_le (Nat.pow_le_pow_right
    (by decide : 0<(2:ℕ)) (show 11≤a m+E m by unfold a;omega))
  have zz : Z<S := by unfold Z;rw [rep];exact Nat.mul_lt_mul_of_pos_left hi aPos
  have scale {d c : ℕ} (ok : d*2^(E m)≤c*v) : d*S≤c*Z := by
    rw [rep]
    exact (by ring : d*(2^(a m)*2^(E m))=2^(a m)*(d*2^(E m))).le.trans
      ((Nat.mul_le_mul_left _ ok).trans_eq (by unfold Z;ring))
  have tight (ok : 256*v<193*2^(E m)) : 256*Z<193*S := by
    rw [rep]
    calc
      _=2^(a m)*(256*v) := by unfold Z;ring
      _<2^(a m)*(193*2^(E m)) := Nat.mul_lt_mul_of_pos_left ok aPos
      _=_ := by ring
  have tuple:=linear big (scale lo) zz
  have xp : 2^(lowP m)=73786976294838206464*S := by
    unfold lowP S
    rw [pow_add];ring
  have wp : gate (lowP m)=243*(73786976294838206464*S)-1430 := by unfold gate;rw [xp]
  have up : gate (lowP m+1)=486*(73786976294838206464*S)-1430 := by
    unfold gate;rw [pow_succ,xp];ring_nf
  have bp : b m v=23698162860765431943225*Z-101 := by unfold b K Z;rw [Nat.mul_assoc]
  dsimp only
  rw [wp,up,bp]
  exact ⟨tuple.1,tuple.2.1,tuple.2.2.1,fun ok=>tuple.2.2.2 (tight ok)⟩

def chosen (m v : ℕ) := if b m v≤gate (lowP m) then lowP m else lowP m+1

theorem chosen_window {m v : ℕ} (np : 0 < m) (hit : v∈FundedPopulationHorizon.good m) :
    b m v≤gate (chosen m v) ∧ gate (chosen m v)<2*b m v+1430 := by
  obtain ⟨a,b,c,_⟩:=windows np hit
  unfold chosen
  split <;> omega

theorem lower_choice {m v : ℕ} (np : 0 < m) (hit : v∈narrow m) : chosen m v=lowP m := by
  obtain ⟨good,tight⟩:=info hit
  exact ite_eq_left ((windows np good).2.2.2 tight)

#print axioms many
#print axioms chosen_window
#print axioms lower_choice
end CollatzConjecture.OriginalGate54Population
