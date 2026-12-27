import Collatz.Community.Ledger.FundedPopulationLedger
namespace CollatzConjecture.FundedPopulationCount
open Finset FundedPopulationStrip FundedPopulationHorizon
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

/-- The same gate and caller are used in both membership tests. -/
def fibre (g : ℕ) := (Icc 1 (K*(g+4310))).filter fun B =>
  g∈HeightTwoLargeFrontier.frontier B ∧ g∉FundedFullFrontier.frontier B

theorem length (m : ℕ) : d m+4310=1584*2^(a m+E m) ∧ d m<2^(797+1512*m) := by
  have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 13≤ a m+E m)
  have cap:=Nat.mul_lt_mul_of_pos_right (by decide : (1584:ℕ)<2^11) (Nat.two_pow_pos (a m+E m))
  rw [←pow_add,show 11+(a m+E m)=797+1512*m by unfold a E;omega] at cap
  rw [FundedPopulationStrip.gate];omega

theorem member {m v : ℕ} (np : 0 < m) (hv : v∈good m) : b m v∈fibre (d m) := by
  obtain ⟨hi,_,phase,_⟩:=info np hv
  have pv : 0 < v := by omega
  obtain ⟨big,form⟩:=shape m v pv
  have top:=Nat.mul_le_mul_left (2^(a m)) hi.le
  rw [←pow_add] at top
  have upper:=Nat.mul_le_mul_left K top
  have quad:=Nat.le_mul_of_pos_left (2^(a m+E m)) (by decide : 0<1584)
  rw [←(length m).1] at quad
  have limit:=upper.trans (Nat.mul_le_mul_left K quad)
  have eq : K*(2^(a m)*v)=2^(a m)*(K*v) := by ring
  rw [eq,←form] at limit
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,FundedPopulationLedger.win np hv⟩

theorem transfer {S : Finset ℕ} {m : ℕ} (large : 2^22≤9*m)
    (maps : ∀ v∈good m,b m v∈S) : 2^(1080*m)≤1024*S.card := by
  have oddL : Odd (3^(lower m)*K) := ((by decide : Odd (3:ℕ)).pow).mul (by decide +kernel : Odd K)
  have oddU : Odd (3^(upper m)*K) := ((by decide : Odd (3:ℕ)).pow).mul (by decide +kernel : Odd K)
  have plentiful:=FundedPopulationCensus.count oddL oddU 1 10 large
  change 2^(MixedParityMesh.cut (9*m))≤1024*(good m).card at plentiful
  rw [show MixedParityMesh.cut (9*m)=1080*m by unfold MixedParityMesh.cut;omega] at plentiful
  have pos {v : ℕ} (hv : v∈good m) : 0 < v := by
    have phase:=(info (by omega : 0 < m) hv).2.2.1;omega
  have inc : (good m).card≤S.card := by
    apply card_le_card_of_injOn (b m)
    · exact maps
    intro v hv w hw same
    have l:=(shape m v (pos hv)).2
    have r:=(shape m w (pos hw)).2
    rw [same] at l
    have k:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (a m)) (l.symm.trans r)
    exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0< K) k
  exact plentiful.trans (Nat.mul_le_mul_left _ inc)

theorem per_gate {m : ℕ} (large : 2^22≤9*m) :
    2^(1080*m)≤1024*(fibre (d m)).card := transfer large (fun _ hv=>member (by omega) hv)

/-- A cofinal power-law count in the value of the single removed callback. -/
theorem power_law {m : ℕ} (large : 2^22≤9*m) :
    (d m)^5≤2^3985*(1024*(fibre (d m)).card)^7 := by
  have rise:=Nat.pow_le_pow_left (length m).2.le 5
  have exp : ((2:ℕ)^(797+1512*m))^5=2^3985*(2^(1080*m))^7 := by
    rw [←pow_mul,←pow_mul,←pow_add];congr 1;omega
  exact (rise.trans_eq exp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (per_gate large) 7))

theorem cofinal (N : ℕ) : ∃ g,N< g ∧ g^5≤2^3985*(1024*(fibre g).card)^7 := by
  let m:=N+2^22
  have ord : m<2^m := Nat.lt_two_pow_self
  have more :=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a E;omega : m≤ a m+E m)
  have eq:=(length m).1
  have room : N+4310< m := by dsimp [m];omega
  have large : 2^22≤9*m := by dsimp [m];omega
  exact ⟨d m,by omega,power_law large⟩

#print axioms member
#print axioms per_gate
#print axioms power_law
#print axioms cofinal
end CollatzConjecture.FundedPopulationCount
