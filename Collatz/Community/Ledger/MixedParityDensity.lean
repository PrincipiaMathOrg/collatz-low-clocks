import Collatz.Community.Ledger.MixedParityGain
import Collatz.Community.Ledger.MixedPopulationCount
namespace CollatzConjecture.MixedParityDensity
open Finset MixedPopulationCount MixedPopulationEndpoints MixedParityGain
open private between from Collatz.Community.Ledger.MixedPopulationCount
set_option maxRecDepth 5000
set_option exponentiation.threshold 5000

theorem scale_four {m : ℕ} (large : 2^22≤ m) :
    2^(1320*m)≤24*(gains 1152 1108 (2^(1843+1848*m))).card := by
  have many:=MixedParityPortfolio.count (A:=3^(1745+48*(11*m))) (D:=3^(1110+336*m))
    ((by decide : Odd (3:ℕ)).pow) ((by decide : Odd (3:ℕ)).pow) 1 17 (by omega : 2^22≤(11*m))
  change 2^(MixedParityMesh.cut (11*m))≤24*(four m).card at many
  rw [show MixedParityMesh.cut (11*m)=1320*m by unfold MixedParityMesh.cut;omega] at many
  have inc : (four m).card≤(gains 1152 1108 (2^(1843+1848*m))).card := by
    apply card_le_card_of_injOn (b97 (8*m))
    · intro v hv
      obtain ⟨cap,row,no,yes⟩:=gain97 (by omega : 0 < m) hv
      have phase:=(MixedParityPortfolio.read (A:=3^(1745+48*(11*m))) (D:=3^(1110+336*m))
        (c:=1) (z:=17) (by omega : 0 < (11*m)) hv).2.2.1
      have size:=(MixedPopulationGains.size97 (8*m) v (by omega)).1
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,cap⟩,row,no,yes⟩
    intro v hv w hw eq
    have pos {z : ℕ} (hz : z∈four m) : 0 < z := by
      have phase:=(MixedParityPortfolio.read (A:=3^(1745+48*(11*m))) (D:=3^(1110+336*m))
        (c:=1) (z:=17) (by omega : 0 < (11*m)) hz).2.2.1
      omega
    have left:=(MixedPopulationGains.size97 (8*m) v (pos hv)).2
    have right:=(MixedPopulationGains.size97 (8*m) w (pos hw)).2
    rw [eq] at left
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (ExactGateNinetySeven.a (8*m))) (left.symm.trans right)
  exact many.trans (Nat.mul_le_mul_left _ inc)

theorem all_four {X m₀ : ℕ} (large : 2^22≤ m₀) (start : 2^(1843+1848*m₀)≤ X) :
    X^5≤2^18455*(24*(gains 1152 1108 X).card)^7 := by
  obtain ⟨j,lo,hi⟩:=between (s:=1848) (by decide) start
  let m:=m₀+j
  rw [show 1843+1848*m₀+1848*j=1843+1848*m by dsimp [m];omega] at lo
  rw [show 1843+1848*m₀+1848*(j+1)=1843+1848*(m+1) by dsimp [m];omega] at hi
  have cnt:=(scale_four (by dsimp [m];omega : 2^22≤ m)).trans (Nat.mul_le_mul_left 24 (monotone lo 1152 1108))
  have expo : ((2:ℕ)^(1843+1848*(m+1)))^5=2^18455*(2^(1320*m))^7 := by
    rw [←pow_mul,←pow_mul,←pow_add];congr 1;omega
  exact ((Nat.pow_le_pow_left hi.le 5).trans_eq expo).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cnt 7))

theorem scale_three {m : ℕ} (large : 2^22≤ m) :
    2^(120*m)≤24*(gains 576 244 (2^(779+168*m))).card := by
  have many:=MixedParityPortfolio.count (A:=3^(545+48*m)) (D:=3^(447+32*m))
    ((by decide : Odd (3:ℕ)).pow) ((by decide : Odd (3:ℕ)).pow) 1 10 (by omega : 2^22≤ m)
  change 2^(MixedParityMesh.cut m)≤24*(three m).card at many
  rw [show MixedParityMesh.cut m=120*m by unfold MixedParityMesh.cut;omega] at many
  have inc : (three m).card≤(gains 576 244 (2^(779+168*m))).card := by
    apply card_le_card_of_injOn (b3 (8*m))
    · intro v hv
      obtain ⟨cap,row,no,yes⟩:=gain3 (by omega : 0 < m) hv
      have phase:=(MixedParityPortfolio.read (A:=3^(545+48*m)) (D:=3^(447+32*m))
        (c:=1) (z:=10) (by omega : 0 < m) hv).2.2.1
      have size:=(MixedPopulationGains.size3 (8*m) v (by omega)).1
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,cap⟩,row,no,yes⟩
    intro v hv w hw eq
    have pos {z : ℕ} (hz : z∈three m) : 0 < z := by
      have phase:=(MixedParityPortfolio.read (A:=3^(545+48*m)) (D:=3^(447+32*m))
        (c:=1) (z:=10) (by omega : 0 < m) hz).2.2.1
      omega
    have left:=(MixedPopulationGains.size3 (8*m) v (pos hv)).2
    have right:=(MixedPopulationGains.size3 (8*m) w (pos hw)).2
    rw [eq] at left
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (ExactGateHeightThree.a (8*m))) (left.symm.trans right)
  exact many.trans (Nat.mul_le_mul_left _ inc)

theorem all_three {X m₀ : ℕ} (large : 2^22≤ m₀) (start : 2^(779+168*m₀)≤ X) :
    X^5≤2^4735*(24*(gains 576 244 X).card)^7 := by
  obtain ⟨j,lo,hi⟩:=between (s:=168) (by decide) start
  let m:=m₀+j
  rw [show 779+168*m₀+168*j=779+168*m by dsimp [m];omega] at lo
  rw [show 779+168*m₀+168*(j+1)=779+168*(m+1) by dsimp [m];omega] at hi
  have cnt:=(scale_three (by dsimp [m];omega : 2^22≤ m)).trans (Nat.mul_le_mul_left 24 (monotone lo 576 244))
  have expo : ((2:ℕ)^(779+168*(m+1)))^5=2^4735*(2^(120*m))^7 := by
    rw [←pow_mul,←pow_mul,←pow_add];congr 1;omega
  exact ((Nat.pow_le_pow_left hi.le 5).trans_eq expo).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cnt 7))

#print axioms scale_four
#print axioms scale_three
#print axioms all_four
#print axioms all_three
end CollatzConjecture.MixedParityDensity
