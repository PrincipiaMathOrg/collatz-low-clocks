import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314SmallCycles
import Collatz.Community.Ledger.OneFamilyRetainedSource

namespace CollatzConjecture.Row314SignStart
open Row314PositiveFloor (Pool line cheap merge descend weaken)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314DyadicAnchor (align contact)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
set_option maxRecDepth 105000
set_option maxHeartbeats 78000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R w i j k : ℕ}

theorem positive_even (inv : Inv P) (wp : 0 < w) (ip : 0 < i) :
    P (1+2^(2*i)*w) ↔ P (1+3^i*w) := by
  have e := line inv (2*i) (1+4^i*w)
  rw [(Ray40IntervalGeometry.terminal_arms ip w).1] at e
  rw [pow_mul]
  exact e

theorem positive_odd (inv : Inv P) (wp : 0 < w) (ip : 0 < i) :
    P (1+2^(2*i+1)*w) ↔ P (2+3^(i+1)*w) := by
  have a := positive_even inv (w:=2*w) (by omega) ip
  have b := inv (1+3^i*(2*w))
  rw [show 3^i*(2*w)=2*(3^i*w) by ring,OneFamilyRetainedSource.step_odd (by omega),
      show (3*(1+2*(3^i*w))+1)/2=2+3*(3^i*w) by omega] at b
  rw [show 3^i*(2*w)=2*(3^i*w) by ring] at a
  rw [pow_succ 2 (2*i),Nat.mul_assoc (2^(2*i)),pow_succ' 3 i,Nat.mul_assoc 3]
  exact a.trans b

theorem cross_low (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (fit : L*(3^76*w) ≤ R) : P (2+3^65*w) ↔ P (1+3^65*w) := by
  have d := (descend inv pool wp (by decide : 65 ≤ 76) fit).2
  have m := merge inv pool wp (by decide : 65 ≤ 65) (by decide : 76 ≤ 76)
    (weaken (by decide : 65 ≤ 76) fit) fit
  exact d.symm.trans m.symm

theorem positive (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (lo : 130 ≤ k)
    (fit : L*(2^(k+1)*w) ≤ R) :
    P (1+2^k*w) ↔ P (1+3^65*w) := by
  have wallet {i : ℕ} (le : 2*i ≤ k+1) : L*(3^i*w) ≤ R := by
    have comp : 3^i ≤ 2^(k+1) := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ comp)).trans fit
  have extra : L*(3^76*w) ≤ R := by
    have c : 3^76 ≤ 2^(k+1) := le_trans (by decide +kernel : 3^76 ≤ 2^130)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c)).trans fit
  obtain ⟨i,e⟩ : ∃ i, k=2*i ∨ k=2*i+1 := ⟨k/2,by omega⟩
  rcases e with rfl|rfl
  · exact (positive_even inv wp (show 0 < i by omega)).trans
      (descend inv pool wp (show 65 ≤ i by omega) (wallet (i:=i) (by omega))).1
  exact (positive_odd inv wp (show 0 < i by omega)).trans
    ((descend inv pool wp (show 65 ≤ i+1 by omega) (wallet (i:=i+1) (by omega))).2.trans
      (cross_low inv pool wp extra))

/-- Keep the precise phase of the smaller endpoint of SmallCycles C. -/
theorem from_five (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (fit : L*(2^86*w) ≤ R) : P (2^86*w-5) ↔ P (3*(2^53*w)-1) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  have ok : Q P (78858008538997694608306911602428210+78858008538997694608306913000030208*z) :=
    cheap pool (Row314SmallCycles.receiptC z) (by norm_num <;> omega) fit
  have m := align inv ⟨78858008538997694608306911602428210,78858008538997694608306913000030208⟩
    ⟨77371252455336267181195259,77371252455336267181195264⟩
    ⟨27021597764222975,27021597764222976⟩ 54 108 32 53 z (by decide +kernel) ok
  rw [show 2^86*(z+1)-5=77371252455336267181195259+77371252455336267181195264*z by norm_num <;> omega,
      show 3*(2^53*(z+1))-1=27021597764222975+27021597764222976*z by norm_num <;> omega]
  exact m

theorem to_minus (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (fit : L*(8*(2^88*w)) ≤ R) :
    P (9*(2^88*w)-7) ↔ P (2^57*w-1) := by
  have pay : L*(2^86*(27*w)) ≤ R :=
    (Nat.mul_le_mul_left L (show 2^86*(27*w) ≤ 8*(2^88*w) by norm_num <;> omega)).trans fit
  have mid := from_five inv pool (w:=27*w) (by omega) pay
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  have a := contact inv ⟨9*2^88-7,9*2^88⟩ ⟨27*2^86-5,27*2^86⟩ 2 0 z
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := contact inv ⟨2^57-1,2^57⟩ ⟨81*2^53-1,81*2^53⟩ 4 0 z
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show 9*(2^88*(z+1))-7=value ⟨9*2^88-7,9*2^88⟩ z by norm_num [value] <;> omega,
      show 2^57*(z+1)-1=value ⟨2^57-1,2^57⟩ z by norm_num [value] <;> omega]
  rw [show 2^86*(27*(z+1))-5=value ⟨27*2^86-5,27*2^86⟩ z by norm_num [value] <;> omega,
      show 3*(2^53*(27*(z+1)))-1=value ⟨81*2^53-1,81*2^53⟩ z by norm_num [value] <;> omega] at mid
  exact a.trans (mid.trans b.symm)

/-- The actual price of this single height-one request is the only variable
price in the change of sign. -/
theorem flip (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (lo : 88 ≤ k)
    (fit : L*(8*(2^k*w)) ≤ R) {n : ℕ} (eq : 2^k*w=70+486*n)
    (price : old (82+576*n)<R) :
    P (1+2^k*w) ↔ P (2^(k-31)*w-1) := by
  have ok : Q P (82+576*n) := pool _ (by omega) (by omega) price
  have h := align inv ⟨82,576⟩ ⟨71,486⟩ ⟨623,4374⟩ 5 5 0 0 n (by decide +kernel) ok
  change P (71+486*n) ↔ P (623+4374*n) at h
  rw [← show 1+2^k*w=71+486*n by omega,← show 9*(2^k*w)-7=623+4374*n by omega] at h
  apply h.trans
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [pow_add,Nat.mul_assoc (2^88)] at fit
  rw [show 88+d-31=57+d by omega,pow_add,pow_add 2 57,Nat.mul_assoc (2^88),Nat.mul_assoc (2^57)]
  exact to_minus inv pool (w:=2^d*w) (by positivity) fit

#print axioms positive_even
#print axioms positive_odd
#print axioms cross_low
#print axioms positive
#print axioms from_five
#print axioms to_minus
#print axioms flip
end CollatzConjecture.Row314SignStart
