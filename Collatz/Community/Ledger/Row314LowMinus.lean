import Collatz.Community.Ledger.Row314TowerZero
import Collatz.Community.Ledger.Row314MinusSpan

namespace CollatzConjecture.Row314LowMinus
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314PositiveFloor (Pool)
open Row314DyadicAnchor (align)
open Row314TowerZero (cap_live cap_one minus_line)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
set_option maxHeartbeats 62000000
set_option maxRecDepth 95000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R c j w u : ℕ}

theorem high (pool : Pool P R) (cash : K*(2^856*w) ≤ R)
    (ad : c%9216=8434 ∨ c%9216=4978) (s : c < 2^49*w) : Q P c := by
  have live : Live c := by
    refine ⟨Or.inr (Or.inr ⟨c/288,by omega,?_⟩),Or.inr (by omega)⟩
    rintro (a|a|⟨g,v,e,-⟩)
    · omega
    · omega
    · have dv : 4^5 ∣ 4^(g+11)*v :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega)) _
      omega
  have h := cap_live live (by omega) ((tariff.bounded c).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)) (Nat.two_pow_pos _)
  apply pool c (by omega) (by omega)
  refine h.trans_lt (lt_of_lt_of_le ?_ cash)
  rw [show 856=807+49 by decide,pow_add,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left s (Nat.two_pow_pos _))
    (show 0 < K from Nat.succ_pos _)

theorem one (pool : Pool P R) (cash : K*(2^856*w) ≤ R)
    (ad : c%576=82) (s : c < 2^280*w) : Q P c := by
  apply pool c (by omega) (by omega)
  refine (cap_one ad).trans_lt (lt_of_lt_of_le ?_ cash)
  rw [show 856=576+280 by decide,pow_add,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left s (Nat.two_pow_pos _))
    (show 0 < K from Nat.succ_pos _)

/-- The pair uses only positive affine forms at the actual input. -/
theorem first (inv : Inv P) (pool : Pool P R) (cash : K*(2^856*w) ≤ R)
    (pos : 0 < u) (le : u ≤ 3*w) : P (3^17*u-1) ↔ P (3^19*u-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have a := align inv ⟨1236950571250,1236950581248⟩
    ⟨3^19-7,3^19⟩ ⟨3^17-1,3^17⟩ 37 37 0 0 t (by decide +kernel)
    (high pool cash (by norm_num [value] <;> omega) (by norm_num [value] <;> omega))
  have b := align inv ⟨7421703437170,7421703487488⟩
    ⟨3^19-1,3^19⟩ ⟨3^19-7,3^19⟩ 38 38 0 0 t (by decide +kernel)
    (high pool cash (by norm_num [value] <;> omega) (by norm_num [value] <;> omega))
  rw [show 3^17*(t+1)-1=value ⟨3^17-1,3^17⟩ t by norm_num [value] <;> omega,
      show 3^19*(t+1)-1=value ⟨3^19-1,3^19⟩ t by norm_num [value] <;> omega]
  exact a.symm.trans b.symm

theorem adjacent (inv : Inv P) (pool : Pool P R) (cash : K*(2^856*w) ≤ R)
    (pos : 0 < u) (le : u ≤ 3^66*w) : P (3^19*u-1) ↔ P (3^20*u-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have a := align inv ⟨1391569401106,1391569403904⟩
    ⟨3^19-1,3^19⟩ ⟨3^20-7,3^20⟩ 34 34 0 0 t (by decide +kernel)
    (one pool cash (by norm_num [value] <;> omega) (by norm_num [value] at le ⊢ <;> omega))
  have b := align inv ⟨1236950578450,1236950581248⟩
    ⟨3^20-1,3^20⟩ ⟨3^20-7,3^20⟩ 37 37 0 0 t (by decide +kernel)
    (one pool cash (by norm_num [value] <;> omega) (by norm_num [value] at le ⊢ <;> omega))
  rw [show 3^19*(t+1)-1=value ⟨3^19-1,3^19⟩ t by norm_num [value] <;> omega,
      show 3^20*(t+1)-1=value ⟨3^20-1,3^20⟩ t by norm_num [value] <;> omega]
  exact a.trans b.symm

theorem chain (inv : Inv P) (pool : Pool P R) (cash : K*(2^856*w) ≤ R)
    (wp : 0 < w) (lo : 19 ≤ j) (hi : j ≤ 86) :
    P (3^j*w-1) ↔ P (3^19*w-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction d with
  | zero => rfl
  | succ d ih =>
    have a := adjacent inv pool cash (u:=3^d*w) (by positivity)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [←Nat.mul_assoc (3^19),←Nat.mul_assoc (3^20),←pow_add,←pow_add,
      show 20+d=19+d.succ by omega] at a
    exact a.symm.trans (ih (by omega))

theorem bounded (inv : Inv P) (pool : Pool P R) (cash : K*(2^856*w) ≤ R)
    (wp : 0 < w) (lo : 17 ≤ j) (hi : j ≤ 86) :
    P (3^j*w-1) ↔ P (2^86*w-1) := by
  have finish := (chain inv pool cash wp (by decide : 19 ≤ 86) le_rfl).symm.trans
    (minus_line inv 86 w wp).symm
  by_cases big : 19 ≤ j
  · exact (chain inv pool cash wp big hi).trans finish
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  have a := first inv pool cash (u:=3^d*w) (by positivity)
    (Nat.mul_le_mul_right w (show 3^d ≤ 3 by
      exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : d ≤ 1)))
  rw [←Nat.mul_assoc (3^17),←Nat.mul_assoc (3^19),←pow_add,←pow_add] at a
  exact a.trans ((chain inv pool cash wp (by omega : 19 ≤ 19+d) (by omega)).trans finish)

theorem lift (inv : Inv P) (pool : Pool P R) (cash : K*(2^856*w) ≤ R)
    (wp : 0 < w) (lo : 17 ≤ j) (room : L*(3^j*w) ≤ R) :
    P (3^j*w-1) ↔ P (2^86*w-1) := by
  rcases le_total j 86 with low|large
  · exact bounded inv pool cash wp lo low
  have s : K*2^68*2^j ≤ L*3^j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [pow_add 2 86,pow_add 3 86,←Nat.mul_assoc,←Nat.mul_assoc L]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) d)
  have m : K*(2^68*(2^j*w)) ≤ R := by
    apply le_trans _ room
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right w s
  exact (minus_line inv j w wp).symm.trans (Row314MinusSpan.descend inv pool wp large m)

#print axioms high
#print axioms one
#print axioms first
#print axioms adjacent
#print axioms chain
#print axioms bounded
#print axioms lift
end CollatzConjecture.Row314LowMinus
