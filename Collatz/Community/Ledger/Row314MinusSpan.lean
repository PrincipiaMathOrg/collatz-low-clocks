import Collatz.Community.Ledger.Row314DyadicAnchor

namespace CollatzConjecture.Row314MinusSpan
open Row314PositiveFloor (Pool)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314BatchFloorDoubling (M label seven ten seven_valid ten_valid)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private stock Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private seven_stock ten_stock from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 105000
set_option maxHeartbeats 68000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R w i j k : ℕ}

theorem earlier (pool : Pool P R) (c : ℕ) (p : 0<c) (u : c%9=1)
    (onFloor : stock c=c) (fit : K*c<R) : Q P c := by
  classical
  apply pool c p u
  by_cases hit : Discounted c
  · rw [show old c=c from Row314CostlyTerminalLift.at_discount hit]
    exact (Nat.le_mul_of_pos_left _ (show 0<K from Nat.succ_pos _)).trans_lt fit
  rw [show old c=K*stock c from Row314CostlyTerminalLift.at_retained hit,onFloor]
  exact fit

theorem walk (inv : Inv P) (pool : Pool P R) {v : ℕ} (hv : 0<v)
    (budget : K*(M*2^70*(2^k*2^14*v)) ≤ R) :
    label P (2^20*v) ↔ label P (2^(20+k)*v) := by
  apply Row314DyadicBondSpan.span _ v k hv
  intro t ht limit
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have bound := (Nat.mul_le_mul_left K (Nat.mul_le_mul_left (M*2^70) limit)).trans budget
  constructor
  · apply seven.sound seven_valid inv
    apply earlier pool (value seven.gate z) (Nat.add_pos_left (by decide : 0<seven.gate.constant) _)
      (by unfold value; rw [Nat.add_mod,Nat.mul_mod,show seven.gate.constant%9=1 by decide,
        show seven.gate.slope%9=0 by decide]; simp)
    · exact seven_stock z
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ (show 0<K from Nat.succ_pos _)) bound
    simp only [seven,value,Nat.mul_succ]; omega
  · apply ten.sound ten_valid inv
    apply earlier pool (value ten.gate z) (Nat.add_pos_left (by decide : 0<ten.gate.constant) _)
      (by unfold value; rw [Nat.add_mod,Nat.mul_mod,show ten.gate.constant%9=1 by decide,
        show ten.gate.slope%9=0 by decide]; simp)
    · exact ten_stock z
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ (show 0<K from Nat.succ_pos _)) bound
    simp only [ten,value,Nat.mul_succ]; omega

theorem readout (inv : Inv P) (v : ℕ) (hv : 0<v) :
    P (2^86*v-1) ↔ label P (2^20*v) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have e := Row314DyadicAnchor.contact inv ⟨2^86-1,2^86⟩ ⟨M*2^20-1,M*2^20⟩
    6 0 z (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold label
  rw [show 2^86*(z+1)-1=value ⟨2^86-1,2^86⟩ z by norm_num [value] <;> omega,
      show M*(2^20*(z+1))-1=value ⟨M*2^20-1,M*2^20⟩ z by norm_num [M,value] <;> omega]
  exact e

theorem descend (inv : Inv P) (pool : Pool P R) (wp : 0<w) (lo : 86 ≤ j)
    (fit : K*(2^68*(2^j*w)) ≤ R) : P (2^j*w-1) ↔ P (2^86*w-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  have pay : K*(M*2^70*(2^d*2^14*w)) ≤ R := by
    have eq : M*2^70*(2^d*2^14*w)=(M*2^70*2^14)*(2^d*w) := by ring
    have eq' : 2^68*(2^(86+d)*w)=(2^68*2^86)*(2^d*w) := by rw [pow_add];ring
    rw [eq'] at fit
    rw [eq]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (by decide +kernel : M*2^70*2^14 ≤ 2^68*2^86))).trans fit
  have a := walk inv pool wp pay
  rw [pow_add,Nat.mul_assoc] at a
  rw [pow_add,Nat.mul_assoc]
  exact (readout inv (2^d*w) (by positivity)).trans (a.symm.trans (readout inv w wp).symm)

theorem slide (inv : Inv P) (pool : Pool P R) (wp : 0<w) (lo : 36 ≤ j)
    (fit : L*(36864*(2^(j+10)*w)) ≤ R) : P (2^(j+10)*w-1) ↔ P (2^j*w-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  have eq : 2^(36+d+10)*w=2^46*(2^d*w) := by
    rw [show 36+d+10=46+d by omega,pow_add,Nat.mul_assoc]
  rw [eq] at fit ⊢
  rw [pow_add 2 36,Nat.mul_assoc]
  exact (Row314DyadicAnchor.ten_link inv pool _ (by positivity) fit).symm

theorem long (inv : Inv P) (pool : Pool P R) (wp : 0<w) (lo : 116 ≤ j)
    (fit : L*(36864*(2^j*w)) ≤ R) : P (2^j*w-1) ↔ P (2^86*w-1) := by
  let d := j-30
  have hd : 86 ≤ d := by unfold d;omega
  have jd : j=d+30 := by unfold d;omega
  have ok {i : ℕ} (le : i ≤ j) : L*(36864*(2^i*w)) ≤ R :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) le)))).trans fit
  have a := slide inv pool wp (show 36≤d+20 by omega) (ok (by omega))
  have b := slide inv pool wp (show 36≤d+10 by omega) (ok (by omega))
  have c := slide inv pool wp (show 36≤d by omega) (ok (by omega))
  have cash : K*(2^68*(2^d*w)) ≤ R := by
    rw [show j=30+d by unfold d;omega,pow_add,Nat.mul_assoc (2^30)] at fit
    rw [← Nat.mul_assoc L,← Nat.mul_assoc] at fit
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : K*2^68 ≤ L*36864*2^30)).trans fit
  rw [show j=d+20+10 by unfold d; omega]
  exact a.trans (b.trans (c.trans (descend inv pool wp hd cash)))

#print axioms earlier
#print axioms walk
#print axioms readout
#print axioms descend
#print axioms slide
#print axioms long
end CollatzConjecture.Row314MinusSpan
