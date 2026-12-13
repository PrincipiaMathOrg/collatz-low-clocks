import Collatz.Community.Ledger.Row314BatchShieldCrossed
import Collatz.Community.Ledger.Row314DyadicBondSpan
import Collatz.Community.Ledger.Row314FloorOrigins

namespace CollatzConjecture.Row314BatchFloorDoubling

open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314CommonRank (Below parent)
open Row314BatchRetainedShield (stock)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 2048

abbrev M : ℕ := 2^60 * 729
def normal (s : ℕ) : Form := ⟨s-1,s⟩
def label (P : ℕ → Prop) (t : ℕ) : Prop := P (M*t-1)

private theorem normal_value {s : ℕ} (hs : 0<s) (z : ℕ) :
    value (normal s) z = s*(z+1)-1 := by
  simp only [normal,value,Nat.mul_add,Nat.mul_one]
  omega

structure Bond where
  gate : Form
  lowerClock : ℕ
  upperClock : ℕ
  bigClock : ℕ
  smallClock : ℕ

def Bond.Valid (g : Bond) (n : ℕ) : Prop :=
  0 < g.gate.constant ∧ 2^g.lowerClock ∣ g.gate.slope ∧ 2^g.upperClock ∣ g.gate.slope ∧
  2^g.bigClock ∣ 2^n*M ∧ 2^g.smallClock ∣ M ∧
  endpoint g.gate g.lowerClock = endpoint (normal (2^n*M)) g.bigClock ∧
  endpoint (upper g.gate) g.upperClock = endpoint (normal M) g.smallClock
instance (g : Bond) (n : ℕ) : Decidable (g.Valid n) := by unfold Bond.Valid; infer_instance

theorem Bond.sound {g : Bond} {n : ℕ} (ok : g.Valid n) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (z : ℕ) (q : Q P (value g.gate z)) :
    label P (z+1) ↔ label P (2^n*(z+1)) := by
  obtain ⟨pos,lc,uc,bc,sc,edge₁,edge₂⟩ := ok
  have lo := (endpoints_labels inv (k:=z) pos lc).1
  have hi := (endpoints_labels inv (k:=z) pos uc).2
  have hp : 0<(normal (2^n*M)).constant := by
    change 0<2^n*M-1
    have := Nat.le_mul_of_pos_left M (Nat.two_pow_pos n)
    have : 2 ≤ M := by decide
    omega
  have big := (endpoints_labels inv (f:=normal (2^n*M)) (k:=z) hp bc).1
  have sm := (endpoints_labels inv (f:=normal M) (k:=z) (by decide) sc).1
  rw [edge₁] at lo
  rw [edge₂] at hi
  have labels := sm.trans (hi.symm.trans (q.symm.trans (lo.trans big.symm)))
  rw [normal_value (by decide),normal_value (Nat.mul_pos (Nat.two_pow_pos n) (by decide))] at labels
  simpa only [label,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using labels

def seven : Bond := ⟨⟨M*2^65-27081759950,M*2^65⟩,98,117,40,52⟩
def ten : Bond := ⟨⟨M*2^70-49004522702,M*2^70⟩,102,129,42,59⟩
theorem seven_valid : seven.Valid 7 := by decide +kernel
theorem ten_valid : ten.Valid 10 := by decide +kernel

private theorem stock_floor {b : ℕ} (five : b%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised b)
    (fl : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b) : stock b=b := by
  have keep := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).2 (Or.inl fl)
  have eqn : b=2098+2304*(b/2304) := by omega
  have live : ThreeRow224Price.Live b := eqn ▸ Original54CrossedRank.h2live _
  change ThreeRow314Price.weight scale _ _ b=b
  rw [ThreeRow314Price.at_open314 live (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.at_floor _ five nr keep fl,Nat.one_mul]

private theorem ticket {d r : ℕ} (reg : (d,r) ∈ Row314FloorOrigins.classes) (j : ℕ) :
    stock (parent (127+288*(r+d*j))) = parent (127+288*(r+d*j)) := by
  apply stock_floor (by unfold parent; omega) (by unfold Row314OwnThreeFourFive.Raised parent; omega)
  apply (Row314FloorOrigins.floor_iff _).2
  exact Or.inr ⟨_,rfl,⟨(d,r),reg,by simp [Nat.ModEq]⟩⟩

private theorem seven_stock (z : ℕ) : stock (value seven.gate z)=value seven.gate z := by
  let a := (seven.gate.constant-(36658+82944*5269))/1019215872
  let s := seven.gate.slope/1019215872
  have base : seven.gate.constant=36658+82944*(5269+12288*a) := by decide +kernel
  have step : seven.gate.slope=82944*(12288*s) := by decide +kernel
  have eqn : value seven.gate z=parent (127+288*(5269+12288*(a+s*z))) := by
    unfold value parent; rw [base,step]; ring
  rw [eqn]
  exact ticket (by decide +kernel) _

private theorem ten_stock (z : ℕ) : stock (value ten.gate z)=value ten.gate z := by
  let a := (ten.gate.constant-(36658+82944*72737))/6115295232
  let s := ten.gate.slope/6115295232
  have base : ten.gate.constant=36658+82944*(72737+73728*a) := by decide +kernel
  have step : ten.gate.slope=82944*(73728*s) := by decide +kernel
  have eqn : value ten.gate z=parent (127+288*(72737+73728*(a+s*z))) := by
    unfold value parent; rw [base,step]; ring
  rw [eqn]
  exact ticket (by decide +kernel) _

/-- Both links are bought from the original caller, at every scale needed by the dyadic walk. -/
theorem stock_span {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b v k : ℕ}
    (hv : 0<v) (budget : M*2^70*(2^k*2^14*v) ≤ stock b) (below : Below stock P b) :
    label P (2^20*v) ↔ label P (2^(20+k)*v) := by
  apply Row314DyadicBondSpan.span _ v k hv
  intro t ht limit
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have bound := (Nat.mul_le_mul_left (M*2^70) limit).trans budget
  constructor
  · apply seven.sound seven_valid inv
    apply below (value seven.gate z) (Nat.add_pos_left (by decide : 0<seven.gate.constant) _)
      (by unfold value; rw [Nat.add_mod,Nat.mul_mod,show seven.gate.constant%9=1 by decide,
        show seven.gate.slope%9=0 by decide]; simp)
    rw [seven_stock]
    apply lt_of_lt_of_le _ bound
    simp only [seven,value,Nat.mul_succ]; omega
  · apply ten.sound ten_valid inv
    apply below (value ten.gate z) (Nat.add_pos_left (by decide : 0<ten.gate.constant) _)
      (by unfold value; rw [Nat.add_mod,Nat.mul_mod,show ten.gate.constant%9=1 by decide,
        show ten.gate.slope%9=0 by decide]; simp)
    rw [ten_stock]
    apply lt_of_lt_of_le _ bound
    simp only [ten,value,Nat.mul_succ]; omega

def Covered (b : ℕ) : Prop := ∃ v k, 0<v ∧ M*2^70*(2^k*2^14*v) ≤ 2^30*b ∧
    ((Row314SmallerTransfers.Meets b (M*(2^20*v)-1) ∧
      Row314SmallerTransfers.Meets (9*b-1) (M*(2^(20+k)*v)-1)) ∨
     (Row314SmallerTransfers.Meets (9*b-1) (M*(2^20*v)-1) ∧
      Row314SmallerTransfers.Meets b (M*(2^(20+k)*v)-1)))

theorem stock_pay {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b : ℕ}
    (one : b%576=82) (hit : Covered b) (below : Below stock P b) : Q P b := by
  obtain ⟨v,k,hv,budget,ports⟩ := hit
  have chain := stock_span inv hv (budget.trans (oneLower b one)) below
  rcases ports with ⟨a,c⟩ | ⟨c,a⟩
  · exact (meet_labels inv a).trans (chain.trans (meet_labels inv c).symm)
  · exact (meet_labels inv a).trans (chain.symm.trans (meet_labels inv c).symm)

theorem pay {extra P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b m r : ℕ}
    (reg : (m,r) ∈ Row314BatchShieldGeometry.charts) (addr : b%m=r) (one : b%576=82)
    (hit : Covered b) (below : Below (Row314BatchShieldCrossed.cost extra) P b) : Q P b :=
  stock_pay inv one hit (Row314BatchShieldCrossed.stock_below reg addr below)

#print axioms seven_valid
#print axioms ten_valid
#print axioms stock_span
#print axioms pay
end CollatzConjecture.Row314BatchFloorDoubling
