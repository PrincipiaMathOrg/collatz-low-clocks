import Collatz.Ledger.Row314PrepaidRay12

namespace CollatzConjecture.Row314PrepaidTernaryEdges
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootRank (Foot CompanionBook)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old rank NewPurchase)
open Row314BatchRationalReturns (Returns arm)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private certify from Collatz.Ledger.Row314PrepaidRay12
set_option exponentiation.threshold 25000
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

inductive Ray where
  | r29 | r31 | r35 | r40 | r42

structure Data where
  directBase : ℕ
  directStep : ℕ
  anchor : ℕ
  clock : ℕ
  offset : ℕ
  stride : ℕ
  modulus : ℕ
  residue : ℕ

def Ray.data : Ray → Data
  | .r29 => ⟨5004055690642,2972033482752,5821054354,168,151389,177147,2038431744,1744190866⟩
  | .r31 => ⟨6244781145490,5283615080448,91435187602,210,8100,19683,2038431744,1744190866⟩
  | .r35 => ⟨8005986172306,5283615080448,91435187602,210,14661,19683,2038431744,1744190866⟩
  | .r40 => ⟨27023769890578,21134460321792,1192762830610,201,15309,19683,18345885696,280260370⟩
  | .r42 => ⟨853384399043986,427972821516288,91435187602,210,880713,1594323,2038431744,1744190866⟩

abbrev big (r : Ray) := 64*2^(r.data.clock+20040)
abbrev mid (r : Ray) := (64*3^20)*2^(r.data.clock+20000)
def buyer (r : Ray) (z : ℕ) := r.data.anchor+big r*(r.data.offset+r.data.stride*z)
def helper (r : Ray) (z : ℕ) := r.data.anchor+mid r*(r.data.offset+r.data.stride*z)

private theorem direct (r : Ray) (t : ℕ) : Shield (r.data.directBase+r.data.directStep*t) := by
  apply Row314CarrySixShield.direct
  cases r
  · exact .ray29 t
  · exact .ray31 t
  · exact .ray35 t
  · exact .ray40 t
  · exact .ray42 t

private theorem ray_data (r : Ray) :
    0<r.data.anchor ∧ 0<r.data.offset ∧ r.data.anchor%576=82 ∧
    (r.data.modulus,r.data.residue) ∈ Row314BatchShieldGeometry.charts ∧
    r.data.anchor%r.data.modulus=r.data.residue ∧ mid r%r.data.modulus=0 ∧
    r.data.anchor%147456≠65170 ∧ mid r%147456=0 ∧
    ((big r*r.data.offset)%576=0 ∧ (big r*r.data.stride)%576=0) ∧
    0<r.data.directStep ∧ r.data.directBase≤buyer r 0 ∧
    (buyer r 0-r.data.directBase)%r.data.directStep=0 ∧
    (big r*r.data.stride)%r.data.directStep=0 ∧
    mid r<big r ∧ big r≤2^98*mid r ∧
    2^4096*r.data.anchor+2^4096*(2^r.data.clock*3^10000)<2^(r.data.clock+20000) := by
  cases r <;> decide +kernel

private theorem centers (r : Ray) :
    Returns 1 r.data.anchor r.data.clock 2 1 ∧
    Returns 1 (9*(r.data.anchor:ℤ)-1) r.data.clock 2 1 := by
  cases r <;> decide +kernel

private def clear (a : ℕ) (g : Gate) : Bool :=
  decide (Avoids a (2^64*3^20) g.form.slope (g.form.constant%g.form.slope))

private theorem registry (r : Ray) {gs : List Gate} (book : CompanionBook gs) :
    gs.all (clear r.data.anchor)=true := by
  have check (a : ℕ) (ok : a=5821054354 ∨ a=91435187602 ∨ a=1192762830610) :
      gs.all (clear a)=true := by
    rcases ok with rfl | rfl | rfl <;> cases book <;> decide +kernel
  apply check
  cases r <;> decide +kernel

theorem helper_outside (r : Ray) (z : ℕ) : ¬Foot (helper r z) := by
  have multiple : (2^64*3^20) ∣ mid r := by cases r <;> decide +kernel
  obtain ⟨k,hk⟩ := multiple
  rintro ⟨gs,book,g,member,addr⟩
  have checked := List.all_eq_true.mp (registry r book) g member
  have clearAt := avoids_at (of_decide_eq_true checked) (k*(r.data.offset+r.data.stride*z))
  change (r.data.anchor+(2^64*3^20)*(k*(r.data.offset+r.data.stride*z)))%g.form.slope≠_ at clearAt
  apply clearAt; simpa only [helper,hk,Nat.mul_assoc] using addr

private theorem in_shield (r : Ray) (z : ℕ) : Shield (buyer r z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pos,ge,off,step,_⟩ := ray_data r
  obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero off
  obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero step
  have initial : buyer r 0=r.data.directBase+r.data.directStep*i := by omega
  have eq : buyer r z=buyer r 0+(big r*r.data.stride)*z := by simp only [buyer]; ring
  rw [eq,initial,hs,show r.data.directBase+r.data.directStep*i+r.data.directStep*s*z
      =r.data.directBase+r.data.directStep*(i+s*z) by ring]
  exact direct r _

private theorem prices (r : Ray) (z : ℕ) : OwnOne (helper r z) ∧ (buyer r z)%576=82 ∧
    helper r z<buyer r z ∧ ¬old (helper r z)<old (buyer r z) := by
  classical
  obtain ⟨ap,op,one,reg,addr,flat,away,flat2,bflat,_,_,_,_,sm,gap,_⟩ := ray_data r
  have phase (m : ℕ) (f : mid r%m=0) : helper r z%m=r.data.anchor%m := by
    simp [helper,Nat.add_mod,Nat.mul_mod,f]
  have hf : mid r%576=0 := by omega
  have own : OwnOne (helper r z) := ⟨(phase _ hf).trans one,fun h => away ((phase _ flat2).symm.trans h)⟩
  have bp : buyer r z%576=82 := by
    rw [buyer,Nat.mul_add,←Nat.mul_assoc (big r) r.data.stride]
    simp [Nat.add_mod,Nat.mul_mod,bflat.1,bflat.2,one]
  have coef : 0<r.data.offset+r.data.stride*z := by omega
  have smaller := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right sm coef) r.data.anchor
  have size : buyer r z≤2^98*helper r z := by
    have g := Nat.mul_le_mul_right (r.data.offset+r.data.stride*z) gap
    rw [Nat.mul_assoc (2^98) (mid r)] at g
    have h := Nat.le_mul_of_pos_left r.data.anchor (by decide : 0<2^98)
    unfold buyer helper
    rw [Nat.mul_add (2^98) r.data.anchor]
    exact Nat.add_le_add h g
  have oldHelper : old (helper r z)=K*stock (helper r z) :=
    Row314CostlyTerminalLift.at_retained (Row314BatchShieldCrossed.unmarked reg ((phase _ flat).trans addr))
  have floor := Row314ActualTerminalBounds.outside_stock own (helper_outside r z)
  have shield : stock (buyer r z)=2^30*buyer r z := shield_stock bp (in_shield r z)
  have size' := Nat.mul_le_mul_left (2^30) size
  rw [←Nat.mul_assoc,show (2:ℕ)^30*2^98=2^128 by decide +kernel] at size'
  refine ⟨own,bp,smaller,not_lt_of_ge ?_⟩
  rw [oldHelper]
  exact (Row314BatchMixedPrice.ceiling Extra _).trans
    (Nat.mul_le_mul_left K (by rw [shield]; exact size'.trans floor))

theorem straight (r : Ray) (z : ℕ) :
    Row314SmallerTransfers.Meets (buyer r z) (helper r z) ∧
    Row314SmallerTransfers.Meets (9*buyer r z-1) (9*helper r z-1) := by
  let d := r.data
  let t := (64*2^20000)*(d.offset+d.stride*z)
  have eqB : buyer r z=d.anchor+2^(d.clock+2*20)*t := by
    simp only [buyer,big,d,t,pow_add]; ring
  have eqD : helper r z=d.anchor+2^d.clock*(3^20*t) := by
    simp only [helper,mid,d,t,pow_add]; ring
  have apos := (ray_data r).1
  have bp : 0<buyer r z := by unfold buyer; omega
  have cp : 0<helper r z := by unfold helper; omega
  obtain ⟨l,u⟩ := centers r
  have ll : Returns 1 (d.anchor:ℤ) d.clock (2*20) 20 := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated l 20
  have uu : Returns 1 (9*(d.anchor:ℤ)-1) d.clock (2*20) 20 := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated u 20
  have low := arm (b:=buyer r z) (c:=helper r z) (t:=(t:ℤ)) (by decide : (1:ℤ)%2=1) ll
    (by rw [eqB]; push_cast; ring) (by rw [eqD]; push_cast; ring)
  have high := arm (b:=9*buyer r z-1) (c:=9*helper r z-1) (t:=9*(t:ℤ)) (by decide : (1:ℤ)%2=1) uu
    (by rw [Nat.cast_sub (by omega),eqB]; push_cast; ring)
    (by rw [Nat.cast_sub (by omega),eqD]; push_cast; ring)
  exact ⟨low,high⟩

/-- Each of the five direct Shield progressions buys a height-one helper that
    lay above its budget at the previous rank. Its comparison follows at the
    same physical caller, for every invariant of the shortcut map. -/
theorem paid (r : Ray) (z : ℕ) :
    Shield (buyer r z) ∧ ¬old (helper r z)<old (buyer r z) ∧
    rank (helper r z)=helper r z ∧ NewPurchase (buyer r z) := by
  obtain ⟨ap,op,phase,_,_,_,_,_,_,_,_,_,_,_,_,room⟩ := ray_data r
  obtain ⟨own,bp,less,denied⟩ := prices r z
  obtain ⟨lo,hi⟩ := centers r
  have h1 (u : ℕ) : (r.data.anchor+(64*3^20)*u)%576=82 := by omega
  have fee (u : ℕ) : old (r.data.anchor+(64*3^20)*u)≤2^4096*(r.data.anchor+(64*3^20)*u) :=
    (Row314BatchRationalDiscount.upper_price Extra (h1 u)).trans
      (Nat.mul_le_mul_right _ (by decide +kernel))
  have cp : 0<helper r z := by unfold helper; omega
  have cert : Row314PrepaidRank.Certificate old (helper r z) := by
    change Row314PrepaidRank.Certificate old
      (r.data.anchor+((64*3^20)*2^(r.data.clock+20000))*(r.data.offset+r.data.stride*z))
    rw [Nat.mul_assoc]
    exact certify (n:=10000) ap (by decide) (by omega) (fun u => by have := h1 u; omega) fee room lo hi
  have cFloor := Row314BatchMixedPrice.physical Extra own.1
  have bFloor := Row314BatchMixedPrice.physical Extra bp
  have desc := Row314PrepaidRank.purchase cFloor bFloor cert less
  refine ⟨in_shield r z,denied,Row314PrepaidRank.at_prepaid cFloor cert,helper r z,cp,?_,denied,desc,?_⟩
  · have := own.1; omega
  · intro P inv q
    obtain ⟨low,high⟩ := straight r z
    exact (meet_labels inv low).trans (q.trans (meet_labels inv high).symm)

#print axioms helper_outside
#print axioms paid
end CollatzConjecture.Row314PrepaidTernaryEdges
