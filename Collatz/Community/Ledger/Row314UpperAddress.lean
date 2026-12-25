import Collatz.Community.Ledger.Row314JointUnit
import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314UpperAddress

open Row314CriticalTransfer (Active Inv Valid)
open Row314CriticalOriginal (old L original_distinct two_original lp)
open Row314UnitSingle (Root)
open Row314OrbitRank (Origin Agree single)
open Row314UnitContacts (Near Listed near)
open Row314FourIntervalCore (clock_label)
open Row314CommonRank (parent)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314RepriceLower (DirectImages)
open ThreeHeightSixGateCertificates (Form value endpoint)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 40000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 4096

variable {P : ℕ → Prop} {n b d t : ℕ}

abbrev X (b : ℕ) := 81*b/16
def AtTop (b n : ℕ) : Prop := b%576=82 ∧ old b=b ∧ 16*n+2=81*b
def HasTop (n : ℕ) : Prop := ∃ b, AtTop b n

theorem address (row : b%576=82) :
    16*X b+2=81*b ∧ 0 < b/2 ∧ b/2%3≠0 ∧ b/2 < X b ∧ (X b)%3≠0 ∧
    (X b)%2916=415 := by
  obtain ⟨i,rfl⟩ : ∃ i, b=82+576*i := ⟨b/576,by omega⟩
  have e : X (82+576*i)=415+2916*i := by unfold X;omega
  rw [e]
  omega

theorem labels (inv : Inv P) (row : b%576=82) :
    Q P b ↔ (P (b/2) ↔ P (X b)) := by
  obtain ⟨i,rfl⟩ : ∃ i, b=82+576*i := ⟨b/576,by omega⟩
  have lo := clock_label inv ⟨82,576⟩ 1 i (by decide +kernel)
  have hi := clock_label inv ⟨737,5184⟩ 4 i (by decide +kernel)
  rw [show endpoint ⟨82,576⟩ 1=⟨41,288⟩ by decide +kernel] at lo
  rw [show endpoint ⟨737,5184⟩ 4=⟨415,2916⟩ by decide +kernel] at hi
  change (P (82+576*i) ↔ P (41+288*i)) at lo
  change (P (737+5184*i) ↔ P (415+2916*i)) at hi
  unfold Q
  rw [show (82+576*i)/2=41+288*i by omega,show X (82+576*i)=415+2916*i by unfold X;omega,
    show 9*(82+576*i)-1=737+5184*i by omega]
  exact iff_congr lo hi

theorem issued (q : Origin old b n) : Active old b := by
  obtain ⟨_,l,_⟩ := q
  exact l.active

theorem cost_le (a : Active old b) : b ≤ old b := by
  rcases (two_original a).2 with e|e
  · exact e.ge
  rw [e]
  exact Nat.le_mul_of_pos_left _ lp

theorem bound (q : Origin old b n) :
    n ≤ X b ∧ 16*n+2 ≤ 81*b ∧ 81*b ≤ 81*old b := by
  have a := issued q
  have row := (two_original a).1
  obtain ⟨price,p,u,l,v,_⟩ := address row
  obtain ⟨P,inv,_,bad,f⟩ := q.obstruction
  have top : n ≤ X b := by
    by_contra! h
    exact bad ((labels inv row).mpr ((f.prior _ p u (l.trans h)).trans
      (f.prior _ (p.trans l) v h).symm))
  exact ⟨top,by omega,Nat.mul_le_mul_left _ (cost_le a)⟩

theorem identifies (s : AtTop d n) (inv : Inv P) (low : Agree P n) :
    Q P d ↔ (P n ↔ P 1) := by
  obtain ⟨row,_,e⟩ := s
  obtain ⟨link,p,u,l,_⟩ := address row
  have eq : X d=n := by omega
  rw [labels inv row,eq,low _ p u (l.trans_eq eq)]
  exact iff_comm

/-- The original owner of such a unit can be read from the unit alone. -/
theorem owner (q : Origin old b n) (s : AtTop d n) : b=d := by
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  obtain ⟨row,price,e⟩ := s
  have order : old b ≤ old d := by
    by_contra! lt
    exact f.differs ((identifies ⟨row,price,e⟩ inv f.prior).mp
      (low d (by omega) (by omega) lt))
  have cmp := (bound q).2.1
  have v := cost_le (issued q)
  omega

theorem exact_charge (q : Origin old b n) :
    HasTop n ↔ 81*old b=16*n+2 := by
  constructor
  · rintro ⟨d,p⟩
    rw [owner q p,p.2.1]
    exact p.2.2.symm
  intro e
  obtain ⟨_,a,c⟩ := bound q
  exact ⟨b,(two_original (issued q)).1,by omega,by omega⟩

theorem assigned (s : AtTop d n) (r : Root n) : Origin old d n := by
  obtain ⟨b,q,_⟩ := Row314OrbitRank.represented original_distinct r
  rw [← owner q s]
  exact q

theorem strict (q : Origin old b n) (h : ¬HasTop n) : 16*n+2 < 81*old b := by
  obtain ⟨_,a,c⟩ := bound q
  exact lt_of_le_of_ne (a.trans c) (fun e => h ((exact_charge q).mpr e.symm))

theorem fifth (inv : Inv P) (t : ℕ) :
    P (9*(5144340754+2579890176*t)-1) ↔ P (16480478363+8264970432*t) := by
  have lo := clock_label inv ⟨46299066785,23219011584⟩ 17 t (by decide +kernel)
  have hi := clock_label inv ⟨16480478363,8264970432⟩ 6 t (by decide +kernel)
  rw [show endpoint ⟨46299066785,23219011584⟩ 17=
      endpoint ⟨16480478363,8264970432⟩ 6 by decide +kernel] at lo
  rw [show 9*(5144340754+2579890176*t)-1=46299066785+23219011584*t by omega]
  exact lo.trans hi.symm

theorem fifth_bound (q : Origin old (5144340754+2579890176*t) n) :
    n ≤ 16480478363+8264970432*t := by
  obtain ⟨P,inv,_,bad,f⟩ := q.obstruction
  by_contra! no
  have left := f.prior (5144340754+2579890176*t) (by omega) (by omega) (by omega)
  have right := f.prior (16480478363+8264970432*t) (by omega) (by omega) no
  exact bad (left.trans ((fifth inv t).trans right).symm)

theorem direct_cases (h : DirectImages b) :
    (∃ g, 0 < g ∧ Listed b g) ∨ ∃ t, b=5144340754+2579890176*t := by
  cases h with
  | ray0 t => exact .inl ⟨1,by decide,.row0 t⟩
  | ray1 t => exact .inl ⟨1,by decide,.row1 t⟩
  | ray2 t => exact .inl ⟨6,by decide,.row2 t⟩
  | ray3 t => exact .inl ⟨6,by decide,.row3 t⟩
  | ray4 t => exact .inl ⟨378,by decide,.row4 t⟩
  | ray5 t => exact .inr ⟨t,rfl⟩
  | ray6 t => exact .inl ⟨1,by decide,.row6 t⟩
  | ray7 t => exact .inl ⟨6,by decide,.row7 t⟩
  | ray8 t => exact .inl ⟨252,by decide,.row8 t⟩
  | ray9 t => exact .inl ⟨336,by decide,.row9 t⟩
  | ray10 t => exact .inl ⟨958,by decide,.row10 t⟩
  | ray11 t => exact .inl ⟨99,by decide,.row11 t⟩
  | ray12 t => exact .inl ⟨79,by decide,.row12 t⟩
  | ray13 t => exact .inl ⟨16,by decide,.row13 t⟩
  | ray14 t => exact .inl ⟨4,by decide,.row14 t⟩
  | ray15 t => exact .inl ⟨29,by decide,.row15 t⟩
  | ray16 t => exact .inl ⟨8,by decide,.row16 t⟩
  | ray17 t => exact .inl ⟨1,by decide,.row17 t⟩
  | ray18 t => exact .inl ⟨6,by decide,.row18 t⟩
  | ray19 t => exact .inl ⟨1438,by decide,.row19 t⟩
  | ray20 t => exact .inl ⟨639,by decide,.row20 t⟩
  | ray21 t => exact .inl ⟨639,by decide,.row21 t⟩
  | ray22 t => exact .inl ⟨1438,by decide,.row22 t⟩
  | ray23 t => exact .inl ⟨6,by decide,.row23 t⟩
  | ray24 t => exact .inl ⟨67,by decide,.row24 t⟩
  | ray25 t => exact .inl ⟨639,by decide,.row25 t⟩
  | ray26 t => exact .inl ⟨1438,by decide,.row26 t⟩
  | ray27 t => exact .inl ⟨1438,by decide,.row27 t⟩
  | ray28 t => exact .inl ⟨639,by decide,.row28 t⟩
  | ray29 t => exact .inl ⟨136,by decide,.row29 t⟩
  | ray30 t => exact .inl ⟨74,by decide,.row30 t⟩
  | ray31 t => exact .inl ⟨40,by decide,.row31 t⟩
  | ray32 t => exact .inl ⟨639,by decide,.row32 t⟩
  | ray33 t => exact .inl ⟨639,by decide,.row33 t⟩
  | ray34 t => exact .inl ⟨1438,by decide,.row34 t⟩
  | ray35 t => exact .inl ⟨40,by decide,.row35 t⟩
  | ray36 t => exact .inl ⟨1438,by decide,.row36 t⟩
  | ray37 t => exact .inl ⟨10,by decide,.row37 t⟩
  | ray38 t => exact .inl ⟨49,by decide,.row38 t⟩
  | ray39 t => exact .inl ⟨49,by decide,.row39 t⟩
  | ray40 t => exact .inl ⟨336,by decide,.row40 t⟩
  | ray41 t => exact .inl ⟨6,by decide,.row41 t⟩
  | ray42 t => exact .inl ⟨40,by decide,.row42 t⟩
  | ray43 t => exact .inl ⟨49,by decide,.row43 t⟩

theorem direct (q : Origin old b n) (h : DirectImages b) : 16*n+2 < 81*b := by
  rcases direct_cases h with ⟨g,p,w⟩|⟨i,rfl⟩
  · have cut := Row314JointUnit.near_bound q (near w)
    have lt := (Nat.le_mul_of_pos_left n p).trans_lt cut
    omega
  have le := fifth_bound q
  omega

theorem off_direct (s : AtTop b n) (r : Root n) : ¬DirectImages b :=
  fun h => (direct (assigned s r) h).ne s.2.2

theorem terminal (s : AtTop b n) (r : Root n) :
    ∃ h, Row314CommonRank.Guard h ∧ h%8=7 ∧ Row314CostedPointed.terminal h b := by
  classical
  have a := issued (assigned s r)
  obtain ⟨k,rfl,_,cb,_⟩ := Row314CriticalOriginal.critical a
  have one := s.1
  by_cases hit : Discounted (parent k)
  · obtain ⟨_,h,guard,_,row,term,_⟩ := hit
    exact ⟨h,guard,row,term⟩
  have held : Row314TwoFamilyIndependentFootprints.Shield (parent k) := by
    rcases (cb.resolve_right hit).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    change (82+288*k)%576=82 at one
    omega
  have eq := (Row314CriticalOriginal.at_shield one held hit).symm.trans s.2.1
  have lt := Nat.mul_lt_mul_of_pos_right (show 1 < L by decide +kernel) a.1.1
  rw [one_mul,eq] at lt
  exact (lt_irrefl _ lt).elim

theorem distinct_top (s : AtTop b n) (y : AtTop d n) : b=d := by
  have := s.2.2
  have e := y.2.2
  omega

#print axioms address
#print axioms labels
#print axioms bound
#print axioms identifies
#print axioms owner
#print axioms exact_charge
#print axioms assigned
#print axioms strict
#print axioms fifth
#print axioms fifth_bound
#print axioms direct
#print axioms terminal
#print axioms off_direct
end CollatzConjecture.Row314UpperAddress
