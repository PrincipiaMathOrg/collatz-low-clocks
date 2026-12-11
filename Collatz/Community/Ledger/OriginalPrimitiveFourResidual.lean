import Collatz.Community.Ledger.OriginalPrimitiveTwoAddresses
import Collatz.Community.Ledger.OriginalPrimitiveThirdContact
import Collatz.Community.Ledger.OriginalRemainingPairDescent

/-! # Three successive ordinary reductions in the historical fourth residual

The last return has a different word from the first two. Its upper arm
reaches the original outer upper arm at clock 41, so the same exclusion
of affordable upper arrivals applies at the fourth label.
-/
namespace CollatzConjecture.OriginalPrimitiveFourResidual

open Function Filter OriginalPrimitiveTwoContacts
open OriginalPrimitiveTwoMeetingBarrier (Separated)
open OriginalCenteredReturnFamily (Block members parent origin)
open OriginalRowZeroDistinctDefects (Branch chart)
open OriginalRemainingPairDescent (Remaining)
open OriginalTwelveJointResidual (NoUpper)
open OriginalTransientShortPath (Transient SeedFree)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
open private apply_rule from Collatz.Community.Ledger.OriginalPrimitiveTwoSeparatedBlock
open private twice from Collatz.Community.Ledger.OriginalPrimitiveTwoResidual
open private remaining_of_outside from Collatz.Community.Ledger.OriginalRemainingPairDescent
open private residues from Collatz.Community.Ledger.OriginalRowZeroChartComposition
open private child_phase from Collatz.Community.Ledger.OriginalPrimitiveThirdContact
set_option Elab.async false

abbrev center : ℕ := 2625621430780

private theorem index_of_phase {v : ℕ} (phase : B v ≡ center [MOD 3^28]) :
    v ≡ 308571 [MOD 531441] := by
  have same := phase.trans (by decide +kernel : center ≡ B 308571 [MOD 3^28])
  unfold B at same
  have step:=Nat.ModEq.add_left_cancel' b₀ same
  have line (x : ℕ) : 2^45*3^16*x=3^16*(2^45*x) := by ring
  rw [line,line] at step
  change 3^16*(2^45*v) ≡ 3^16*(2^45*308571) [MOD 3^16*531441] at step
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 531441 (2^45)=1)
    (Nat.ModEq.mul_left_cancel' (by decide : 3^16≠0) step)

private theorem new_label {v E : ℕ} (edge : OriginalPrimitiveThirdContact.Balance v E)
    (b : Branch) (w : ℕ) : E ≠ (chart b).B w := by
  have hit : 531441*E+138854 ≡ 0 [MOD 512] := by
    rw [show 531441*E+138854=524288*D v from edge]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide : 512∣524288) _)
  have ee : E ≡ 314 [MOD 512] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 512 531441=1)
    (Nat.ModEq.add_right_cancel' 138854 (hit.trans (by decide : 0 ≡ 531441*314+138854 [MOD 512])))
  have other : ¬ (chart b).b ≡ 314 [MOD 512] := by cases b <;> decide +kernel
  have old:=(residues b w).2.of_dvd (by decide : 512∣2048)
  intro eqn
  rw [eqn] at ee
  exact other (old.symm.trans ee)

structure Four (v E : ℕ) : Prop where
  first : Edge (B v) (C v) 45
  second : Edge (C v) (D v) 56
  third : OriginalPrimitiveThirdContact.Edge v E
  residual : Residual4 (B v) ∧ Residual4 (C v) ∧ Residual4 (D v) ∧ Residual4 E
  squares : Separated (B v) ∧ Separated (C v) ∧ Separated (D v) ∧ Separated E

theorem Four.remaining {v E : ℕ} (h : Four v E) :
    Remaining (B v) ∧ Remaining (C v) ∧ Remaining (D v) ∧ Remaining E := by
  obtain ⟨rb,rc,rd,re⟩:=h.residual
  exact ⟨remaining_of_outside rb (fun b w=>(OriginalPrimitiveThreeOutside.outside v b w).1),
    remaining_of_outside rc (fun b w=>(OriginalPrimitiveThreeOutside.outside v b w).2.1),
    remaining_of_outside rd (fun b w=>(OriginalPrimitiveThreeOutside.outside v b w).2.2),
    remaining_of_outside re (new_label h.third.balance)⟩

def Physical (P : ℕ) := OriginalPrimitiveTwoSeparatedBlock.Physical P ∧ P ≡ center [MOD 3^28]

def Joint (P : ℕ) : Prop := ∃ v E, P=B v ∧ Four v E

private theorem blocks : ∀ᶠ m in atTop, Block center Physical m := by
  have base:=OriginalPrimitiveTwoSeparatedBlock.blocks_from (a:=center) (u:=1) (k₀:=35184372042542) (by decide +kernel)
  filter_upwards [base,eventually_ge_atTop (10:ℕ)] with m block hm
  obtain ⟨big,near,membersAt⟩:=OriginalCenteredReturnFamily.origin_spec block
  refine ⟨origin center OriginalPrimitiveTwoSeparatedBlock.Physical m,big,near,?_⟩
  intro t ht
  obtain ⟨cap,physical⟩:=membersAt t ht
  exact ⟨cap,physical,OriginalPrimitiveTwoAddresses.member_phase (by omega : 28 ≤ 10*m-1) block t⟩

private theorem rule : ∀ᶠ m in atTop, ∀ P : ℕ,
    P.log2+1≤1251*m → Physical P → NoUpper P (2000*m) → Joint P := by
  filter_upwards [apply_rule,eventually_ge_atTop (10:ℕ)] with m base hm
  rintro P cap ⟨physical,address⟩ no
  obtain ⟨⟨v,eqn,first,second,rb,rc,rd⟩,squares,reserve⟩:=base P cap physical no
  obtain ⟨sb,sc,sd⟩:=squares v eqn
  obtain ⟨g,gcap,tail⟩:=reserve v eqn
  subst P
  obtain ⟨E,edge⟩:=OriginalPrimitiveThirdContact.third second.child_live (index_of_phase address)
  have lo:=(OriginalPrimitiveThirdContact.smaller edge.balance).1
  have order:=((edge.smaller.trans second.smaller).trans first.smaller).le
  have width : E.log2≤(B v).log2 := (Nat.le_log2 (by omega : B v≠0)).mpr
    (((Nat.le_log2 (by omega : E≠0)).mp (le_refl E.log2)).trans order)
  have re:=OriginalJointReturnResidual.scaled lo order
    (child_phase edge.balance edge.admitted) edge.child_live cap
    (by omega : 41≤16*m) (OriginalPrimitiveThirdContact.upper41 edge.balance) no
  have se:=OriginalPrimitiveThirdContact.separated edge (by omega : E.log2+1≤1251*g) tail
  exact ⟨v,E,rfl,⟨first,second,edge,⟨rb,rc,rd,re⟩,⟨sb,sc,sd,se⟩⟩⟩

/-- The denominator contains every parent in each selected physical block. -/
theorem share (cz : CZRational23) (transient : Transient (9*center-1)) (free : SeedFree (9*center-1)) :
    Tendsto (fun m=>((members center Physical Joint m).card:ℝ)/count m) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by decide +kernel) transient free blocks rule

theorem cofinal (cz : CZRational23) (transient : Transient (9*center-1)) (free : SeedFree (9*center-1))
    (L : ℕ) : ∃ v E, L<E ∧ Four v E := by
  obtain ⟨P,big,v,E,eqn,h⟩:=OriginalCenteredReturnFamily.cofinal cz (by decide +kernel : 0<center)
    transient free blocks rule (8*L)
  rw [eqn] at big
  have cb:=twice h.first.balance h.first.large
  have dc:=twice h.second.balance h.second.large
  have ed : 531441*E+138854=524288*D v := h.third.balance
  have el:=(OriginalPrimitiveThirdContact.smaller h.third.balance).1
  exact ⟨v,E,by omega,h⟩

#print axioms Four.remaining
#print axioms share
#print axioms cofinal
end CollatzConjecture.OriginalPrimitiveFourResidual
