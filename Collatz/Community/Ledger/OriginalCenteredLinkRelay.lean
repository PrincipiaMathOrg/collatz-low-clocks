import Collatz.Community.Ledger.OriginalTwoGateCenteredDescent
import Collatz.Community.Ledger.ForwardLinkOnEG

/-! # Four strictly smaller adjacent links on a common progression

Write M = 3·2^60·w. The raw intermediate indices are 3M/4−40,
M/6−12, M/4−28 and M/12−10. If w is 1 modulo 3 the last
intermediate is three times an even number. Its equivalent link at
twice that number is an admissible smaller multiple of four.
-/
namespace CollatzConjecture.OriginalCenteredLinkRelay

open Function
open ForwardLinkOnEG (G)
open OriginalSinglePairReduction (Invariant)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private pair from Collatz.Community.Ledger.OriginalTwoGateCenteredDescent
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 20000

def unit (w : ℕ) := 2^56*w
def parent (w : ℕ) := 48*unit w-44
def first (w : ℕ) := 36*unit w-40
def second (w : ℕ) := 8*unit w-12
def third (w : ℕ) := 12*unit w-28
def fourth (w : ℕ) := 4*unit w-10
def reduced (w : ℕ) := 2*(fourth w/3)

/-- Conditions on two finite parity words. The constant terms and the
two slopes are checked once at w=1. -/
abbrev Compatible (p a s c q b t e : ℕ) : Prop :=
  a*c+1 ≤ a*s ∧ b*e+1 ≤ b*t ∧
  a*s=2^p*(a*s/2^p) ∧ b*t=2^q*(b*t/2^q) ∧
  T^[p] (a*s-(a*c+1))=T^[q] (b*t-(b*e+1)) ∧
  shortcutSlope p (a*s-(a*c+1))*(a*s/2^p)=
    shortcutSlope q (b*t-(b*e+1))*(b*t/2^q)

theorem contact {p a s c q b t e w : ℕ} (wp : 0<w)
    (ok : Compatible p a s c q b t e) :
    T^[p] (a*(s*w-c)-1)=T^[q] (b*(t*w-e)-1) := by
  obtain ⟨ac,be,left,right,base,slope⟩:=ok
  simp only [Nat.mul_sub,Nat.sub_sub,←Nat.mul_assoc]
  exact pair wp ac be left right base slope

theorem contacts {w : ℕ} (wp : 0<w) :
    T^[22] (4*parent w-1)=T^[20] (4*first w-1) ∧
    T^[61] (8*first w-1)=T^[61] (4*second w-1) ∧
    T^[24] (8*second w-1)=T^[22] (4*third w-1) ∧
    T^[19] (8*third w-1)=T^[18] (4*fourth w-1) ∧
    T^[40] (8*fourth w-1)=T^[42] (8*parent w-1) := by
  simp only [parent,first,second,third,fourth,unit,←Nat.mul_assoc]
  exact ⟨contact wp (by decide +kernel),contact wp (by decide +kernel),
    contact wp (by decide +kernel),contact wp (by decide +kernel),contact wp (by decide +kernel)⟩

theorem raw {w : ℕ} (wp : 0<w) {P : ℕ→Prop} (inv : Invariant P)
    (one : G P (first w)) (two : G P (second w)) (three : G P (third w))
    (four : G P (fourth w)) : G P (parent w) := by
  obtain ⟨a,b,c,d,e⟩:=contacts wp
  intro p
  have x:=one ((of_meet inv ⟨_,_,a⟩).mp p)
  have y:=two ((of_meet inv ⟨_,_,b⟩).mp x)
  have z:=three ((of_meet inv ⟨_,_,c⟩).mp y)
  have last:=four ((of_meet inv ⟨_,_,d⟩).mp z)
  exact (of_meet inv ⟨_,_,e⟩).mp last

private theorem room {w : ℕ} (wp : 0<w) : 16≤unit w :=
  (by decide : 16≤2^56).trans (Nat.le_mul_of_pos_right _ wp)

theorem last_three {w : ℕ} (wp : 0<w) : 3∣fourth w ↔ w%3=1 := by
  have large:=room wp
  have rem : unit w%3=w%3 := by
    unfold unit
    rw [Nat.mul_mod,show 2^56%3=1 by decide,Nat.one_mul,Nat.mod_mod]
  dsimp only [fourth]
  omega

theorem smaller {w : ℕ} (wp : 0<w) (phase : w%3=1) :
    ∀ v ∈ [first w, second w, third w, reduced w], 0<v ∧ v<parent w ∧ 4∣v := by
  have large:=room wp
  have nine:=(last_three wp).mpr phase
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> dsimp only [first,second,third,reduced,fourth,parent] at * <;> omega

theorem transfer {w : ℕ} (wp : 0<w) (phase : w%3=1) {P : ℕ→Prop} (inv : Invariant P)
    (below : ∀ v ∈ [first w,second w,third w,reduced w], G P v) : G P (parent w) := by
  have nine:=(last_three wp).mpr phase
  obtain ⟨q,eqn⟩:=nine
  have qp : 0<q := by have :=room wp;dsimp only [fourth] at eqn;omega
  have moved : G P (fourth w) := by
    have r:=below (reduced w) (by simp)
    rw [reduced,eqn,Nat.mul_div_cancel_left _ (by decide : 0<3)] at r
    rw [eqn]
    exact (ForwardLinkOnEG.link_two_three inv q qp).mpr r
  exact raw wp inv (below _ (by simp)) (below _ (by simp)) (below _ (by simp)) moved

#print axioms contacts
#print axioms smaller
#print axioms transfer
end CollatzConjecture.OriginalCenteredLinkRelay
