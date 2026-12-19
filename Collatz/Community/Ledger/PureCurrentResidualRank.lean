import Collatz.Community.Ledger.PureCurrentIndices
import Collatz.Community.Ledger.PureCurrentSeedBook
import Collatz.Community.Ledger.HeightThreeResidualRank
namespace CollatzConjecture.PureCurrentResidualRank
open Function TriplingNineStackedThree ThreeHeightSixRank MixedLateSquare PureCurrentIndices
open PureCurrentSeedBook (cases)
open ThreeHeightFourNineRank (Nine)

def index (v : Fin 12) (q : ℕ) :=
  2*(centre (cases v).1+2^(max (cases v).2.1 (cases v).2.2)*q)
def covered (k : ℕ) : Prop := ∃ v q, k=index v q

/-- Every caller in the class retains the pure exponent as the exact power of two in b+12. -/
theorem exact_order (v : Fin 12) (q : ℕ) :
    ∃ z : ℕ, 244+288*index v q+12=2^(exponent (cases v).1)*(2*z+1) := by
  let t:=(cases v).1
  let h:=max (cases v).2.1 (cases v).2.2
  have clock : exponent t≤h := by unfold t h;fin_cases v <;> decide +kernel
  have ex : 4≤exponent t := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have floor:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ex
  have src : source t+12=2^(exponent t) := by
    unfold source MixedBundleTrajectory.B;rw [Nat.mul_one]
    change 2^(exponent t)-12+12=2^(exponent t);omega
  have e : 244+288*index v q+12=(source t+12)+576*(2^h*q) := by
    rw [shape t];unfold index t h;ring
  refine ⟨288*(2^(h-exponent t)*q),?_⟩
  rw [e,src]
  have pow : 2^h=(2:ℕ)^(exponent t)*2^(h-exponent t) := by rw [←pow_add,Nat.add_sub_of_le clock]
  rw [pow];ring

private theorem clash {a b z w : ℕ} (lt : a<b) :
    2^a*(2*z+1)≠2^b*(2*w+1) := by
  intro eq
  have e : 2^b=(2:ℕ)^a*(2*2^(b-(a+1))) := by
    rw [←pow_succ',←pow_add];congr 1;omega
  rw [e,Nat.mul_assoc] at eq
  have bad:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) eq
  rw [Nat.mul_assoc] at bad
  omega

theorem disjoint (v w : Fin 12) (q r : ℕ) (different : (cases v).1≠(cases w).1) :
    index v q≠index w r := by
  intro same
  obtain ⟨z,l⟩:=exact_order v q
  obtain ⟨y,h⟩:=exact_order w r
  rw [same] at l
  have equal:=l.symm.trans h
  by_cases low : (cases v).1<(cases w).1
  · exact clash (by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega) equal
  · exact clash (by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega) equal.symm

theorem additional (v : Fin 12) : ¬HeightThreeResidualRank.covered (index v 0) ∧ covered (index v 0) := by
  refine ⟨?_,⟨v,0,rfl⟩⟩
  rintro ⟨n,j,big,eq,mask⟩
  simp only [index,Nat.mul_zero,Nat.add_zero] at eq
  have same : centre (cases v).1=j := by omega
  rw [←same] at mask
  have small : (cases v).1<192 := by fin_cases v <;> decide +kernel
  exact outside small n big mask

theorem pay (v : Fin 12) (q : ℕ) {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P (244+288*index v q)) :
    P (244+288*index v q) ↔ P (9*(244+288*index v q)-1) := by
  let t:=(cases v).1
  let i:=(cases v).2.1
  let j:=(cases v).2.2
  let b:=244+288*index v q
  have form : b=source t+2^(max i j)*(576*q) := by
    rw [shape t];unfold b index t i j;ring
  have bot : Bottom b := Or.inl (by dsimp [b];omega)
  have bg : 0<b := by dsimp [b];omega
  have raw:=PureCurrentCylinder.prices (PureCurrentSeedBook.verified v) (576*q)
  change 2^500*shortcutStep^[i] (source t+2^(max i j)*(576*q))<_ ∧
    2^500*shortcutStep^[j] (9*(source t+2^(max i j)*(576*q))-1)<_ at raw
  rw [←form] at raw
  have label (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have finish (k x : ℕ) (pos : 0<x) (cash : 2^500*shortcutStep^[k] x<b) : P x ↔ P 1 := by
    have nonzero : 0<shortcutStep^[k] x := by
      have h:=PureExitOdds.lower k x
      have p:0<3^PureExitOdds.odds k x*x := by positivity
      by_contra! z;rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at h;omega
    exact (label k x).trans (HeightThreeCurrentWallet.wallet inv bot below nonzero cash)
  exact (finish i b bg raw.1).trans (finish j (9*b-1) (by omega) raw.2).symm

theorem criterion {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k → ¬HeightThreeResidualRank.covered k → ¬covered k →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      TriplingAgreementBelowWith W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  rw [HeightThreeResidualRank.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k h prev _ => row k h prev,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k old prev below
    by_cases yes : covered k
    · obtain ⟨v,q,rfl⟩:=yes
      exact pay v q inv below
    · exact row k old prev yes below

#print axioms disjoint
#print axioms additional
#print axioms pay
#print axioms criterion
end CollatzConjecture.PureCurrentResidualRank
