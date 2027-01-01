import Collatz.Community.Ledger.PureCurrentResidualRank
import Collatz.Community.Ledger.PureMaskObstruction
import Collatz.Community.Ledger.PureStrongReceipt192

/-!
# Every strong pure receipt removes a whole dyadic class from the row-224 residual

`PureCurrentResidualRank` removes the twelve classes of `PureCurrentSeedBook`. Here the same
argument is run for an *arbitrary* pure exponent `t` with an arbitrary current-price receipt
`receipt t i j` (as produced by `PureCurrentCylinder.certify` or `PurePackedSteps.of_test`):

* `pay`: the whole class `k = 2(centre t + 2^(max i j) q)` is paid at the current wallet `W`;
* `criterion`: the residue-agreement criterion with all such strong classes removed as well;
* `exact_order`, `fresh`: for `t ≥ 192` the class base is outside the height-three slice and
  outside the twelve seed-book classes (distinct exact power of two in `b + 12`);
* `new192`: the receipt `PureStrongReceipt192.rec192` gives such a new class.
-/

namespace CollatzConjecture.PureStrongClasses
open Function TriplingNineStackedThree ThreeHeightSixRank MixedLateSquare PureCurrentIndices
open PureCurrentSeedBook (cases)
open ThreeHeightFourNineRank (Nine)

def index (t h q : ℕ) := 2*(centre t+2^h*q)

/-- Row index lies in a class bought by some strong pure receipt. -/
def strong (k : ℕ) : Prop :=
  ∃ t i j q, PureCurrentCylinder.receipt t i j ∧ k=index t (max i j) q

theorem pay {t i j : ℕ} (saved : PureCurrentCylinder.receipt t i j) (q : ℕ) {P : ℕ→Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P (244+288*index t (max i j) q)) :
    P (244+288*index t (max i j) q) ↔ P (9*(244+288*index t (max i j) q)-1) := by
  let b:=244+288*index t (max i j) q
  have form : b=source t+2^(max i j)*(576*q) := by
    rw [shape t];unfold b index;ring
  have bot : Bottom b := Or.inl (by dsimp [b];omega)
  have bg : 0<b := by dsimp [b];omega
  have raw:=PureCurrentCylinder.prices saved (576*q)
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
    ((∀ k, ¬2^8∣56+72*k → ¬HeightThreeResidualRank.covered k →
      ¬PureCurrentResidualRank.covered k → ¬strong k →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      TriplingAgreementBelowWith W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  rw [PureCurrentResidualRank.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k h a b _ => row k h a b,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k old a b below
    by_cases yes : strong k
    · obtain ⟨t,i,j,q,saved,rfl⟩:=yes
      exact pay saved q inv below
    · exact row k old a b yes below

/-- With the clock past the exit, `b + 12` keeps the pure exponent as its exact power of two. -/
theorem exact_order (t h q : ℕ) (clock : exponent t≤h) :
    ∃ z : ℕ, 244+288*index t h q+12=2^(exponent t)*(2*z+1) := by
  have src : source t+12=2^(exponent t) := PureMaskObstruction.base t
  have e : 244+288*index t h q+12=(source t+12)+576*(2^h*q) := by
    rw [shape t];unfold index;ring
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

/-- A strong class at `t ≥ 192` is new: its base is in neither earlier removal. -/
theorem fresh {t i j : ℕ} (saved : PureCurrentCylinder.receipt t i j)
    (late : 192≤t) (clock : exponent t ≤ max i j) :
    strong (index t (max i j) 0) ∧ ¬HeightThreeResidualRank.covered (index t (max i j) 0) ∧
      ¬PureCurrentResidualRank.covered (index t (max i j) 0) := by
  refine ⟨⟨t,i,j,0,saved,rfl⟩,?_,?_⟩
  · rintro ⟨n,c,big,eq,mask⟩
    simp only [index,Nat.mul_zero,Nat.add_zero] at eq
    have same : centre t=c := by omega
    rw [←same] at mask
    exact PureMaskObstruction.all t n (by omega) mask
  · rintro ⟨v,r,eq⟩
    obtain ⟨z,l⟩:=exact_order t (max i j) 0 clock
    obtain ⟨y,o⟩:=PureCurrentResidualRank.exact_order v r
    rw [eq] at l
    have small : (cases v).1<192 := by fin_cases v <;> decide +kernel
    have lt : exponent (cases v).1<exponent t := by
      unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
    exact clash lt (o.symm.trans l)

/-- The t = 192 receipt (clocks 53044 and 16140) buys a new whole class. -/
theorem new192 :
    let h:=max (8*4945+exponent 192) (8*332+exponent 192)
    strong (index 192 h 0) ∧ ¬HeightThreeResidualRank.covered (index 192 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 192 h 0) :=
  fresh PureStrongReceipt192.rec192 (by omega) (le_max_of_le_left (by omega))

#print axioms pay
#print axioms criterion
#print axioms exact_order
#print axioms fresh
#print axioms new192
end CollatzConjecture.PureStrongClasses
