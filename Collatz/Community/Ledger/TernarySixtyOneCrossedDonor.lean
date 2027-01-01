import Collatz.Community.Ledger.TernaryOriginalAllPhasesCriterion
import Collatz.Community.Ledger.TernaryBothEvenFrontier
import Collatz.Community.Ledger.ExactGateMeetWord314

/-!
# The whole 61-cofactor original family is paid by one crossed donor

For `B = TernaryEvenDonorWall.B t = 61*K0*2^(786+54t) - 101` (every `t`) the single cheaper
original donor `c = (8*(B+101) - 1815)/27` (row 303, fee `81000*c`, `c/B` about `8/27`) has the
crossed contacts `T^24 B = T^27 (9c-1)` and `T^26 (9B-1) = T^29 c`, hence `Q P c` gives `Q P B`.
Part think-91de66bc31c1 (Fable 5.2).
-/

namespace CollatzConjecture.TernarySixtyOneCrossedDonor
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open TernaryEvenDonorWall (B K)
open TernaryReversal33Frontier (frontierOf)
open FundedParentGeometry (height)
open FundedParentPrefix
open private prod from Collatz.Community.Ledger.TernaryEvenDonorWall
open private transfer from Collatz.Community.Ledger.TernaryOriginalSmallPhase

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2500

def X (t : ℕ) : ℕ := 481862644835563782845575*2^(759+54*t)
def c (t : ℕ) : ℕ := 238609227+2^30*(X t/9)

theorem shape (t : ℕ) : B t=K*2^(786+54*t)-101 := by
  unfold B D
  rw [prod,show 300+height t=786+54*t by unfold height;omega]

theorem linear (t : ℕ) : B t=402653184*X t-101 := by
  rw [shape,show 786+54*t=27+(759+54*t) by omega,pow_add]
  have h : K*(2^27*2^(759+54*t))=402653184*X t := by unfold K X;ring
  rw [h]

theorem x_mod (t : ℕ) : X t%81=65 := by
  induction t with
  | zero => unfold X;decide +kernel
  | succ t ih =>
    have step : X (t+1)=18014398509481984*X t := by
      unfold X
      rw [show 759+54*(t+1)=(759+54*t)+54 by omega,pow_add]
      ring
    omega

theorem x_pos (t : ℕ) : 0<X t := by unfold X;positivity

theorem contact1 (t : ℕ) : shortcutStep^[24] (B t)=shortcutStep^[27] (9*c t-1) := by
  have phase:=x_mod t
  have pos:=x_pos t
  have left : B t=402653083+2^24*(24*(X t-1)) := by rw [linear];omega
  have right : 9*c t-1=2147483042+2^27*(72*(X t/9)) := by unfold c;omega
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[24] 402653083=4251527 by decide +kernel,
    show shortcutSlope 24 402653083=177147 by decide +kernel,
    show shortcutStep^[27] 2147483042=8503055 by decide +kernel,
    show shortcutSlope 27 2147483042=531441 by decide +kernel]
  omega

theorem contact2 (t : ℕ) : shortcutStep^[26] (9*B t-1)=shortcutStep^[29] (c t) := by
  have phase:=x_mod t
  have pos:=x_pos t
  have left : 9*B t-1=3623877746+2^26*(54*(X t-1)) := by rw [linear];omega
  have right : c t=238609227+2^29*(2*(X t/9)) := by unfold c;omega
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[26] 3623877746=28697807 by decide +kernel,
    show shortcutSlope 26 3623877746=531441 by decide +kernel,
    show shortcutStep^[29] 238609227=57395621 by decide +kernel,
    show shortcutSlope 29 238609227=129140163 by decide +kernel]
  omega

theorem parent_money (t : ℕ) : W (B t)=81000*B t := by
  have addr:=TernaryEvenDonorWall.address t
  have row : B t%144=91 := by omega
  have low : ¬(2:ℕ)^23∣3*B t-1 := by
    intro bad
    have miss := Nat.mod_eq_zero_of_dvd ((by decide +kernel : 65536∣(2:ℕ)^23).trans bad)
    omega
  have price := ExactGateMeetWord314.price303 row low
  have plain : ¬(B t/144)%8=5 := by omega
  rw [price]
  simp only [plain,if_false]

theorem donor (t : ℕ) : 0<c t ∧ c t%9=1 ∧ W (c t)<W (B t) := by
  have phase:=x_mod t
  have pos:=x_pos t
  have row : c t%144=91 := by unfold c;omega
  have low : ¬(2:ℕ)^23∣3*c t-1 := by
    have addr : (3*c t-1)%1024=480 := by unfold c;omega
    intro bad
    have miss := Nat.mod_eq_zero_of_dvd ((by decide +kernel : 1024∣(2:ℕ)^23).trans bad)
    omega
  have price := ExactGateMeetWord314.price303 row low
  have cap : W (c t)≤122000*c t := by
    rw [price]
    split <;> omega
  have cash : 122000*c t<W (B t) := by
    rw [parent_money,linear]
    unfold c
    omega
  exact ⟨by unfold c;omega,by omega,cap.trans_lt cash⟩

/-- One cheaper original comparison pays the whole caller, for every `t`. -/
theorem pay_all {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (B t)) : Q P (B t) := by
  obtain ⟨pos,residue,fee⟩:=donor t
  have q : P (c t)↔P (9*c t-1) := below (c t) pos residue fee
  have e1 : P (B t)↔P (9*c t-1) := transfer inv (contact1 t)
  have e2 : P (9*B t-1)↔P (c t) := transfer inv (contact2 t)
  exact e1.trans (q.symm.trans e2.symm)

def covers (b : ℕ) : Bool :=
  let e:=((b+101)/K).log2
  decide (b+101=K*2^e ∧ 786≤e ∧ (e-786)%54=0)

theorem covers_parent (t : ℕ) : covers (B t)=true := by
  have large : 101≤K*2^(786+54*t) := by
    have bound := Nat.le_mul_of_pos_right K (Nat.two_pow_pos (786+54*t))
    exact (by decide +kernel : 101≤K).trans bound
  have h : B t+101=K*2^(786+54*t) := by rw [shape,Nat.sub_add_cancel large]
  have exp : ((B t+101)/K).log2=786+54*t := by
    rw [h,show K*2^(786+54*t)=2^(786+54*t)*K by ring,
      Nat.mul_div_cancel _ (by decide +kernel : 0<K),Nat.log2_two_pow]
  unfold covers
  rw [exp,decide_eq_true_eq]
  exact ⟨h,by omega,by omega⟩

theorem pay_guard {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (b : ℕ) (below : TriplingAgreementBelowWith W P b) (hit : covers b=true) : Q P b := by
  let e:=((b+101)/K).log2
  change decide (b+101=K*2^e ∧ 786≤e ∧ (e-786)%54=0)=true at hit
  obtain ⟨form,early,residue⟩:=of_decide_eq_true hit
  let t:=(e-786)/54
  have height : e=786+54*t := by unfold t;omega
  have origin : b=B t := by
    have s:=shape t
    rw [←height] at s
    omega
  rw [origin] at below ⊢
  exact pay_all inv t below

def root (x : ℕ) : Bool := TernaryReversal36Frontier.covers x ||
  (PureOriginalGuard.covered x || (TernaryEvenDonorBook.covers x ||
    (TernaryRow82Book.covers x ||
      (TernaryOriginalAllPhasesCriterion.coversAll x || covers x))))

def frontier := frontierOf root

/-- The positive mod-nine comparison criterion with both whole families removed. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  TernaryBothEvenFrontier.extend inv
    (fun x=>TernaryOriginalAllPhasesCriterion.coversAll x || covers x) (by
      intro b _ below hit
      rcases Bool.or_eq_true_iff.mp hit with old|fresh
      · exact TernaryOriginalAllPhasesCriterion.pay_guard inv b below old
      · exact pay_guard inv b below fresh)

theorem empty (t : ℕ) : frontier (B t)=∅ := by
  have hit : covers (B t)=true := covers_parent t
  simp [frontier,root,frontierOf,hit]

#print axioms contact1
#print axioms contact2
#print axioms donor
#print axioms pay_all
#print axioms criterion
#print axioms empty
end CollatzConjecture.TernarySixtyOneCrossedDonor
