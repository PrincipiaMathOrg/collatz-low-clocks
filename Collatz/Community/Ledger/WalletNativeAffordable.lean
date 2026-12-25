import Collatz.Community.Ledger.WalletLiteralReciprocal
import Collatz.Community.Ledger.WalletReciprocalOpposite
import Collatz.Community.Ledger.WalletFifteenGap
import Collatz.Community.Ledger.WalletDeadlinePairs
namespace CollatzConjecture.WalletNativeAffordable
open WalletFiveEqualRank (Q)
open WalletFifteenGap (A B check)
open WalletSelectiveQuote (W Program)
open WalletDeadlinePairs (Diverges Before)
open PairedWalk (Sparse)
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

def a (u : ℕ) := A u
def b (u : ℕ) := B u
def quote (c : ℕ) := c/8
def cheap (J : ℕ→ℕ) (c : ℕ) :=
  (decide (c%1944=568) && check (J (c/1944)) c (9*c-1)) || WalletLiteralReciprocal.mark c
def accepts (J : ℕ→ℕ) (u : ℕ) := cheap J (a u) && check (J u) (a u-15) (9*a u-1)

theorem program (J : ℕ→ℕ) : Program (cheap J) quote :=by
  constructor
  · intro c hit
    rcases Bool.or_eq_true_iff.mp hit with p|p
    · have res : c%1944=568 :=of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
      intro bot;rcases bot with e|e|e <;> omega
    · exact WalletLiteralReciprocal.program.outside c p
  · intro P hp c hit available
    rcases Bool.or_eq_true_iff.mp hit with p|p
    · exact WalletFifteenGap.sound hp (Bool.and_eq_true_iff.mp p).2
    · apply WalletLiteralReciprocal.program.pay hp c p
      intro d pd gate
      apply available d pd
      rcases gate with g|⟨marked,lt⟩
      · exact Or.inl g
      · exact Or.inr ⟨Bool.or_eq_true_iff.mpr (Or.inr marked),lt⟩

theorem funded (J : ℕ→ℕ) {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (u : ℕ) (ok : accepts J u=true)
    (below : TriplingAgreementBelowWith (W (cheap J) quote) P (b u)) : Q P (b u) :=by
  obtain ⟨marked,meet⟩:=Bool.and_eq_true_iff.mp ok
  apply (WalletFifteenGap.agreement hp u).mpr
  have pa : Q P (a u) :=by
    apply below (a u) (by unfold a A;omega) (by unfold a A;omega)
    rw [WalletSelectiveQuote.bottom_price (program J)
      (Or.inr (Or.inr (by unfold b B;omega)) : TriplingNineStackedThree.Bottom (b u))]
    rw [W,ite_eq_left marked]
    exact WalletFifteenGap.affordable u
  exact pa.trans (WalletFifteenGap.sound hp meet).symm

theorem literal (J : ℕ→ℕ) {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith (W (cheap J) quote) P (WalletLiteralReciprocal.b t)) :
    Q P (WalletLiteralReciprocal.b t) :=by
  open WalletLiteralReciprocal in
    apply outer hp t
    apply below (WalletLiteralReciprocal.a t) (by unfold WalletLiteralReciprocal.a;omega)
      (by unfold WalletLiteralReciprocal.a;omega)
    have marked : cheap J (WalletLiteralReciprocal.a t)=true :=by
      apply Bool.or_eq_true_iff.mpr;right
      simp [WalletLiteralReciprocal.mark,WalletLiteralReciprocal.a,Nat.add_mul_mod_self_left]
    rw [WalletSelectiveQuote.bottom_price (program J)
      (Or.inr (Or.inr (by unfold WalletLiteralReciprocal.b;omega)) :
        TriplingNineStackedThree.Bottom (WalletLiteralReciprocal.b t)),W,ite_eq_left marked]
    unfold quote WalletLiteralReciprocal.a WalletLiteralReciprocal.b
    omega

theorem old_price (h : ℕ) :
    TriplingNineStackedThree.rank (b h)<TriplingNineStackedThree.rank (a h) :=by
  open TriplingNineStackedThree in
    have bot : Bottom (b h) :=Or.inr (Or.inr (by unfold b B;omega))
    obtain ⟨fb,_,tb⟩:=bottom_data _ bot
    rw [rank,ite_eq_left fb,tb]
    have pos (z : ℕ) : 0<weight z :=by unfold weight;split <;> decide
    have gap : b h<a h :=WalletFifteenGap.price_barrier h
    by_cases fc : Free (a h)
    · rw [rank,ite_eq_left fc]
      exact (show weight 0*b h<a h by simpa [weight] using gap).trans_le (Nat.le_mul_of_pos_left _ (pos _))
    · rw [rank,ite_eq_right fc]
      norm_num [weight]
      omega
theorem direct (J : ℕ→ℕ) (h : ℕ) (hit : cheap J (a h)=true) :
    W (cheap J) quote (a h)<W (cheap J) quote (b h) :=by
  rw [WalletSelectiveQuote.bottom_price (program J)
    (Or.inr (Or.inr (by unfold b B;omega)) : TriplingNineStackedThree.Bottom (b h)),W,ite_eq_left hit]
  exact WalletFifteenGap.affordable h

theorem exceptional (J : ℕ→ℕ) (late : Diverges J) : Sparse (fun u=>accepts J u=false) :=by
  have tiny : WalletDeadlinePairs.Sublinear (fun _=>0) :=by intro A;exact ⟨1,by intros;simp_all <;> omega⟩
  have d:=WalletDeadlinePairs.affine J _ late tiny 568 5111 2 1944 (by decide)
  have e:=WalletDeadlinePairs.affine J _ late tiny 553 5111 2 1944 (by decide)
  apply (d.union e).subset
  intro u bad
  by_contra h
  push_neg at h
  obtain ⟨⟨j,jl,eq,_⟩,⟨k,kl,ek,_⟩⟩:=h
  have ag : a u=568+1944*u :=by unfold a A;ring
  have up : 9*a u-1=5111+3^2*1944*u :=by rw [ag];omega
  have low : a u-15=553+1944*u :=by rw [ag];omega
  have addr : a u/1944=u :=by rw [ag];omega
  have first : cheap J (a u)=true :=by
    apply Bool.or_eq_true_iff.mpr;left
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true;rw [ag];omega
    · rw [addr,up,ag];exact WalletFifteenGap.later jl eq
  have final : accepts J u=true :=by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨first,WalletFifteenGap.later kl (by rw [up,low];exact ek)⟩
  simp_all
theorem seed (J : ℕ→ℕ) : cheap J 327160=true ∧ check (J 168) 327160 (9*327160-1)=false :=by
  constructor
  · apply Bool.or_eq_true_iff.mpr;right;decide +kernel
  · apply decide_eq_false;exact WalletReciprocalOpposite.donor (J 168)
theorem criterion (J : ℕ→ℕ) {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ x,0<x → x%9=1 → Q P x) ↔
    ∀ x,0<x → x%9=1 → TriplingNineStackedThree.Bottom x →
      (∀ u,accepts J u=true → x≠b u) → (∀ t,x≠WalletLiteralReciprocal.b t) →
      TriplingAgreementBelowWith (W (cheap J) quote) P x → Q P x :=by
  rw [WalletSelectiveQuote.all_iff (program J) hp]
  constructor
  · intro cb x px ax hb _ _ below;exact cb x px ax hb below
  · intro cb x px ax hb below
    by_cases ha : ∃ u,accepts J u=true ∧ x=b u
    · obtain ⟨u,hit,rfl⟩:=ha;exact funded J hp u hit below
    by_cases hl : ∃ t,x=WalletLiteralReciprocal.b t
    · obtain ⟨t,rfl⟩:=hl;exact literal J hp t below
    exact cb x px ax hb (fun u p eq=>ha ⟨u,p,eq⟩) (fun t eq=>hl ⟨t,eq⟩) below
#print axioms old_price
#print axioms direct
#print axioms criterion
#print axioms seed
#print axioms program
#print axioms funded
#print axioms literal
#print axioms exceptional
end CollatzConjecture.WalletNativeAffordable
