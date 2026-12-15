import Collatz.Community.Ledger.WalletScaledReceipts
import Collatz.Community.Ledger.WalletFifteenGap
import Collatz.Community.Ledger.WalletDeadlinePairs
namespace CollatzConjecture.WalletUniformScale
open WalletSelectiveQuote (W Program)
open WalletFiveEqualRank (Q)
open WalletFifteenGap (check)
open WalletScaledReceipts (book Test Caller)
open WalletDeadlinePairs (Diverges Before)
open PairedWalk (Sparse)
open private lift label from Collatz.Community.Ledger.WalletReciprocalReplacement
open private bottom_left bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

def quote (c : ℕ) := c/128
def mark (J : ℕ→ℕ) (c : ℕ) := (decide (c%576=64) && check (J (c/64)) c (9*c-1)) ||
  book.any (fun r=> Test r c)
def accepts (J : ℕ→ℕ) (b : ℕ) := mark J (64*b) && check (J b) (9*b-1) (6561*b-1)
def ticket (b : ℕ) := book.any (fun r=>Caller r b)

theorem program (J : ℕ→ℕ) : Program (mark J) quote :=by
  constructor
  · intro c hit
    have mod8 : c%8=0 :=by
      rcases Bool.or_eq_true_iff.mp hit with pure|entry
      · have h : c%576=64 :=of_decide_eq_true (Bool.and_eq_true_iff.mp pure).1
        omega
      · obtain ⟨r,mem,ok⟩:=List.any_eq_true.mp entry
        obtain ⟨t,rfl⟩:=WalletScaledReceipts.hit (WalletScaledReceipts.valid mem) ok
        unfold WalletScaledReceipts.A
        omega
    rintro (h|h|h) <;> omega
  · intro P hp c hit funds
    rcases Bool.or_eq_true_iff.mp hit with pure|entry
    · exact WalletFifteenGap.sound hp (Bool.and_eq_true_iff.mp pure).2
    · obtain ⟨r,mem,ok⟩:=List.any_eq_true.mp entry
      have vr:=WalletScaledReceipts.valid mem
      obtain ⟨t,rfl⟩:=WalletScaledReceipts.hit vr ok
      obtain ⟨pos,bot,lt,_⟩:=vr.prices t
      apply vr.inner hp t
      exact funds _ pos (Or.inl ⟨bot,by unfold quote;omega⟩)

theorem lower (b : ℕ) : shortcutStep^[6] (64*b)=b :=by
  simpa using WalletWholeWindow.halves 6 b
theorem upper (b : ℕ) (pos : 0<b) : shortcutStep^[6] (9*(64*b)-1)=6561*b-1 :=by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show 9*(64*(t+1))-1=575+576*t by omega,
    lift 575 576 6 6560 9 t (by decide) (by decide +kernel),
    show shortcutSlope 6 575=729 by decide +kernel]
  omega

theorem original_charge (b : ℕ) (unit : b%9=1) :
    TriplingNineStackedThree.rank (64*b)=TriplingNineStackedThree.weight 5*(152*(64*b)) :=by
  open TriplingNineStackedThree in
    have addr : (64*b)%576=64 :=by omega
    have not_free : ¬Free (64*b) :=by
      intro f
      have zero : tier (64*b)=0 :=by unfold tier;split_ifs <;> omega
      rcases bottom_left _ f (by omega) zero with h|h|h <;> omega
    exact if_neg not_free

theorem cost (J : ℕ→ℕ) {b : ℕ} (pos : 0<b) (bot : TriplingNineStackedThree.Bottom b)
    (ok : mark J (64*b)=true) : W (mark J) quote (64*b)<W (mark J) quote b :=by
  rw [WalletSelectiveQuote.bottom_price (program J) bot,W,ite_eq_left ok]
  unfold quote;omega

theorem funded (J : ℕ→ℕ) {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (pos : 0<b) (unit : b%9=1) (bot : TriplingNineStackedThree.Bottom b)
    (ok : accepts J b=true) (below : TriplingAgreementBelowWith (W (mark J) quote) P b) : Q P b :=by
  obtain ⟨hit,pass⟩:=Bool.and_eq_true_iff.mp ok
  have paid:=below (64*b) (by omega) (by omega) (cost J pos bot hit)
  have l:=label hp 6 (64*b)
  have r:=label hp 6 (9*(64*b)-1)
  rw [lower] at l
  rw [upper _ pos] at r
  exact l.symm.trans (paid.trans (r.trans (WalletFifteenGap.sound hp pass).symm))

theorem from_ticket (J : ℕ→ℕ) {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (pos : 0<b) (unit : b%9=1) (ok : ticket b=true)
    (below : TriplingAgreementBelowWith (W (mark J) quote) P b) : Q P b :=by
  obtain ⟨r,h,ok⟩:=List.any_eq_true.mp ok
  have vr:=WalletScaledReceipts.valid h
  obtain ⟨t,rfl⟩:=WalletScaledReceipts.owner vr ok
  apply vr.outer hp t
  have hit : mark J (WalletScaledReceipts.A r t)=true :=
    Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r,h,WalletScaledReceipts.paid vr t⟩))
  apply below _ (by unfold WalletScaledReceipts.A;omega) (by unfold WalletScaledReceipts.A;omega)
  exact cost J pos (vr.bought t) hit

theorem criterion (J : ℕ→ℕ) {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ b,0<b → b%9=1 → Q P b) ↔
    ∀ b,0<b → b%9=1 → TriplingNineStackedThree.Bottom b →
      accepts J b=false → ticket b=false →
      TriplingAgreementBelowWith (W (mark J) quote) P b → Q P b :=by
  rw [WalletSelectiveQuote.all_iff (program J) hp]
  constructor
  · intro cb b p u h _ _ below;exact cb b p u h below
  · intro cb b p u h below
    cases e : accepts J b
    · cases f : ticket b
      · exact cb b p u h e f below
      · exact from_ticket J hp p u f below
    · exact funded J hp p u h e below

theorem exceptional (J : ℕ→ℕ) (late : Diverges J) (a s : ℕ) (ap : 0<a) (sp : 0<s)
    (typed : ∀ t,(a+s*t)%9=1) : Sparse (fun t=>accepts J (a+s*t)=false) :=by
  let K:=fun t=>J (a+s*t)
  have later : Diverges K :=by
    intro k;obtain ⟨M,h⟩:=late k
    exact ⟨M,fun t tb=>h _ (by have:=Nat.le_mul_of_pos_left t sp;omega)⟩
  have tiny : WalletDeadlinePairs.Sublinear (fun _=>0) :=by intro A;exact ⟨1,by intros;simp_all <;> omega⟩
  have first:=WalletDeadlinePairs.affine K _ later tiny (64*a) (576*a-1) 2 (64*s) (by positivity)
  have second:=WalletDeadlinePairs.affine K _ later tiny (9*a-1) (6561*a-1) 6 (9*s) (by positivity)
  apply (first.union second).subset
  intro t miss
  by_contra h
  push_neg at h
  obtain ⟨⟨i,ib,eq0,_⟩,⟨j,jb,eq1,_⟩⟩:=h
  let b:=a+s*t
  have ev0 : 64*b=64*a+64*s*t :=by dsimp [b];ring
  have ev1 : 9*(64*b)-1=576*a-1+3^2*(64*s)*t :=by
    rw [show 9*(64*b)=576*a+3^2*(64*s)*t by dsimp [b];ring]
    have p : 0<576*a :=by positivity
    omega
  have ev2 : 9*b-1=9*a-1+9*s*t :=by
    rw [show 9*b=9*a+9*s*t by dsimp [b];ring]
    have p : 0<9*a :=by positivity
    omega
  have ev3 : 6561*b-1=6561*a-1+3^6*(9*s)*t :=by
    rw [show 6561*b=6561*a+3^6*(9*s)*t by dsimp [b];ring]
    have p : 0<6561*a :=by positivity
    omega
  have hits : mark J (64*b)=true :=by
    apply Bool.or_eq_true_iff.mpr;left
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true;have u : b%9=1 :=typed t;omega
    · rw [Nat.mul_div_cancel_left _ (by decide)]
      exact WalletFifteenGap.later ib (by rw [ev1,ev0];exact eq0)
  have all : accepts J b=true :=by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨hits,WalletFifteenGap.later jb (by rw [ev2,ev3];exact eq1)⟩
  exact Bool.noConfusion (all.symm.trans miss)
#print axioms original_charge
#print axioms criterion
#print axioms exceptional
end CollatzConjecture.WalletUniformScale
