import Collatz.Community.Ledger.WalletSelectiveQuote
import Collatz.Community.Ledger.WalletReciprocalReplacement
namespace CollatzConjecture.WalletLiteralReciprocal
set_option maxRecDepth 12000
open WalletFiveEqualRank (Q)
open WalletSelectiveQuote
open private lift label from Collatz.Community.Ledger.WalletReciprocalReplacement
open private bottom_data target2 from Collatz.Community.Ledger.TriplingNineStackedThree

def b (t : ℕ) :=48466+3133535724441118820838408192*t
def a (t : ℕ) :=327160+21151366139977552040659255296*t
def g (t : ℕ) :=6139+397035922749689251724525568*t
def mark (n : ℕ) := decide (n%21151366139977552040659255296=327160)
def quote (n : ℕ) := n/8
theorem original_pair (t : ℕ) :
    b t=48466+165888*(2^74*t) ∧ a t=327160+1119744*(2^74*t) :=by
  constructor <;> simp only [b,a] <;> ring
theorem outer_lower (t : ℕ) : shortcutStep^[5] (b t)=shortcutStep^[3] (a t) :=by
  unfold b
  unfold a
  rw [lift 48466 3133535724441118820838408192 5 40895 97922991388784963151200256 t (by decide) (by decide +kernel),lift 327160 21151366139977552040659255296 3 40895 2643920767497194005082406912 t (by decide) (by decide +kernel),show shortcutSlope 5 48466=27 by decide +kernel,show shortcutSlope 3 327160=1 by decide +kernel]
theorem outer_upper (t : ℕ) : shortcutStep^[85] (9*b t-1)=shortcutStep^[83] (9*a t-1) :=by
  rw [show 9*b t-1=436193+28201821519970069387545673728*t by unfold b;omega,show 9*a t-1=2944439+190362295259797968365933297664*t by unfold a;omega]
  rw [lift 436193 28201821519970069387545673728 85 101 729 t (by decide) (by decide +kernel),lift 2944439 190362295259797968365933297664 83 101 19683 t (by decide) (by decide +kernel),show shortcutSlope 85 436193=8862938119652501095929 by decide +kernel,show shortcutSlope 83 2944439=328256967394537077627 by decide +kernel]
theorem inner_cross_lower (t : ℕ) : shortcutStep^[54] (a t)=shortcutStep^[34] (9*g t-1) :=by
  rw [show 9*g t-1=55250+3573323304747203265520730112*t by unfold g;omega]
  unfold a
  rw [lift 327160 21151366139977552040659255296 54 416 1174136684544 t (by decide) (by decide +kernel),lift 55250 3573323304747203265520730112 34 416 207994791256915968 t (by decide) (by decide +kernel),show shortcutSlope 54 327160=22876792454961 by decide +kernel,show shortcutSlope 34 55250=129140163 by decide +kernel]
theorem inner_cross_upper (t : ℕ) : shortcutStep^[43] (9*a t-1)=shortcutStep^[23] (g t) :=by
  rw [show 9*a t-1=2944439+190362295259797968365933297664*t by unfold a;omega]
  unfold g
  rw [lift 2944439 190362295259797968365933297664 43 3503 21641687369515008 t (by decide) (by decide +kernel),lift 6139 397035922749689251724525568 23 3503 47330370277129322496 t (by decide) (by decide +kernel),show shortcutSlope 43 2944439=10460353203 by decide +kernel,show shortcutSlope 23 6139=4782969 by decide +kernel]

private theorem across {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (p0 p1 q0 q1 i j k l : ℕ)
    (lo : shortcutStep^[i] p0=shortcutStep^[j] q0)
    (up : shortcutStep^[k] p1=shortcutStep^[l] q1)
    (h : P q0 ↔ P q1) : P p0 ↔ P p1 :=by
  have a:=label hp i p0
  have b:=label hp k p1
  rw [lo] at a
  rw [up] at b
  exact a.trans ((label hp j q0).symm.trans (h.trans ((label hp l q1).trans b.symm)))
theorem outer {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (a t) → Q P (b t) :=
  across hp (b t) (9*b t-1) (a t) (9*a t-1) 5 3 85 83 (outer_lower t) (outer_upper t)
theorem inner {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ) (h : Q P (g t)) : Q P (a t) :=
  across hp (a t) (9*a t-1) (9*g t-1) (g t) 54 34 43 23 (inner_cross_lower t) (inner_cross_upper t) h.symm
theorem program : Program mark quote :=by
  constructor
  · intro c hit
    have test : c%21151366139977552040659255296=327160 :=of_decide_eq_true hit
    intro bot;rcases bot with e|e|e <;> omega
  · intro P hp c hit avail
    have test : c%21151366139977552040659255296=327160 :=of_decide_eq_true hit
    let t:=c/21151366139977552040659255296
    have eq : c=a t :=by dsimp [a,t];omega
    rw [eq] at avail ⊢
    apply inner hp t
    apply avail (g t) (by unfold g;omega)
    left
    exact ⟨Or.inr (Or.inl (by unfold g;omega)),by unfold g quote a;omega⟩

theorem prices (t : ℕ) :
    W mark quote (g t)<W mark quote (a t) ∧ W mark quote (a t)<W mark quote (b t) :=by
  have aprice : W mark quote (a t)=(a t)/8 :=by
    have hit : mark (a t)=true :=by simp [mark,a,Nat.add_mul_mod_self_left]
    rw [W,ite_eq_left hit];rfl
  rw [aprice,bottom_price program (Or.inr (Or.inl (by unfold g;omega)) : TriplingNineStackedThree.Bottom (g t)),
    bottom_price program (Or.inr (Or.inr (by unfold b;omega)) : TriplingNineStackedThree.Bottom (b t))]
  unfold g a b
  omega

theorem prior (t : ℕ) : TriplingNineStackedThree.rank (b t)<TriplingNineStackedThree.rank (a t) :=by
  obtain ⟨fb,_,tb⟩:=bottom_data _ (Or.inr (Or.inr (by unfold b;omega)) : TriplingNineStackedThree.Bottom (b t))
  obtain ⟨fd,_,td⟩:=target2 _ (by unfold a;omega : (a t)%576=568)
  rw [TriplingNineStackedThree.rank,ite_eq_left fb,tb,TriplingNineStackedThree.rank,ite_eq_left fd,td]
  norm_num [TriplingNineStackedThree.weight,a,b] <;> omega

theorem bought {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith (W mark quote) P (b t)) : Q P (b t) :=
  outer hp t (below (a t) (by unfold a;omega) (by unfold a;omega) (prices t).2)

theorem criterion {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ x,0<x → x%9=1 → Q P x) ↔
    ∀ x,0<x → x%9=1 → TriplingNineStackedThree.Bottom x →
      (∀ t,x≠b t) → TriplingAgreementBelowWith (W mark quote) P x → Q P x :=by
  rw [WalletSelectiveQuote.all_iff program hp]
  constructor
  · intro cb x px ax bot _ below;exact cb x px ax bot below
  · intro cb x px ax bot below
    by_cases hx : ∃ t,x=b t
    · obtain ⟨t,rfl⟩:=hx
      exact bought hp t below
    · exact cb x px ax bot (fun t h=>hx ⟨t,h⟩) below
#print axioms prices
#print axioms program
#print axioms bought
#print axioms prior
#print axioms criterion
end CollatzConjecture.WalletLiteralReciprocal
