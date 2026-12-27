import Collatz.Community.Ledger.WalletSelectiveStack
import Collatz.Community.Ledger.WalletReciprocalReplacement
namespace CollatzConjecture.WalletSelectiveReciprocal
open WalletFiveEqualRank (Q)
open WalletSelectiveStack
open private lift label from Collatz.Community.Ledger.WalletReciprocalReplacement
open private bottom_data target2 from Collatz.Community.Ledger.TriplingNineStackedThree

def mark (c : ℕ) : Bool := decide (c%35831808=3179512)
def b (t : ℕ) :=30146482+339738624*t
def d (t : ℕ) :=3179512+35831808*t
def g (t : ℕ) :=1674802+18874368*t
private theorem relay {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {c x i j m n : ℕ} (lo : shortcutStep^[i] c=shortcutStep^[j] x)
    (up : shortcutStep^[m] (9*c-1)=shortcutStep^[n] (9*x-1)) (paid : Q P x) : Q P c :=by
  have lh: P c ↔ P x := (label hp i c).trans (lo ▸ (label hp j x).symm)
  have uh: P (9*c-1) ↔ P (9*x-1) :=
    (label hp m (9*c-1)).trans (up ▸ (label hp n (9*x-1)).symm)
  exact lh.trans (paid.trans uh.symm)
theorem outer {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (d t)) : Q P (b t) :=by
  apply relay (i:=8) (j:=0) (m:=13) (n:=5) hp _ _ paid
  · unfold b d
    rw [lift 30146482 339738624 8 3179512 1327104 t (by decide) (by decide +kernel),lift 3179512 35831808 0 3179512 35831808 t (by decide) (by decide +kernel),show shortcutSlope 8 30146482=27 by decide +kernel,show shortcutSlope 0 3179512=1 by decide +kernel]
  · rw [show 9*b t-1=271318337+3057647616*t by unfold b;omega,show 9*d t-1=28615607+322486272*t by unfold d;omega]
    rw [lift 271318337 3057647616 13 24144419 373248 t (by decide) (by decide +kernel),lift 28615607 322486272 5 24144419 10077696 t (by decide) (by decide +kernel),show shortcutSlope 13 271318337=729 by decide +kernel,show shortcutSlope 5 28615607=27 by decide +kernel]
theorem inner {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (g t)) : Q P (d t) :=by
  apply relay (i:=12) (j:=19) (m:=14) (n:=21) hp _ _ paid
  · unfold d g
    rw [lift 3179512 35831808 12 5092976 8748 t (by decide) (by decide +kernel),lift 1674802 18874368 19 5092976 36 t (by decide) (by decide +kernel),show shortcutSlope 12 3179512=6561 by decide +kernel,show shortcutSlope 19 1674802=1594323 by decide +kernel]
  · rw [show 9*d t-1=28615607+322486272*t by unfold d;omega,show 9*g t-1=15073217+169869312*t by unfold g;omega]
    rw [lift 28615607 322486272 14 1273241 19683 t (by decide) (by decide +kernel),lift 15073217 169869312 21 1273241 81 t (by decide) (by decide +kernel),show shortcutSlope 14 28615607=729 by decide +kernel,show shortcutSlope 21 15073217=177147 by decide +kernel]

theorem program : Program mark :=by
  constructor
  · intro c hit
    have test : c%35831808=3179512 :=of_decide_eq_true hit
    exact Or.inl (by omega)
  · intro P hp c hit avail
    have test : c%35831808=3179512 :=of_decide_eq_true hit
    let t:=c/35831808
    have eq : c=d t :=by dsimp [d,t];omega
    rw [eq] at avail ⊢
    apply inner hp t
    apply avail (g t) (by unfold g;omega) (Or.inl (Or.inr (Or.inr (by unfold g;omega))))
    unfold g d;omega

theorem funded {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith (V mark) P (b t)) : Q P (b t) :=by
  apply outer hp t
  apply below (d t) (by unfold d;omega) (by unfold d;omega)
  have db : mark (d t)=true :=by simp [mark,d,Nat.add_mul_mod_self_left]
  change V mark (d t)<V mark (b t)
  rw [bottom_price mark (Or.inr (Or.inr (by unfold b;omega)) : TriplingNineStackedThree.Bottom (b t))]
  rw [V,ite_eq_left db]
  unfold d b
  omega

theorem prior (t : ℕ) : TriplingNineStackedThree.rank (b t) < TriplingNineStackedThree.rank (d t) :=by
  obtain ⟨fb,_,tb⟩:=bottom_data _ (Or.inr (Or.inr (by unfold b;omega)) : TriplingNineStackedThree.Bottom (b t))
  obtain ⟨fd,_,td⟩:=target2 _ (by unfold d;omega : (d t)%576=568)
  rw [TriplingNineStackedThree.rank,ite_eq_left fb,tb,TriplingNineStackedThree.rank,ite_eq_left fd,td]
  norm_num [TriplingNineStackedThree.weight,d,b] <;> omega

theorem criterion {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ x,0<x → x%9=1 → Q P x) ↔
    ∀ x,0<x → x%9=1 → TriplingNineStackedThree.Bottom x →
      (∀ t,x≠b t) → TriplingAgreementBelowWith (V mark) P x → Q P x :=by
  rw [WalletSelectiveStack.all_iff program hp]
  constructor
  · intro cb x xp xa bot _ below;exact cb x xp xa bot below
  · intro cb x xp xa bot below
    by_cases hx : ∃ t,x=b t
    · obtain ⟨t,rfl⟩:=hx
      exact funded hp t below
    · exact cb x xp xa bot (fun t h=>hx ⟨t,h⟩) below
#print axioms program
#print axioms funded
#print axioms prior
#print axioms criterion
end CollatzConjecture.WalletSelectiveReciprocal
