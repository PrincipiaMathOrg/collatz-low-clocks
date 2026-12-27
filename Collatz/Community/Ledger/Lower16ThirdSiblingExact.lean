import Collatz.Community.Ledger.Lower16ThirdSibling
namespace CollatzConjecture.Lower16ThirdSiblingExact
open Row314FootRank (b243_203)
open Row314IndependentOwnOne (replace2187_2122)
open Row314TwoFamilyIndependentFootprints (Shield)
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
def G (z : ℕ):=2193284489633362+5066549580791808*z
def z (t : ℕ):=76024744+129140163*t
def owner (t : ℕ):=52184881984289523634+88644351465533472768*t
def idx (t : ℕ):=46604297039580+79164837199872*t

theorem shield (t : ℕ) : Shield (G (z t)) :=by
  have g : G (z t)=15176431954+8264970432*idx t :=by unfold G z idx;ring
  have p : owner t=2056114+1119744*idx t :=by unfold owner idx;ring
  have one : G (z t)%576=82 :=by unfold G z;omega
  have six : owner t%4608=946 :=by unfold owner;omega
  have old : Row314RebookedFootprints.Shield (G (z t)) :=by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,b243_203,.of243_203,by decide +kernel,b243_203[4]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change G (z t)%8264970432=15176431954%8264970432
    rw [g];simp
  have edge : Row314CarrySix.Edge (owner t) (G (z t)) :=
    ⟨_,_,Row314CarrySix.Book.b243_203,b243_203[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),idx t,p,g⟩
  have cheap : Row314TwoFamilyIndependentOne.SixDonor (owner t) :=
    ⟨six,replace2187_2122,Row314TwoFamilyIndependentOne.Used.breplace2187_2122,
      replace2187_2122[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),40455118956+68719476736*t,
      by change owner t=2541635506+1289945088*(40455118956+68719476736*t);unfold owner;ring⟩
  exact .seed old (Or.inr ⟨owner t,Or.inl cheap,edge⟩)

theorem iff_phase (t : ℕ) : Shield (G t) ↔ t%129140163=76024744 :=by
  refine ⟨Lower16ThirdSibling.phase,?_⟩
  intro hit
  have eq : z (t/129140163)=t :=by unfold z;omega
  exact eq ▸ shield (t/129140163)
#print axioms iff_phase
end CollatzConjecture.Lower16ThirdSiblingExact
