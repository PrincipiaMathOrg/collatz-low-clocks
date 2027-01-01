import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.NativeSecondShield
open Row314FootRank (b6561_258)
open Row314IndependentOwnOne (replace2187_1312)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 36000
set_option maxHeartbeats 2800000

def q (t : ℕ) := 92844854469588+320979616137216*t
def buyer (t : ℕ) := 82+576*q t
def owner (t : ℕ) := 36679448679346+126806761930752*t
def idx (t : ℕ) := 1213221+4194304*t

theorem shape (t : ℕ) :
    buyer t=45814581586+44079842304*idx t ∧
    owner t=31422898+30233088*idx t ∧ buyer t%576=82 ∧ owner t%4608=946 := by
  unfold buyer q owner idx
  omega

theorem shield (t : ℕ) : Shield (buyer t) := by
  obtain ⟨g,p,one,six⟩ := shape t
  have old : Row314RebookedFootprints.Shield (buyer t) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,b6561_258,.of6561_258,by decide +kernel,b6561_258[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change buyer t%44079842304=45814581586%44079842304
    rw [g]; simp
  have edge : Row314CarrySix.Edge (owner t) (buyer t) :=
    ⟨_,_,Row314CarrySix.Book.b6561_258,b6561_258[3]'(by decide +kernel),
       List.getElem_mem (by decide +kernel),idx t,p,g⟩
  have cheap : Row314TwoFamilyIndependentOne.SixDonor (owner t) :=
    ⟨six,replace2187_1312,Row314TwoFamilyIndependentOne.Used.breplace2187_1312,
      replace2187_1312[8]'(by decide +kernel),List.getElem_mem (by decide +kernel),631+2187*t,by change owner t=92769768370+57982058496*(631+2187*t); unfold owner;omega⟩
  exact .seed old (Or.inr ⟨owner t,Or.inl cheap,edge⟩)


def cofactor (t : ℕ):=36308472763+125524238436*t
theorem exact_depth (t : ℕ) : 940+6561*q t=2^24*cofactor t ∧ Odd (cofactor t) :=by
  unfold q cofactor
  exact ⟨by omega,⟨18154236381+62762119218*t,by omega⟩⟩
theorem physical (t : ℕ) : buyer t=53478636174482770+184884258895036416*t :=by unfold buyer q;omega
#print axioms exact_depth
#print axioms physical
#print axioms shield
end CollatzConjecture.NativeSecondShield
