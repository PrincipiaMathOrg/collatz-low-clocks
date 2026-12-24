import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.OriginalH1BoundaryWitness
open Row314FootRank (b2187_674)
open Row314IndependentOwnOne (replace729_335)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 36000
set_option maxHeartbeats 2800000

def q (t : ℕ) := 118191152267129+120367356051456*t
def buyer (t : ℕ) := 82+576*q t
def owner (t : ℕ) := 41504711907250+42268920643584*t
def idx (t : ℕ) := 4118471+4194304*t

theorem shape (t : ℕ) :
    buyer t=21625767442+16529940864*idx t ∧
    owner t=13184434+10077696*idx t ∧ buyer t%576=82 ∧ owner t%4608=946 := by
  unfold buyer q owner idx
  omega

theorem shield (t : ℕ) : Shield (buyer t) := by
  obtain ⟨g,p,one,six⟩ := shape t
  have old : Row314RebookedFootprints.Shield (buyer t) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,b2187_674,.of2187_674,by decide +kernel,b2187_674[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change buyer t%16529940864=21625767442%16529940864
    rw [g]; simp
  have edge : Row314CarrySix.Edge (owner t) (buyer t) :=
    ⟨_,_,Row314CarrySix.Book.b2187_674,b2187_674[6]'(by decide +kernel),
       List.getElem_mem (by decide +kernel),idx t,p,g⟩
  have cheap : Row314TwoFamilyIndependentOne.SixDonor (owner t) :=
    ⟨six,replace729_335,Row314TwoFamilyIndependentOne.Used.breplace729_335,
      replace729_335[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),2146+2187*t,by change owner t=28212729778+19327352832*(2146+2187*t); unfold owner;omega⟩
  exact .seed old (Or.inr ⟨owner t,Or.inl cheap,edge⟩)


def cofactor (t : ℕ):=54779911043+55788550416*t
theorem exact_depth (t : ℕ) : 37+243*q t=2^19*cofactor t ∧ Odd (cofactor t) :=by
  unfold q cofactor
  exact ⟨by omega,⟨27389955521+27894275208*t,by omega⟩⟩
theorem physical (t : ℕ) : buyer t=68078103705866386+69331597085638656*t :=by unfold buyer q;omega
#print axioms exact_depth
#print axioms physical
#print axioms shield
end CollatzConjecture.OriginalH1BoundaryWitness
