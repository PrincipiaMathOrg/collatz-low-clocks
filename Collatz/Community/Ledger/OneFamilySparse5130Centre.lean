import Collatz.Community.Ledger.OneFamilySparse5130Reduced
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
namespace CollatzConjecture.OneFamilySparse5130
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

def centreIndex (u : ℕ) := 39685694595128903097 + 73786976294838206464*u

private theorem solve_base {t a b : ℕ}
    (eqn : t + 73786976294838206464 * a = 39685694595128903097 + 73786976294838206464 * b) :
    t = 39685694595128903097 + 73786976294838206464*(b-a) := by
  have le : a ≤ b := by omega
  have money := Nat.mul_le_mul_left 73786976294838206464 le
  rw [Nat.mul_sub]
  omega

theorem centre_iff (t : ℕ) : 2^66 ∣ x t-1 ↔ ∃ u, t = centreIndex u := by
  unfold x centreIndex
  constructor
  · rintro ⟨j,hj⟩
    have raw : 1038807+531441*t = 73786976294838206464*j := by omega
    have scaled := congrArg (fun z : ℕ => 9070627146459870481*z) raw
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc] at scaled
    refine ⟨_, solve_base (a := 65330*t+127701) (b := 9070627146459870481*j) ?_⟩
    clear hj raw
    omega
  · rintro ⟨u,rfl⟩
    exact ⟨285831+531441*u, by omega⟩

theorem centre_paid {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (below : TriplingAgreementBelowWith V P (B (centreIndex u))) : Q P (B (centreIndex u)) := by
  apply (original_iff inv _ below).mpr
  let t := centreIndex u
  let lo := 1588951840799131694614+2954312706550833698643*u
  let hi := 14300566567192185251518+26588814358957503287787*u
  have pos : 0 < lo := by dsimp [lo]; omega
  have pos' : 0 < hi := by dsimp [hi]; omega
  have fund : B t ≤ V (B t) := by unfold V rank; split <;> omega
  have lowcost : 196609*lo ≤ B t := by dsimp [lo,t,centreIndex,B]; omega
  have highcost : 196609*hi ≤ B t := by dsimp [hi,t,centreIndex,B]; omega
  have lowP := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (lowcost.trans fund)
  have highP := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos' (highcost.trans fund)
  have lx : x t = 21090605221329899391811585+39213424469105111281434624*u := by
    dsimp [t,x,centreIndex]; omega
  have ux : 9*x t-8 = 189815446991969094526304257+352920820221946001532911616*u := by
    rw [lx]; omega
  have lowpath : shortcutStep^[66] (x t) = lo := by
    rw [lx]
    exact row _ _ 66 _ _ u (by decide +kernel) (by decide +kernel)
  have highpath : shortcutStep^[66] (9*x t-8) = hi := by
    rw [ux]
    exact row _ _ 66 _ _ u (by decide +kernel) (by decide +kernel)
  exact (move inv (h := 66) (j := 0) highpath).trans
    (highP.trans (lowP.symm.trans (move inv (h := 66) (j := 0) lowpath).symm))

end CollatzConjecture.OneFamilySparse5130
#print axioms CollatzConjecture.OneFamilySparse5130.centre_paid
