import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

namespace CollatzConjecture.OneFamilySparseCharacterConnector

open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)

def parameter (t : ℕ) := 45953323210709896926541410967759280111019169+78551672112789411833022577315290546060373041*t
def buyer (t : ℕ) := 6617278542342225157421963179357336335986760346+11311440784241675303955251133401838632693717904*t
def degree (t : ℕ) := 62741603957022579270371206441314003778244838835+107249216324661810289353492227810025554429325312*t
def donor (t : ℕ) := 3583219720851638799456946489513887924370+6125082604576892342340742933771827806208*t

private theorem affine (h a s t : ℕ) (dv : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*t := by
  obtain ⟨r,rfl⟩ := dv
  rw [Nat.mul_assoc,shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

private theorem lift_eq (h k a b s d t : ℕ) (hs : 2^h ∣ s) (hd : 2^k ∣ d)
    (eqn : (shortcutStep^[h] a, shortcutSlope h a*(s/2^h)) =
      (shortcutStep^[k] b, shortcutSlope k b*(d/2^k))) :
    shortcutStep^[h] (a+s*t) = shortcutStep^[k] (b+d*t) := by
  rw [affine _ _ _ _ hs,affine _ _ _ _ hd]
  exact congrArg (fun p : ℕ × ℕ => p.1+p.2*t) eqn

theorem buyer_formula (t : ℕ) : buyer t = 10 + 144*parameter t ∧
    parameter t = 45953323210709896926541410967759280111019169 + 3^92*t := by
  unfold buyer parameter
  constructor <;> omega

theorem contacts (t : ℕ) :
    shortcutStep^[117] (donor t) = degree t ∧
    shortcutStep^[117] (9*donor t-1) = 9*degree t-1 ∧
    shortcutStep^[8] (degree t) = buyer t ∧
    shortcutStep^[11] (9*degree t-1) = shortcutStep^[3] (9*buyer t-1) := by
  have hu : 9*donor t-1 = 32248977487664749195112518405624991319329+55125743441192031081066686403946450255872*t := by unfold donor; omega
  have hx : 9*degree t-1 = 564674435613203213433340857971826034004203549514+965242946921956292604181430050290229989863927808*t := by unfold degree; omega
  have hb : 9*buyer t-1 = 59555506881080026416797668614216027023880843113+101802967058175077735597260200616547694243461136*t := by unfold buyer; omega
  refine ⟨?_,?_,?_,?_⟩
  · exact lift_eq 117 0 _ _ _ _ t (by decide) (by decide) (by decide +kernel)
  · rw [hu,hx]
    exact lift_eq 117 0 _ _ _ _ t (by decide) (by decide) (by decide +kernel)
  · exact lift_eq 8 0 _ _ _ _ t (by decide) (by decide) (by decide +kernel)
  · rw [hx,hb]
    exact lift_eq 11 3 _ _ _ _ t (by decide) (by decide) (by decide +kernel)

theorem tariffs (t : ℕ) : 9*196609*donor t < buyer t ∧ donor t%9=1 := by
  unfold donor buyer
  constructor <;> omega

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv h (shortcutStep n))

theorem self_wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    TriplingOneFamilySparseRequests.Q P (donor t) ∧
    TriplingOneFamilySparseRequests.Q P (buyer t) := by
  obtain ⟨tar,ad⟩ := tariffs t
  have money : buyer t ≤ V (buyer t) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have paid : V (donor t) < V (buyer t) := by
    apply Nat.lt_of_lt_of_le _ money
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have pos : 0<donor t := by unfold donor; omega
  have gate := below _ pos ad paid
  obtain ⟨lo,hi,left,right⟩ := contacts t
  have lo0 := labels inv 117 (donor t)
  have hi0 := labels inv 117 (9*donor t-1)
  have lo1 := labels inv 8 (degree t)
  have hi1 := labels inv 11 (9*degree t-1)
  rw [lo] at lo0
  rw [hi] at hi0
  rw [left] at lo1
  rw [right] at hi1
  exact ⟨gate,(lo0.trans lo1).symm.trans (gate.trans
    ((hi0.trans hi1).trans (labels inv 3 (9*buyer t-1)).symm))⟩

theorem residual_iff :
    StepOn Residual4 ↔ StepOn (fun c => Residual4 c ∧ ∀ t, c ≠ buyer t) := by
  constructor
  · intro all P inv c pos guard request below
    exact all P inv c pos guard request.1 below
  · intro outside P inv c pos guard request below
    by_cases hit : ∃ t, c=buyer t
    · obtain ⟨t,rfl⟩ := hit
      exact (self_wallet inv t below).2
    · exact outside P inv c pos guard ⟨request,fun t eqn => hit ⟨t,eqn⟩⟩ below

end CollatzConjecture.OneFamilySparseCharacterConnector
