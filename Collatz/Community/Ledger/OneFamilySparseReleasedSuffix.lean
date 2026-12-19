import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

namespace CollatzConjecture.OneFamilySparseReleasedSuffix

open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)

def parameter (t : ℕ) := 59938685757771205072 + 3^42*t
def buyer (t : ℕ) := 10 + 144*parameter t
def lowerStart (t : ℕ) := 29604350577868799 + 54043195528445952*t
def upperStart (t : ℕ) := 39472467437158399 + 72057594037927936*t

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

theorem contacts (t : ℕ) :
    shortcutStep^[50] (lowerStart t) = buyer t ∧
    shortcutStep^[55] (upperStart t) = shortcutStep^[3] (9*buyer t-1) := by
  have c : buyer t = 8631170749119053530378 + 15756334434937779726096*t := by
    unfold buyer parameter
    omega
  have uc : 9*buyer t-1 = 77680536742071481773401 + 141807009914440017534864*t := by
    omega
  constructor
  · rw [c]
    exact lift_eq 50 0 _ _ _ _ t (by decide) (by decide) (by decide +kernel)
  · rw [uc]
    exact lift_eq 55 3 _ _ _ _ t (by decide) (by decide) (by decide +kernel)

theorem tariffs (t : ℕ) :
    196609*lowerStart t < buyer t ∧ 196609*upperStart t < buyer t := by
  unfold buyer parameter lowerStart upperStart
  constructor <;> omega

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv h (shortcutStep n))

theorem of_sources
    (source : TriplingOneFamilySparseRequests.SourceRule paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds paperRequests 196609)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t b : ℕ)
    (below : TriplingAgreementBelowWith V P b) (fund : buyer t ≤ V b) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  obtain ⟨l,u⟩ := tariffs t
  have left := TriplingOneFamilySparseRequests.interval source bounds inv below
    (show 0<lowerStart t by unfold lowerStart; omega) (l.le.trans fund)
  have right := TriplingOneFamilySparseRequests.interval source bounds inv below
    (show 0<upperStart t by unfold upperStart; omega) (u.le.trans fund)
  obtain ⟨lo,hi⟩ := contacts t
  have lower := labels inv 50 (lowerStart t)
  have upper := labels inv 55 (upperStart t)
  rw [lo] at lower
  rw [hi] at upper
  exact ⟨lower.symm.trans left,
    (labels inv 3 (9*buyer t-1)).trans (upper.symm.trans right)⟩

theorem self_wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  apply of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv t _ below
  unfold V TriplingOneFamilySparseRequests.rank
  split <;> omega

theorem residual_iff :
    StepOn Residual4 ↔ StepOn (fun c => Residual4 c ∧ ∀ t, c ≠ buyer t) := by
  constructor
  · intro all P inv c pos guard request below
    exact all P inv c pos guard request.1 below
  · intro outside P inv c pos guard request below
    by_cases hit : ∃ t, c=buyer t
    · obtain ⟨t,rfl⟩ := hit
      obtain ⟨lo,hi⟩ := self_wallet inv t below
      exact lo.trans hi.symm
    · exact outside P inv c pos guard ⟨request,fun t eqn => hit ⟨t,eqn⟩⟩ below

end CollatzConjecture.OneFamilySparseReleasedSuffix
