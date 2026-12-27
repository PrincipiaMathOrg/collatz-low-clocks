import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

namespace CollatzConjecture.OneFamilySparseShortHeaders

open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (paperRequests)

/-- The full parent has a 49-clock lower-arm purchase. -/
def parentBuyer (k : ℕ) := 10+144*(23465689380600418669+3^41*k)
def lowerStart (k : ℕ) := 5794976034193407+9007199254740992*k

def buyer44 (t : ℕ) := 10+144*(752925616924016146729+3^44*t)
def upper44 (t : ℕ) := 440744204157661031+2^59*t
def buyer46 (t : ℕ) := 10+144*(7026280993797391408045+3^46*t)
def upper46 (t : ℕ) := 3656011289166936223+2^62*t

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

theorem parent_contact (k : ℕ) :
    shortcutStep^[49] (lowerStart k)=parentBuyer k ∧ 196609*lowerStart k<parentBuyer k := by
  constructor
  · have raw : parentBuyer k=3379059270806460288346+5252111478312593242032*k := by
      unfold parentBuyer
      omega
    rw [raw]
    exact lift_eq 49 0 _ _ _ _ k (by decide) (by decide) (by decide +kernel)
  · unfold parentBuyer lowerStart
    omega

theorem contacts44 (t : ℕ) :
    buyer44 t=parentBuyer (20+27*t) ∧
      shortcutStep^[58] (upper44 t)=shortcutStep^[3] (9*buyer44 t-1) ∧
      196609*upper44 t<buyer44 t := by
  constructor
  · unfold buyer44 parentBuyer
    omega
  constructor
  · have raw : 9*buyer44 t-1=975791599533524926160873+1276263089229960157813776*t := by
      unfold buyer44
      omega
    rw [raw]
    exact lift_eq 58 3 _ _ _ _ t (by decide) (by decide) (by decide +kernel)
  · unfold upper44 buyer44
    omega

theorem contacts46 (t : ℕ) :
    buyer46 t=parentBuyer (192+243*t) ∧
      shortcutStep^[61] (upper46 t)=shortcutStep^[3] (9*buyer46 t-1) ∧
      196609*upper46 t<buyer46 t := by
  constructor
  · unfold buyer46 parentBuyer
    omega
  constructor
  · have raw : 9*buyer46 t-1=9106060167961419264826409+11486367803069641420323984*t := by
      unfold buyer46
      omega
    rw [raw]
    exact lift_eq 61 3 _ _ _ _ t (by decide) (by decide) (by decide +kernel)
  · unfold upper46 buyer46
    omega

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv h (shortcutStep n))

private theorem funded
    (source : TriplingOneFamilySparseRequests.SourceRule paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds paperRequests 196609)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {c k z h : ℕ}
    (zpos : 0<z) (eqn : c=parentBuyer k)
    (upper : shortcutStep^[h] z=shortcutStep^[3] (9*c-1))
    (strict : 196609*z<c) (below : TriplingAgreementBelowWith V P c) :
    (P c ↔ P 1) ∧ (P (9*c-1) ↔ P 1) := by
  have cash : c≤V c := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  obtain ⟨lower,price⟩ := parent_contact k
  rw [←eqn] at lower price
  have lo := TriplingOneFamilySparseRequests.interval source bounds inv below
    (show 0<lowerStart k by unfold lowerStart; omega) (price.le.trans cash)
  have hi := TriplingOneFamilySparseRequests.interval source bounds inv below zpos (strict.le.trans cash)
  have a := labels inv 49 (lowerStart k)
  have b := labels inv h z
  rw [lower] at a
  rw [upper] at b
  exact ⟨a.symm.trans lo,(labels inv 3 (9*c-1)).trans (b.symm.trans hi)⟩

theorem purchase44 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer44 t)) :
    (P (buyer44 t) ↔ P 1) ∧ (P (9*buyer44 t-1) ↔ P 1) :=
  funded OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv (by unfold upper44; omega) (contacts44 t).1 (contacts44 t).2.1 (contacts44 t).2.2 below

theorem purchase46 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer46 t)) :
    (P (buyer46 t) ↔ P 1) ∧ (P (9*buyer46 t-1) ↔ P 1) :=
  funded OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv (by unfold upper46; omega) (contacts46 t).1 (contacts46 t).2.1 (contacts46 t).2.2 below

theorem residual_iff : StepOn Residual4 ↔ StepOn (fun c =>
    Residual4 c ∧ (∀ t, c≠buyer44 t) ∧ (∀ t, c≠buyer46 t)) := by
  constructor
  · intro all P inv c pos guard request below
    exact all P inv c pos guard request.1 below
  · intro outside P inv c pos guard request below
    by_cases h44 : ∃ t, c=buyer44 t
    · obtain ⟨t,rfl⟩ := h44
      obtain ⟨lo,hi⟩ := purchase44 inv t below
      exact lo.trans hi.symm
    by_cases h46 : ∃ t, c=buyer46 t
    · obtain ⟨t,rfl⟩ := h46
      obtain ⟨lo,hi⟩ := purchase46 inv t below
      exact lo.trans hi.symm
    exact outside P inv c pos guard
      ⟨request,fun t eqn => h44 ⟨t,eqn⟩,fun t eqn => h46 ⟨t,eqn⟩⟩ below

end CollatzConjecture.OneFamilySparseShortHeaders
