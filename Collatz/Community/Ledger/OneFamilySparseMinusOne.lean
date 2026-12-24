import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseMinusOne
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

structure Chart where
  depth : ℕ
  residue : ℕ
  lo : ℕ
  los : ℕ
  hi : ℕ
  his : ℕ
  h : ℕ
  k : ℕ
  deriving DecidableEq

def c41 : Chart := ⟨41,7577763651604575007,4736902250889215,22799473113563136,
  3742737580949503,18014398509481984,44,53⟩
def c44 : Chart := ⟨44,161413712024785642450,79723938862596095,486388759756013568,
  94487631244558335,576460752303423488,50,58⟩

def base (c : Chart) := 10+144*c.residue
def period (c : Chart) := 144*3^c.depth
def buyer (c : Chart) (t : ℕ) := base c+period c*t

theorem coords (c : Chart) (t : ℕ) : buyer c t=10+144*(c.residue+3^c.depth*t) := by
  unfold buyer base period
  ring
theorem trits :
    (3^41 ∣ 4096*c41.residue+281) ∧ c41.residue<3^41 ∧
    (3^44 ∣ 32768*c44.residue+2251) ∧ c44.residue<3^44 := by decide +kernel

private def coeff (a s h : ℕ) := (shortcutStep^[h] a,shortcutSlope h a*(s/2^h))
private def verified (c : Chart) : Prop :=
  (2^c.h ∣ c.los) ∧ (2^c.k ∣ c.his) ∧ (8 ∣ 9*period c) ∧
  coeff c.lo c.los c.h = coeff (base c) (period c) 0 ∧
  coeff c.hi c.his c.k = coeff (9*base c-1) (9*period c) 3 ∧
  0<c.lo ∧ 0<c.hi ∧ 196609*c.lo ≤ base c ∧ 196609*c.los ≤ period c ∧
  196609*c.hi ≤ base c ∧ 196609*c.his ≤ period c
private instance (c : Chart) : Decidable (verified c) := by unfold verified; infer_instance
private theorem either {c : Chart} (hc : c=c41 ∨ c=c44) : verified c := by
  rcases hc with rfl|rfl <;> decide +kernel

private theorem aff (a s h t : ℕ) (ds : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t)=(coeff a s h).1+(coeff a s h).2*t := by
  obtain ⟨r,rfl⟩ := ds
  unfold coeff
  rw [Nat.mul_assoc,shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

theorem clocks {c : Chart} (hc : c=c41 ∨ c=c44) (t : ℕ) :
    shortcutStep^[c.h] (c.lo+c.los*t)=buyer c t ∧
    shortcutStep^[c.k] (c.hi+c.his*t)=shortcutStep^[3] (9*buyer c t-1) := by
  obtain ⟨hl,hu,h8,el,eu,_⟩ := either hc
  have e : 9*buyer c t-1=9*base c-1+(9*period c)*t := by
    have pos : 0<base c := by unfold base; omega
    unfold buyer
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  constructor
  · change shortcutStep^[c.h] (c.lo+c.los*t)=shortcutStep^[0] (base c+period c*t)
    rw [aff _ _ _ _ hl,aff _ _ _ _ (by simp),el]
  · rw [e,aff _ _ _ _ hu,aff _ _ _ _ h8,eu]

private theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by rw [Function.iterate_succ_apply]; exact (inv n).trans (transport inv h _)

theorem paid_of_sources
    (source : TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds TriplingMersenneSupport.paperRequests 196609)
    {c : Chart} (hc : c=c41 ∨ c=c44)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer c t)) :
    (P (buyer c t) ↔ P 1) ∧ (P (9*buyer c t-1) ↔ P 1) := by
  obtain ⟨_,_,_,_,_,pl,pu,bl,sl,bu,su⟩ := either hc
  obtain ⟨el,eu⟩ := clocks hc t
  have fund : buyer c t ≤ V (buyer c t) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have cash {a s : ℕ} (hb : 196609*a ≤ base c) (hs : 196609*s ≤ period c) :
      196609*(a+s*t) ≤ V (buyer c t) := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact (Nat.add_le_add hb (Nat.mul_le_mul_right t hs)).trans fund
  have lo := (el ▸ (transport inv c.h (c.lo+c.los*t))).symm
  have hi := (transport inv 3 (9*buyer c t-1)).trans
    ((eu ▸ (transport inv c.k (c.hi+c.his*t))).symm)
  exact ⟨lo.trans (TriplingOneFamilySparseRequests.interval source bounds inv below (by omega)
    (cash bl sl)),hi.trans (TriplingOneFamilySparseRequests.interval source bounds inv below
    (by omega) (cash bu su))⟩

theorem paid {c : Chart} (hc : c=c41 ∨ c=c44)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer c t)) :
    (P (buyer c t) ↔ P 1) ∧ (P (9*buyer c t-1) ↔ P 1) :=
  paid_of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hc inv t below

def selected (b : ℕ) := ∃ (c : Chart) (t : ℕ), (c=c41 ∨ c=c44) ∧ b=buyer c t

theorem original_step : StepOn (fun b => Residual4 b ∧ selected b) := by
  intro P inv b hp sparse h below
  obtain ⟨c,t,hc,rfl⟩ := h.2
  obtain ⟨lo,hi⟩ := paid hc inv t below
  exact lo.trans hi.symm

theorem outside_iff : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬selected b) := by
  constructor
  · intro solve P inv b hp sparse h below
    exact solve P inv b hp sparse h.1 below
  · intro outside P inv b hp sparse h below
    by_cases mem : selected b
    · exact original_step P inv b hp sparse ⟨h,mem⟩ below
    · exact outside P inv b hp sparse ⟨h,mem⟩ below

end CollatzConjecture.OneFamilySparseMinusOne
