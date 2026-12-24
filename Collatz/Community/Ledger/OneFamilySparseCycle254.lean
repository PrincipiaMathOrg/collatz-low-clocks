import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseCycle254
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

def residue : ℕ := 13737190538464037040545671746819013868410896090914487025374793169450450645351538794842378608626880085936412151807173411556
def base : ℕ := 1978155437538821333838576731541937997051169037091686131653970216400864892930621586457302519642270732374843349860232971264074
def period : ℕ := 2224135238034315724239036588634580849827501612936466207865677190880577162076262975056028306465753752348986648648782390968336
def l0 : ℕ := 9471048915510445634047321116847407691476627418771714860564404875321674280016860706391172658880234953373960576033619963
def ls : ℕ := 10648755519607681942645574332859451524646792727776267929967554863935651345305808798621532585993258953889580708052074496
def u0 : ℕ := 8971344285841567985645783942801449068244093135144101388208477054479197775847771141086385747909109229966159110542983163
def us : ℕ := 10086913586276986678343434265636765134100413253239154346994763111486904773503285916522052161250538404046496765518544896

def buyer (t : ℕ) := base + period*t

theorem trit : 4096*residue % (3^254) + 291 = 3^254 ∧ residue < 3^254 := by decide +kernel

theorem buyer_eq (t : ℕ) : buyer t = 10+144*(residue+3^254*t) := by
  have b : base = 10+144*residue := by decide +kernel
  have d : period = 144*3^254 := by decide +kernel
  unfold buyer
  rw [b,d]
  ring

private def coeff (a s h : ℕ) := (shortcutStep^[h] a,shortcutSlope h a*(s/2^h))

private theorem affine (a s h t : ℕ) (ds : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) = (coeff a s h).1+(coeff a s h).2*t := by
  obtain ⟨r,rfl⟩ := ds
  unfold coeff
  rw [Nat.mul_assoc, shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)]
  simp only [Nat.mul_assoc]

private theorem contact {a s h b d j : ℕ} (da : 2^h ∣ s) (db : 2^j ∣ d)
    (same : coeff a s h=coeff b d j) (t : ℕ) :
    shortcutStep^[h] (a+s*t)=shortcutStep^[j] (b+d*t) := by
  rw [affine _ _ _ _ da, affine _ _ _ _ db, same]

theorem lower_clock (t : ℕ) :
    shortcutStep^[316] (l0+ls*t)=shortcutStep^[4] (buyer t) :=
  contact (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem upper_clock (t : ℕ) :
    shortcutStep^[391] (u0+us*t)=shortcutStep^[3] (9*buyer t-1) := by
  have h := contact (a:=u0) (s:=us) (h:=391) (b:=9*base-1) (d:=9*period) (j:=3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  have eqn : 9*buyer t-1 = 9*base-1+(9*period)*t := by
    have pos : 0<base := by decide +kernel
    unfold buyer
    rw [Nat.mul_add, ←Nat.mul_assoc]
    omega
  rw [eqn]
  exact h

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by rw [Function.iterate_succ_apply]; exact (inv n).trans (label inv h _)

private theorem cash {a s : ℕ} (h0 : 196609*a ≤ base) (hs : 196609*s ≤ period) (t : ℕ) :
    196609*(a+s*t) ≤ buyer t := by
  unfold buyer
  rw [Nat.mul_add, ←Nat.mul_assoc]
  exact Nat.add_le_add h0 (Nat.mul_le_mul_right t hs)

theorem paid_of_sources
    (source : TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds TriplingMersenneSupport.paperRequests 196609)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  have fund : buyer t ≤ V (buyer t) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have lo := (label inv 4 (buyer t)).trans
    (((lower_clock t) ▸ (label inv 316 (l0+ls*t))).symm)
  have hi := (label inv 3 (9*buyer t-1)).trans
    (((upper_clock t) ▸ (label inv 391 (u0+us*t))).symm)
  have lp : 0<l0 := by decide +kernel
  have up : 0<u0 := by decide +kernel
  refine ⟨lo.trans (TriplingOneFamilySparseRequests.interval source bounds inv below
    (by omega) ((cash (a:=l0) (s:=ls) (by decide +kernel) (by decide +kernel) t).trans fund)),
    hi.trans (TriplingOneFamilySparseRequests.interval source bounds inv below
    (by omega) ((cash (a:=u0) (s:=us) (by decide +kernel) (by decide +kernel) t).trans fund))⟩

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) :=
  paid_of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv t below

theorem original_step : StepOn (fun b => Residual4 b ∧ ∃ t, b=buyer t) := by
  intro P inv b hp sparse h below
  obtain ⟨t,rfl⟩ := h.2
  obtain ⟨lo,hi⟩ := paid inv t below
  exact lo.trans hi.symm

theorem residual_iff : StepOn Residual4 ↔
    StepOn (fun b => Residual4 b ∧ ∀ t, b≠buyer t) := by
  constructor
  · intro solve P inv b hp sparse h below
    exact solve P inv b hp sparse h.1 below
  · intro outside P inv b hp sparse h below
    by_cases mem : ∃ t, b=buyer t
    · exact original_step P inv b hp sparse ⟨h,mem⟩ below
    · exact outside P inv b hp sparse ⟨h,fun t e => mem ⟨t,e⟩⟩ below

end CollatzConjecture.OneFamilySparseCycle254
