import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseTwoSiblings
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

def residue : ℕ := 39431421233834605314337095250568947838664916468406159908147429995069519937715359987023076365622206
def base : ℕ := 5678124657672183165264541716081928488767747971450487026773229919290010871031011838131322996649597674
def period : ℕ := 14687391128880371245357251983290470245149292997922102049410097084324858376878405510857496318337079296
def l0 : ℕ := 25805299062953790646229061758625528130335067327734684544074291971199386954233184602475414421499
def ls : ℕ := 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768
def u0 : ℕ := 24317037186918032718011805579206802551245581569037358240874074844693169405135033075144622866431
def us : ℕ := 62899963947993633288737788057127797245965215032228973833762004608905724538970719777103957458944

def buyer (t : ℕ) := base + period*t

theorem trit : (3^201 ∣ 4096*residue+291) ∧ residue%128=62 ∧ residue<128*3^201 := by decide +kernel

theorem buyer_eq (t : ℕ) : buyer t = 10+144*(residue+(128*3^201)*t) := by
  have b : base = 10+144*residue := by decide +kernel
  have d : period = 144*(128*3^201) := by decide +kernel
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
    shortcutStep^[314] (l0+ls*t)=shortcutStep^[10] (buyer t) :=
  contact (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem upper_clock (t : ℕ) :
    shortcutStep^[74] (u0+us*t)=shortcutStep^[11] (9*buyer t-1) := by
  have h := contact (a:=u0) (s:=us) (h:=74) (b:=9*base-1) (d:=9*period) (j:=11)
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
  have lo := (label inv 10 (buyer t)).trans
    (((lower_clock t) ▸ (label inv 314 (l0+ls*t))).symm)
  have hi := (label inv 11 (9*buyer t-1)).trans
    (((upper_clock t) ▸ (label inv 74 (u0+us*t))).symm)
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

end CollatzConjecture.OneFamilySparseTwoSiblings
