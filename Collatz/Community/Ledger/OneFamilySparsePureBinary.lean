import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparsePureBinary
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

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

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by rw [Function.iterate_succ_apply]; exact (inv n).trans (label inv h _)


def buyer35 (t : ℕ) := 1649267437114 + 4947802324992*t
def buyer66 (t : ℕ) := 3541774862152233885754 + 10625324586456701730816*t
def donor (t : ℕ) := 422212465065952 + 1266637395197952*t
def x35 (t : ℕ) := 393215+1179648*t
def y35 (t : ℕ) := 6291455+18874368*t

theorem coordinates (t : ℕ) :
    buyer35 t = 10+144*(11453246091+2^35*t) ∧
    buyer66 t = 10+144*(24595658764946068651+2^66*t) := by
  unfold buyer35 buyer66
  constructor <;> ring

private theorem upper {a : ℕ} (h : 0 < a) (s t : ℕ) :
    9*(a+s*t)-1 = 9*a-1+(9*s)*t := by
  rw [Nat.mul_add, ← Nat.mul_assoc]; omega

theorem anchor_clocks (t : ℕ) :
    shortcutStep^[39] (buyer35 t)=shortcutStep^[17] (x35 t) ∧
    shortcutStep^[28] (9*buyer35 t-1)=shortcutStep^[10] (y35 t) := by
  unfold buyer35 x35 y35
  rw [upper (by decide)]
  constructor <;> exact contact (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem donor_clocks (t : ℕ) :
    shortcutStep^[51] (buyer66 t)=shortcutStep^[28] (donor t) ∧
    shortcutStep^[70] (9*buyer66 t-1)=shortcutStep^[47] (9*donor t-1) := by
  unfold buyer66 donor
  rw [upper (by decide),upper (by decide)]
  constructor <;> exact contact (by decide +kernel) (by decide +kernel) (by decide +kernel) t

private theorem low (n : ℕ) : n ≤ V n := by
  unfold V TriplingOneFamilySparseRequests.rank
  split <;> omega

theorem donor_price (t : ℕ) : V (donor t)<V (buyer66 t) := by
  have d : V (donor t) ≤ 9*196609*donor t := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have c : 9*196609*donor t < buyer66 t := by unfold donor buyer66; omega
  exact lt_of_le_of_lt d (lt_of_lt_of_le c (low _))

private theorem port {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y h j : ℕ} (eq : shortcutStep^[h] x=shortcutStep^[j] y) : P x ↔ P y :=
  (label inv h x).trans ((Iff.of_eq (congrArg P eq)).trans (label inv j y).symm)

theorem single_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer66 t)) : P (buyer66 t) ↔ P (9*buyer66 t-1) := by
  obtain ⟨lo,hi⟩ := donor_clocks t
  have pay := below (donor t) (by unfold donor; omega) (by unfold donor; omega) (donor_price t)
  exact (port inv lo).trans (pay.trans (port inv hi).symm)

theorem anchor_paid_of_sources
    (source : TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds TriplingMersenneSupport.paperRequests 196609)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer35 t)) :
    (P (buyer35 t) ↔ P 1) ∧ (P (9*buyer35 t-1) ↔ P 1) := by
  have cx : 196609*x35 t ≤ buyer35 t := by unfold buyer35 x35; omega
  have cy : 196609*y35 t ≤ buyer35 t := by unfold buyer35 y35; omega
  obtain ⟨lo,hi⟩ := anchor_clocks t
  exact ⟨(port inv lo).trans (TriplingOneFamilySparseRequests.interval source bounds inv below
    (by unfold x35; omega) (cx.trans (low _))),
    (port inv hi).trans (TriplingOneFamilySparseRequests.interval source bounds inv below
    (by unfold y35; omega) (cy.trans (low _)))⟩

def selected (b : ℕ) := (∃ t, b=buyer35 t) ∨ (∃ t, b=buyer66 t)

theorem original_step : StepOn (fun b => Residual4 b ∧ selected b) := by
  intro P inv b hp sparse h below
  rcases h.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · obtain ⟨lo,hi⟩ := anchor_paid_of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv t below
    exact lo.trans hi.symm
  · exact single_paid inv t below

theorem residual_iff : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬selected b) := by
  constructor
  · intro solve P inv b hp sparse h below
    exact solve P inv b hp sparse h.1 below
  · intro outside P inv b hp sparse h below
    by_cases mem : selected b
    · exact original_step P inv b hp sparse ⟨h, mem⟩ below
    · exact outside P inv b hp sparse ⟨h, mem⟩ below

end CollatzConjecture.OneFamilySparsePureBinary
