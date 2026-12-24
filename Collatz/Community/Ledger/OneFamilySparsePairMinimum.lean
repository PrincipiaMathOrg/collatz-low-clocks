import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparsePairMinimum
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests S)
open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)

private def twos : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, d => if d % 2 = 0 then 1 + twos n (d/2) else 0

def clock (r : RequestRay) := twos (Nat.size r.parentStride) r.parentStride

def ports (r : RequestRay) (t : ℕ) : ℕ × ℕ :=
  let b := parent r t
  let h := clock r
  (shortcutStep^[h] b, shortcutStep^[h] (9*b-1))

def direction (r : RequestRay) : Bool :=
  let a := ports r 0
  let b := ports r 1
  let u := b.1 - a.1
  let v := b.2 - a.2
  decide (u < v ∨ (u = v ∧ a.1 ≤ a.2))

def ordered (r : RequestRay) (t : ℕ) : ℕ × ℕ :=
  let pair := ports r t
  if direction r then pair else (pair.2,pair.1)

def ratio (r : RequestRay) :=
  let a := ordered r 0
  let b := ordered r 1
  (b.2-a.2)/(b.1-a.1)

/-- Slope ratio, signed intercept, and actual value of the first normalized port. -/
def key (r : RequestRay) (t : ℕ) : (ℕ × ℤ) × ℕ :=
  let a := ordered r t
  let q := ratio r
  ((q,(a.2 : ℤ)-(q : ℤ)*a.1),a.1)

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h b : ℕ) :
    P b ↔ P (shortcutStep^[h] b) := by
  induction h generalizing b with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv b).trans (ih _)

theorem ordered_agreement {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r : RequestRay) (t : ℕ) :
    Q P (parent r t) ↔ (P (ordered r t).1 ↔ P (ordered r t).2) := by
  have lo := along inv (clock r) (parent r t)
  have hi := along inv (clock r) (9*parent r t-1)
  unfold ordered ports Q
  split <;> dsimp <;> tauto

theorem transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r d : RequestRay} {t j : ℕ} (same : key r t = key d j) :
    Q P (parent r t) ↔ Q P (parent d j) := by
  have x := congrArg (fun k : (ℕ × ℤ) × ℕ => k.2) same
  have q := congrArg (fun k : (ℕ × ℤ) × ℕ => k.1.1) same
  have c := congrArg (fun k : (ℕ × ℤ) × ℕ => k.1.2) same
  change (ordered r t).1 = (ordered d j).1 at x
  change ratio r = ratio d at q
  change ((ordered r t).2 : ℤ) - (ratio r : ℤ)*(ordered r t).1 =
    ((ordered d j).2 : ℤ) - (ratio d : ℤ)*(ordered d j).1 at c
  rw [q,x] at c
  have y : (ordered r t).2 = (ordered d j).2 := by omega
  rw [ordered_agreement inv r t,ordered_agreement inv d j,x,y]

def Offered (r : RequestRay) (t : ℕ) : Prop :=
  r ∈ paperRequests ∧ 0 < r.parentStride ∧ parent r t % 144 = 10 ∧
  drops (source r t) (Nat.size (source r t)) (source r t) = false ∧
  TriplingFullHorizonResidual.Residual4 (parent r t)

theorem live {r : RequestRay} {t : ℕ} (o : Offered r t) : S (parent r t) :=
  sparse_of_request o.1 o.2.1 o.2.2.1 o.2.2.2.1

def Least (r : RequestRay) (t : ℕ) : Prop :=
  ∀ d j, Offered d j → key r t = key d j → V (parent r t) ≤ V (parent d j)

def Representatives : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ r t, Offered r t → Least r t → TriplingAgreementBelowWith V P (parent r t) →
    Q P (parent r t)

theorem original_step_iff : StepOn TriplingFullHorizonResidual.Residual4 ↔ Representatives := by
  constructor
  · intro step P inv r t offer _ below
    have addr := offer.2.2.1
    exact step P inv _ (by omega) (live offer) offer.2.2.2.2 below
  · intro pay P inv b pos hb residual below
    obtain ⟨r,mem,t,stride,eq,addr,surv⟩ := sparse_iff.mp hb
    subst b
    have o : Offered r t := ⟨mem,stride,addr,surv,residual⟩
    by_cases smaller : ∃ d j, Offered d j ∧ key r t = key d j ∧ V (parent d j) < V (parent r t)
    · obtain ⟨d,j,od,eq,less⟩ := smaller
      have dec := od.2.2.1
      apply (transfer inv eq).mpr
      exact below _ (by omega) (by omega) less
    · apply pay P inv r t o _ below
      intro d j od eq
      exact le_of_not_gt (fun h => smaller ⟨d,j,od,eq,h⟩)

#print axioms transfer
#print axioms original_step_iff
end CollatzConjecture.OneFamilySparsePairMinimum
