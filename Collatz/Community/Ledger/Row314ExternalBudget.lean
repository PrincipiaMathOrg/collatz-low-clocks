-- Community port of Collatz/Ledger/Row314ExternalBudget.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314BudgetBasin
import Collatz.Community.Ledger.Row314LargeReentry

namespace CollatzConjecture.Row314ExternalBudget
open Row314BatchRationalReturns (Returns)
open Row314PrepaidFrontier (old buyer)
open Row314CertifiedBudgetRank (Supports)
open Row314LargeReentry (helper)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

noncomputable abbrev previous := Row314PrepaidFrontier.rank
def External (c : ℕ) : Prop := c%576≠82
noncomputable abbrev rank := Row314CertifiedBudgetRank.weight previous External

theorem at_height_one {b : ℕ} (one : b%576=82) : rank b=2*previous b+1 :=
  Row314CertifiedBudgetRank.at_protected (fun ext => ext one)

/-- All old strict purchases at a height-one caller survive as actual
    strict inequalities, regardless of the helper's phase. -/
theorem retained {b c : ℕ} (one : b%576=82) (oldFee : previous c<previous b) :
    rank c<rank b := by
  rw [at_height_one one]
  change Row314CertifiedBudgetRank.weight previous External c < 2*previous b+1
  have cap := Row314CertifiedBudgetRank.ceiling previous External c
  omega

/-- A helper with a linear tariff on its physical progression and integral
    two-cycle anchors can be supported within the price of any proportionally
    smaller partner. The partner need not be larger than the helper. -/
theorem proportional {W : ℕ → ℕ} {a s M K j : ℕ} (b : ℕ → ℕ)
    (positive : 0<a) (step : 0<s) (unit : ∀ t, (a+s*t)%9=1)
    (fee : ∀ t, W (a+s*t)≤K*(a+s*t)) (bound : ∀ t, a+s*t≤M*b t)
    (lo : Returns 1 (a:ℤ) j 2 1) (hi : Returns 1 (9*(a:ℤ)-1) j 2 1) :
    ∃ q u, 0<q ∧ ∀ z, let t := u+q*z; Supports W (a+s*t) (b t) := by
  obtain ⟨q,u,qp,all⟩ := Row314PrepaidReturns.progression (W:=fun y => M*W y)
    (K:=M*K) positive step unit (fun t => (Nat.mul_le_mul_left M (fee t)).trans_eq (Nat.mul_assoc ..).symm)
    lo hi
  refine ⟨q,u,qp,?_⟩
  intro z
  dsimp only
  intro P inv below
  apply all z P inv
  intro y yp yu fit
  have smaller := fit.trans_le (bound (u+q*z))
  exact below y yp yu (lt_of_not_ge (fun bad => (Nat.not_lt_of_ge (Nat.mul_le_mul_left M bad)) smaller))

def Purchased (b : ℕ) : Prop :=
  ∃ c, 0<c ∧ c%9=1 ∧ External c ∧ ¬previous c<previous b ∧ rank c<rank b ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P c → Q P b

theorem pay {b : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (hit : Purchased b)
    (below : Below rank P b) : Q P b := by
  obtain ⟨c,cp,cu,_,_,cost,transport⟩ := hit
  exact transport P inv (below c cp cu cost)

/-- The specific donor is larger than the actual original caller throughout,
    so every point below gives a purchase the physical-floor rank denied. -/
theorem large_repriced : ∃ q u : ℕ, 0<q ∧ ∀ z : ℕ, let t := u+q*z
    previous (buyer t)=buyer t ∧ buyer t<helper t ∧ ¬previous (helper t)<previous (buyer t) ∧
    rank (helper t)<rank (buyer t) ∧ Purchased (buyer t) := by
  obtain ⟨_,_,lo,hi⟩ := Row314LargeReentry.centers
  obtain ⟨q,u,qp,all⟩ := proportional (W:=old) (a:=55060629584288395186) (s:=31128880624384868352)
    (M:=318145726) (K:=2^4096) buyer (by decide) (by decide) (fun t => (Row314LargeReentry.size t).2.1)
    (fun t => Row314GlobalLinearPrice.old_price _) (fun t => (Row314LargeReentry.size t).2.2.2.2.2.le)
    lo hi
  refine ⟨q,u,qp,?_⟩
  intro z
  let t := u+q*z
  have one : (buyer t)%576=82 := by unfold buyer; omega
  obtain ⟨hp,hu,off,_,gt,_⟩ := Row314LargeReentry.size t
  have ext : External (helper t) := by unfold External; omega
  have larger : buyer t<helper t := (Nat.le_mul_of_pos_left _ (by decide : 0<318145725)).trans_lt gt
  have cert : Supports old (helper t) (buyer t) := all z
  have bCert : Row314PrepaidRank.Certificate old (buyer t) :=
    fun P inv below => (Row314LargeReentry.transfer t inv).mpr (cert P inv below)
  have base : previous (buyer t)=buyer t :=
    Row314PrepaidRank.at_prepaid (Row314BatchMixedPrice.physical Extra one) bCert
  have denied : ¬previous (helper t)<previous (buyer t) := by
    rw [base]
    exact Nat.not_lt_of_ge (larger.le.trans (Row314LargeReentry.rank_floor t))
  have previousCert : Supports previous (helper t) (previous (buyer t)) := by
    rw [base]
    intro P inv below
    exact cert P inv (fun y yp yu h => below y yp yu ((Row314PrepaidRank.le_old old y).trans_lt h))
  have allowed := (Row314CertifiedBudgetRank.purchase_iff (M:=External) (fun bad => bad one) ext denied).mpr previousCert
  exact ⟨base,larger,denied,allowed,helper t,hp,hu,ext,denied,allowed,
    fun P inv => (Row314LargeReentry.transfer t inv).mpr⟩

#print axioms at_height_one
#print axioms retained
#print axioms proportional
#print axioms pay
#print axioms large_repriced
end CollatzConjecture.Row314ExternalBudget
