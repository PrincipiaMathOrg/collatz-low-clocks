import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyRetainedSource
import Collatz.Community.Ledger.TriplingSparseLowerLabel
import Mathlib.Order.InitialSeg

namespace CollatzConjecture.OneFamilyEarlyTernaryUpper
open Function
open OneFamilyChainEndToEnd (V label_iterate)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def Paid (B : ℕ) : Prop :=
  ∃ z h j, 0 < z ∧ 196609 * z < B ∧
    shortcutStep^[h] z = shortcutStep^[j] (9 * B - 1)

theorem first_paid (k : ℕ) : Paid (10 + 144 * (25621188592262653963120 + 26588814358957503287787 * k)) := by
  refine ⟨17775426254254637055 + 18446744073709551616 * k, 61, 1, by omega, by omega, ?_⟩
  have a : 17775426254254637055 + 18446744073709551616 * k = 17775426254254637055 + 2^61 * (8 * k) := by omega
  have b : 9 * (10 + 144 * (25621188592262653963120 + 26588814358957503287787 * k)) - 1 =
      33205060415572399536203609 + 2^1 * (17229551704604462130485976 * k) := by omega
  rw [a, b, shortcutIterate_add_pow, shortcutIterate_add_pow]
  rw [show shortcutStep^[61] 17775426254254637055 = 49807590623358599304305414 by decide +kernel,
    show shortcutStep^[1] 33205060415572399536203609 = 49807590623358599304305414 by decide +kernel,
    show shortcutSlope 61 17775426254254637055 = 6461081889226673298932241 by decide +kernel,
    show shortcutSlope 1 33205060415572399536203609 = 3 by decide +kernel]
  omega

theorem third_paid (k : ℕ) : Paid (10 + 144 * (393778552466199354 + 4052555153018976267 * k)) := by
  refine ⟨218802813927423 + 2251799813685248 * k, 50, 3, by omega, by omega, ?_⟩
  have a : 218802813927423 + 2251799813685248 * k = 218802813927423 + 2^50 * (2 * k) := by omega
  have b : 9 * (10 + 144 * (393778552466199354 + 4052555153018976267 * k)) - 1 =
      510337003996194362873 + 2^3 * (656513934789074155254 * k) := by omega
  rw [a, b, shortcutIterate_add_pow, shortcutIterate_add_pow]
  rw [show shortcutStep^[50] 218802813927423 = 574129129495718658233 by decide +kernel,
    show shortcutStep^[3] 510337003996194362873 = 574129129495718658233 by decide +kernel,
    show shortcutSlope 50 218802813927423 = 2954312706550833698643 by decide +kernel,
    show shortcutSlope 3 510337003996194362873 = 9 by decide +kernel]
  omega

def Address (B : ℕ) : Prop :=
  ∃ v, B = 10 + 144 * v ∧ 2^77 ∣ 17 + 243 * v ∧
    ((∃ k, v = 25621188592262653963120 + 26588814358957503287787 * k) ∨
     (∃ k, v = 393778552466199354 + 4052555153018976267 * k))

private theorem iter_pos (h m : ℕ) (hm : 0 < m) : 0 < shortcutStep^[h] m := by
  induction h with
  | zero => exact hm
  | succ h ih =>
    rw [iterate_succ_apply']
    generalize shortcutStep^[h] m = x at *
    change 0 < (if Even x then x/2 else (3*x+1)/2)
    split
    · rename_i he
      obtain ⟨a,ha⟩ := he
      omega
    · omega

theorem step_on : OneFamilyResidual.StepOn Address := by
  intro P inv B hB hit addr below
  obtain ⟨v,form,two,cases⟩ := addr
  have upper : Paid B := by
    rw [form]
    rcases cases with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact first_paid k
    · exact third_paid k
  obtain ⟨z,h,j,hz,cost,meet⟩ := upper
  have lower := (TriplingSparseLowerLabel.first_label B (17+243*v) (by omega) two).1
  have pay {n : ℕ} (pn : 0 < n) (cn : 196609*n ≤ B) : P n ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pn
      (cn.trans_eq (TriplingOneFamilySparseRequests.rank_at_sparse (K := 196609) hit).symm)
  have lo := (label_iterate inv 81 B).trans (pay (iter_pos 81 B hB) lower.le)
  have hi := (label_iterate inv j (9*B-1)).trans
    ((Iff.of_eq (congrArg P meet)).symm.trans ((label_iterate inv h z).symm.trans (pay hz cost.le)))
  exact lo.trans hi.symm

end CollatzConjecture.OneFamilyEarlyTernaryUpper
