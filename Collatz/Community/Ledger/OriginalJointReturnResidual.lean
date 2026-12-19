import Collatz.Community.Ledger.OriginalTwelveJointResidual
import Collatz.Community.Ledger.OriginalRowZeroTemplateRealization
import Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains

/-! # Transferring the historical fourth residual along an ordinary upper return

A single exclusion of affordable ancestors at the outer upper endpoint
controls every smaller live row-zero label whose upper endpoint returns
soon enough. The clock bound depends on the smaller label's own binary
length. It applies to varying return lengths as well as fixed words.
-/
namespace CollatzConjecture.OriginalJointReturnResidual

open Function
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalTwelveJointResidual (NoUpper bank_path)
open OriginalRowZeroTemplateRealization (Certified Ray Step)
open TriplingFullHorizonResidual (Residual4)
open private full_miss from Collatz.Community.Ledger.OriginalTwelveJointResidual
open private profile from Collatz.Community.Ledger.OriginalRowZeroTemplateRealization
local notation "T" => shortcutStep

/-- The one-block bank and every shorter upper inverse test at C can be
transported to a single inverse exclusion at B. -/
theorem transfer {B C D L : ℕ} (low : 154 ≤ C) (smaller : C ≤ B)
    (phase : C%144=10) (live : OriginalRowZeroPrimitiveChains.RowLive C)
    (room : 41*(D+1)+65*C.log2 ≤ 41*L) (returns : T^[D] (upper C)=upper B)
    (no : NoUpper B L) : Residual4 C := by
  have extend {y j : ℕ} (h : T^[j] y=upper C) : T^[D+j] y=upper B := by
    rw [iterate_add_apply,h,returns]
  apply full_miss low phase live
  · rw [Bool.eq_false_iff]
    intro yes
    obtain ⟨y,h,j,yp,fee,width,clock,hit⟩:=bank_path low le_rfl yes
    have next : T (6*C-1)=upper C := by
      unfold shortcutStep upper
      split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega
    have arrive : T^[j+1] y=upper C := by rw [iterate_succ_apply',hit,next]
    exact no yp (fee.trans smaller) (by omega) (extend arrive)
  · intro y j yp fee clock hit
    exact no yp (fee.trans smaller) (by omega) (extend hit)

/-- On the constructed blocks a return can consume up to 16m steps. -/
theorem scaled {m B C D : ℕ} (low : 154 ≤ C) (smaller : C ≤ B)
    (phase : C%144=10) (live : OriginalRowZeroPrimitiveChains.RowLive C)
    (cap : B.log2+1 ≤ 1251*m) (delay : D ≤ 16*m)
    (returns : T^[D] (upper C)=upper B) (no : NoUpper B (2000*m)) : Residual4 C := by
  have width : C.log2 ≤ B.log2 := (Nat.le_log2 (by omega : B≠0)).mpr
    (((Nat.le_log2 (by omega : C≠0)).mp (le_refl C.log2)).trans smaller)
  exact transfer low smaller phase live (by omega) returns no

/-- Both literal residuals hold for every certified pair satisfying the
outer window bound. The number of ticks in its word may vary. -/
theorem pair {f : Ray} {v m : ℕ} (h : Certified f) (step : Step f v)
    (cap : (f.B v).log2+1 ≤ 1251*m) (delay : f.delay ≤ 16*m)
    (no : NoUpper (f.B v) (2000*m)) : Residual4 (f.B v) ∧ Residual4 (f.C v) := by
  have c := h.large.trans (Nat.le_add_right f.c (f.cp*v))
  have bp := profile h.b_phase h.b_stride v
  have cp := profile h.c_phase h.c_stride v
  exact ⟨scaled (c.trans step.smaller.le) le_rfl bp step.parent_live cap (D:=0) (by omega) rfl no,
    scaled c step.smaller.le cp step.child_live cap delay step.upper_hit no⟩

/-- Any prefix of the twelve-step primitive chain whose upper return
fits the budget has a fourth-residual endpoint. -/
theorem chain {r B Z m : ℕ} (run : OriginalRowZeroPrimitiveChains.Chain r B Z)
    (cap : B.log2+1 ≤ 1251*m) (delay : 11*r ≤ 16*m)
    (no : NoUpper B (2000*m)) : Residual4 Z := by
  have smaller : Z ≤ B := by
    clear cap delay no
    induction run with
    | zero => rfl
    | succ root edge tail ih => exact ih.trans edge.smaller.le
  exact scaled run.last.large smaller run.last.profile run.last.live cap delay run.upper_return no

#print axioms transfer
#print axioms pair
#print axioms chain
end CollatzConjecture.OriginalJointReturnResidual
