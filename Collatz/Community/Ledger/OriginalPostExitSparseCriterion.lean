import Collatz.Community.Ledger.OriginalSparseEvenDonors
import Collatz.Community.Ledger.OriginalSpinePhaseReceipts
import Mathlib.Data.Nat.Factorization.Basic
namespace CollatzConjecture.OriginalPostExitSparseCriterion
open OriginalSparseEvenCriterion (gate Keep)
open OriginalSparseEvenDonors (covered)
open OriginalWholeSpineExit (passes)
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

def height (k : ℕ) := (2+27*k).factorization 2
def control (k : ℕ) := (2+27*k)/2^(height k)
def exits (H k : ℕ):=decide (8≤height k) && passes H (3^(height k-3)*control k)
theorem digits (k : ℕ) : 2^(height k)*control k=2+27*k :=
  Nat.ordProj_mul_ordCompl_eq_self _ 2

theorem actual {H k : ℕ} (hit : exits H k=true) :
    shortcutStep^[H+(height k+5)] (gate k)=shortcutStep^[H+(height k+5)] (9*gate k-1) :=by
  obtain ⟨h,hp⟩:=Bool.and_eq_true_iff.mp hit
  have deep : 8≤height k :=of_decide_eq_true h
  let s:=height k-8
  have split : s+8=height k :=by dsimp [s];omega
  have shape : 2+27*k=2^(s+8)*control k :=by rw [split];exact (digits _).symm
  have phase : passes H (3^(s+5)*control k)=true :=by rw [show s+5=height k-3 by dsimp [s];omega];exact hp
  have m:=OriginalWholeSpineExit.merged shape phase
  rwa [show s+13=height k+5 by dsimp [s];omega] at m

private theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {H k : ℕ}
    (hit : exits H k=true) : P (gate k)↔P (9*gate k-1) :=by
  have run (x i : ℕ) : P x↔P (shortcutStep^[i] x) :=by
    induction i with
    | zero=>rfl
    | succ i ih=>rw [Function.iterate_succ_apply'];exact ih.trans (inv _)
  have m:=actual hit
  have l:=run (gate k) (H+(height k+5))
  rw [m] at l
  exact l.trans (run (9*gate k-1) (H+(height k+5))).symm

theorem reduced {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (H : ℕ) :
    (∀ n,0<n → (P n↔P 1)) ↔ ∀ k,Keep k → covered k=false → exits H k=false → (P (gate k)↔P (9*gate k-1)) :=by
  rw [OriginalSparseEvenDonors.reduced inv]
  constructor
  · exact fun yes k keep no _=>yes k keep no
  · intro yes k keep no
    by_cases hit : exits H k=true
    · exact pay inv hit
    exact yes k keep no (Bool.eq_false_iff.mpr hit)

theorem pure {k z : ℕ} (power : 2+27*k=2^(OriginalSpinePhaseReceipts.a z)) :
    shortcutStep^[14+(OriginalSpinePhaseReceipts.a z+5)] (gate k)=
      shortcutStep^[14+(OriginalSpinePhaseReceipts.a z+5)] (9*gate k-1) :=
  OriginalSpinePhaseReceipts.pure power

theorem open_steps (H : ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ k,
    Keep k → covered k=false → exits H k=false → (ReachesOne (gate k)↔ReachesOne (9*gate k-1)) :=by
  have inv (n : ℕ) : ReachesOne n↔ReachesOne (shortcutStep n) :=by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  constructor
  · intro all
    apply (reduced inv H).mp
    intro n hp
    exact ⟨fun _=>collatz_of_open_steps all.1 all.2 1 (by decide),fun _=>collatz_of_open_steps all.1 all.2 n hp⟩
  · intro labels
    apply open_steps_of_collatz
    intro n hp
    exact ((reduced inv H).mpr labels n hp).mpr ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)
#print axioms actual
#print axioms reduced
#print axioms open_steps
end CollatzConjecture.OriginalPostExitSparseCriterion
