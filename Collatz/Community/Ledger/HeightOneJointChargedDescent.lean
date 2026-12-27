import Collatz.Community.Ledger.HeightOneJointReturn
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.HeightOneJointChargedDescent
open HeightOneJointReturn
open HeightOneJacobiChargeSeries (atCharge observed)

abbrev Agreement (P : ℕ → Prop) (x : ℕ) := P x ↔ P (27*x-7)
def Reads (b : Block) (x : ℕ) : Prop := observed (PowerSeries.coeff x (atCharge b.t)) (2^b.e)

theorem reads_iff (b : Block) (x : ℕ) : Reads b x ↔ ∃ k, x=b.t+2^b.e*k := by
  unfold Reads
  rw [HeightOneJacobiChargeSeries.observed_iff]
  simpa only [pow_zero,mul_one] using HeightOneBuyerCoefficient.selected_iff x b.t b.e 0

private theorem shrink_table : ∀ b∈returns, b.c<b.t ∧ b.a≤2^b.e := by decide +kernel

theorem decreases {b : Block} (mem : b∈returns) (k : ℕ) : b.c+b.a*k<b.t+2^b.e*k := by
  obtain ⟨lo,hi⟩ := shrink_table b mem
  exact Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right k hi)

def Blocked (x : ℕ) : Prop := (∀ b∈returns, ¬Reads b x) ∧ (∀ b∈merges, ¬Reads b x)

/-- A terminal representative reached by a finite sequence of actual charged comparisons. -/
inductive Terminal : ℕ → ℕ → Prop
  | stop (x : ℕ) (terminal : Blocked x) : Terminal x x
  | step (b : Block) (member : b∈returns) (k y : ℕ) (later : Terminal (b.c+b.a*k) y) :
      Terminal (b.t+2^b.e*k) y

theorem residual {x y : ℕ} (path : Terminal x y) : y≤x ∧ Blocked y := by
  induction path with
  | stop x h => exact ⟨le_rfl,h⟩
  | step b mem k y _ ih => exact ⟨le_trans ih.1 (Nat.le_of_lt (decreases mem k)),ih.2⟩

private theorem relation {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b : Block} (mem : b∈returns) (k : ℕ) : Agreement P (b.t+2^b.e*k) ↔ Agreement P (b.c+b.a*k) := by
  obtain ⟨lo,hi⟩ := return_steps (returns_checked b mem) k
  have l := invariant_iterate inv b.e (b.t+2^b.e*k)
  have u := invariant_iterate inv b.e (27*(b.t+2^b.e*k)-7)
  rw [lo] at l
  rw [hi] at u
  exact ⟨fun q => l.symm.trans (q.trans u),fun q => l.trans (q.trans u.symm)⟩

theorem terminal_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (x : ℕ) :
    Agreement P x ↔ ∀ y, Terminal x y → Agreement P y := by
  constructor
  · intro agreed y path
    induction path with
    | stop x _ => exact agreed
    | step b mem k y later ih => exact ih ((relation inv mem k).mp agreed)
  · induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro paid
      by_cases merge : ∃ b∈merges, Reads b x
      · obtain ⟨b,mem,read⟩ := merge
        obtain ⟨k,rfl⟩ := (reads_iff b x).mp read
        obtain ⟨l,u⟩ := merge_steps (merges_checked b mem) k
        have lo := invariant_iterate inv b.e (b.t+2^b.e*k)
        have hi := invariant_iterate inv b.e (27*(b.t+2^b.e*k)-7)
        rw [l] at lo
        rw [u] at hi
        exact lo.trans hi.symm
      · by_cases move : ∃ b∈returns, Reads b x
        · obtain ⟨b,mem,read⟩ := move
          obtain ⟨k,rfl⟩ := (reads_iff b x).mp read
          apply (relation inv mem k).mpr
          exact ih _ (decreases mem k) (fun y path => paid y (.step b mem k y path))
        · exact paid x (.stop x ⟨fun b m r => move ⟨b,m,r⟩,fun b m r => merge ⟨b,m,r⟩⟩)

#print axioms decreases
#print axioms reads_iff
#print axioms residual
#print axioms terminal_iff
end CollatzConjecture.HeightOneJointChargedDescent
