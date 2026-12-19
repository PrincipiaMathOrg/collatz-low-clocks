import Collatz.Community.Ledger.PureExitPrefixCensus
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.PureExitSparseSchedules
open Function Finset PureExitPrefixCensus PureExitSandwich PureExitHalving MixedBundleTrajectory

def candidate (t L : ℕ) : Prop := ∃ r,196609*shortcutStep^[r] (U (PureExitHalving.grade t))<81000*B (PureExitHalving.grade t) 1 ∧
  PureExitOdds.odds r (U (PureExitHalving.grade t))≤L

private theorem count_eq (r x : ℕ) : PureExitOdds.odds r x=shortcutOddCount r x := by
  induction r generalizing x with
  | zero=>rfl
  | succ r ih=>simp only [PureExitOdds.odds,shortcutOddCount,ih,Nat.add_comm]

private theorem time (n t r : ℕ) (large : 2^n≤t)
    (ok : 196609*shortcutStep^[r] (U (PureExitHalving.grade t))<81000*B (PureExitHalving.grade t) 1) : n+3≤r := by
  by_contra! no
  have wide : 2*n≤2^n+2 := by
    clear * - n
    induction n with
    | zero=>decide
    | succ n ih=>cases n with
                 | zero=>decide
                 | succ n=>
                   have p:=Nat.two_pow_pos n
                   simp only [pow_succ] at ih ⊢;omega
  have h:=PureExitOdds.obstruction (PureExitHalving.grade t) r (by unfold PureExitHalving.grade;omega)
  rw [Nat.add_comm (a _) _,iterate_add_apply,(MixedLateMargins.exit _).2] at h
  change 81000*B (PureExitHalving.grade t) 1<196609*shortcutStep^[r] (U (PureExitHalving.grade t)) at h
  omega

noncomputable def hits (n L : ℕ) := by
  classical
  exact (range (2^n)).filter (fun i=>candidate (2^n+i) L)

theorem bound (n L : ℕ) : (hits n L).card≤∑ j ∈ range (L+1),n.choose j := by
  classical
  let F (j : ℕ):=(range (2^n)).filter (fun i=>shortcutOddCount n (Z (2^n+i))=j)
  have sub : hits n L ⊆ (range (L+1)).biUnion F := by
    intro i hi
    obtain ⟨ir,r,ok,small⟩:=mem_filter.mp hi
    let t:=2^n+i
    let u:=U (PureExitHalving.grade t)
    have lim:=time n t r (by unfold t;omega) ok
    have eq : r=3+n+(r-(3+n)) := by omega
    rw [count_eq] at small
    have sum : shortcutOddCount (3+n+(r-(3+n))) u≤L:=eq ▸ small
    rw [shortcutOddCount_add,shortcutOddCount_add] at sum
    change shortcutOddCount 3 u+shortcutOddCount n (Z t)+_≤L at sum
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : shortcutOddCount n (Z t)<L+1),mem_filter.mpr ⟨ir,rfl⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le).trans_eq (sum_congr rfl fun j _=>histogram n (2^n) j))

/-- Among the 16^m pure grades in this block, even allowing m odd steps
anywhere up to the affordable endpoint leaves an exponentially small fraction. -/
theorem exponential (m : ℕ) : 8^m*(hits (4*m) m).card≤81^m := by
  have inc:=Nat.mul_le_mul_left (8^m) (bound (4*m) m)
  have form : (8:ℕ)^m=2^(3*m) := (pow_mul 2 3 m).symm
  rw [mul_sum] at inc
  have small :
      (∑ j ∈ range (m+1),8^m*(4*m).choose j)≤
      ∑ j ∈ range (4*m+1),2^(4*m-j)*(4*m).choose j := by
    apply (sum_le_sum (g:=fun j=>2^(4*m-j)*(4*m).choose j) ?_).trans
      (sum_le_sum_of_subset (range_mono (by omega)))
    intro j hj
    have lim:=mem_range.mp hj
    rw [form];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have sum : (∑ j ∈ range (4*m+1),2^(4*m-j)*(4*m).choose j)=81^m := by
    have b:=add_pow (1:ℕ) 2 (4*m)
    simp only [one_pow,one_mul] at b
    exact b.symm.trans (pow_mul 3 4 m)
  exact inc.trans (small.trans_eq sum)

#print axioms exponential
#print axioms bound
end CollatzConjecture.PureExitSparseSchedules
