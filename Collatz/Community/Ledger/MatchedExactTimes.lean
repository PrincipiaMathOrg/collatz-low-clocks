import Collatz.Community.Ledger.MatchedVisit

/-! Exact first hitting times for the three deep 71-step examples, the
exceptional meeting, and the extremal starts in the walks. The only
finite calculations here reduce a simple recursive Boolean in Lean. -/
namespace CollatzConjecture.MatchedExactTimes
open Function
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

def Exact (n j h : ℕ) : Prop :=
  shortcutStep^[j] n=1 ∧ j+shortcutOddCount j n=h ∧
  ∀ i<j, shortcutStep^[i] n≠1

def test : ℕ → ℕ → ℕ → Bool
  | 0,n,h => decide (n=1 ∧ h=0)
  | j+1,n,h =>
      decide (n≠1 ∧ 1+n%2≤h) &&
        test j (if n%2=0 then n/2 else (3*n+1)/2) (h-(1+n%2))

theorem sound {n j h : ℕ} (ht : test j n h=true) : Exact n j h := by
  induction j generalizing n h with
  | zero =>
    simp only [test,decide_eq_true_eq] at ht
    simp [Exact,shortcutOddCount,ht.1,ht.2]
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hn := ht.1.1
    have hh := ht.1.2
    have hs : (if n%2=0 then n/2 else (3*n+1)/2) = shortcutStep n := by
      by_cases hx : n%2=0
      · rw [if_pos hx]
        exact (shortcutStep_of_mod_two_eq_zero hx).symm
      · rw [if_neg hx]
        exact (shortcutStep_of_mod_two_eq_one (by omega : n%2=1)).symm
    rw [hs] at ht
    obtain ⟨ha,hb,hc⟩ := ih ht.2
    unfold Exact
    rw [iterate_succ_apply,shortcutOddCount_succ_mod]
    refine ⟨ha,by omega,?_⟩
    rintro (_|i) hi
    · exact hn
    · rw [iterate_succ_apply]
      exact hc i (by omega)

theorem time1 : Exact 1319047644675594035199 557 864 := sound (by decide)
theorem time2 : Exact 2174565157526413705215 618 963 := sound (by decide)
theorem time3 : Exact 1916981691906638479359 510 787 := sound (by decide)
theorem time4 : Exact 917796695118433263615 528 817 := sound (by decide)
theorem time5 : Exact 705782956385226931839 572 889 := sound (by decide)
theorem time6 : Exact 326389515708294515199 750 1180 := sound (by decide)
theorem time7 : Exact 867965731112889773823 970 1538 := sound (by decide)
theorem time8 : Exact 2351450683481307694875 1279 2041 := sound (by decide)
theorem time9 : Exact 2359035892453916655615 897 1418 := sound (by decide)
theorem time10 : Exact 1653155985391079784447 1074 1707 := sound (by decide)
#print axioms time1
#print axioms time8
end CollatzConjecture.MatchedExactTimes
