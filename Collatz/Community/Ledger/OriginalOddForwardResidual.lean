import Collatz.Community.Ledger.OriginalOddForwardTransfer
import Collatz.Community.Ledger.ForwardFreeHalving

/-! # Removing strictly smaller odd-half returns from the directed residual

The two links can use different clocks. The induction runs on every
positive index, including when its smaller successor is divisible by
three or has an even free-halving step of its own.
-/
namespace CollatzConjecture.OriginalOddForwardResidual

open DirectedFourTowerGap (Forward)
open ForwardFreeHalving (E2 FreeHalf)
open OriginalOddForwardTransfer (At Link Unmerged)
local notation "T" => shortcutStep
set_option Elab.async false

def OddHalf (u : ℕ) : Prop :=
  ∃ v, 0 < v ∧ u = 2*v+1 ∧ ∃ i j, Link u v i j

def Residual (u : ℕ) : Prop := E2 u ∧ ¬OddHalf u

theorem forward_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) :
    Forward P ↔ ∀ u, Residual u → At P u := by
  constructor
  · exact fun h u hu => h u hu.1.1.1
  · intro rule u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu
      by_cases three : 3 ∣ u
      · obtain ⟨q,rfl⟩ := three
        have qp : 0 < q := by omega
        exact (ForwardThreeTransfer.three_iff inv q qp).mpr (ih (2*q) (by omega) (by omega))
      by_cases apart : Unmerged u
      · by_cases evenHalf : FreeHalf u
        · obtain ⟨a,m,hm,phase,rfl⟩ := evenHalf
          have pos : 0 < 2^a*m := Nat.mul_pos (pow_pos (by decide) a) (by omega)
          exact (ForwardFreeHalving.rule_iff_half inv hm phase).mpr (ih _ (by omega) pos)
        by_cases oddHalf : OddHalf u
        · obtain ⟨v,vp,rfl,i,j,link⟩ := oddHalf
          exact (link.forward inv).mpr (ih v (by omega) vp)
        exact rule u ⟨⟨⟨hu,three,apart⟩,evenHalf⟩,oddHalf⟩
      · unfold Unmerged at apart
        push_neg at apart
        obtain ⟨t,ht⟩ := apart
        exact (ForwardOnE.merge_iff inv u t ht).mp

theorem collatz_iff :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ u, Residual u → At ReachesOne u := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
    forward_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

theorem class_removed (t : ℕ) : OddHalf (6307+16384*t) := by
  exact ⟨3153+8192*t,by omega,by omega,9,19,OriginalOddForwardTransfer.explicit t⟩

private theorem not_free_of_odd {u : ℕ} (odd : u%2=1) : ¬FreeHalf u := by
  rintro ⟨a,m,_,_,rfl⟩
  omega

/-- Both the old residual input and its smaller child are genuinely
unmerged. The new residual excludes this old input. -/
theorem strict : E2 71843 ∧ E2 35921 ∧ ¬Residual 71843 := by
  obtain ⟨three,three',apart,apart',_⟩ := OriginalOddForwardTransfer.witness
  exact ⟨⟨⟨by decide,three,apart⟩,not_free_of_odd (by decide)⟩,
    ⟨⟨by decide,three',apart'⟩,not_free_of_odd (by decide)⟩,
    fun h => h.2 (class_removed 4)⟩

#print axioms collatz_iff
#print axioms strict
end CollatzConjecture.OriginalOddForwardResidual
