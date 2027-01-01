import Collatz.Community.Ledger.OriginalCenteredReturnWitness
import Collatz.Community.Ledger.OriginalOddForwardResidual

/-! # Removing the even centered return from the directed residual

Every member of the named progression has a strictly smaller child
with the same offset-four meeting status. The 128 successive members
exhibited below all belong to the previous residual.
-/
namespace CollatzConjecture.OriginalCenteredForwardResidual

open OriginalCenteredPairAndTowerReturn
open OriginalCenteredReturnWitness (index)
open OriginalOddForwardTransfer (At Unmerged)
open private combine from Collatz.Community.Ledger.OriginalCenteredPairAndTowerReturn
set_option Elab.async false
set_option maxRecDepth 22000

abbrev Previous := OriginalOddForwardResidual.Residual
def Centered (u : ℕ) : Prop := ∃ w, 0<w ∧ u=label 9 w
def Residual (u : ℕ) : Prop := Previous u ∧ ¬Centered u

theorem previous {u : ℕ} (cls : u%144=10) (apart : Unmerged u) : Previous u := by
  have noFree : ¬ForwardFreeHalving.FreeHalf u := by
    rintro ⟨a,m,hm,phase,eqn⟩
    cases a with
    | zero => simp only [pow_zero,Nat.one_mul] at eqn phase;omega
    | succ a =>
      rw [pow_succ] at eqn
      have div : 4∣u := ⟨2^a*m,by rw [eqn];ring⟩
      omega
  have noOdd : ¬OriginalOddForwardResidual.OddHalf u := by
    rintro ⟨v,_,outer,_⟩
    omega
  exact ⟨⟨⟨by omega,by omega,apart⟩,noFree⟩,noOdd⟩

private theorem smaller {w : ℕ} (pos : 0<w) : label 8 w<label 9 w := by
  have up:=positive (by decide : 0<9) pos
  dsimp only [label,stride,center] at up ⊢
  omega

private theorem before {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {u : ℕ} (up : 0<u) (ih : ∀ v<u, 0<v → At P v) (outside : ¬Previous u) : At P u := by
  by_cases three : 3∣u
  · obtain ⟨q,eqn⟩:=three
    have qp : 0<q := by omega
    rw [eqn]
    exact (ForwardThreeTransfer.three_iff inv q qp).mpr (ih (2*q) (by omega) (by omega))
  by_cases apart : Unmerged u
  · by_cases free : ForwardFreeHalving.FreeHalf u
    · obtain ⟨a,m,hm,phase,eqn⟩:=free
      have pos : 0 < 2^a*m := Nat.mul_pos (pow_pos (by decide) a) (by omega)
      rw [eqn]
      exact (ForwardFreeHalving.rule_iff_half inv hm phase).mpr (ih _ (by omega) pos)
    by_cases odd : OriginalOddForwardResidual.OddHalf u
    · obtain ⟨v,vp,eqn,i,j,hit⟩:=odd
      exact (hit.forward inv).mpr (ih v (by omega) vp)
    exact (outside ⟨⟨⟨up,three,apart⟩,free⟩,odd⟩).elim
  · unfold Unmerged at apart
    push Not at apart
    obtain ⟨t,hit⟩:=apart
    exact (ForwardOnE.merge_iff inv u t hit).mp

/-- A new strictly decreasing move may leave the old residual. The
ordinary predecessor rules are included in the same strong induction. -/
theorem forward_on_previous_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ u, Previous u → At P u) ↔ ∀ u, Residual u → At P u := by
  constructor
  · exact fun rule u h => rule u h.1
  · intro rule
    have allPositive (u : ℕ) : 0<u → At P u := by
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro up
        by_cases old : Previous u
        · by_cases here : Centered u
          · obtain ⟨w,wp,outer⟩:=here
            have less : label 8 w < u := by rw [outer];exact smaller wp
            rw [outer]
            exact ((one wp).forward inv).mpr (ih _ less (positive (by decide) wp))
          · exact rule u ⟨old,here⟩
        · exact before inv up ih old
    exact fun u h => allPositive u h.1.1.1

theorem collatz_iff :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ u, Residual u → At ReachesOne u :=
  OriginalOddForwardResidual.collatz_iff.trans
    (forward_on_previous_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)

private theorem edge {h : ℕ} (early : h<128) :
    ∃ w, 0<w ∧ 9∣w ∧ index h=label 9 w ∧ index (h+1)=label 8 w := by
  let q:=8^h*9^(127-h)
  have qp : 0<q := by dsimp only [q];positivity
  refine ⟨q*153,by positivity,⟨q*17,by ring⟩,?_,?_⟩
  · unfold index
    rw [←combine 9 q 153,show 128-h=(127-h)+1 by omega,pow_succ]
    exact congrArg (fun z => label z 153) (by dsimp only [q];ring)
  · unfold index
    rw [←combine 8 q 153,show 128-(h+1)=127-h by omega,pow_succ]
    exact congrArg (fun z => label z 153) (by dsimp only [q];ring)

theorem old_chain {h : ℕ} (inside : h≤128) : Previous (index h) :=
  previous (profile (q:=8^h*9^(128-h)) (by positivity) (by decide : 0<153) (by decide))
    (OriginalCenteredReturnWitness.unmerged inside)

/-- Every one of the 128 old-residual parents has a three-step return
to its strictly smaller successor. -/
theorem removes {h : ℕ} (inside : h<128) :
    Previous (index h) ∧ ¬Residual (index h) ∧ index (h+1) < index h ∧
      Return (index h) (index (h+1)) 3 := by
  obtain ⟨w,wp,nine,here,next⟩:=edge inside
  refine ⟨old_chain inside.le,fun r => r.2 ⟨w,wp,here⟩,?_⟩
  rw [here,next]
  exact ⟨smaller wp,one wp⟩

def lastChild := label (8^129) 17
def terminal := 2*(lastChild/3)

private theorem last_edge : Centered (index 128) ∧ Return (index 128) lastChild 3 := by
  have first : index 128=label 9 (8^128*17) := by decide +kernel
  have last : lastChild=label 8 (8^128*17) := by decide +kernel
  exact ⟨⟨_,by positivity,first⟩,by rw [first,last];exact one (by positivity)⟩

theorem last_removed : Previous (index 128) ∧ ¬Residual (index 128) ∧
    lastChild < index 128 ∧ 3∣lastChild ∧ terminal < lastChild :=
  ⟨old_chain le_rfl,fun h => h.2 last_edge.1,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem terminal_unmerged : Unmerged terminal := by
  have child:=last_edge.2.unmerged.mp (OriginalCenteredReturnWitness.unmerged le_rfl)
  have hit : OriginalOddForwardTransfer.Link terminal lastChild 0 0 := by
    constructor <;> decide +kernel
  exact hit.unmerged.mpr child

/-- One further centered step and a three-to-two step reach a genuine
member of the new residual. -/
theorem end_residual : Residual terminal := by
  have cls : terminal%144=140 := by decide +kernel
  have noFree : ¬ForwardFreeHalving.FreeHalf terminal := by
    rintro ⟨a,m,hm,phase,eqn⟩
    cases a with
    | zero => simp only [pow_zero,Nat.one_mul] at eqn phase;omega
    | succ a =>
      cases a with
      | zero => norm_num at eqn phase;omega
      | succ a =>
        have div : 8∣terminal := ⟨2^a*m,by rw [eqn,pow_succ,pow_succ];ring⟩
        omega
  refine ⟨⟨⟨⟨by omega,by omega,terminal_unmerged⟩,noFree⟩,?_⟩,?_⟩
  · rintro ⟨v,_,eqn,_⟩;omega
  · rintro ⟨w,wp,eqn⟩
    have pos:=positive (by decide : 0<9) wp
    have nine : 9∣terminal+center := by
      use stride*w
      rw [eqn];unfold label at pos ⊢
      rw [Nat.sub_add_cancel (by omega),Nat.mul_assoc]
    exact (by decide +kernel : ¬9∣terminal+center) nine

#print axioms collatz_iff
#print axioms removes
#print axioms last_removed
#print axioms end_residual
end CollatzConjecture.OriginalCenteredForwardResidual
