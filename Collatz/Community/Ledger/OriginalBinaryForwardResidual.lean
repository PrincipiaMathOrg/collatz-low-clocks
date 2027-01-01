import Collatz.Community.Ledger.OriginalCenteredBinaryPartners
import Collatz.Community.Ledger.OriginalCenteredForwardResidual

/-! # Two explicit binary classes with a common smaller directed index

The second class contains the terminal of the 129-index example.
The return consumes no ternary digit from either class.
-/
namespace CollatzConjecture.OriginalBinaryForwardResidual

open OriginalCenteredPairAndTowerReturn (center stride label)
open OriginalCenteredForwardResidual (Previous terminal lastChild)
open OriginalCenteredBinaryPartners
open OriginalOddForwardTransfer (At Unmerged)
open OriginalSinglePairReduction (Invariant)
open private before from Collatz.Community.Ledger.OriginalCenteredForwardResidual
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 350000

def Binary (u : ℕ) : Prop :=
  ∃ w, 0<w ∧ (u=source w ∨ ∃ q, 0<q ∧ u=2*q ∧ source w=3*q)

def Residual (u : ℕ) : Prop := Previous u ∧ ¬Binary u

private theorem mass {w : ℕ} (wp : 0<w) : source w+center=stride*w := by
  dsimp only [source,ray,Nat.mul_one]
  apply Nat.sub_add_cancel
  exact (by decide : center ≤ stride).trans (Nat.le_mul_of_pos_right _ wp)

private theorem factor_two (w : ℕ) : 2^74*w=2*(stride*w) := by
  rw [←Nat.mul_assoc]
  rfl

private theorem even_of_three {n v k : ℕ} (eqn : 3*n+2*k=2*v) : 2∣n := by omega

theorem binary_iff {u : ℕ} (up : 0<u) :
    Binary u ↔ 2^73∣u+center ∨ 2^74∣3*u+2*center := by
  constructor
  · rintro ⟨w,wp,here|⟨q,_,here,outer⟩⟩
    · exact .inl ⟨w,by rw [here];exact mass wp⟩
    · apply Or.inr
      refine ⟨w,?_⟩
      have old:=mass wp
      rw [outer] at old
      rw [here,show 3*(2*q)+2*center=2*(3*q+center) by ring,old]
      exact (factor_two w).symm
  · rintro (⟨w,e⟩|⟨w,e⟩)
    · have wp : 0<w := by by_contra! z;rw [show w=0 by omega,Nat.mul_zero] at e;omega
      change u+center=stride*w at e
      exact ⟨w,wp,.inl (Nat.add_right_cancel (e.trans (mass wp).symm))⟩
    · have doubled:=e.trans (factor_two w)
      obtain ⟨q,form⟩:=even_of_three doubled
      have wp : 0<w := by
        by_contra! zero
        rw [show w=0 by omega,Nat.mul_zero] at doubled
        omega
      have half : 3*q+center=stride*w := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
        rw [form] at doubled
        exact (by ring : 2*(3*q+center)=3*(2*q)+2*center).trans doubled
      exact ⟨w,wp,.inr ⟨q,by omega,form,by have := mass wp;omega⟩⟩

/-- Strong induction permits any further collection of actual ordinary
links to smaller positive indices, including when a child falls outside
the previous residual. -/
theorem erase {P : ℕ→Prop} (inv : Invariant P) (cases : ℕ→Prop)
    (move : ∀ u, cases u → ∃ v, 0<v ∧ v<u ∧ (At P v → At P u)) :
    (∀ u, Previous u → At P u) ↔ ∀ u, Previous u ∧ ¬cases u → At P u := by
  constructor
  · exact fun h u hu => h u hu.1
  · intro rule
    have allPositive (u : ℕ) : 0<u → At P u := by
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro up
        by_cases old : Previous u
        · by_cases inside : cases u
          · obtain ⟨v,vp,lt,send⟩:=move u inside
            exact send (ih v lt vp)
          · exact rule u ⟨old,inside⟩
        · exact before inv up ih old
    exact fun u h => allPositive u h.1.1.1

theorem smaller {u : ℕ} (here : Binary u) :
    ∃ v, 0<v ∧ 14563*v<u ∧ ∃ p, Links u v p 57 := by
  obtain ⟨w,wp,outer|⟨q,qp,outer,eqn⟩⟩:=here
  · refine ⟨tower w,(cheaper wp).1,?_,73,?_⟩
    · rw [outer];have bound:=(cheaper wp).2.1;omega
    · rw [outer];exact direct wp
  · exact ⟨tower w,(cheaper wp).1,by rw [outer];exact pulled_cheaper wp eqn,
      74,by rw [outer];exact pulled wp qp eqn⟩

theorem collatz_iff :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ u, Residual u → At ReachesOne u := by
  refine OriginalOddForwardResidual.collatz_iff.trans (erase
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant Binary ?_)
  intro u cu
  obtain ⟨v,vp,less,p,hit⟩:=smaller cu
  exact ⟨v,vp,by omega,(hit.forward OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).mpr⟩

theorem subset {u : ℕ} (h : Residual u) : OriginalCenteredForwardResidual.Residual u := by
  refine ⟨h.1,?_⟩
  rintro ⟨w,wp,eqn⟩
  apply h.2
  refine ⟨9*w,by positivity,.inl ?_⟩
  rw [eqn];unfold label source ray
  have e : 9*stride*w=2^73*1*(9*w) := by ring
  rw [e]

abbrev cofactor : ℕ := 8^129*17
def child := tower cofactor

/-- The first terminal is in the preceding residual. The uniform binary
rule reduces it to a new unmerged index at less than 1/14563 of its size. -/
theorem terminal_step : OriginalCenteredForwardResidual.Residual terminal ∧
    ¬Residual terminal ∧ 0<child ∧ 14563*child<terminal ∧ Links terminal child 74 57 := by
  let q:=lastChild/3
  have qp : 0<q := by decide +kernel
  have wp : 0<cofactor := by decide +kernel
  have eqn : source cofactor=3*q := by decide +kernel
  have form : terminal=2*q := rfl
  have entry : Binary terminal := ⟨cofactor,wp,.inr ⟨q,qp,form,eqn⟩⟩
  exact ⟨OriginalCenteredForwardResidual.end_residual,fun h => h.2 entry,
    (cheaper wp).1,pulled_cheaper wp eqn,pulled wp qp eqn⟩

theorem child_residual : Residual child := by
  have cls : child%144=74 := by decide +kernel
  have unmerged : Unmerged child := terminal_step.2.2.2.2.unmerged.mp terminal_step.1.1.1.1.2.2
  have noFree : ¬ForwardFreeHalving.FreeHalf child := by
    rintro ⟨a,m,hm,phase,eqn⟩
    cases a with
    | zero => simp only [pow_zero,Nat.one_mul] at eqn phase;omega
    | succ a =>
      have div : 4∣child := ⟨2^a*m,by rw [eqn,pow_succ];ring⟩
      omega
  refine ⟨⟨⟨⟨by omega,by omega,unmerged⟩,noFree⟩,?_⟩,?_⟩
  · rintro ⟨v,_,eqn,_⟩;omega
  · exact (binary_iff (by omega : 0<child)).not.mpr (by decide +kernel)

#print axioms binary_iff
#print axioms collatz_iff
#print axioms terminal_step
#print axioms child_residual
end CollatzConjecture.OriginalBinaryForwardResidual
