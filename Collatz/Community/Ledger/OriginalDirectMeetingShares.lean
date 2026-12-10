import Collatz.Community.Ledger.OriginalSourceShareTransfer
import Collatz.Community.Ledger.BalancedTailTransplant

/-!
# Relative shares of ordinary meetings with a prescribed terminal address

A surviving source can be moved to a specified ternary class while copying
its low binary digits. If that terminal address yields a genuine original
sparse parent and can be recovered from its ordinary iterate, the resulting
parents occupy a positive lower relative share of S at all large cutoffs.
The coefficient and the finite exceptional range are explicit.
-/

namespace CollatzConjecture.OriginalDirectMeetingShares

open Function
open TriplingOneFamilySparseRequests (drops)
open TriplingMersenneSupport (S)
open OriginalSourceShareTransfer (sites funded Transfer)
open BalancedTailTransplant (Chart)

def address (J b : ℕ) := shortcutStep^[J] b
def scale (J Q b : ℕ) := ((address J b+1)/Q).log2

private theorem size_eq {n : ℕ} (np : 0 < n) : Nat.size n=n.log2+1 := by
  have bot := Nat.lt_size.mpr ((Nat.le_log2 np.ne').mp (le_rfl : n.log2 ≤ n.log2))
  have top := Nat.size_le.mpr ((Nat.log2_lt np.ne').mp (Nat.lt_succ_self n.log2))
  omega

/-- The terminal chart supplies a sparse parent and records the terminal
as one original ordinary iterate. F can impose the other arm's clock and
any further properties verified by the construction. -/
def ChartFamily (F : ℕ→Prop) (J Q a T₀ : ℕ) : Prop :=
  ∀ n h t : ℕ, Chart Q a n h t → T₀ ≤ t → drops n (Nat.size n) n=false →
    ∃ b : ℕ, 0 < b ∧ S b ∧ F b ∧ b ≤ t ∧ shortcutStep^[J] b=t-1

theorem of_chart {F : ℕ→Prop} {J Q a T₀ : ℕ} (qp : 0 < Q) (odd : Q.Coprime 2)
    (family : ChartFamily F J Q a T₀) :
    Transfer F (10*Q) (max (10*Q) (20*T₀)) (scale J Q) (address J) := by
  intro n large live
  have ln := (le_max_left (10*Q) (20*T₀)).trans large
  have lt := (le_max_right (10*Q) (20*T₀)).trans large
  have np : 0 < n := by omega
  obtain ⟨h,t,ch⟩ := BalancedTailTransplant.exists_chart qp odd ln a
  have placed := ch.placement
  have tp : 0 < t := by omega
  obtain ⟨b,bp,sb,good,cap,hit⟩ := family n h t ch (by omega) (by rwa [size_eq np])
  have addr : address J b=t-1 := hit
  have clk : scale J Q b=h := by
    unfold scale
    rw [addr,Nat.sub_add_cancel tp,ch.scale qp]
  refine ⟨b,bp,sb,good,by omega,?_,?_,?_⟩
  · rw [clk];exact ch.source_lo
  · rw [clk,show 2*(10*Q)=20*Q by ring];exact ch.source_hi
  · rw [clk,addr];exact ch.binary.symm

/-- Every sufficiently large cutoff uses the literal original S as
denominator. The sharper finite form has one additive constant. -/
theorem chart_relative_share {F : ℕ→Prop} {J Q a T₀ : ℕ} (qp : 0 < Q) (odd : Q.Coprime 2)
    (family : ChartFamily F J Q a T₀) :
    (∀ Y, 51208120046 ≤ Y → (sites Y).card ≤ 
      18822*(max (10*Q) (20*T₀))+(188220*Q)*(funded F Y).card) ∧
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, (sites Y).card ≤ (376440*Q)*(funded F Y).card := by
  have tr := of_chart qp odd family
  constructor
  · intro Y large
    have bound := OriginalSourceShareTransfer.original_count tr Y large
    simpa only [show 18822*(10*Q)=188220*Q by ring] using bound
  · have bound := OriginalSourceShareTransfer.eventual_share tr
    simpa only [show 37644*(10*Q)=376440*Q by ring] using bound

def MeetsAt (J b : ℕ) : Prop := shortcutStep^[J] b=shortcutStep^[J] (9*b-1)

/-- These are the literal prefix requirements for a balanced-word
construction. The source may have an arbitrary ordinary parity suffix. -/
def BalancedPrefix (F : ℕ→Prop) (J M Q a T₀ : ℕ) : Prop :=
  ∀ t : ℕ, T₀ ≤ t → t ≡ a [MOD Q] → ∃ b X : ℕ,
    0 < b ∧ b ≤ t ∧ F b ∧ 8192*X < t ∧
    (∀ i ≤ M+16, X ≤ shortcutStep^[i] X) ∧ shortcutStep^[M+16] X=t-1 ∧
    (drops X (Nat.size X) X=false → S b) ∧
    shortcutStep^[J] b=t-1 ∧ shortcutStep^[J] (9*b-1)=t-1

/-- Any verified balanced prefix satisfying the indicated numerical
tariff admits the entire transplanted live population as terminal inputs. -/
theorem balanced_chart {F : ℕ→Prop} {J M Q a T₀ : ℕ} (lo : 2 ≤ Q) (hi : Q < 2^(M+38))
    (pref : BalancedPrefix F J M Q a T₀) :
    ChartFamily (fun b => F b ∧ MeetsAt J b) J Q a T₀ := by
  intro n h t ch cut live
  obtain ⟨b,X,bp,cap,good,space,head,endpoint,source,l,r⟩ := pref t cut ch.ternary
  have stays := BalancedTailTransplant.complete_source ch lo hi space live head endpoint
  exact ⟨b,bp,source stays,⟨good,l.trans r.symm⟩,cap,l⟩

#print axioms chart_relative_share
#print axioms balanced_chart

end CollatzConjecture.OriginalDirectMeetingShares
