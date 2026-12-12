import Collatz.Community.Ledger.TranslatedHelperPatterns
import Collatz.Community.Ledger.EvenHelperScarcity
import Collatz.Community.Ledger.HeightThreeNormalForm

namespace CollatzConjecture.HeightThreeOuterWallet
open Function Finset HeightThreeNormalForm EvenCoverParentDensity EvenCoverActualParent WholeParentPowerBlocks
open TriplingNineStackedThree

def cap (i : ℕ) := 196609*(source i/4)

/-- Literal even callbacks left after either a strict original-rank descent
or the two-endpoint/contact purchase at the outer caller. -/
def residual (B X : ℕ) : Finset ℕ :=
  (range X).filter fun c => c%288=10 ∧ W B≤W c ∧ Accepted c ≠ true

def outstanding (i : ℕ) := residual (source i) (cap i)

theorem two (i : ℕ) : shortcutStep^[2] (source i)=source i/4 := by
  have eq : source i=244+2^2*(144*i) := by unfold source;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[2] 244=61 by decide,
    show shortcutSlope 2 244=1 by decide]
  omega

theorem room (i : ℕ) : cap i < W (source i) := by
  rw [HeightThreeNormalForm.price]
  unfold cap source
  omega

theorem residual_count {B X : ℕ} (large : cutoff≤X) :
    (residual B X).card^20 ≤ constant*X^19 := by
  apply EvenHelperScarcity.subset large
  intro c hc
  obtain ⟨mem,phase,_rank,off⟩:=mem_filter.mp hc
  exact ⟨by omega,(mem_range.mp mem).le,off⟩

theorem count {i : ℕ} (large : cutoff≤cap i) :
    (outstanding i).card^20 ≤ constant*(cap i)^19 :=
  residual_count large

/-- The even-index cover can spend from one outer parent on EVERY n≤N,
after checking just the overpriced, unaccepted callbacks. -/
theorem funded {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (B N : ℕ) (room : 196609*N≤W B+2) (below : TriplingAgreementBelowWith W P B)
    (unpaid : ∀ c∈residual B (196609*N), P c ↔ P (9*c-1))
    {n : ℕ} (pos : 0<n) (limit : n≤N) : P n ↔ P 1 := by
  apply EvenCoverCert.invariant_below_of_low0 inv N _ n pos limit
  intro k inside
  let c:=10+288*k
  change c<196609*N at inside
  change P c ↔ P (9*c-1)
  by_cases cheap : W c<W B
  · exact below c (by dsimp [c];omega) (by dsimp [c];omega) cheap
  by_cases paid : Accepted c=true
  · exact TranslatedHelperPatterns.spend inv paid (by omega) below
  exact unpaid c (mem_filter.mpr ⟨mem_range.mpr inside,by dsimp [c];omega,by omega,paid⟩)

private theorem label {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- Every accepted helper in the full even-cover interval is paid at this
original height-three parent, irrespective of its individual rank. -/
theorem accepted_helper {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (i c : ℕ) (inside : c<cap i) (paid : Accepted c=true)
    (below : TriplingAgreementBelowWith W P (source i)) : P c ↔ P (9*c-1) :=
  TranslatedHelperPatterns.spend inv paid (by have :=room i;omega) below

theorem lower {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (i : ℕ) (below : TriplingAgreementBelowWith W P (source i))
    (unpaid : ∀ c∈outstanding i, P c ↔ P (9*c-1)) : P (source i) ↔ P 1 := by
  have shift:=label inv 2 (source i)
  rw [two] at shift
  apply shift.trans
  have pos : 0<source i/4 := by unfold source;omega
  exact funded inv (source i) (source i/4) (by have :=room i;unfold cap at this;omega)
    below unpaid pos le_rfl

/-- Both arms may use different clocks and the same bounded residual list
at the actual outer rank, regardless of their literal helper ranks. -/
theorem both {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (B N l r : ℕ)
    (room : 196609*N≤W B+2) (below : TriplingAgreementBelowWith W P B)
    (unpaid : ∀ c∈residual B (196609*N), P c ↔ P (9*c-1))
    (lo : 0<shortcutStep^[l] B ∧ shortcutStep^[l] B≤N)
    (hi : 0<shortcutStep^[r] (9*B-1) ∧ shortcutStep^[r] (9*B-1)≤N) :
    P B ↔ P (9*B-1) := by
  have left:=funded inv B N room below unpaid lo.1 lo.2
  have right:=funded inv B N room below unpaid hi.1 hi.2
  exact ((label inv l B).trans left).trans ((label inv r (9*B-1)).trans right).symm

#print axioms funded
#print axioms count
#print axioms accepted_helper
#print axioms lower
#print axioms both
end CollatzConjecture.HeightThreeOuterWallet
