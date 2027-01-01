import Collatz.Community.Ledger.OneFamilySparsePaperGaps
import Mathlib.Data.Finset.Range

namespace CollatzConjecture.OneFamilySparseRelativeSection
open OneFamilyChainEndToEnd (V S_mod_nine)
open OneFamilySparseBuyerReturn (Defect)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)

/-- Either order is allowed, at absolute distance at most K. -/
def Adj (K x y : ℕ) : Prop := x ≤ y + K ∧ y ≤ x + K

/-- A finite path from the fixed seed through genuine defects of the same predicate. -/
inductive Reach (P : ℕ → Prop) (K b : ℕ) : ℕ → Prop
  | seed : Defect P b → Reach P K b b
  | step {x y} : Reach P K b x → Defect P y → Adj K x y → Reach P K b y

theorem defect {P K b y} (h : Reach P K b y) : Defect P y := by
  cases h with
  | seed h => exact h
  | step _ h _ => exact h

/-- Every reachable defect lies in the seed's relative price window. -/
def Window (K W : ℕ) : Prop := ∀ (P : ℕ → Prop) b, S b →
    TriplingAgreementBelowWith V P b → ∀ y, Reach P K b y → b ≤ y ∧ y < b + W

theorem window (K : ℕ) : ∃ W : ℕ, 0 < W ∧ Window K W := by
  obtain ⟨a,d,dp,off⟩ := OneFamilySparsePaperGaps.periodic K
  refine ⟨a+d,by omega,?_⟩
  intro P b sb below y reach
  have dy := defect reach
  have first : b ≤ y := by
    by_contra! before
    have earlier : V y < V b := by
      rw [show V y = y from rank_at_sparse dy.2.1, show V b = b from rank_at_sparse sb]
      exact before
    exact dy.2.2 (below y dy.1 (S_mod_nine dy.2.1) earlier)
  let L := a + d*(b/d+1)
  have div := Nat.mod_add_div b d
  have rem := Nat.mod_lt b dp
  have bounds : b < L ∧ L ≤ b + (a+d) := by
    dsimp only [L]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have stop : ∀ z, Reach P K b z → z < L := by
    intro z path
    induction path with
    | seed _ => exact bounds.1
    | @step x z _ hz near ih =>
      by_contra! atLeast
      have rsmall : z-L ≤ K := by have := near.2; omega
      have forbidden := off (b/d+1) (z-L) rsmall
      change ¬ S (L+(z-L)) at forbidden
      exact forbidden (by simpa only [Nat.add_sub_of_le atLeast] using hz.2.1)
  exact ⟨first, (stop _ reach).trans_le bounds.2⟩

/-- At a failed seed with its original Below, each finite set of reachable defects
in the window which contains the seed has an adjacent genuine defect outside it. -/
def Escape (K W : ℕ) : Prop := ∀ (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ b, 0 < b → S b → Residual4 b → TriplingAgreementBelowWith V P b → ¬ Q P b →
    ∀ F : Finset ℕ, b ∈ F → (∀ x ∈ F, b ≤ x ∧ x < b+W ∧ Reach P K b x) →
    ∃ x ∈ F, ∃ y, y ∉ F ∧ Defect P y ∧ Adj K x y

theorem iff_step (K W : ℕ) (win : Window K W) : StepOn Residual4 ↔ Escape K W := by
  constructor
  · intro step P inv b bp sb res below bad
    exact (bad (step P inv b bp sb res below)).elim
  · classical
    intro escape P inv b bp sb res below
    by_contra bad
    let F := (Finset.range (b+W)).filter (fun x => Reach P K b x)
    have members (x : ℕ) : x ∈ F ↔ Reach P K b x := by
      constructor
      · intro mem
        exact (Finset.mem_filter.mp mem).2
      · intro path
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (win P b sb below x path).2,path⟩
    have bmem : b ∈ F := (members b).mpr (.seed ⟨bp,sb,bad⟩)
    obtain ⟨x, xm, y, outside, yd, close⟩ := escape P inv b bp sb res below bad F bmem (by
      intro x mem
      have path := (members x).mp mem
      have bounds := win P b sb below x path
      exact ⟨bounds.1,bounds.2,path⟩)
    exact outside ((members y).mpr (.step ((members x).mp xm) yd close))

/-- Every fixed finite jump bound admits a uniform relative finite criterion for
both the original residual step and ordinary convergence. -/
theorem section_iff (K : ℕ) : ∃ W : ℕ, 0 < W ∧ Window K W ∧
    (StepOn Residual4 ↔ Escape K W) ∧ ((∀ n, 0 < n → ReachesOne n) ↔ Escape K W) := by
  obtain ⟨W,pos,win⟩ := window K
  have eqn := iff_step K W win
  exact ⟨W,pos,win,eqn,TriplingFullHorizonResidual.r4_iff_collatz.trans eqn⟩

#print axioms defect
#print axioms window
#print axioms iff_step
#print axioms section_iff
end CollatzConjecture.OneFamilySparseRelativeSection
