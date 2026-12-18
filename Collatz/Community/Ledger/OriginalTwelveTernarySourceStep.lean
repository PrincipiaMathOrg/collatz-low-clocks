import Collatz.Community.Ledger.OriginalPrimitiveRankOwnership
import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
import Collatz.Community.Ledger.TauRankReduction

/-! # The unrestricted twelve-step ternary source partner

The return word from Fable's observation uses only B=28 modulo 2187.
On the first two primitive ownership classes the least-source induction
therefore closes using the raw source of C=26+2048t.
-/
namespace CollatzConjecture.OriginalTwelveTernarySourceStep

open Function
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open TriplingMersenneSupport (S paperRequests)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper Q)
local notation "T" => shortcutStep
set_option Elab.async false

def outer (t : ℕ) := 28+2187*t
def child (t : ℕ) := 26+2048*t

theorem return_word (t : ℕ) : T^[12] (rowSource (child t))=T (rowSource (outer t)) := by
  have low : rowSource (child t)=103+2^12*(2*t) := by unfold rowSource child;omega
  have high : rowSource (outer t)=111+2^1*(4374*t) := by unfold rowSource outer;omega
  change T^[12] (rowSource (child t))=T^[1] (rowSource (outer t))
  rw [low,high,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[12] 103=T^[1] 111 by decide +kernel,
    show shortcutSlope 12 103=6561 by decide +kernel,show shortcutSlope 1 111=3 by decide]
  ring

theorem upper_return (t : ℕ) : T^[11] (upper (child t))=upper (outer t) := by
  rw [←OriginalRowZeroInheritedCallback.source_upper,←iterate_add_apply,
    show 11+2=1+12 by decide,iterate_add_apply,return_word,←OriginalRowZeroInheritedCallback.source_upper]
  rfl

theorem partners {B : ℕ} (ternary : B%2187=28) :
    ∃ y>0, y<rowSource B ∧ T^[12] y=T (rowSource B) := by
  let t:=B/2187
  have eqn : B=outer t := by unfold outer;dsimp only [t];omega
  refine ⟨rowSource (child t),?_,?_,eqn ▸ return_word t⟩
  · unfold rowSource child;omega
  · rw [eqn];unfold rowSource child outer;omega

theorem at_rank {B K : ℕ} (ternary : B%2187=28) (sparse : S B)
    (owner : 4*B-1 ≤ LeastLiveSourceRank.tau Nat.size paperRequests B)
    (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests K)
    {A : ℕ→Prop} (inv : ∀ x,A x ↔ A (T x))
    (below : TriplingAgreementBelowWith (TauRankReduction.Vtau Nat.size paperRequests) A B) : Q A B := by
  obtain ⟨y,yp,small,hit⟩:=partners ternary
  have pos : 0<B := (by decide : 0<28).trans_le (ternary ▸ Nat.mod_le B 2187)
  exact TauRankReduction.step_tau_meeting (i:=1) (j:=12) raw bounds inv pos sparse yp small owner below hit.symm

/-- The two complete supported primitive residues need no lower-arm
alignment condition at the least-live-source rank. -/
theorem primitive {B K : ℕ}
    (phase : B ≡ 55659178 [MOD 573308928] ∨ B ≡ 529485850 [MOD 573308928]) (sparse : S B)
    (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests K)
    {A : ℕ→Prop} (inv : ∀ x,A x ↔ A (T x))
    (below : TriplingAgreementBelowWith (TauRankReduction.Vtau Nat.size paperRequests) A B) : Q A B := by
  have proof : OriginalPrimitiveRankOwnership.Class B := phase.elim Or.inl (fun h=>Or.inr (Or.inl h))
  have owned:=OriginalPrimitiveRankOwnership.tau_eq proof sparse
  have div : 2187∣573308928 := by decide
  apply at_rank (sparse:=sparse) (owner:=owned.ge) (raw:=raw) (bounds:=bounds) (inv:=inv) (below:=below)
  rcases phase with h|h
  · exact Eq.trans (h.of_dvd div) (by decide)
  · exact Eq.trans (h.of_dvd div) (by decide)

#print axioms return_word
#print axioms primitive
end CollatzConjecture.OriginalTwelveTernarySourceStep
