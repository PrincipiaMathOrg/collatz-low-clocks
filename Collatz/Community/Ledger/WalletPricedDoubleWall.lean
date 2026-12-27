import Collatz.Community.Ledger.WalletDoublePhaseWall
import Collatz.Community.Ledger.WalletOwnerPositiveWindow
namespace CollatzConjecture.WalletPricedDoubleWall
open WalletDyadicSourceClassification (owner terminal)
open WalletDoublePhaseWall (point)
open Row314CommonRank (Paid parent)
open Row314BatchRetainedShield (stock)
open Row314ResidualBuyerRank (Source)
open RayFortyClass1841 (Mark)
local notation "T" =>shortcutStep
private theorem low : T^[204] (owner 4)=1:=by decide +kernel
private theorem high : T^[177] (9*owner 4-1)=1:=by decide +kernel
private theorem shape (k : ℕ) :
    point k=WalletOwnerPositiveWindow.point 4 204 177 (57*2^8*2^(2*k)) :=by
  unfold point WalletOwnerPositiveWindow.point WalletOwnerPositiveWindow.depth
  rw [pow_add];norm_num;ring

theorem payment (k h : ℕ) (addr : parent h=owner (point k)) : Paid stock h :=
  WalletOwnerPositiveWindow.purchased low high _ h (by rw [←shape];exact addr)
theorem unmarked (extra : ℕ→Prop) (k : ℕ) : ¬Mark extra (terminal (point k)) :=by
  rw [shape];exact WalletOwnerPositiveWindow.unmarked low high extra _
theorem no_source (k g : ℕ) (addr : parent g=terminal (point k)) : ¬Source g :=
  WalletOwnerPositiveWindow.no_source low high _ (by rw [←shape];exact addr)

/-- For every padding the same original-wallet purchase pays an unbounded family
whose two physical arm pairs both resist every same-clock test throughout that
padding beyond the larger terminal's complete binary-size horizon. -/
theorem strict (padding lower : ℕ) : ∃ k ≥ lower,
    (∀ h,parent h=owner (point k) → Paid stock h) ∧
    (∀ extra,¬Mark extra (terminal (point k))) ∧
    (∀ g,parent g=terminal (point k) → ¬Source g) ∧
    ∀ j ≤ max 768 (9*terminal (point k)-1).log2 + padding,
      T^[j] (owner (point k))≠T^[j] (9*owner (point k)-1) ∧
      T^[j] (terminal (point k))≠T^[j] (9*terminal (point k)-1) :=by
  obtain ⟨k,ge,wall⟩:=WalletDoublePhaseWall.cofinal padding lower
  exact ⟨k,ge,payment k,fun extra=>unmarked extra k,no_source k,wall⟩
#print axioms strict
end CollatzConjecture.WalletPricedDoubleWall
