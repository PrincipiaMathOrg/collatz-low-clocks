import Collatz.Community.Ledger.WalletOddDepthGrowth
import Collatz.Community.Ledger.WalletOddBudgetHoles
import Collatz.Community.Ledger.WalletSparseDiscounts
import Collatz.Community.Ledger.OriginalSourceDisjoint
namespace CollatzConjecture.WalletSourceOddBudget
open PairedWalk (Sparse)
open WalletOddBudgetSparse (Back)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)

def arm (up : Bool) (h : ℕ) := if up then 9*parent h-1 else parent h
def S (up : Bool) (b : ℕ) := ∃ h,Source h ∧ b=arm up h

theorem thin (up : Bool) : Sparse (S up) :=by
  cases up with
  | false =>
    apply (WalletSparseDiscounts.source_sparse.affine_image 82 288 (by decide)).subset
    rintro n ⟨h,src,rfl⟩
    exact ⟨h,src,rfl⟩
  | true =>
    apply (WalletSparseDiscounts.source_sparse.affine_image 737 2592 (by decide)).subset
    rintro n ⟨h,src,rfl⟩
    exact ⟨h,src,by simp [arm,parent] <;> omega⟩

theorem unit (up : Bool) (h : ℕ) : ¬3∣arm up h :=by cases up <;> simp [arm,parent] <;> omega
theorem fixed (up : Bool) (q : ℕ) : Sparse (Back (S up) (fun _=>q)) :=
  WalletOddBudgetSparse.fixed (thin up) q

theorem holes (up : Bool) (q t : ℕ) :
    ∃ i<2^(q+2),¬Back (S up) (fun _=>q) (t+i) :=by
  apply WalletOddBudgetHoles.gaps
  rintro n ⟨h,_,rfl⟩
  cases up <;> simp [arm,parent] <;> omega

theorem sparse_iff (up : Bool) (Q : ℕ→ℕ) (late : ∀ q,∃ B,∀ n,B≤n→q≤Q n) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Sparse (Back (S up) Q) :=by
  rw [OriginalSourceDisjoint.empty_iff]
  constructor
  · intro empty
    apply PairedWalk.Sparse.empty.subset
    rintro n ⟨d,⟨h,src,_⟩,_⟩
    exact empty h src
  · intro rare h src
    exact WalletOddDepthGrowth.nonnull (S:=S up) ⟨h,src,rfl⟩ (unit up h) Q late rare

theorem gaps_iff (up : Bool) (Q : ℕ→ℕ) (late : ∀ q,∃ B,∀ n,B≤n→q≤Q n) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ L H,∀ t,H≤t → ∃ i≤L,¬Back (S up) Q (t+i) :=by
  rw [OriginalSourceDisjoint.empty_iff]
  constructor
  · intro empty
    refine ⟨0,0,fun t _=>⟨0,le_rfl,?_⟩⟩
    rintro ⟨d,⟨h,src,_⟩,_⟩
    exact empty h src
  · rintro ⟨L,H,missing⟩ h src
    obtain ⟨t,tb,_,full⟩:=WalletOddDepthGrowth.full (S:=S up)
      ⟨h,src,rfl⟩ (unit up h) Q late L 1 0 H (by decide)
    obtain ⟨i,il,miss⟩:=missing t tb
    exact miss (full i il)

#print axioms fixed
#print axioms holes
#print axioms sparse_iff
#print axioms gaps_iff
end CollatzConjecture.WalletSourceOddBudget
