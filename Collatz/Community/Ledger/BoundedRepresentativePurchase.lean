import Collatz.Community.Ledger.IndependentParentFrontier
namespace CollatzConjecture.BoundedRepresentativePurchase
open Function Finset TriplingNineStackedThree EvenCoverActualParent EvenCoverParentDensity
open IndependentParentFrontier (Menu Refines Q)
open private by_size from Collatz.Community.Ledger.ScaledResidualRecursion
set_option maxHeartbeats 1200000

def Equivalent (n x : ℕ) : Prop :=
  ∀ {P : ℕ→Prop}, (∀ z,P z ↔ P (shortcutStep z)) → (P n ↔ P x)

def Supports (b N : ℕ) : Prop := ∃ x y, 0<x ∧ x≤N ∧ 0<y ∧ y≤N ∧ Equivalent b x ∧ Equivalent (9*b-1) y

def cut (F : Menu) (size : ℕ→ℕ) (b : ℕ) := (F b).filter fun d => d<196609*size b

theorem forward (n j : ℕ) : Equivalent n (shortcutStep^[j] n) := by
  intro P inv
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem subset {size : ℕ→ℕ} {F : Menu} {b : ℕ} (short : size b≤IndependentParentEndpoints.cap b) :
    cut F size b ⊆ IndependentParentFrontier.frontier F b := by
  intro n mem
  obtain ⟨m,h⟩:=mem_filter.mp mem
  exact mem_filter.mpr ⟨m,h.trans_le (Nat.mul_le_mul_left _ short)⟩

theorem bottom {size : ℕ→ℕ} {F : Menu} (paid : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (bot : Bottom b)
    (short : size b ≤ IndependentParentEndpoints.cap b) (supports : Supports b (size b))
    (outer : TriplingAgreementBelowWith W P b) (holes : ∀ d∈cut F size b, Q P d) : Q P b := by
  have capbound:=short.trans (IndependentParentFrontier.cap_le_top bot)
  obtain ⟨pb,_,_,total⟩:=ScaledOuterTrajectories.compact bot
  have floor:=ScaledOuterWallet.floor bot
  have room : 196609*size b ≤ 152*W b+2 := by omega
  have small (n : ℕ) (member : n∈HeightThreeOuterWallet.residual b (196609*size b)) : Q P n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨inside,row,dear,old⟩:=mem_filter.mp member
      have short:=mem_range.mp inside
      by_cases yes : ScaledResidualRecursion.smaller n=true
      · apply by_size inv yes
        intro k lt
        let e:=10+288*k
        change Q P e
        have before : e<n := lt
        by_cases cheap : W e<W b
        · exact outer e (by dsimp [e];omega) (by dsimp [e];omega) cheap
        by_cases direct : Accepted e=true
        · exact ScaledOuterWallet.spend inv direct (by omega) outer
        exact ih e before (mem_filter.mpr ⟨mem_range.mpr (before.trans short),by dsimp [e];omega,
          Nat.le_of_not_gt cheap,direct⟩)
      have previous : n∈ScaledResidualRecursion.frontier b :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),row,dear,old⟩,Bool.eq_false_iff.mpr yes⟩
      exact paid.2 inv outer previous (fun m => holes n (mem_filter.mpr ⟨m,short⟩))
  obtain ⟨x,y,px,sx,py,sy,lo,hi⟩:=supports
  exact ((lo inv).trans (ScaledOuterWallet.funded inv room outer small px sx)).trans
    ((hi inv).trans (ScaledOuterWallet.funded inv room outer small py sy)).symm

def guarded (root : ℕ→Bool) (F : Menu) (size : ℕ→ℕ) (b : ℕ) :=
  if root b then ∅ else cut F size b

theorem criterion {size : ℕ→ℕ} {F : Menu} (paid : Refines ScaledResidualRecursion.frontier F)
    (short : ∀ b, Bottom b → size b≤IndependentParentEndpoints.cap b)
    (supports : ∀ b, Bottom b → Supports b (size b)) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (root : ℕ→Bool)
    (payRoot : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → root b=true → Q P b) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈guarded root F size b,Q P d) := by
  constructor
  · intro all b bot outer d mem
    by_cases yes : root b=true
    · simp [guarded,yes] at mem
    have actual : d∈cut F size b := by simpa [guarded,yes] using mem
    exact (IndependentParentFrontier.criterion paid inv).mp all b bot outer d (subset (short b bot) actual)
  intro all
  apply (SeparateWalletCriterion.criterion inv).mpr
  have discharge (b : ℕ) (bot : Bottom b) (outer : TriplingAgreementBelowWith W P b) : Q P b := by
    by_cases yes : root b=true
    · exact payRoot b bot outer yes
    apply bottom paid inv bot (short b bot) (supports b bot) outer
    intro d mem
    exact all b bot outer d (by simpa [guarded,yes] using mem)
  exact ⟨fun _ _ _ => discharge _ (Or.inl (by omega)),fun _ _ _ => discharge _ (Or.inr (Or.inl (by omega))),
    fun _ _ _ => discharge _ (Or.inr (Or.inr (by omega)))⟩

#print axioms bottom
#print axioms criterion
end CollatzConjecture.BoundedRepresentativePurchase
