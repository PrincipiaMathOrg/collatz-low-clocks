import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53Whole100203
open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (buyer)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

theorem wallet0 (k : ℕ) : stock (6154464662180401532276530 + 32640997129594987717066752 * k) = (6154464662180401532276530 + 32640997129594987717066752 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(54345878514364043 + 288230376151711744 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_600,.of6561_600,Row314FootRank.b6561_600[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(54345878514364043 + 288230376151711744 * k)) % 382205952 = 417170386 % 382205952
    omega
  · change (6154464662180401532276530 + 32640997129594987717066752 * k) = 130977586+113246208*(54345878514364043 + 288230376151711744 * k)
    omega


theorem funded0 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (100203+531441*k))) :
    ThreeLowPairRank.Q P (buyer (100203+531441*k)) :=
  Row314SignedFloorBuyer.original 100203 531441 (6154464662180401532276530,32640997129594987717066752) 80 false .zero
    wallet0 (by decide +kernel) k True.intro inv below

theorem wallet1 (k : ℕ) : stock (17034797038712064104632114 + 32640997129594987717066752 * k) = (17034797038712064104632114 + 32640997129594987717066752 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(150422670564934625 + 288230376151711744 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_600,.of6561_600,Row314FootRank.b6561_600[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(150422670564934625 + 288230376151711744 * k)) % 382205952 = 417170386 % 382205952
    omega
  · change (17034797038712064104632114 + 32640997129594987717066752 * k) = 55480114+113246208*(150422670564934625 + 288230376151711744 * k)
    omega


theorem funded1 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (277350+531441*k))) :
    ThreeLowPairRank.Q P (buyer (277350+531441*k)) :=
  Row314SignedFloorBuyer.original 277350 531441 (17034797038712064104632114,32640997129594987717066752) 80 false .zero
    wallet1 (by decide +kernel) k True.intro inv below

theorem wallet2 (k : ℕ) : stock (27915129415243726676987698 + 32640997129594987717066752 * k) = (27915129415243726676987698 + 32640997129594987717066752 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(246499462615505206 + 288230376151711744 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_600,.of6561_600,Row314FootRank.b6561_600[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(246499462615505206 + 288230376151711744 * k)) % 382205952 = 417170386 % 382205952
    omega
  · change (27915129415243726676987698 + 32640997129594987717066752 * k) = 93228850+113246208*(246499462615505206 + 288230376151711744 * k)
    omega


theorem funded2 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (454497+531441*k))) :
    ThreeLowPairRank.Q P (buyer (454497+531441*k)) :=
  Row314SignedFloorBuyer.original 454497 531441 (27915129415243726676987698,32640997129594987717066752) 80 false .zero
    wallet2 (by decide +kernel) k True.intro inv below

theorem raw_original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (100203+177147*k))) :
    ThreeLowPairRank.Q P (buyer (100203+177147*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h | h | h
  · have address : 100203+177147*k = 100203+531441*(k/3) := by omega
    rw [address] at below ⊢
    exact funded0 _ inv below
  · have address : 100203+177147*k = 277350+531441*(k/3) := by omega
    rw [address] at below ⊢
    exact funded1 _ inv below
  · have address : 100203+177147*k = 454497+531441*(k/3) := by omega
    rw [address] at below ⊢
    exact funded2 _ inv below

/-- All 53 original marked-issuer projections on the complete raw 11-trit progression. -/
theorem original (g : Guard) (hg : g∈guards) (i : ℕ)
    (addr : (raw g.nativeRow i)%177147=100203) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at prior ⊢
  have id : raw g.nativeRow i = 100203+177147*((raw g.nativeRow i)/177147) := by omega
  rw [id] at prior ⊢
  exact raw_original _ inv prior

#print axioms funded0
#print axioms funded1
#print axioms funded2
#print axioms raw_original
#print axioms original
end CollatzConjecture.Row314Raw53Whole100203
