import Collatz.Community.Ledger.WalletDistinctRate
import Collatz.Community.Ledger.WalletPairedAll
namespace CollatzConjecture.WalletPointwiseClocks
open WalletPairedWords (Arm val)
open WalletUnequalClocks (speed word Contact)
open WalletMergeClasses (atDepth)
open WalletPairedAll (Compatible)
set_option maxHeartbeats 600000
def C (p q : Arm) := max p.slope q.slope*(max p.base q.base+1)
private theorem symmetry (p q : Arm) : C p q=C q p :=by dsimp only [C];rw [max_comm p.slope,max_comm p.base]
def Tag (p q : Arm) (H t : ℕ) := atDepth p.base p.slope q.base q.slope H (t%2^H)

theorem same {p q : Arm} {H t : ℕ} (meet : Contact p q H H t) (large : C p q*2^H ≤ t) :
    Tag p q H t :=by
  let r:=t%2^H;let n:=t/2^H
  have eq : r+2^H*n=t :=Nat.mod_add_div ..
  by_cases rate : speed p H H r=speed q H H r
  · unfold Contact at meet;rw [←eq,word p le_rfl,word q le_rfl,rate] at meet
    exact ⟨Nat.add_right_cancel meet,by simpa only [speed,Nat.sub_self,pow_zero,Nat.mul_one,WalletPairedWords.val] using rate⟩
  · have small:=WalletDistinctRate.bound le_rfl meet rate
    simp only [Nat.sub_self,Nat.add_zero] at small
    exact False.elim (small.not_ge large)

theorem lag {p q : Arm} {i j H g t : ℕ} (hi : i ≤ H) (hj : j ≤ H)
    (nearL : i ≤ j+g) (nearR : j ≤ i+g) (large : C p q*2^(H+g) ≤ t) (meet : Contact p q i j t) :
    i=j ∧ Tag p q H t :=by
  have ordered {p q : Arm} {i j : ℕ} (lt : i<j) (le : j ≤ H) (lag : j ≤ i+g)
      (hit : Contact p q i j t) (budget : C p q*2^(H+g) ≤ t) : False :=by
    have cut:=WalletDistinctRate.bound lt.le hit (WalletUnequalClocks.different lt le_rfl)
    exact cut.not_ge ((Nat.mul_le_mul_left (C p q) (Nat.pow_le_pow_right (by decide : 0<2) (show j+(j-i) ≤ H+g by omega))).trans budget)
  have eq : i=j :=by
    rcases Nat.lt_trichotomy i j with left|equal|right
    · exact False.elim (ordered left hj nearR meet large)
    · exact equal
    · exact False.elim (ordered right hi nearL meet.symm (symmetry p q ▸ large))
  refine ⟨eq,same (WalletMergeClasses.propagate hi (by simpa only [Contact,←eq] using meet)) ?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right H g))).trans large

theorem square {p q : Arm} {H t : ℕ} (large : C p q*2^(H+H) ≤ t) :
   (∃ i ≤ H,∃ j ≤ H,Contact p q i j t) ↔ Tag p q H t :=by
  constructor
  · rintro ⟨i,hi,j,hj,meet⟩
    exact (lag (g:=H) hi hj (by omega) (by omega) large meet).2
  · intro hit; have h:=WalletMergeClasses.all hit 1 (t/2^H)
    simp only [Nat.mul_one,Nat.mod_add_div] at h;exact ⟨H,le_rfl,H,le_rfl,h⟩

theorem impossible {p q : Arm} (diff : ¬Compatible p q) (H t : ℕ) : ¬Tag p q H t :=by
  intro tagged;apply diff;apply WalletPairedAll.necessary
  refine ⟨H,t%2^H,Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩;intro n
  simpa only [Nat.mul_one,WalletPairedWords.val] using WalletMergeClasses.all tagged 1 n
#print axioms same
#print axioms lag
#print axioms square
end CollatzConjecture.WalletPointwiseClocks
