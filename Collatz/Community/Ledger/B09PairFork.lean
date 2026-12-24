import Collatz.Community.Ledger.B09RankInterval
import Collatz.Community.Ledger.B09OddPrice

/-! Four explicit residual callers for the PointPair threshold. -/
namespace CollatzConjecture.B09PairFork
open AdjacentSmoothTransport B09BottomDescent B09RankInterval
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def W (j : ℕ) := 48341+59049*j
def small (j : ℕ) := W j/12+2

def Wait (K j x : ℕ) := ∀ k : ℕ, 2^k ≤ j ∨ k ≤ K →
  W j < 9*shortcutStep^[k] x

def Need (K j : ℕ) :=
  let w := W j
  (Wait K j (w-1) ∨ Wait K j w) ∧
    (if w%2=0 then
       ((Wait K j (w-1) ∧ Wait K j (w/2-1)) ∨ (Wait K j w ∧ Wait K j (w/2)))
     else w%8=1 ∧
       ((Wait K j (w-1) ∧ Wait K j (w/8)) ∨ (Wait K j w ∧ Wait K j (9*(w/8)+1))))

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem rightOdd {a : ℕ} (swap : P (8*a+1) ↔ P (3*(8*a+1)-1)) :
    P (8*a+1) ↔ P (9*a+1) := by
  rw [swap,show 3*(8*a+1)-1=2*(12*a+1) by omega,double_label inv]
  exact (odd_label inv (y:=2*(9*a+1)) (by omega) (by omega)).trans (double_label inv _)

theorem need {j K : ℕ} (paid : Paid P (b9 j)) (base : Through P (small j))
    (bad : ¬ Q P (b9 j)) : Need K j := by
  let w := W j
  have big : 32 ≤ w := by unfold w W;omega
  have sw := B09OddPrice.transfer inv paid (W:=w) (by unfold w W;omega)
    (by unfold w W b9;omega)
  have fail : ¬(P (w-1) ↔ P w) := by
    rw [nine inv] at bad
    unfold Near at bad
    rwa [show w-1=1+(48339+59049*j) by unfold w W;omega,
         show w=2+(48339+59049*j) by unfold w W;omega]
  have wait (x : ℕ) (pos : 0 < x) (no : ¬(P x ↔ P 1)) : Wait K j x := by
    intro k _
    by_contra! l
    apply no
    refine (invariantLabel_iterate inv k _).trans ?_
    apply B09RankInterval.interval inv base (shortcutIterate_pos pos k)
    left
    unfold small
    omega
  have alt : ¬(P (w-1) ↔ P 1) ∨ ¬(P w ↔ P 1) := by
    by_cases h : P (w-1) ↔ P 1
    · exact Or.inr (fun p => fail (h.trans p.symm))
    exact Or.inl h
  constructor
  · exact alt.imp (wait _ (by omega)) (wait _ (by omega))
  change (if w%2=0 then _ else _)
  split
  next e =>
    rcases alt with a|a
    · rcases B09RunRank.fork inv (n:=w-1) (by omega) with ok|yes
      · rw [show (w-1)/2=w/2-1 by omega] at ok
        exact Or.inl ⟨wait _ (by omega) a,wait _ (by omega) (fun g => a (ok.trans g))⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ w)] at yes
      exact (fail (yes.2.trans sw.symm)).elim
    have ok : P w ↔ P (w/2) := by
      exact (iff_of_eq (congrArg P (show w=2*(w/2) by omega))).trans (double_label inv _)
    exact Or.inr ⟨wait _ (by omega) a,wait _ (by omega) (fun g => a (ok.trans g))⟩
  next e =>
    have r : w%8=1 := by
      by_contra a
      exact fail (B09OddPrice.immediate inv sw (by omega))
    refine ⟨r,?_⟩
    rcases alt with a|a
    · have ok : P (w-1) ↔ P (w/8) := by
        rw [show w-1=2*(2*(2*(w/8))) by omega,double_label inv,double_label inv,double_label inv]
      exact Or.inl ⟨wait _ (by omega) a,wait _ (by omega) (fun g => a (ok.trans g))⟩
    have ok : P w ↔ P (9*(w/8)+1) := by
      have t : P (8*(w/8)+1) ↔ P (3*(8*(w/8)+1)-1) := by rwa [show 8*(w/8)+1=w by omega]
      have h := rightOdd inv t
      rwa [show 8*(w/8)+1=w by omega] at h
    exact Or.inr ⟨wait _ (by omega) a,wait _ (by omega) (fun g => a (ok.trans g))⟩

private theorem hit {H x : ℕ} (paid : Paid P H) (pos : 0 < x) (k : ℕ)
    (lt : 2048*shortcutStep^[k] x < H) : P x ↔ P 1 :=
  (invariantLabel_iterate inv k _).trans
    (B09BottomDescent.interval inv paid (shortcutIterate_pos pos k) lt)

theorem at100724 (paid : Paid P (b9 100724)) : Q P (b9 100724) := by
  rw [nine inv]
  change P 5947699816 ↔ P 5947699817
  unfold b9 at paid
  exact (hit inv paid (x:=5947699816) (by decide) 17 (by decide +kernel)).trans
    (hit inv paid (x:=5947699817) (by decide) 310 (by decide +kernel)).symm

theorem at704307 (paid : Paid P (b9 704307)) : Q P (b9 704307) := by
  rw [nine inv]
  change P 41588672383 ↔ P 41588672384
  unfold b9 at paid
  exact (hit inv paid (x:=41588672383) (by decide) 285 (by decide +kernel)).trans
    (hit inv paid (x:=41588672384) (by decide) 17 (by decide +kernel)).symm

theorem at708543 (paid : Paid P (b9 708543)) : Q P (b9 708543) := by
  rw [nine inv]
  change P 41838803947 ↔ P 41838803948
  unfold b9 at paid
  exact (hit inv paid (x:=41838803947) (by decide) 77 (by decide +kernel)).trans
    (hit inv paid (x:=41838803948) (by decide) 298 (by decide +kernel)).symm

theorem at797331 (paid : Paid P (b9 797331)) : Q P (b9 797331) := by
  rw [nine inv]
  change P 47081646559 ↔ P 47081646560
  unfold b9 at paid
  exact (hit inv paid (x:=47081646559) (by decide) 280 (by decide +kernel)).trans
    (hit inv paid (x:=47081646560) (by decide) 22 (by decide +kernel)).symm


theorem residual {j : ℕ} (paid : Paid P (b9 j))
    (mem : j=100724 ∨ j=704307 ∨ j=708543 ∨ j=797331) : Q P (b9 j) := by
  rcases mem with rfl|rfl|rfl|rfl
  · exact at100724 inv paid
  · exact at704307 inv paid
  · exact at708543 inv paid
  · exact at797331 inv paid

#print axioms need
#print axioms residual
end CollatzConjecture.B09PairFork
