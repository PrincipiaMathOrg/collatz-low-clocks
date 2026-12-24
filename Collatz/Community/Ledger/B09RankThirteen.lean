import Collatz.Community.Ledger.B09RankInterval
import Collatz.Community.Ledger.B09OddPrice

/-! A direct B09 caller for tripling only on 5 mod 8. No three
direct tests and no threshold on j. Chat 9's transfer is the only
place where the earlier bottom comparisons are needed. -/
namespace CollatzConjecture.B09RankThirteen
open AdjacentSmoothTransport B09BottomDescent B09RunRank
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

/-- The largest tripling argument required in either parity. -/
def limit (W : ℕ) := (3*W+5)/8

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem down {a z : ℕ} (odd : a%2=1) (eq : 4*z=3*a+1) :
    P a ↔ P z :=
  (odd_label inv (y:=2*z) odd (by omega)).trans (double_label inv _)

/-- This uses the exact smaller price on the 1 mod 3 branch.
The algebra on the two arms is from Chat 9's B09OddPrice.eighth. -/
theorem odd {s : ℕ} (pos : 0<s) (swap : P (8*s+1) ↔ P (3*(8*s+1)-1))
    (t : B09RankInterval.Through P (limit (8*s+1))) : P (8*s+1-1) ↔ P (8*s+1) := by
  unfold limit at t
  rw [show 8*s+1-1=2*(2*(2*s)) by omega,double_label inv,double_label inv,double_label inv]
  refine (B09RankInterval.interval inv t pos (Or.inl (by omega))).trans (Iff.symm ?_)
  by_cases o : s%2=1
  · rw [swap,show 3*(8*s+1)-1=2*(12*s+1) by omega,double_label inv,
      down inv (a:=12*s+1) (z:=9*s+1) (by omega) (by omega),
      show 9*s+1=2*((9*s+1)/2) by omega,double_label inv,
      ←odd_label inv (x:=3*s) (y:=(9*s+1)/2) (by omega) (by omega)]
    exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))
  rw [down inv (a:=8*s+1) (z:=6*s+1) (by omega) (by omega),
      down inv (a:=6*s+1) (z:=9*(s/2)+1) (by omega) (by omega)]
  exact B09RankInterval.interval inv t (by omega) (Or.inr (by omega))

theorem roll {W : ℕ} (large : 100≤W) (tr : W%3=2) (swap : P W ↔ P (3*W-1))
    (t : B09RankInterval.Through P (limit W)) : P (W-1) ↔ P W := by
  by_cases ev : W%2=0
  · rcases fork inv (show (W-1)%2=1 by omega) with h|⟨_,h⟩
    case inr =>
      rw [Nat.sub_add_cancel (by omega : 1≤W)] at h
      exact h.trans swap.symm
    rw [h]
    have lo : P ((W-1)/2) ↔ P 1 :=
      B09RankInterval.interval inv t (by omega) (Or.inl (by unfold limit;omega))
    refine lo.trans (Iff.symm ?_)
    have e : P W ↔ P (W/2) := by
      simpa only [shortcutStep_of_mod_two_eq_zero ev] using inv W
    refine e.trans ?_
    exact B09RankInterval.interval inv t (by omega) (by unfold limit;omega)
  by_cases one : W%8=1
  · obtain ⟨s,rfl⟩ : ∃ s, W=8*s+1 := ⟨W/8,by omega⟩
    exact odd inv (by omega) swap t
  exact B09OddPrice.immediate inv swap (by omega)

omit inv in
theorem room (j : ℕ) : 13*limit (48341+59049*j)<b9 j := by unfold limit b9;omega

/-- In fact just one earlier comparison suffices as input to the
transfer. Paid is used here through the existing transfer theorem. -/
theorem b09 {j : ℕ} (paid : Paid P (b9 j))
    (t : B09RankInterval.Through P (limit (48341+59049*j))) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact roll inv (by omega) (by omega) (B09OddPrice.transfer inv paid (by omega) (by unfold b9;omega)) t

theorem first {j : ℕ} (paid : Paid P (b9 j)) (bad : ¬Q P (b9 j)) :
    ∃ v, v%8=5 ∧ v≤limit (48341+59049*j) ∧ 13*v<b9 j ∧
      B09RankInterval.Through P (v-1) ∧
      (∀ n, 0<n → 3*n+3<4*v → (P n ↔ P 1)) ∧
      (P (v-1) ↔ P 1) ∧ (P v ↔ P 1) ∧ (P (v+1) ↔ P 1) ∧ ¬(P (3*v) ↔ P 1) := by
  obtain ⟨v,bit,le,h⟩ := B09RankInterval.first inv (fun t => bad (b09 inv paid t))
  exact ⟨v,bit,le,by have := room j;omega,h⟩

#print axioms odd
#print axioms roll
#print axioms room
#print axioms b09
#print axioms first
end CollatzConjecture.B09RankThirteen
