import Collatz.Community.Ledger.Original54HeightOneBook
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Remaining729MiddleGate
open Function
open TriplingNineStackedThree (rank Bottom)
open EvenCoverActualParent (W)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def N (q : ℕ) := 832+1728*q
def gate (q : ℕ) := 550+1152*q

theorem contacts (q : ℕ) : shortcutStep^[5] (gate q)=shortcutStep^[1] (N q/8-1) ∧
    shortcutStep^[7] (9*gate q-1)=shortcutStep^[2] (N q/16-1) := by
  have a:=lift (by decide +kernel : pair 5 1 550 103 1152 216) q
  have b:=lift (by decide +kernel : pair 7 2 4949 51 10368 108) q
  rw [show N q/8-1=103+216*q by unfold N;omega,show N q/16-1=51+108*q by unfold N;omega,
    show 9*gate q-1=4949+10368*q by unfold gate;omega]
  exact ⟨a,b⟩

theorem edge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) :
    (P (gate q) ↔ P (9*gate q-1)) ↔ (P (N q/16-1) ↔ P (N q/8-1)) := by
  obtain ⟨x,y⟩:=contacts q
  have l:=lab inv 5 (gate q)
  have u:=lab inv 7 (9*gate q-1)
  rw [x] at l;rw [y] at u
  exact (iff_congr (l.trans (lab inv 1 _).symm) (u.trans (lab inv 2 _).symm)).trans
    ⟨fun eq=>eq.symm,fun eq=>eq.symm⟩

theorem blocked_fee (q : ℕ) : W (N q-12)<W (gate q) := by
  let g:=gate q
  have outer : MersenneFiveWords.normal (N q-12) := by
    left;unfold N;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have ol:=MersenneAdjacentPrice.exact_fee outer
  have no224 : g%288≠244 := by dsimp [g,gate];omega
  have no303 : g%144≠91 := by dsimp [g,gate];omega
  have no314 : g%288≠82 := by dsimp [g,gate];omega
  have nb : ¬Bottom g := by unfold Bottom;tauto
  have inner : W g=1000*(2097152*rank g) := by
    unfold EvenCoverActualParent.W ThreeLow224RankWindow.W
    rw [ite_eq_right (by rintro ⟨h,_⟩;exact no224 h),ite_eq_right (by rintro (⟨h,_⟩|⟨h,_⟩) <;> first | exact no303 h | exact no314 h)]
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_left (Or.inl nb)]
  have pos (t : ℕ) : 0<TriplingNineStackedThree.weight t := by
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | _+6 => exact Nat.zero_lt_one
  have bound : g≤rank g := by
    unfold TriplingNineStackedThree.rank
    split
    · exact Nat.le_mul_of_pos_left _ (pos _)
    · change g≤_*(152*g)
      have big:=Nat.le_mul_of_pos_left (152*g) (pos 5)
      omega
  change W (N q-12)<W g
  rw [ol,inner]
  dsimp [g,gate,N] at *
  omega

#print axioms contacts
#print axioms edge
#print axioms blocked_fee
end CollatzConjecture.Remaining729MiddleGate
