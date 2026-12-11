import Collatz.Community.Ledger.OriginalOddEvenDonorOrder
import Collatz.Community.Ledger.OriginalOddEvenDonorCenterTransfer

/-! # An exact least ordinary block ancestor at the genuine terminal

Choose the least positive source of an ordinary odd block followed by a
halving block at a fixed positive ternary center. Among ties choose the
least odd count. On cofinally many physical parents the lift of that
one word is the global minimum over all clocks and all positive sources.
-/
namespace CollatzConjecture.OriginalOptimalDonorTransfer

open OriginalPositiveCenterTwoBlock (word word_counts)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun grade)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route odds)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)

private theorem empty (x : ℕ) : Route (word 0 0) x x :=
  block_iff.mpr ⟨x+1,by omega,by simp,by simp⟩

/-- All clocks are competitors. There is no numerical or residue filter
on the positive competing source. -/
theorem least {H b Y v n m c : ℕ} (bp : 0 < b) (scope : b ≤ Y)
    (near : Y ≡ b [MOD 3^(H+2)]) (base : Route (word n m) v b)
    (select : ∀ {u i j : ℕ}, 0 < u → Route (word i j) u b → v < u ∨ (v=u ∧ n ≤ i))
    (physical : Route (word n m) c Y)
    (short : ∀ {u i j : ℕ}, u < Y → Route (word i j) u Y → i ≤ H) :
    ∀ {x i j : ℕ}, 0 < x → Route (word i j) x Y → c ≤ x := by
  intro x i j xp candidate
  by_cases lower : x < Y
  · have count : odds (word i j) ≤ H := by rw [(word_counts i j).2];exact short lower candidate
    obtain ⟨u,up,original,_,_⟩ := OriginalGradeTwoInverseBarrier.pull bp scope near xp candidate count
    exact OriginalOddEvenDonorOrder.order bp scope base physical original candidate (select up original)
  · exact (OriginalOddEvenDonorOrder.order bp scope base physical (empty b) (empty Y)
      (select bp (empty b))).trans (Nat.le_of_not_gt lower)

/-- The winning center and both of its clocks are fixed before the
physical grade, earlier run lengths, size, precision or delay. -/
theorem cofinal (b : ℕ) (bp : 0 < b) (unit : ¬3∣b) (value : grade b=2) :
    ∃ v n m, 0 < v ∧ v ≤ b ∧ Route (word n m) v b ∧
      ∀ d k r N L h₀ : ℕ, 244 ≤ d → ∃ H ≥ h₀, ∃ w B C Z Y c, L < w ∧ L < Y ∧ Y < B ∧ S B ∧ S C ∧
        ExactChain d k w B C Z ∧ Apart B N ∧ TerminalRun r Z Y ∧ Y ≡ b [MOD 3^(H+2)] ∧
        0 < c ∧ Route (word n m) c Y ∧ c ≡ v [MOD 9] ∧
        ∀ {x i j : ℕ}, 0 < x → Route (word i j) x Y → c ≤ x := by
  obtain ⟨v,n,m,vp,low,center,select⟩ := OriginalOddEvenDonorOrder.optimal bp
  refine ⟨v,n,m,vp,low,center,?_⟩
  intro d k r N L h₀ deep
  obtain ⟨H,lim,w,B,C,Z,Y,large,big,less,sB,sC,start,late,last,near,scope,short⟩ :=
    OriginalOddEvenDonorCenterTransfer.cofinal_short d k r b N L (max h₀ n) deep bp unit value
  have enough : n ≤ H := (le_max_right ..).trans lim
  have count : odds (word n m) ≤ H := by rw [(word_counts n m).2];exact enough
  have atCenter := (address_iff_source (word n m) bp).mpr ⟨v,vp,center⟩
  have compatible := near.of_dvd (pow_dvd_pow 3 (count.trans (by omega : H ≤ H+2)))
  have address : Address (word n m) Y := (compatible.mul_left (2^(word n m).length)).trans atCenter
  obtain ⟨c,cp,path⟩ := positive_source (word n m) (bp.trans_le scope) address
  obtain ⟨v',_,another,phase,_⟩ := OriginalGradeTwoInverseBarrier.pull bp scope near cp path count
  have same := (TriplingPhysicalBitHorizonWords.route_iff _ _ _).mp center
  have other := (TriplingPhysicalBitHorizonWords.route_iff _ _ _).mp another
  have eqn : 3^odds (word n m)*v'=3^odds (word n m)*v := Nat.add_right_cancel (other.symm.trans same)
  have id := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^odds (word n m)) eqn
  exact ⟨H,(le_max_left ..).trans lim,w,B,C,Z,Y,c,large,big,less,sB,sC,start,late,last,near,cp,
    path,id ▸ phase,least bp scope near center (fun p h => select p h) path (fun s h => short s h)⟩

#print axioms least
#print axioms cofinal
end CollatzConjecture.OriginalOptimalDonorTransfer
