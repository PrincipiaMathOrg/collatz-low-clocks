import Collatz.Community.Ledger.OriginalSeparatedInverseWords
import Collatz.Community.Ledger.OriginalDisjointCycleInduction
import Collatz.Community.Ledger.OriginalTransientUpperCyclePrice

/-! # The fixed inverse-word obstruction to deep fourth-residual roots

At the arm opposite the funded initial endpoint, the stationary numerator
decides the inverse address and the slope decides the price. One word
passing both tests bounds the possible depths of all residual roots in
the corresponding family. The word may be arbitrarily long.
-/
namespace CollatzConjecture.OriginalSeparatedResidualWordBarrier

open Function
open OriginalSeparatedInverseWords (Arm window)
open TriplingPhysicalBitHorizonWords (itinerary)
open TriplingFullHorizonResidual (Residual4)
open OriginalSinglePairReduction (upper)
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600

abbrev lowerArm : Arm := ⟨1,0⟩
abbrev upperArm : Arm := ⟨9,1⟩

theorem lower {H k P Z : ℕ} (way : OriginalDisjointCycleTerminal.Run H k P Z)
    (depth : 407≤k) (res : Residual4 P) (w : List Bool) (room : w.length+12≤182*k) :
    ¬lowerArm.Test OriginalDisjointCycleTerminal.data w := by
  intro fixed
  have cert:=OriginalDisjointCycleTerminal.certified
  have pos:=way.first.large
  obtain ⟨y,yp,price,path⟩:=(window (r:=182) cert way (by omega)
    (by decide +kernel) (by decide +kernel) (by decide) lowerArm (by change 0<1*P;omega)
    (by decide) w room).mpr fixed
  have fits : 290*k+22≤P.log2+1 := OriginalExpandingPairDescent.inside cert way (by omega)
  have hit : T^[w.length] y=P := by simpa [Arm.target] using (itinerary path).1
  have good : TriplingShortAncestorResidual.search P (P.log2+1) P=true :=
    (TriplingShortAncestorResidual.search_iff ..).mpr ⟨y,w.length,yp,price,by omega,hit⟩
  rw [(OriginalDisjointCycleInduction.residual_lower way depth res).2] at good
  contradiction

theorem upper_side {H k P Z : ℕ} (way : OriginalTransientUpperCycleTerminal.Run H k P Z)
    (depth : 202≤k) (res : Residual4 P) (w : List Bool) (room : w.length+12≤206*k) :
    ¬upperArm.Test OriginalTransientUpperCycleTerminal.data w := by
  intro fixed
  have cert:=OriginalTransientUpperCycleTerminal.certified
  have pos:=way.first.large
  obtain ⟨y,yp,price,path⟩:=(window (r:=206) cert way (by omega)
    (by decide +kernel) (by decide +kernel) (by decide) upperArm (by change 1<9*P;omega)
    (by decide) w room).mpr fixed
  have fits : 328*k+21≤P.log2+1 := OriginalExpandingPairDescent.inside cert way (by omega)
  have hit : T^[w.length] y=upper P := (itinerary path).1
  have late:=OriginalTransientUpperCyclePrice.residual_upper way depth res yp price hit
  omega

/-- If residual roots occur at unbounded depths, every finite word must
fail the stationary divisibility or the explicit slope inequality. -/
theorem all_words_290
    (deep : ∀ n, ∃ H k P Z, n≤k ∧ OriginalDisjointCycleTerminal.Run H k P Z ∧ Residual4 P)
    (w : List Bool) : ¬lowerArm.Test OriginalDisjointCycleTerminal.data w := by
  obtain ⟨H,k,P,Z,big,way,miss⟩:=deep (w.length+407)
  exact lower way (by omega) miss w (by omega)

theorem all_words_328
    (deep : ∀ n, ∃ H k P Z, n≤k ∧ OriginalTransientUpperCycleTerminal.Run H k P Z ∧ Residual4 P)
    (w : List Bool) : ¬upperArm.Test OriginalTransientUpperCycleTerminal.data w := by
  obtain ⟨H,k,P,Z,big,way,miss⟩:=deep (w.length+202)
  exact upper_side way (by omega) miss w (by omega)

#print axioms lower
#print axioms upper_side
#print axioms all_words_328
end CollatzConjecture.OriginalSeparatedResidualWordBarrier
