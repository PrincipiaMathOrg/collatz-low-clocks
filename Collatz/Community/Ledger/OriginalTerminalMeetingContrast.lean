import Collatz.Community.Ledger.OriginalRepeatableTerminalAddresses
import Collatz.Community.Ledger.OriginalDisjointCycleInduction
import Collatz.Community.Ledger.OriginalRepeatableOriginalPairs
import Collatz.Community.Ledger.WidePaidSeparation

/-! # Different ordinary meetings at identical finite ternary addresses

Two arbitrarily large fourth-residual terminals share twelve low binary
digits and any prescribed number of ternary digits. One has least
total meeting clock 602. The other's independent clocks may both range
through any prescribed horizon, and at least a third of its bit length,
without an ordinary meeting. Both support any prescribed depth of
original sparse comparisons above the terminal.
-/
namespace CollatzConjecture.OriginalTerminalMeetingContrast

open Function
open OriginalSinglePairReduction (upper)
open OriginalRepeatingMeetingChart (Phase)
open OriginalDisjointCycleTerminal (Node)
open OriginalDisjointCycleChart (den intercept)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open WidePaidDiophantine (CZRational23)
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 12000

theorem direct_binary {X : ℕ} (ph : Phase X) : X ≡ 15162 [MOD 16384] :=
  (ph.of_dvd (by decide +kernel)).trans (by decide +kernel)

theorem disjoint_binary {H Y : ℕ} (node : Node H Y) : Y ≡ 11066 [MOD 16384] := by
  have fine:=node.address
  change 2^(max H ((Y.log2+1)/3)+22) ∣ den*Y+intercept at fine
  have narrow : 16384 ∣ den*Y+intercept := (pow_dvd_pow 2
    (by omega : 14 ≤ max H ((Y.log2+1)/3)+22)).trans fine
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 16384 den)
    (Nat.ModEq.add_right_cancel' intercept ((Nat.modEq_zero_iff_dvd.mpr narrow).trans
      (by decide +kernel : 0 ≡ den*11066+intercept [MOD 16384])))

private theorem apart {X Y : ℕ} (hx : X ≡ 15162 [MOD 16384]) (hy : Y ≡ 11066 [MOD 16384]) :
    X ≡ Y [MOD 4096] ∧ ¬X ≡ Y [MOD 8192] := by
  have common : 15162 ≡ 11066 [MOD 4096] := by decide
  refine ⟨(hx.of_dvd (by decide)).trans (common.trans (hy.of_dvd (by decide)).symm),?_⟩
  intro identical
  exact (by decide : ¬15162 ≡ 11066 [MOD 8192])
    ((hx.of_dvd (by decide)).symm.trans (identical.trans (hy.of_dvd (by decide))))

theorem retained_of_residue {Y : ℕ} (near : Y ≡ 11066 [MOD 16384]) (res : Residual4 Y) :
    OriginalRepeatableOriginalPairs.Remaining Y := by
  refine ⟨res,?_⟩
  rintro (old|ph)
  · exact OriginalRepeatableOriginalPairs.outside_of_residue
      ((near.of_dvd (by decide : 2048 ∣ 16384)).trans (by decide)) old
  · exact (apart (direct_binary ph) near).2 (Nat.ModEq.refl _)

theorem retained {H Y : ℕ} (node : Node H Y) (res : Residual4 Y) :
    OriginalRepeatableOriginalPairs.Remaining Y := retained_of_residue (disjoint_binary node) res

structure Contrast (k H s L A X B Y : ℕ) : Prop where
  large : L<X ∧ L<Y
  direct_run : OriginalRepeatingMeetingChains.Run k A X
  separated_run : OriginalDisjointCycleTerminal.Run (max H 301) k B Y
  sparse : S X ∧ S Y
  first_remaining : OriginalMixedReducedInduction.Remaining X
  second_remaining : OriginalRepeatableOriginalPairs.Remaining Y
  ternary : X ≡ 10 [MOD 3^s] ∧ Y ≡ 10 [MOD 3^s]
  shared : X ≡ Y [MOD 4096*3^s]
  distinct : ¬X ≡ Y [MOD 8192]
  minimum : ∀ i j : ℕ, i+j ≤ 602 → (T^[i] X=T^[j] (upper X) ↔ i=301 ∧ j=301)
  separated : OriginalSeparatedCycleBlocks.Separate Y (max (max H 301) ((Y.log2+1)/3))

theorem paired (cz : CZRational23) (k H s L : ℕ) : ∃ A X B Y, Contrast k H s L A X B Y := by
  obtain ⟨A,X,largeX,first,resX,ternX⟩:=OriginalRepeatingMeetingTerminal.cofinal_address cz k s
    (max L (2*3^(2*OriginalRepeatingMeetingChart.clock)))
  obtain ⟨B,Y,largeY,second,resY,ternY⟩:=OriginalSeparatedCycleBlocks.cofinal_address
    OriginalDisjointCycleTerminal.certified cz k (max H 301) s L
  have x:=first.last
  have y:=second.last
  obtain ⟨agrees,different⟩:=apart (direct_binary x.1.1) (disjoint_binary y)
  have combined := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 4096 3).pow_right s)).mp ⟨agrees,ternX.trans ternY.symm⟩
  exact ⟨A,X,B,Y,⟨⟨(le_max_left ..).trans_lt largeX,largeY⟩,first,second,
    ⟨(OriginalRepeatingMeetingChains.label x).1,y.sparse⟩,
    ⟨resX,OriginalRepeatableOriginalPairs.outside x.1.1⟩,retained y resY,
    ⟨ternX,ternY⟩,combined,different,
    fun _ _ bound=>OriginalRepeatingMeetingExact.optimal x.1.1 ((le_max_right ..).trans_lt largeX) bound,
    y.separated⟩⟩

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

theorem cofinal (k H s L : ℕ) : ∃ A X B Y, Contrast k H s L A X B Y :=
  paired estimate k H s L

/-- Even on the previous genuine remaining set and above every size
cutoff, the shared residue cannot decide the 301-step ordinary equality. -/
theorem no_residue_decision (s L : ℕ) (F : ℕ→Prop) :
    ¬ (∀ x : ℕ, L<x → S x → OriginalMixedReducedInduction.Remaining x →
      (T^[301] x=T^[301] (upper x) ↔ F (x%(4096*3^s)))) := by
  intro decideByResidue
  obtain ⟨A,X,B,Y,h⟩:=paired estimate 1 301 s L
  have left:=decideByResidue X h.large.1 h.sparse.1 h.first_remaining
  have before : OriginalMixedReducedInduction.Remaining Y :=
    ⟨h.second_remaining.1,fun old=>h.second_remaining.2 (Or.inl old)⟩
  have right:=decideByResidue Y h.large.2 h.sparse.2 before
  have same : X%(4096*3^s)=Y%(4096*3^s) := h.shared
  have positive:=left.mp (OriginalRepeatingMeetingChart.meeting h.direct_run.last.1.1)
  rw [same] at positive
  exact h.separated 301 (le_max_left ..) 301 (le_max_left ..) (right.mpr positive)

#print axioms paired
#print axioms cofinal
#print axioms no_residue_decision
end CollatzConjecture.OriginalTerminalMeetingContrast
