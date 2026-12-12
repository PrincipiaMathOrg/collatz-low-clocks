import Collatz.Community.Ledger.OriginalIntrinsicAffineChain
import Collatz.Community.Ledger.OriginalRepeatableChainRanks
import Collatz.Community.Ledger.OriginalTerminalNativeLiveness

/-! # Two intrinsic families of cheaper original comparisons

For either signed chart a sparse parent with the prescribed binary
address and an admitted integral affine inverse has an actual cheaper
original pair. Only the parent is tested for sparseness. At arbitrary
depth one ternary congruence and a size bound recover the entire chain
and its strict decreases at both induction ranks.
-/
namespace CollatzConjecture.OriginalIntrinsicSignedReductions

open Function
open OriginalIntrinsicAffineChain (Admitted Fits Balance Site Trace)
open OriginalSeparatedCycleBlocks (Parameters Certified)
open OriginalTerminalRankOwnership (Interior Mixed)
open OriginalTerminalNativeLiveness (Domain)
open OriginalRepeatableChainRanks (Ranked least price)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper Coupled)
open OriginalFiniteGateReduction (Earlier)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private outgoing join price_step from Collatz.Community.Ledger.OriginalRepeatableChainRanks
open private deeper from Collatz.Community.Ledger.OriginalExpandingPairDescent
open private raw_return from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 14000

inductive Family where | p290 | p328

def Family.data : Family→Parameters
  | .p290 => OriginalDisjointCycleTerminal.data
  | .p328 => OriginalTransientUpperCycleTerminal.data
def Family.lo : Family→ℕ | .p290 => 2 | .p328 => 0
def Family.up : Family→ℕ | .p290 => 0 | .p328 => 4

theorem Family.cert (b : Family) : Certified b.data b.lo b.up := by
  cases b
  · exact OriginalDisjointCycleTerminal.certified
  · exact OriginalTransientUpperCycleTerminal.certified

abbrev Binary (P : ℕ) := P ≡ 11066 [MOD 16384]

private theorem binary_iff (b : Family) (P : ℕ) : Binary P ↔ b.data.Near 14 P := by
  have center : b.data.Near 14 11066 := by
    change 2^14∣b.data.den*11066+b.data.intercept
    cases b <;> decide +kernel
  constructor
  · intro bin
    exact Nat.modEq_zero_iff_dvd.mp (((bin.mul_left b.data.den).add_right b.data.intercept).trans
      (Nat.modEq_zero_iff_dvd.mpr center))
  · intro near
    exact Nat.ModEq.cancel_left_of_coprime (b.cert.binary_unit.pow_left 14)
      (Nat.ModEq.add_right_cancel' b.data.intercept ((Nat.modEq_zero_iff_dvd.mpr near).trans
        (Nat.modEq_zero_iff_dvd.mpr center).symm))

theorem domain {b : Family} {P C : ℕ} (bin : Binary P) (edge : b.data.Edge P C) : Domain P := by
  cases b
  · exact .inr (.inl (.inl (join bin (by decide +kernel)
      (outgoing edge (by decide +kernel) (by decide +kernel) (by decide +kernel)))))
  · exact .inr (.inr (join bin (by decide +kernel)
      (outgoing edge (by decide +kernel) (by decide +kernel) (by decide +kernel))))

private theorem bit_step {b : Family} {P C : ℕ} (bin : Binary P) (edge : b.data.Edge P C) : Binary C :=
  (binary_iff b C).mpr ((pow_dvd_pow 2 (Nat.le_add_left 14 b.data.period)).trans
    (deeper b.cert edge ((binary_iff b P).mp bin)))

private theorem ranked {b : Family} {k P Z : ℕ} (bin : Binary P)
    (way : Trace b.data (Site b.data (max 4 b.up)) k P Z) : Ranked b.data.Edge b.data.period (b.up+2) k P Z := by
  induction way with
  | zero node => exact .zero node.admitted.1 (node.sparse b.cert)
  | @succ k P C Z node edge tail ih =>
    have lower:=tail.first
    have money:=price_step (node.sparse b.cert) (lower.sparse b.cert) ((by decide : 0<154).trans_le lower.admitted.1)
      (OriginalSeparatedCycleBlocks.bounds b.cert edge lower.admitted.1).1
      (OriginalTerminalNativeLiveness.tau_eq (domain bin edge) (node.sparse b.cert))
      (OriginalRepeatableChainRanks.native_bound lower.admitted.1 (lower.profile b.cert) lower.live)
    have near:=(pow_dvd_pow 2 (le_max_left 4 b.up)).trans node.address
    exact .succ edge money (by simpa only [Nat.add_assoc] using raw_return b.cert edge near b.up le_rfl)
      (ih (bit_step bin edge))

/-- Every sparse input satisfying the arithmetic tests has this actual
terminal, with all intermediate rank decreases. No search for a child
or for a common orbit point occurs in the hypotheses. -/
theorem recover {b : Family} {k P : ℕ} (bin : Binary P) (fit : Fits b.data (k+1) P) (sparse : S P) :
    ∃ Z, Balance b.data (k+1) P Z ∧ Trace b.data (Site b.data (max 4 b.up)) (k+1) P Z ∧
      Ranked b.data.Edge b.data.period (b.up+2) (k+1) P Z ∧ Earlier V P Z ∧ Coupled P Z := by
  obtain ⟨Z,admit,bal⟩:=(OriginalIntrinsicAffineChain.fits_iff ..).mp fit
  have shape:=OriginalIntrinsicAffineChain.arithmetic b.cert admit bal
  have parent : Domain P := by cases shape with | succ node edge tail => exact domain bin edge
  have low : max 4 b.up ≤ 14 := by cases b <;> decide
  have physical:=OriginalIntrinsicAffineChain.activate b.cert shape
    ((pow_dvd_pow 2 low).trans ((binary_iff b P).mp bin))
    ((OriginalTerminalNativeLiveness.on_class_native parent).mp sparse)
  exact ⟨Z,bal,physical,ranked bin physical,physical.single b.cert⟩

/-- The one-edge cylinder consists of a low binary residue and one linear
ternary congruence. The binary residue already implies the size bound. -/
def Active (b : Family) (P : ℕ) : Prop := Binary P ∧
  2^b.data.period*P ≡ 3^b.data.odds+b.data.intercept [MOD 9*3^b.data.odds]

theorem active_iff {b : Family} {P : ℕ} : Active b P ↔ Binary P ∧ Fits b.data 1 P := by
  have size (bin : Binary P) : 11066≤P := (show P%16384=11066 from bin) ▸ Nat.mod_le P 16384
  have cost : 154*3^b.data.odds+b.data.intercept ≤ 2^b.data.period*11066 := by cases b <;> decide +kernel
  constructor
  · rintro ⟨bin,tern⟩
    refine ⟨bin,?_,?_⟩
    · simpa [OriginalIntrinsicAffineChain.offset] using cost.trans (Nat.mul_le_mul_left _ (size bin))
    · simpa [OriginalIntrinsicAffineChain.offset] using tern
  · rintro ⟨bin,_,tern⟩
    exact ⟨bin,by simpa [OriginalIntrinsicAffineChain.offset] using tern⟩

theorem single {b : Family} {P : ℕ} (active : Active b P) (sparse : S P) :
    ∃ C, b.data.Edge P C ∧ S C ∧ Earlier V P C ∧ least C<least P ∧ price C<price P ∧ Coupled P C := by
  obtain ⟨bin,fit⟩:=active_iff.mp active
  obtain ⟨C,bal,physical,rr,early,link⟩:=recover bin fit sparse
  have edge : b.data.Edge P C := by
    change 3^b.data.odds*C+b.data.intercept=2^b.data.period*P
    simpa [Balance,OriginalIntrinsicAffineChain.offset] using bal.symm
  exact ⟨C,edge,physical.last.sparse b.cert,early,rr.compare.source,rr.compare.vtau,link⟩

/-- Representatives of the terminal ternary class can remain available
for induction after the two outgoing progressions have been removed. -/
theorem terminal_outside {P : ℕ} (tern : P ≡ 10 [MOD 6561]) (b : Family) : ¬Active b P := by
  rintro ⟨bin,active⟩
  have slim : 6561 ∣ 9*3^b.data.odds := by cases b <;> decide +kernel
  have same:=(tern.mul_left (2^b.data.period)).symm.trans (active.of_dvd slim)
  have impossible : ¬ 2^b.data.period*10 ≡ 3^b.data.odds+b.data.intercept [MOD 6561] := by
    cases b <;> decide +kernel
  exact impossible same

#print axioms recover
#print axioms single
#print axioms terminal_outside
end CollatzConjecture.OriginalIntrinsicSignedReductions
