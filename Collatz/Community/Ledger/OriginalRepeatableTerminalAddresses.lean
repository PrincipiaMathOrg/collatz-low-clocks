import Collatz.Community.Ledger.OriginalRepeatingMeetingTerminal
import Collatz.Community.Ledger.OriginalSeparatedCycleBlocks

/-! # Prescribed ternary precision on actual fourth-residual terminals

The centered counting witness already belongs to its complete physical
block. Its index shift preserves every ternary digit in the block's
origin address, independently of the depth of the sparse chain. -/
namespace CollatzConjecture.OriginalCenteredReturnFamily

open Filter
open OriginalTransientShortPath (Transient SeedFree)
open OriginalTwelveJointResidual (NoUpper)
open WidePaidDiophantine (CZRational23)
open WidePaidProgression (stride)
set_option Elab.async false

theorem cofinal_address {a : ℕ} {W G : ℕ→Prop} (cz : CZRational23) (positive : 0<a)
    (trans : Transient (9*a-1)) (free : SeedFree (9*a-1)) (blocks : ∀ᶠ m in atTop, Block a W m)
    (rule : ∀ᶠ m in atTop, ∀ P : ℕ, P.log2+1 ≤ 1251*m → W P → NoUpper P (2000*m) → G P)
    (s L : ℕ) : ∃ P>L, G P ∧ P ≡ a [MOD 3^s] := by
  obtain ⟨m₀,eventual⟩:=Filter.eventually_atTop.mp blocks
  obtain ⟨m,late,t,_,high,_,_,good⟩:=witness cz positive trans free blocks rule (L+s+m₀+10)
  have start:=(origin_spec (eventual m (by omega))).2.1
  have moved : parent a W m t ≡ origin a W m [MOD 3^(10*m-1)] := by
    unfold parent stride
    rw [show 2^(1000*m+109)*3^(10*m-1)*t=3^(10*m-1)*(2^(1000*m+109)*t) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  exact ⟨_,by omega,good,(moved.trans start).of_dvd (pow_dvd_pow 3 (by omega : s ≤ 10*m-1))⟩

end CollatzConjecture.OriginalCenteredReturnFamily

namespace CollatzConjecture.OriginalRepeatingMeetingTerminal

open OriginalRepeatingMeetingChains (Run)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open private rule from Collatz.Community.Ledger.OriginalRepeatingMeetingTerminal
open private transient free from Collatz.Community.Ledger.OriginalRepeatingMeetingResidual

theorem cofinal_address (cz : CZRational23) (k s L : ℕ) :
    ∃ P Z, L<Z ∧ Run k P Z ∧ Residual4 Z ∧ Z ≡ 10 [MOD 3^s] := by
  obtain ⟨Z,high,⟨⟨P,way⟩,res⟩,near⟩:=OriginalCenteredReturnFamily.cofinal_address cz
    (by decide) transient free (block k) (rule k) s L
  exact ⟨P,Z,high,way,res,near⟩

#print axioms cofinal_address
end CollatzConjecture.OriginalRepeatingMeetingTerminal

namespace CollatzConjecture.OriginalSeparatedCycleBlocks

open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open private rule transient free from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks

theorem cofinal_address {f : Parameters} {lo up : ℕ} (cert : Certified f lo up) (cz : CZRational23)
    (k H s L : ℕ) :
    ∃ P Z, L<Z ∧ Run f H k P Z ∧ Residual4 Z ∧ Z ≡ 10 [MOD 3^s] := by
  obtain ⟨Z,high,⟨⟨P,way⟩,res⟩,near⟩:=OriginalCenteredReturnFamily.cofinal_address cz
    (by decide) transient free (block cert k H) (rule k H) s L
  exact ⟨P,Z,high,way,res,near⟩

#print axioms cofinal_address
end CollatzConjecture.OriginalSeparatedCycleBlocks
