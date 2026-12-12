import Collatz.Community.Ledger.OriginalTerminalMeetingContrast
import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal
import Collatz.Community.Ledger.WidePaidSeparation

/-! # Opposite literal returns for nearly identical fourth-residual terminals

The 290-step and 328-step chains have the same terminal residue modulo
`2^147 * 3^s` for any prescribed `s`. The next binary digit differs.
At positive depth precisely the upper, respectively lower, trajectory
of the terminal visits its outer parent's corresponding initial value
in the observed window. Both arms still connect the original pairs.
-/
namespace CollatzConjecture.OriginalDisjointCycleOrientation

open Function
open OriginalSinglePairReduction (upper Coupled)
open OriginalFiniteGateReduction (Earlier)
open OriginalSeparatedCycleBlocks (Parameters Certified Separate)
open OneFamilyChainEndToEnd (V)
open WidePaidDiophantine (CZRational23)
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 14000

abbrev horizon (k H : ℕ) := max (max H 301) (328*k+148)
private abbrev common : ℕ := 158081371251328632040485916676592550289828666

private theorem address {f : Parameters} {lo up : ℕ} (cert : Certified f lo up)
    {k H Z r : ℕ} (node : OriginalSeparatedCycleBlocks.Node f (horizon k H) Z)
    (root : 2^148 ∣ f.mass r) : Z ≡ r [MOD 2^148] := by
  have h : 148 ≤ horizon k H := (by omega : 148 ≤ 328*k+148).trans (le_max_right ..)
  have near : 2^148 ∣ f.mass Z := (pow_dvd_pow 2 (h.trans <| (le_max_left ..).trans
    (Nat.le_add_right _ f.loss))).trans node.address
  exact Nat.ModEq.cancel_left_of_coprime (cert.binary_unit.pow_left 148)
    (Nat.ModEq.add_right_cancel' f.intercept ((Nat.modEq_zero_iff_dvd.mpr near).trans
      (Nat.modEq_zero_iff_dvd.mpr root).symm))

theorem single {f : Parameters} {lo up H k P Z : ℕ} (cert : Certified f lo up)
    (way : OriginalSeparatedCycleBlocks.Run f H (k+1) P Z) : Earlier V P Z ∧ Coupled P Z := by
  have large:=way.last.large
  have phase:=way.last.profile
  exact ⟨⟨by omega,by omega,way.strict_rank cert⟩,
    .inl ⟨⟨lo,_,(way.lower_clock cert).symm⟩,⟨up,_,(way.upper_clock cert).symm⟩⟩⟩

def Visits (h x y : ℕ) : Prop := ∃ j, 0<j ∧ j ≤ h ∧ T^[j] x=y

structure Paired (k H s L P X Q Y : ℕ) : Prop where
  large : L<X ∧ L<Y
  first : OriginalDisjointCycleTerminal.Run (horizon k H) k P X
  second : OriginalTransientUpperCycleTerminal.Run (horizon k H) k Q Y
  remaining : OriginalRepeatableOriginalPairs.Remaining X ∧ OriginalRepeatableOriginalPairs.Remaining Y
  ternary : X ≡ 10 [MOD 3^s] ∧ Y ≡ 10 [MOD 3^s]
  shared : X ≡ Y [MOD 2^147*3^s]
  distinct : ¬ X ≡ Y [MOD 2^148]
  first_lower : ¬Visits (max (horizon k H) ((X.log2+1)/3)) X P
  second_upper : ¬Visits (max (horizon k H) ((Y.log2+1)/3)) (upper Y) (upper Q)
  first_upper : 0<k → Visits (horizon k H) (upper X) (upper P)
  second_lower : 0<k → Visits (horizon k H) Y Q

theorem paired (cz : CZRational23) (k H s L : ℕ) : ∃ P X Q Y, Paired k H s L P X Q Y := by
  obtain ⟨P,X,hx,a,rx,tx⟩:=OriginalSeparatedCycleBlocks.cofinal_address
    OriginalDisjointCycleTerminal.certified cz k (horizon k H) s L
  obtain ⟨Q,Y,hy,b,ry,ty⟩:=OriginalSeparatedCycleBlocks.cofinal_address
    OriginalTransientUpperCycleTerminal.certified cz k (horizon k H) s L
  have ax : X ≡ common+2^147 [MOD 2^148] :=
    address OriginalDisjointCycleTerminal.certified a.last (by decide +kernel)
  have by' : Y ≡ common [MOD 2^148] :=
    address OriginalTransientUpperCycleTerminal.certified b.last (by decide +kernel)
  have div : 2^147 ∣ (2:ℕ)^148 := pow_dvd_pow 2 (by decide)
  have first147 := (ax.of_dvd div).trans
    ((by decide +kernel : common+2^147 ≡ common [MOD 2^147]).trans (by'.of_dvd div).symm)
  have combined:=(Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow 147 s)).mp
    ⟨first147,tx.trans ty.symm⟩
  have retained:=OriginalTerminalMeetingContrast.retained_of_residue
    ((by'.of_dvd (by decide +kernel : 16384 ∣ 2^148)).trans (by decide +kernel)) ry
  have total : 328*k+148 ≤ horizon k H := le_max_right .. 
  refine ⟨P,X,Q,Y,⟨⟨hx,hy⟩,a,b,⟨OriginalTerminalMeetingContrast.retained a.last rx,retained⟩,
    ⟨tx,ty⟩,combined,fun h=>(by decide +kernel : ¬common+2^147 ≡ common [MOD 2^148])
      (ax.symm.trans (h.trans by')),?_,?_,?_,?_⟩⟩
  · rintro ⟨j,pos,time,eqn⟩
    exact OriginalDisjointCycleTerminal.Node.no_lower_return a.last a.first pos time eqn
  · rintro ⟨j,pos,time,eqn⟩
    exact OriginalTransientUpperCycleTerminal.Node.no_upper_return b.last b.first pos time eqn
  · intro pos
    exact ⟨290*k,by omega,by omega,OriginalDisjointCycleTerminal.Run.upper a⟩
  · intro pos
    exact ⟨328*k,by omega,by omega,OriginalTransientUpperCycleTerminal.Run.lower b⟩

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

theorem cofinal (k H s L : ℕ) : ∃ P X Q Y, Paired k H s L P X Q Y :=
  paired estimate k H s L

/-- A terminal residue cannot select whether its lower arm visits the
chosen outer parent's initial value, even when the chain length is fixed. -/
theorem no_lower_decision (k H s L : ℕ) (positive : 0<k) (F : ℕ→Prop) :
    ¬ (∀ P Z, L<Z → OriginalRepeatableOriginalPairs.Remaining Z →
      (OriginalDisjointCycleTerminal.Run (horizon k H) k P Z ∨
       OriginalTransientUpperCycleTerminal.Run (horizon k H) k P Z) →
      (Visits (horizon k H) Z P ↔ F (Z%(2^147*3^s)))) := by
  intro rule
  obtain ⟨P,X,Q,Y,pair⟩:=paired estimate k H s L
  have pos:=(rule Q Y pair.large.2 pair.remaining.2 (.inr pair.second)).mp (pair.second_lower positive)
  have same : X%(2^147*3^s)=Y%(2^147*3^s) := pair.shared
  rw [←same] at pos
  obtain ⟨j,high,clock,hit⟩:=(rule P X pair.large.1 pair.remaining.1 (.inl pair.first)).mpr pos
  exact pair.first_lower ⟨j,high,clock.trans (le_max_left ..),hit⟩

#print axioms single
#print axioms paired
#print axioms no_lower_decision
end CollatzConjecture.OriginalDisjointCycleOrientation
