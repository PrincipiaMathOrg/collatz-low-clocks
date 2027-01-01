import Collatz.Community.Ledger.OriginalDisjointCycleTerminal
import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal
import Collatz.Community.Ledger.OriginalRepeatableTerminalAddresses
import Collatz.Community.Ledger.OriginalTerminalRankOwnership
import Collatz.Community.Ledger.TauRankReduction

/-! # Simultaneous original and least-source descent along the three repeatable chains

An outgoing affine edge fixes eight ternary digits of its parent. The
physical binary address then identifies its least live source as the
source from row zero. Each child retains a live row-zero source, which
suffices for strict decrease even when its final ternary address is free.
-/
namespace CollatzConjecture.OriginalRepeatableChainRanks

open Function TriplingOneFamilySparseRequests LeastLiveSourceRank
open TriplingMersenneSupport (S paperRequests)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalSeparatedCycleBlocks (Parameters Certified Node)
open OriginalRepeatingMeetingResidual (Admitted)
open OneFamilyChainEndToEnd (V)
open OriginalTerminalRankOwnership (Class Interior Mixed zeroRay)
open private raw_return from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 12000

noncomputable abbrev least (P : ℕ) := tau Nat.size paperRequests P
noncomputable abbrev price := TauRankReduction.Vtau Nat.size paperRequests

/-- Survival of the native row gives an upper bound on the actual least
source independently of all other rows. -/
theorem native_bound {P : ℕ} (large : 154≤P) (phase : P%144=10) (live : RowLive P) :
    least P≤rowSource P := by
  let t:=P/144-1
  have par : parent zeroRay t=P := by
    have eqn:=Nat.mod_add_div P 144
    change 154+144*(P/144-1)=P
    omega
  have src:=(OriginalTerminalRankOwnership.row_zero_source t).trans (congrArg rowSource par)
  have real : drops (source zeroRay t) (source zeroRay t).size (source zeroRay t)=false := by
    rw [src]
    exact live
  have bound:=tau_le (fuel:=Nat.size) OriginalTerminalRankOwnership.zero_mem real
  rwa [par,src] at bound

private theorem outgoing {Q I A P C a : ℕ} (edge : Q*C+I=A*P) (unit : Nat.Coprime 6561 A)
    (zero : Q ≡ 0 [MOD 6561]) (same : I ≡ A*a [MOD 6561]) : P ≡ a [MOD 6561] := by
  apply Nat.ModEq.cancel_left_of_coprime unit
  rw [←edge]
  exact ((zero.mul_right C).add_right I).trans (by simpa only [Nat.zero_mul,Nat.zero_add] using same)

private theorem join {P a b : ℕ} (binary : P ≡ b [MOD 16384]) (fits : b ≡ a [MOD 16384])
    (ternary : P ≡ a [MOD 6561]) : P ≡ a [MOD OriginalTerminalRankOwnership.modulus] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16384:ℕ).Coprime 6561)).mp ⟨binary.trans fits,ternary⟩

private theorem separated_binary {f : Parameters} {lo up H P : ℕ} (cert : Certified f lo up)
    (digits : 14≤f.loss) (fix : 2^14∣f.mass 11066) (node : Node f H P) : P ≡ 11066 [MOD 16384] := by
  have enough : 14 ≤ max H ((P.log2+1)/3)+f.loss := digits.trans (Nat.le_add_left ..)
  have atP : 2^14∣f.mass P := (pow_dvd_pow 2 enough).trans node.address
  apply Nat.ModEq.cancel_left_of_coprime (cert.binary_unit.pow_left 14)
  exact Nat.ModEq.add_right_cancel' f.intercept ((Nat.modEq_zero_iff_dvd.mpr atP).trans
    (Nat.modEq_zero_iff_dvd.mpr fix).symm)

theorem binary290 {H P : ℕ} (node : OriginalDisjointCycleTerminal.Node H P) : P ≡ 11066 [MOD 16384] :=
  separated_binary OriginalDisjointCycleTerminal.certified (by decide) (by decide +kernel) node

theorem binary328 {H P : ℕ} (node : OriginalTransientUpperCycleTerminal.Node H P) : P ≡ 11066 [MOD 16384] :=
  separated_binary OriginalTransientUpperCycleTerminal.certified (by decide) (by decide +kernel) node

theorem binary312 {P : ℕ} (node : Admitted P) : P ≡ 15162 [MOD 16384] :=
  (node.1.1.of_dvd (by decide +kernel)).trans (by decide +kernel)

theorem parent290 {H P C : ℕ} (node : OriginalDisjointCycleTerminal.Node H P)
    (edge : OriginalDisjointCycleChart.Edge P C) : Interior P :=
  Or.inl (join (binary290 node) (by decide +kernel)
    (outgoing edge (by decide +kernel) (by decide +kernel) (by decide +kernel)))

theorem parent328 {H P C : ℕ} (node : OriginalTransientUpperCycleTerminal.Node H P)
    (edge : OriginalTransientUpperCycleChart.Edge P C) : Mixed P :=
  join (binary328 node) (by decide +kernel)
    (outgoing edge (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem parent312 {P C : ℕ} (node : Admitted P) (edge : OriginalRepeatingMeetingChart.Edge P C) :
    Interior P :=
  Or.inr (join (binary312 node) (by decide +kernel)
    (outgoing edge (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- Pricing and strictness attached to an actual original-pair comparison. -/
structure Step (P C : ℕ) : Prop where
  sparse : S P
  child_sparse : S C
  owner : least P=rowSource P
  smaller : C<P
  original : V C<V P
  source : least C<least P

private theorem price_step {P C : ℕ} (p : S P) (c : S C) (positive : 0<C) (small : C<P)
    (parent_exact : least P=rowSource P) (child_bound : least C≤rowSource C) : Step P C := by
  have less : rowSource C<rowSource P := by unfold rowSource; omega
  have parent_price : V P=P := rank_at_sparse p
  have child_price : V C=C := rank_at_sparse c
  exact ⟨p,c,parent_exact,small,by rwa [child_price,parent_price],
    (child_bound.trans_lt less).trans_eq parent_exact.symm⟩

theorem Step.vtau {P C : ℕ} (step : Step P C) : price C<price P := by
  have child : price C=least C := TauRankReduction.vtau_sparse step.child_sparse
  have parent : price P=least P := TauRankReduction.vtau_sparse step.sparse
  simpa only [child,parent] using step.source

/-- The original affine edge is retained at every step, together with
its two strict rank inequalities and the ordinary clock of its source. -/
inductive Ranked (edge : ℕ→ℕ→Prop) (period offset : ℕ) : ℕ→ℕ→ℕ→Prop where
  | zero {Z} (large : 154≤Z) (sparse : S Z) : Ranked edge period offset 0 Z Z
  | succ {k P C Z} (actual : edge P C) (paid : Step P C)
      (contact : T^[period+offset] (rowSource C)=T^[offset] (rowSource P))
      (tail : Ranked edge period offset k C Z) : Ranked edge period offset (k+1) P Z

private theorem separated {f : Parameters} {lo up H k P Z : ℕ} (cert : Certified f lo up)
    (owns : ∀ {B C}, Node f H B → f.Edge B C → least B=rowSource B)
    (way : OriginalSeparatedCycleBlocks.Run f H k P Z) : Ranked f.Edge f.period (up+2) k P Z := by
  induction way with
  | zero n => exact .zero n.large n.sparse
  | @succ k P C Z n edge tail ih =>
    have inn:=tail.first
    have paid:=price_step n.sparse inn.sparse ((by decide : 0<154).trans_le inn.large)
      (OriginalSeparatedCycleBlocks.bounds cert edge inn.large).1 (owns n edge)
      (native_bound inn.large inn.profile inn.live)
    exact .succ edge paid (by simpa only [Nat.add_assoc] using raw_return cert edge n.near up le_rfl) ih

theorem run290 {H k P Z : ℕ} (way : OriginalDisjointCycleTerminal.Run H k P Z) :
    Ranked OriginalDisjointCycleChart.Edge 290 2 k P Z :=
  separated OriginalDisjointCycleTerminal.certified
    (fun n edge=>OriginalTerminalRankOwnership.interior_tau_eq (parent290 n edge) n.sparse) way

theorem run328 {H k P Z : ℕ} (way : OriginalTransientUpperCycleTerminal.Run H k P Z) :
    Ranked OriginalTransientUpperCycleChart.Edge 328 6 k P Z :=
  separated OriginalTransientUpperCycleTerminal.certified
    (fun n edge=>OriginalTerminalRankOwnership.mixed_tau_eq (parent328 n edge) n.live) way

theorem run312 {k P Z : ℕ} (way : OriginalRepeatingMeetingChains.Run k P Z) :
    Ranked OriginalRepeatingMeetingChart.Edge 312 303 k P Z := by
  induction way with
  | zero n => exact .zero (OriginalRepeatingMeetingResidual.large n.1.1) (OriginalRepeatingMeetingResidual.sparse n)
  | @succ k P C Z n edge tail ih =>
    have inn:=tail.first
    have size:=OriginalRepeatingMeetingResidual.large inn.1.1
    have parent_s:=OriginalRepeatingMeetingResidual.sparse n
    have small:=edge.contracts
    have paid:=price_step parent_s (OriginalRepeatingMeetingResidual.sparse inn)
      ((by decide : 0<154).trans_le size) (by omega)
      (OriginalTerminalRankOwnership.interior_tau_eq (parent312 n edge) parent_s)
      (native_bound size inn.2 inn.1.2)
    exact .succ edge paid (edge.source_return n.1.1) ih

theorem terminal290 {H k P Z : ℕ} (way : OriginalDisjointCycleTerminal.Run H k P Z)
    (ternary : Z ≡ 10 [MOD 3^8]) : least Z=rowSource Z :=
  OriginalTerminalRankOwnership.tau_eq (OriginalTerminalRankOwnership.of_coordinates
    (.inr (binary290 way.last)) ternary) way.last.sparse

theorem terminal328 {H k P Z : ℕ} (way : OriginalTransientUpperCycleTerminal.Run H k P Z)
    (ternary : Z ≡ 10 [MOD 3^8]) : least Z=rowSource Z :=
  OriginalTerminalRankOwnership.tau_eq (OriginalTerminalRankOwnership.of_coordinates
    (.inr (binary328 way.last)) ternary) way.last.sparse

theorem terminal312 {k P Z : ℕ} (way : OriginalRepeatingMeetingChains.Run k P Z)
    (ternary : Z ≡ 10 [MOD 3^8]) : least Z=rowSource Z :=
  OriginalTerminalRankOwnership.tau_eq (OriginalTerminalRankOwnership.of_coordinates
    (.inl (binary312 way.last)) ternary) (OriginalRepeatingMeetingResidual.sparse way.last)

private theorem Ranked.ordered {e n h k P Z} (way : Ranked e n h k P Z) :
    154≤Z ∧ Z≤P ∧ V Z≤V P ∧ least Z≤least P := by
  induction way with
  | zero large _ => exact ⟨large,le_rfl,le_rfl,le_rfl⟩
  | succ _ paid _ _ ih => exact ⟨ih.1,ih.2.1.trans paid.smaller.le,ih.2.2.1.trans paid.original.le,
      ih.2.2.2.trans paid.source.le⟩

private theorem Ranked.last_sparse {e n h k P Z} (way : Ranked e n h k P Z) : S Z := by
  induction way <;> assumption

theorem Ranked.compare {e n h k P Z} (way : Ranked e n h (k+1) P Z) : Step P Z := by
  cases way with
  | succ _ paid _ tail =>
    obtain ⟨_,size,orig,src⟩:=tail.ordered
    exact ⟨paid.sparse,tail.last_sparse,paid.owner,size.trans_lt paid.smaller,orig.trans_lt paid.original,src.trans_lt paid.source⟩

theorem Ranked.clocks {e n h k P Z} (way : Ranked e n h k P Z) :
    T^[n*k+h] (rowSource Z)=T^[h] (rowSource P) := by
  induction way with
  | zero => simp
  | @succ k P C Z _ _ hit _ ih =>
    rw [show n*(k+1)+h=n+(n*k+h) by rw [Nat.mul_succ]; omega,iterate_add_apply,ih,←iterate_add_apply,hit]

/-- A positive run gives Step at the least-source rank for the outer
parent using the terminal's native source as its single smaller partner. -/
theorem Ranked.callback {e n h k P Z K} (way : Ranked e n h (k+1) P Z)
    (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests K)
    {A : ℕ→Prop} (inv : ∀ x, A x ↔ A (T x))
    (below : TriplingAgreementBelowWith price A P) : Q A P := by
  have comp:=way.compare
  have large:=way.ordered.1
  have strict:=comp.smaller
  have small : rowSource Z<rowSource P := by unfold rowSource; omega
  have yp : 0<rowSource Z := by unfold rowSource; omega
  exact TauRankReduction.step_tau_meeting raw bounds inv (by omega) comp.sparse yp small comp.owner.ge
    below way.clocks.symm

/-- Each member is an actual published run, with the rank certificates
for all of its edges and the exact native cutoff at its fourth-residual terminal. -/
def Realized (run edge : ℕ→ℕ→Prop) (period offset k s L : ℕ) : Prop :=
  ∃ P Z, L<Z ∧ run P Z ∧ Ranked edge period offset k P Z ∧
    TriplingFullHorizonResidual.Residual4 Z ∧ Z ≡ 10 [MOD 3^s] ∧ least Z=rowSource Z

private theorem retain {r e : ℕ→ℕ→Prop} {n h k s L : ℕ} (precision : 8 ≤ s)
    (rates : ∀ {P Z}, r P Z → Ranked e n h k P Z)
    (last : ∀ {P Z}, r P Z → Z ≡ 10 [MOD 3^8] → least Z=rowSource Z)
    (family : ∃ P Z, L<Z ∧ r P Z ∧ TriplingFullHorizonResidual.Residual4 Z ∧ Z ≡ 10 [MOD 3^s]) :
    Realized r e n h k s L := by
  obtain ⟨P,Z,big,way,res,near⟩:=family
  exact ⟨P,Z,big,way,rates way,res,near,last way (near.of_dvd (pow_dvd_pow 3 precision))⟩

/-- All three constructions realize every finite depth cofinally at their
actual fourth-residual terminals, with any given precision of at least
eight ternary digits. The counting estimate is used only for existence. -/
theorem cofinal (cz : WidePaidDiophantine.CZRational23) (k H s L : ℕ) (precision : 8 ≤ s) :
    Realized (OriginalDisjointCycleTerminal.Run H k) OriginalDisjointCycleChart.Edge 290 2 k s L ∧
    Realized (OriginalTransientUpperCycleTerminal.Run H k) OriginalTransientUpperCycleChart.Edge 328 6 k s L ∧
    Realized (OriginalRepeatingMeetingChains.Run k) OriginalRepeatingMeetingChart.Edge 312 303 k s L := by
  refine ⟨retain precision run290 terminal290 ?_,retain precision run328 terminal328 ?_,
    retain precision run312 terminal312 ?_⟩
  · exact OriginalSeparatedCycleBlocks.cofinal_address OriginalDisjointCycleTerminal.certified cz k H s L
  · exact OriginalSeparatedCycleBlocks.cofinal_address OriginalTransientUpperCycleTerminal.certified cz k H s L
  · exact OriginalRepeatingMeetingTerminal.cofinal_address cz k s L

#print axioms run290
#print axioms run328
#print axioms run312
#print axioms terminal290
#print axioms terminal328
#print axioms terminal312
#print axioms Ranked.callback
#print axioms cofinal
end CollatzConjecture.OriginalRepeatableChainRanks
