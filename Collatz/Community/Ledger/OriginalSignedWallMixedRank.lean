import Collatz.Community.Ledger.OriginalSignedWallMixedPrice
import Collatz.Community.Ledger.OriginalSignedWallExitIteration
import Collatz.Community.Ledger.OriginalSignedWallIterationRealization

/-! # The exact price of the two successive original-pair reductions

The second run gives its final child the full original tariff. Its
centered balance also controls the centered mass used by the first run.
Composing these two bounds prices the child from both genuine sparse
parents at the beginning of the ordinary comparison.
-/
namespace CollatzConjecture.OriginalSignedWallMixedRank

open OriginalSignedWallIteration (A Q centered ExactChain)
open OriginalSignedWallMixedPrice (E L)
open OriginalSignedWallIterationTariff (tariff)
open OriginalSinglePairReduction (Coupled Invariant upper)
open OneFamilyChainEndToEnd (V)

private abbrev D : ℕ := 7551629537
private abbrev J : ℕ := 88519643
private abbrev G : ℕ := 1355769307

/-- After clearing their denominators, the two centered masses differ
by this fixed positive constant for every physical parent. -/
private theorem shift (x : ℕ) :
    J*centered x=D*OriginalSignedWallExitIteration.centered x+144492746041772734311 := by
  unfold centered OriginalSignedWallExitIteration.centered OriginalSignedWallExitIteration.G
  ring

private theorem exit_bounds {m Z Y : ℕ} (run : OriginalSignedWallExitIteration.Run m Z Y) (nonempty : 0 < m) :
    L^m*Y<E^m*Z ∧ E^m*centered Z≤L^m*centered Y := by
  have rates:=Nat.pow_lt_pow_left (by decide : E<L) nonempty.ne'
  have balance : L^m*OriginalSignedWallExitIteration.centered Y=
      E^m*OriginalSignedWallExitIteration.centered Z := run.balance
  have mass : J*(L^m*Y)+G*L^m = J*(E^m*Z)+G*E^m := calc
    _ = L^m*OriginalSignedWallExitIteration.centered Y := by unfold OriginalSignedWallExitIteration.centered;ring
    _ = E^m*OriginalSignedWallExitIteration.centered Z := balance
    _ = _ := by unfold OriginalSignedWallExitIteration.centered;ring
  constructor
  · by_contra! reversed
    have low:=Nat.mul_le_mul_left J reversed
    have high:=Nat.mul_lt_mul_of_pos_left rates (by decide : 0<G)
    exact (ne_of_gt (add_lt_add_of_le_of_lt low high)) mass
  · refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<J)
    calc J*(E^m*centered Z) = E^m*(J*centered Z) := by ring
         _ = D*(E^m*OriginalSignedWallExitIteration.centered Z)+E^m*144492746041772734311 := by rw [shift];ring
         _ ≤ D*(L^m*OriginalSignedWallExitIteration.centered Y)+L^m*144492746041772734311 := by
           rw [balance]
           exact Nat.add_le_add_left (Nat.mul_le_mul_right _ rates.le) _
         _ = L^m*(J*centered Y) := by rw [shift];ring
         _ = _ := by ring

private theorem floor_or_same {m Z Y : ℕ} (run : OriginalSignedWallExitIteration.Run m Z Y) :
    Z=Y ∨ 328092159≤Y := by
  induction run with
  | zero => exact .inl rfl
  | succ e _ ih =>
    rcases ih with rfl|bound
    · exact .inr (by rw [e.shape.2];exact Nat.le_add_right _ _)
    · exact .inr bound

private theorem endpoint {m Z Y : ℕ} (run : OriginalSignedWallExitIteration.Run m Z Y) (nonempty : 0 < m) :
    328092159≤Y ∧ V Y=tariff*Y := by
  cases m with
  | zero => omega
  | succ m =>
    exact ⟨(floor_or_same run).resolve_left (ne_of_gt run.last.2.1),
      (OriginalSignedWallExitIteration.outside run.last.2.2).2⟩

private theorem stationary_size {k C Z : ℕ} (run : OriginalSignedWallIteration.Run k C Z) :
    Q^k*Z≤A^k*C := by
  cases k with
  | zero => cases run;simp
  | succ k => exact (OriginalSignedWallIterationTariff.geometric run (by omega)).le

private theorem initial {B C : ℕ} (start : Q*C+3009986450758=A*(B+6)) :
    Q*C≤A*B ∧ A*centered B≤Q*centered C := by
  have form : Q*C+1360719009094=A*B := by
    rw [show 3009986450758=1360719009094+A*6 by decide +kernel,Nat.mul_add,←Nat.add_assoc] at start
    exact Nat.add_right_cancel start
  refine ⟨by rw [←form];exact Nat.le_add_right _ _,?_⟩
  calc A*centered B = D*(A*B)+A*1747985061190 := by unfold centered;ring
       _ = D*(Q*C)+(D*1360719009094+A*1747985061190) := by rw [←form];ring
       _ ≤ D*(Q*C)+Q*1747985061190 := Nat.add_le_add_left (by decide +kernel) _
       _ = _ := by unfold centered;ring

private theorem compose {a b l q X Z Y : ℕ} (positive : 0<q)
    (size : q*Z≤a*X) (first : a*centered X≤q*centered Z)
    (decrease : l*Y<b*Z) (last : b*centered Z≤l*centered Y) :
    (q*l)*Y<(a*b)*X ∧ (a*b)*centered X≤(q*l)*centered Y := by
  constructor
  · calc (q*l)*Y = q*(l*Y) := Nat.mul_assoc ..
         _ < q*(b*Z) := Nat.mul_lt_mul_of_pos_left decrease positive
         _ = b*(q*Z) := by ring
         _ ≤ b*(a*X) := Nat.mul_le_mul_left _ size
         _ = _ := by ring
  · calc (a*b)*centered X = b*(a*centered X) := by ring
         _ ≤ b*(q*centered Z) := Nat.mul_le_mul_left _ first
         _ = q*(b*centered Z) := by ring
         _ ≤ q*(l*centered Y) := Nat.mul_le_mul_left _ last
         _ = _ := by ring

/-- The same terminal physical child has two exact prices, depending
on which of the two original sparse parents supplies the induction bound. -/
theorem original_ranks {d k w B C Z m Y : ℕ} (chain : ExactChain d k w B C Z)
    (escape : OriginalSignedWallExitIteration.Run m Z Y) (nonempty : 0 < m) :
    (V Y<V C ↔ 6901≤13*k+38*m) ∧ (V Y<V B ↔ 6901≤13*(k+1)+38*m) := by
  obtain ⟨drop,shifted⟩:=exit_bounds escape nonempty
  have fromC:=compose (by positivity : 0<Q^k) (stationary_size chain.run) chain.run.balance.symm.le drop shifted
  obtain ⟨small,coeff⟩:=initial chain.first.same_pair.equation
  have joined:=compose (by decide : 0<Q) small coeff fromC.1 fromC.2
  have fromB : (Q^(k+1)*L^m)*Y<(A^(k+1)*E^m)*B ∧
      (A^(k+1)*E^m)*centered B≤(Q^(k+1)*L^m)*centered Y := by
    simpa only [pow_succ',Nat.mul_assoc] using joined
  obtain ⟨lower,rankY⟩:=endpoint escape nonempty
  have rankC : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse chain.first.child_sparse
  have rankB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse chain.first.parent_sparse
  rw [rankY,rankC,rankB]
  exact ⟨OriginalSignedWallMixedPrice.threshold (n:=k) (m:=m) lower fromC.1 fromC.2,
    OriginalSignedWallMixedPrice.threshold (n:=k+1) (m:=m) lower fromB.1 fromB.2⟩

/-- Both starting pairs have ordinary componentwise meetings with the
same final pair. No intermediate sparse membership is required. -/
theorem paths {d k w B C Z m Y : ℕ} (chain : ExactChain d k w B C Z)
    (escape : OriginalSignedWallExitIteration.Run m Z Y) : Coupled B Y ∧ Coupled C Y := by
  have phase : Z%16=10 := by have p:=chain.profile;omega
  have rest:=(chain.run.coupled chain.dyadic).trans (escape.coupled (.inl phase))
  exact ⟨chain.first.same_pair.coupled.trans rest,rest⟩

/-- At the exact original-parent price, one admitted endpoint suffices
for the ordinary induction callback. -/
theorem callback {d k w B C Z m Y : ℕ} (chain : ExactChain d k w B C Z)
    (escape : OriginalSignedWallExitIteration.Run m Z Y) (nonempty : 0 < m) (admitted : Y%9=1)
    (paid : 6901≤13*(k+1)+38*m) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P B) : P B ↔ P (upper B) := by
  have positive : 0<Y := by have floor:=(endpoint escape nonempty).1;omega
  exact ((paths chain escape).1.agreement inv).mpr (below Y positive admitted
    ((original_ranks chain escape nonempty).2.mpr paid))

#print axioms original_ranks
#print axioms callback
end CollatzConjecture.OriginalSignedWallMixedRank
