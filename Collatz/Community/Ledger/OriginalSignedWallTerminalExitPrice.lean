import Collatz.Community.Ledger.OriginalSignedWallTerminalExit
import Collatz.Community.Ledger.OriginalSignedWallIterationRankCallback

/-! # Exact original ranks after the terminal crossed reduction

The new exit pays the full tariff after 528 stationary edges counted
from their common source, or 527 counted after the genuine first edge.
The exit equation forces its child into a large residue class, which
controls the affine constant on the expensive side of each cutoff.
-/
namespace CollatzConjecture.OriginalSignedWallTerminalExitPrice

open OriginalSignedWallIteration (A Q Run centered ExactChain)
open OriginalSignedWallIterationTariff (tariff geometric)
open OriginalSignedWallTerminalExit (Exit)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)

private abbrev E : ℕ := 2^30
private abbrev L : ℕ := 3^19
private abbrev D : ℕ := 7551629537
private abbrev K : ℕ := 1747985061190
private abbrev G : ℕ := 1355769307

private theorem form {Z Y : ℕ} (exit : Exit Z Y) : L*Y+G=E*Z := by
  have eqn:=exit.equation
  rw [show 7798220251=G+E*6 by decide +kernel,Nat.mul_add,←Nat.add_assoc] at eqn
  exact Nat.add_right_cancel eqn

/-- The minimum residue of every child already suffices to separate
the strict inequalities below. -/
theorem floor {Z Y : ℕ} (exit : Exit Z Y) : 328092159≤Y := by
  have zero : L*Y+G ≡ 0 [MOD E] := Nat.modEq_zero_iff_dvd.mpr ⟨Z,form exit⟩
  have same:=zero.trans (by decide +kernel : 0 ≡ L*328092159+G [MOD E])
  have rem:=Nat.ModEq.cancel_left_of_coprime (by decide +kernel : E.Coprime L)
    (Nat.ModEq.add_right_cancel' G same)
  change Y%E=328092159%E at rem
  calc 328092159 = Y%E := (rem.trans (by decide +kernel)).symm
       _ ≤ Y := Nat.mod_le Y E

private theorem centered_upper {Z Y : ℕ} (exit : Exit Z Y) : E*centered Z≤D*L*(Y+232) := calc
  _ = D*(E*Z)+E*K := by unfold centered;ring
  _ = D*(L*Y)+(D*G+E*K) := by rw [←form exit];ring
  _ ≤ D*(L*Y)+D*L*232 := Nat.add_le_add_left (by decide +kernel) _
  _ = _ := by ring

private theorem before {k : ℕ} (early : k≤527) : L*Q^k≤1750000*E*A^k := by
  obtain ⟨r,eqn⟩:=Nat.exists_eq_add_of_le early
  have scaled : A^r*(L*Q^k)≤A^r*(1750000*E*A^k) := calc
    _ ≤ Q^r*(L*Q^k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = L*(Q^r*Q^k) := by ring
    _ = L*Q^527 := by rw [←pow_add,eqn,Nat.add_comm r k]
    _ ≤ 1750000*E*A^527 := by decide +kernel
    _ = _ := by rw [eqn,pow_add];ring
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

set_option exponentiation.threshold 600 in
private theorem after {k : ℕ} (long : 528≤k) : tariff*E*A^k<L*Q^k := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le long
  calc tariff*E*A^(528+r) = (tariff*E*A^528)*A^r := by rw [pow_add];ring
       _ < (L*Q^528)*A^r := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
       _ ≤ (L*Q^528)*Q^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
       _ = _ := by rw [pow_add];ring

private theorem expensive {k B Z Y : ℕ} (early : k≤527)
    (bound : A^k*centered B≤Q^k*centered Z) (exit : Exit Z Y) : B<tariff*Y := by
  have lower : D*B≤centered B := Nat.le_add_right _ _
  have scaled : (E*A^k)*(D*B)≤(E*A^k)*(D*(1750000*(Y+232))) := calc
    _ ≤ (E*A^k)*centered B := Nat.mul_le_mul_left _ lower
    _ = E*(A^k*centered B) := by ring
    _ ≤ E*(Q^k*centered Z) := Nat.mul_le_mul_left _ bound
    _ = Q^k*(E*centered Z) := by ring
    _ ≤ Q^k*(D*L*(Y+232)) := Nat.mul_le_mul_left _ (centered_upper exit)
    _ = (L*Q^k)*(D*(Y+232)) := by ring
    _ ≤ (1750000*E*A^k)*(D*(Y+232)) := Nat.mul_le_mul_right _ (before early)
    _ = _ := by ring
  have inner:=Nat.le_of_mul_le_mul_left scaled (by positivity)
  have upper:=Nat.le_of_mul_le_mul_left inner (by decide : 0<D)
  have large:=floor exit
  change B<1769481*Y
  omega

private theorem paid {k B Z Y : ℕ} (long : 528≤k)
    (bound : Q^k*Z≤A^k*B) (exit : Exit Z Y) : tariff*Y<B := by
  have exit_drop : L*Y<E*Z := by rw [←form exit];exact Nat.lt_add_of_pos_right (by decide)
  apply Nat.lt_of_mul_lt_mul_left (a:=E*A^k)
  calc (E*A^k)*(tariff*Y) = (tariff*E*A^k)*Y := by ring
       _ ≤ (L*Q^k)*Y := Nat.mul_le_mul_right _ (after long).le
       _ = Q^k*(L*Y) := by ring
       _ < Q^k*(E*Z) := Nat.mul_lt_mul_of_pos_left exit_drop (by positivity)
       _ = E*(Q^k*Z) := by ring
       _ ≤ E*(A^k*B) := Nat.mul_le_mul_left _ bound
       _ = _ := by ring

/-- The exact cutoff measured from the stationary source. -/
theorem stationary_threshold {k C Z Y : ℕ} (run : Run k C Z) (exit : Exit Z Y) :
    tariff*Y<C ↔ 528≤k := by
  constructor
  · intro fits
    by_contra! early
    exact (not_lt_of_ge (expensive (by omega) run.balance.symm.le exit).le) fits
  · intro long
    exact paid long (geometric run (by omega)).le exit

/-- Counting the initial genuine crossed edge shifts the cutoff by one. -/
theorem first_threshold {k B C Z Y : ℕ} (start : Q*C+3009986450758=A*(B+6))
    (run : Run k C Z) (exit : Exit Z Y) : tariff*Y<B ↔ 527≤k := by
  have first : Q*C+1360719009094=A*B := by
    rw [show 3009986450758=1360719009094+A*6 by decide +kernel,Nat.mul_add,←Nat.add_assoc] at start
    exact Nat.add_right_cancel start
  have coeff : A*centered B≤Q*centered C := calc
    _ = D*(A*B)+A*K := by unfold centered;ring
    _ = D*(Q*C)+(D*1360719009094+A*K) := by rw [←first];ring
    _ ≤ D*(Q*C)+Q*K := Nat.add_le_add_left (by decide +kernel) _
    _ = _ := by unfold centered;ring
  constructor
  · intro fits
    by_contra! early
    have combined : A^(k+1)*centered B≤Q^(k+1)*centered Z := calc
      _ = A^k*(A*centered B) := by rw [pow_succ];ring
      _ ≤ A^k*(Q*centered C) := Nat.mul_le_mul_left _ coeff
      _ = Q*(A^k*centered C) := by ring
      _ = _ := by rw [←run.balance,pow_succ];ring
    exact (not_lt_of_ge (expensive (by omega) combined exit).le) fits
  · intro long
    apply paid (k:=k+1) (by omega) _ exit
    calc Q^(k+1)*Z = Q*(Q^k*Z) := by rw [pow_succ];ring
         _ ≤ Q*(A^k*C) := Nat.mul_le_mul_left _ (geometric run (by omega)).le
         _ = A^k*(Q*C) := by ring
         _ ≤ A^k*(A*B) := Nat.mul_le_mul_left _ (by rw [←first];exact Nat.le_add_right _ _)
         _ = _ := by rw [pow_succ];ring

/-- The new child is outside the original sparse domain by its residue
modulo 144, hence its full tariff is the actual original rank. -/
theorem exit_rank {Z Y : ℕ} (exit : Exit Z Y) : ¬S Y ∧ V Y=tariff*Y := by
  have outside : ¬S Y := by
    intro inside
    have profile:=TriplingOneFamilySparseRequests.sparse_profile inside
    have crossed:=exit.profile
    omega
  refine ⟨outside,?_⟩
  unfold V TriplingOneFamilySparseRequests.rank
  exact ite_eq_right outside

/-- Both exact comparisons hold for the genuine sparse inputs at the
beginning of the full ordinary chain. -/
theorem original_ranks {d k w B C Z Y : ℕ} (chain : ExactChain d k w B C Z) (exit : Exit Z Y) :
    (V Y<V C ↔ 528≤k) ∧ (V Y<V B ↔ 527≤k) := by
  have rankC : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse chain.first.child_sparse
  have rankB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse chain.first.parent_sparse
  rw [(exit_rank exit).2,rankC,rankB]
  exact ⟨stationary_threshold chain.run exit,first_threshold chain.first.same_pair.equation chain.run exit⟩

#print axioms original_ranks
end CollatzConjecture.OriginalSignedWallTerminalExitPrice
