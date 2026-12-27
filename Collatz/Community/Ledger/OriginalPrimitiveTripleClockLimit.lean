import Collatz.Community.Ledger.OriginalPrimitiveClockObstruction

/-! # Exact depth of the 45-tick primitive lower meeting

On the binary address of the 45/56/67 simultaneous lower meeting,
only depths zero, one and two admit uniform fixed-clock meetings
beginning at clock 45. The terminal clock can be chosen freely.
-/
namespace CollatzConjecture.OriginalPrimitiveTripleClockLimit
open Function
open OriginalRowZeroPrimitiveChains (mass)
open OriginalPrimitiveClockObstruction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 6000

private theorem ternary {k B C B' C' : ℕ} (one : Balance k B C)
    (two : Balance k B' C') : B ≡ B' [MOD 3^(7*k)] := by
  have clear {P Q : ℕ} (h : Balance k P Q) : mass P ≡ 0 [MOD 3^(7*k)] := by
    obtain ⟨q,eq,_⟩:=cofactors h (d:=0) (by simp)
    exact Nat.modEq_zero_iff_dvd.mpr ⟨q,by simpa only [pow_zero,one_mul] using eq⟩
  apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 139).pow_left _)
  exact Nat.ModEq.add_right_cancel' 482 ((clear one).trans (clear two).symm)

private theorem between {k i B C B' C' : ℕ} (one : Balance k B C)
    (two : Balance k B' C') (same : B ≡ B' [MOD 2^i]) (order : B≤B') :
    ∃ s, B'=B+2^i*(3^(7*k)*s) ∧ C'=C+2^(i+11*k)*s := by
  have both:=(Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow i (7*k))).mp
    ⟨same,ternary one two⟩
  obtain ⟨s,eq⟩:=(Nat.modEq_iff_dvd' order).mp both
  have root : B'=B+2^i*(3^(7*k)*s) := by rw [←Nat.mul_assoc,←eq];omega
  refine ⟨s,root,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(7*k)*139)
  unfold Balance mass at one two
  rw [root] at two
  rw [pow_add]
  nlinarith only [one,two]

private theorem translate {k i B C B' C' : ℕ} (one : Balance k B C)
    (two : Balance k B' C') (same : B ≡ B' [MOD 2^i]) (order : B≤B') :
    Cylinder k i B C ↔ Cylinder k i B' C' := by
  obtain ⟨s,b,c⟩:=between one two same order
  have shift (t : ℕ) : Hit k i B' C' t ↔ Hit k i B C (s+t) := by
    simp only [Hit,b,c,Nat.mul_add,Nat.add_assoc]
  refine ⟨fun all t=>(shift t).mpr (all _),fun all=>?_⟩
  apply two_points (s:=s) (t:=s+1) (by omega)
  · simpa only [Nat.add_zero] using (shift 0).mp (all 0)
  · exact (shift 1).mp (all 1)

/-- After the primitive balance is imposed, the full fixed-clock rule
depends only on the binary address of the initial parent. -/
theorem address_invariant {k i B C B' C' : ℕ} (one : Balance k B C)
    (two : Balance k B' C') (same : B ≡ B' [MOD 2^i]) :
    Cylinder k i B C ↔ Cylinder k i B' C' :=
  (le_total B B').elim (translate one two same) (fun h=>(translate two one same.symm h).symm)

private abbrev seed : ℕ := 632988715690
private abbrev modulus : ℕ := 139*2^45

/-- The factor is the inverse of 2187 modulo 139 times the binary stride. -/
private def sampleFactor (k : ℕ) : ℕ := (498678546702115^k*mass seed)%modulus+modulus
private def sampleB (k : ℕ) : ℕ := (3^(7*k)*sampleFactor k-482)/139
private def sampleC (k : ℕ) : ℕ := (2^(11*k)*sampleFactor k-482)/139

set_option maxHeartbeats 1200000 in
private theorem samples : ∀ k : Fin 24,
    Balance k.val (sampleB k.val) (sampleC k.val) ∧
    sampleB k.val ≡ seed [MOD 2^45] ∧
    ((T^[45] (sampleB k.val)=T^[45+11*k.val] (sampleC k.val) ∧
      shortcutOddCount (45+11*k.val) (sampleC k.val)=shortcutOddCount 45 (sampleB k.val)+7*k.val) ↔
      k.val≤2) := by
  unfold Balance
  decide +kernel

theorem exact_depth {k B C : ℕ} (balance : Balance k B C)
    (phase : B ≡ 632988715690 [MOD 2^45]) : Cylinder k 45 B C ↔ k≤2 := by
  by_cases small : k≤23
  · obtain ⟨valid,addr,test⟩:=samples ⟨k,by omega⟩
    have common : B ≡ sampleB k [MOD 2^45] := phase.trans addr.symm
    exact ((address_invariant balance valid common).trans cylinder_iff).trans test
  · refine ⟨fun all=>False.elim (small ?_),fun thin=>False.elim (small (by omega))⟩
    apply clock45 balance all
    · apply Nat.pow_right_injective (by decide : 2≤3)
      change 3^shortcutOddCount 45 B=3^17
      rw [←shortcutSlope_eq_three_pow,FullHorizonOccupancy.slope_eq_of_modEq phase]
      decide +kernel
    · have residue : B ≡ seed [MOD 16] := phase.of_dvd (by decide +kernel)
      exact Nat.modEq_zero_iff_dvd.mp (((residue.mul_left 139).add_right 482).trans (by decide +kernel))

/-- Any infinite arithmetic progression on this address meeting at one
fixed pair of clocks starting at 45 has the listed depth and terminal time. -/
theorem fixed_clocks {k j B C u v : ℕ} (phase : B ≡ 632988715690 [MOD 2^45])
    (positive : 0<u) (balances : ∀ t, Balance k (B+u*t) (C+v*t))
    (meets : ∀ t, T^[45] (B+u*t)=T^[j] (C+v*t)) : k≤2 ∧ j=45+11*k := by
  obtain ⟨time,uniform⟩:=clocks positive balances meets
  have start : Balance k B C := by simpa only [Nat.mul_zero,Nat.add_zero] using balances 0
  exact ⟨(exact_depth start phase).mp uniform,time⟩

/-- A genuine row-live primitive pair has an isolated ordinary meeting at
clocks 120 and 131. Exactly one translate in this parity cylinder hits. -/
theorem isolated_live :
    OriginalRowZeroPrimitiveChains.Primitive 2016442 1888282 ∧
    OriginalRowZeroPrimitiveChains.RowLive 2016442 ∧ OriginalRowZeroPrimitiveChains.RowLive 1888282 ∧
    ∀ t, Hit 1 120 2016442 1888282 t ↔ t=0 := by
  have first : Hit 1 120 2016442 1888282 0 := by unfold Hit;decide +kernel
  have mismatch : shortcutOddCount 131 1888282≠shortcutOddCount 120 2016442+7 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun t=>⟨fun hit=>?_,fun eq=>eq ▸ first⟩⟩
  by_contra! nonzero
  exact mismatch (cylinder_iff.mp (two_points (by omega : 0<t) first hit)).2

#print axioms address_invariant
#print axioms exact_depth
#print axioms fixed_clocks
#print axioms isolated_live
end CollatzConjecture.OriginalPrimitiveTripleClockLimit
