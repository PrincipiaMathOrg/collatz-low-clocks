import Collatz.Community.Ledger.OriginalCycleCenterDescent
import Collatz.Community.Ledger.SparseReturnClockBarrier

/-!
# A bound on positive-cycle descent at a deep negative center

The size of a positive center is bounded by the number of steps in which
its two arms hit one. If the same dyadic address also shadows a small
negative center, the distance between the centers must pay for the
overlap. For the actual parents with B+6 a power of two this prevents
even one positive cycle lap, at every center and with unbounded clocks.
-/
namespace CollatzConjecture.OriginalCycleCenterSignedWall

open Function
open OriginalCycleCenterDescent (parent)
open OriginalSinglePairReduction (upper)
open TriplingMersenneSupport (S)
open OriginalReturnClockBarrier (Barrier)
open private hitting_size from Collatz.Community.Ledger.OriginalCycleCenterDescent

/-- Any overlap between two opposite dyadic addresses uses a divisor
of the distance between their centers. -/
theorem overlap {B b k d M L t : ℕ} (neg : 2^d∣B+k) (pos : B=parent b M L t) :
    2^(min d (M+2*L)) ∣ b+k := by
  let m:=min d (M+2*L)
  have db : 2^m∣B+k := (Nat.pow_dvd_pow 2 (min_le_left ..)).trans neg
  have inc : 2^m∣2^(M+2*L)*t := (Nat.pow_dvd_pow 2 (min_le_right ..)).trans (dvd_mul_right _ _)
  have radix : 2^M*4^L=2^(M+2*L) := by rw [pow_add,pow_mul];rfl
  rw [pos] at db
  change 2^m∣b+2^M*4^L*t+k at db
  rw [radix,show b+2^(M+2*L)*t+k=(b+k)+2^(M+2*L)*t by omega] at db
  exact (Nat.dvd_add_iff_left inc).mpr db

/-- The upper arm alone bounds the possible precision of a positive
center during the common signed prefix. -/
theorem precision {B b k d p q L t : ℕ} (bp : 0<b) (high : shortcutStep^[q] (upper b)=1)
    (neg : 2^d∣B+k) (pos : B=parent b (max p q) L t) :
    9*2^(min d (max p q+2*L)) ≤ 2^(max p q)+1+9*k := by
  have place:=Nat.le_of_dvd (by omega : 0<b+k) (overlap neg pos)
  have bound := (hitting_size high).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (le_max_right p q))
  change 9*b-1≤2^(max p q) at bound
  omega

/-- No noncentral positive-cycle comparison starts at B when B+6 is a
power of two. It suffices to assume that the upper center arm reaches
one. The two center clocks can be arbitrarily large. -/
theorem excludes {B d b p q L t : ℕ} (wall : B+6=2^d) (bp : 0<b)
    (high : shortcutStep^[q] (upper b)=1) (lap : 0<L) (away : 0<t) :
    B≠parent b (max p q) L t := by
  intro pos
  let M:=max p q
  have radix : 2^M*4^L=2^(M+2*L) := by rw [pow_add,pow_mul];rfl
  have eq : B=b+2^(M+2*L)*t := by simpa only [parent,radix,M] using pos
  have step : 2^(M+2*L)≤2^(M+2*L)*t := Nat.le_mul_of_pos_right _ away
  have powle : 2^(M+2*L)≤2^d := by omega
  have exp : M+2*L≤d := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp powle
  have cap:=precision (b:=b) (k:=6) bp high (by rw [wall] : 2^d∣B+6) pos
  change 9*2^(min d (M+2*L))≤2^M+1+9*6 at cap
  rw [min_eq_right exp,pow_add,pow_mul] at cap
  have extra : 4 ≤ (2^2)^L := (by decide : 4≤(2^2)^1).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)^2) lap)
  have growth := Nat.mul_le_mul_left (2^M) extra
  have center := (hitting_size high).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (le_max_right p q))
  change 9*b-1≤2^M at center
  omega

/-- The genuine sparse signed-wall family resists both the full original
forward observation and all of the direct positive-center contractions. -/
theorem original (m : ℕ) : ∃ B, B+6=2^(244+486*m) ∧ S B ∧ Barrier B (B.log2+1) ∧
    ∀ b p q L t, 0<b → shortcutStep^[q] (upper b)=1 → 0<L → 0<t →
      B≠parent b (max p q) L t := by
  obtain ⟨t,_,seed,sparse,_,bar⟩ := SparseReturnClockBarrier.progression m
  exact ⟨_,seed,sparse,bar,fun _ _ _ _ _ => excludes seed⟩

#print axioms precision
#print axioms excludes
#print axioms original
end CollatzConjecture.OriginalCycleCenterSignedWall
