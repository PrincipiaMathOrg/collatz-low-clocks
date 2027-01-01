import Collatz.Community.Ledger.TriplingMersenneFirstClassification
import Collatz.Community.Ledger.TriplingMersenneClockCore
import Collatz.Community.Ledger.TriplingMersenneCompleteWindow
import Collatz.Community.Ledger.TriplingMersenneMergerClass

/-! An exact finite independent-clock check for the initial Mersenne parent.
Both traces include the endpoint of the 290-step window. -/
namespace CollatzConjecture.TriplingMersenneZeroWindow

open TriplingMersenneArithmetic

private def step (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2

private theorem step_eq (x : ℕ) : step x=shortcutStep x := by
  simp only [step, shortcutStep, Nat.even_iff]

private def trace : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | h+1, x => x :: trace h (step x)

private theorem iterate_mem (h x i : ℕ) (bound : i ≤ h) :
    shortcutStep^[i] x ∈ trace h x := by
  induction h generalizing x i with
  | zero =>
    obtain rfl : i=0 := by omega
    simp [trace]
  | succ h ih =>
    cases i with
    | zero => simp [trace]
    | succ i =>
      simp only [trace, List.mem_cons, Function.iterate_succ_apply]
      exact Or.inr (by simpa only [step_eq] using ih (step x) i (by omega))

/-- The 66 residue bits for both left traces, modulo 2079. Kernel checks
below certify all four traces against this single separator. -/
private def leftMask : ℕ := 0x800000000000000000004000400000400110000100000000100004820000100800020000000020000804000000010020000004002000800000000000020000000000000000000100000020000004000000800000000000100000000000000020000000004000002000000400800000000000100000004000000800000000000000000004020000800000000000000010000000000080004000000000000000000004000000000000000000004000000800002100000000000010000000000000500000000000004000000802000100004000800004000000020000000000020020004000000000002000000020000000000000804000000000000000004000000

private def leftSide (n : ℕ) : Bool := leftMask.testBit (n%2079)

private def clear (l r : List ℕ) : Bool :=
  l.all leftSide && r.all fun n => !(leftSide n)

private theorem clear_sound {l r : List ℕ} (passed : clear l r = true) {a b : ℕ}
    (ha : a∈l) (hb : b∈r) : a≠b := by
  intro eq
  subst b
  simp only [clear,Bool.and_eq_true] at passed
  obtain ⟨hl,hr⟩ := passed
  have yes := List.all_eq_true.mp hl a ha
  have no := List.all_eq_true.mp hr a hb
  simp [yes] at no

private def physical := 10+144*parentIndex 0
private def lower := 5+72*parentIndex 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem physical_checked : clear (trace 290 physical) (trace 290 (9*physical-1)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem normalized_checked : clear (trace 290 lower) (trace 290 (81*lower)) = true := by
  decide +kernel

theorem physical_no_meet {i g : ℕ} (hi : i ≤ 290) (hg : g ≤ 290) :
    shortcutStep^[i] (10+144*parentIndex 0) ≠ shortcutStep^[g] (9*(10+144*parentIndex 0)-1) :=
  clear_sound physical_checked (iterate_mem 290 _ i hi) (iterate_mem 290 _ g hg)

theorem normalized_no_meet {i g : ℕ} (hi : i ≤ 290) (hg : g ≤ 290) :
    shortcutStep^[i] (5+72*parentIndex 0) ≠ shortcutStep^[g] (81*(5+72*parentIndex 0)) :=
  clear_sound normalized_checked (iterate_mem 290 _ i hi) (iterate_mem 290 _ g hg)

#print axioms physical_no_meet
#print axioms normalized_no_meet
end CollatzConjecture.TriplingMersenneZeroWindow

/-! Transfer the complete two-clock comparison from the normalized trajectories
to the physical sparse parents B and 9B-1, including clocks before the transfer. -/

namespace CollatzConjecture.TriplingMersennePhysicalWindow

open Function TriplingMersenneArithmetic TriplingMersenneMergerClass

def PhysicalMeetingBy (j L : ℕ) : Prop :=
  let B := 10+144*parentIndex j
  ∃ i ≤ exponent j+5+L, ∃ g ≤ exponent j+5+L,
    shortcutStep^[i] B = shortcutStep^[g] (9*B-1)

/-- These two affine clock identities apply on the entire (2;1,4) profile. -/
theorem upper_binding (k : ℕ) :
    shortcutStep^[4] (9*(10+144*k)-1) = 152+2187*k ∧
    shortcutStep^[3] (81*(5+72*k)) = 152+2187*k := by
  constructor
  · rw [show 9*(10+144*k)-1=89+2^4*(81*k) by omega, shortcutIterate_add_pow,
        show shortcutStep^[4] 89=152 by decide,show shortcutSlope 4 89=27 by decide]
    omega
  · rw [show 81*(5+72*k)=405+2^3*(729*k) by omega, shortcutIterate_add_pow,
        show shortcutStep^[3] 405=152 by decide,show shortcutSlope 3 405=3 by decide]
    omega

private theorem lower_at (k n : ℕ) :
    shortcutStep^[n+1] (10+144*k) = shortcutStep^[n] (5+72*k) := by
  rw [iterate_succ_apply]
  have h : Even (10+144*k) := Nat.even_iff.mpr (by omega)
  rw [shortcutStep,ite_eq_left h,show (10+144*k)/2=5+72*k by omega]

private theorem upper_at (k n : ℕ) :
    shortcutStep^[n+4] (9*(10+144*k)-1) = shortcutStep^[n+3] (81*(5+72*k)) := by
  rw [iterate_add_apply shortcutStep n 4,iterate_add_apply shortcutStep n 3,
    (upper_binding k).1,(upper_binding k).2]

private theorem upper_late (k n : ℕ) (h : 3≤n) :
    shortcutStep^[n+1] (9*(10+144*k)-1) = shortcutStep^[n] (81*(5+72*k)) := by
  simpa only [show n-3+4=n+1 by omega,show n-3+3=n by omega] using upper_at k (n-3)

private theorem advance {i g k : ℕ}
    (meet : shortcutStep^[i] (10+144*k) = shortcutStep^[g] (9*(10+144*k)-1)) :
    shortcutStep^[i+3] (5+72*k) = shortcutStep^[g+3] (81*(5+72*k)) := by
  calc
    _ = shortcutStep^[i+3+1] (10+144*k) := (lower_at k (i+3)).symm
    _ = shortcutStep^[4] (shortcutStep^[i] (10+144*k)) := by
      rw [show i+3+1=4+i by omega,iterate_add_apply]
    _ = shortcutStep^[4] (shortcutStep^[g] (9*(10+144*k)-1)) := congrArg _ meet
    _ = shortcutStep^[g+4] (9*(10+144*k)-1) := by rw [Nat.add_comm g 4,iterate_add_apply]
    _ = _ := upper_at k g

/-- Even a meeting during the first four physical steps would induce a
normalized meeting. Consequently every physical meeting in the window is
synchronous and occurs at or after the physical center J+5. -/
theorem locate {j L i g : ℕ} (window : 4*(L+4)+112 ≤ exponent j)
    (hi : i≤exponent j+5+L) (hg : g≤exponent j+5+L)
    (meet : shortcutStep^[i] (10+144*parentIndex j) =
      shortcutStep^[g] (9*(10+144*parentIndex j)-1)) : exponent j+5 ≤ i ∧ i=g := by
  have big : 128≤exponent j := by unfold exponent; omega
  have past := TriplingMersenneCompleteWindow.locate (L:=L+4) big window (start_eq j)
    (by omega : i+3≤exponent j+4+(L+4)) (by omega : g+3≤exponent j+4+(L+4)) (advance meet)
  have il : i-1+1=i := by omega
  have gl : g-1+1=g := by omega
  have a := lower_at (parentIndex j) (i-1)
  have b := upper_late (parentIndex j) (g-1) (by omega)
  rw [il] at a
  rw [gl] at b
  have hit := TriplingMersenneCompleteWindow.locate (L:=L) big (by omega) (start_eq j)
    (by omega : i-1≤exponent j+4+L) (by omega : g-1≤exponent j+4+L)
    (a.symm.trans (meet.trans b))
  omega

theorem terminal_iff (j L : ℕ) :
    (shortcutStep^[exponent j+5+L] (10+144*parentIndex j) =
      shortcutStep^[exponent j+5+L] (9*(10+144*parentIndex j)-1)) ↔
    Merger L (3^(exponent j-3)) := by
  have pc := TriplingMersenneCenters.center_pair
    (by unfold exponent; omega : 8≤exponent j) (start_eq j)
  rw [show exponent j+5+L=exponent j+4+L+1 by omega,lower_at,upper_late _ _ (by omega),
    Nat.add_comm (exponent j+4) L,
    iterate_add_apply shortcutStep L (exponent j+4) (5+72*parentIndex j),
    iterate_add_apply shortcutStep L (exponent j+4) (81*(5+72*parentIndex j)),pc.1,pc.2]
  rfl

/-- One terminal comparison at the two post-center arms decides the full
physical history for independent clocks, with no exceptional early pair. -/
theorem physical_window (j L : ℕ) (window : 4*(L+4)+112 ≤ exponent j) :
    PhysicalMeetingBy j L ↔ Merger L (3^(exponent j-3)) := by
  constructor
  · rintro ⟨i,hi,g,hg,hit⟩
    obtain ⟨_,rfl⟩ := locate window hi hg hit
    apply (terminal_iff j L).mp
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd,Nat.add_comm i d,iterate_add_apply,iterate_add_apply,hit]
  · intro m
    exact ⟨_,le_rfl,_,le_rfl,(terminal_iff j L).mpr m⟩

theorem physical_through_31 (j L : ℕ) (depth : L≤31) :
    PhysicalMeetingBy j L ↔ Merger L (3^(exponent j-3)) :=
  physical_window j L (by unfold exponent; omega)

#print axioms upper_binding
#print axioms locate
#print axioms terminal_iff
#print axioms physical_window

end CollatzConjecture.TriplingMersennePhysicalWindow

/-! Exact classifications on the physical B and 9B−1 histories. -/
namespace CollatzConjecture.TriplingMersennePhysicalFirstClassification
open TriplingMersenneArithmetic TriplingMersenneMergerClass
open TriplingMersennePhysicalWindow TriplingMersenneFirstClassification

/-- At all census depths, a single terminal equality decides whether any pair
of clocks on the physical parent and its comparison target has met. -/
theorem physical_all32 (j L : ℕ) (depth : L ≤ 32) :
    PhysicalMeetingBy j L ↔ Merger L (3^(exponent j-3)) := by
  by_cases room : 4*(L+4)+112 ≤ exponent j
  · exact physical_window j L room
  · have eq : j=0 := by unfold exponent at room; omega
    subst j
    constructor
    · rintro ⟨i,hi,g,hg,meet⟩
      have a : i ≤ 290 := by unfold exponent at hi; omega
      have b : g ≤ 290 := by unfold exponent at hg; omega
      exact (TriplingMersenneZeroWindow.physical_no_meet a b meet).elim
    · intro hit
      exact ⟨_,le_rfl,_,le_rfl,(terminal_iff 0 L).mpr hit⟩

/-- The two full-history existence questions differ by one tick in their horizons. -/
theorem physical_iff_normalized (j L : ℕ) (depth : L ≤ 32) :
    PhysicalMeetingBy j L ↔ MeetingBy j L :=
  (physical_all32 j L depth).trans (TriplingMersenneCompleteWindow.paper_window j L depth).symm

theorem physical_none13 (j : ℕ) : ¬ PhysicalMeetingBy j 13 :=
  fun h => none13 j ((physical_iff_normalized j 13 (by decide)).mp h)

theorem physical_by14 (j : ℕ) : PhysicalMeetingBy j 14 ↔ j%2048 ∈ [210,419] :=
  (physical_iff_normalized j 14 (by decide)).trans (by14 j)

theorem physical_by15 (j : ℕ) : PhysicalMeetingBy j 15 ↔
    j%4096 ∈ [210,419,1795,2258,2467,2979,3794] :=
  (physical_iff_normalized j 15 (by decide)).trans (by15 j)

theorem physical_first_at15 (j : ℕ) : PhysicalMeetingBy j 15 ∧ ¬ PhysicalMeetingBy j 14 ↔
    j%4096 ∈ [1795,2979,3794] := by
  rw [physical_iff_normalized j 15 (by decide),physical_iff_normalized j 14 (by decide)]
  exact first_at15 j

#print axioms physical_all32
#print axioms physical_first_at15
end CollatzConjecture.TriplingMersennePhysicalFirstClassification
