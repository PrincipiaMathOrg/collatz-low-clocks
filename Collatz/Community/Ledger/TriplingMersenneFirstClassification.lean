import Collatz.Community.Ledger.TriplingMersenneCompleteWindow
import Collatz.Community.Ledger.TriplingMersenneMergerClass
import Collatz.Community.Ledger.TriplingMersennePostSynchronization
import Collatz.Community.Ledger.TriplingMersenneIndexPrecision

/-! A single actual merger beyond the common-factor threshold determines the
whole parity class of the two Mersenne-center arms of n-0fd29b698e. -/
namespace CollatzConjecture.TriplingMersenneActualCriterion
open TriplingMersenneMergerClass TriplingMersennePostSynchronization

/-- At width at least 3^h, a single meeting forces the matching slopes that
would ordinarily require a second witness. Any positive representative works. -/
theorem single_of_width {h x r : ℕ} (width : 3^h ≤ x) (hr : 0<r)
    (cell : x ≡ r [MOD 2^h]) : Merger h x ↔ Criterion h r := by
  have hx : 0<x := (Nat.pow_pos (by decide : 0<3)).trans_le width
  constructor
  · intro meet
    have slopes := (synchronize (n:=27*x-1) (m:=x-1) (A:=27) (B:=1)
      (X:=x) (p:=h) (q:=h) (by omega) (by omega) (by decide) (by decide)
      (by simpa only [max_self] using width) meet).2
    have actual : Criterion h x := ⟨meet,by simpa only [one_mul] using slopes⟩
    apply (positive_cell_iff hr).mp
    intro y hy cy
    exact (positive_cell_iff hx).mpr actual y hy (cy.trans cell.symm)
  · intro cert
    exact (positive_cell_iff hr).mpr cert x hx cell

/-- For the actual terminal parameter, h≤J−3 is enough for a single meeting
to decide the criterion computed on a representative in its dyadic class. -/
theorem actual_iff_criterion {J h r : ℕ} (powBig : h≤J-3) (hr : 0<r)
    (_le : r≤3^(J-3)) (cong : 3^(J-3) ≡ r [MOD 2^h]) :
    Merger h (3^(J-3)) ↔ Criterion h r :=
  single_of_width (Nat.pow_le_pow_right (by decide : 0<3) powBig) hr cong

#print axioms single_of_width
#print axioms actual_iff_criterion
end CollatzConjecture.TriplingMersenneActualCriterion

/-! Convert the complete depth-14 and depth-15 center residue lists to
Mersenne indices. The finite checks use modular repeated squaring. -/
namespace CollatzConjecture.TriplingMersenneFirstIndices
open TriplingMersenneIndexPrecision

/-- A single modular exponentiation identifies the center residue for an
entire binary index class. -/
theorem cell {k a r : ℕ} (j : ℕ) (small : a < 2^k)
    (check : Nat.powMod 3 (250+4374*a) (2^(k+3)) = r) :
    centerPower j % 2^(k+3) = r ↔ j % 2^k = a := by
  rw [Nat.powMod_def] at check
  change centerPower a % 2^(k+3) = r at check
  have h := precision k j a
  change centerPower j % 2^(k+3) = centerPower a % 2^(k+3) ↔ j % 2^k = a % 2^k at h
  rwa [check, Nat.mod_eq_of_lt small] at h

theorem indices14 (j : ℕ) :
    centerPower j % 16384 ∈ [9945,10417] ↔ j % 2048 ∈ [210,419] := by
  have a : centerPower j % 16384 = 9945 ↔ j%2048 = 210 :=
    cell (k:=11) j (by decide) (by decide +kernel)
  have b : centerPower j % 16384 = 10417 ↔ j%2048 = 419 :=
    cell (k:=11) j (by decide) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, a, b]

theorem indices15 (j : ℕ) :
    centerPower j % 32768 ∈ [9945,10417,14041,19889,22705,26329,26801] ↔
    j % 4096 ∈ [210,419,1795,2258,2467,2979,3794] := by
  have a : centerPower j % 32768 = 9945 ↔ j%4096 = 210 :=
    cell (k:=12) j (by decide) (by decide +kernel)
  have b : centerPower j % 32768 = 10417 ↔ j%4096 = 419 :=
    cell (k:=12) j (by decide) (by decide +kernel)
  have c : centerPower j % 32768 = 14041 ↔ j%4096 = 3794 :=
    cell (k:=12) j (by decide) (by decide +kernel)
  have d : centerPower j % 32768 = 19889 ↔ j%4096 = 1795 :=
    cell (k:=12) j (by decide) (by decide +kernel)
  have e : centerPower j % 32768 = 22705 ↔ j%4096 = 2979 :=
    cell (k:=12) j (by decide) (by decide +kernel)
  have f : centerPower j % 32768 = 26329 ↔ j%4096 = 2258 :=
    cell (k:=12) j (by decide) (by decide +kernel)
  have g : centerPower j % 32768 = 26801 ↔ j%4096 = 2467 :=
    cell (k:=12) j (by decide) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, a, b, c, d, e, f, g]
  apply Iff.of_eq
  ac_rfl

#print axioms indices14
#print axioms indices15
end CollatzConjecture.TriplingMersenneFirstIndices

/-! Exact first synchronized post-center cells on the Mersenne exponent family.
The two clock-14 cells are due to @adriendeliege. The three new clock-15
cells and the independent class computations are in finding n-e4fee99567.
Every row below is a kernel check of the public endpoint-and-slope criterion
on residues congruent to one modulo eight. -/
namespace CollatzConjecture.TriplingMersenneFirstCells
open TriplingMersenneMergerClass
private def fastArm : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, a => (n, a)
  | h + 1, n, a =>
      if n % 2 = 0 then fastArm h (n / 2) a
      else fastArm h ((3 * n + 1) / 2) (3 * a)

private theorem fastArm_eq (h n a : ℕ) :
    fastArm h n a = (shortcutStep^[h] n, a * shortcutSlope h n) := by
  induction h generalizing n a with
  | zero => simp [fastArm, shortcutSlope]
  | succ h ih =>
    rw [Function.iterate_succ_apply, shortcutSlope, shortcutStep, fastArm]
    by_cases he : n % 2 = 0 <;>
      simp [Nat.even_iff, he, ih, Nat.mul_left_comm, Nat.mul_comm]

/-- The accumulator on the upper arm includes the parent coefficient 27. -/
def fastCriterion (h r : ℕ) : Bool :=
  fastArm h (27*r-1) 27 == fastArm h (r-1) 1

theorem fastCriterion_iff (h r : ℕ) :
    fastCriterion h r = true ↔ TriplingMersenneMergerClass.Criterion h r := by
  simp [fastCriterion, fastArm_eq, TriplingMersenneMergerClass.Criterion,
    TriplingMersenneMergerClass.Merger, Prod.mk.injEq]

def cells14 : List ℕ := [9945, 10417]

/-- The four lifts of the two clock-14 classes, followed by the three new classes. -/
def cells15 : List ℕ := [9945, 26329, 10417, 26801, 19889, 22705, 14041]

private def checkBlock (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => p start
  | depth+1, start => checkBlock p depth start && checkBlock p depth (start+2^depth)

private theorem checkBlock_at {p : ℕ → Bool} (depth start t : ℕ)
    (checked : checkBlock p depth start = true) (lo : start ≤ t) (hi : t < start + 2^depth) :
    p t = true := by
  induction depth generalizing start with
  | zero =>
    have eq : t = start := by simp at hi; omega
    simpa only [eq, checkBlock] using checked
  | succ d ih =>
    simp only [checkBlock, Bool.and_eq_true] at checked
    rw [pow_succ] at hi
    by_cases left : t < start + 2^d
    · exact ih start checked.1 lo left
    · exact ih (start+2^d) checked.2 (by omega) (by omega)

private def rowAgrees (h : ℕ) (cells : List ℕ) (t : ℕ) : Bool :=
  let r := 1+8*t
  fastCriterion h r == cells.contains r

private theorem classification (h d : ℕ) (cells : List ℕ)
    (allRows : checkBlock (rowAgrees h cells) d 0 = true) (t : ℕ) (ht : t < 2^d) :
    Criterion h (1+8*t) ↔ 1+8*t ∈ cells := by
  have hit := checkBlock_at d 0 t allRows (Nat.zero_le t) (by simpa using ht)
  have eq : fastCriterion h (1+8*t) = cells.contains (1+8*t) := by
    exact eq_of_beq hit
  rw [← fastCriterion_iff, eq, List.contains_iff_mem]

set_option maxHeartbeats 2000000 in
private theorem all13 : checkBlock (rowAgrees 13 []) 10 0 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem all14 : checkBlock (rowAgrees 14 cells14) 11 0 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem all15 : checkBlock (rowAgrees 15 cells15) 12 0 = true := by decide +kernel

theorem criterion13_none (t : ℕ) (ht : t < 1024) : ¬ Criterion 13 (1+8*t) := by
  simpa using classification 13 10 [] all13 t ht

theorem criterion14_iff (t : ℕ) (ht : t < 2048) :
    Criterion 14 (1+8*t) ↔ 1+8*t ∈ cells14 :=
  classification 14 11 cells14 all14 t ht

theorem criterion15_iff (t : ℕ) (ht : t < 4096) :
    Criterion 15 (1+8*t) ↔ 1+8*t ∈ cells15 :=
  classification 15 12 cells15 all15 t ht

theorem criterion13_residue (r : ℕ) (bound : r < 8192) (res : r%8=1) : ¬ Criterion 13 r := by
  have eq : 1+8*(r/8)=r := by omega
  simpa only [eq] using criterion13_none (r/8) (by omega)

theorem criterion14_residue (r : ℕ) (bound : r < 16384) (res : r%8=1) :
    Criterion 14 r ↔ r ∈ cells14 := by
  have eq : 1+8*(r/8)=r := by omega
  simpa only [eq] using criterion14_iff (r/8) (by omega)

theorem criterion15_residue (r : ℕ) (bound : r < 32768) (res : r%8=1) :
    Criterion 15 r ↔ r ∈ cells15 := by
  have eq : 1+8*(r/8)=r := by omega
  simpa only [eq] using criterion15_iff (r/8) (by omega)

#print axioms criterion13_residue
#print axioms criterion14_residue
#print axioms criterion15_residue
end CollatzConjecture.TriplingMersenneFirstCells

/-! Exact first post-center merger clocks on the original sparse-family trajectories.
The horizon is measured from J+4, and either original clock can be chosen independently. -/
namespace CollatzConjecture.TriplingMersenneFirstClassification
open TriplingMersenneArithmetic TriplingMersenneIndexPrecision
open TriplingMersenneMergerClass TriplingMersenneFirstCells

def MeetingBy (j h : ℕ) : Prop :=
  let J := exponent j
  let u := 5+72*parentIndex j
  ∃ i ≤ J+4+h, ∃ g ≤ J+4+h, shortcutStep^[i] u = shortcutStep^[g] (81*u)

private theorem power_form (j : ℕ) : centerPower j = 3^(exponent j-3) := by
  unfold centerPower exponent
  congr 1; omega

private theorem reduced_mod_eight (j h : ℕ) (deep : 3 ≤ h) :
    (centerPower j % 2^h) % 8 = 1 :=
  (Nat.mod_mod_of_dvd _ (show 8 ∣ 2^h from pow_dvd_pow 2 deep)).trans (center_mod_eight j)

private theorem by_iff_cell (j h : ℕ) (deep : 3 ≤ h) (cap : h ≤ 32) :
    MeetingBy j h ↔ Criterion h (centerPower j % 2^h) := by
  have class8 := reduced_mod_eight j h deep
  have hr : 0 < centerPower j % 2^h := by omega
  have le : centerPower j % 2^h ≤ centerPower j := Nat.mod_le _ _
  have cong : centerPower j ≡ centerPower j % 2^h [MOD 2^h] :=
    (Nat.mod_modEq _ _).symm
  have le' := le.trans_eq (power_form j)
  have cong' : 3^(exponent j-3) ≡ centerPower j % 2^h [MOD 2^h] := by
    rw [← power_form j]; exact cong
  exact (TriplingMersenneCompleteWindow.paper_window j h cap).trans
    (TriplingMersenneActualCriterion.actual_iff_criterion (by unfold exponent; omega) hr le' cong')

/-- No pair of clocks in the complete orbit histories meets through J+17. -/
theorem none13 (j : ℕ) : ¬ MeetingBy j 13 := by
  intro hit
  exact criterion13_residue _ (Nat.mod_lt _ (by decide)) (reduced_mod_eight j 13 (by decide))
    ((by_iff_cell j 13 (by decide) (by decide)).mp hit)

/-- Through J+18 exactly the two previously published classes meet. -/
theorem by14 (j : ℕ) : MeetingBy j 14 ↔ j%2048 ∈ [210,419] := by
  exact (by_iff_cell j 14 (by decide) (by decide)).trans
    ((criterion14_residue _ (Nat.mod_lt _ (by decide)) (reduced_mod_eight j 14 (by decide))).trans
      (TriplingMersenneFirstIndices.indices14 j))

/-- Through J+19 exactly seven classes modulo 4096 meet across both full histories. -/
theorem by15 (j : ℕ) : MeetingBy j 15 ↔ j%4096 ∈ [210,419,1795,2258,2467,2979,3794] := by
  refine (by_iff_cell j 15 (by decide) (by decide)).trans ?_
  refine (criterion15_residue _ (Nat.mod_lt _ (by decide)) (reduced_mod_eight j 15 (by decide))).trans ?_
  refine Iff.trans ?_ (TriplingMersenneFirstIndices.indices15 j)
  simp only [cells15,List.mem_cons,List.not_mem_nil,or_false]
  apply Iff.of_eq
  ac_rfl

/-- The three newly certified classes have their first possible pair precisely at J+19. -/
theorem first_at15 (j : ℕ) : MeetingBy j 15 ∧ ¬MeetingBy j 14 ↔
    j%4096 ∈ [1795,2979,3794] := by
  rw [by15,by14]
  simp [List.mem_cons]
  omega

#print axioms none13
#print axioms by14
#print axioms by15
#print axioms first_at15
end CollatzConjecture.TriplingMersenneFirstClassification
