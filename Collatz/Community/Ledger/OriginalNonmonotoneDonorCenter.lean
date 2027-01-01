import Collatz.Community.Ledger.OriginalDecreasingBlockTree
import Collatz.Community.Ledger.OriginalOddEvenDonorTree

/-! # A one-edge decreasing tree with cheaper mixed routes to both targets

The sole smaller odd-block/halving-tail source is a multiple of three.
All decreasing chains therefore stop there. A mixed lower route visits
a larger intermediate source two steps before it reaches the center.
-/
namespace CollatzConjecture.OriginalNonmonotoneDonorCenter

open Function
open OriginalDecreasingBlockTree (Path)
open OriginalOddEvenDonorTree (children mem_children)
open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalSignedWallExitIteration (grade)
open OriginalSinglePairReduction (upper)
open TriplingPhysicalBitHorizonWords (Route odds route_iff itinerary)
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
local notation "T" => shortcutStep

def b : ℕ := 597953663799612052159049008572874498703162374
def leaf : ℕ := 466098115838252679700069678775903382078029823
def C : ℕ := 2880884121027531487269592288105928327167
def U : ℕ := 2590308806343672234237166074641053122559

theorem positive : 0 < b := by decide +kernel
theorem grade_two : grade b = 2 :=
  grade_of_class (s:=3) le_rfl (grade_centers (.inl rfl)) (by decide +kernel : b ≡ 1 [MOD 3^3])

/-- All clocks and sources are tested by the finite enumeration theorem. -/
theorem first_edges : children b = [⟨16,9,leaf⟩] := by decide +kernel

/-- A multiple of three has no strictly decreasing block predecessor. -/
theorem multiple_three_terminal {X z n m : ℕ} (multiple : 3 ∣ X) (smaller : z < X) :
    ¬ Route (word n m) z X := by
  intro path
  obtain ⟨v, _, src, tgt⟩ := block_iff.mp path
  cases n with
  | zero =>
    simp only [pow_zero, Nat.one_mul] at src tgt
    have large := Nat.le_mul_of_pos_left X (by positivity : 0 < (2:ℕ)^m)
    omega
  | succ n =>
    have factor : 3 ∣ 3^(n+1)*v := (dvd_pow_self 3 (Nat.succ_ne_zero n)).mul_right _
    rw [tgt] at factor
    have part : 3 ∣ 2^m*X := multiple.mul_left _
    omega

private theorem sole_head {z n m : ℕ} (pos : 0 < z) (less : z < b)
    (path : Route (word n m) z b) : n=16 ∧ m=9 ∧ z=leaf := by
  have mem := (mem_children positive).mpr ⟨pos,less,path⟩
  rw [first_edges, List.mem_singleton] at mem
  cases mem
  exact ⟨rfl,rfl,rfl⟩

/-- The complete list of paths of any length, including the empty path. -/
theorem path_iff {xs : List (ℕ × ℕ)} {z : ℕ} :
    Path xs b z ↔ (xs=[] ∧ z=b) ∨ (xs=[(16,9)] ∧ z=leaf) := by
  constructor
  · intro walk
    cases walk with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons yp small edge rest =>
      obtain ⟨rfl,rfl,rfl⟩ := sole_head yp small edge
      cases rest with
      | nil => exact .inr ⟨rfl,rfl⟩
      | cons _ drop next _ =>
        exact (multiple_three_terminal (by decide +kernel : 3 ∣ leaf) drop next).elim
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .nil b
    · have present : ⟨16,9,leaf⟩ ∈ children b := by rw [first_edges]; simp
      obtain ⟨yp,small,step⟩ := (mem_children positive).mp present
      exact .cons yp small step (.nil leaf)

theorem tree_floor {xs z} (walk : Path xs b z) : 3*b < 4*z := by
  rcases path_iff.mp walk with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel

/-- Bit zero is the first forward step; a set bit is an odd step. -/
private def parityWord (k mask : ℕ) : List Bool := (List.range k).map (mask.testBit ·)
def lowerWord := parityWord 60 0x5636db7ffffffff
def upperWord := parityWord 128 0x9736da645479fb72f763fbffffffffff

theorem lower_word : lowerWord.length=60 ∧ odds lowerWord=49 ∧ Route lowerWord C b :=
  ⟨by decide +kernel, by decide +kernel, (route_iff ..).mpr (by decide +kernel)⟩

theorem upper_word : upperWord.length=128 ∧ odds upperWord=94 ∧ Route upperWord U (upper b) :=
  ⟨by decide +kernel, by decide +kernel, (route_iff ..).mpr (by decide +kernel)⟩

private theorem clocks {w : List Bool} {c X k n : ℕ}
    (data : w.length=k ∧ odds w=n ∧ Route w c X) :
    T^[k] c=X ∧ shortcutSlope k c=3^n := by
  obtain ⟨len,count,path⟩ := data
  have traj := itinerary path
  rw [len,count] at traj
  exact ⟨traj.1, by rw [shortcutSlope_eq_three_pow,traj.2]⟩

theorem lower_center : T^[60] C=b ∧ shortcutSlope 60 C=3^49 := clocks lower_word
theorem upper_center : T^[128] U=upper b ∧ shortcutSlope 128 U=3^94 := clocks upper_word

theorem lower_price : 0<C ∧ C%9=1 ∧ 196609*C<b := by decide +kernel
theorem upper_price : 0<U ∧ U%9=1 ∧ 196609*U<b := by decide +kernel
theorem rates : 196609*2^60 < 3^49 ∧ 196609*(9*2^128) < 3^94 := by decide +kernel

/-- The last lower block has a source above the center. -/
theorem last_lower_block : b < T^[58] C ∧ Route (word 1 1) (T^[58] C) b :=
  ⟨by decide +kernel, (route_iff ..).mpr (by decide +kernel)⟩

#print axioms path_iff
#print axioms tree_floor
#print axioms lower_center
#print axioms upper_center
#print axioms last_lower_block
end CollatzConjecture.OriginalNonmonotoneDonorCenter
