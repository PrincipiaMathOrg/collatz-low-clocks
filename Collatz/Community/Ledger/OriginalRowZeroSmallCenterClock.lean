import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings

/-! # Incoming odd steps at the first two advances of a row-zero source

On the ternary classes where the first advance (6B-1) is close to 32,
every positive source below (4B-1) that visits either of its first two
advances spends many odd steps. The incoming word may have arbitrary
length, peak and source residue. The comparisons come from the ordinary
orbits of the integers through 21.
-/
namespace CollatzConjecture.OriginalRowZeroSmallCenterClock

open Function
open TriplingPhysicalBitHorizonWords (Route odds itinerary)
open OriginalGradeTwoInverseBarrier (pull)
open private route_append odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep

private theorem small_orbits {v : ℕ} (small : v<22) (j : ℕ) :
    (T^[j] v=32 → v=21 ∧ j=1) ∧ T^[j] v≠97 := by
  have early : ∀ a : Fin 22, ∀ i : Fin 16,
      (T^[i.val] a.val=32 → a.val=21 ∧ i.val=1) ∧ T^[i.val] a.val≠97 := by decide +kernel
  by_cases short : j<16
  · exact early ⟨v,small⟩ ⟨j,short⟩
  have entry : ∀ a : Fin 22, T^[16] a.val<3 := by decide +kernel
  have closed {x : ℕ} (hx : x<3) (i : ℕ) : T^[i] x<3 := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      have next : ∀ a : Fin 3, T a.val<3 := by decide
      rw [iterate_succ_apply']
      exact next ⟨_,ih⟩
  have bound := closed (entry ⟨v,small⟩) (j-16)
  rw [←iterate_add_apply,Nat.sub_add_cancel (by omega : 16≤j)] at bound
  change T^[j] v<3 at bound
  omega

/-- All predecessors of a multiple of three are obtained by repeated doubling. -/
theorem multiple_three {x p : ℕ} (hx : 3∣x) (j : ℕ) (hit : T^[j] p=x) : p=2^j*x := by
  induction j generalizing x with
  | zero => simpa using hit
  | succ j ih =>
    let z:=T^[j] p
    have edge : T z=x := by simpa only [z,iterate_succ_apply'] using hit
    have prev : z=2*x := by
      unfold shortcutStep at edge
      split at edge
      · rename_i even
        rw [Nat.even_iff] at even
        omega
      · rename_i odd
        rw [Nat.even_iff] at odd
        omega
    have earlier := ih (dvd_mul_of_dvd_right hx 2) prev
    rw [earlier,pow_succ]
    ring

private theorem transferred {B H p X a : ℕ} {w : List Bool}
    (cp : 0<p) (smaller : p<4*B-1)
    (large : a≤X) (ap : 0<a) (scale : a*(4*B-1)≤22*X)
    (phase : X ≡ a [MOD 3^(H+2)]) (path : Route w p X) (budget : odds w≤H) :
    ∃ v<22, T^[w.length] v=a := by
  obtain ⟨v,_,center,_,bound⟩:=pull ap large phase cp path budget
  refine ⟨v,?_,(itinerary center).1⟩
  by_contra! high
  have low := Nat.mul_le_mul_right X high
  have strict := Nat.mul_lt_mul_of_pos_left smaller ap
  rw [Nat.mul_comm v X] at low
  omega

/-- A smaller source reaching the first advance spends more than H odd steps. -/
theorem first {B H p : ℕ} {w : List Bool} (large : 6≤B)
    (phase : 6*B-1 ≡ 32 [MOD 3^(H+2)]) (cp : 0<p) (smaller : p<4*B-1)
    (path : Route w p (6*B-1)) : H<odds w := by
  by_contra! budget
  obtain ⟨v,sv,hit⟩:=transferred cp smaller (by omega : 32≤6*B-1) (by decide)
    (by omega : 32*(4*B-1)≤22*(6*B-1)) phase path budget
  have clock:=((small_orbits sv w.length).1 hit).2
  have physical:=(itinerary path).1
  rw [clock,iterate_one] at physical
  unfold shortcutStep at physical
  split at physical <;> omega

/-- A smaller source reaching the second advance, the original upper arm,
spends more than H odd steps. -/
theorem second {B H p : ℕ} {w : List Bool} (large : 6≤B)
    (phase : 6*B-1 ≡ 32 [MOD 3^(H+2)]) (cp : 0<p) (smaller : p<4*B-1)
    (path : Route w p (9*B-1)) : H<odds w := by
  by_contra! budget
  rcases w.eq_nil_or_concat' with rfl|⟨pre,b,rfl⟩
  · change p=9*B-1 at path
    omega
  obtain ⟨z,earlier,tail⟩ := (route_append pre [b] p (9*B-1)).mp path
  rw [odds_append] at budget
  have remaining : odds pre≤H := by omega
  cases b with
  | false =>
    obtain ⟨x,e,rfl⟩:=tail
    have address : 2*(9*B-1) ≡ 97 [MOD 3^(H+2)] := by
      rw [show 2*(9*B-1)=3*(6*B-1)+1 by omega]
      exact (phase.mul_left 3).add_right 1
    rw [e] at earlier
    obtain ⟨v,sv,hit⟩ := transferred cp smaller (by omega : 97≤2*(9*B-1)) (by decide)
      (by omega : 97*(4*B-1)≤22*(2*(9*B-1))) address earlier remaining
    exact (small_orbits sv pre.length).2 hit
  | true =>
    obtain ⟨x,e,rfl⟩:=tail
    have same : z=6*B-1 := by omega
    rw [same] at earlier
    exact (first large phase cp smaller earlier).not_ge remaining

/-- The bound in ordinary iterate notation on both target clocks. -/
theorem first_two {B H p i j : ℕ} (large : 6≤B)
    (phase : 6*B-1 ≡ 32 [MOD 3^(H+2)]) (cp : 0<p) (smaller : p<4*B-1)
    (target : i=1 ∨ i=2) (hit : T^[j] p=T^[i] (4*B-1)) :
    H<shortcutOddCount j p := by
  obtain ⟨w,len,path⟩ := words j p
  have cost := (itinerary path).2
  rw [len] at cost
  rw [cost]
  have step1 : T (4*B-1)=6*B-1 := by unfold shortcutStep;split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
  have step2 : T (6*B-1)=9*B-1 := by unfold shortcutStep;split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
  rcases target with rfl|rfl
  · rw [iterate_one,step1] at hit
    exact first large phase cp smaller (hit ▸ path)
  · change T^[j] p=T (T (4*B-1)) at hit
    rw [step1,step2] at hit
    exact second large phase cp smaller (hit ▸ path)

#print axioms multiple_three
#print axioms first_two
end CollatzConjecture.OriginalRowZeroSmallCenterClock
