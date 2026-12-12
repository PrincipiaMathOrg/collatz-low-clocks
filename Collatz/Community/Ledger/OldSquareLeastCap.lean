import Collatz.Community.Ledger.HardSquareOrbitReceipt

/-! A peak above all earlier funded endpoints forces a lower bound on any height
that connects the original physical arms. At the hard row-zero parent the bound is sharp. -/
namespace CollatzConjecture.OldSquareLeastCap
open Function TriplingOrbitComponentResidual TriplingMersenneSupport

/-- An orbit remains below the given height, including its starting point. -/
def BoundedBy (H x : ℕ) : Prop := ∀ i, shortcutStep^[i] x ≤ H

private theorem bounded_step {a b H : ℕ} (cap : a ≤ H) (e : shortcutStep a = b) :
    BoundedBy H a ↔ BoundedBy H b := by
  constructor
  · intro h i
    simpa only [iterate_succ_apply,e] using h (i+1)
  · intro h i
    cases i with
    | zero => exact cap
    | succ i => simpa only [iterate_succ_apply,e] using h i

private theorem lift_bound {x H K : ℕ} (h : BoundedBy H x) (hk : H ≤ K) : BoundedBy K x :=
  fun i => (h i).trans hk

/-- All earlier physical and original-wallet endpoints stay under H. An upper-arm visit
higher than H must then fit into the cap of every accepting walk, at every height. -/
theorem peak_le_join_cap {B H M k : ℕ} (lower : BoundedBy H B)
    (prior : ∀ d, S d → d < B → BoundedBy H d ∧ BoundedBy H (upper d))
    (wallet : ∀ y, 0 < y → 196609*y ≤ B → BoundedBy H 1 ∧ BoundedBy H y)
    (peak : H < shortcutStep^[k] (upper B)) (join : Join B M) :
    shortcutStep^[k] (upper B) ≤ M := by
  let K := max H M
  have hk : H ≤ K := le_max_left _ _
  have mk : M ≤ K := le_max_right _ _
  have invariant {a b : Fin M} (edge : Ordinary a b ∨ Special B a b) :
      BoundedBy K (value a) ↔ BoundedBy K (value b) := by
    rcases edge with ordinary|⟨phys,lt,endpoint⟩|⟨one,cost⟩
    · exact bounded_step ((value_le a).trans mk) ordinary
    · obtain ⟨lo,hi⟩ := prior _ phys lt
      rw [endpoint]
      exact ⟨fun _ => lift_bound hi hk,fun _ => lift_bound lo hk⟩
    · obtain ⟨lo,hi⟩ := wallet _ (value_pos b) cost
      rw [one]
      exact ⟨fun _ => lift_bound hi hk,fun _ => lift_bound lo hk⟩
  obtain ⟨a,b,lo,hi,⟨w⟩⟩ := join
  have labels : BoundedBy K (value a) ↔ BoundedBy K (value b) := by
    clear lo hi
    induction w with
    | nil => exact Iff.rfl
    | cons e _ ih =>
      rcases e.2 with f|back
      · exact (invariant f).trans ih
      · exact (invariant back).symm.trans ih
  rw [lo,hi] at labels
  have q := labels.mp (lift_bound lower hk) k
  dsimp [K] at q
  omega

abbrev B : ℕ := 72154
abbrev top : ℕ := 12324038948

open private earlier_stays safe_sound safe from Collatz.Community.Ledger.HardSquareOrbitReceipt

set_option maxRecDepth 20000 in
private theorem concrete_peak : shortcutStep^[111] (upper B) = top := by decide +kernel

private theorem peak_necessary {M : ℕ} (j : Join B M) : top ≤ M := by
  have lower : BoundedBy (B^2) B := safe_sound (k:=32) (by decide +kernel)
  have prior : ∀ d, S d → d < B → BoundedBy (B^2) d ∧ BoundedBy (B^2) (upper d) :=
    fun _ physical earlier => earlier_stays physical earlier
  have wallet : ∀ y, 0 < y → 196609*y ≤ B → BoundedBy (B^2) 1 ∧ BoundedBy (B^2) y := by
    intro y pos cost
    change 196609*y ≤ 72154 at cost
    omega
  have above : B^2 < shortcutStep^[111] (upper B) := by rw [concrete_peak]; decide
  simpa only [concrete_peak] using peak_le_join_cap lower prior wallet above j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_bound : (∀ i : Fin 33, shortcutStep^[i.val] B ≤ top) ∧
    (∀ i : Fin 244, shortcutStep^[i.val] (upper B) ≤ top) ∧
    shortcutStep^[32] B = shortcutStep^[243] (upper B) := by decide +kernel

/-- Sharp for the entire original graph, with every earlier sparse edge and every original wallet edge. -/
theorem join_iff (M : ℕ) : Join B M ↔ top ≤ M := by
  refine ⟨peak_necessary,?_⟩
  intro h
  let a := vertex (M:=M) B (by decide) ((by decide : B ≤ top).trans h)
  let b := vertex (M:=M) (upper B) (by decide) ((by decide : upper B ≤ top).trans h)
  have av : value a=B := value_vertex ..
  have bv : value b=upper B := value_vertex ..
  have lo : value (stopped^[32] a)=shortcutStep^[32] B := by
    apply (value_iterate_stopped a 32 (fun i hi => by
      rw [av]
      exact (prefix_bound.1 ⟨i,by omega⟩).trans h)).trans
    rw [av]
  have hi : value (stopped^[243] b)=shortcutStep^[243] (upper B) := by
    apply (value_iterate_stopped b 243 (fun i hi => by
      rw [bv]
      exact (prefix_bound.2.1 ⟨i,by omega⟩).trans h)).trans
    rw [bv]
  have meet := value_injective (lo.trans (prefix_bound.2.2.trans hi.symm))
  exact ⟨a,b,av,bv,bounded_of_ordinary ((reaches_iterate_stopped a 32).trans
    (meet.symm ▸ (reaches_iterate_stopped b 243).symm))⟩

#print axioms peak_le_join_cap
#print axioms join_iff
end CollatzConjecture.OldSquareLeastCap
