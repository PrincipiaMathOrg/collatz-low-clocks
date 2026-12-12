import Collatz.Community.Ledger.OriginalOneCenterExcursions
import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings

/-! # An effective excursion factor at every depth near one

If the whole physical suffix stays below `M*Y`, its shadow stays among
the positive integers up to `M` at every clock. Before its first hit
on one these integers are distinct. The remaining laps of the cycle
give an explicit ratio of four to three for each pair of steps.
-/
namespace CollatzConjecture.OriginalOneCenterLinearExcursions

open Function
open OriginalOneCenterExcursions (ForcesLast)
open TriplingPhysicalBitHorizonWords (Route odds odds_le offset itinerary route_iff)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private route_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
local notation "T" => shortcutStep

private theorem zero_fixed (i : ℕ) : T^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ih]; decide

private theorem orbit_positive {v i j X : ℕ} (hit : T^[j] v = X) (xp : 0 < X) (le : i ≤ j) :
    0 < T^[i] v := by
  by_contra! zero
  rw [show j = j-i+i by omega, iterate_add_apply, show T^[i] v = 0 by omega, zero_fixed] at hit
  omega

private theorem suffix {w : List Bool} {z Y i : ℕ} (path : Route w z Y) (le : i ≤ w.length) :
    Route (w.drop i) (T^[i] z) Y := by
  obtain ⟨x, pre, post⟩ := (route_append (w.take i) (w.drop i) z Y).mp
    (by simpa only [List.take_append_drop] using path)
  have atX := (itinerary pre).1
  rw [List.length_take, Nat.min_eq_left le] at atX
  rwa [atX]

private theorem ratio {w : List Bool} {v z Y : ℕ} (yp : 0 < Y)
    (shadow : Route w v 1) (physical : Route w z Y) : Y*v ≤ z := by
  have small : 2^w.length = 3^odds w*v+offset w := by
    simpa only [Nat.mul_one] using (route_iff ..).mp shadow
  have big := (route_iff ..).mp physical
  have off := Nat.le_mul_of_pos_right (offset w) yp
  apply Nat.le_of_mul_le_mul_left (c := 3^(odds w)) _ (by positivity)
  nlinarith only [congrArg (·*Y) small, big, off]

private theorem shadow_at_one {w : List Bool} {C Y H : ℕ} (cp : 0 < C) (yp : 0 < Y)
    (phase : Y ≡ 1 [MOD 3^H]) (physical : Route w C Y) (budget : odds w ≤ H) :
    ∃ v > 0, Route w v 1 := by
  have source := (address_iff_source w yp).mpr ⟨C, cp, physical⟩
  have reduced := phase.of_dvd (pow_dvd_pow 3 budget)
  have center : Address w 1 := by
    unfold Address at source ⊢
    exact (reduced.mul_left _).symm.trans source
  exact positive_source w (by decide) center

private theorem first_hit {v j M : ℕ} (hit : T^[j] v = 1)
    (cap : ∀ i ≤ j, T^[i] v ≤ M) : ∃ i ≤ M, T^[i] v = 1 := by
  classical
  have ex : ∃ i, T^[i] v = 1 := ⟨j, hit⟩
  let h := Nat.find ex
  have atH : T^[h] v = 1 := Nat.find_spec ex
  have hj : h ≤ j := Nat.find_min' ex hit
  by_cases enough : h ≤ M
  · exact ⟨h, enough, atH⟩
  have diff {a b : ℕ} (ab : a < b) (bh : b ≤ h) : T^[a] v ≠ T^[b] v := by
    intro same
    apply Nat.find_min ex (show h-b+a < h by omega)
    calc
      _ = T^[h-b] (T^[a] v) := iterate_add_apply ..
      _ = T^[h-b] (T^[b] v) := by rw [same]
      _ = 1 := by rw [← iterate_add_apply, Nat.sub_add_cancel bh, atH]
  let walk (a : Fin (M+1)) : Fin M :=
    ⟨T^[a.val] v-1, by
      have p := orbit_positive hit (by decide) (show a.val ≤ j by omega)
      have b := cap a (by omega)
      omega⟩
  have injective : Injective walk := by
    intro a b eqn
    have same := congrArg Fin.val eqn
    change T^[a.val] v-1 = T^[b.val] v-1 at same
    have pa := orbit_positive hit (by decide) (show a.val ≤ j by omega)
    have pb := orbit_positive hit (by decide) (show b.val ≤ j by omega)
    have identical : T^[a.val] v = T^[b.val] v := by omega
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with lt | eq | gt
    · exact (diff lt (by omega) identical).elim
    · exact eq
    · exact (diff gt (by omega) identical.symm).elim
  have count := Fintype.card_le_of_injective walk injective
  simp at count

private theorem cycle (r : ℕ) :
    T^[2*r] 1 = 1 ∧ T^[2*r] 2 = 2 ∧ shortcutSlope (2*r) 1 = 3^r := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    rw [Nat.mul_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [iterate_add_apply, show T^[2] 1 = 1 by decide, ih.1]
    · rw [iterate_add_apply, show T^[2] 2 = 2 by decide, ih.2.1]
    · rw [shortcutSlope_add, ih.1, ih.2.2, show shortcutSlope 2 1 = 3 by decide, pow_succ]

private theorem cycle_member (j : ℕ) : T^[j] 1 = 1 ∨ T^[j] 1 = 2 := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> decide

private theorem lap_price {r M Y z : ℕ} {w : List Bool} (len : w.length = 2*r)
    (shadow : Route w 1 1) (physical : Route w z Y) (yp : 2 ≤ Y)
    (gain : 2*M*3^r ≤ 4^r) : M*Y < z := by
  have tally := (itinerary shadow).2
  have pow3 : 3^(odds w) = 3^r := by
    rw [← tally, ← shortcutSlope_eq_three_pow, len, (cycle r).2.2]
  have pow2 : 2^w.length = 4^r := by rw [len, pow_mul]; rfl
  have atOne := (route_iff ..).mp shadow
  have atY := (route_iff ..).mp physical
  simp only [pow2, pow3, Nat.mul_one] at atOne atY
  have spread : 4^r*Y = 4^r*(Y-1)+4^r := calc
    _ = 4^r*((Y-1)+1) := congrArg (4^r*·) (by omega)
    _ = _ := by ring
  have mass : 3^r*z = 4^r*(Y-1)+3^r := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 3^r)
  calc
    _ ≤ 3^r*(M*(2*(Y-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M (by omega))
    _ = (2*M*3^r)*(Y-1) := by ring
    _ ≤ 4^r*(Y-1) := Nat.mul_le_mul_right _ gain
    _ < _ := by rw [mass]; exact Nat.lt_add_of_pos_right (by positivity)

/-- The orbit must exceed the factor `M` in its last `M+2r` steps.
The only numerical test is whether `r` laps pay twice the desired factor. -/
theorem effective (M r : ℕ) (gain : 2*M*3^r ≤ 4^r) :
    ForcesLast M (M+2*r) (M+2*r) := by
  intro C Y j cp cheap near hit
  let W := M+2*r
  have yp : 2 ≤ Y := by omega
  have long : W ≤ j := by
    by_contra! short
    obtain ⟨w, len, path⟩ := words j C
    rw [hit] at path
    have budget : odds w ≤ W := (odds_le w).trans (by omega)
    obtain ⟨v, vp, sh⟩ := shadow_at_one cp (by omega) near path budget
    have size := ratio (by omega : 0 < Y) sh path
    have lower := Nat.le_mul_of_pos_right Y vp
    omega
  let z := T^[j-W] C
  have ends : T^[W] z = Y := by
    dsimp only [z]
    rw [← iterate_add_apply, show W+(j-W) = j by omega, hit]
  obtain ⟨w, len, path⟩ := words W z
  rw [ends] at path
  have zp : 0 < z := orbit_positive hit (by omega) (Nat.sub_le ..)
  obtain ⟨v, _, shadow⟩ :=
    shadow_at_one zp (by omega) near path ((odds_le w).trans_eq len)
  have atOne := (itinerary shadow).1
  rw [len] at atOne
  by_contra! noPeak
  have phys (i : ℕ) (bound : i ≤ W) : T^[i] z ≤ M*Y := by
    have low := noPeak (i+(j-W)) (by omega) (by dsimp only [W] at *; omega)
    rwa [iterate_add_apply] at low
  have capped (i : ℕ) (bound : i ≤ W) : T^[i] v ≤ M := by
    have room : i ≤ w.length := by omega
    have cmp := ratio (by omega : 0 < Y) (suffix shadow room) (suffix path room)
    exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm Y M]; exact cmp.trans (phys i bound)) (by omega)
  obtain ⟨h, before, enter⟩ := first_hit atOne capped
  have after : T^[M] v = 1 ∨ T^[M] v = 2 := by
    rw [show M = M-h+h by omega, iterate_add_apply, enter]
    exact cycle_member _
  have rest : T^[2*r] (T^[M] v) = 1 := by
    rw [← iterate_add_apply, show 2*r+M = W by dsimp only [W]; omega, atOne]
  have one : T^[M] v = 1 := by
    rcases after with a | b
    · exact a
    · rw [b, (cycle r).2.1] at rest; contradiction
  have room : M ≤ w.length := by dsimp only [W] at len; omega
  have tail := suffix shadow room
  rw [one] at tail
  have clock : (w.drop M).length = 2*r := by rw [List.length_drop, len]; dsimp only [W]; omega
  have peak := lap_price clock tail (suffix path room) yp gain
  exact peak.not_ge (phys M (by dsimp only [W]; omega))

private theorem lap_gain {M s : ℕ} (room : 2*M ≤ 2^s) : 2*M*3^(3*s) ≤ 4^(3*s) := calc
  _ ≤ 2^s*3^(3*s) := Nat.mul_le_mul_right _ room
  _ = (2*3^3)^s := by rw [pow_mul, mul_pow]
  _ ≤ (4^3)^s := Nat.pow_le_pow_left (by decide) _
  _ = _ := (pow_mul _ _ _).symm

private theorem log_room (M : ℕ) (mp : 0 < M) : 2*M ≤ 2^(M.log2+2) := by
  have less : M < 2^(M.log2+1) := (Nat.log2_lt mp.ne').mp (by omega)
  rw [show M.log2+2 = (M.log2+1)+1 by omega, pow_succ']
  exact Nat.mul_le_mul_left _ less.le

/-- A closed-form depth for any requested factor. -/
theorem logarithmic (M : ℕ) (mp : 0 < M) :
    let W := M+6*(M.log2+2)
    ForcesLast M W W := by
  dsimp only
  rw [show 6*(M.log2+2) = 2*(3*(M.log2+2)) by ring]
  exact effective M (3*(M.log2+2)) (lap_gain (log_room M mp))

/-- At depth `H` the forced excursion factor is at least
`H - 6*floor(log₂ H) - 12` whenever this expression is positive. -/
theorem at_depth (H : ℕ) (room : 6*(H.log2+2) ≤ H) :
    ForcesLast (H-6*(H.log2+2)) H H := by
  let M := H-6*(H.log2+2)
  have cap := (Nat.mul_le_mul_left 2 (Nat.sub_le H (6*(H.log2+2)))).trans
    (log_room H (by omega))
  have W : M+2*(3*(H.log2+2)) = H := by dsimp only [M]; omega
  have cost : ForcesLast M (M+2*(3*(H.log2+2))) (M+2*(3*(H.log2+2))) :=
    effective M (3*(H.log2+2)) (lap_gain cap)
  rw [W] at cost
  intro C Y j cp cheap near path
  exact cost cp cheap near path

/-- The simpler linear factor applies at every depth from seven onward. -/
theorem linear (H : ℕ) (room : 7 ≤ H) :
    ForcesLast (H/7) H (7*(H/7)) := by
  let M := H/7
  have double (k : ℕ) : 2*(k+1) ≤ 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ (2:ℕ) (k+1)]; omega
  have pos : 0 < M := by dsimp only [M]; omega
  obtain ⟨k, eqn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have fit : 2*M ≤ 2^M := eqn ▸ double k
  have small : 7*M ≤ H := by dsimp only [M]; omega
  have result : ForcesLast M (7*M) (7*M) := by
    rw [show 7*M = M+2*(3*M) by ring]
    exact effective M (3*M) (lap_gain fit)
  intro C Y j cp cheap near path
  exact result cp cheap (near.of_dvd (pow_dvd_pow 3 small)) path

#print axioms effective
#print axioms at_depth
#print axioms linear
end CollatzConjecture.OriginalOneCenterLinearExcursions
