import Collatz.Community.Ledger.ClockSevenTwelve

/-!
# Meeting times for the shortcut Collatz map

For a pair of inputs known to reach 1, the allowed time shifts form exactly
one parity class. In the clock-seven reduction the right input is already
known to reach 1 under the original comparison hypothesis. Thus one bit of
relative timing suffices. Both branches at m = 44 have examples where that
bit must be 1, even if arbitrarily late meetings are allowed.

Fabian Franz with Astra (ChatGPT).
-/

namespace CollatzConjecture.ClockMeeting
open Function

/-- The second trajectory takes `e` additional shortcut steps. -/
def Meet (x y e : ℕ) : Prop := ∃ k, shortcutStep^[k] x = shortcutStep^[k+e] y

private theorem cycle (d : ℕ) : shortcutStep^[d] 1 = d % 2 + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iterate_succ_apply', ih]
    rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with h | h
    · rw [h, show shortcutStep (0+1) = 2 by decide]
      omega
    · rw [h, show shortcutStep (1+1) = 1 by decide]
      omega

/-- Any two dates at 1 suffice. They need not be first visits. -/
theorem meet_iff_parity {x y i j : ℕ} (hx : shortcutStep^[i] x = 1)
    (hy : shortcutStep^[j] y = 1) (e : ℕ) :
    Meet x y e ↔ (i + e) % 2 = j % 2 := by
  constructor
  · rintro ⟨k,hk⟩
    have h := congrArg (shortcutStep^[i+j]) hk
    rw [← iterate_add_apply, ← iterate_add_apply,
        show i+j+k = j+k+i by omega, show i+j+(k+e) = i+k+e+j by omega,
        iterate_add_apply _ _ i, iterate_add_apply _ _ j, hx, hy, cycle, cycle] at h
    omega
  · intro he
    refine ⟨i+j, ?_⟩
    rw [show i+j+e = i+e+j by omega, iterate_add_apply _ (i+e) j, hy,
        Nat.add_comm i j, iterate_add_apply _ _ i, hx, cycle, cycle, he]

/-- Transfer convergence from the second input using any witnessed shift. -/
theorem reaches_of_meet {x y e : ℕ} (hy : ReachesOne y) (h : Meet x y e) :
    ReachesOne x := by
  obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut y).mp hy
  obtain ⟨k,hk⟩ := h
  apply (reachesOne_iff_shortcut x).mpr
  refine ⟨j+(k+e)+k, ?_⟩
  rw [iterate_add_apply _ _ k, hk, ← iterate_add_apply,
      show j+(k+e)+(k+e) = (2*(k+e))+j by omega,
      iterate_add_apply _ _ j, hj, cycle]
  omega

/-- Once the right input reaches 1, convergence of the left is equivalent
to a meeting with a shift of zero or one. The bit is unique. -/
theorem one_bit {x y : ℕ} (hy : ReachesOne y) :
    ReachesOne x ↔ ∃! e : ℕ, e ≤ 1 ∧ Meet x y e := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut x).mp hx
    obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut y).mp hy
    refine ⟨(i+j)%2, ⟨by omega, (meet_iff_parity hi hj _).mpr (by omega)⟩, ?_⟩
    rintro e ⟨he,hm⟩
    rw [meet_iff_parity hi hj] at hm
    omega
  · rintro ⟨e,⟨_,hm⟩,_⟩
    exact reaches_of_meet hy hm

open ClockSevenTwelve (W reduced)


section Comparison

open ClockSevenTwelve (T v q Gate hartPair)
open TriplingClockSevenPair (R6 b u)
open SquareTriplingDepthSevenPriceBank

private theorem nextLabel (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  constructor
  · intro hx
    exact reaches_of_meet (e:=1) hx ⟨0, rfl⟩
  · intro h
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut _).mp h
    exact (reachesOne_iff_shortcut x).mpr ⟨i+1, hi⟩

private theorem compatible : TriplingRaisedWeightCompatible extendedTriplingWeight := by
  refine ⟨fun _ => le_rfl, ?_, fun _ he _ _ => he.le⟩
  intro n
  unfold extendedTriplingWeight
  split_ifs <;> omega

/-- The reduced right input is funded by the initial interval.
The equivalence on the left transfers a label, with no assertion of
a simultaneous trajectory from the original input. -/
theorem funded_pair {t m w M a z : ℕ}
    (gm : 5 ≤ m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (run : M = 2^a*z) (odd : z%2 = 1)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    (ReachesOne (v t) ↔ ReachesOne (reduced (3^a*z))) ∧
    ReachesOne (9*reduced (3^a*z)+2) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using nextLabel x
  have gq : Gate ReachesOne (q t) := by
    have gap := (TriplingClockSevenPair.budgets t).2.2.1
    change 13401 + 13536*t ≤ R6 (b t) - R6 (q t) at gap
    exact below (q t) (by unfold q; omega) (by unfold q; omega) (by omega)
  obtain ⟨left,right⟩ := hartPair step (by omega) hw shape level gq run odd
  refine ⟨left, right.mp ?_⟩
  have upper : 8*(4^(m+1)*w) ≤ 8^m*w := by
    have h := Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (by decide : 0<2) (show 3+2*(m+1) ≤ 3*m by omega))
    rw [Nat.pow_add, Nat.pow_mul 2 2, Nat.pow_mul 2 3, Nat.mul_assoc] at h
    exact h
  have lower : 4 ≤ 4^(m+1)*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<4) (show 1 ≤ m+1 by omega))
      (by simpa using Nat.mul_le_mul_left (4^(m+1)) hw)
  have bound : b t ≤ R6 (b t) :=
    (extendedTriplingWeight_ge _).trans (bounds compatible _).1
  refine (initial_interval (n:=4^(m+1)*w-1) nextLabel (prices compatible) below (by omega)
    (Nat.lt_of_lt_of_le ?_ bound)).mpr ⟨0,rfl⟩
  unfold W at shape
  unfold b
  omega

/-- The pointwise comparison at the original parent is exactly a meeting
on the reduced pair, allowing one extra step on its second arm. -/
theorem comparison_iff {t m w M a z : ℕ}
    (gm : 5 ≤ m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (run : M = 2^a*z) (odd : z%2 = 1)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    let r := reduced (3^a*z)
    (ReachesOne (u t) ↔ ReachesOne (v t)) ↔ ∃ e ≤ 1, Meet r (9*r+2) e := by
  obtain ⟨left,right⟩ := funded_pair gm hw shape level run odd below
  have profile := TriplingClockSevenPair.profile t
  have hu : ReachesOne (u t) := by
    have ag := below
    rw [profile.1] at ag
    exact (TriplingClockSevenLeft.all_left nextLabel compatible
      (d:=4) (D:=6) (v:=TriplingClockSevenPair.v t) (by decide) (Or.inl rfl)
      (by unfold u; omega) profile.2.2.2.2.1
      (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact profile.2.1) ag).mpr ⟨0,rfl⟩
  constructor
  · intro h
    exact ((one_bit right).mp (left.mp (h.mp hu))).exists
  · rintro ⟨_,_,hm⟩
    exact ⟨fun _ => left.mpr (reaches_of_meet right hm), fun _ => hu⟩

end Comparison

/-- A shortcut first hit, recorded with its actual date. -/
def FirstOne (x i : ℕ) : Prop :=
  shortcutStep^[i] x = 1 ∧ ∀ k < i, shortcutStep^[k] x ≠ 1

/-- A visit to 20 fixes the first visit to 1 six steps later.
The value 4 two steps before the hit rules out an earlier visit to 1. -/
theorem first_of_twenty {x i : ℕ} (hx : shortcutStep^[i] x = 20) :
    FirstOne x (i+6) := by
  have h4 : shortcutStep^[i+4] x = 4 := by
    rw [Nat.add_comm, iterate_add_apply, hx]
    decide
  constructor
  · rw [Nat.add_comm, iterate_add_apply, hx]
    decide
  · intro k hk h1
    by_cases h : k ≤ i+4
    · have a := congrArg (shortcutStep^[i+4-k]) h1
      rw [← iterate_add_apply, Nat.sub_add_cancel h, h4, cycle] at a
      omega
    · rw [show k = i+5 by omega, Nat.add_comm, iterate_add_apply, hx] at h1
      exact (by decide : shortcutStep^[5] 20 ≠ 1) h1

/-- Concrete inputs in the m = 44 subfamily with no factor of 2 in M.
The mod-4 indicator distinguishes the lower (3) and upper (1) branches. -/
def Witness (w branch residue i j : ℕ) : Prop :=
  let t := (8^44*w-6496)/6561
  let M := (9^45*w+1)/16
  let r := reduced M
  0 < w ∧ w % 16 = 7 ∧ t % 3 = 0 ∧ W t = 8^44*w ∧
  9^45*w+1 = 16*M ∧ M % 2 = 1 ∧ M % 4 = branch ∧ r % 128 = residue ∧
  FirstOne r i ∧ FirstOne (9*r+2) j ∧
  (∀ k, shortcutStep^[k] r ≠ shortcutStep^[k] (9*r+2)) ∧ Meet r (9*r+2) 1

private theorem opposite {x y i j : ℕ} (hx : FirstOne x i) (hy : FirstOne y j)
    (diff : i % 2 ≠ j % 2) :
    FirstOne x i ∧ FirstOne y j ∧
    (∀ k, shortcutStep^[k] x ≠ shortcutStep^[k] y) ∧ Meet x y 1 := by
  refine ⟨hx,hy,?_,(meet_iff_parity hx.1 hy.1 _).mpr (by omega)⟩
  intro k h
  exact diff ((meet_iff_parity hx.1 hy.1 0).mp ⟨k,h⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem lower_witness : Witness 7022167 3 14 719 670 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, opposite ?_ ?_ (by decide)⟩
  · exact first_of_twenty (i:=713) (by decide +kernel)
  · exact first_of_twenty (i:=664) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem upper_witness : Witness 1353463 1 37 796 739 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, opposite ?_ ?_ (by decide)⟩
  · exact first_of_twenty (i:=790) (by decide +kernel)
  · exact first_of_twenty (i:=733) (by decide +kernel)

end CollatzConjecture.ClockMeeting
