import Collatz.Community.Ledger.ArrivalCapacity

/- Inverting an arbitrary expanding parity block repeatedly. Everything is
   over the naturals. The divisibility test includes positivity of the
   recovered source and gives its exact size. -/
namespace CollatzConjecture.RepeatedBlockInverse
open Function
set_option autoImplicit false
set_option maxHeartbeats 750000

structure Block where
  d : ℕ
  r : ℕ
  small : r < 2^d
  grows : 2^d < shortcutSlope d r

namespace Block
variable (w : Block)

def a := shortcutSlope w.d w.r
def b := 2^w.d
def t := shortcutStep^[w.d] w.r
def c := w.b*w.t - w.a*w.r
def F (z : ℕ) := (w.a-w.b)*z + w.c

theorem growth : w.b < w.a := w.grows
theorem pb : 0 < w.b := by unfold b; positivity
theorem pa : 0 < w.a := w.pb.trans w.growth
theorem cop : w.a.Coprime w.b := by
  unfold a b
  rw [shortcutSlope_eq_three_pow]
  exact ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _

theorem affine : w.c + w.a*w.r = w.b*w.t :=
  Nat.sub_add_cancel (shortcutSlope_mul_le_shortcutIterate _ _)

theorem mono : StrictMono w.F := by
  intro x y h
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (Nat.sub_pos_of_lt w.growth)) _

theorem balance (x : ℕ) : w.F x + w.b*x = w.a*x + w.c := by
  unfold F
  rw [Nat.sub_mul,add_right_comm,Nat.sub_add_cancel (Nat.mul_le_mul_right _ w.growth.le)]

/-- The image of the residue class r modulo b consists exactly of the
    nonnegative x such that a divides F(x). -/
theorem residue (x : ℕ) : w.a ∣ w.F x ↔ x % w.a = w.t := by
  have ht : w.t < w.a := by
    simpa only [t,a,mul_one] using
      (shortcutIterate_lt_slope_mul_iff w.d w.r 1).mpr (by simpa using w.small)
  have e : w.F x + w.b*x + w.a*w.r = w.a*x + w.b*w.t := by
    rw [w.balance,add_assoc,w.affine]
  have em : w.F x + w.b*x ≡ w.b*w.t [MOD w.a] := by
    have h := congrArg (· % w.a) e
    unfold Nat.ModEq
    simpa only [Nat.add_mul_mod_self_left,Nat.mul_add_mod_self_left] using h
  constructor
  · intro h
    have hm : w.b*x ≡ w.b*w.t [MOD w.a] :=
      (Nat.modEq_zero_iff_dvd.mpr h).add_left_cancel (by simpa using em)
    have hz := Nat.ModEq.cancel_left_of_coprime w.cop hm
    exact Eq.trans hz (Nat.mod_eq_of_lt ht)
  · intro h
    have hx : x ≡ w.t [MOD w.a] := h.trans (Nat.mod_eq_of_lt ht).symm
    exact Nat.modEq_zero_iff_dvd.mp ((hx.mul_left w.b).add_right_cancel (by simpa using em))

/-- One inverse block. -/
theorem back {x : ℕ} (hx : 0 < x) (hd : w.a ∣ w.F x) :
    ∃ m : ℕ, 0 < m ∧ shortcutStep^[w.d] m = x ∧ shortcutSlope w.d m = w.a ∧
      w.a*w.F m = w.b*w.F x := by
  let q := x / w.a
  have ex : w.t + w.a*q = x := by
    rw [← (w.residue x).mp hd]
    exact Nat.mod_add_div _ _
  have hr : 0 < w.r := by
    by_contra! hr
    have e : w.r = 0 := by omega
    have ha : shortcutSlope w.d w.r = 1 := by
      rw [e]
      generalize w.d = d
      induction d with
      | zero => rfl
      | succ i ih => simp [shortcutSlope,shortcutStep,ih]
    have h := w.grows
    have p := w.pb
    unfold b at p
    omega
  refine ⟨w.r+w.b*q,by omega,?_,?_,?_⟩
  · unfold b
    rw [shortcutIterate_add_pow]
    exact ex
  · exact shortcutSlope_add_pow _ _ _
  · have hh : w.a*(w.r+w.b*q) + w.c = w.b*x := by
      rw [← ex,mul_add,add_right_comm,add_comm (w.a*w.r),w.affine]
      ring
    unfold F
    have hg := Nat.sub_add_cancel w.growth.le
    have he := congrArg ((w.a-w.b) * ·) hh
    have hc := congrArg (· * w.c) hg
    linarith only [he,hc]

/-- Repeated affine inversion at arbitrary depth. -/
theorem repeat_back {x : ℕ} (hx : 0 < x) (s : ℕ) (hd : w.a^s ∣ w.F x) :
    ∃ m : ℕ, 0 < m ∧ shortcutStep^[s*w.d] m = x ∧ shortcutSlope (s*w.d) m = w.a^s ∧
      w.a^s*w.F m = w.b^s*w.F x := by
  induction s generalizing x with
  | zero => exact ⟨x,hx,by simp,by simp [shortcutSlope],by simp⟩
  | succ s ih =>
    rw [pow_succ'] at hd
    obtain ⟨z,hz,ez,sz,fz⟩ := w.back hx (dvd_of_mul_right_dvd hd)
    have dz : w.a^s ∣ w.F z := by
      apply Nat.dvd_of_mul_dvd_mul_left w.pa
      rw [fz]
      exact dvd_mul_of_dvd_right hd _
    obtain ⟨m,hm,he,hs,hf⟩ := ih hz dz
    refine ⟨m,hm,?_,?_,?_⟩
    · rw [Nat.succ_mul,add_comm,iterate_add_apply,he,ez]
    · rw [Nat.succ_mul,shortcutSlope_add,hs,he,sz,pow_succ]
    · rw [pow_succ',pow_succ',mul_assoc,hf,mul_left_comm,fz]
      ring

/-- A single integer inequality is equivalent to the recovered source
    being smaller than a prescribed threshold. -/
theorem compare {x m n s : ℕ} (hf : w.a^s*w.F m = w.b^s*w.F x) :
    m<n ↔ w.b^s*w.F x < w.a^s*w.F n := by
  rw [← hf, mul_lt_mul_iff_right₀ (pow_pos w.pa s), w.mono.lt_iff_lt]

theorem inverse_iff {x : ℕ} (hx : 0 < x) (s : ℕ) :
    w.a^s ∣ w.F x ↔ ∃ m : ℕ, 0 < m ∧ shortcutStep^[s*w.d] m = x ∧
      shortcutSlope (s*w.d) m = w.a^s ∧ w.a^s*w.F m = w.b^s*w.F x := by
  refine ⟨w.repeat_back hx s,?_⟩
  rintro ⟨m,_,_,_,e⟩
  apply ((w.cop.pow_left s).pow_right s).dvd_of_dvd_mul_left
  rw [← e]
  exact dvd_mul_right _ _

/-- Direct conclusion about ordinary Collatz trajectories, with no
    nonrepetition, upper bound or prior convergence assumption. -/
theorem smaller {n h s : ℕ} (hn : 0 < n)
    (hd : w.a^s ∣ w.F (shortcutStep^[h] n))
    (hlt : w.b^s*w.F (shortcutStep^[h] n) < w.a^s*w.F n) :
    MeetsSmaller n := by
  obtain ⟨m,hm,he,_,hf⟩ := w.repeat_back (ReciprocalGainTransfer.positive_iter hn h) s hd
  exact Classical.byContradiction fun hno =>
    not_le_of_gt ((w.compare hf).mpr hlt)
      (CommonContinuation.Linked.floor ⟨hm,h,s*w.d,he.symm⟩ hno)

#print axioms inverse_iff
#print axioms smaller
end Block
end CollatzConjecture.RepeatedBlockInverse
