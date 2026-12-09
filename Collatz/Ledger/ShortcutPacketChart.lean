import Collatz.Ledger.ShortcutBlockTransport
import Collatz.Ledger.ShortcutEndpointChildren
import Collatz.Ledger.ShortcutHeightCap

/-! # Integer affine charts at switches between arbitrary fixed-length words -/

namespace CollatzConjecture

open Function

/-- The numerator of the coordinate centered on the fixed point of the
word read at `a`, evaluated at `x`. -/
def shortcutPacketChart (d a x : ℕ) : ℤ :=
  (2 : ℤ)^d * ((x : ℤ) - (shortcutStep^[d] a : ℕ)) -
    (shortcutSlope d a : ℤ) * ((x : ℤ)-(a : ℤ))

/-- The full dyadic modulus of the chart detects exactly the starting
residue of the chosen word. -/
theorem dvd_shortcutPacketChart_iff_modEq (d a x : ℕ) :
    (2 : ℤ)^d ∣ shortcutPacketChart d a x ↔ Nat.ModEq (2^d) a x := by
  let s := shortcutSlope d a
  have hcop : Nat.Coprime (2^d) s := by
    dsimp [s]
    rw [shortcutSlope_eq_three_pow]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hd : (2 : ℤ)^d ∣ (2 : ℤ)^d * ((x : ℤ) - (shortcutStep^[d] a : ℕ)) := dvd_mul_right _ _
  have hdiff : (2 : ℤ)^d ∣ shortcutPacketChart d a x ↔
      (2 : ℤ)^d ∣ (s : ℤ) * ((x : ℤ)-(a : ℤ)) := by
    constructor
    · intro h
      simpa only [shortcutPacketChart, s, sub_sub_cancel] using dvd_sub hd h
    · intro h
      exact dvd_sub hd h
  have hnat : (2 : ℤ)^d ∣ (s : ℤ) * ((x : ℤ)-(a : ℤ)) ↔
      Nat.ModEq (2^d) (s*a) (s*x) := by
    rw [mul_sub]
    exact_mod_cast (Int.modEq_iff_dvd.symm : (2^d : ℤ) ∣ (↑(s*x) : ℤ) - ↑(s*a) ↔
      Int.ModEq (2^d) (↑(s*a)) (↑(s*x)))
  rw [hdiff, hnat]
  exact ⟨fun h => h.cancel_left_of_coprime hcop, fun h => h.mul_left s⟩

/-- Before a word switch, the full word is precisely the condition of
divisibility by its binary clock denominator. -/
theorem dvd_shortcutPacketChart_iff_parityWord (d a x : ℕ) :
    (2 : ℤ)^d ∣ shortcutPacketChart d a x ↔
      ∀ j < d, Even (shortcutStep^[j] a) ↔ Even (shortcutStep^[j] x) := by
  rw [dvd_shortcutPacketChart_iff_modEq]
  refine ⟨?_, shortcut_modEq_of_agreeing_parity⟩
  intro h j hj
  let r := a % 2^d
  have ha : r + 2^d*(a/2^d) = a := Nat.mod_add_div _ _
  have hx : r + 2^d*(x/2^d) = x := by
    change a % 2^d = x % 2^d at h
    simpa only [r,h] using Nat.mod_add_div x (2^d)
  exact (ha ▸ shortcut_parity_before_of_add_pow hj r (a/2^d)).trans
    (hx ▸ shortcut_parity_before_of_add_pow hj r (x/2^d)).symm

/-- Within a repeated word the shifted coordinate evolves homogeneously. -/
theorem shortcutPacketChart_step (d a x : ℕ) (h : Nat.ModEq (2^d) a x) :
    (2 : ℤ)^d * shortcutPacketChart d a (shortcutStep^[d] x) =
      (shortcutSlope d a : ℤ) * shortcutPacketChart d a x := by
  let r := a % 2^d
  have ha : (r:ℤ)+(2:ℤ)^d*((a/2^d:ℕ):ℤ) = a := by
    exact_mod_cast (Nat.mod_add_div a (2^d))
  have hh : a % 2^d = x % 2^d := h
  have hx : (r:ℤ)+(2:ℤ)^d*((x/2^d:ℕ):ℤ) = x := by
    exact_mod_cast (show r + 2^d*(x/2^d) = x from by
      simpa only [r,hh] using Nat.mod_add_div x (2^d))
  have haNat : r + 2^d*(a/2^d) = a := Nat.mod_add_div _ _
  have hxNat : r + 2^d*(x/2^d) = x := by
    simpa only [r,hh] using Nat.mod_add_div x (2^d)
  have hs : shortcutSlope d r = shortcutSlope d a := by
    simpa only [haNat] using (shortcutSlope_add_pow d r (a/2^d)).symm
  have hTa : (shortcutStep^[d] a : ℤ) =
      (shortcutStep^[d] r : ℤ)+(shortcutSlope d a : ℤ)*((a/2^d:ℕ):ℤ) := by
    exact_mod_cast (by simpa only [haNat,hs] using shortcutIterate_add_pow d r (a/2^d) :
      (shortcutStep^[d] a : ℕ) = shortcutStep^[d] r+shortcutSlope d a*(a/2^d))
  have hTx : (shortcutStep^[d] x : ℤ) =
      (shortcutStep^[d] r : ℤ)+(shortcutSlope d a : ℤ)*((x/2^d:ℕ):ℤ) := by
    exact_mod_cast (by simpa only [hxNat,hs] using shortcutIterate_add_pow d r (x/2^d) :
      (shortcutStep^[d] x : ℕ) = shortcutStep^[d] r+shortcutSlope d a*(x/2^d))
  have hAff : (2:ℤ)^d * ((shortcutStep^[d] x : ℤ)-(shortcutStep^[d] a : ℤ)) =
      (shortcutSlope d a : ℤ)*((x:ℤ)-(a:ℤ)) := by
    linear_combination (2:ℤ)^d*(hTx-hTa)+(shortcutSlope d a : ℤ)*(hx-ha)
  unfold shortcutPacketChart
  linear_combination ((2:ℤ)^d-(shortcutSlope d a : ℤ))*hAff

/-- Each copy of a repeated packet contributes one full binary clock
denominator to the homogeneous chart identity. -/
theorem shortcutPacketChart_run (d a x r : ℕ)
    (hsame : ∀ j < r, Nat.ModEq (2^d) a (shortcutStep^[j*d] x)) :
    ((2:ℤ)^d)^r * shortcutPacketChart d a (shortcutStep^[r*d] x) =
      (shortcutSlope d a : ℤ)^r * shortcutPacketChart d a x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun j hj => hsame j (Nat.lt_succ_of_lt hj))
    have hstep := shortcutPacketChart_step d a (shortcutStep^[r*d] x) (hsame r (Nat.lt_succ_self _))
    rw [Nat.succ_mul, Nat.add_comm (r*d) d, iterate_add_apply]
    calc
      _ = ((2:ℤ)^d)^r * ((2:ℤ)^d *
          shortcutPacketChart d a (shortcutStep^[d] (shortcutStep^[r*d] x))) := by rw [pow_succ]; ring
      _ = (shortcutSlope d a : ℤ) * (((2:ℤ)^d)^r *
          shortcutPacketChart d a (shortcutStep^[r*d] x)) := by rw [hstep]; ring
      _ = _ := by rw [hprev,pow_succ]; ring

/-- A switch bounds the initial dyadic divisibility from both sides.
The lower power records all copies of the previous packet. -/
theorem shortcutPacketChart_switch_dvd (d a x r : ℕ)
    (hsame : ∀ j < r, Nat.ModEq (2^d) a (shortcutStep^[j*d] x))
    (hnext : ¬ Nat.ModEq (2^d) a (shortcutStep^[r*d] x)) :
    ((2:ℕ)^d)^r ∣ (shortcutPacketChart d a x).natAbs ∧
      ¬ ((2:ℕ)^d)^(r+1) ∣ (shortcutPacketChart d a x).natAbs := by
  let M : ℕ := 2^d
  let A := shortcutSlope d a
  let P := (shortcutPacketChart d a x).natAbs
  let Q := (shortcutPacketChart d a (shortcutStep^[r*d] x)).natAbs
  have hEq : M^r*Q = A^r*P := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, (show Int.natAbs (2 : ℤ) = 2 from rfl), Int.natAbs_natCast,
      M,A,P,Q] using congrArg Int.natAbs (shortcutPacketChart_run d a x r hsame)
  have hc : Nat.Coprime (M^r) (A^r) := by
    dsimp [M,A]
    rw [shortcutSlope_eq_three_pow]
    exact (((by decide : Nat.Coprime 2 3).pow_left d).pow_right _).pow _ _
  change M^r ∣ P ∧ ¬ M^(r+1) ∣ P
  refine ⟨hc.dvd_of_dvd_mul_left ⟨Q,hEq.symm⟩,?_⟩
  rintro ⟨u,hu⟩
  have hpos : 0 < M^r := by dsimp [M]; positivity
  have hQeq : Q = M*(A^r*u) := Nat.eq_of_mul_eq_mul_left hpos (by
    calc
      _ = A^r*P := hEq
      _ = _ := by rw [hu,pow_succ]; ring)
  have hd : M ∣ Q := ⟨_,hQeq⟩
  apply hnext
  apply (dvd_shortcutPacketChart_iff_modEq _ _ _).mp
  apply Int.dvd_natAbs.mp
  exact_mod_cast hd

#print axioms dvd_shortcutPacketChart_iff_modEq
#print axioms dvd_shortcutPacketChart_iff_parityWord
#print axioms shortcutPacketChart_step
#print axioms shortcutPacketChart_run
#print axioms shortcutPacketChart_switch_dvd

end CollatzConjecture
