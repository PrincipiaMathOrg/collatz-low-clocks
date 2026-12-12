import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.Size

/-! # An unbounded cofactor window from the expanding negative-61 cycle

The low-five team supplied the source n=(1024X-2399)/243 and its negative-61
tail. Here 3^77 > 2^122 converts every 121 periodic steps into one extra
halving of reserve, making the allowed cofactor grow with the tower height.
All intermediate iterates and the complete binary-length horizon are checked.
This is ordinary orbit arithmetic. Source incidence and a comparison price
must still be supplied by the caller before inferring a paid comparison.
-/

namespace CollatzConjecture.TriplingProfile214CofactorGain

open Function

private theorem half_step (x : Nat) : x / 2 ≤ shortcutStep x := by
  unfold shortcutStep
  split_ifs <;> omega

theorem halving_reserve (r n x : Nat) (big : 2 ^ r * n ≤ x) :
    n ≤ shortcutStep^[r] x := by
  induction r generalizing x with
  | zero => simpa using big
  | succ r ih =>
    have he : 2 * (2 ^ r * n) ≤ x := by
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using big
    have hh : 2 ^ r * n ≤ x / 2 := by omega
    have ht : 2 ^ r * n ≤ shortcutStep x := hh.trans (half_step x)
    simpa [Function.iterate_succ_apply] using ih (shortcutStep x) ht

/-- Only the eleven phases of one period, uniformly lifted to all cofactors. -/
private theorem phase_checks :
    ∀ a : Fin 12, ∀ i : Fin 12, i.val ≤ a.val →
      2 ^ a.val * 243 ≤ 4 * shortcutStep^[i.val] (2 ^ a.val * 243 - 61) + 544 ∧
        2 ^ i.val ≤ 4 * shortcutSlope i.val (2 ^ a.val * 243 - 61) := by
  decide +kernel

theorem small_height (a w i : Nat) (ha : a ≤ 11) (hw : 243 ≤ w) (hi : i ≤ a) :
    2 ^ a * w ≤ 4 * shortcutStep^[i] (2 ^ a * w - 61) + 544 := by
  have checks := phase_checks ⟨a, by omega⟩ ⟨i, by omega⟩ hi
  have room : 61 ≤ 2 ^ a * 243 := by
    have positive : 0 < 2 ^ a := pow_pos (by decide) _
    omega
  have form : 2 ^ a * w - 61 = (2 ^ a * 243 - 61) + 2 ^ a * (w - 243) := by
    have h : w = 243 + (w - 243) := by omega
    have e : 2 ^ a * w = 2 ^ a * 243 + 2 ^ a * (w - 243) := by
      calc
        2 ^ a * w = 2 ^ a * (243 + (w - 243)) := congrArg (fun v : Nat => 2 ^ a * v) h
        _ = _ := by ring
    omega
  have exponent : a = i + (a - i) := by omega
  have power : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add, ← exponent]
  rw [form, show 2 ^ a * (w - 243) = 2 ^ i * (2 ^ (a - i) * (w - 243)) by
    rw [power]; ring, shortcutIterate_add_pow]
  have gain := Nat.mul_le_mul_right (2 ^ (a - i) * (w - 243)) checks.2
  have he : 2 ^ a * w = 2 ^ a * 243 + 2 ^ i * (2 ^ (a - i) * (w - 243)) := by
    have h : w = 243 + (w - 243) := by omega
    calc
      2 ^ a * w = 2 ^ a * (243 + (w - 243)) := congrArg (fun v : Nat => 2 ^ a * v) h
      _ = _ := by rw [power]; ring
  rw [he]
  nlinarith only [checks.1, gain]

theorem short_prefix (a w i : Nat) (hw : 243 ≤ w) (hi : i ≤ a) (short : i ≤ 11) :
    2 ^ a * w ≤ 4 * shortcutStep^[i] (2 ^ a * w - 61) + 544 := by
  by_cases small : a ≤ 11
  · exact small_height a w i small hw hi
  · let v := 2 ^ (a - 11) * w
    have pos : 0 < 2 ^ (a - 11) := pow_pos (by decide) _
    have large : 243 ≤ v := by dsimp [v]; nlinarith
    have eq : 2 ^ a * w = 2 ^ 11 * v := by
      have e : a = 11 + (a - 11) := by omega
      rw [e, pow_add]
      dsimp [v]
      ring
    rw [eq]
    exact small_height 11 v i (by omega) large short

theorem cycle_head (v : Nat) (positive : 0 < v) :
    shortcutStep^[11] (2048 * v - 61) = 2187 * v - 61 := by
  have form : 2048 * v - 61 = 1987 + 2 ^ 11 * (v - 1) := by omega
  rw [form, shortcutIterate_add_pow,
    show shortcutStep^[11] 1987 = 2126 by decide,
    show shortcutSlope 11 1987 = 2187 by decide]
  omega

theorem cycles (q a w : Nat) (fit : 11 * q ≤ a) (positive : 0 < w) :
    shortcutStep^[11 * q] (2 ^ a * w - 61) =
      3 ^ (7 * q) * (2 ^ (a - 11 * q) * w) - 61 := by
  induction q generalizing a w with
  | zero => simp
  | succ q ih =>
    have a11 : 11 ≤ a := by omega
    let v := 2 ^ (a - 11) * w
    have pv : 0 < v := Nat.mul_pos (pow_pos (by decide) _) positive
    have form : 2 ^ a * w = 2048 * v := by
      have e : a = (a - 11) + 11 := by omega
      conv_lhs => rw [e, pow_add]
      dsimp [v]
      norm_num
      ring
    have first : shortcutStep^[11] (2 ^ a * w - 61) =
        2 ^ (a - 11) * (2187 * w) - 61 := by
      rw [form, cycle_head v pv]
      congr 1
      dsimp [v]
      ring
    have rest := ih (a - 11) (2187 * w) (by omega) (by omega)
    rw [show 11 * (q + 1) = 11 * q + 11 by ring, Function.iterate_add_apply, first, rest]
    have he : a - 11 - 11 * q = a - 11 * (q + 1) := by omega
    rw [he, show 7 * (q + 1) = 7 * q + 7 by ring, pow_add]
    apply congrArg (fun x : Nat => x - 61)
    norm_num only [show (3 : Nat) ^ 7 = 2187 by decide]
    ring

/-- Sharper than the old fixed-quarter bound: keep the gain from full cycles. -/
theorem partial_gain (a w i : Nat) (hw : 243 ≤ w) (hi : i ≤ a) :
    3 ^ (7 * (i / 11)) * (2 ^ (a - 11 * (i / 11)) * w) ≤
      4 * shortcutStep^[i] (2 ^ a * w - 61) + 544 := by
  let q := i / 11
  let r := i % 11
  have split : i = r + 11 * q := by dsimp [r, q]; omega
  have fit : 11 * q ≤ a := by dsimp [q]; omega
  have remain : r ≤ a - 11 * q := by omega
  have short : r ≤ 11 := by dsimp [r]; omega
  have pos : 0 < 3 ^ (7 * q) := pow_pos (by decide) _
  have large : 243 ≤ 3 ^ (7 * q) * w := by nlinarith
  have h := short_prefix (a - 11 * q) (3 ^ (7 * q) * w) r large remain short
  change 3 ^ (7 * q) * (2 ^ (a - 11 * q) * w) ≤ _
  conv_rhs => rw [split, Function.iterate_add_apply, cycles q a w fit (by omega)]
  rw [show 3 ^ (7 * q) * (2 ^ (a - 11 * q) * w) =
    2 ^ (a - 11 * q) * (3 ^ (7 * q) * w) by ring]
  exact h

theorem cycle_reserve (q b : Nat) (fit : 11 * b ≤ q) :
    2 ^ (11 * q + b) ≤ 3 ^ (7 * q) := by
  have blocks : 2 ^ (122 * b) ≤ 3 ^ (77 * b) := by
    simpa only [← pow_mul] using
      (Nat.pow_le_pow_left (by decide : (2 : Nat) ^ 122 ≤ 3 ^ 77) b)
  have spare : 2 ^ (11 * (q - 11 * b)) ≤ 3 ^ (7 * (q - 11 * b)) := by
    simpa only [← pow_mul] using
      (Nat.pow_le_pow_left (by decide : (2 : Nat) ^ 11 ≤ 3 ^ 7) (q - 11 * b))
  have two : 122 * b + 11 * (q - 11 * b) = 11 * q + b := by omega
  have three : 77 * b + 7 * (q - 11 * b) = 7 * q := by omega
  rw [← two, pow_add, ← three, pow_add]
  exact Nat.mul_le_mul blocks spare

theorem full_gain (a b w : Nat) (hw : 243 ≤ w) (reserve : 121 * b ≤ a) :
    2 ^ (a + b) * w ≤ 4 * shortcutStep^[a] (2 ^ a * w - 61) + 544 := by
  have fit : 11 * b ≤ a / 11 := by omega
  have power := cycle_reserve (a / 11) b fit
  have split : a + b = (11 * (a / 11) + b) + (a - 11 * (a / 11)) := by omega
  have big : 2 ^ (a + b) * w ≤
      3 ^ (7 * (a / 11)) * (2 ^ (a - 11 * (a / 11)) * w) := by
    rw [split, pow_add]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right
      (2 ^ (a - 11 * (a / 11)) * w) power
  exact big.trans (partial_gain a w a hw le_rfl)

theorem native_bound (a w i : Nat) (hw : 243 ≤ w) (hi : i ≤ a) :
    2 ^ a * w ≤ 4 * shortcutStep^[i] (2 ^ a * w - 61) + 544 := by
  have fit : 11 * (i / 11) ≤ a := by omega
  have power : 2 ^ (11 * (i / 11)) ≤ 3 ^ (7 * (i / 11)) := by
    simpa only [← pow_mul] using
      (Nat.pow_le_pow_left (by decide : (2 : Nat) ^ 11 ≤ 3 ^ 7) (i / 11))
  have split : a = 11 * (i / 11) + (a - 11 * (i / 11)) := by omega
  have big : 2 ^ a * w ≤
      3 ^ (7 * (i / 11)) * (2 ^ (a - 11 * (i / 11)) * w) := by
    conv_lhs => rw [split, pow_add]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right
      (2 ^ (a - 11 * (i / 11)) * w) power
  exact big.trans (partial_gain a w i hw hi)

/-- The earned gain controls every native phase and all b extra worst-case steps. -/
theorem protected_gain (a b w n : Nat) (hw : 243 ≤ w) (reserve : 121 * b ≤ a)
    (margin : 4 * n + 544 ≤ 2 ^ a * w) :
    ∀ i, i ≤ a + b → n ≤ shortcutStep^[i] (2 ^ a * w - 61) := by
  intro i hi
  by_cases early : i ≤ a
  · have bound := native_bound a w i hw early
    omega
  · let r := i - a
    have extra : r ≤ b := by dsimp [r]; omega
    have split : i = r + a := by dsimp [r]; omega
    have earned := full_gain a b w hw reserve
    have scaled : 4 * (2 ^ b * n) + 544 * 2 ^ b ≤
        4 * shortcutStep^[a] (2 ^ a * w - 61) + 544 := by
      calc
        4 * (2 ^ b * n) + 544 * 2 ^ b = 2 ^ b * (4 * n + 544) := by ring
        _ ≤ 2 ^ b * (2 ^ a * w) := Nat.mul_le_mul_left _ margin
        _ = 2 ^ (a + b) * w := by rw [pow_add]; ring
        _ ≤ _ := earned
    have one : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have constant : 544 ≤ 544 * 2 ^ b := by omega
    have big : 2 ^ b * n ≤ shortcutStep^[a] (2 ^ a * w - 61) := by omega
    have small : 2 ^ r * n ≤ shortcutStep^[a] (2 ^ a * w - 61) :=
      (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) extra)).trans big
    rw [split, Function.iterate_add_apply]
    exact halving_reserve r n _ small

def source (z : Nat) : Nat := 3141403 + 226492416 * z

private theorem source_checks :
    ∀ i : Fin 14, 3141403 ≤ shortcutStep^[i.val] 3141403 ∧
      2 ^ i.val ≤ shortcutSlope i.val 3141403 := by
  decide +kernel

theorem source_prefix_control (z i : Nat) (hi : i ≤ 13) :
    source z ≤ shortcutStep^[i] (source z) := by
  have h := source_checks ⟨i, by omega⟩
  have power : 2 ^ 13 = 2 ^ i * 2 ^ (13 - i) := by rw [← pow_add]; congr 1; omega
  have form : source z = 3141403 + 2 ^ i * (2 ^ (13 - i) * (27648 * z)) := by
    rw [← mul_assoc, ← power]
    unfold source
    ring
  rw [form, shortcutIterate_add_pow]
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2)

theorem source_head (z : Nat) :
    shortcutStep^[13] (source z) = 248832 * (91 + 6561 * z) - 61 := by
  rw [show source z = 3141403 + 2 ^ 13 * (27648 * z) by unfold source; ring,
    shortcutIterate_add_pow, show shortcutStep^[13] 3141403 = 22643651 by decide,
    show shortcutSlope 13 3141403 = 59049 by decide]
  omega

theorem source_equation (h u z : Nat) (factor : 91 + 6561 * z = 2 ^ h * u) :
    243 * source z + 2399 = 8192 * (2 ^ (h + 10) * u) := by
  have original : 243 * source z + 2399 = 8388608 * (91 + 6561 * z) := by
    unfold source
    ring
  rw [original, factor, pow_add]
  ring

theorem source_margin (h u z : Nat) (hu : 0 < u)
    (factor : 91 + 6561 * z = 2 ^ h * u) :
    4 * source z + 544 ≤ 2 ^ (h + 10) * (243 * u) := by
  have eq := source_equation h u z factor
  have positive : 0 < 2 ^ h := pow_pos (by decide) _
  have large : 8 ≤ 2 ^ (h + 10) * u := by
    rw [pow_add]
    norm_num
    nlinarith only [positive, hu]
  rw [show 2 ^ (h + 10) * (243 * u) = 243 * (2 ^ (h + 10) * u) by ring]
  omega

theorem source_size (h ell u z : Nat) (hu : 0 < u)
    (factor : 91 + 6561 * z = 2 ^ h * u) (cofactor : u < 2 ^ ell) :
    Nat.size (source z) ≤ (h + 10) + ell + 6 := by
  have eq := source_equation h u z factor
  have positive : 0 < 2 ^ (h + 10) * u := Nat.mul_pos (pow_pos (by decide) _) hu
  have coarse : source z < 64 * (2 ^ (h + 10) * u) := by omega
  apply Nat.size_le.mpr
  calc
    source z < 64 * (2 ^ (h + 10) * u) := coarse
    _ ≤ 64 * (2 ^ (h + 10) * 2 ^ ell) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt cofactor))
    _ = 2 ^ ((h + 10) + ell + 6) := by rw [pow_add, pow_add]; ring

/-- Every intermediate iterate through the COMPLETE bit-length plus F horizon.
The odd cofactor is allowed to grow exponentially with the tower height. -/
theorem source_horizon (h b ell F u z : Nat) (hu : 0 < u)
    (factor : 91 + 6561 * z = 2 ^ h * u)
    (reserve : 121 * b ≤ h + 10) (cofactor : u < 2 ^ ell)
    (budget : ell + F ≤ b + 7) :
    ∀ i, i ≤ Nat.size (source z) + F → source z ≤ shortcutStep^[i] (source z) := by
  have size := source_size h ell u z hu factor cofactor
  have margin := source_margin h u z hu factor
  have head : shortcutStep^[13] (source z) = 2 ^ (h + 10) * (243 * u) - 61 := by
    rw [source_head, factor]
    apply congrArg (fun x : Nat => x - 61)
    rw [pow_add]
    ring
  have tail := protected_gain (h + 10) b (243 * u) (source z) (by omega) reserve margin
  intro i hi
  by_cases early : i ≤ 13
  · exact source_prefix_control z i early
  · have split : i = (i - 13) + 13 := by omega
    rw [split, Function.iterate_add_apply, head]
    exact tail (i - 13) (by omega)

theorem unbounded_cofactor_window (h b u z : Nat) (hu : 0 < u)
    (factor : 91 + 6561 * z = 2 ^ h * u)
    (reserve : 121 * b ≤ h + 10) (cofactor : u < 2 ^ (b + 7)) :
    ∀ i, i ≤ Nat.size (source z) → source z ≤ shortcutStep^[i] (source z) := by
  simpa using source_horizon h b (b + 7) 0 u z hu factor reserve cofactor (by omega)

#print axioms small_height
#print axioms short_prefix
#print axioms cycle_head
#print axioms cycles
#print axioms partial_gain
#print axioms cycle_reserve
#print axioms full_gain
#print axioms protected_gain
#print axioms source_prefix_control
#print axioms source_head
#print axioms source_margin
#print axioms source_size
#print axioms source_horizon
#print axioms unbounded_cofactor_window

end CollatzConjecture.TriplingProfile214CofactorGain
