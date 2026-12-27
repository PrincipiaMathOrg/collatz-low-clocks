import Collatz.Community.Ledger.Row314SignedFloorBuyer

/-!
# A finite donor clock for the signed Floor checker

`Row314SignedFloorBuyer.check r m d hd crossed z` accepts a donor form `d` at donor clock `hd`.
For a donor of positive stride this module bounds `hd`, with no assumption that any buyer has an
accepted chart.

* `run_stride_dvd`: an accepted affine replay of `h` steps has stride divisible by `2^h`.
* `facts`: an accepted check gives `9 ∣ d.2`, the price bound `d.2 ≤ 2^65 * 990677827584 * m`
  and `2^hd ∣ d.2`. The power of two comes from the accepted run on `d` itself, which the
  check contains in either orientation: the lower equation when straight, the upper when
  crossed.
* `product_le`: hence `9 * 2^hd ≤ 2^65 * 990677827584 * m` when `0 < d.2`.
* `clock_le_125` for `m ≤ 14348907`, `clock_le_115` for `m ≤ 19683`, `clock_le_101` for `m = 1`.
* `bounded_iff`: the accepted positive-stride charts of a class, with any predicate `S` on the
  donor kept, are exactly those inside the finite box `hd ≤ 125`,
  `d.1 < 2^65 * (273737926450 + 990677827584 * r)`, `d.2 ≤ 2^65 * 990677827584 * m`,
  `9 * 2^hd ∣ d.2`.

Number control: `9 * 2^126 > 2^65 * 990677827584 * 14348907`, as `990677827584 = 2^24 * 3^10`.
-/
namespace CollatzConjecture.Row314SignedFloorHorizon
open Row314AffineWordReplay (run)
open Row314DirectAffineCoupons (Form)
open Row314SignedCarryBuyer (Sign signedAgree)
open Row314SignedFloorBuyer (check sourceForm)
set_option autoImplicit false

/-- An accepted affine replay of `h` steps has stride divisible by `2^h`: each step halves an
even stride, and the factor three of an odd branch is coprime to two. -/
theorem run_stride_dvd (h a s b t : ℕ) (ok : run h a s = some (b,t)) : 2^h ∣ s := by
  induction h generalizing a s with
  | zero => simp
  | succ h ih =>
    simp only [run] at ok
    split at ok
    · rename_i hs
      have half : 2^h ∣ s/2 := by
        split at ok
        · exact ih _ _ ok
        · exact (Nat.Coprime.pow_left h (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
            (ih _ _ ok)
      obtain ⟨q, hq⟩ := half
      refine ⟨q, ?_⟩
      calc s = 2*(s/2) := by omega
        _ = 2*(2^h*q) := by rw [hq]
        _ = 2^(h+1)*q := by ring
    · contradiction

/-- A true signed head equation contains an accepted run of its donor argument. -/
theorem donor_run {z : Sign} {hs hd : ℕ} {s d : Form} (v : signedAgree z hs hd s d = true) :
    ∃ y, run hd d.1 d.2 = some y := by
  cases rs : run hs s.1 s.2 with
  | none => simp [signedAgree, rs] at v
  | some x =>
    cases rd : run hd d.1 d.2 with
    | none => simp [signedAgree, rs, rd] at v
    | some y => exact ⟨y, rfl⟩

/-- The accepted donor run on `d` itself, in either orientation. -/
theorem accepted_run (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (ok : check r m d hd crossed z = true) : ∃ y, run hd d.1 d.2 = some y := by
  unfold check at ok
  obtain ⟨-, heads⟩ := Bool.and_eq_true_iff.mp ok
  split at heads
  · exact donor_run (Bool.and_eq_true_iff.mp heads).2
  · exact donor_run (Bool.and_eq_true_iff.mp heads).1

/-- The three facts an accepted check gives about the donor stride. -/
theorem facts (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (ok : check r m d hd crossed z = true) :
    9 ∣ d.2 ∧ d.2 ≤ 2^65*990677827584*m ∧ 2^hd ∣ d.2 := by
  obtain ⟨⟨b, t⟩, ran⟩ := accepted_run r m d hd crossed z ok
  unfold check at ok
  obtain ⟨numbers, -⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨-, -, stride, -, slope⟩ := of_decide_eq_true numbers
  have shape : (sourceForm r m).2 = 990677827584*m := rfl
  rw [shape, ← Nat.mul_assoc] at slope
  exact ⟨Nat.dvd_of_mod_eq_zero stride, slope, run_stride_dvd hd d.1 d.2 b t ran⟩

/-- The donor constant is below the original price of the source constant. -/
theorem constant_lt (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (ok : check r m d hd crossed z = true) :
    d.1 < 2^65*(273737926450+990677827584*r) := by
  unfold check at ok
  obtain ⟨numbers, -⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨-, -, -, constant, -⟩ := of_decide_eq_true numbers
  exact constant

/-- Nine times the power of two of the donor clock divides the donor stride. -/
theorem product_dvd (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (ok : check r m d hd crossed z = true) : 9*2^hd ∣ d.2 := by
  obtain ⟨nine, -, two⟩ := facts r m d hd crossed z ok
  exact (Nat.Coprime.pow_right hd (by decide : Nat.Coprime 9 2)).mul_dvd_of_dvd_of_dvd nine two

/-- The inequality behind every clock bound. -/
theorem product_le (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (pos : 0 < d.2) (ok : check r m d hd crossed z = true) :
    9*2^hd ≤ 2^65*990677827584*m :=
  (Nat.le_of_dvd pos (product_dvd r m d hd crossed z ok)).trans (facts r m d hd crossed z ok).2.1

/-- Pure arithmetic: the product inequality bounds the clock. -/
theorem clock_le_of {hd m M B : ℕ} (product : 9*2^hd ≤ 2^65*990677827584*m) (small : m ≤ M)
    (number : 2^65*990677827584*M < 9*2^(B+1)) : hd ≤ B := by
  by_contra big
  have powers : 2^(B+1) ≤ 2^hd := Nat.pow_le_pow_right (by decide) (by omega)
  have chain := (Nat.mul_le_mul_left 9 powers).trans
    (product.trans (Nat.mul_le_mul_left (2^65*990677827584) small))
  exact absurd (number.trans_le chain) (lt_irrefl _)

/-- Any class modulo a divisor of `3^15`, indeed any `m ≤ 14348907`: donor clock at most 125. -/
theorem clock_le_125 (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (pos : 0 < d.2) (small : m ≤ 14348907) (ok : check r m d hd crossed z = true) : hd ≤ 125 :=
  clock_le_of (product_le r m d hd crossed z pos ok) small (by norm_num)

/-- For `m ≤ 19683`: donor clock at most 115. -/
theorem clock_le_115 (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (pos : 0 < d.2) (small : m ≤ 19683) (ok : check r m d hd crossed z = true) : hd ≤ 115 :=
  clock_le_of (product_le r m d hd crossed z pos ok) small (by norm_num)

/-- For `m = 1`: donor clock at most 101. -/
theorem clock_le_101 (r : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (pos : 0 < d.2) (ok : check r 1 d hd crossed z = true) : hd ≤ 101 :=
  clock_le_of (product_le r 1 d hd crossed z pos ok) le_rfl (by norm_num)

/-- A positive-stride accepted chart forces `1 ≤ m`. -/
theorem modulus_pos (r m : ℕ) (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign)
    (pos : 0 < d.2) (ok : check r m d hd crossed z = true) : 1 ≤ m := by
  have price := (facts r m d hd crossed z ok).2.1
  rcases Nat.eq_zero_or_pos m with rfl | positive
  · omega
  · exact positive

/-- The bounded existential, for any clock bound `B` valid up to `M`. The predicate `S` on the
donor, for instance its original stock, is carried unchanged. -/
theorem bounded_iff_of (M B : ℕ) (number : 2^65*990677827584*M < 9*2^(B+1))
    (r m : ℕ) (small : m ≤ M) (S : Form → Prop) :
    (∃ (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign),
      0 < d.2 ∧ S d ∧ check r m d hd crossed z = true) ↔
    (∃ (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign),
      hd ≤ B ∧ d.1 < 2^65*(273737926450+990677827584*r) ∧ d.2 ≤ 2^65*990677827584*m ∧
      9*2^hd ∣ d.2 ∧ 0 < d.2 ∧ S d ∧ check r m d hd crossed z = true) := by
  constructor
  · rintro ⟨d, hd, crossed, z, pos, stock, ok⟩
    exact ⟨d, hd, crossed, z,
      clock_le_of (product_le r m d hd crossed z pos ok) small number,
      constant_lt r m d hd crossed z ok, (facts r m d hd crossed z ok).2.1,
      product_dvd r m d hd crossed z ok, pos, stock, ok⟩
  · rintro ⟨d, hd, crossed, z, -, -, -, -, pos, stock, ok⟩
    exact ⟨d, hd, crossed, z, pos, stock, ok⟩

/-- The bounded existential for `m ≤ 14348907`, clock at most 125. -/
theorem bounded_iff (r m : ℕ) (small : m ≤ 14348907) (S : Form → Prop) :
    (∃ (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign),
      0 < d.2 ∧ S d ∧ check r m d hd crossed z = true) ↔
    (∃ (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign),
      hd ≤ 125 ∧ d.1 < 2^65*(273737926450+990677827584*r) ∧ d.2 ≤ 2^65*990677827584*m ∧
      9*2^hd ∣ d.2 ∧ 0 < d.2 ∧ S d ∧ check r m d hd crossed z = true) :=
  bounded_iff_of 14348907 125 (by norm_num) r m small S

/-- The bounded existential for `m ≤ 19683`, clock at most 115. -/
theorem bounded_iff_19683 (r m : ℕ) (small : m ≤ 19683) (S : Form → Prop) :
    (∃ (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign),
      0 < d.2 ∧ S d ∧ check r m d hd crossed z = true) ↔
    (∃ (d : Form) (hd : ℕ) (crossed : Bool) (z : Sign),
      hd ≤ 115 ∧ d.1 < 2^65*(273737926450+990677827584*r) ∧ d.2 ≤ 2^65*990677827584*m ∧
      9*2^hd ∣ d.2 ∧ 0 < d.2 ∧ S d ∧ check r m d hd crossed z = true) :=
  bounded_iff_of 19683 115 (by norm_num) r m small S

/-- The number control of the task. -/
theorem number_control : 9*2^126 > 2^65*990677827584*14348907 := by norm_num

#print axioms run_stride_dvd
#print axioms donor_run
#print axioms accepted_run
#print axioms facts
#print axioms constant_lt
#print axioms product_dvd
#print axioms product_le
#print axioms clock_le_of
#print axioms clock_le_125
#print axioms clock_le_115
#print axioms clock_le_101
#print axioms modulus_pos
#print axioms bounded_iff_of
#print axioms bounded_iff
#print axioms bounded_iff_19683
#print axioms number_control
end CollatzConjecture.Row314SignedFloorHorizon
