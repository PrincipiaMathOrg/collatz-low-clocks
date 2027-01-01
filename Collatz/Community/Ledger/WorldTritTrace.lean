import Collatz.Community.Ledger.IntegerTritTrace

/-!
# The trit tables of the world 3x+d: first rung of the trace chain

Fix `d` with `gcd(d,6) = 1`. A positive integer `y` of the world `3x+d` is the 3-adic
point `y/d` of the world `3x+1`, so its trit table at depth `n` is the Syracuse table `h n`
read at the residue `y · d⁻¹ mod 3ⁿ`:

  `wh d n y = h n (y * dinv d n)`,  `dinv d n = (d mod 3ⁿ)⁻¹`.

For `d = 1` this is `h` itself (`wh_one`). We prove:

* `wh_of_mul`, `wh_sum`, `wh_three`, `wh_osc`: the table is a relabelling of `h` by a unit,
  so its period sums and its L¹ oscillation (Tao, `h_osc`) are those of `h`, same constant.
* `wh_exact`: the exact one-step identity of the world `3x+d`,
  `wh (k+1) z = ½ wh (k+1) (2z) + [2z ≡ d mod 3] · (3/2) wh k ((2z-d)/3)`, valid when
  `d ≤ 2z`. (For `2z < d` the odd parent `(2z-d)/3` is negative: this is the finite set
  where the world-`d` recursion on ℕ has a defect.)
* `abs_Dw_le`, `Ew_summable`, `Dw_summable`: the signed defect `Dw` of the integer weight
  `Hw z = wh (kk z) z / z` is bounded by `Ew`, and `Ew` is summable. This is the world-`d`
  version of `TaoDensity.E_summable` / `InvariantDensity.abs_D_le` / `FourthLevelFlux.supply_summable`.
  The rounding term picks up the factor `d` (it is `d·u/(x(3x+d))` in place of `u/(x(3x+1))`),
  and the shell estimate holds from the first shell with `d ≤ 3^L`; below that there are finitely
  many terms.

No step uses that `y/d` is a 3-adic integer of the special form `y/1`.
-/

namespace CollatzConjecture.WorldTritTrace
open Finset TaoDensity

/-! ## Relabelling by a unit of `ZMod (3ⁿ)` -/

lemma sum_mul_perm {n e : ℕ} (hu : IsUnit (e : ZMod (3 ^ n))) (g : ℕ → ℝ)
    (hg : ∀ a, g (a % 3 ^ n) = g a) :
    ∑ a ∈ range (3 ^ n), g (a * e) = ∑ a ∈ range (3 ^ n), g a := by
  set G : ZMod (3 ^ n) → ℝ := fun u => g u.val with hG
  have k : ∀ a : ℕ, g a = G a := fun a => by simp only [G, ZMod.val_natCast, hg]
  have bij : Function.Bijective fun u : ZMod (3 ^ n) => u * e :=
    Finite.injective_iff_bijective.mp fun a b hab => hu.mul_right_cancel hab
  have h1 := sum_range_zmod n fun u => G (u * e)
  have h2 := sum_range_zmod n G
  have h3 := bij.sum_comp G
  calc ∑ a ∈ range (3 ^ n), g (a * e) = ∑ a ∈ range (3 ^ n), G ((a : ZMod (3 ^ n)) * e) :=
        sum_congr rfl fun a _ => by rw [k]; push_cast; rfl
    _ = ∑ a ∈ range (3 ^ n), g a := by
        rw [h1, h3, ← h2]; exact sum_congr rfl fun a _ => (k a).symm

/-! ## The table of the world `3x+d` -/

/-- The inverse of `d` modulo `3ⁿ`, as a natural number. -/
noncomputable def dinv (d n : ℕ) : ℕ := ((d : ZMod (3 ^ n))⁻¹).val

/-- The trit table of the world `3x+d` at depth `n`: `h n` at the 3-adic point `a/d`. -/
noncomputable def wh (d n a : ℕ) : ℝ := h n (a * dinv d n)

variable {d : ℕ}

lemma cop3 (hd : Nat.Coprime d 6) : Nat.Coprime d 3 :=
  Nat.Coprime.coprime_dvd_right (by norm_num) hd

lemma odd_d (hd : Nat.Coprime d 6) : Odd d := by
  have := Nat.Coprime.coprime_dvd_right (show 2 ∣ 6 by norm_num) hd
  exact Nat.odd_iff.mpr (by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exact absurd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dvd_rfl)
        (by rw [this]; norm_num)
    · exact h)

lemma dinv_cast (hd : Nat.Coprime d 3) (n : ℕ) :
    (d : ZMod (3 ^ n)) * (dinv d n : ZMod (3 ^ n)) = 1 := by
  rw [dinv, ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one d (Nat.Coprime.pow_right n hd)

lemma dinv_spec (hd : Nat.Coprime d 3) (n : ℕ) : d * dinv d n ≡ 1 [MOD 3 ^ n] := by
  rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact dinv_cast hd n

lemma dinv_unit (hd : Nat.Coprime d 3) (n : ℕ) : IsUnit (dinv d n : ZMod (3 ^ n)) :=
  isUnit_iff_exists_inv.mpr ⟨d, by rw [mul_comm]; exact dinv_cast hd n⟩

/-- The table is `h` at any `b` with `d·b ≡ a`. -/
lemma wh_of_mul (hd : Nat.Coprime d 3) {n a b : ℕ} (e : d * b ≡ a [MOD 3 ^ n]) :
    wh d n a = h n b := by
  unfold wh; apply h_congr
  have t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  have s := dinv_cast hd n
  push_cast at t ⊢
  linear_combination (-(dinv d n : ZMod (3 ^ n))) * t + (b : ZMod (3 ^ n)) * s

lemma wh_one (n a : ℕ) : wh 1 n a = h n a :=
  wh_of_mul (Nat.coprime_one_left 3) (by rw [one_mul])

lemma wh_nonneg (n a : ℕ) : 0 ≤ wh d n a := h_nonneg _ _

lemma wh_congr {n a b : ℕ} (e : (a : ZMod (3 ^ n)) = b) : wh d n a = wh d n b := by
  unfold wh; apply h_congr; push_cast; rw [e]

lemma h_mod (n a : ℕ) : h n (a % 3 ^ n) = h n a :=
  h_congr (by rw [ZMod.natCast_mod])

lemma wh_sum (hd : Nat.Coprime d 3) (n : ℕ) : ∑ a ∈ range (3 ^ n), wh d n a = 3 ^ n := by
  unfold wh
  rw [sum_mul_perm (dinv_unit hd n) (h n) (h_mod n), h_sum]

lemma wh_three (k a : ℕ) (ha : 3 ∣ a) : wh d (k + 1) a = 0 := by
  unfold wh; exact h_three _ _ (Dvd.dvd.mul_right ha _)

/-- Tao's L¹ oscillation bound for the world table, with the constant of `h_osc`. -/
theorem wh_osc (hd : Nat.Coprime d 3) : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∑ a ∈ range (3 ^ n), |wh d n a - wh d m a| ≤ 3 ^ n * (C / (m : ℝ) ^ 6) := by
  obtain ⟨C, hC, osc⟩ := h_osc
  refine ⟨C, hC, fun m n hm hmn => ?_⟩
  have e : ∀ a, wh d m a = h m (a * dinv d n) := fun a => by
    apply wh_of_mul hd
    have := ((dinv_spec hd n).mul_left a).of_dvd (pow_dvd_pow 3 hmn)
    rw [mul_one] at this
    calc d * (a * dinv d n) = a * (d * dinv d n) := by ring
      _ ≡ a [MOD 3 ^ m] := this
  simp_rw [e]
  unfold wh
  rw [sum_mul_perm (dinv_unit hd n) (fun a => |h n a - h m a|) (fun a => by
    rw [h_mod, ← h_mod m a, ← h_mod m (a % 3 ^ n), Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hmn)])]
  exact osc m n hm hmn

/-! ## The exact one-step identity of the world `3x+d` -/

lemma resid_iff (hd : Nat.Coprime d 3) {z b : ℕ} (m3 : d * b % 3 = z % 3) :
    b % 3 = 2 ↔ 2 * z % 3 = d % 3 := by
  have d3 : d % 3 = 1 ∨ d % 3 = 2 := by
    have : ¬ 3 ∣ d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hd.symm
    omega
  rw [Nat.mul_mod] at m3
  obtain ⟨r, hr⟩ : ∃ r, b % 3 = r := ⟨_, rfl⟩
  have : r < 3 := hr ▸ Nat.mod_lt _ (by norm_num)
  rw [hr] at m3 ⊢
  rcases d3 with d3 | d3 <;> rw [d3] at m3 ⊢ <;> interval_cases r <;> omega

/-- **World `3x+d` one-step identity**, exact, for every `z` with `d ≤ 2z`. -/
theorem wh_exact (hd : Nat.Coprime d 3) (k z : ℕ) (hz : d ≤ 2 * z) :
    wh d (k + 1) z = 1 / 2 * wh d (k + 1) (2 * z) +
      if 2 * z % 3 = d % 3 then 3 / 2 * wh d k ((2 * z - d) / 3) else 0 := by
  set b := z * dinv d (k + 1)
  have eb : d * b ≡ z [MOD 3 ^ (k + 1)] := by
    have := (dinv_spec hd (k + 1)).mul_left z
    rw [mul_one] at this
    calc d * b = z * (d * dinv d (k + 1)) := by ring
      _ ≡ z [MOD 3 ^ (k + 1)] := this
  have e2 : d * (2 * b) ≡ 2 * z [MOD 3 ^ (k + 1)] := by
    rw [show d * (2 * b) = 2 * (d * b) by ring]; exact eb.mul_left 2
  rw [wh_of_mul hd eb, wh_of_mul hd e2, Ceiling.IntegerTritTrace.trit_step k b]
  have m3 : d * b % 3 = z % 3 := eb.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero k))
  have ri := resid_iff hd m3
  by_cases c : b % 3 = 2
  · rw [ite_eq_left c, ite_eq_left (ri.mp c)]
    congr 2
    symm
    apply wh_of_mul hd
    unfold Ceiling.IntegerTritTrace.inputAt
    set q := (2 * b - 1) / 3
    set x := (2 * z - d) / 3
    have q3 : 3 * q + 1 = 2 * b := by omega
    have x3 : 3 * x + d = 2 * z := by have := ri.mp c; omega
    apply Nat.ModEq.mul_left_cancel' (c := 3) (by norm_num)
    rw [← pow_succ']
    apply Nat.ModEq.add_right_cancel' d
    rw [show 3 * (d * q) + d = d * (2 * b) by rw [← q3]; ring, x3]
    exact e2
  · rw [ite_eq_right c, ite_eq_right (fun h => c (ri.mpr h))]


/-! ## The defect: where the odd parent is negative

For `2z < d` with `2z ≡ d (mod 3)` the odd parent `(2z-d)/3` of `z` is negative. The 3-adic
identity still holds, but the missing term is the table at the 3-adic point `-w/d`,
`w = (d-2z)/3 > 0`: the positive integer `w` of the world `3x-d`. In that world the odd-step
factor `3w/(3w-d)` exceeds `1`, so the contraction behind `IntegerTritTrace` is not available
there. This is the exact obstruction to a verbatim transfer of `positive_integer_trace`.
-/

/-- The table at the 3-adic point `-w/d`. -/
noncomputable def whNeg (d n w : ℕ) : ℝ := h n ((-(w : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹).val)

lemma whNeg_nonneg (n w : ℕ) : 0 ≤ whNeg d n w := h_nonneg _ _

lemma whNeg_of_mul (hd : Nat.Coprime d 3) {n w b : ℕ} (e : d * b + w ≡ 0 [MOD 3 ^ n]) :
    whNeg d n w = h n b := by
  unfold whNeg; apply h_congr; rw [ZMod.natCast_zmod_val]
  have t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at t
  have s := ZMod.coe_mul_inv_eq_one d (Nat.Coprime.pow_right n hd)
  linear_combination (-(d : ZMod (3 ^ n))⁻¹) * t + (b : ZMod (3 ^ n)) * s

/-- **The defect identity.** For `2z < d`, `2z ≡ d (mod 3)`, the world-`d` table at `z`
receives its odd input from the negative point `-(d-2z)/(3d)`. -/
theorem wh_defect (hd : Nat.Coprime d 3) (k z : ℕ) (hz : 2 * z < d) (c : 2 * z % 3 = d % 3) :
    wh d (k + 1) z = 1 / 2 * wh d (k + 1) (2 * z) + 3 / 2 * whNeg d k ((d - 2 * z) / 3) := by
  set b := z * dinv d (k + 1)
  have eb : d * b ≡ z [MOD 3 ^ (k + 1)] := by
    have := (dinv_spec hd (k + 1)).mul_left z
    rw [mul_one] at this
    calc d * b = z * (d * dinv d (k + 1)) := by ring
      _ ≡ z [MOD 3 ^ (k + 1)] := this
  have e2 : d * (2 * b) ≡ 2 * z [MOD 3 ^ (k + 1)] := by
    rw [show d * (2 * b) = 2 * (d * b) by ring]; exact eb.mul_left 2
  rw [wh_of_mul hd eb, wh_of_mul hd e2, Ceiling.IntegerTritTrace.trit_step k b]
  have m3 : d * b % 3 = z % 3 := eb.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero k))
  have cb : b % 3 = 2 := (resid_iff hd m3).mpr c
  rw [ite_eq_left cb]
  congr 2
  symm
  apply whNeg_of_mul hd
  unfold Ceiling.IntegerTritTrace.inputAt
  set q := (2 * b - 1) / 3
  set w := (d - 2 * z) / 3
  have q3 : 3 * q + 1 = 2 * b := by omega
  have w3 : 3 * w + 2 * z = d := by omega
  apply Nat.ModEq.mul_left_cancel' (c := 3) (by norm_num)
  rw [← pow_succ', mul_zero]
  apply Nat.ModEq.add_right_cancel' (2 * z)
  rw [show 3 * (d * q + w) + 2 * z = d * (2 * b) by rw [← q3, ← w3]; ring, zero_add]
  exact e2

/-! ## The signed defect of the world weights and its summable majorant -/

/-- The integer weight of the world `3x+d`. -/
noncomputable def Hw (d n : ℕ) : ℝ := wh d (kk n) n / n

lemma Hw_nonneg (n : ℕ) : 0 ≤ Hw d n := div_nonneg (wh_nonneg _ _) (Nat.cast_nonneg _)

/-- Signed defect: `Hw` minus its sum over the world-`d` preimages of `z` in ℕ. -/
noncomputable def Dw (d z : ℕ) : ℝ :=
  Hw d z - Hw d (2 * z) - if d ≤ 2 * z ∧ 2 * z % 3 = d % 3 then Hw d ((2 * z - d) / 3) else 0

noncomputable def e1w (d z : ℕ) : ℝ :=
  |wh d (kk (2 * z)) (2 * z) - wh d (kk z) (2 * z)| / (2 * z : ℕ)

noncomputable def e2w (d L x : ℕ) : ℝ :=
  |wh d (kk x) x - wh d L x| / x + (d : ℝ) / (x * (3 * x + d)) * wh d L x

noncomputable def Ew (d z : ℕ) : ℝ :=
  e1w d z + if d ≤ 2 * z ∧ 2 * z % 3 = d % 3 then e2w d (Nat.log 3 z) ((2 * z - d) / 3) else 0

lemma e1w_nonneg (z : ℕ) : 0 ≤ e1w d z := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

lemma e2w_nonneg (L x : ℕ) : 0 ≤ e2w d L x :=
  add_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (wh_nonneg _ _))

lemma Ew_nonneg (z : ℕ) : 0 ≤ Ew d z := by
  unfold Ew; split_ifs
  · exact add_nonneg (e1w_nonneg _) (e2w_nonneg _ _)
  · exact add_nonneg (e1w_nonneg _) le_rfl

/-- `|Dw z| ≤ Ew z` wherever the world-`d` recursion has no defect (`d ≤ 2z`). -/
theorem abs_Dw_le (hd : Nat.Coprime d 6) (z : ℕ) (hz : d ≤ 2 * z) : |Dw d z| ≤ Ew d z := by
  have h3 := cop3 hd
  have od := odd_d hd
  have z0 : 0 < z := by have := od.pos; omega
  have ex := wh_exact h3 (Nat.log 3 z) z hz
  change wh d (kk z) z = 1 / 2 * wh d (kk z) (2 * z) + _ at ex
  have hz' : (0 : ℝ) < z := by exact_mod_cast z0
  by_cases c : 2 * z % 3 = d % 3
  · set x := (2 * z - d) / 3 with hxdef
    have x3 : 3 * x + d = 2 * z := by omega
    have x0 : 0 < x := by
      rcases od with ⟨t, rfl⟩
      omega
    have hx0 : (0 : ℝ) < x := by exact_mod_cast x0
    have ez : (z : ℝ) = (3 * x + d) / 2 := by
      have : (3 : ℝ) * x + d = 2 * z := by exact_mod_cast x3
      linarith
    rw [ite_eq_left c] at ex
    unfold Dw Ew
    rw [ite_eq_left ⟨hz, c⟩, ite_eq_left ⟨hz, c⟩]
    unfold Hw e1w e2w
    rw [ex]
    push_cast
    have hu := wh_nonneg (d := d) (Nat.log 3 z) x
    have dpos : (0 : ℝ) < d := by exact_mod_cast od.pos
    generalize wh d (kk (2 * z)) (2 * z) = p at *
    generalize wh d (kk z) (2 * z) = q at *
    generalize wh d (kk x) x = s at *
    generalize wh d (Nat.log 3 z) x = u at *
    rw [ez]
    have : (1 / 2 * q + 3 / 2 * u) / ((3 * x + d) / 2) - p / (2 * ((3 * x + d) / 2)) - s / x =
        -((p - q) / (2 * ((3 * x + d) / 2))) + -((s - u) / x) + -((d : ℝ) / (x * (3 * x + d)) * u) := by
      field_simp; ring
    rw [this]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_neg, abs_neg, abs_div, abs_div,
      abs_of_nonneg (show 0 ≤ (d : ℝ) / (x * (3 * x + d)) * u by positivity), abs_of_pos hx0,
      abs_of_pos (show (0 : ℝ) < 2 * ((3 * x + d) / 2) by positivity)]
    simp only [← hxdef]; ring
  · rw [ite_eq_right c, add_zero] at ex
    unfold Dw Ew
    rw [ite_eq_right (fun h => c h.2), ite_eq_right (fun h => c h.2), sub_zero, add_zero]
    unfold Hw e1w
    rw [ex]
    push_cast
    have : 1 / 2 * wh d (kk z) (2 * z) / z - wh d (kk (2 * z)) (2 * z) / (2 * z) =
        -((wh d (kk (2 * z)) (2 * z) - wh d (kk z) (2 * z)) / (2 * z)) := by field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 * z by positivity)]

/-- Shell bound for `Ew` on every shell `[3^L, 3^(L+1))` with `1 ≤ L` and `d ≤ 3^L`. -/
lemma Ew_shell (hd : Nat.Coprime d 6) {C : ℝ} (hC : 0 < C)
    (osc : ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      ∑ a ∈ range (3 ^ n), |wh d n a - wh d m a| ≤ 3 ^ n * (C / (m : ℝ) ^ 6))
    (L : ℕ) (hL : 1 ≤ L) (hdL : d ≤ 3 ^ L) :
    ∑ z ∈ Ico (3 ^ L) (3 ^ (L + 1)), Ew d z ≤
      (5 * C + 9 * C) * (1 / (L : ℝ) ^ 6) + 9 * d * (1 + C) * (1 / 3 : ℝ) ^ L := by
  have h3 := cop3 hd
  have p0 : (0 : ℝ) < 3 ^ L := by positivity
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold Ew
  rw [sum_add_distrib]
  have A : ∑ z ∈ Ico (3 ^ L) (3 ^ (L + 1)), e1w d z ≤ 5 * C * (1 / (L : ℝ) ^ 6) := by
    have : ∀ z ∈ Ico (3 ^ L) (3 ^ (L + 1)), e1w d z ≤
        1 / (2 * 3 ^ L) * |wh d (L + 2) (2 * z) - wh d (L + 1) (2 * z)| := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_Ico.mp hz
      have k1 : kk z = L + 1 := by unfold kk; rw [shell_kk z1 z2]
      have z1' : (3 : ℝ) ^ L ≤ z := by exact_mod_cast z1
      have k2 : kk (2 * z) = L + 1 ∨ kk (2 * z) = L + 2 := by
        unfold kk
        rcases lt_or_ge (2 * z) (3 ^ (L + 1)) with c | c
        · left; rw [shell_kk (by omega) c]
        · right; rw [shell_kk c (by rw [pow_succ]; omega)]
      unfold e1w
      rw [k1]
      rcases k2 with k2 | k2 <;> rw [k2]
      · rw [sub_self, abs_zero, zero_div]; positivity
      · rw [div_eq_inv_mul, ← one_div]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        push_cast
        gcongr
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    have s : ∑ z ∈ Ico (3 ^ L) (3 ^ (L + 1)), |wh d (L + 2) (2 * z) - wh d (L + 1) (2 * z)| ≤
        3 ^ (L + 2) * (C / ((L + 1 : ℕ) : ℝ) ^ 6) := by
      refine le_trans ?_ (osc (L + 1) (L + 2) (by omega) (by omega))
      rw [← sum_image (g := fun z => 2 * z) (f := fun a => |wh d (L + 2) a - wh d (L + 1) a|)
        (fun a _ b _ h => by simpa using h)]
      refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => abs_nonneg _
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      have := (mem_Ico.mp hz).2
      rw [mem_range, pow_succ]; omega
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
    have m : C / ((L + 1 : ℕ) : ℝ) ^ 6 ≤ C * (1 / (L : ℝ) ^ 6) := by
      rw [mul_one_div]; push_cast; gcongr; linarith
    have e : 1 / (2 * 3 ^ L) * (3 ^ (L + 2) * (C / ((L + 1 : ℕ) : ℝ) ^ 6)) =
        9 / 2 * (C / ((L + 1 : ℕ) : ℝ) ^ 6) := by rw [pow_add]; field_simp; norm_num
    rw [e]
    have : 0 ≤ C * (1 / (L : ℝ) ^ 6) := by positivity
    linarith
  have B : ∑ z ∈ Ico (3 ^ L) (3 ^ (L + 1)), (if d ≤ 2 * z ∧ 2 * z % 3 = d % 3 then
      e2w d (Nat.log 3 z) ((2 * z - d) / 3) else 0) ≤
      9 * C * (1 / (L : ℝ) ^ 6) + 9 * d * (1 + C) * (1 / 3 : ℝ) ^ L := by
    rw [← sum_filter]
    set Z := (Ico (3 ^ L) (3 ^ (L + 1))).filter fun z => d ≤ 2 * z ∧ 2 * z % 3 = d % 3
    have b : ∀ z ∈ Z, e2w d (Nat.log 3 z) ((2 * z - d) / 3) ≤
        (fun x => 3 / 3 ^ L * |wh d (L + 1) x - wh d L x| +
          3 * d / 9 ^ L * (wh d (L + 1) x + |wh d (L + 1) x - wh d L x|)) ((2 * z - d) / 3) := by
      intro z hz
      obtain ⟨hz, e⟩ := mem_filter.mp hz
      obtain ⟨z1, z2⟩ := mem_Ico.mp hz
      rw [shell_kk z1 z2]
      have x3 : 3 * ((2 * z - d) / 3) + d = 2 * z := by omega
      generalize (2 * z - d) / 3 = x at *
      obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
      have x1 : 3 ^ M ≤ x := by rw [pow_succ] at z1 hdL; omega
      have x2 : x < 3 ^ (M + 1 + 1) := by omega
      have x1' : (3 : ℝ) ^ (M + 1) / 3 ≤ x := by
        rw [pow_succ, mul_div_assoc, div_self (by norm_num), mul_one]; exact_mod_cast x1
      have k : kk x = M + 1 ∨ kk x = M + 1 + 1 := by
        unfold kk
        rcases lt_or_ge x (3 ^ (M + 1)) with c | c
        · left; rw [shell_kk x1 c]
        · right; rw [shell_kk c x2]
      have hx : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x1'
      unfold e2w
      refine add_le_add ?_ ?_
      · rcases k with k | k <;> rw [k]
        · rw [sub_self, abs_zero, zero_div]; positivity
        · rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [inv_le_comm₀ hx (by positivity), inv_div]; exact x1'
      · refine mul_le_mul ?_ ?_ (wh_nonneg _ _) (by positivity)
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have d0 : (0 : ℝ) ≤ d := by positivity
          have : ((3 : ℝ) ^ (M + 1) / 3) * (3 * (3 ^ (M + 1) / 3)) ≤ x * (3 * x + d) :=
            mul_le_mul x1' (by linarith) (by positivity) hx.le
          have e9 : (9 : ℝ) ^ (M + 1) = 3 * (((3 : ℝ) ^ (M + 1) / 3) * (3 * (3 ^ (M + 1) / 3))) := by
            rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]; ring
          rw [e9]
          have : (0 : ℝ) ≤ d := by positivity
          nlinarith
        · linarith [neg_abs_le (wh d (M + 1 + 1) x - wh d (M + 1) x)]
    refine (sum_le_sum b).trans ?_
    rw [← sum_image (s := Z) (g := fun z => (2 * z - d) / 3)
      (f := fun x => 3 / 3 ^ L * |wh d (L + 1) x - wh d L x| +
        3 * d / 9 ^ L * (wh d (L + 1) x + |wh d (L + 1) x - wh d L x|)) (fun a ha b hb e => by
          have h1 := (mem_filter.mp ha).2
          have h2 := (mem_filter.mp hb).2
          simp only at e; omega)]
    have o := osc L (L + 1) hL (by omega)
    refine (sum_le_sum_of_subset_of_nonneg (t := range (3 ^ (L + 1)))
      (fun x hx => ?_) fun x _ _ => ?_).trans ?_
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      obtain ⟨hz, e⟩ := mem_filter.mp hz
      have := (mem_Ico.mp hz).2
      rw [mem_range]; omega
    · have := wh_nonneg (d := d) (L + 1) x; positivity
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, wh_sum h3]
      have q6 : C / (L : ℝ) ^ 6 ≤ C := div_le_self hC.le (one_le_pow₀ (by exact_mod_cast hL))
      have o2 : (3 : ℝ) ^ (L + 1) + ∑ x ∈ range (3 ^ (L + 1)), |wh d (L + 1) x - wh d L x| ≤
          3 ^ (L + 1) * (1 + C) := by
        have := mul_le_mul_of_nonneg_left q6 (show (0 : ℝ) ≤ 3 ^ (L + 1) by positivity)
        linarith
      refine (add_le_add (mul_le_mul_of_nonneg_left o (by positivity))
        (mul_le_mul_of_nonneg_left o2 (by positivity))).trans (le_of_eq ?_)
      rw [show (9 : ℝ) ^ L = 3 ^ L * 3 ^ L by rw [← mul_pow]; norm_num, one_div_pow, pow_succ]
      field_simp
      ring
  refine (add_le_add A B).trans (le_of_eq (by ring))

/-- **World `3x+d` version of `E_summable`.** -/
theorem Ew_summable (hd : Nat.Coprime d 6) : Summable (Ew d) := by
  obtain ⟨C, hC, osc⟩ := wh_osc (cop3 hd)
  set L0 := d + 1
  set f : ℕ → ℝ := fun z => if 3 ^ L0 ≤ z then Ew d z else 0
  have s6 : Summable fun L : ℕ => 1 / (L : ℝ) ^ 6 := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have s3 : Summable fun L : ℕ => (1 / 3 : ℝ) ^ L :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have sf : Summable f := by
    refine shell_summable (b := 3) (by norm_num) f
      (fun z => by simp only [f]; split_ifs; exacts [Ew_nonneg _, le_rfl])
      (fun L => (5 * C + 9 * C) * (1 / (L : ℝ) ^ 6) + 9 * d * (1 + C) * (1 / 3 : ℝ) ^ L)
      ((s6.mul_left _).add (s3.mul_left _)) fun L hL => ?_
    have c0 : 0 ≤ (5 * C + 9 * C) * (1 / (L : ℝ) ^ 6) + 9 * d * (1 + C) * (1 / 3 : ℝ) ^ L := by
      positivity
    by_cases hL0 : L0 ≤ L
    · have hdL : d ≤ 3 ^ L := by
        have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := L0)
        have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hL0
        omega
      refine le_trans (sum_le_sum fun z hz => ?_) (Ew_shell hd hC osc L hL hdL)
      simp only [f]; split_ifs; exacts [le_rfl, Ew_nonneg _]
    · refine le_trans (le_of_eq (sum_eq_zero fun z hz => ?_)) c0
      have := (mem_Ico.mp hz).2
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show L + 1 ≤ L0 by omega)
      simp only [f]; rw [ite_eq_right (by omega)]
  have sg : Summable fun z => Ew d z - f z :=
    summable_of_ne_finset_zero (s := range (3 ^ L0)) fun z hz => by
      have := mem_range.not.mp hz
      simp only [f]; rw [ite_eq_left (by omega), sub_self]
  simpa using sf.add sg

/-- The signed defect of the world weights is summable (finitely many defect points `2z < d`). -/
theorem Dw_summable (hd : Nat.Coprime d 6) : Summable (Dw d) := by
  refine Summable.of_norm_bounded_eventually (Ew_summable hd) ?_
  refine (Filter.eventually_cofinite.mpr ((Set.finite_lt_nat d).subset fun z hz => ?_))
  by_contra h
  exact hz (by rw [Real.norm_eq_abs]; exact abs_Dw_le hd z (by simp at h; omega))

end CollatzConjecture.WorldTritTrace
