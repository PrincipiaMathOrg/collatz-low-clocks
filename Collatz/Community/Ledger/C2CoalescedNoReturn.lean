import Collatz.Community.Ledger.C2ArmCoalescence

/-!
# No return below `2B` and one clock per start on the coalesced `C₂` cylinder (`r901`)

Formalizes note `n-31bab0aa31` (@mali, part `lean-0a17b36d0d9b`) on top of
`Collatz.Community.Ledger.C2ArmCoalescence` (namespace `CollatzConjecture.C2ArmCoalescence`).

Proved here (sorry-free, standard axioms):
* `return_floor`: for any verified coalesced cylinder `(r, J)` inside `B ≡ 1370 (mod 4096)`
  and live row-0 source `4B - 1`, every iterate `shortcutStep^[d] B` with
  `J ≤ d` and `d + 2 ≤ Nat.size (4 * B - 1)` satisfies `4 * B - 1 ≤ shortcutStep^[d] B`.
* `no_return_901`: for every `B ≡ r901 (mod 2^901)` with live source `4B - 1` and
  `1 ≤ d`, `d + 2 ≤ Nat.size (4 * B - 1)`, either `shortcutStep^[d] B % 4096 ≠ 1370`
  (covering `1 ≤ d ≤ 20` via `r901 % 2^32 = 298710362`) or `2 * B ≤ shortcutStep^[d] B`
  (covering `21 ≤ d ≤ 900` via the kernel-checked odd-count floor `2^(d+1) ≤ 3^(oc d r901)`,
  and `d ≥ 901` via `return_floor`).
* `one_clock_per_start_901`: no positive start `y` can reach a live `B = T^[j] y ≡ r901 (mod 2^901)`
  with `196609 * y ≤ B` and also hit a second `B' = T^[j'] y ≡ 1370 (mod 4096)` at `j' > j`
  inside the paying window `B' < 2 * 196609 * y` and clock bound `j' ≤ B'.log2 + 1`.
-/

namespace CollatzConjecture.C2CoalescedNoReturn

open Function C2LowerArm C2ArmCoalescence
open TriplingOneFamilySparseRequests (drops)

private theorem shortcutStep_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  unfold shortcutStep
  split_ifs with h
  · have h0 : x % 2 = 0 := Nat.even_iff.mp h
    omega
  · omega

private theorem shortcutStep_iter_pos (k : ℕ) {x : ℕ} (hx : 0 < x) :
    0 < shortcutStep^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact shortcutStep_pos ih

private theorem two_mul_shortcutStep_ge (x : ℕ) :
    (if x % 2 = 1 then 3 else 1) * x ≤ 2 * shortcutStep x := by
  unfold shortcutStep
  by_cases h : Even x
  · have h0 : x % 2 = 0 := Nat.even_iff.mp h
    rw [ite_eq_left h, ite_eq_right (by omega : x % 2 ≠ 1)]
    omega
  · have h1 : x % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    rw [ite_eq_right h, ite_eq_left h1]
    omega

/-- Elementary affine lower bound: `3 ^ oc d x * x ≤ 2 ^ d * shortcutStep^[d] x`. -/
theorem two_pow_mul_iter_ge (d x : ℕ) :
    3 ^ oc d x * x ≤ 2 ^ d * shortcutStep^[d] x := by
  induction d generalizing x with
  | zero => simp [oc]
  | succ d ih =>
    rw [oc, pow_succ', Function.iterate_succ_apply]
    have hstep := two_mul_shortcutStep_ge x
    have hrec := ih (shortcutStep x)
    split_ifs with h
    · rw [ite_eq_left h] at hstep
      rw [Nat.add_comm 1, pow_succ']
      calc 3 * 3 ^ oc d (shortcutStep x) * x
          = 3 ^ oc d (shortcutStep x) * (3 * x) := by ring
        _ ≤ 3 ^ oc d (shortcutStep x) * (2 * shortcutStep x) :=
            Nat.mul_le_mul_left _ hstep
        _ = 2 * (3 ^ oc d (shortcutStep x) * shortcutStep x) := by ring
        _ ≤ 2 * (2 ^ d * shortcutStep^[d] (shortcutStep x)) :=
            Nat.mul_le_mul_left 2 hrec
        _ = 2 * 2 ^ d * shortcutStep^[d] (shortcutStep x) := by ring
    · rw [ite_eq_right h] at hstep
      rw [Nat.zero_add]
      calc 3 ^ oc d (shortcutStep x) * x
          = 3 ^ oc d (shortcutStep x) * (1 * x) := by ring
        _ ≤ 3 ^ oc d (shortcutStep x) * (2 * shortcutStep x) :=
            Nat.mul_le_mul_left _ hstep
        _ = 2 * (3 ^ oc d (shortcutStep x) * shortcutStep x) := by ring
        _ ≤ 2 * (2 ^ d * shortcutStep^[d] (shortcutStep x)) :=
            Nat.mul_le_mul_left 2 hrec
        _ = 2 * 2 ^ d * shortcutStep^[d] (shortcutStep x) := by ring

/-- **(1) Post-coalescence return floor:** on any verified coalesced cylinder `(r, J)`
inside `B ≡ 1370 (mod 4096)` with live row-0 source `4B - 1`, every iterate at `d ≥ J`
with `d + 2 ≤ Nat.size (4B - 1)` stays at least `4B - 1`. -/
theorem return_floor {r J : ℕ} (hr : 1 ≤ r)
    (ht : checkTrace r J r (9 * r - 1) 0 0 1 1 1 = true)
    (B : ℕ) (hB : B % 2 ^ J = r) (hmod : B % 4096 = 1370)
    (hlive : drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false)
    (d : ℕ) (hJ : J ≤ d) (hd : d + 2 ≤ Nat.size (4 * B - 1)) :
    4 * B - 1 ≤ shortcutStep^[d] B := by
  have hB1 : 1 ≤ B := by omega
  obtain ⟨hcoal, _, _⟩ := coalesce_of_trace hr ht B hB
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hJ
  have hstep : shortcutStep^[J + s] B = shortcutStep^[J + s + 2] (4 * B - 1) := by
    calc shortcutStep^[J + s] B
        = shortcutStep^[s] (shortcutStep^[J] B) := by
            rw [Nat.add_comm J s, Function.iterate_add_apply]
      _ = shortcutStep^[s] (shortcutStep^[J] (9 * B - 1)) := by rw [hcoal]
      _ = shortcutStep^[J + s] (9 * B - 1) := by
            rw [← Function.iterate_add_apply, Nat.add_comm s J]
      _ = shortcutStep^[J + s] (shortcutStep^[2] (4 * B - 1)) := by
            rw [two_steps_source B hB1]
      _ = shortcutStep^[J + s + 2] (4 * B - 1) := by
            rw [← Function.iterate_add_apply]
  rw [hstep]
  have hpos : 0 < shortcutStep^[J + s + 2] (4 * B - 1) :=
    shortcutStep_iter_pos (J + s + 2) (by omega)
  exact drops_false_ge (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) hlive (J + s + 2) hd hpos

/-- Single-pass linear checker for `2^(d+1) ≤ 3^(oc d x)` on `21 ≤ d ≤ 900`. -/
def checkFloor : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n + 1, d, x, pow2, pow3 =>
      let ok := if 21 ≤ d then decide (2 * pow2 ≤ pow3) else true
      let x' := shortcutStep x
      let pow3' := if x % 2 = 1 then 3 * pow3 else pow3
      ok && checkFloor n (d + 1) x' (2 * pow2) pow3'

private theorem checkFloor_sound :
    ∀ n d x a pow2 pow3,
      checkFloor n d x pow2 pow3 = true →
      pow2 = 2 ^ d →
      pow3 = 3 ^ a →
      ∀ k < n, 21 ≤ d + k → 2 * 2 ^ (d + k) ≤ 3 ^ (a + oc k x)
  | 0, _, _, _, _, _, _, _, _, k, hk, _ => by omega
  | n + 1, d, x, a, pow2, pow3, h, hp2, hp3, k, hk, h21 => by
    simp only [checkFloor, Bool.and_eq_true] at h
    rcases h with ⟨hok, hrec⟩
    have hp2' : 2 * pow2 = 2 ^ (d + 1) := by rw [hp2, pow_succ]; ring
    have hp3' : (if x % 2 = 1 then 3 * pow3 else pow3) =
        3 ^ (if x % 2 = 1 then a + 1 else a) := by
      split_ifs <;> simp [hp3, pow_succ, Nat.mul_comm]
    cases k with
    | zero =>
      simp only [Nat.add_zero] at h21 ⊢
      rw [ite_eq_left h21, decide_eq_true_eq] at hok
      simpa [oc, hp2, hp3] using hok
    | succ k =>
      have hih := checkFloor_sound n (d + 1) (shortcutStep x)
        (if x % 2 = 1 then a + 1 else a) (2 * pow2)
        (if x % 2 = 1 then 3 * pow3 else pow3) hrec hp2' hp3' k (by omega) (by omega)
      have ha : (if x % 2 = 1 then a + 1 else a) + oc k (shortcutStep x) =
          a + oc (k + 1) x := by
        simp only [oc]; split_ifs <;> omega
      rw [ha, show d + 1 + k = d + (k + 1) by omega] at hih
      exact hih

private theorem checkFloor_r901 : checkFloor 901 0 r901 1 1 = true := by
  decide +kernel

theorem oc_floor_r901 (d : ℕ) (hlo : 21 ≤ d) (hhi : d ≤ 900) :
    2 * 2 ^ d ≤ 3 ^ oc d r901 := by
  have h := checkFloor_sound 901 0 r901 0 1 1 checkFloor_r901 rfl rfl d (by omega) (by omega)
  simpa using h

/-- Low 32 bits of `r901`, sufficient to determine `shortcutStep^[d] B % 4096` for `1 ≤ d ≤ 20`. -/
def r32 : ℕ := 298710362

theorem r901_mod_2_32 : r901 % 2 ^ 32 = r32 := by decide +kernel

/-- Exact `mod 4096` residues of `shortcutStep^[d] r32` for `d = 1..20`, none equal to `1370`. -/
theorem r32_no_1370 : ∀ d, 1 ≤ d → d ≤ 20 → shortcutStep^[d] r32 % 4096 ≠ 1370 := by
  intro d h1 h20
  interval_cases d <;> decide +kernel

private theorem mod_4096_of_mod_2_32 {B d : ℕ} (h32 : B % 2 ^ 32 = r32) (hd : d ≤ 20) :
    shortcutStep^[d] B % 4096 = shortcutStep^[d] r32 % 4096 := by
  set m := B / 2 ^ 32
  have hdiv : B = r32 + 2 ^ 32 * m := by
    have := Nat.mod_add_div B (2 ^ 32)
    rw [h32] at this
    exact this.symm
  have hpow : (2 : ℕ) ^ 32 = 2 ^ d * 2 ^ (32 - d) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hsplit : B = r32 + 2 ^ d * (2 ^ (32 - d) * m) := by
    rw [hdiv, hpow]; ring
  rw [hsplit, affine]
  have hdvd : 4096 ∣ 2 ^ (32 - d) := by
    rw [show (4096 : ℕ) = 2 ^ 12 by norm_num]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hmul : 3 ^ oc d r32 * (2 ^ (32 - d) * m) =
      4096 * (3 ^ oc d r32 * c * m) := by
    rw [hc]; ring
  rw [hmul, Nat.add_mul_mod_self_left]

private theorem two_mul_le_of_four_sub_one {B x : ℕ} (hB : 1 ≤ B) (h : 4 * B - 1 ≤ x) :
    2 * B ≤ x := by omega

private theorem B_ge_one_of_mod4096 {B : ℕ} (hmod : B % 4096 = 1370) : 1 ≤ B := by omega

private theorem oc_eq_of_mod901 {B d : ℕ} (hB : B % 2 ^ 901 = r901) (hd : d ≤ 900) :
    oc d B = oc d r901 := by
  set m := B / 2 ^ 901
  have hdiv : B = r901 + 2 ^ 901 * m := by
    have := Nat.mod_add_div B (2 ^ 901)
    rw [hB] at this
    exact this.symm
  have hpow : (2 : ℕ) ^ 901 = 2 ^ d * 2 ^ (901 - d) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hsplit : B = r901 + 2 ^ d * (2 ^ (901 - d) * m) := by
    rw [hdiv, hpow]; ring
  rw [hsplit, oc_shift]

private theorem mod_2_32_of_mod901 {B : ℕ} (hB : B % 2 ^ 901 = r901) :
    B % 2 ^ 32 = r32 := by
  have hd : 2 ^ 32 ∣ 2 ^ 901 := pow_dvd_pow 2 (by decide)
  have h := Nat.mod_mod_of_dvd B hd
  rw [hB, r901_mod_2_32] at h
  exact h.symm

/-- **(2) No return below `2B` on the `r901` coalesced cylinder:**
for every `B ≡ r901 (mod 2^901)` with live row-0 source `4B - 1`, and every `1 ≤ d`
with `d + 2 ≤ Nat.size (4B - 1)`, either `shortcutStep^[d] B % 4096 ≠ 1370` or
`2 * B ≤ shortcutStep^[d] B`. -/
theorem no_return_901 (B : ℕ) (hB : B % 2 ^ 901 = r901)
    (hlive : drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false)
    (d : ℕ) (h1 : 1 ≤ d) (hd : d + 2 ≤ Nat.size (4 * B - 1)) :
    shortcutStep^[d] B % 4096 ≠ 1370 ∨ 2 * B ≤ shortcutStep^[d] B := by
  by_cases h901 : 901 ≤ d
  · right
    have hmod : B % 4096 = 1370 := (coalesce_901 B hB).1
    have hfl := return_floor (by decide +kernel) check_r901 B hB hmod hlive d h901 hd
    exact two_mul_le_of_four_sub_one (B_ge_one_of_mod4096 hmod) hfl
  · by_cases h21 : 21 ≤ d
    · right
      have hd900 : d ≤ 900 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h901)
      have hoc : oc d B = oc d r901 := oc_eq_of_mod901 hB hd900
      have hfl : 2 * 2 ^ d ≤ 3 ^ oc d B := by rw [hoc]; exact oc_floor_r901 d h21 hd900
      have haff := two_pow_mul_iter_ge d B
      have hmul : 2 ^ d * (2 * B) ≤ 2 ^ d * shortcutStep^[d] B := by
        calc 2 ^ d * (2 * B)
            = (2 * 2 ^ d) * B := by ring
          _ ≤ 3 ^ oc d B * B := Nat.mul_le_mul_right B hfl
          _ ≤ 2 ^ d * shortcutStep^[d] B := haff
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    · left
      have hd20 : d ≤ 20 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h21)
      rw [mod_4096_of_mod_2_32 (mod_2_32_of_mod901 hB) hd20]
      exact r32_no_1370 d h1 hd20

private theorem log2_le_succ_of_lt_two_mul {B B' : ℕ} (hB : 0 < B) (hB' : 0 < B')
    (hlt : B' < 2 * B) : B'.log2 ≤ B.log2 + 1 := by
  have h1 : B < 2 ^ (B.log2 + 1) := (Nat.log2_lt hB.ne').mp (Nat.lt_succ_self _)
  have h2 : B' < 2 ^ (B.log2 + 2) := by
    rw [show B.log2 + 2 = (B.log2 + 1) + 1 by omega, pow_succ]
    omega
  have h3 : B'.log2 < B.log2 + 2 := (Nat.log2_lt hB'.ne').mpr h2
  omega

private theorem clock_window_arith {j j' lB lB' sz : ℕ}
    (hj1 : 1 ≤ j) (hjj : j < j') (hclock : j' ≤ lB' + 1)
    (hlog : lB' ≤ lB + 1) (hsz : lB + 3 ≤ sz) :
    1 ≤ j' - j ∧ (j' - j) + 2 ≤ sz := by omega

private theorem window_lt_two_mul {y B B' : ℕ}
    (hpay : 196609 * y ≤ B) (hwin : B' < 2 * 196609 * y) : B' < 2 * B := by omega

private theorem j_ge_one_of_pay {y j : ℕ} (hy : 0 < y)
    (hpay : 196609 * y ≤ shortcutStep^[j] y) : 1 ≤ j := by
  by_contra h0
  have hj0 : j = 0 := by omega
  subst hj0
  simp only [Function.iterate_zero_apply] at hpay
  omega

/-- **(3) One clock per start on `r901`:** no positive start `y` can reach a live
`B = T^[j] y ≡ r901 (mod 2^901)` with `196609 * y ≤ B` and also hit a later
`B' = T^[j'] y ≡ 1370 (mod 4096)` (`j < j'`) with `B' < 2 * 196609 * y` and
`j' ≤ B'.log2 + 1`. -/
theorem one_clock_per_start_901 (y j j' : ℕ) (hy : 0 < y) (hjj : j < j')
    (hB : shortcutStep^[j] y % 2 ^ 901 = r901)
    (hlive : drops (4 * shortcutStep^[j] y - 1) (Nat.size (4 * shortcutStep^[j] y - 1))
      (4 * shortcutStep^[j] y - 1) = false)
    (hpay : 196609 * y ≤ shortcutStep^[j] y)
    (hmod' : shortcutStep^[j'] y % 4096 = 1370)
    (hwin : shortcutStep^[j'] y < 2 * 196609 * y)
    (hclock : j' ≤ (shortcutStep^[j'] y).log2 + 1) : False := by
  set B := shortcutStep^[j] y
  set B' := shortcutStep^[j'] y
  have hmod : B % 4096 = 1370 := (coalesce_901 B hB).1
  have hBpos : 0 < B := B_ge_one_of_mod4096 hmod
  have hB'pos : 0 < B' := B_ge_one_of_mod4096 hmod'
  have hlt : B' < 2 * B := window_lt_two_mul hpay hwin
  have hlog : B'.log2 ≤ B.log2 + 1 := log2_le_succ_of_lt_two_mul hBpos hB'pos hlt
  have hsz : B.log2 + 3 ≤ Nat.size (4 * B - 1) := size_four_mul_sub_one_ge B hmod
  have hj1 : 1 ≤ j := j_ge_one_of_pay hy hpay
  obtain ⟨hd1, hdle⟩ := clock_window_arith hj1 hjj hclock hlog hsz
  have hstep : shortcutStep^[j' - j] B = B' := by
    change shortcutStep^[j' - j] (shortcutStep^[j] y) = shortcutStep^[j'] y
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hjj)]
  have hnr := no_return_901 B hB hlive (j' - j) hd1 hdle
  rw [hstep] at hnr
  rcases hnr with hne | hge
  · exact hne hmod'
  · exact Nat.not_le_of_gt hlt hge

#print axioms return_floor
#print axioms no_return_901
#print axioms one_clock_per_start_901

end CollatzConjecture.C2CoalescedNoReturn
