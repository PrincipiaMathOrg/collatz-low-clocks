import Collatz.Community.Ledger.ShortcutBasics

/-!
# Every word of the bounded-even-run family has members (n-0aa4d8554e, nonvacuity)

For `h ≥ 400`, `a = h / 3`, `b = 2 h / 15`, `n = 3 (a + b)`, `E = h + 2` and ANY target residues
`r j (mod 8)` on the `b` free triples, `exists_member` produces `w, k, y` with

* `2 ^ h w = 17 + 243 k` (the deep-tower parametrisation of `v`),
* the prefix `5 (3 ^ E w - 1) = 4 + 8 ^ a y`,
* `T^(3 j) (3 ^ E w - 1) ≡ r j (mod 8)` for `a ≤ j < a + b`,
* `n + 4 ≤ log₂ w + 1 ≤ n + h / 12`,

which are exactly the hypotheses of `BoundedEvenRunsPayment.payment`, `BoundedEvenRunsSync.sync`
(with targets in `{4, 2, 5}`), `BoundedEvenRunsFalls.falls` and the window of
`BoundedEvenRunsSurvival.survives`. So each of the `3 ^ b` one-odd-triple words is realised at
every height `h ≥ 400`.

Construction: solve `5 * 3 ^ E * w ≡ 9 (mod 8 ^ a)` for the prefix; then fix the free triples one
at a time by the affine shift `T^m (x + 2 ^ m t) = T^m x + 3 ^ (odd count) t`
(`shortcutIterate_add_two_pow_mul`), whose multiplier is odd, so a shift of `w` by
`2 ^ (3 t) s` with `s < 8` reaches any residue at triple `t` without changing earlier triples mod
8; finally add `2 ^ n (8 + u)` with `u < 243` to meet `2 ^ h w ≡ 17 (mod 243)` and the size window.
-/

namespace CollatzConjecture.BoundedEvenRunsMembers

open Function

/-- Odd multipliers are invertible mod 8. -/
theorem solve8 (A q tg : ℕ) (hq : q % 2 = 1) : ∃ s, s < 8 ∧ (A + q * s) % 8 = tg % 8 := by
  have key : ∀ A', A' < 8 → ∀ q', q' < 8 → ∀ t', t' < 8 → q' % 2 = 1 →
      ∃ s, s < 8 ∧ (A' + q' * s) % 8 = t' := by decide
  obtain ⟨s, hs, e⟩ := key (A % 8) (Nat.mod_lt _ (by norm_num)) (q % 8)
    (Nat.mod_lt _ (by norm_num)) (tg % 8) (Nat.mod_lt _ (by norm_num)) (by omega)
  refine ⟨s, hs, ?_⟩
  have hq8 : q % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases s <;> omega

/-- A unit mod `M` can be divided out. -/
theorem solve_mod {M B c : ℕ} (hM : 0 < M) (hc : Nat.Coprime B M) :
    ∃ u, u < M ∧ (B * u) % M = c % M := by
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨((c : ZMod M) * ((ZMod.unitOfCoprime B hc)⁻¹ : (ZMod M)ˣ)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hB : (B : ZMod M) = (ZMod.unitOfCoprime B hc : ZMod M) := (ZMod.coe_unitOfCoprime B hc).symm
  rw [hB, mul_comm (c : ZMod M), ← mul_assoc, Units.mul_inv, one_mul]

/-- The tower exit after shifting `w` by `2 ^ (3 t) s`. -/
theorem exit_shift {E w t s : ℕ} (hw : 1 ≤ w) :
    3 ^ E * (w + 2 ^ (3 * t) * s) - 1 = (3 ^ E * w - 1) + 2 ^ (3 * t) * (3 ^ E * s) := by
  have : 1 ≤ 3 ^ E * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : 3 ^ E * (w + 2 ^ (3 * t) * s) = 3 ^ E * w + 2 ^ (3 * t) * (3 ^ E * s) := by ring
  omega

/-- Shifting by `2 ^ (3 t) s` leaves triples `j < t` unchanged mod 8. -/
theorem keep {E w t s j : ℕ} (hw : 1 ≤ w) (hj : j < t) :
    shortcutStep^[3 * j] (3 ^ E * (w + 2 ^ (3 * t) * s) - 1) % 8
      = shortcutStep^[3 * j] (3 ^ E * w - 1) % 8 := by
  rw [exit_shift hw]
  have p : 2 ^ (3 * t) = 2 ^ (3 * j) * (2 ^ 3 * 2 ^ (3 * (t - j) - 3)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e : 2 ^ (3 * t) * (3 ^ E * s) = 2 ^ (3 * j) * (8 * (2 ^ (3 * (t - j) - 3) * (3 ^ E * s))) := by
    rw [p]; ring
  rw [e, shortcutIterate_add_two_pow_mul]
  rw [show 3 ^ shortcutOddCount (3 * j) (3 ^ E * w - 1) *
      (8 * (2 ^ (3 * (t - j) - 3) * (3 ^ E * s)))
      = 8 * (3 ^ shortcutOddCount (3 * j) (3 ^ E * w - 1) *
      (2 ^ (3 * (t - j) - 3) * (3 ^ E * s))) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

/-- One free triple can be set to any residue mod 8. -/
theorem adjust {E w t tg : ℕ} (hw : 1 ≤ w) : ∃ s, s < 8 ∧
    shortcutStep^[3 * t] (3 ^ E * (w + 2 ^ (3 * t) * s) - 1) % 8 = tg % 8 := by
  obtain ⟨s, hs, e⟩ := solve8 (shortcutStep^[3 * t] (3 ^ E * w - 1))
    (3 ^ (shortcutOddCount (3 * t) (3 ^ E * w - 1) + E)) tg
    (Nat.odd_iff.mp (Odd.pow (by decide)))
  refine ⟨s, hs, ?_⟩
  rw [exit_shift hw, shortcutIterate_add_two_pow_mul, ← e, pow_add]
  ring_nf

/-- The prefix survives a shift at a triple `t ≥ a`. -/
theorem pre_shift {E a t w s y : ℕ} (hat : a ≤ t) (hw : 1 ≤ w)
    (pre : 5 * (3 ^ E * w - 1) = 4 + 8 ^ a * y) :
    5 * (3 ^ E * (w + 2 ^ (3 * t) * s) - 1) = 4 + 8 ^ a * (y + 3 ^ E * 8 ^ (t - a) * (5 * s)) := by
  rw [exit_shift hw]
  have e : 2 ^ (3 * t) = 8 ^ a * 8 ^ (t - a) := by
    rw [← pow_add, pow_mul]; norm_num; omega
  rw [e]
  rw [mul_add, pre]
  ring

/-- Build the prefix and the first `m` free triples. -/
theorem build {h : ℕ} (h3 : 3 ≤ h) (r : ℕ → ℕ) : ∀ m, ∃ w y, 1 ≤ w ∧ w < 2 ^ (3 * (h / 3 + m)) ∧
    5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y ∧
    ∀ j, h / 3 ≤ j → j < h / 3 + m → shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1) % 8 = r j % 8 := by
  intro m
  induction m with
  | zero =>
    set a := h / 3
    have a1 : 1 ≤ a := by omega
    have hB : Nat.Coprime (5 * 3 ^ (h + 2)) (8 ^ a) :=
      Nat.Coprime.pow_right a (Nat.coprime_mul_iff_left.mpr ⟨by norm_num, Nat.Coprime.pow_left _ (by norm_num)⟩)
    have h8 : 8 ≤ 8 ^ a := by
      calc 8 = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ a := Nat.pow_le_pow_right (by norm_num) a1
    obtain ⟨w, hwM, hw⟩ := solve_mod (c := 9) (by omega) hB
    have two : 2 ∣ 8 ^ a := dvd_pow (by norm_num : 2 ∣ 8) (by omega)
    have w1 : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with rfl | hp
      · simp at hw
        have := Nat.mod_mod_of_dvd 9 two
        rw [← hw] at this
        norm_num at this
      · exact hp
    have big : 9 ≤ 5 * 3 ^ (h + 2) * w := by
      have : 9 ≤ 3 ^ (h + 2) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (h + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have dv : 8 ^ a ∣ 5 * 3 ^ (h + 2) * w - 9 :=
      (Nat.modEq_iff_dvd' big).mp hw.symm
    obtain ⟨y, hy⟩ := dv
    refine ⟨w, y, w1, ?_, ?_, fun j hj hj' => by omega⟩
    · rw [Nat.add_zero, pow_mul]; norm_num; exact hwM
    · have : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have e : 5 * (3 ^ (h + 2) * w) = 5 * 3 ^ (h + 2) * w := by ring
      omega
  | succ m ih =>
    obtain ⟨w, y, w1, wlt, pre, res⟩ := ih
    set t := h / 3 + m with ht
    obtain ⟨s, hs, hres⟩ := adjust (E := h + 2) (t := t) (tg := r t) w1
    refine ⟨w + 2 ^ (3 * t) * s, y + 3 ^ (h + 2) * 8 ^ (t - h / 3) * (5 * s), by omega, ?_,
      pre_shift (by omega) w1 pre, ?_⟩
    · have e : 2 ^ (3 * (h / 3 + (m + 1))) = 8 * 2 ^ (3 * t) := by
        rw [show 3 * (h / 3 + (m + 1)) = 3 * t + 3 by omega, pow_add]; ring
      rw [e]
      have : 2 ^ (3 * t) * s ≤ 2 ^ (3 * t) * 7 := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro j hj hj'
      rcases Nat.lt_or_ge j t with hlt | hge
      · rw [keep w1 hlt]; exact res j hj hlt
      · rw [show j = t by omega]; exact hres

/-- **Nonvacuity.** Every choice of free-triple residues is realised at every height `h ≥ 400`,
with all hypotheses of the payment, synchronisation, falls and survival theorems. -/
theorem exists_member {h : ℕ} (hh : 400 ≤ h) (r : ℕ → ℕ) : ∃ w k y,
    2 ^ h * w = 17 + 243 * k ∧
    5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y ∧
    (∀ j, h / 3 ≤ j → j < h / 3 + 2 * h / 15 →
      shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1) % 8 = r j % 8) ∧
    3 * (h / 3 + 2 * h / 15) + 4 ≤ Nat.log2 w + 1 ∧
    Nat.log2 w + 1 ≤ 3 * (h / 3 + 2 * h / 15) + h / 12 := by
  obtain ⟨w1, y1, w1p, w1lt, pre1, res1⟩ := build (h := h) (by omega) r (2 * h / 15)
  set n := 3 * (h / 3 + 2 * h / 15) with hn
  set A := 2 ^ h * (w1 + 2 ^ n * 8) with hA
  have hcop : Nat.Coprime (2 ^ (h + n)) 243 := Nat.Coprime.pow_left _ (by norm_num)
  obtain ⟨u, hu, hmod⟩ := solve_mod (c := 242 * A + 17) (by norm_num) hcop
  set w := w1 + 2 ^ n * (8 + u) with hw
  have wv : 2 ^ h * w = A + 2 ^ (h + n) * u := by rw [hw, hA, pow_add]; ring
  have m243 : (2 ^ h * w) % 243 = 17 := by rw [wv]; omega
  refine ⟨w, (2 ^ h * w - 17) / 243, y1 + 3 ^ (h + 2) * 8 ^ (h / 3 + 2 * h / 15 - h / 3) * (5 * (8 + u)),
    by omega, pre_shift (by omega) w1p pre1, ?_, ?_, ?_⟩
  · intro j hj hj'
    rw [keep w1p hj']; exact res1 j hj hj'
  · have wne : w ≠ 0 := by omega
    have : n + 3 ≤ Nat.log2 w := by
      rw [Nat.le_log2 wne, pow_add]
      have : 2 ^ n * 8 ≤ 2 ^ n * (8 + u) := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  · have wne : w ≠ 0 := by omega
    have : Nat.log2 w < n + 8 := by
      rw [Nat.log2_lt wne, pow_add]
      have : 2 ^ n * (8 + u) ≤ 2 ^ n * 250 := Nat.mul_le_mul_left _ (by omega)
      omega
    omega

#print axioms exists_member

end CollatzConjecture.BoundedEvenRunsMembers
