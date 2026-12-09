import Collatz.Ledger.TriplingMiddleClockSixtyFiveReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private structure Middle65TinyLane (H E A : ℕ) where
  bits : ℕ
  ternary : ℕ
  seed : ℕ
  small : seed < 2 ^ bits * 3 ^ ternary
  seed_price : seed + A ≤ 2 ^ H * 3 ^ E * seed
  seed_mod : (1 + 2 ^ 65 * (2 ^ H * 3 ^ E * seed)) % 3 ^ (E + ternary) =
    (2 ^ 65 * A) % 3 ^ (E + ternary)
  path : List EarlySignedStep
  finish : ℕ × ℕ
  checked : earlySignedCheck
    ⟨2 ^ 30 * seed, 2 ^ 30 * (2 ^ bits * 3 ^ ternary)⟩
    ⟨2 ^ H * 3 ^ E * seed - A, (2 ^ H * 3 ^ E) * (2 ^ bits * 3 ^ ternary)⟩
    0 finish ⟨seed, 2 ^ bits * 3 ^ ternary⟩ path = true

private def middle65TinyLowOne : Middle65TinyLane 1 0 13 :=
  ⟨1, 12, 331057, by decide, by decide, by decide,
    [⟨119043594, 19, 0, 4, false, 0, 18, true⟩, ⟨8370262, 12, 2, 0, true, 19, 12, true⟩],
    (10, 0), by decide⟩

private def middle65TinyLowTwo : Middle65TinyLane 2 0 13 :=
  ⟨1, 4, 5, by decide, by decide, by decide,
    [⟨27, 0, 0, 3, true, 1, 0, true⟩, ⟨81, 2, 0, 4, false, 0, 2, true⟩,
     ⟨81, 3, 0, 4, false, 2, 3, true⟩, ⟨9, 0, 0, 2, false, 3, 0, true⟩,
     ⟨513, 6, 0, 3, true, 0, 6, true⟩], (4, 1), by decide⟩

private def middle65TinyHighFour : Middle65TinyLane 4 3 47 :=
  ⟨1, 2, 5, by decide, by decide, by decide,
    [⟨810, 2, 0, 4, false, 0, 1, true⟩, ⟨3186, 4, 0, 3, false, 0, 2, true⟩,
     ⟨6345, 5, 0, 3, false, 3, 4, true⟩, ⟨793, 2, 0, 0, false, 3, 0, true⟩],
    (2, 5), by decide⟩

private def middle65TinyHighFive : Middle65TinyLane 5 3 47 :=
  ⟨1, 5, 7, by decide, by decide, by decide,
    [⟨84, 3, 0, 1, false, 0, 2, true⟩, ⟨85374, 13, 0, 4, false, 0, 10, true⟩,
     ⟨170667, 14, 0, 4, false, 3, 4, true⟩, ⟨4501, 4, 3, 0, true, 12, 2, true⟩],
    (0, 2), by decide⟩

private def middle65TinyHighSixOne : Middle65TinyLane 6 3 47 :=
  ⟨2, 2, 17, by decide, by decide, by decide,
    [⟨11016, 5, 0, 4, false, 0, 3, true⟩, ⟨44010, 7, 0, 3, false, 0, 2, true⟩,
     ⟨87993, 8, 0, 3, false, 3, 4, true⟩], (8, 8), by decide⟩

private def middle65TinyHighSixThree : Middle65TinyLane 6 3 47 :=
  ⟨2, 3, 71, by decide, by decide, by decide,
    [⟨61317, 7, 0, 4, false, 0, 5, true⟩, ⟨245277, 9, 0, 2, false, 3, 5, true⟩,
     ⟨490545, 10, 0, 2, false, 2, 3, true⟩], (10, 8), by decide⟩

private theorem middle65TinyResidue {H E A D u v w : ℕ} (L : Middle65TinyLane H E A)
    (hD : E + L.ternary ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v)
    (hscaled : v + A = 2 ^ H * 3 ^ E * w) (hbin : Nat.ModEq (2 ^ L.bits) w L.seed) :
    w % (2 ^ L.bits * 3 ^ L.ternary) = L.seed := by
  let m := (3 : ℕ) ^ (E + L.ternary)
  have hdiv : m ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hform : 1 + 2 ^ 65 * (2 ^ H * 3 ^ E * w) = 3 ^ D * u + 2 ^ 65 * A := by
    rw [← hscaled, hshape, mul_add]
    ring
  have hmul : Nat.ModEq m (1 + 2 ^ 65 * (2 ^ H * 3 ^ E * w))
      (1 + 2 ^ 65 * (2 ^ H * 3 ^ E * L.seed)) := by
    change (1 + 2 ^ 65 * (2 ^ H * 3 ^ E * w)) % m = _
    rw [hform, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod]
    exact L.seed_mod.symm
  have h23 : ∀ n : ℕ, Nat.Coprime m (2 ^ n) := fun n =>
    ((by decide : Nat.Coprime 3 2).pow_left (E + L.ternary)).pow_right n
  have h₂ := (Nat.ModEq.add_left_cancel' 1 hmul).cancel_left_of_coprime (h23 65)
  rw [mul_assoc, mul_assoc] at h₂
  have h₃ := (h₂.cancel_left_of_coprime (h23 H)).cancel_left_div_gcd (show 0 < m by dsimp [m]; positivity)
  have hg : Nat.gcd m (3 ^ E) = 3 ^ E := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_eq_left (Nat.pow_dvd_pow 3 (by omega))
  have hg' : m / Nat.gcd m (3 ^ E) = 3 ^ L.ternary := by
    rw [hg]
    dsimp only [m]
    rw [pow_add, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hg'] at h₃
  have hcop : Nat.Coprime (2 ^ L.bits) (3 ^ L.ternary) :=
    ((by decide : Nat.Coprime 2 3).pow_left L.bits).pow_right L.ternary
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hbin, h₃⟩
  change w % (2 ^ L.bits * 3 ^ L.ternary) = L.seed % (2 ^ L.bits * 3 ^ L.ternary) at h
  rwa [Nat.mod_eq_of_lt L.small] at h

private theorem middle65TinyCore {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {H E A D u v w b : ℕ} (L : Middle65TinyLane H E A)
    (hD : E + L.ternary ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v)
    (hscaled : v + A = 2 ^ H * 3 ^ E * w) (hbin : Nat.ModEq (2 ^ L.bits) w L.seed)
    (hraw : 2 ^ 30 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  let m := 2 ^ L.bits * 3 ^ L.ternary
  let a := 2 ^ H * 3 ^ E
  let k := w / m
  have hres := middle65TinyResidue L hD hshape hscaled hbin
  have hw : w = L.seed + m * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hv : v = a * L.seed - A + (a * m) * k := by
    have he : v + A = a * L.seed + (a * m) * k := calc
      _ = a * w := hscaled
      _ = _ := by rw [hw]; ring
    have hs : L.seed + A ≤ a * L.seed := L.seed_price
    omega
  have hle : w ≤ v := by
    rw [hw, hv]
    have hs : L.seed ≤ a * L.seed - A := by have h := L.seed_price; change L.seed + A ≤ a * L.seed at h; omega
    have hpos : 0 < a := by dsimp [a]; positivity
    exact Nat.add_le_add hs (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left m hpos))
  have hcost : (⟨2 ^ 30 * L.seed, 2 ^ 30 * m⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 30 * L.seed + (2 ^ 30 * m) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hw]
    exact (Nat.mul_le_mul_left _ hle).trans hraw
  have hpath := earlySignedCheck_sound hp hW L.checked k hcost hbelow
  change P (L.seed + m * k) ↔ P (a * L.seed - A + (a * m) * k) at hpath
  rwa [← hw, ← hv] at hpath

private theorem middle65TinyHalve {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (H w : ℕ) : P (2 ^ H * w) ↔ P w := by
  have hiter (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  simpa only [shortcutFork_halvings] using hiter H (2 ^ H * w)

/-- The first two exact lower widths in the low middle clock-65 phases. -/
theorem triplingAgreement_of_middle65LowTiny {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v H w : ℕ} (hD : D = 31 ∨ D = 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hH : H = 1 ∨ H = 2)
    (hscaled : v + 13 = 2 ^ H * w) (hw : Odd w)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hraw := triplingMiddle65_price (N := 40) (loss := 24) (C := 30) (d := d)
    (by omega : D ≤ 40) (by decide) (by decide) hphase hshape
  have hcore : P w ↔ P v := by
    rcases hH with rfl | rfl
    · exact middle65TinyCore hp hW middle65TinyLowOne (show 12 ≤ D by omega) hshape
        (by simpa only [pow_zero, mul_one] using hscaled) (Nat.odd_iff.mp hw) hraw hbelow
    · exact middle65TinyCore hp hW middle65TinyLowTwo (show 4 ≤ D by omega) hshape
        (by simpa only [pow_zero, mul_one] using hscaled) (Nat.odd_iff.mp hw) hraw hbelow
  apply triplingMiddle65_join hp hphase hshape
  rw [triplingMiddle65_lowLanding hD hshape, hscaled]
  exact (middle65TinyHalve hp H w).trans hcore

/-- Whole lower widths four, five and six in the high middle clock-65 phases. -/
theorem triplingAgreement_of_middle65HighTiny {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v H w : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hH : H = 4 ∨ H = 5 ∨ H = 6)
    (hscaled : v + 47 = 2 ^ H * 3 ^ 3 * w) (hw : Odd w)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hraw := triplingMiddle65_price (N := 40) (loss := 24) (C := 30) (d := d)
    hmax (by decide) (by decide) hphase hshape
  have hcore : P w ↔ P v := by
    rcases hH with rfl | rfl | rfl
    · exact middle65TinyCore hp hW middle65TinyHighFour (show 5 ≤ D by omega) hshape
        hscaled (Nat.odd_iff.mp hw) hraw hbelow
    · exact middle65TinyCore hp hW middle65TinyHighFive (show 8 ≤ D by omega) hshape
        hscaled (Nat.odd_iff.mp hw) hraw hbelow
    · have hpar : w % 4 = 1 ∨ w % 4 = 3 := by have := Nat.odd_iff.mp hw; omega
      rcases hpar with h | h
      · exact middle65TinyCore hp hW middle65TinyHighSixOne (show 5 ≤ D by omega) hshape hscaled h hraw hbelow
      · exact middle65TinyCore hp hW middle65TinyHighSixThree (show 6 ≤ D by omega) hshape hscaled h hraw hbelow
  have hland : shortcutStep^[65] u = 2 ^ H * w := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (27 : ℕ))
    rw [triplingMiddle65_highLanding hD hmax hshape, hscaled, show (3 : ℕ) ^ 3 = 27 by decide]
    ring
  apply triplingMiddle65_join hp hphase hshape
  rw [hland]
  exact (middle65TinyHalve hp H w).trans hcore

#print axioms triplingAgreement_of_middle65LowTiny
#print axioms triplingAgreement_of_middle65HighTiny

end CollatzConjecture
