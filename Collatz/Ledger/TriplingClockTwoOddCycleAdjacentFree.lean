import Collatz.Ledger.TriplingClockTwoOddCycleAdjacent

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

private theorem adjacentEvenRun_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem adjacentEvenRun_affine (n a d x r k : ℕ)
    (ha : shortcutStep^[n] a = x) (hs : shortcutSlope n a = r) :
    shortcutStep^[n] (a + 2 ^ n * (d * k)) = x + (r * d) * k := by
  rw [shortcutIterate_add_pow, ha, hs, ← mul_assoc]

/-- The even adjacent entry leaves a single parity test after its shared odd run. -/
theorem triplingAdjacentEvenOddRun_coordinates {s t : ℕ} (ht : Odd t) :
    let z := 2 * (2 ^ s * t - 1)
    let v := (3 ^ s * t - 1) / 2
    shortcutStep^[s + 2] z = v ∧ shortcutStep^[s + 2] (z + 1) = 3 * v + 1 := by
  let w := 2 ^ s * t - 1
  let A := 3 ^ s * t
  let v := (A - 1) / 2
  have hpos : 0 < 2 ^ s * t := Nat.mul_pos (by positivity) ht.pos
  have hA : Odd A := ((by decide : Odd (3 : ℕ)).pow).mul ht
  have hAm := Nat.odd_iff.mp hA
  have heq : A = 2 * v + 1 := by dsimp only [v]; omega
  have hL : shortcutStep^[1] (2 * w) = w := shortcutFork_halvings 1 w
  have hR : shortcutStep^[1] (2 * w + 1) = 3 * w + 2 := by
    have ho : Odd (2 * w + 1) := ⟨w, by omega⟩
    rw [iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    omega
  have hRunL : shortcutStep^[s] w = A - 1 := adaptive_odd_shift s t ht.pos
  have hRunR : shortcutStep^[s] (3 * w + 2) = 3 * A - 1 := by
    have hw : 3 * w + 2 = 2 ^ s * (3 * t) - 1 := by
      dsimp only [w]
      rw [show 2 ^ s * (3 * t) = 3 * (2 ^ s * t) by ring]
      omega
    rw [hw, adaptive_odd_shift s (3 * t) (Nat.mul_pos (by decide) ht.pos)]
    dsimp only [A]
    rw [show 3 ^ s * (3 * t) = 3 * (3 ^ s * t) by ring]
  change shortcutStep^[s + 2] (2 * w) = v ∧ shortcutStep^[s + 2] (2 * w + 1) = 3 * v + 1
  have hwL : A - 1 = 2 ^ 1 * v := by omega
  have hwR : 3 * A - 1 = 2 ^ 1 * (3 * v + 1) := by norm_num; omega
  constructor
  · rw [show s + 2 = 1 + (s + 1) by omega, iterate_add_apply, iterate_add_apply,
      hL, hRunL, hwL, shortcutFork_halvings]
  · rw [show s + 2 = 1 + (s + 1) by omega, iterate_add_apply, iterate_add_apply,
      hR, hRunR, hwR, shortcutFork_halvings]

/-- An odd final half gives a free merger, with no limit on the odd run. -/
theorem triplingAdjacentEvenOddRun_merge {s t : ℕ} (ht : Odd t) (hphase : (3 ^ s * t) % 4 = 3) :
    let z := 2 * (2 ^ s * t - 1)
    shortcutStep^[s + 3] z = (3 ^ (s + 1) * t - 1) / 4 ∧
      shortcutStep^[s + 3] (z + 1) = (3 ^ (s + 1) * t - 1) / 4 := by
  let z := 2 * (2 ^ s * t - 1)
  let A := 3 ^ s * t
  let v := (A - 1) / 2
  change A % 4 = 3 at hphase
  have hv : Odd v := by rw [Nat.odd_iff]; dsimp only [v]; omega
  have hw : Even (3 * v + 1) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp hv; omega
  have hxy : (3 * v + 1) / 2 = (3 ^ (s + 1) * t - 1) / 4 := by
    rw [pow_succ, show 3 ^ s * 3 * t = 3 * A by dsimp only [A]; ring]
    dsimp only [v]
    omega
  obtain ⟨hl, hr⟩ := triplingAdjacentEvenOddRun_coordinates (s := s) ht
  change shortcutStep^[s + 2] z = v at hl
  change shortcutStep^[s + 2] (z + 1) = 3 * v + 1 at hr
  change shortcutStep^[s + 3] z = _ ∧ shortcutStep^[s + 3] (z + 1) = _
  constructor
  · rw [show s + 3 = s + 2 + 1 by omega, iterate_succ_apply', hl,
      shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hxy]
  · rw [show s + 3 = s + 2 + 1 by omega, iterate_succ_apply', hr,
      shortcutStep, ite_eq_left hw, hxy]

/-- The opposite final parity has the usual gap-two terminal. -/
theorem triplingAgreement_iff_adjacentEvenOddRunGap {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s t : ℕ} (ht : Odd t) (hphase : (3 ^ s * t) % 4 = 1) :
    let z := 2 * (2 ^ s * t - 1)
    let y := (3 ^ s * t - 1) / 4
    (P z ↔ P (z + 1)) ↔ (P y ↔ P (9 * y + 2)) := by
  let A := 3 ^ s * t
  let v := (A - 1) / 2
  let y := (A - 1) / 4
  have hv : v = 2 ^ 1 * y := by change A % 4 = 1 at hphase; dsimp only [v, y]; norm_num; omega
  have hstep : shortcutStep (3 * v + 1) = 9 * y + 2 := by
    rw [hv]
    have ho : Odd (3 * (2 ^ 1 * y) + 1) := ⟨3 * y, by norm_num; omega⟩
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    norm_num
    omega
  obtain ⟨hl, hr⟩ := triplingAdjacentEvenOddRun_coordinates (s := s) ht
  have hleft := (adjacentEvenRun_label hp hl).trans
    (show P v ↔ P y by rw [hv]; exact adjacentEvenRun_label hp (shortcutFork_halvings 1 y))
  have hright := (adjacentEvenRun_label hp hr).trans (show P (3 * v + 1) ↔ P (9 * y + 2) by rw [← hstep]; exact hp _)
  exact iff_congr hleft hright

private theorem clockTwoAdjacentFree_paidLabels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (haMod : a % 243 = 221) (hbelow : TriplingAgreementBelowWith W P (32 * a - 6)) :
    (P (32 * a - 6) ↔ P (288 * a - 91)) ∧
      (P (9 * (32 * a - 6) - 1) ↔ P (486 * a - 91)) := by
  let k := a / 243
  have ha : a = 221 + 243 * k := by dsimp only [k]; omega
  let c := 4708 + 5184 * k
  have hlight : W c ≤ c := TriplingAffineRoute.light_sound hW (c := (4708, 5184)) (by decide) k
  have hc9 : c % 9 = 1 := by dsimp only [c]; omega
  have hraw : c < 32 * a - 6 := by rw [ha]; dsimp only [c]; omega
  have hRank := (extendedTriplingWeight_ge (32 * a - 6)).trans (hW.1 _)
  have hpay := hbelow c (by dsimp only [c]; positivity) hc9 (hlight.trans_lt (hraw.trans_le hRank))
  have hMain : shortcutStep^[4] (32 * a - 6) = 6 * a - 1 := by
    rw [ha, show 32 * (221 + 243 * k) - 6 = 7066 + 2 ^ 4 * (486 * k) by norm_num; omega,
      adjacentEvenRun_affine 4 7066 486 1325 3 k (by decide) (by decide)]
    omega
  have hTop : shortcutStep^[4] (9 * (32 * a - 6) - 1) = 486 * a - 91 := by
    rw [ha, show 9 * (32 * (221 + 243 * k) - 6) - 1 = 63593 + 2 ^ 4 * (4374 * k) by norm_num; omega,
      adjacentEvenRun_affine 4 63593 4374 107315 27 k (by decide) (by decide)]
    omega
  have hL : shortcutStep^[5] c = 6 * a - 1 := by
    rw [ha, show c = 4708 + 2 ^ 5 * (162 * k) by dsimp only [c]; norm_num; ring,
      adjacentEvenRun_affine 5 4708 162 1325 9 k (by decide) (by decide)]
    omega
  have hR : shortcutStep^[1] (9 * c - 1) = 288 * a - 91 := by
    rw [ha, show 9 * c - 1 = 42371 + 2 ^ 1 * (23328 * k) by dsimp only [c]; norm_num; omega,
      adjacentEvenRun_affine 1 42371 23328 63557 3 k (by decide) (by decide)]
    omega
  exact ⟨(adjacentEvenRun_label hp hMain).trans ((adjacentEvenRun_label hp hL).symm.trans
      (hpay.trans (adjacentEvenRun_label hp hR))), adjacentEvenRun_label hp hTop⟩

private theorem clockTwoAdjacentFree_landings {u z : ℕ} (hmod : u % 16 = 11)
    (hshape : 16 * z + 41 = 3 ^ 7 * u) :
    shortcutStep^[13] (2 ^ 9 * (9 * u) - 91) = z ∧
      shortcutStep^[9] (2 ^ 5 * (243 * u) - 91) = z + 1 := by
  let k := u / 16
  have hu : u = 11 + 16 * k := by dsimp only [k]; omega
  have hz : z = 1501 + 2187 * k := by norm_num at hshape; omega
  constructor
  · rw [hu, show 2 ^ 9 * (9 * (11 + 16 * k)) - 91 = 50597 + 2 ^ 13 * (9 * k) by norm_num; omega,
      adjacentEvenRun_affine 13 50597 9 1501 243 k (by decide) (by decide), hz]
  · rw [hu, show 2 ^ 5 * (243 * (11 + 16 * k)) - 91 = 85445 + 2 ^ 9 * (243 * k) by norm_num; omega,
      adjacentEvenRun_affine 9 85445 243 1502 9 k (by decide) (by decide), hz]
    omega

def TriplingClockTwoOddCycleAdjacentEvenFreeCovered (b : ℕ) : Prop :=
  ∃ q t s o : ℕ, Odd t ∧ Odd o ∧
    (let a := 2 ^ (11 * q + 4) * t
     b = 32 * a - 6 ∧ a % 243 = 221 ∧
       3 ^ 7 * (3 ^ (7 * q) * t) = 9 + 2 ^ (s + 5) * o ∧ (3 ^ s * o) % 4 = 3)

theorem triplingAgreement_of_clockTwoOddCycleAdjacentEvenFreeCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoOddCycleAdjacentEvenFreeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨q, t, s, o, ht, ho, rfl, haMod, hshape, hphase⟩ := h
  let a := 2 ^ (11 * q + 4) * t
  let u := 3 ^ (7 * q) * t
  let z := 2 * (2 ^ s * o - 1)
  have hpos : 0 < 2 ^ s * o := Nat.mul_pos (by positivity) ho.pos
  change 3 ^ 7 * u = 9 + 2 ^ (s + 5) * o at hshape
  have hnum : 16 * z + 41 = 3 ^ 7 * u := by
    rw [hshape, show 2 ^ (s + 5) * o = 32 * (2 ^ s * o) by rw [pow_add]; ring]
    dsimp only [z]
    omega
  have hmod : u % 16 = 11 := by
    have hm : Nat.ModEq 16 ((3 : ℕ) ^ 7 * u) (3 ^ 7 * 11) := by
      change (3 ^ 7 * u) % 16 = (3 ^ 7 * 11) % 16
      rw [← hnum]
      norm_num
    exact Nat.ModEq.cancel_left_of_coprime (by decide) hm
  have hA : a = 2 ^ (11 * q + 5 - 1) * t := by
    dsimp only [a]
    rw [show 11 * q + 5 - 1 = 11 * q + 4 by omega]
  obtain ⟨hcL, hcR⟩ := triplingClockTwoOddCycle_departures (q := q) (r := 5) (by decide) ht.pos hA
  obtain ⟨hL, hR⟩ := clockTwoAdjacentFree_landings hmod hnum
  obtain ⟨hpaid, hupper⟩ := clockTwoAdjacentFree_paidLabels hp hW haMod hbelow
  obtain ⟨hmergeL, hmergeR⟩ := triplingAdjacentEvenOddRun_merge ho hphase
  have hterminal : P z ↔ P (z + 1) :=
    (adjacentEvenRun_label hp hmergeL).trans (adjacentEvenRun_label hp hmergeR).symm
  exact hpaid.trans ((adjacentEvenRun_label hp hcL).trans ((adjacentEvenRun_label hp hL).trans
    (hterminal.trans ((adjacentEvenRun_label hp hR).symm.trans ((adjacentEvenRun_label hp hcR).symm.trans hupper.symm)))))

#print axioms triplingAdjacentEvenOddRun_coordinates
#print axioms triplingAdjacentEvenOddRun_merge
#print axioms triplingAgreement_iff_adjacentEvenOddRunGap
#print axioms triplingAgreement_of_clockTwoOddCycleAdjacentEvenFreeCovered

end CollatzConjecture
