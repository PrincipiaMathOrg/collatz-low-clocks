import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- A seed for a cheaper cofactor lift that joins the upper arm immediately
after its first odd shortcut. -/
structure TriplingCofactorFirstOddPrefix (g m : ℕ) where
  vSeed : ℕ
  ySeed : ℕ
  seedOdd : Odd vSeed
  seedSmall : vSeed < 2 * 3 ^ m
  shape : 3 ^ m * (ySeed + 1) = 1 + 2 ^ g * vSeed
  destination : 2 * shortcutStep^[g + 1] ySeed = 3 * vSeed + 1
  slope : shortcutSlope (g + 1) ySeed = 3 ^ (m + 1)

/-- The exact seed and slope determine the comparison on the full odd
cofactor progression. -/
theorem triplingCofactorFirstOdd_replay {g m v y : ℕ}
    (row : TriplingCofactorFirstOddPrefix g m) (hv : Odd v)
    (hshape : 3 ^ m * (y + 1) = 1 + 2 ^ g * v) :
    shortcutStep^[g + 1] y = shortcutStep v := by
  have hmod : Nat.ModEq (3 ^ m) (1 + 2 ^ g * v) (1 + 2 ^ g * row.vSeed) := by
    rw [← hshape, ← row.shape]
    change (3 ^ m * (y + 1)) % 3 ^ m = (3 ^ m * (row.ySeed + 1)) % 3 ^ m
    simp
  have hternary := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left m).pow_right g)
  have hparity : Nat.ModEq 2 v row.vSeed :=
    (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp row.seedOdd).symm
  have hres :=
    (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_right m)).mp
      ⟨hparity, hternary⟩
  change v % (2 * 3 ^ m) = row.vSeed % (2 * 3 ^ m) at hres
  rw [Nat.mod_eq_of_lt row.seedSmall] at hres
  let j := v / (2 * 3 ^ m)
  have hv' : v = row.vSeed + (2 * 3 ^ m) * j := by
    simpa only [hres] using (Nat.mod_add_div v (2 * 3 ^ m)).symm
  have hsum : y + 1 = (row.ySeed + 2 ^ (g + 1) * j) + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ m)
    calc
      _ = 1 + 2 ^ g * v := hshape
      _ = (1 + 2 ^ g * row.vSeed) + 3 ^ m * (2 ^ (g + 1) * j) := by
        rw [hv', pow_succ]
        ring
      _ = _ := by rw [← row.shape]; ring
  have hy' : y = row.ySeed + 2 ^ (g + 1) * j := Nat.add_right_cancel hsum
  have hodd : 2 * shortcutStep v = 3 * v + 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    have := Nat.odd_iff.mp hv
    omega
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    _ = 2 * shortcutStep^[g + 1] row.ySeed + 2 * 3 ^ (m + 1) * j := by
      rw [hy', shortcutIterate_add_pow, row.slope]
      ring
    _ = 3 * v + 1 := by rw [row.destination, hv', pow_succ]; ring
    _ = _ := hodd.symm

private def clock65Drop24Seed : TriplingCofactorFirstOddPrefix 65 24 :=
  ⟨22802669647, 2978689951600380704, by decide, by decide, by decide, by decide, by decide⟩

private def clock65Drop25Seed : TriplingCofactorFirstOddPrefix 65 25 :=
  ⟨22802669647, 992896650533460234, by decide, by decide, by decide, by decide, by decide⟩

private theorem clock65DepthDropLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {clock a z : ℕ}
    (h : shortcutStep^[clock] a = z) : P a ↔ P z := by
  subst z
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Dropping 24 binary factors preserves admissibility. At upper clock 65
the smaller comparison joins after the first odd shortcut on the cofactor. -/
theorem triplingAgreement_of_clockSixtyFiveDepthDrop {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd24 : 24 ≤ d) (hphase : D = d + 2 ∨ D = d + 3)
    (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 65 * v by positivity)) hshape
  let e := d - 24
  let c := 2 ^ e * u
  let y := 3 ^ (e + 2) * u - 1
  have hde : d = 24 + e := by dsimp [e]; omega
  have hc : 2 ^ d * u = 2 ^ 24 * c := by dsimp only [c]; rw [hde, pow_add]; ring
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hc9 : c % 9 = 1 := by
    rw [hc, Nat.mul_mod, show (2 : ℕ) ^ 24 % 9 = 1 by decide, one_mul, Nat.mod_mod] at hadm
    exact hadm
  have hcPrice : W c < W (2 ^ d * u) := by
    calc
      _ ≤ 1048576 * c := hW.2.1 c
      _ < 2 ^ 24 * c := Nat.mul_lt_mul_of_pos_right (by decide) hcpos
      _ = 2 ^ d * u := hc.symm
      _ ≤ W (2 ^ d * u) := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have hleft : P (2 ^ d * u) ↔ P c := by
    rw [hc]
    exact clock65DepthDropLabel hp (shortcutFork_halvings 24 c)
  have hpaid := hbelow c hcpos hc9 hcPrice
  have hlift (m : ℕ) (hm : m + (e + 2) = D) : 3 ^ m * (y + 1) = 1 + 2 ^ 65 * v := by
    have hpos : 0 < 3 ^ (e + 2) * u := by positivity
    have hy : y + 1 = 3 ^ (e + 2) * u := Nat.sub_add_cancel hpos
    rw [hy, ← mul_assoc, ← pow_add, hm]
    exact hshape
  have hfirst : shortcutStep^[66] y = shortcutStep v := by
    rcases hphase with hD | hD
    · exact triplingCofactorFirstOdd_replay clock65Drop24Seed hv (hlift 24 (by omega))
    · exact triplingCofactorFirstOdd_replay clock65Drop25Seed hv (hlift 25 (by omega))
  have hy : shortcutStep^[e] (9 * c - 1) = y := by
    have h := adaptive_odd_shift e (9 * u) (by positivity)
    rw [show 2 ^ e * (9 * u) = 9 * c by dsimp [c]; ring,
      show 3 ^ e * (9 * u) = 3 ^ (e + 2) * u by rw [pow_add]; ring] at h
    exact h
  have hsmallUpper : P (9 * c - 1) ↔ P v :=
    (clock65DepthDropLabel hp hy).trans
      ((clock65DepthDropLabel hp hfirst).trans (hp v).symm)
  have hlargeUpper := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 65) hphase hshape
  exact hleft.trans (hpaid.trans (hsmallUpper.trans hlargeUpper.symm))

#print axioms triplingCofactorFirstOdd_replay
#print axioms triplingAgreement_of_clockSixtyFiveDepthDrop

end CollatzConjecture
