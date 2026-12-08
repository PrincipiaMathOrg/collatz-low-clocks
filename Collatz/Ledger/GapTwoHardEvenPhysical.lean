import Collatz.Ledger.AllOddExitSwitch

/-! A hard ternary first-exit candidate cannot have even base except at
exactly two initial divisions of that base. -/

namespace CollatzConjecture

open Function

private theorem physicalEvenEndpoint {n x y : ℕ} (h : shortcutStep^[n] x = y) :
    HasBoundedOrbit x ↔ HasBoundedOrbit y :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := n) (u := 0)
    (by simpa only [Function.iterate_zero, id_eq] using h)

/-- A positive lift of the cycle through 2 consumes two binary bits and
one odd input per period. -/
theorem shortcut_gapTwo_positiveEvenPeriods (q m : ℕ) :
    shortcutStep^[2 * q] (9 * (4 ^ q * m) + 2) = 9 * (3 ^ q * m) + 2 := by
  induction q generalizing m with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 2 by omega, iterate_add_apply,
      show 9 * (4 ^ (q + 1) * m) + 2 = 2 + 2 ^ 2 * (9 * (4 ^ q * m)) by
        rw [pow_succ]; ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
      show shortcutSlope 2 2 = 3 by decide,
      show 2 + 3 * (9 * (4 ^ q * m)) = 9 * (4 ^ q * (3 * m)) + 2 by ring,
      ih (3 * m)]
    rw [show (3 : ℕ) ^ q * (3 * m) = 3 ^ (q + 1) * m by rw [pow_succ]; ring]

private theorem hardEven_scaleGap (q : ℕ) :
    54 * 3 ^ (q + 2) + 26 ≤ 32 * 4 ^ (q + 2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h3 : (3 : ℕ) ^ (q + 1 + 2) = 3 ^ (q + 2) * 3 := by
      rw [show q + 1 + 2 = (q + 2) + 1 by omega, pow_succ]
    have h4 : (4 : ℕ) ^ (q + 1 + 2) = 4 ^ (q + 2) * 4 := by
      rw [show q + 1 + 2 = (q + 2) + 1 by omega, pow_succ]
    rw [h3, h4,
      show 54 * ((3 : ℕ) ^ (q + 2) * 3) = 162 * 3 ^ (q + 2) by ring,
      show 32 * ((4 : ℕ) ^ (q + 2) * 4) = 128 * 4 ^ (q + 2) by ring]
    omega

private theorem hardEven_two_halves {v : ℕ} (ho : Odd v) :
    shortcutStep^[2] (2 + 2 * v) = (1 + v) / 2 := by
  have he : Even (2 + 2 * v) := ⟨v + 1, by omega⟩
  have hv : Even (1 + v) := by
    rw [Nat.even_iff]
    have hh := Nat.odd_iff.mp ho
    omega
  rw [show 2 = 1 + 1 by decide, iterate_add_apply, iterate_one]
  have hs : shortcutStep (2 + 2 * v) = 1 + v := by rw [shortcutStep, ite_eq_left he]; omega
  rw [hs, shortcutStep, ite_eq_left hv]

/-- Except at valuation two, an even base in the physical hard branch
would give a unit below the original least escaping start. -/
theorem gapTwo_hardEvenPhysical_modEight {a z : ℕ}
    (hz : z % 27 = 2) (he : Even z) (hrank : 9 * a + 1 = 32 * z)
    (hun : HasUnboundedOrbit (9 * z + 2))
    (hmin : ∀ b : ℕ, 0 < b → b < a → ¬ 3 ∣ b → HasBoundedOrbit b) :
    z % 8 = 4 := by
  have hzp : 0 < z := by omega
  obtain ⟨H, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd hzp.ne'
  have hmod := Nat.odd_iff.mp hm
  have hmp : 0 < m := by omega
  have hH : 0 < H := by
    by_contra! h
    have hh : H = 0 := by omega
    have he' := Nat.even_iff.mp he
    simp [hh] at hfac
    omega
  let q := H / 2
  have h₄ : (4 : ℕ) ^ q = 2 ^ (2 * q) := by rw [pow_mul]; norm_num
  have hnot : ¬ HasBoundedOrbit (9 * z + 2) := (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
  by_cases hpar : H % 2 = 0
  · have hheq : H = 2 * q := by dsimp only [q]; omega
    have hzq : z = 4 ^ q * m := by rwa [hheq, ← h₄] at hfac
    by_cases hq : q = 1
    · norm_num [hq] at hzq
      omega
    have hqq : 2 ≤ q := by omega
    let b := 6 * (3 ^ q * m) + 1
    have hbunit : ¬ 3 ∣ b := by
      dsimp only [b]
      rintro ⟨k, hk⟩
      omega
    have hra : 9 * a + 1 = 32 * (4 ^ q * m) := by rw [hrank, hzq]
    have hgap : 54 * 3 ^ q + 26 ≤ 32 * 4 ^ q := by
      have hh := hardEven_scaleGap (q - 2)
      rwa [Nat.sub_add_cancel hqq] at hh
    have hscale : 54 * (3 ^ q * m) + 26 * m ≤ 32 * (4 ^ q * m) := by
      have hh := Nat.mul_le_mul_right m hgap
      nlinarith
    have hblt : b < a := by dsimp only [b]; omega
    have hbpos : 0 < b := by dsimp only [b]; omega
    have hbpath : shortcutStep^[1] b = 9 * (3 ^ q * m) + 2 := by
      rw [iterate_one, shortcutStep, ite_eq_right]
      · dsimp only [b]
        omega
      · rw [Nat.even_iff]
        dsimp only [b]
        omega
    have hpath : shortcutStep^[2 * q] (9 * z + 2) = 9 * (3 ^ q * m) + 2 := by
      rw [hzq]
      exact shortcut_gapTwo_positiveEvenPeriods q m
    exact False.elim (hnot ((physicalEvenEndpoint hpath).mpr
      ((physicalEvenEndpoint hbpath).mp (hmin b hbpos hblt hbunit))))
  · have hheq : H = 2 * q + 1 := by dsimp only [q]; omega
    have hzq : z = 2 * (4 ^ q * m) := by
      rw [hheq, pow_succ, ← h₄] at hfac
      rw [hfac]
      ring
    let v := 9 * (3 ^ q * m)
    let b := (1 + v) / 2
    have hodd : Odd v := ((by decide : Odd (9 : ℕ))).mul
      (((by decide : Odd (3 : ℕ)).pow).mul hm)
    have hbeq : 2 * b = 1 + v := by
      have hh := Nat.odd_iff.mp hodd
      dsimp only [b]
      omega
    have hbunit : ¬ 3 ∣ b := by
      rintro ⟨k, hk⟩
      dsimp only [v] at hbeq
      omega
    have hra : 9 * a + 1 = 64 * (4 ^ q * m) := by rw [hrank, hzq]; ring
    have hscale : 81 * (3 ^ q * m) + 47 * m ≤ 128 * (4 ^ q * m) := by
      have hpow : (3 : ℕ) ^ q ≤ 4 ^ q := Nat.pow_le_pow_left (by decide) _
      have hh := Nat.mul_le_mul_right m hpow
      have hp : 1 ≤ (3 : ℕ) ^ q := Nat.succ_le_of_lt (by positivity)
      have hhp := Nat.mul_le_mul_right m hp
      nlinarith
    have hblt : b < a := by dsimp only [v] at hbeq; omega
    have hbpos : 0 < b := by
      have hv : 0 < v := by dsimp only [v]; positivity
      omega
    have hp : shortcutStep^[2 * q] (9 * z + 2) = 2 + 2 * v := by
      rw [hzq, show 2 * (4 ^ q * m) = 4 ^ q * (2 * m) by ring,
        shortcut_gapTwo_positiveEvenPeriods]
      dsimp only [v]
      ring
    have hpath : shortcutStep^[2 + 2 * q] (9 * z + 2) = b := by
      rw [iterate_add_apply, hp, hardEven_two_halves hodd]
    exact False.elim (hnot ((physicalEvenEndpoint hpath).mpr (hmin b hbpos hblt hbunit)))

/-- For the actual first-exit witness in the hard ternary branch, the
deepest pure odd predecessor is a unit, and its height fixes the rank. -/
theorem gapTwo_hardEvenFirstExit_modEight {a z j u : ℕ}
    (hz : z % 27 = 2) (he : Even z) (hj : 0 < j)
    (ha : a = 2 ^ (j + 1) * u - 1) (hphase : 3 ^ j * u = 4 * z + 1)
    (hun : HasUnboundedOrbit (9 * z + 2))
    (hmin : ∀ b : ℕ, 0 < b → b < a → ¬ 3 ∣ b → HasBoundedOrbit b) :
    z % 8 = 4 := by
  have hj' : j ≤ 2 := by
    by_contra! h
    have hd : 27 ∣ 4 * z + 1 := by
      rw [← hphase]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℕ) h) u
    have hh := Nat.mod_eq_zero_of_dvd hd
    omega
  let t := (4 * z + 1) / 9
  have ht : 9 * t = 4 * z + 1 := by dsimp only [t]; omega
  have htone : t % 3 = 1 := by omega
  have htp : 0 < t := by omega
  have h₂ : j = 2 := by
    by_contra h
    have h₁ : j = 1 := by omega
    rw [h₁] at ha hphase
    norm_num at ha hphase
    let b := 8 * t - 1
    have hbpos : 0 < b := by dsimp only [b]; omega
    have hblt : b < a := by dsimp only [b]; omega
    have hbunit : ¬ 3 ∣ b := by dsimp only [b]; rintro ⟨k, hk⟩; omega
    have hv : (3 : ℕ) ^ 2 * t % 4 = 1 := by norm_num; omega
    have hpath := (allOddExitTwo_endpoints (j := 2) htp hv).1
    have htz : (3 : ℕ) ^ 2 * t / 4 = z := by norm_num; omega
    rw [htz] at hpath
    have hp : shortcutStep^[3 + 2] b = 9 * z + 2 := hpath
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
      ((physicalEvenEndpoint hp).mp (hmin b hbpos hblt hbunit))
  rw [h₂] at ha hphase
  norm_num at ha hphase
  exact gapTwo_hardEvenPhysical_modEight hz he (by omega) hun hmin

#print axioms shortcut_gapTwo_positiveEvenPeriods
#print axioms gapTwo_hardEvenPhysical_modEight
#print axioms gapTwo_hardEvenFirstExit_modEight

end CollatzConjecture
