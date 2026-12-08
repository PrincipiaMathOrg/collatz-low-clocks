import Collatz.Ledger.AllOddExitSwitch
import Collatz.Ledger.SignedSeventeenCycleTransfer
import Collatz.Ledger.SignedSeventeenShallowExit

/-! The two shallow minus-seventeen exits reduce to the same affine
boundedness transfer as the first gap-two exit from a least unbounded unit. -/

namespace CollatzConjecture

open Function

private theorem signedContrast_bounded_iff {a b j : ℕ} (h : shortcutStep^[j] a = b) :
    HasBoundedOrbit a ↔ HasBoundedOrbit b :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0) (by simpa using h)

/-- This affine form of the gap-two comparison is sufficient for
absence of divergence on all positive starts. -/
theorem noDivergentOrbit_iff_nineMulAddTwo_bounded : NoDivergentOrbit ↔
    ∀ z : ℕ, z % 3 = 2 → HasBoundedOrbit z → HasBoundedOrbit (9 * z + 2) := by
  rw [noDivergentOrbit_iff_adjacent_bounded]
  constructor
  · intro h z hz hb
    obtain ⟨hleft, hright⟩ := allOddExitTwo_adjacent z
    exact (signedContrast_bounded_iff hright).1
      (h z hz ((signedContrast_bounded_iff hleft).2 hb))
  · intro h z hz hb
    obtain ⟨hleft, hright⟩ := allOddExitTwo_adjacent z
    exact (signedContrast_bounded_iff hright).2
      (h z hz ((signedContrast_bounded_iff hleft).1 hb))

private theorem signedContrast_oddRun (l u : ℕ) (hu : 0 < u) :
    shortcutStep^[l] (2 ^ l * u - 1) = 3 ^ l * u - 1 := by
  have hp : 0 < 2 ^ l * u := by positivity
  have hh : 2 ^ l * u - 1 + 1 = 2 ^ l * u := Nat.sub_add_cancel hp
  have hodd : AllOddShortcutPrefix l (2 ^ l * u - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hh]; exact dvd_mul_right _ _)
  have he := shortcutIterate_add_one_of_allOdd hodd
  rw [hh, show 3 ^ l * (2 ^ l * u) = 2 ^ l * (3 ^ l * u) by ring] at he
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ l) he
  omega

/-- A bounded state and an unbounded state three times it plus two
can persist through their pure odd prefixes only by reaching a
failure of the nine-times-plus-two boundedness transfer. -/
theorem shortcut_threeMulAddTwo_contrast {l u : ℕ} (hu : Odd u)
    (hmod : (3 ^ l * u - 1) % 3 = 2)
    (hb : HasBoundedOrbit (2 ^ l * u - 1))
    (hun : HasUnboundedOrbit (3 * (2 ^ l * u - 1) + 2)) :
    ∃ z, 3 ^ l * u - 1 = 4 * z ∧ z % 3 = 2 ∧
      HasBoundedOrbit z ∧ HasUnboundedOrbit (9 * z + 2) := by
  let r := 3 ^ l * u - 1
  have hpos : 0 < u := by have h := Nat.odd_iff.mp hu; omega
  have hleft : shortcutStep^[l] (2 ^ l * u - 1) = r :=
    signedContrast_oddRun _ _ hpos
  have hright : shortcutStep^[l] (3 * (2 ^ l * u - 1) + 2) = 3 * r + 2 := by
    have ha : 0 < 2 ^ l * u := by positivity
    have hb' : 0 < 3 ^ l * u := by positivity
    rw [show 3 * (2 ^ l * u - 1) + 2 = 2 ^ l * (3 * u) - 1 by
      rw [show 2 ^ l * (3 * u) = 3 * (2 ^ l * u) by ring]; omega,
      signedContrast_oddRun _ _ (by omega : 0 < 3 * u),
      show 3 ^ l * (3 * u) = 3 * (3 ^ l * u) by ring]
    dsimp only [r]
    omega
  have hl := (signedContrast_bounded_iff hleft).1 hb
  have hr : ¬ HasBoundedOrbit (3 * r + 2) := fun h =>
    (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun ((signedContrast_bounded_iff hright).2 h)
  have he : r % 2 = 0 := by
    have hodd := Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow.mul hu : Odd (3 ^ l * u))
    dsimp only [r]
    omega
  let z := r / 4
  have hzero : r = 4 * z := by
    by_contra! h
    have hform : r = 2 + 4 * z := by dsimp only [z] at *; omega
    have hhit₁ : shortcutStep^[2] r = 3 * z + 2 := by
      rw [hform, show 2 + 4 * z = 2 + 2 ^ 2 * z by norm_num, shortcutIterate_add_pow,
        show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
      omega
    have hhit₂ : shortcutStep^[2] (3 * r + 2) = 3 * z + 2 := by
      rw [show 3 * r + 2 = 2 ^ 2 * (3 * z + 2) by norm_num; omega]
      exact shortcutFork_halvings 2 _
    exact hr ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (hhit₁.trans hhit₂.symm)).1 hl)
  have hz : shortcutStep^[2] r = z := by
    rw [show r = 2 ^ 2 * z by norm_num; exact hzero]
    exact shortcutFork_halvings 2 z
  have hfar : shortcutStep^[2] (3 * r + 2) = 9 * z + 2 := by
    rw [show 3 * r + 2 = 2 + 2 ^ 2 * (3 * z) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
      show shortcutSlope 2 2 = 3 by decide]
    omega
  change r % 3 = 2 at hmod
  refine ⟨z, hzero, by omega, (signedContrast_bounded_iff hz).1 hl, ?_⟩
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).2
    (fun h => hr ((signedContrast_bounded_iff hfar).2 h))

/-- Taking one further odd step in the existing minus-five ancestry
gives the signed minus-seven comparison checkpoint. -/
theorem signedSeventeen_minusSevenCheckpoint {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ x t, 0 < x ∧ ¬ 3 ∣ x ∧ x < 2 ^ (11 * n) * m - 17 ∧
      shortcutStep^[t] x = 3 ^ (7 * n - 1) * m - 7 := by
  obtain ⟨x, t, hx, _, hunit, hlt, hhit⟩ := signedSeventeen_minusFiveCheckpoint hn hm
  let V := 3 ^ (7 * n - 2) * m
  change shortcutStep^[t] x = 2 * V - 5 at hhit
  have hp : 3 ≤ V := by
    have hpow : (3 : ℕ) ^ 1 ≤ 3 ^ (7 * n - 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_left 3 hm).trans (Nat.mul_le_mul_right m hpow)
  have hodd : Odd (2 * V - 5) := by rw [Nat.odd_iff]; omega
  have hstep : shortcutStep (2 * V - 5) = 3 * V - 7 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    omega
  have hV : 3 ^ (7 * n - 1) * m = 3 * V := calc
    _ = 3 ^ ((7 * n - 2) + 1) * m := congrArg (fun e : ℕ => (3 : ℕ) ^ e * m) (by omega)
    _ = _ := by dsimp only [V]; rw [pow_succ (3 : ℕ) (7 * n - 2)]; ring
  refine ⟨x, 1 + t, hx, hunit, hlt, ?_⟩
  rw [iterate_add_apply, iterate_one, hhit, hstep, hV]

/-- The new comparison on a one-halving exit supplies the bounded
member three times the old comparison parameter minus one. -/
theorem signedSeventeen_oneHalving_threeContrast {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hgate : (3 ^ (7 * n) * m) % 4 = 3)
    (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    ∃ k > 0, 3 ^ (7 * n) * m = 15 + 12 * k ∧
      HasBoundedOrbit k ∧ HasBoundedOrbit (3 * k - 1) ∧
      HasUnboundedOrbit (3 * (3 * k - 1) + 2) := by
  obtain ⟨k, hk, hN, hb, hun'⟩ := signedSeventeen_oneHalving_contrast hn hm hgate hun hmin
  let s := 3 ^ (7 * n - 1) * m
  have hS : 3 ^ (7 * n) * m = 3 * s := calc
    _ = 3 ^ ((7 * n - 1) + 1) * m := congrArg (fun e : ℕ => (3 : ℕ) ^ e * m) (by omega)
    _ = _ := by dsimp only [s]; rw [pow_succ (3 : ℕ) (7 * n - 1)]; ring
  have hs : s = 5 + 4 * k := by omega
  obtain ⟨x, t, hx, hunit, hlt, hhit⟩ := signedSeventeen_minusSevenCheckpoint hn hm
  change shortcutStep^[t] x = s - 7 at hhit
  have hside : shortcutStep^[2] (s - 7) = 3 * k - 1 := by
    have hform : s - 7 = 2 ^ 1 * (2 * k - 1) := by norm_num; omega
    have hodd : Odd (2 * k - 1) := by rw [Nat.odd_iff]; omega
    rw [hform, show 2 = 1 + 1 by decide, iterate_add_apply, shortcutFork_halvings,
      iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    omega
  have he : shortcutStep^[2 + t] x = 3 * k - 1 := by rw [iterate_add_apply, hhit, hside]
  refine ⟨k, hk, hN, hb, (signedContrast_bounded_iff he).1 (hmin x hx hlt hunit), ?_⟩
  rwa [show 3 * (3 * k - 1) + 2 = 9 * k - 1 by omega]

/-- Normalize the first even state of the one-halving comparison. Its
residue must be zero rather than two modulo four, and the surviving
case carries the same contrast as the first gap-two exit. -/
theorem signedSeventeen_oneHalving_commonContrast {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hgate : (3 ^ (7 * n) * m) % 4 = 3)
    (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    ∃ l u z, Odd u ∧ 3 ^ (7 * n) * m = 15 + 12 * (2 ^ l * u) ∧
      3 ^ (l + 1) * u - 1 = 4 * z ∧ z % 3 = 2 ∧ HasBoundedOrbit u ∧
      HasBoundedOrbit z ∧ HasUnboundedOrbit (9 * z + 2) := by
  obtain ⟨k, hk, hN, hb, hside, hold⟩ :=
    signedSeventeen_oneHalving_threeContrast hn hm hgate hun hmin
  obtain ⟨l, u, hu, hkform⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hsmall : shortcutStep^[l] k = u := by rw [hkform, shortcutFork_halvings]
  have hshape : 2 ^ l * (3 * u) - 1 = 3 * k - 1 := by rw [hkform]; ring_nf
  have hval : 3 ^ l * (3 * u) = 3 * (3 ^ l * u) := by ring
  have hp : 0 < 3 ^ l * u := by
    have hu' : 0 < u := by have h := Nat.odd_iff.mp hu; omega
    positivity
  have hmod : (3 ^ l * (3 * u) - 1) % 3 = 2 := by rw [hval]; omega
  obtain ⟨z, hz, hmz, hbz, hunz⟩ := shortcut_threeMulAddTwo_contrast
    ((show Odd (3 : ℕ) by decide).mul hu) hmod (by rwa [hshape]) (by rwa [hshape])
  have hval' : 3 ^ (l + 1) * u = 3 ^ l * (3 * u) := by rw [pow_succ]; ring
  exact ⟨l, u, z, hu, hN.trans (by rw [hkform]), hval' ▸ hz, hmz,
    (signedContrast_bounded_iff hsmall).1 hb, hbz, hunz⟩

/-- A two-halving exit already gives a failure of the same
nine-times-plus-two transfer, with an additional bounded label. -/
theorem signedSeventeen_twoHalvings_commonContrast {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hgate : (3 ^ (7 * n) * m) % 8 = 5)
    (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    ∃ k, 3 ^ (7 * n) * m = 21 + 24 * k ∧ k % 3 = 1 ∧
      HasBoundedOrbit k ∧ HasBoundedOrbit (3 * k + 1) ∧ HasUnboundedOrbit (9 * k + 2) := by
  let s := 3 ^ (7 * n - 1) * m
  have hS : 3 ^ (7 * n) * m = 3 * s := calc
    _ = 3 ^ ((7 * n - 1) + 1) * m := congrArg (fun e : ℕ => (3 : ℕ) ^ e * m) (by omega)
    _ = _ := by dsimp only [s]; rw [pow_succ (3 : ℕ) (7 * n - 1)]; ring
  have hmod : s % 8 = 7 := by rw [hS] at hgate; omega
  let k := s / 8
  have hs : s = 7 + 8 * k := by dsimp only [k]; omega
  have hdvd : 3 ∣ s := by
    have hp : (3 : ℕ) ^ 1 ∣ 3 ^ (7 * n - 1) := Nat.pow_dvd_pow 3 (by omega)
    change 3 ∣ 3 ^ (7 * n - 1) * m
    exact (by simpa only [pow_one] using hp : 3 ∣ 3 ^ (7 * n - 1)).trans (dvd_mul_right _ _)
  obtain ⟨x, t, hx, hunit, hlt, hhit⟩ := signedSeventeen_minusSevenCheckpoint hn hm
  change shortcutStep^[t] x = s - 7 at hhit
  have hside : shortcutStep^[3 + t] x = k := by
    rw [iterate_add_apply, hhit, show s - 7 = 2 ^ 3 * k by norm_num; omega]
    exact shortcutFork_halvings 3 k
  obtain ⟨p, hpOdd, hP, hpBound, hpUn⟩ := signedSeventeen_twoHalvings_contrast hn hm hgate hun hmin
  have hp : p = 1 + 6 * k := by omega
  have hSmall : shortcutStep^[1] (p + 1) = 3 * k + 1 := by
    rw [show p + 1 = 2 ^ 1 * (3 * k + 1) by norm_num; omega]
    exact shortcutFork_halvings 1 _
  have hBig : shortcutStep^[1] p = 9 * k + 2 := by
    rw [iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hpOdd), hp]
    omega
  refine ⟨k, by omega, ?_, (signedContrast_bounded_iff hside).1 (hmin x hx hlt hunit),
    (signedContrast_bounded_iff hSmall).1 hpBound, ?_⟩
  · obtain ⟨q, hq⟩ := hdvd
    omega
  · exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).2 fun h =>
      (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hpUn
        ((signedContrast_bounded_iff hBig).2 h)

#print axioms noDivergentOrbit_iff_nineMulAddTwo_bounded
#print axioms shortcut_threeMulAddTwo_contrast
#print axioms signedSeventeen_minusSevenCheckpoint
#print axioms signedSeventeen_oneHalving_threeContrast
#print axioms signedSeventeen_oneHalving_commonContrast
#print axioms signedSeventeen_twoHalvings_commonContrast

end CollatzConjecture
