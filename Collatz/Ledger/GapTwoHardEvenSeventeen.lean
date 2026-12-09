import Collatz.Ledger.SignedSeventeenCycleTransfer

/-! A deep minus-seventeen exit gives a rank-preserving smaller visitor
on the remaining hard even first-exit family. -/

namespace CollatzConjecture

open Function

private theorem hardEvenSeventeen_endpoint {t x y : ℕ} (h : shortcutStep^[t] x = y) :
    HasBoundedOrbit x ↔ HasBoundedOrbit y :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := t) (u := 0)
    (by simpa only [iterate_zero, id_eq] using h)

private theorem hardEvenSeventeen_fiveRatio {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ x t, 0 < x ∧ ¬ 3 ∣ x ∧ 16 * (x + 5) ≤ 9 * (2 ^ (11 * n) * m) ∧
      shortcutStep^[t] x = 2 * (3 ^ (7 * n - 2) * m) - 5 := by
  let j := (7 * n - 3) / 2
  let r := 7 * n - 2 - 2 * j
  let P := 2 ^ (3 * j) * m
  let B := 3 ^ r
  let x := 2 * (B * P) - 5
  have hj : 0 < j := by dsimp [j]; omega
  have hr : 1 ≤ r ∧ r ≤ 2 := by dsimp [r, j]; omega
  have hgrade : 2 * j + r = 7 * n - 2 := by dsimp [r, j]; omega
  have hclock : 3 * j + 5 ≤ 11 * n := by dsimp [j]; omega
  have hlo : 3 ≤ B := by
    change (3 : ℕ) ^ 1 ≤ 3 ^ r
    exact Nat.pow_le_pow_right (by decide) hr.1
  have hhi : B ≤ 9 := by
    change (3 : ℕ) ^ r ≤ 3 ^ 2
    exact Nat.pow_le_pow_right (by decide) hr.2
  have hP : 0 < P := by dsimp only [P]; positivity
  have hxlo := Nat.mul_le_mul_right P hlo
  have hxpos : 0 < x := by dsimp only [x]; omega
  have hxf : x + 5 = 2 * (B * P) := by dsimp only [x]; omega
  have hBdiv : 3 ∣ B := by
    change (3 : ℕ) ^ 1 ∣ 3 ^ r
    exact pow_dvd_pow 3 hr.1
  have hxunit : ¬ 3 ∣ x := by
    have hbd : 3 ∣ B * P := dvd_mul_of_dvd_left hBdiv P
    obtain ⟨q, hq⟩ := hbd
    rintro ⟨k, hk⟩
    omega
  have hpow : 32 * P ≤ 2 ^ (11 * n) * m := by
    calc
      _ = 2 ^ (3 * j + 5) * m := by dsimp only [P]; rw [pow_add]; norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) hclock)
  have hxsize : 16 * (x + 5) ≤ 9 * (2 ^ (11 * n) * m) := by
    rw [hxf]
    have hprod := Nat.mul_le_mul_right P hhi
    omega
  have hxp : x = 2 ^ (3 * j) * (2 * B * m) - 5 := by
    dsimp only [x, P]
    rw [show 2 * (B * (2 ^ (3 * j) * m)) = 2 ^ (3 * j) * (2 * B * m) by ring]
  have hv : 3 ^ (2 * j) * (2 * B * m) = 2 * (3 ^ (7 * n - 2) * m) := by
    dsimp only [B]
    rw [← hgrade, pow_add]
    ring
  refine ⟨x, 3 * j, hxpos, hxunit, hxsize, ?_⟩
  rw [hxp, shortcut_signedFive_periods_of_positive hj (by positivity), hv]

/-- The minus-five visitor at a deep minus-seventeen exit costs at most
nine sixteenths of the original shifted height. -/
theorem signedSeventeen_cycleTransfer_smallerUnitMerger_ratio {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hgate : (3 ^ (7 * n) * m) % 8 = 1) :
    ∃ x t, 0 < x ∧ ¬ 3 ∣ x ∧ 16 * (x + 5) ≤ 9 * (2 ^ (11 * n) * m) ∧
      shortcutStep^[11 * n + 3] (2 ^ (11 * n) * m - 17) = shortcutStep^[t] x := by
  let V := 3 ^ (7 * n - 2) * m
  let k := V / 8 - 1
  have hN : 3 ^ (7 * n) * m = 9 * V := by
    dsimp only [V]
    rw [show 7 * n = (7 * n - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hVmod : V % 8 = 1 := by rw [hN] at hgate; omega
  have hVlarge : 1 < V := by
    have hp : (3 : ℕ) ^ 1 ≤ 3 ^ (7 * n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_right m hp
    dsimp only [V]
    norm_num at hmul
    omega
  have hV : V = 9 + 8 * k := by dsimp only [k]; omega
  have hOldStart : 3 ^ (7 * n) * m - 17 = 64 + 72 * k := by rw [hN, hV]; omega
  have hSideStart : 2 * V - 5 = 13 + 16 * k := by rw [hV]; omega
  obtain ⟨x, t, hx, hunit, hsize, hside⟩ := hardEvenSeventeen_fiveRatio hn hm
  change shortcutStep^[t] x = 2 * V - 5 at hside
  have hold : shortcutStep^[11 * n] (2 ^ (11 * n) * m - 17) = 64 + 72 * k := by
    rw [← hOldStart, pow_mul, pow_mul, show (2 : ℕ) ^ 11 = 2048 by decide,
      show (3 : ℕ) ^ 7 = 2187 by decide]
    exact shortcutIterate_minusSeventeenBlocks n m hm
  obtain ⟨hL, hR⟩ := shortcut_signedSeventeen_cycleTransfer_checkpoints k
  refine ⟨x, 4 + t, hx, hunit, hsize, ?_⟩
  rw [Nat.add_comm (11 * n) 3, iterate_add_apply, hold, hL,
    iterate_add_apply, hside, hSideStart, hR]

private theorem hardEvenSeventeen_prefix {m R : ℕ} (hR : 0 < R)
    (hshape : m + 1 = 2 ^ 10 * R) :
    shortcutStep^[10] (27 * m + 2) = 3 ^ 9 * R - 17 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  have hinit : 27 * m + 2 = 27623 + 2 ^ 10 * (27 * k) := by norm_num at *; omega
  rw [hinit, shortcutIterate_add_pow, show shortcutStep^[10] 27623 = 19666 by decide,
    show shortcutSlope 10 27623 = 729 by decide]
  norm_num
  omega

private theorem hardEvenSeventeen_rankCmp {a m x : ℕ}
    (_hm : 2 ≤ m) (hrank : 9 * a + 1 = 128 * m)
    (hlim : 16384 * (x + 5) ≤ 177147 * (m + 1)) : x < a := by
  have hsimple : x + 5 ≤ 11 * (m + 1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16384)
    exact hlim.trans (by
      rw [show 16384 * (11 * (m + 1)) = 180224 * (m + 1) by ring]
      exact Nat.mul_le_mul_right _ (by decide))
  clear hlim
  omega

/-- The hard even first-exit witness cannot pass through a complete
minus-seventeen replay and leave with at least three halvings. -/
theorem gapTwo_hardEvenSeventeen_deepExit {a m n M : ℕ}
    (hn : 0 < n) (hM : 0 < M) (hrank : 9 * a + 1 = 128 * m)
    (hshift : m + 1 = 2 ^ (10 + 11 * n) * M)
    (hgate : (3 ^ (7 * n + 9) * M) % 8 = 1)
    (hmin : ∀ b : ℕ, 0 < b → b < a → ¬ 3 ∣ b → HasBoundedOrbit b) :
    ¬ HasUnboundedOrbit (36 * m + 2) := by
  intro hun
  let R := 2 ^ (11 * n) * M
  have hR : 0 < R := by dsimp only [R]; positivity
  have hshape : m + 1 = 2 ^ 10 * R := by rw [hshift, pow_add]; dsimp only [R]; ring
  have hgate' : (3 ^ (7 * n) * (3 ^ 9 * M)) % 8 = 1 := by
    rw [← Nat.mul_assoc, ← pow_add]
    exact hgate
  obtain ⟨x, t, hx, hunit, hsize, hmerger⟩ :=
    signedSeventeen_cycleTransfer_smallerUnitMerger_ratio hn
      (by positivity : 0 < 3 ^ 9 * M) hgate'
  have hlim : 16384 * (x + 5) ≤ 177147 * (m + 1) := by
    calc
      _ = 1024 * (16 * (x + 5)) := by ring
      _ ≤ 1024 * (9 * (2 ^ (11 * n) * (3 ^ 9 * M))) := Nat.mul_le_mul_left _ hsize
      _ = _ := by rw [hshape]; dsimp only [R]; norm_num; ring
  have hm : 2 ≤ m := by
    have hh := Nat.mul_le_mul_left 1024 (Nat.succ_le_of_lt hR)
    norm_num at hshape hh
    omega
  have hxlt : x < a := hardEvenSeventeen_rankCmp hm hrank hlim
  have hpre : shortcutStep^[10] (27 * m + 2) = 2 ^ (11 * n) * (3 ^ 9 * M) - 17 := by
    rw [hardEvenSeventeen_prefix hR hshape]
    dsimp only [R]
    rw [show 3 ^ 9 * (2 ^ (11 * n) * M) = 2 ^ (11 * n) * (3 ^ 9 * M) by ring]
  have hfirst : shortcutStep^[2] (36 * m + 2) = 27 * m + 2 := by
    rw [show 36 * m + 2 = 2 + 2 ^ 2 * (9 * m) by ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
      show shortcutSlope 2 2 = 3 by decide]
    ring
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hardEvenSeventeen_endpoint hfirst).mpr ((hardEvenSeventeen_endpoint hpre).mpr
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hmerger).mpr (hmin x hx hxlt hunit))))

#print axioms signedSeventeen_cycleTransfer_smallerUnitMerger_ratio
#print axioms gapTwo_hardEvenSeventeen_deepExit

end CollatzConjecture
