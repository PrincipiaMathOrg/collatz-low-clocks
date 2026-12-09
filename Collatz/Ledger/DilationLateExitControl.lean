import Collatz.Ledger.ShortcutForkFirstContact
import Collatz.Ledger.ProtectedShortcutClocks

/-! # Distinct multiplicative first landings with a common finite last exit -/

namespace CollatzConjecture.DilationReturns

open Function

/-- Place two odd inputs so that the first landing records the position of
the second. All such placements end at `z` at the same clock. -/
theorem relocatedOdd_firstLanding {h k c x p z : ℕ}
    (hc : 2 ≤ c) (hck : c ≤ k) (hkh : k ≤ h) (hz : 3 ≤ z) (hx : Odd x)
    (hstart : 3 * x + 1 = 2 ^ (k + 1) * p)
    (hfinish : 3 * p + 1 = 2 ^ (h - k + 1) * z) :
    let Y := 2 ^ (h - c) * z
    let y := shortcutStep^[c + 1] x
    (∀ j < c + 1, Y ≤ shortcutStep^[j] x) ∧ y < Y ∧
    3 * y + 2 ^ (k - c) = 2 * Y ∧ shortcutStep^[h + 2] x = z := by
  let Y := 2 ^ (h - c) * z
  let y := shortcutStep^[c + 1] x
  have hy : y = 2 ^ (k - c) * p := shortcutOddParent_suffix_height hx hstart hck
  have hsum : 3 * y + 2 ^ (k - c) = 2 * Y := by
    calc
      _ = 2 ^ (k - c) * (3 * p + 1) := by rw [hy]; ring
      _ = _ := by
        rw [hfinish, ← mul_assoc, ← pow_add, show k - c + (h - k + 1) = h - c + 1 by omega]
        dsimp only [Y]
        rw [pow_succ]
        ring
  have hsmallPow : (2 : ℕ) ^ (k - c) ≤ 2 ^ (h - c) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hsmall : 3 * (2 : ℕ) ^ (k - c) ≤ Y := by
    simpa only [mul_comm 3] using Nat.mul_le_mul hsmallPow hz
  have hY : 0 < Y := Nat.mul_pos (by positivity) (by omega)
  have hbelow : y < Y := by omega
  have hhalf : Y < 2 * y := by omega
  have hfirst : ∀ j < c + 1, Y ≤ shortcutStep^[j] x := by
    intro j hj
    cases j with
    | zero =>
      have hscaled : 2 ^ (c + 1) * y = 3 * x + 1 := by
        rw [hy, ← mul_assoc, ← pow_add, show c + 1 + (k - c) = k + 1 by omega, ← hstart]
      have height : 8 * y ≤ 2 ^ (c + 1) * y :=
        Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ c + 1))
      simpa using (show Y ≤ x by omega)
    | succ j =>
      have hpow : (2 : ℕ) ^ (k - c + 1) ≤ 2 ^ (k - j) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have htwo : 2 * y ≤ 2 ^ (k - j) * p := by
        rw [hy]
        simpa only [pow_succ', mul_assoc] using Nat.mul_le_mul_right p hpow
      rw [shortcutOddParent_suffix_height hx hstart (by omega : j ≤ k)]
      omega
  have hp : Odd p := by
    rw [pow_succ', mul_assoc] at hfinish
    exact Nat.odd_iff.mpr (by omega)
  have hxhit : shortcutStep^[k + 1] x = p := by
    simpa using shortcutOddParent_suffix_height hx hstart (j := k) le_rfl
  have hphit : shortcutStep^[h - k + 1] p = z := by
    simpa using shortcutOddParent_suffix_height hp hfinish (j := h - k) le_rfl
  refine ⟨hfirst, hbelow, hsum, ?_⟩
  rw [show h + 2 = (h - k + 1) + (k + 1) by omega, iterate_add_apply, hxhit, hphit]

/-- A lift of the signed trajectory from `-3` reaches a growing odd run.
For at least the displayed suffix of the finite clock it stays above the
cutoff `2 ^ d * z`. -/
theorem liftedMinusThree_high_suffix {R d : ℕ} (hR : 2 * (d + 2) ≤ R) :
    let z := 136 * 2 ^ R - 3
    let Y := 2 ^ d * z
    (∀ j, 2 * (d + 2) + 3 ≤ j → j ≤ R + 3 → Y < shortcutStep^[j] z) ∧
    shortcutStep^[R + 3] z + 1 = 51 * 3 ^ R := by
  let z := 136 * 2 ^ R - 3
  let w := 51 * 2 ^ R - 1
  let Y := 2 ^ d * z
  let s := 2 * (d + 2)
  have hpow : 0 < (2 : ℕ) ^ R := by positivity
  have hz : Odd z := Nat.odd_iff.mpr (by dsimp only [z]; omega)
  have hz3 : shortcutStep^[3] z = w := by
    have heq : 3 * z + 1 = 2 ^ (2 + 1) * w := by
      dsimp only [z, w]
      norm_num
      omega
    simpa using shortcutOddParent_suffix_height hz heq (j := 2) le_rfl
  have hw : w + 1 = 51 * 2 ^ R := by dsimp only [w]; omega
  have hodd : AllOddShortcutPrefix R w :=
    allOddShortcutPrefix_of_dvd_add_one ⟨51, by rw [hw, mul_comm]⟩
  have hstate (j : ℕ) (hj : j ≤ R) :
      shortcutStep^[j] w + 1 = 3 ^ j * (51 * 2 ^ (R - j)) := by
    apply Nat.mul_left_cancel (by positivity : 0 < (2 : ℕ) ^ j)
    rw [shortcutIterate_add_one_of_allOdd (fun i hi => hodd i (by omega)), hw]
    rw [show (2 : ℕ) ^ R = 2 ^ j * 2 ^ (R - j) by rw [← pow_add, Nat.add_sub_of_le hj]]
    ring
  have hlarge : Y < shortcutStep^[s] w := by
    have hpowCompare : (2 : ℕ) ^ (d + 2) * 2 ^ s ≤ 3 ^ s := by
      calc
        _ = (8 : ℕ) ^ (d + 2) := by
          rw [← pow_add]
          change (2 : ℕ) ^ (d + 2 + 2 * (d + 2)) = _
          rw [show d + 2 + 2 * (d + 2) = 3 * (d + 2) by omega, pow_mul]
          rfl
        _ ≤ (9 : ℕ) ^ (d + 2) := Nat.pow_le_pow_left (by decide) _
        _ = _ := by
          dsimp only [s]
          rw [pow_mul]
          rfl
    have hcompare := Nat.mul_le_mul_right (51 * 2 ^ (R - s)) hpowCompare
    rw [hstate s hR |>.symm] at hcompare
    have hleft : (2 : ℕ) ^ (d + 2) * 2 ^ s * (51 * 2 ^ (R - s)) = 204 * 2 ^ d * 2 ^ R := by
      rw [pow_add (2 : ℕ) d 2]
      norm_num
      calc
        _ = 204 * 2 ^ d * (2 ^ s * 2 ^ (R - s)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hR]
    rw [hleft] at hcompare
    have hYle : Y ≤ 136 * 2 ^ d * 2 ^ R := by
      calc
        _ ≤ 2 ^ d * (136 * 2 ^ R) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ = _ := by ring
    have hunit : 1 ≤ (2 : ℕ) ^ d * 2 ^ R := Nat.succ_le_of_lt (by positivity)
    nlinarith only [hcompare, hYle, hunit]
  refine ⟨?_, ?_⟩
  · intro j hj hj'
    have htail : AllOddShortcutPrefix (j - 3 - s) (shortcutStep^[s] w) := by
      intro i hi
      rw [← iterate_add_apply]
      exact hodd (i + s) (by omega)
    have hmono := le_shortcutIterate_of_allOdd htail
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : s ≤ j - 3)] at hmono
    rw [show j = j - 3 + 3 by omega, iterate_add_apply, hz3]
    exact hlarge.trans_le hmono
  · rw [iterate_add_apply, hz3, hstate R le_rfl]
    simp [Nat.mul_comm]

private def geometricFactor (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => q * geometricFactor q j + 1

private theorem geometricFactor_spec {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (q - 1) * geometricFactor q j + 1 = q ^ j := by
  induction j with
  | zero => simp [geometricFactor]
  | succ j ih =>
    rw [geometricFactor]
    calc
      _ = q * ((q - 1) * geometricFactor q j) + (q - 1 + 1) := by ring
      _ = q * ((q - 1) * geometricFactor q j + 1) := by rw [Nat.sub_add_cancel hq]; ring
      _ = _ := by rw [ih, pow_succ']

private theorem geometricFactor_mono {q : ℕ} (hq : 1 ≤ q) : Monotone (geometricFactor q) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [geometricFactor]
  have h := Nat.mul_le_mul_right (geometricFactor q j) hq
  omega

private theorem geometricFactor_mod_three {q : ℕ} (hq : q % 3 = 1) (j : ℕ) :
    geometricFactor q j % 3 = j % 3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [geometricFactor, Nat.add_mod, Nat.mul_mod, hq, one_mul, ih]
    omega

private theorem last_low_until (f : ℕ → ℕ) {z Y : ℕ} (hz : z ≤ Y) (H : ℕ) :
    ∃ j ≤ H, f^[j] z ≤ Y ∧ ∀ i, j < i → i ≤ H → Y < f^[i] z := by
  induction H with
  | zero => exact ⟨0, le_rfl, by simpa using hz, fun i h₁ h₂ => by omega⟩
  | succ H ih =>
    by_cases h : f^[H + 1] z ≤ Y
    · exact ⟨H + 1, le_rfl, h, fun i h₁ h₂ => by omega⟩
    · obtain ⟨j, hj, hjY, hhigh⟩ := ih
      refine ⟨j, by omega, hjY, fun i h₁ h₂ => ?_⟩
      by_cases hi : i ≤ H
      · exact hhigh i h₁ hi
      · rwa [show i = H + 1 by omega, ← not_le]

/-- The bases of these controls exist cofinally, by the recurrence for
the normalized geometric sum with ratio 64. -/
theorem exists_lateExit_control_base (v : ℕ) :
    ∃ n, v < n ∧ 9 * n + 1 = 2 ^ (6 * (v + 1)) := by
  induction v with
  | zero => exact ⟨7, by decide, by decide⟩
  | succ v ih =>
    obtain ⟨n, hn, he⟩ := ih
    refine ⟨64 * n + 7, by omega, ?_⟩
    have hnext : 6 * (v + 1 + 1) = 6 * (v + 1) + 6 := by omega
    calc
      _ = (9 * n + 1) * 64 := by ring
      _ = _ := by rw [he, hnext, pow_add]; rfl

/-- Arbitrarily many comparable multipliers of a large base have distinct
first landings but one common finite last exit. The shared continuation
stays above the cutoff for at least `r * (3 * m)` further clocks. -/
theorem many_firstLandings_share_lateExit {r n m : ℕ} (hr : 6 ≤ r) (hm : 0 < m)
    (hbase : 9 * n + 1 = 2 ^ r) :
    ∃ (M Y z last stop : ℕ) (multiplier : Fin m → ℕ),
      0 < M ∧
      (∀ i, M ≤ multiplier i ∧ multiplier i ≤ 2 * M ∧ (multiplier i).Coprime 6) ∧
      (∀ i, (∀ j < r + 1, Y ≤ shortcutStep^[j] (multiplier i * n)) ∧
        shortcutStep^[r + 1] (multiplier i * n) < Y ∧
        shortcutStep^[r * (3 * m) + 2] (multiplier i * n) = z) ∧
      Injective (fun i => shortcutStep^[r + 1] (multiplier i * n)) ∧
      z ≤ Y ∧ last + r * (3 * m) ≤ stop ∧ shortcutStep^[last] z ≤ Y ∧
      (∀ j, last < j → j ≤ stop → Y < shortcutStep^[j] z) := by
  let q := 2 ^ r
  let L := 3 * m
  let J := 3 * L + 1
  let h := r * L
  let d := h - r
  let R := r * J - 5
  let z := 136 * 2 ^ R - 3
  let Y := 2 ^ d * z
  let G := geometricFactor q
  let M := 16 * G (J + L)
  let position (i : Fin m) := 3 * (i.val + 1)
  let multiplier (i : Fin m) := 17 * G (J + L) - (12 * G L + 2 * G (position i))
  have he : 9 * n + 1 = q := hbase
  have hq : 64 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hq₂ : q % 2 = 0 := by
    change (2 ^ r) % 2 = 0
    rw [show r = (r - 1) + 1 by omega, pow_succ']
    omega
  have hq₃ : q % 3 = 1 := by omega
  have hnOdd : Odd n := Nat.odd_iff.mpr (by omega)
  have hq₁ : 1 ≤ q := by omega
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have hJ : 1 ≤ J := by dsimp only [J]; omega
  have hindex (i : Fin m) : 1 ≤ position i ∧ position i ≤ L := by
    have hi := i.isLt
    dsimp only [position, L]
    omega
  have hlargeG : 14 * G L ≤ G (J + L) := by
    calc
      _ ≤ q * G L + 1 := by
        have hh := Nat.mul_le_mul_right (G L) (by omega : 14 ≤ q)
        omega
      _ = G (L + 1) := rfl
      _ ≤ _ := geometricFactor_mono hq₁ (by omega)
  have hposG : 0 < G (J + L) := by
    have hh : G 1 ≤ G (J + L) := geometricFactor_mono hq₁ (by omega)
    have hone : G 1 = 1 := by simp [G, geometricFactor]
    omega
  have hparG : G (J + L) % 2 = 1 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J + L ≠ 0)
    dsimp only [G]
    rw [hs, geometricFactor, Nat.add_mod, Nat.mul_mod, hq₂]
    simp
  have ha (i : Fin m) : multiplier i + (12 * G L + 2 * G (position i)) = 17 * G (J + L) := by
    have hh : G (position i) ≤ G L := geometricFactor_mono hq₁ (hindex i).2
    dsimp only [multiplier]
    omega
  have hopp (i : Fin m) : Odd (multiplier i) := Nat.odd_iff.mpr (by have hh := ha i; omega)
  have hcop (i : Fin m) : (multiplier i).Coprime 6 := by
    have hsum := ha i
    have hmodJ := geometricFactor_mod_three hq₃ (J + L)
    have hmodL := geometricFactor_mod_three hq₃ L
    have hmodI := geometricFactor_mod_three hq₃ (position i)
    change G (J + L) % 3 = (J + L) % 3 at hmodJ
    change G L % 3 = L % 3 at hmodL
    change G (position i) % 3 = position i % 3 at hmodI
    have hmod_J : (J + L) % 3 = 1 := by dsimp only [J, L]; omega
    have hmod_L : L % 3 = 0 := by dsimp only [L]; omega
    have hmod_I : position i % 3 = 0 := by dsimp only [position]; omega
    have htwo : Nat.Coprime 2 (multiplier i) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have hh := Nat.odd_iff.mp (hopp i)
      omega)
    have hthree : Nat.Coprime 3 (multiplier i) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    exact (htwo.mul_left hthree).symm
  have hrh : r ≤ h := by simpa [h] using Nat.mul_le_mul_left r hL
  have hRsum : R + 5 = r * J := by
    have hprod : r * J = 3 * h + r := by dsimp only [J, h]; ring
    dsimp only [R]
    omega
  have hguard : 2 * (d + 2) + h ≤ R := by
    have hprod : r * J = 3 * h + r := by dsimp only [J, h]; ring
    dsimp only [d]
    omega
  have hzscale : 4 * z + 12 = 17 * q ^ J := by
    have hqJ : q ^ J = 32 * 2 ^ R := by
      change (2 ^ r) ^ J = _
      rw [← pow_mul, ← hRsum, pow_add]
      norm_num [Nat.mul_comm]
    have hRpos : 0 < (2 : ℕ) ^ R := by positivity
    dsimp only [z]
    rw [hqJ]
    omega
  have hz : 3 ≤ z := by
    have hRpos : 0 < (2 : ℕ) ^ R := by positivity
    dsimp only [z]
    omega
  have hpaths (i : Fin m) :
      (∀ j < r + 1, Y ≤ shortcutStep^[j] (multiplier i * n)) ∧
      shortcutStep^[r + 1] (multiplier i * n) < Y ∧
      3 * shortcutStep^[r + 1] (multiplier i * n) + 2 ^ (r * position i - r) = 2 * Y ∧
      shortcutStep^[h + 2] (multiplier i * n) = z := by
    let k := r * position i
    let x := multiplier i * n
    let w := 2 ^ (h - k) * z
    let p := (2 * w - 1) / 3
    have hrk : r ≤ k := by simpa [k] using Nat.mul_le_mul_left r (hindex i).1
    have hkh : k ≤ h := Nat.mul_le_mul_left r (hindex i).2
    have hkpow : 2 ^ k = q ^ position i := by dsimp only [k, q]; rw [pow_mul]
    have hhpow : 2 ^ h = q ^ L := by dsimp only [h, q]; rw [pow_mul]
    have hscaled :
        9 * x + 12 * ((q - 1) * G L) + 2 * ((q - 1) * G (position i)) =
          17 * ((q - 1) * G (J + L)) := by
      rw [show q - 1 = 9 * n by omega]
      calc
        _ = (9 * n) * (multiplier i + (12 * G L + 2 * G (position i))) := by dsimp only [x]; ring
        _ = _ := by rw [ha i]; ring
    have hscaledZ : 4 * (q ^ L * z) + 12 * q ^ L = 17 * q ^ (J + L) := by
      calc
        _ = q ^ L * (4 * z + 12) := by ring
        _ = _ := by rw [hzscale, pow_add]; ring
    have hnorm (j : ℕ) : (q - 1) * G j + 1 = q ^ j := geometricFactor_spec hq₁ j
    have hshape : 9 * x + 3 + 2 * 2 ^ k = 4 * (2 ^ h * z) := by
      rw [hkpow, hhpow]
      have hnormTotal := hnorm (J + L)
      have hnormL := hnorm L
      have hnormI := hnorm (position i)
      omega
    have hq3pow (j : ℕ) : q ^ j % 3 = 1 := by
      simpa [Nat.ModEq] using (show q ≡ 1 [MOD 3] from by simpa [Nat.ModEq] using hq₃).pow j
    have hzMod : z % 3 = 2 := by
      have hmod := hq3pow J
      omega
    have hwMod : w % 3 = 2 := by
      dsimp only [w, h, k]
      rw [← Nat.mul_sub_left_distrib, pow_mul, ← show q = 2 ^ r by rfl, Nat.mul_mod, hq3pow, hzMod]
    have hbottom : 3 * p + 1 = 2 ^ (h - k + 1) * z := by
      rw [pow_succ', mul_assoc]
      change 3 * p + 1 = 2 * w
      dsimp only [p]
      omega
    have htop : 3 * x + 1 = 2 ^ (k + 1) * p := by
      have hpro : 3 * (2 ^ (k + 1) * p) + 2 * 2 ^ k = 4 * (2 ^ h * z) := by
        calc
          _ = 2 * 2 ^ k * (3 * p + 1) := by rw [pow_succ']; ring
          _ = _ := by
            rw [hbottom, pow_succ, show (2 : ℕ) ^ h = 2 ^ k * 2 ^ (h - k) by
              rw [← pow_add, Nat.add_sub_of_le hkh]]
            ring
      omega
    exact relocatedOdd_firstLanding (by omega : 2 ≤ r) hrk hkh hz ((hopp i).mul hnOdd) htop hbottom
  have hinj : Injective (fun i => shortcutStep^[r + 1] (multiplier i * n)) := by
    intro i j hEq
    change shortcutStep^[r + 1] (multiplier i * n) = shortcutStep^[r + 1] (multiplier j * n) at hEq
    have hleft := (hpaths i).2.2.1
    have hright := (hpaths j).2.2.1
    rw [hEq] at hleft
    have hpowEq : (2 : ℕ) ^ (r * position i - r) = 2 ^ (r * position j - r) := by omega
    have hclockEq := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpowEq
    have hi : r ≤ r * position i := by simpa using Nat.mul_le_mul_left r (hindex i).1
    have hj : r ≤ r * position j := by simpa using Nat.mul_le_mul_left r (hindex j).1
    have heq : r * position i = r * position j := by omega
    have hposEq := Nat.mul_left_cancel (by omega : 0 < r) heq
    apply Fin.ext
    dsimp only [position] at hposEq
    omega
  have hY : z ≤ Y := by
    have hp : 1 ≤ (2 : ℕ) ^ d := Nat.succ_le_of_lt (by positivity)
    simpa [Y] using Nat.mul_le_mul_right z hp
  obtain ⟨last, hlast, hlow, hafter⟩ := last_low_until shortcutStep hY (R + 3)
  have hhigh := (liftedMinusThree_high_suffix (R := R) (d := d) (by omega)).1
  have hguardLen : last + h ≤ R + 3 := by
    by_contra! hexcess
    have hlastHigh := hhigh last (by omega) hlast
    exact (Nat.not_lt_of_ge hlow) hlastHigh
  refine ⟨M, Y, z, last, R + 3, multiplier, by dsimp only [M]; omega, ?_, ?_, hinj,
    hY, hguardLen, hlow, hafter⟩
  · intro i
    have hi := ha i
    have hh : G (position i) ≤ G L := geometricFactor_mono hq₁ (hindex i).2
    exact ⟨by dsimp only [M]; omega, by dsimp only [M]; omega, hcop i⟩
  · intro i
    obtain ⟨hfirst, hbelow, _, hhit⟩ := hpaths i
    exact ⟨hfirst, hbelow, hhit⟩

#print axioms relocatedOdd_firstLanding
#print axioms liftedMinusThree_high_suffix
#print axioms exists_lateExit_control_base
#print axioms many_firstLandings_share_lateExit

end CollatzConjecture.DilationReturns
