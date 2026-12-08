import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutRepresentatives

/-! # Smaller-start mergers at the first exit from an odd shortcut prefix -/

namespace CollatzConjecture

open Function

private theorem shortcutIterate_oddPrefixAffine (j u : ℕ) (hu : 0 < u) :
    shortcutStep^[j] (2 ^ j * u - 1) = 3 ^ j * u - 1 := by
  have hpos : 0 < 2 ^ j * u := by positivity
  have hn : 2 ^ j * u - 1 + 1 = 2 ^ j * u := Nat.sub_add_cancel hpos
  have hpre : AllOddShortcutPrefix j (2 ^ j * u - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have hh := shortcutIterate_add_one_of_allOdd hpre
  rw [hn, show 3 ^ j * (2 ^ j * u) = 2 ^ j * (3 ^ j * u) by ring] at hh
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ j) hh
  omega

/-- At the end of a maximal run of division count one, an exit of count at
least three gives a merger with the positive companion `(n-1)/2`. -/
theorem allOddExit_shortcutMerger {j u : ℕ} (hu : 0 < u) (hmod : 3 ^ j * u % 4 = 3) :
    shortcutStep^[3 + j] (2 ^ (j + 1) * u - 1) = shortcutStep^[2 + j] (2 ^ j * u - 1) := by
  let w := 3 ^ j * u
  let q := w / 4
  have hw : w = 4 * q + 3 := by change w % 4 = 3 at hmod; dsimp only [q]; omega
  have ha : shortcutStep^[j] (2 ^ (j + 1) * u - 1) = 5 + 2 ^ 3 * q := by
    rw [pow_succ, Nat.mul_assoc, shortcutIterate_oddPrefixAffine j (2 * u) (by positivity)]
    rw [show 3 ^ j * (2 * u) = 2 * w by dsimp [w]; ring]
    norm_num
    omega
  have hb : shortcutStep^[j] (2 ^ j * u - 1) = 2 + 2 ^ 2 * q := by
    rw [shortcutIterate_oddPrefixAffine j u hu]
    change w - 1 = _
    norm_num
    omega
  rw [iterate_add_apply, iterate_add_apply, ha, hb, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[3] 5 = 2 by decide, show shortcutStep^[2] 2 = 2 by decide,
    show shortcutSlope 3 5 = 3 by decide, show shortcutSlope 2 2 = 3 by decide]

/-- The first shortcut from the half companion is a smaller positive unit. -/
theorem allOddExit_companionUnit {j u : ℕ} (hj : 0 < j) (hu : 0 < u) :
    let n := 2 ^ (j + 1) * u - 1
    let b := shortcutStep (2 ^ j * u - 1)
    0 < b ∧ b < n ∧ ¬3 ∣ b := by
  let v := 2 ^ (j - 1) * u
  have hv : 0 < v := by dsimp [v]; positivity
  have hb0 : 2 ^ j * u - 1 = 2 * v - 1 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ]
    have he : 2 ^ (j - 1) * 2 * u = 2 * v := by dsimp [v]; ring
    rw [he]
  have hn : 2 ^ (j + 1) * u - 1 = 4 * v - 1 := by
    rw [pow_succ]
    have he : 2 ^ j * u = 2 * v := by omega
    rw [show 2 ^ j * 2 * u = 2 * (2 ^ j * u) by ring, he]
    omega
  have hodd : ¬Even (2 ^ j * u - 1) := by rw [hb0, Nat.even_iff]; omega
  have hsmall : shortcutStep (2 ^ j * u - 1) = 3 * v - 1 := by
    rw [shortcutStep, ite_eq_right hodd, hb0]
    omega
  exact ⟨by rw [hsmall]; omega, by rw [hsmall, hn]; omega,
    fun hd => hodd ((shortcutStep_dvd_three_iff _).1 hd).1⟩

/-- The first odd shortcut from the companion gives a smaller positive unit
in the same forward component, even when the companion itself is divisible by three. -/
theorem allOddExit_smallerUnitMerger {j u : ℕ} (hj : 0 < j) (hu : 0 < u)
    (hmod : 3 ^ j * u % 4 = 3) :
    let n := 2 ^ (j + 1) * u - 1
    let b := shortcutStep (2 ^ j * u - 1)
    0 < b ∧ b < n ∧ ¬3 ∣ b ∧ shortcutStep^[3 + j] n = shortcutStep^[1 + j] b := by
  obtain ⟨hb, hlt, hunit⟩ := allOddExit_companionUnit hj hu
  have hm := allOddExit_shortcutMerger hu hmod
  rw [show 2 + j = (1 + j) + 1 by omega, iterate_succ_apply] at hm
  exact ⟨hb, hlt, hunit, hm⟩

/-- With division count two at the exit, the same two starts reach `9z+2`
and `z` at adjacent shortcut clocks. -/
theorem allOddExitTwo_endpoints {j u : ℕ} (hu : 0 < u) (hmod : 3 ^ j * u % 4 = 1) :
    let z := (3 ^ j * u) / 4
    shortcutStep^[3 + j] (2 ^ (j + 1) * u - 1) = 9 * z + 2 ∧
      shortcutStep^[2 + j] (2 ^ j * u - 1) = z := by
  let z := (3 ^ j * u) / 4
  have hv : 3 ^ j * u = 4 * z + 1 := by dsimp only [z]; omega
  have ha : shortcutStep^[j] (2 ^ (j + 1) * u - 1) = 1 + 2 ^ 3 * z := by
    rw [pow_succ, Nat.mul_assoc, shortcutIterate_oddPrefixAffine j (2 * u) (by positivity),
      ← Nat.mul_assoc, Nat.mul_comm (3 ^ j) 2, Nat.mul_assoc, hv]
    norm_num
    omega
  have hb : shortcutStep^[j] (2 ^ j * u - 1) = 0 + 2 ^ 2 * z := by
    rw [shortcutIterate_oddPrefixAffine j u hu, hv]
    norm_num
  constructor
  · rw [iterate_add_apply, ha, shortcutIterate_add_pow, show shortcutStep^[3] 1 = 2 by decide,
      show shortcutSlope 3 1 = 9 by decide, Nat.add_comm]
  · rw [iterate_add_apply, hb, shortcutIterate_add_pow, show shortcutStep^[2] 0 = 0 by decide,
      show shortcutSlope 2 0 = 1 by decide]
    simp [z]

/-- The normalized pair `z, 9z+2` consists of the third shortcut iterates
of the consecutive starts `8z, 8z+1`. -/
theorem allOddExitTwo_adjacent (z : ℕ) :
    shortcutStep^[3] (8 * z) = z ∧ shortcutStep^[3] (8 * z + 1) = 9 * z + 2 := by
  constructor
  · rw [show 8 * z = 0 + 2 ^ 3 * z by simp, shortcutIterate_add_pow,
      show shortcutStep^[3] 0 = 0 by decide, show shortcutSlope 3 0 = 1 by decide]
    simp
  · rw [show 8 * z + 1 = 1 + 2 ^ 3 * z by simp [Nat.add_comm], shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide, Nat.add_comm]

/-- One exact residue in the first-exit-two case also has a smaller
companion, with a merger computed from the normalized pair. -/
theorem allOddExitTwo_shortcutMerger_mod512 {j u : ℕ} (hu : 0 < u)
    (hmod : 3 ^ j * u % 512 = 237) :
    shortcutStep^[10 + j] (2 ^ (j + 1) * u - 1) = shortcutStep^[9 + j] (2 ^ j * u - 1) := by
  let q := (3 ^ j * u) / 512
  have hv : 3 ^ j * u = 512 * q + 237 := by dsimp only [q]; omega
  have hmod₄ : 3 ^ j * u % 4 = 1 := by omega
  have hz : (3 ^ j * u) / 4 = 128 * q + 59 := by omega
  obtain ⟨ha, hb⟩ := allOddExitTwo_endpoints hu hmod₄
  rw [hz] at ha hb
  rw [show 10 + j = 7 + (3 + j) by omega, show 9 + j = 7 + (2 + j) by omega,
    iterate_add_apply shortcutStep 7 (3 + j), iterate_add_apply shortcutStep 7 (2 + j), ha, hb,
    show 9 * (128 * q + 59) + 2 = 533 + 2 ^ 7 * (9 * q) by norm_num; omega,
    show 128 * q + 59 = 59 + 2 ^ 7 * q by norm_num; omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[7] 533 = 38 by decide, show shortcutStep^[7] 59 = 38 by decide,
    show shortcutSlope 7 533 = 9 by decide, show shortcutSlope 7 59 = 81 by decide]
  omega

/-- A second residue in the first-exit-two case gives an exact merger at
shorter shortcut clocks. -/
theorem allOddExitTwo_shortcutMerger_mod256 {j u : ℕ} (hu : 0 < u)
    (hmod : 3 ^ j * u % 256 = 185) :
    shortcutStep^[9 + j] (2 ^ (j + 1) * u - 1) = shortcutStep^[8 + j] (2 ^ j * u - 1) := by
  let q := (3 ^ j * u) / 256
  have hv : 3 ^ j * u = 256 * q + 185 := by dsimp only [q]; omega
  have hmod₄ : 3 ^ j * u % 4 = 1 := by omega
  have hz : (3 ^ j * u) / 4 = 64 * q + 46 := by omega
  obtain ⟨ha, hb⟩ := allOddExitTwo_endpoints hu hmod₄
  rw [hz] at ha hb
  rw [show 9 + j = 6 + (3 + j) by omega, show 8 + j = 6 + (2 + j) by omega,
    iterate_add_apply shortcutStep 6 (3 + j), iterate_add_apply shortcutStep 6 (2 + j), ha, hb,
    show 9 * (64 * q + 46) + 2 = 416 + 2 ^ 6 * (9 * q) by norm_num; omega,
    show 64 * q + 46 = 46 + 2 ^ 6 * q by norm_num; omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[6] 416 = 20 by decide, show shortcutStep^[6] 46 = 20 by decide,
    show shortcutSlope 6 416 = 3 by decide, show shortcutSlope 6 46 = 27 by decide]
  omega

private theorem allOddExitTwo_protectedFromResidues {j : ℕ} (hj : 12 ≤ j + 1)
    (hmod : 3 ^ j * 5 % 512 = 237) (hternary : (2 ^ (j + 1) * 5) % 2187 = 1) :
    let n := 2 ^ (j + 1) * 5 - 1
    let b := 2 ^ j * 5 - 1
    MixedShortcutCandidate n ∧ 0 < b ∧ b < n ∧ n < 2 ^ (10 + j) ∧
      shortcutStep^[10 + j] n = shortcutStep^[9 + j] b := by
  let n := 2 ^ (j + 1) * 5 - 1
  have hpos : 0 < 2 ^ (j + 1) * 5 := by positivity
  have hn : n + 1 = 2 ^ (j + 1) * 5 := Nat.sub_add_cancel hpos
  have hd₂ : 4096 ∣ n + 1 := by
    rw [hn]
    exact (pow_dvd_pow (2 : ℕ) hj).trans (dvd_mul_right _ _)
  have hd₃ : 2187 ∣ n := by
    let w := 2 ^ (j + 1) * 5
    have hs := Nat.mod_add_div w 2187
    rw [show w % 2187 = 1 from hternary] at hs
    refine ⟨w / 2187, ?_⟩
    change w - 1 = 2187 * (w / 2187)
    calc
      w - 1 = (1 + 2187 * (w / 2187)) - 1 := congrArg (· - 1) hs.symm
      _ = _ := by rw [Nat.add_comm 1, Nat.add_sub_cancel]
  have bounds (a : ℕ) (ha : 0 < a) :
      0 < a * 5 - 1 ∧ a * 5 - 1 < a * 10 - 1 ∧ a * 10 - 1 < 1024 * a :=
    ⟨by omega, by omega, by omega⟩
  obtain ⟨hb, hlt, hlate⟩ := bounds (2 ^ j) (by positivity)
  have hre : n = 2 ^ j * 10 - 1 := by dsimp only [n]; rw [pow_succ, Nat.mul_assoc]
  have hclock : 2 ^ (10 + j) = 1024 * 2 ^ j := by rw [pow_add]; rfl
  have hlt' : 2 ^ j * 5 - 1 < n := by rwa [hre]
  have hlate' : n < 2 ^ (10 + j) := by rwa [hre, hclock]
  exact ⟨mixedShortcutCandidate_of_dvd hd₂ hd₃, hb, hlt', hlate',
    allOddExitTwo_shortcutMerger_mod512 (by decide) hmod⟩

/-- An infinite progression from the count-two case passes the previous
finite filter and has a smaller companion beyond the replay clock. -/
theorem allOddExitTwo_protectedMerger (r : ℕ) :
    let j := 93312 * r + 3378
    let n := 2 ^ (j + 1) * 5 - 1
    let b := 2 ^ j * 5 - 1
    MixedShortcutCandidate n ∧ 0 < b ∧ b < n ∧ n < 2 ^ (10 + j) ∧
      shortcutStep^[10 + j] n = shortcutStep^[9 + j] b := by
  let j := 93312 * r + 3378
  have hmod : 3 ^ j * 5 % 512 = 237 := by
    have hp : Nat.ModEq 512 (3 ^ 128) 1 := by decide
    have hq : Nat.ModEq 512 (3 ^ 50 * 5) 237 := by decide
    change 3 ^ (93312 * r + 3378) * 5 % 512 = 237
    rw [show 93312 * r + 3378 = 128 * (729 * r + 26) + 50 by omega,
      pow_add, pow_mul, Nat.mul_assoc]
    simpa only [Nat.ModEq, one_pow, one_mul] using (hp.pow (729 * r + 26)).mul hq
  have hbase : Nat.ModEq 2187 (2 ^ 81) 242 := by decide
  have hp : Nat.ModEq 2187 (2 ^ 1458) 1 := by
    rw [show 1458 = 81 * 18 by decide, pow_mul]
    exact (hbase.pow 18).trans (by decide)
  have hq : Nat.ModEq 2187 (2 ^ 463 * 5) 1 := by
    rw [show 463 = 81 * 5 + 58 by decide, pow_add, pow_mul, Nat.mul_assoc]
    exact ((hbase.pow 5).mul (show Nat.ModEq 2187 (2 ^ 58 * 5) 971 by decide)).trans (by decide)
  have hternary : (2 ^ (j + 1) * 5) % 2187 = 1 := by
    rw [show j + 1 = 1458 * (64 * r + 2) + 463 by dsimp [j]; omega,
      pow_add, pow_mul, Nat.mul_assoc]
    simpa only [Nat.ModEq, one_pow, one_mul] using (hp.pow (64 * r + 2)).mul hq
  exact allOddExitTwo_protectedFromResidues (j := j) (by dsimp [j]; omega) hmod hternary

/-- For a least unbounded unit with the indicated all-odd prefix, the first
division count after the prefix must be exactly two. -/
theorem allOddExit_gap_two_of_leastUnboundedUnit {j u : ℕ} (hj : 0 < j) (hu : Odd u)
    (hun : HasUnboundedOrbit (2 ^ (j + 1) * u - 1))
    (hmin : ∀ n, 0 < n → n < 2 ^ (j + 1) * u - 1 → ¬3 ∣ n → HasBoundedOrbit n) :
    (3 * shortcutStep^[j] (2 ^ (j + 1) * u - 1) + 1) % 8 = 4 := by
  have hu' : 0 < u := by have h := Nat.odd_iff.mp hu; omega
  have hw : (3 ^ j * u) % 2 = 1 :=
    Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow.mul hu)
  have hf : (3 ^ j * u) % 4 = 1 := by
    by_contra h
    have hm : (3 ^ j * u) % 4 = 3 := by omega
    obtain ⟨hb, hbn, hunit, he⟩ := allOddExit_smallerUnitMerger hj hu' hm
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint he).2 (hmin _ hb hbn hunit))
  rw [pow_succ, Nat.mul_assoc, shortcutIterate_oddPrefixAffine j (2 * u) (by positivity)]
  rw [show 3 ^ j * (2 * u) = 2 * (3 ^ j * u) by ring]
  omega

/-- A least positive unbounded unit starts with a nonempty run of division
count one, and its first exit from that run has division count two. -/
theorem leastUnboundedUnit_firstExitTwo {n : ℕ} (hn : 0 < n) (hunit : ¬3 ∣ n)
    (hun : HasUnboundedOrbit n)
    (hmin : ∀ m, 0 < m → m < n → ¬3 ∣ m → HasBoundedOrbit m) :
    ∃ j u : ℕ, 0 < j ∧ Odd u ∧ n = 2 ^ (j + 1) * u - 1 ∧
      (3 * shortcutStep^[j] n + 1) % 8 = 4 := by
  have hnb := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).1 hun
  have hn₁ : 1 < n := by
    by_contra! h
    have he : n = 1 := by omega
    exact hnb (he ▸ hasBoundedOrbit_of_repeatCheck (C := 4) (by decide : 0 < 1) (by decide))
  have hodd : ¬Even n := by
    intro he
    let m := n / 2
    have hh : n = 2 * m := by dsimp [m]; rw [Nat.even_iff] at he; omega
    have hm : ¬3 ∣ m := by
      rintro ⟨c, hc⟩
      exact hunit ⟨2 * c, by omega⟩
    have hstep : shortcutStep^[1] n = shortcutStep^[0] m := by simp [shortcutStep, he, m]
    exact hnb ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hstep).2
      (hmin m (by omega) (by omega) hm))
  have hmod : n % 4 = 3 := by
    by_contra h
    have hmod₁ : n % 4 = 1 := by rw [Nat.even_iff] at hodd; omega
    let b := (3 * n + 1) / 4
    have hb : 3 * n + 1 = 4 * b := by dsimp [b]; omega
    have hs : shortcutStep n = 2 * b := by rw [shortcutStep, ite_eq_right hodd, hb]; omega
    have hs' : shortcutStep (shortcutStep n) = b := by
      rw [hs, shortcutStep, ite_eq_left (show Even (2 * b) from ⟨b, by omega⟩)]
      omega
    have hmeet : shortcutStep^[2] n = shortcutStep^[0] b := by
      rw [show 2 = 1 + 1 by decide, iterate_add_apply, iterate_one, iterate_zero_apply, hs']
    have hbunit : ¬3 ∣ b := by rintro ⟨c, hc⟩; omega
    exact hnb ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hmeet).2
      (hmin b (by omega) (by omega) hbunit))
  obtain ⟨e, u, hu, hshape⟩ := Nat.exists_eq_two_pow_mul_odd (show n + 1 ≠ 0 by omega)
  have he : 2 ≤ e := by
    by_contra! h
    have hpar := Nat.odd_iff.mp hu
    interval_cases e <;> norm_num at hshape <;> omega
  have hnshape : n = 2 ^ ((e - 1) + 1) * u - 1 := by
    rw [show e - 1 + 1 = e by omega]
    omega
  refine ⟨e - 1, u, by omega, hu, hnshape, ?_⟩
  exact hnshape.symm ▸ allOddExit_gap_two_of_leastUnboundedUnit (j := e - 1) (by omega) hu
    (hnshape ▸ hun) (fun m hm hml hmu => hmin m hm (by rwa [hnshape]) hmu)

private theorem exists_minimalUnboundedUnit (h : ¬NoDivergentOrbit) :
    ∃ n : ℕ, 0 < n ∧ ¬3 ∣ n ∧ HasUnboundedOrbit n ∧
      ∀ m, 0 < m → m < n → ¬3 ∣ m → HasBoundedOrbit m := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ¬3 ∣ n ∧ HasUnboundedOrbit n := by
    unfold NoDivergentOrbit at h
    push Not at h
    obtain ⟨n, hn, hun⟩ := h
    obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hm' : ¬Even m := by
      have hpar := Nat.odd_iff.mp hm
      rw [Nat.even_iff]
      omega
    have ha : collatzStep^[k + 1] n = 3 * m + 1 := by
      rw [he, iterate_succ_apply', iterate_collatzStep_two_pow_mul, collatzStep, ite_eq_right hm']
    exact ⟨_, by omega, by rintro ⟨d, hd⟩; omega, ha ▸ hasUnboundedOrbit_iterate hun (k + 1)⟩
  obtain ⟨hn, hunit, hun⟩ := Nat.find_spec hex
  have hmin (m : ℕ) (hm : 0 < m) (hml : m < Nat.find hex) (hmu : ¬3 ∣ m) : HasBoundedOrbit m := by
    by_contra hnb
    exact (not_le_of_gt hml) (Nat.find_min' hex ⟨hm, hmu,
      (hasUnboundedOrbit_iff_not_hasBoundedOrbit m).2 hnb⟩)
  exact ⟨_, hn, hunit, hun, hmin⟩

/-- Any divergent orbit would give a least unbounded unit with an exit of
division count two from its first nonempty run of count one. -/
theorem exists_firstExitTwo_of_divergence (h : ¬NoDivergentOrbit) :
    ∃ n j u : ℕ, 0 < n ∧ ¬3 ∣ n ∧ HasUnboundedOrbit n ∧
      0 < j ∧ Odd u ∧ n = 2 ^ (j + 1) * u - 1 ∧ (3 * shortcutStep^[j] n + 1) % 8 = 4 := by
  obtain ⟨n, hn, hunit, hun, hmin⟩ := exists_minimalUnboundedUnit h
  obtain ⟨j, u, hj, hu, hshape, he⟩ := leastUnboundedUnit_firstExitTwo hn hunit hun hmin
  exact ⟨_, j, u, hn, hunit, hun, hj, hu, hshape, he⟩

/-- Divergence would force a bounded start congruent to 16 modulo 24 whose
immediately following start is unbounded. -/
theorem exists_adjacent_failure_of_divergence (h : ¬NoDivergentOrbit) :
    ∃ z : ℕ, z % 3 = 2 ∧ HasBoundedOrbit (8 * z) ∧ HasUnboundedOrbit (8 * z + 1) := by
  obtain ⟨n, hn, hunit, hun, hmin⟩ := exists_minimalUnboundedUnit h
  obtain ⟨j, u, hj, hu, hshape, hgap⟩ := leastUnboundedUnit_firstExitTwo hn hunit hun hmin
  subst n
  have hu' : 0 < u := by have hpar := Nat.odd_iff.mp hu; omega
  have hvmod : 3 ^ j * u % 4 = 1 := by
    rw [pow_succ, Nat.mul_assoc, shortcutIterate_oddPrefixAffine j (2 * u) (by positivity)] at hgap
    rw [show 3 ^ j * (2 * u) = 2 * (3 ^ j * u) by ring] at hgap
    omega
  let z := (3 ^ j * u) / 4
  have hz₀ : 3 ^ j * u = 4 * z + 1 := by dsimp only [z]; omega
  have hv₃ : 3 ∣ 3 ^ j * u := by
    exact (pow_dvd_pow (3 : ℕ) (show 1 ≤ j from hj)).trans (dvd_mul_right _ _)
  have hz₃ : z % 3 = 2 := by
    obtain ⟨v, hv⟩ := hv₃
    omega
  obtain ⟨hstep₁, hstep₂⟩ := allOddExitTwo_endpoints hu' hvmod
  obtain ⟨hs₁, hs₂⟩ := allOddExitTwo_adjacent z
  obtain ⟨hb, hlt, hbu⟩ := allOddExit_companionUnit hj hu'
  have hsmall : HasBoundedOrbit (2 ^ j * u - 1) := by
    have heq : shortcutStep^[1] (2 ^ j * u - 1) =
        shortcutStep^[0] (shortcutStep (2 ^ j * u - 1)) := by simp
    exact (hasBoundedOrbit_iff_of_commonShortcutEndpoint heq).2 (hmin _ hb hlt hbu)
  refine ⟨z, hz₃, (hasBoundedOrbit_iff_of_commonShortcutEndpoint (hstep₂.trans hs₁.symm)).1 hsmall, ?_⟩
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).2
  intro hbig
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (hstep₁.trans hs₂.symm)).2 hbig)

/-- It suffices to preserve boundedness under the shift from `24m+16`
to `24m+17`. -/
theorem noDivergentOrbit_iff_adjacent_bounded : NoDivergentOrbit ↔
    ∀ z : ℕ, z % 3 = 2 → HasBoundedOrbit (8 * z) → HasBoundedOrbit (8 * z + 1) := by
  constructor
  · intro h z _ _
    exact h _ (by omega)
  · intro h
    by_contra hdiv
    obtain ⟨z, hz, hb, hu⟩ := exists_adjacent_failure_of_divergence hdiv
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hu (h z hz hb)

end CollatzConjecture
