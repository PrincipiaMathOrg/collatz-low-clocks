import Collatz.Ledger.AllOddExitSwitch
import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.SignedFiveDeepExit
import Collatz.Ledger.GapTwoDyadicAdaptive

/-! Smaller origins through a minus-five replay after a short
minus-seventeen exit. -/

namespace CollatzConjecture

open Function

private theorem liftedTrace (h a b g z u : ℕ) (hz : z ≤ u)
    (ha : a ≤ 2 ^ h * z) (hb : b ≤ g * z)
    (hbase : shortcutStep^[h] (2 ^ h * z - a) = g * z - b)
    (hslope : shortcutSlope h (2 ^ h * z - a) = g) :
    shortcutStep^[h] (2 ^ h * u - a) = g * u - b := by
  have hu := Nat.sub_add_cancel hz
  have hdyadic := congrArg (fun v : ℕ => 2 ^ h * v) hu
  have hternary := congrArg (fun v : ℕ => g * v) hu
  simp only [Nat.mul_add] at hdyadic hternary
  rw [show 2 ^ h * u - a = (2 ^ h * z - a) + 2 ^ h * (u - z) by omega,
    shortcutIterate_add_pow, hbase, hslope]
  omega

private theorem repeatedLift (h d g c n u : ℕ) (hu : 0 < u) (hd : 0 < d) (hg : 0 < g)
    (hblock : ∀ v : ℕ, 0 < v → shortcutStep^[h] (d * v - c) = g * v - c) :
    shortcutStep^[h * n] (d ^ n * u - c) = g ^ n * u - c := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [show h * (n + 1) = h * n + h by ring, iterate_add_apply,
      show d ^ (n + 1) * u = d * (d ^ n * u) by rw [pow_succ]; ring,
      hblock _ (by positivity),
      show g * (d ^ n * u) = d ^ n * (g * u) by ring,
      ih _ (by positivity), pow_succ, mul_assoc]

private theorem fromSixtyOne (n m : ℕ) (hm : 0 < m) :
    shortcutStep^[11 * n + 10] (1024 * (2048 ^ n * m) - 61) =
      729 * (2187 ^ n * m) - 41 := by
  have ht := liftedTrace 10 61 41 729 1 (2048 ^ n * m)
    (by
      have hv : 0 < (2048 : ℕ) ^ n * m := by positivity
      omega)
    (by decide) (by decide) (by decide) (by decide)
  have hblock (v : ℕ) (hv : 0 < v) :
      shortcutStep^[11] (2048 * v - 41) = 2187 * v - 41 :=
    liftedTrace 11 41 41 2187 1 v (by omega) (by decide) (by decide) (by decide) (by decide)
  rw [iterate_add_apply, show (1024 : ℕ) = 2 ^ 10 by decide, ht,
    show 729 * (2048 ^ n * m) = 2048 ^ n * (729 * m) by ring,
    repeatedLift 11 2048 2187 41 n (729 * m) (by positivity) (by decide) (by decide) hblock]
  ring_nf

private theorem fromFortyOne (n m : ℕ) (hm : 0 < m) :
    shortcutStep^[11 * n + 9] (512 * (2048 ^ n * m) - 41) =
      729 * (2187 ^ n * m) - 55 := by
  have ht := liftedTrace 9 41 55 729 1 (2048 ^ n * m)
    (by
      have hv : 0 < (2048 : ℕ) ^ n * m := by positivity
      omega)
    (by decide) (by decide) (by decide) (by decide)
  have hblock (v : ℕ) (hv : 0 < v) :
      shortcutStep^[11] (2048 * v - 55) = 2187 * v - 55 :=
    liftedTrace 11 55 55 2187 1 v (by omega) (by decide) (by decide) (by decide) (by decide)
  rw [iterate_add_apply, show (512 : ℕ) = 2 ^ 9 by decide, ht,
    show 729 * (2048 ^ n * m) = 2048 ^ n * (729 * m) by ring,
    repeatedLift 11 2048 2187 55 n (729 * m) (by positivity) (by decide) (by decide) hblock]
  ring_nf

private theorem fivePeriods (k u : ℕ) (hu : 0 < u) :
    shortcutStep^[3 * k] (8 ^ k * u - 5) = 9 ^ k * u - 5 := by
  by_cases hk : 0 < k
  · simpa only [pow_mul, show (2 : ℕ) ^ 3 = 8 by decide, show (3 : ℕ) ^ 2 = 9 by decide]
      using shortcut_signedFive_periods_of_positive hk hu
  · simp [show k = 0 by omega]

private theorem fiveExitGate {q : ℕ} (hq : q % 32 = 29) :
    shortcutStep^[5] (9 * q - 5) = shortcutStep^[5] (q - 5) := by
  let j := q / 32
  have hrep : q = 29 + 32 * j := by dsimp [j]; omega
  obtain ⟨hl, hr⟩ := signedFive_deepEvenExit_replay j
  rw [hrep, show 9 * (29 + 32 * j) - 5 = 32 * (8 + 9 * j) by omega,
    show 29 + 32 * j - 5 = 24 + 32 * j by omega, hl, hr]

private theorem oneHalving_contact {n k m w h : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m = 24 * (8 ^ k * w) + 3)
    (hgate : shortcutStep^[h] (9 * (9 ^ k * w) - 5) = shortcutStep^[h] (9 ^ k * w - 5)) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 1024 * (2048 ^ n * m) - 61
    0 < b ∧ b < a ∧ shortcutStep^[11 * n + 3 * k + 14 + h] a =
      shortcutStep^[11 * n + 3 * k + 13 + h] b := by
  dsimp only
  let A := 8 ^ k * w
  let S := 2187 ^ n * m
  have hS : 0 < S := by dsimp [S]; positivity
  have hpow : 2187 ^ (n + 1) * m = 2187 * S := by rw [pow_succ]; dsimp [S]; ring
  have hfirst' : 2187 * S = 24 * A + 3 := hpow.symm.trans hfirst
  have hA : 6 ≤ A := by omega
  have hw : 0 < w := by by_contra! hw; simp [A, show w = 0 by omega] at hA
  have hOld := shortcutIterate_minusSeventeenBlocks (n + 1) m hm
  rw [hfirst, show 24 * (8 ^ k * w) + 3 - 17 = 24 * A - 14 by dsimp [A]; omega] at hOld
  have hSide := fromSixtyOne n m hm
  change _ = 729 * S - 41 at hSide
  rw [show 729 * S - 41 = 8 * A - 40 by omega] at hSide
  have hOldPlace : shortcutStep^[3] (24 * A - 14) = 9 * A - 5 := by
    have ht := liftedTrace 3 14 5 3 2 (3 * A) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    change shortcutStep^[3] (8 * (3 * A) - 14) = 3 * (3 * A) - 5 at ht
    simpa only [show 8 * (3 * A) = 24 * A by ring, show 3 * (3 * A) = 9 * A by ring] using ht
  have hSidePlace : shortcutStep^[3] (8 * A - 40) = A - 5 := by
    have ht := liftedTrace 3 40 5 1 6 A hA (by decide) (by decide) (by decide) (by decide)
    simpa using ht
  have hOldPeriods : shortcutStep^[3 * k] (9 * A - 5) = 9 * (9 ^ k * w) - 5 := by
    have ht := fivePeriods k (9 * w) (by positivity)
    rw [show 8 ^ k * (9 * w) = 9 * A by dsimp [A]; ring,
      show 9 ^ k * (9 * w) = 9 * (9 ^ k * w) by ring] at ht
    exact ht
  have hB : 0 < 2048 ^ n * m := by positivity
  rw [show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring]
  refine ⟨by omega, by omega, ?_⟩
  rw [← show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring,
    show 11 * n + 3 * k + 14 + h = h + (3 * k + (3 + 11 * (n + 1))) by omega,
    show 11 * n + 3 * k + 13 + h = h + (3 * k + (3 + (11 * n + 10))) by omega,
    iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, hOld, hSide, hOldPlace, hSidePlace, hOldPeriods, fivePeriods k w hw]
  exact hgate

private theorem twoHalving_contact {n k m w h : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m + 3 = 96 * (8 ^ k * w))
    (hgate : shortcutStep^[h] (9 * (3 * 9 ^ k * w) - 5) = shortcutStep^[h] (3 * 9 ^ k * w - 5)) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 512 * (2048 ^ n * m) - 41
    0 < b ∧ b < a ∧ shortcutStep^[11 * n + 3 * k + 16 + h] a =
      shortcutStep^[11 * n + 3 * k + 14 + h] b := by
  dsimp only
  let A := 8 ^ k * w
  let S := 2187 ^ n * m
  have hS : 0 < S := by dsimp [S]; positivity
  have hpow : 2187 ^ (n + 1) * m = 2187 * S := by rw [pow_succ]; dsimp [S]; ring
  have hfirst' : 2187 * S + 3 = 96 * A := by rwa [hpow] at hfirst
  have hA : 2 ≤ A := by omega
  have hw : 0 < w := by by_contra! hw; simp [A, show w = 0 by omega] at hA
  have hOld := shortcutIterate_minusSeventeenBlocks (n + 1) m hm
  rw [hpow, show 2187 * S - 17 = 96 * A - 20 by omega] at hOld
  have hSide := fromFortyOne n m hm
  change _ = 729 * S - 55 at hSide
  rw [show 729 * S - 55 = 32 * A - 56 by omega] at hSide
  have hOldPlace : shortcutStep^[2] (96 * A - 20) = 24 * A - 5 := by
    have ht := liftedTrace 2 20 5 1 6 (24 * A) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    change shortcutStep^[2] (4 * (24 * A) - 20) = 1 * (24 * A) - 5 at ht
    simpa only [show 4 * (24 * A) = 96 * A by ring, one_mul] using ht
  have hSidePlace : shortcutStep^[5] (32 * A - 56) = 3 * A - 5 := by
    have ht := liftedTrace 5 56 5 3 2 A hA (by decide) (by decide) (by decide) (by decide)
    simpa using ht
  have hOldPeriods : shortcutStep^[3 * (k + 1)] (24 * A - 5) = 9 * (3 * 9 ^ k * w) - 5 := by
    have ht := fivePeriods (k + 1) (3 * w) (by positivity)
    rw [show 8 ^ (k + 1) * (3 * w) = 24 * A by rw [pow_succ]; dsimp [A]; ring,
      show 9 ^ (k + 1) * (3 * w) = 9 * (3 * 9 ^ k * w) by rw [pow_succ]; ring] at ht
    exact ht
  have hSidePeriods : shortcutStep^[3 * k] (3 * A - 5) = 3 * 9 ^ k * w - 5 := by
    have ht := fivePeriods k (3 * w) (by positivity)
    rw [show 8 ^ k * (3 * w) = 3 * A by dsimp [A]; ring,
      show 9 ^ k * (3 * w) = 3 * 9 ^ k * w by ring] at ht
    exact ht
  have hB : 0 < 2048 ^ n * m := by positivity
  rw [show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring]
  refine ⟨by omega, by omega, ?_⟩
  rw [← show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring,
    show 11 * n + 3 * k + 16 + h = h + (3 * (k + 1) + (2 + 11 * (n + 1))) by omega,
    show 11 * n + 3 * k + 14 + h = h + (3 * k + (5 + (11 * n + 9))) by omega,
    iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, hOld, hSide, hOldPlace, hSidePlace, hOldPeriods, hSidePeriods]
  exact hgate

private theorem oddCount_of_shiftedContact {i j a b : ℕ}
    (hhit : shortcutStep^[i] a = shortcutStep^[j] b)
    (hshift : shortcutStep^[i] (a + 2 ^ i) = shortcutStep^[j] (b + 2 ^ j)) :
    shortcutOddCount i a = shortcutOddCount j b := by
  have hl := shortcutIterate_add_pow i a 1
  have hr := shortcutIterate_add_pow j b 1
  simp only [Nat.mul_one] at hl hr
  rw [hl, hr, hhit] at hshift
  have hs := Nat.add_left_cancel hshift
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at hs
  exact Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ)) hs

private theorem oneHalving_countedContact {n k m w h : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m = 24 * (8 ^ k * w) + 3)
    (hgate : ∀ q, q % 2 ^ h = (9 ^ k * w) % 2 ^ h →
      shortcutStep^[h] (9 * q - 5) = shortcutStep^[h] (q - 5)) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 1024 * (2048 ^ n * m) - 61
    let i := 11 * n + 3 * k + 14 + h
    let j := 11 * n + 3 * k + 13 + h
    0 < b ∧ b < a ∧ shortcutStep^[i] a = shortcutStep^[j] b ∧
      shortcutOddCount i a = shortcutOddCount j b := by
  obtain ⟨hb, hba, hhit⟩ := oneHalving_contact hm hfirst (hgate _ rfl)
  refine ⟨hb, hba, hhit, oddCount_of_shiftedContact hhit ?_⟩
  let d : ℕ := 2 ^ (3 * k + 3 + h)
  let S : ℕ := 729 * 2187 ^ n
  have hd : 2187 ^ (n + 1) * d = 24 * (8 ^ k * (2 ^ h * S)) := by
    dsimp [d, S]
    rw [pow_succ, pow_add, pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide]
    ring
  have hfirst' : 2187 ^ (n + 1) * (m + d) = 24 * (8 ^ k * (w + 2 ^ h * S)) + 3 := by
    rw [Nat.mul_add, hfirst, hd]
    ring
  have hlast' : (9 ^ k * (w + 2 ^ h * S)) % 2 ^ h = (9 ^ k * w) % 2 ^ h := by
    rw [show 9 ^ k * (w + 2 ^ h * S) = 9 ^ k * w + 2 ^ h * (9 ^ k * S) by ring,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd ⟨9 ^ k * S, rfl⟩, add_zero, Nat.mod_mod]
  have hdpos : 0 < d := by dsimp [d]; positivity
  have he := (oneHalving_contact (show 0 < m + d by omega) hfirst' (hgate _ hlast')).2.2
  have hA : 2048 ^ (n + 1) * d = 2 ^ (11 * n + 3 * k + 14 + h) := by
    dsimp [d]
    rw [← show (2 : ℕ) ^ 11 = 2048 by decide, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hB : 1024 * (2048 ^ n * d) = 2 ^ (11 * n + 3 * k + 13 + h) := by
    dsimp [d]
    rw [← show (2 : ℕ) ^ 10 = 1024 by decide, ← show (2 : ℕ) ^ 11 = 2048 by decide,
      ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hpos : 0 < 2048 ^ n * m := by positivity
  have ha : 17 ≤ 2048 ^ (n + 1) * m := by
    rw [show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring]
    omega
  simp only [Nat.mul_add, hA, hB] at he
  rw [show 2048 ^ (n + 1) * m + 2 ^ (11 * n + 3 * k + 14 + h) - 17 =
      2048 ^ (n + 1) * m - 17 + 2 ^ (11 * n + 3 * k + 14 + h) by omega,
    show 1024 * (2048 ^ n * m) + 2 ^ (11 * n + 3 * k + 13 + h) - 61 =
      1024 * (2048 ^ n * m) - 61 + 2 ^ (11 * n + 3 * k + 13 + h) by omega] at he
  exact he

private theorem twoHalving_countedContact {n k m w h : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m + 3 = 96 * (8 ^ k * w))
    (hgate : ∀ q, q % 2 ^ h = (3 * 9 ^ k * w) % 2 ^ h →
      shortcutStep^[h] (9 * q - 5) = shortcutStep^[h] (q - 5)) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 512 * (2048 ^ n * m) - 41
    let i := 11 * n + 3 * k + 16 + h
    let j := 11 * n + 3 * k + 14 + h
    0 < b ∧ b < a ∧ shortcutStep^[i] a = shortcutStep^[j] b ∧
      shortcutOddCount i a = shortcutOddCount j b := by
  obtain ⟨hb, hba, hhit⟩ := twoHalving_contact hm hfirst (hgate _ rfl)
  refine ⟨hb, hba, hhit, oddCount_of_shiftedContact hhit ?_⟩
  let d : ℕ := 2 ^ (3 * k + 5 + h)
  let S : ℕ := 729 * 2187 ^ n
  have hd : 2187 ^ (n + 1) * d = 96 * (8 ^ k * (2 ^ h * S)) := by
    dsimp [d, S]
    rw [pow_succ, pow_add, pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide]
    norm_num
    ring
  have hfirst' : 2187 ^ (n + 1) * (m + d) + 3 = 96 * (8 ^ k * (w + 2 ^ h * S)) := by
    rw [Nat.mul_add, show 2187 ^ (n + 1) * m + 2187 ^ (n + 1) * d + 3 =
      (2187 ^ (n + 1) * m + 3) + 2187 ^ (n + 1) * d by omega, hfirst, hd]
    ring
  have hlast' : (3 * 9 ^ k * (w + 2 ^ h * S)) % 2 ^ h = (3 * 9 ^ k * w) % 2 ^ h := by
    rw [show 3 * 9 ^ k * (w + 2 ^ h * S) = 3 * 9 ^ k * w + 2 ^ h * (3 * 9 ^ k * S) by ring,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd ⟨3 * 9 ^ k * S, rfl⟩, add_zero, Nat.mod_mod]
  have hdpos : 0 < d := by dsimp [d]; positivity
  have he := (twoHalving_contact (show 0 < m + d by omega) hfirst' (hgate _ hlast')).2.2
  have hA : 2048 ^ (n + 1) * d = 2 ^ (11 * n + 3 * k + 16 + h) := by
    dsimp [d]
    rw [← show (2 : ℕ) ^ 11 = 2048 by decide, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hB : 512 * (2048 ^ n * d) = 2 ^ (11 * n + 3 * k + 14 + h) := by
    dsimp [d]
    rw [← show (2 : ℕ) ^ 9 = 512 by decide, ← show (2 : ℕ) ^ 11 = 2048 by decide,
      ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hpos : 0 < 2048 ^ n * m := by positivity
  have ha : 17 ≤ 2048 ^ (n + 1) * m := by
    rw [show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring]
    omega
  simp only [Nat.mul_add, hA, hB] at he
  rw [show 2048 ^ (n + 1) * m + 2 ^ (11 * n + 3 * k + 16 + h) - 17 =
      2048 ^ (n + 1) * m - 17 + 2 ^ (11 * n + 3 * k + 16 + h) by omega,
    show 512 * (2048 ^ n * m) + 2 ^ (11 * n + 3 * k + 14 + h) - 41 =
      512 * (2048 ^ n * m) - 41 + 2 ^ (11 * n + 3 * k + 14 + h) by omega] at he
  exact he

/-- After the one-halving exit and a deep exit from the following minus-five
replay, a smaller origin arrives with the same odd count one shortcut earlier. -/
theorem signedSeventeen_oneHalving_followupDeepExit {n k m w : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m = 24 * (8 ^ k * w) + 3)
    (hlast : (9 ^ k * w) % 32 = 29) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 1024 * (2048 ^ n * m) - 61
    let i := 11 * n + 3 * k + 19
    let j := 11 * n + 3 * k + 18
    0 < b ∧ b < a ∧ shortcutStep^[i] a = shortcutStep^[j] b ∧
      shortcutOddCount i a = shortcutOddCount j b :=
  oneHalving_countedContact (h := 5) hm hfirst (fun _ hq => fiveExitGate (hq.trans hlast))

/-- The two-halving exit uses the same terminal pair with a smaller origin
two shortcuts earlier at the same odd count. The old arm takes `k + 1`
minus-five periods. -/
theorem signedSeventeen_twoHalving_followupDeepExit {n k m w : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m + 3 = 96 * (8 ^ k * w))
    (hlast : (3 * 9 ^ k * w) % 32 = 29) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 512 * (2048 ^ n * m) - 41
    let i := 11 * n + 3 * k + 21
    let j := 11 * n + 3 * k + 19
    0 < b ∧ b < a ∧ shortcutStep^[i] a = shortcutStep^[j] b ∧
      shortcutOddCount i a = shortcutOddCount j b :=
  twoHalving_countedContact (h := 5) hm hfirst (fun _ hq => fiveExitGate (hq.trans hlast))

private theorem fiveExit_twoFurtherHalvings {q : ℕ} (hphase : q % 128 = 81) :
    shortcutStep^[7] (9 * q - 5) = shortcutStep^[7] (q - 5) := by
  let t := q / 128
  have ht : q = 81 + 128 * t := by dsimp [t]; omega
  rw [show 9 * q - 5 = 724 + 2 ^ 7 * (9 * t) by rw [ht]; omega,
    show q - 5 = 76 + 2 ^ 7 * t by rw [ht]; omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[7] 724 = 17 by decide, show shortcutStep^[7] 76 = 17 by decide,
    show shortcutSlope 7 724 = 3 by decide, show shortcutSlope 7 76 = 27 by decide]
  omega

/-- At least two further halvings of the single-odd comparison state give a
smaller origin independent of the number of minus-five periods. -/
theorem signedSeventeen_oneHalving_followupTwoFurtherHalvings {n k m w : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m = 24 * (8 ^ k * w) + 3)
    (hphase : (9 ^ k * w) % 128 = 81) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 1024 * (2048 ^ n * m) - 61
    let i := 11 * n + 3 * k + 21
    let j := 11 * n + 3 * k + 20
    0 < b ∧ b < a ∧ shortcutStep^[i] a = shortcutStep^[j] b ∧
      shortcutOddCount i a = shortcutOddCount j b :=
  oneHalving_countedContact (h := 7) hm hfirst (fun _ hq => fiveExit_twoFurtherHalvings (hq.trans hphase))

/-- The two-halving initial exit has the same further-halving repair with
one extra original minus-five period and a two-shortcut saving. -/
theorem signedSeventeen_twoHalving_followupTwoFurtherHalvings {n k m w : ℕ} (hm : 0 < m)
    (hfirst : 2187 ^ (n + 1) * m + 3 = 96 * (8 ^ k * w))
    (hphase : (3 * 9 ^ k * w) % 128 = 81) :
    let a := 2048 ^ (n + 1) * m - 17
    let b := 512 * (2048 ^ n * m) - 41
    let i := 11 * n + 3 * k + 23
    let j := 11 * n + 3 * k + 21
    0 < b ∧ b < a ∧ shortcutStep^[i] a = shortcutStep^[j] b ∧
      shortcutOddCount i a = shortcutOddCount j b :=
  twoHalving_countedContact (h := 7) hm hfirst (fun _ hq => fiveExit_twoFurtherHalvings (hq.trans hphase))

#print axioms signedSeventeen_oneHalving_followupDeepExit
#print axioms signedSeventeen_twoHalving_followupDeepExit
#print axioms signedSeventeen_oneHalving_followupTwoFurtherHalvings
#print axioms signedSeventeen_twoHalving_followupTwoFurtherHalvings

private theorem fiveCyclePeriods {c : ℕ} (k u : ℕ) (hu : 0 < u) (hc : c = 7 ∨ c = 10) :
    shortcutStep^[3 * k] (8 ^ k * u - c) = 9 ^ k * u - c := by
  apply repeatedLift 3 8 9 c k u hu (by decide) (by decide)
  intro v hv
  rcases hc with rfl | rfl
  · exact liftedTrace 3 7 7 9 1 v (by omega) (by decide) (by decide) (by decide) (by decide)
  · by_cases hv' : v = 1
    · subst v
      decide
    · exact liftedTrace 3 10 10 9 2 v (by omega) (by decide) (by decide) (by decide) (by decide)

private theorem fiveCycleVisitor {c : ℕ} (j m : ℕ) (hj : 4 ≤ j) (hm : 0 < m)
    (hc : c = 7 ∨ c = 10) :
    ∃ b s, 0 < b ∧ b < 2 ^ (3 * j / 2) * m ∧ shortcutStep^[s] b = 3 ^ j * m - c := by
  let p := j / 2
  let r := j % 2
  let A := 8 ^ p * m
  have hjr : j = 2 * p + r := by dsimp [p, r]; omega
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hc' : 0 < c ∧ c ≤ 10 := by omega
  have hA : 64 ≤ A := by
    dsimp [A]
    calc
      (8 : ℕ) ^ 2 ≤ 8 ^ p := Nat.pow_le_pow_right (by decide) hp
      _ ≤ 8 ^ p * m := by simpa using Nat.mul_le_mul_left (8 ^ p) (show 1 ≤ m by omega)
  by_cases hr : r = 0
  · have hclock : 3 * j / 2 = 3 * p := by omega
    refine ⟨A - c, 3 * p, by omega, ?_, ?_⟩
    · rw [hclock, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide]
      change A - c < A
      omega
    · have hpow : 3 ^ j * m = 9 ^ p * m := by
        rw [hjr, hr, Nat.add_zero, pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
      rw [hpow]
      exact fiveCyclePeriods p m hm hc
  · have hr' : r = 1 := by dsimp [r] at *; omega
    have hclock : 3 * j / 2 = 3 * p + 1 := by omega
    have hB : 2 ^ (3 * j / 2) * m = 2 * A := by
      rw [hclock, pow_succ, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide]
      dsimp [A]
      ring
    have hpred : ∃ d, 0 < d ∧ d ≤ 7 ∧ shortcutStep (2 * A - d) = 3 * A - c := by
      rcases hc with rfl | rfl
      · have ht := liftedTrace 1 5 7 3 3 A (by omega)
          (by decide) (by decide) (by decide) (by decide)
        exact ⟨5, by decide, by decide, by simpa using ht⟩
      · have ht := liftedTrace 1 7 10 3 4 A (by omega)
          (by decide) (by decide) (by decide) (by decide)
        exact ⟨7, by decide, by decide, by simpa using ht⟩
    obtain ⟨d, hd, hd', hstep⟩ := hpred
    refine ⟨2 * A - d, 3 * p + 1, by omega, by rw [hB]; omega, ?_⟩
    rw [iterate_succ_apply, hstep, show 3 * A = 8 ^ p * (3 * m) by dsimp [A]; ring,
      fiveCyclePeriods p (3 * m) (by positivity) hc, hjr, hr', pow_succ, pow_mul,
      show (3 : ℕ) ^ 2 = 9 by decide]
    ring_nf

private theorem lowerTwoHalvingOrigin (n m : ℕ) (hm : 0 < m) :
    shortcutStep^[11 * n + 1] (1458 * (2048 ^ n * m) - 17) = 2187 ^ (n + 1) * m - 25 := by
  let u := 729 * (2187 ^ n * m)
  have hpos : 0 < 2187 ^ n * m := by positivity
  have ht : shortcutStep (2 * u - 17) = 3 * u - 25 := by
    have hzu : 9 ≤ u := by dsimp [u]; omega
    have htrace := liftedTrace 1 17 25 3 9 u hzu
      (by decide) (by decide) (by decide) (by decide)
    simpa using htrace
  rw [show 1458 * (2048 ^ n * m) = 2048 ^ n * (1458 * m) by ring,
    Nat.add_comm (11 * n) 1, iterate_add_apply,
    shortcutIterate_minusSeventeenBlocks n (1458 * m) (by positivity),
    Function.iterate_one, show 2187 ^ n * (1458 * m) = 2 * u by dsimp [u]; ring, ht,
    show 3 * u = 2187 ^ (n + 1) * m by dsimp [u]; rw [pow_succ]; ring]

private theorem lowerOneHalvingOrigin (n m : ℕ) (hm : 0 < m) :
    shortcutStep^[11 * n + 6] (1728 * (2048 ^ n * m) - 17) =
      3 * (2187 ^ (n + 1) * m) - 61 := by
  let u := 27 * (2187 ^ n * m)
  have hu : 0 < u := by dsimp [u]; positivity
  have ht := liftedTrace 6 17 61 243 1 u (by omega)
    (by decide) (by decide) (by decide) (by decide)
  rw [show 1728 * (2048 ^ n * m) = 2048 ^ n * (1728 * m) by ring,
    Nat.add_comm (11 * n) 6, iterate_add_apply,
    shortcutIterate_minusSeventeenBlocks n (1728 * m) (by positivity),
    show 2187 ^ n * (1728 * m) = 2 ^ 6 * u by dsimp [u]; ring, ht,
    show 243 * u = 3 * (2187 ^ (n + 1) * m) by dsimp [u]; rw [pow_succ]; ring]

private theorem adjacentTernaryPhases {v : ℕ} (hv : v % 4 = 3) :
    shortcutStep^[2] (v - 1) = shortcutStep^[2] (3 * v - 1) := by
  have hvpos : 0 < v := by omega
  have hh : 3 ^ (0 : ℕ) * v % 4 = 3 := by simpa using hv
  have ht := allOddExit_shortcutMerger (j := 0) hvpos hh
  simp only [add_zero, zero_add, pow_zero, pow_one, one_mul] at ht
  have he : ¬ Even (2 * v - 1) := by rw [Nat.even_iff]; omega
  have hstep : shortcutStep (2 * v - 1) = 3 * v - 1 := by
    rw [shortcutStep, ite_eq_right he]
    omega
  rw [show 3 = 2 + 1 by decide, iterate_add_apply, Function.iterate_one, hstep] at ht
  exact ht.symm

private theorem laterTwoHalvingGate {h v V : ℕ} (hpos : 1 ≤ h) (hv : Odd v)
    (hV : V = 1 + 2 ^ (h + 2) * v) (hphase : 2 ≤ h ∨ (3 ^ h * v) % 4 = 3) :
    shortcutStep^[h + 4] (V - 5) = shortcutStep^[h + 4] (3 * V - 7) ∨
      shortcutStep^[h + 4] (V - 5) = shortcutStep^[h + 4] (V - 7) := by
  have hvpos : 0 < v := hv.pos
  let A := 2 ^ h * v
  let W := 3 ^ (h - 1) * v
  let Z := 3 ^ h * v
  have hZ : Z = 3 * W := by
    dsimp [Z, W]
    nth_rw 1 [show h = h - 1 + 1 by omega]
    rw [pow_succ]
    ring
  have hV' : V = 1 + 4 * A := by rw [hV, pow_add]; dsimp [A]; norm_num; ring
  have hAlow : 1 ≤ A := by
    have hpos : 0 < A := by dsimp [A]; positivity
    omega
  have hL : shortcutStep^[h + 2] (V - 5) = Z - 1 := by
    rw [show V - 5 = 2 ^ 2 * (A - 1) by norm_num; omega, iterate_add_apply,
      shortcutFork_halvings]
    exact adaptive_odd_shift h v hvpos
  have hU : shortcutStep^[h + 2] (3 * V - 7) = 3 * Z - 1 := by
    rw [show 3 * V - 7 = 2 ^ 2 * (2 ^ h * (3 * v) - 1) by
      norm_num; rw [show 2 ^ h * (3 * v) = 3 * A by dsimp [A]; ring]; omega,
      iterate_add_apply, shortcutFork_halvings, adaptive_odd_shift _ _ (by positivity),
      show 3 ^ h * (3 * v) = 3 * Z by dsimp [Z]; ring]
  have hclock (x : ℕ) : shortcutStep^[h + 4] x = shortcutStep^[2] (shortcutStep^[h + 2] x) := by
    rw [show h + 4 = 2 + (h + 2) by omega, iterate_add_apply]
  by_cases hmod : Z % 4 = 3
  · left
    rw [hclock (V - 5), hclock (3 * V - 7), hL, hU]
    exact adjacentTernaryPhases hmod
  have hh : 2 ≤ h := hphase.resolve_right hmod
  have hD : shortcutStep^[h + 2] (V - 7) = W - 1 := by
    let u := 2 ^ (h - 2) * v
    have hu : 0 < u := by dsimp [u]; positivity
    have hblock : shortcutStep^[4] (2 ^ 4 * u - 6) = 3 * u - 1 :=
      liftedTrace 4 6 1 3 1 u (by omega) (by decide) (by decide) (by decide) (by decide)
    have hform : V - 7 = 2 ^ 4 * u - 6 := by
      rw [hV, show h + 2 = 4 + (h - 2) by omega, pow_add, mul_assoc]
      change 1 + 2 ^ 4 * u - 7 = _
      omega
    rw [hform, show h + 2 = (h - 2) + 4 by omega, iterate_add_apply, hblock,
      show 3 * u = 2 ^ (h - 2) * (3 * v) by dsimp [u]; ring,
      adaptive_odd_shift _ _ (by positivity), show W = 3 ^ (h - 2) * (3 * v) by
        dsimp [W]; rw [show h - 1 = h - 2 + 1 by omega, pow_succ]; ring]
  have hZodd : Z % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow.mul hv)
  have hW : W % 4 = 3 := by omega
  right
  rw [hclock (V - 5), hclock (V - 7), hL, hD, hZ]
  exact (adjacentTernaryPhases hW).symm

private theorem earlierFiveOrigin {c : ℕ} (n m : ℕ) (hm : 0 < m) (hc : c = 7 ∨ c = 10) :
    ∃ b s, 0 < b ∧ b < 2048 ^ (n + 1) * m - 17 ∧
      shortcutStep^[s] b = 2187 ^ (n + 1) * m - c := by
  obtain ⟨b, s, hb, hba, hhit⟩ := fiveCycleVisitor (7 * (n + 1)) m (by omega) hm hc
  have hclock : 3 * (7 * (n + 1)) / 2 ≤ 11 * n + 10 := by omega
  have hbound := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hclock)
  have hscale : 2 ^ (11 * n + 10) * m = 1024 * (2048 ^ n * m) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 11 = 2048 by decide,
      show (2 : ℕ) ^ 10 = 1024 by decide]
    ring
  have hOldScale : 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) := by rw [pow_succ]; ring
  have hp : 0 < 2048 ^ n * m := by positivity
  rw [hscale] at hbound
  refine ⟨b, s, hb, by rw [hOldScale]; omega, ?_⟩
  simpa only [pow_mul, show (3 : ℕ) ^ 7 = 2187 by decide] using hhit

private theorem smallerFromBothPhases {a b c V h i j l : ℕ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hca : c < a)
    (haHit : shortcutStep^[i] a = V - 5) (hbHit : shortcutStep^[j] b = 3 * V - 7)
    (hcHit : shortcutStep^[l] c = V - 7)
    (hgate : shortcutStep^[h] (V - 5) = shortcutStep^[h] (3 * V - 7) ∨
      shortcutStep^[h] (V - 5) = shortcutStep^[h] (V - 7)) : MeetsSmaller a := by
  obtain ⟨r, hr⟩ := exists_collatzIterate_eq_shortcutIterate (h + i) a
  rw [iterate_add_apply, haHit] at hr
  rcases hgate with hmerge | hmerge
  · obtain ⟨s, hs⟩ := exists_collatzIterate_eq_shortcutIterate (h + j) b
    rw [iterate_add_apply, hbHit] at hs
    exact ⟨b, r, s, hb, hba, hr.trans (hmerge.trans hs.symm)⟩
  · obtain ⟨s, hs⟩ := exists_collatzIterate_eq_shortcutIterate (h + l) c
    rw [iterate_add_apply, hcHit] at hs
    exact ⟨c, r, s, hc, hca, hr.trans (hmerge.trans hs.symm)⟩

private theorem twoHalving_followupPhase {n k m t h : ℕ}
    (hm : 0 < m) (ht : 0 < t)
    (hfirst : 2187 ^ (n + 1) * m + 3 = 4 * (8 ^ k * t))
    (hgate : let V := 9 ^ k * t;
      shortcutStep^[h] (V - 5) = shortcutStep^[h] (3 * V - 7) ∨
        shortcutStep^[h] (V - 5) = shortcutStep^[h] (V - 7)) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) := by
  let a := 2048 ^ (n + 1) * m - 17
  let N := 2187 ^ (n + 1) * m
  let A := 8 ^ k * t
  let V := 9 ^ k * t
  let c := 1458 * (2048 ^ n * m) - 17
  change N + 3 = 4 * A at hfirst
  have hA : 7 ≤ A := by
    have hN : N = 2187 * (2187 ^ n * m) := by dsimp [N]; rw [pow_succ]; ring
    have hpos : 0 < 2187 ^ n * m := by positivity
    omega
  have ho : shortcutStep^[2 + 3 * k] (N - 17) = V - 5 := by
    rw [Nat.add_comm 2, iterate_add_apply, show N - 17 = 2 ^ 2 * (A - 5) by norm_num; omega,
      shortcutFork_halvings]
    exact fivePeriods k t ht
  have hU : shortcutStep^[2 + 3 * k] (N - 7) = 3 * V - 7 := by
    have ht' := liftedTrace 2 10 7 3 3 A (by omega)
      (by decide) (by decide) (by decide) (by decide)
    change shortcutStep^[2] (4 * A - 10) = 3 * A - 7 at ht'
    rw [Nat.add_comm 2, iterate_add_apply, show N - 7 = 4 * A - 10 by omega, ht',
      show 3 * A = 8 ^ k * (3 * t) by dsimp [A]; ring,
      fiveCyclePeriods k (3 * t) (by positivity) (Or.inl rfl),
      show 9 ^ k * (3 * t) = 3 * V by dsimp [V]; ring]
  have hD : shortcutStep^[2 + 3 * k] (N - 25) = V - 7 := by
    rw [Nat.add_comm 2, iterate_add_apply, show N - 25 = 2 ^ 2 * (A - 7) by norm_num; omega,
      shortcutFork_halvings]
    exact fiveCyclePeriods k t ht (Or.inl rfl)
  have hOld : shortcutStep^[(2 + 3 * k) + 11 * (n + 1)] a = V - 5 := by
    rw [iterate_add_apply, show a = 2048 ^ (n + 1) * m - 17 by rfl,
      shortcutIterate_minusSeventeenBlocks (n + 1) m hm, ho]
  obtain ⟨b, s, hb, hba, hhit⟩ := earlierFiveOrigin n m hm (Or.inl rfl)
  have hbHit : shortcutStep^[(2 + 3 * k) + s] b = 3 * V - 7 := by
    rw [iterate_add_apply, hhit, hU]
  have hcHit : shortcutStep^[(2 + 3 * k) + (11 * n + 1)] c = V - 7 := by
    rw [iterate_add_apply, show c = 1458 * (2048 ^ n * m) - 17 by rfl,
      lowerTwoHalvingOrigin n m hm, hD]
  have hp : 0 < 2048 ^ n * m := by positivity
  have hca : 0 < c ∧ c < a := by
    dsimp [c, a]
    rw [show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring]
    omega
  exact smallerFromBothPhases hb hba hca.1 hca.2 hOld hbHit hcHit hgate

private theorem oneHalving_followupPhase {n k m t h : ℕ}
    (hm : 0 < m) (ht : 0 < t)
    (hfirst : 2187 ^ (n + 1) * m = 64 * (8 ^ k * t) + 3)
    (hgate : let V := 27 * (9 ^ k * t);
      shortcutStep^[h] (V - 5) = shortcutStep^[h] (3 * V - 7) ∨
        shortcutStep^[h] (V - 5) = shortcutStep^[h] (V - 7)) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) := by
  let a := 2048 ^ (n + 1) * m - 17
  let N := 2187 ^ (n + 1) * m
  let A := 8 ^ k * t
  let V := 27 * (9 ^ k * t)
  let c := 1728 * (2048 ^ n * m) - 17
  change N = 64 * A + 3 at hfirst
  have hA : 0 < A := by dsimp [A]; positivity
  have ho : shortcutStep^[3 * k + 6] (N - 17) = V - 5 := by
    have ht' := liftedTrace 3 14 5 3 2 (8 * A) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    change shortcutStep^[3] (8 * (8 * A) - 14) = 3 * (8 * A) - 5 at ht'
    rw [show 3 * k + 6 = 3 * (k + 1) + 3 by omega, iterate_add_apply,
      show N - 17 = 8 * (8 * A) - 14 by omega, ht',
      show 3 * (8 * A) = 8 ^ (k + 1) * (3 * t) by dsimp [A]; rw [pow_succ]; ring,
      fivePeriods (k + 1) (3 * t) (by positivity),
      show 9 ^ (k + 1) * (3 * t) = V by dsimp [V]; rw [pow_succ]; ring]
  have hU : shortcutStep^[3 * k + 6] (N - 10) = 3 * V - 7 := by
    have ht' := liftedTrace 3 7 7 9 1 (8 * A) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    change shortcutStep^[3] (8 * (8 * A) - 7) = 9 * (8 * A) - 7 at ht'
    rw [show 3 * k + 6 = 3 * (k + 1) + 3 by omega, iterate_add_apply,
      show N - 10 = 8 * (8 * A) - 7 by omega, ht',
      show 9 * (8 * A) = 8 ^ (k + 1) * (9 * t) by dsimp [A]; rw [pow_succ]; ring,
      fiveCyclePeriods (k + 1) (9 * t) (by positivity) (Or.inl rfl),
      show 9 ^ (k + 1) * (9 * t) = 3 * V by dsimp [V]; rw [pow_succ]; ring]
  have hD : shortcutStep^[3 * k + 6] (3 * N - 61) = V - 7 := by
    have ht' := liftedTrace 6 52 7 9 1 (3 * A) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    change shortcutStep^[6] (64 * (3 * A) - 52) = 9 * (3 * A) - 7 at ht'
    rw [iterate_add_apply, show 3 * N - 61 = 64 * (3 * A) - 52 by omega, ht',
      show 9 * (3 * A) = 8 ^ k * (27 * t) by dsimp [A]; ring,
      fiveCyclePeriods k (27 * t) (by positivity) (Or.inl rfl),
      show 9 ^ k * (27 * t) = V by dsimp [V]; ring]
  have hOld : shortcutStep^[(3 * k + 6) + 11 * (n + 1)] a = V - 5 := by
    rw [iterate_add_apply, show a = 2048 ^ (n + 1) * m - 17 by rfl,
      shortcutIterate_minusSeventeenBlocks (n + 1) m hm, ho]
  obtain ⟨b, s, hb, hba, hhit⟩ := earlierFiveOrigin n m hm (Or.inr rfl)
  have hbHit : shortcutStep^[(3 * k + 6) + s] b = 3 * V - 7 := by
    rw [iterate_add_apply, hhit, hU]
  have hcHit : shortcutStep^[(3 * k + 6) + (11 * n + 6)] c = V - 7 := by
    rw [iterate_add_apply, show c = 1728 * (2048 ^ n * m) - 17 by rfl,
      lowerOneHalvingOrigin n m hm, hD]
  have hp : 0 < 2048 ^ n * m := by positivity
  have hca : 0 < c ∧ c < a := by
    dsimp [c, a]
    rw [show 2048 ^ (n + 1) * m = 2048 * (2048 ^ n * m) by rw [pow_succ]; ring]
    omega
  exact smallerFromBothPhases hb hba hca.1 hca.2 hOld hbHit hcHit hgate

/-- After two halvings at each break and a later odd run of length at least
two, one of two smaller starts reaches the old orbit. -/
theorem signedSeventeen_twoHalving_followupTwoHalving {n k m t h v : ℕ}
    (hm : 0 < m) (ht : 0 < t) (hh : 2 ≤ h) (hv : Odd v)
    (hfirst : 2187 ^ (n + 1) * m + 3 = 4 * (8 ^ k * t))
    (hsecond : 9 ^ k * t = 1 + 2 ^ (h + 2) * v) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) :=
  twoHalving_followupPhase hm ht hfirst (laterTwoHalvingGate (by omega) hv hsecond (Or.inl hh))

/-- After the one-halving exit and a nonempty minus-five replay ending with
two halvings, an odd run of length at least two also gives a smaller start. -/
theorem signedSeventeen_oneHalving_followupTwoHalving {n k m t h v : ℕ}
    (hm : 0 < m) (ht : 0 < t) (hh : 2 ≤ h) (hv : Odd v)
    (hfirst : 2187 ^ (n + 1) * m = 64 * (8 ^ k * t) + 3)
    (hsecond : 27 * (9 ^ k * t) = 1 + 2 ^ (h + 2) * v) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) :=
  oneHalving_followupPhase hm ht hfirst (laterTwoHalvingGate (by omega) hv hsecond (Or.inl hh))

#print axioms signedSeventeen_twoHalving_followupTwoHalving
#print axioms signedSeventeen_oneHalving_followupTwoHalving

private theorem minusOneRepair_afterOdd {V : ℕ} (hV : V % 64 = 57) :
    shortcutStep^[6] (9 * V - 1) = shortcutStep^[6] (V - 5) := by
  let q := V / 64
  have hq : V = 57 + 64 * q := by dsimp [q]; omega
  rw [show 9 * V - 1 = 2 ^ 6 * (8 + 9 * q) by rw [hq]; norm_num; omega,
    shortcutFork_halvings,
    show V - 5 = 52 + 2 ^ 6 * q by rw [hq]; norm_num; omega,
    shortcutIterate_add_pow, show shortcutStep^[6] 52 = 8 by decide,
    show shortcutSlope 6 52 = 9 by decide]

private theorem minusOneRepair_afterEvenOdd {V : ℕ} (hV : V % 128 = 25) :
    shortcutStep^[7] (V - 1) = shortcutStep^[7] (V - 5) := by
  let q := V / 128
  have hq : V = 25 + 128 * q := by dsimp [q]; omega
  rw [show V - 1 = 24 + 2 ^ 7 * q by rw [hq]; omega,
    show V - 5 = 20 + 2 ^ 7 * q by rw [hq]; omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[7] 24 = 2 by decide, show shortcutStep^[7] 20 = 2 by decide,
    show shortcutSlope 7 24 = 9 by decide, show shortcutSlope 7 20 = 9 by decide]

private theorem minusOneRepair_afterFourHalvings {V : ℕ} (hV : V % 32 = 21) :
    shortcutStep^[5] (V - 1) = shortcutStep^[5] (V - 5) := by
  let q := V / 32
  have hq : V = 21 + 32 * q := by dsimp [q]; omega
  rw [show V - 1 = 20 + 2 ^ 5 * q by rw [hq]; omega,
    show V - 5 = 16 + 2 ^ 5 * q by rw [hq]; omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[5] 20 = 2 by decide, show shortcutStep^[5] 16 = 2 by decide,
    show shortcutSlope 5 20 = 3 by decide, show shortcutSlope 5 16 = 3 by decide]

private theorem minusOneRepair_scale (k d u : ℕ) :
    3 * (2 ^ k * (2 ^ (2 * k + d) * u)) = (3 * 2 ^ d) * (8 ^ k * u) := by
  have hpow : (2 : ℕ) ^ k * 4 ^ k = 8 ^ k := by rw [← mul_pow, show (2 : ℕ) * 4 = 8 by decide]
  rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, ← hpow]
  ring

private theorem minusOneRepair_bound {n k j m u : ℕ} (hm : 0 < m)
    (hgrowth : 2187 ^ (n + 1) ≤ 2 ^ k * 2048 ^ (n + 1))
    (hsize : 3 * (2 ^ k * (2 ^ (j + 2) * u)) ≤ 2 * (2187 ^ (n + 1) * m + 3)) :
    2 ^ (j + 2) * u + 16 < 2048 ^ (n + 1) * m := by
  let A := 2048 ^ (n + 1) * m
  let N := 2187 ^ (n + 1) * m
  change 2 ^ (j + 2) * u + 16 < A
  change _ ≤ 2 * (N + 3) at hsize
  have hbase : 2048 ≤ A := by
    have hp : 0 < 2048 ^ n * m := by positivity
    dsimp [A]
    rw [pow_succ, show 2048 ^ n * 2048 * m = 2048 * (2048 ^ n * m) by ring]
    omega
  have hg : N ≤ 2 ^ k * A := by
    dsimp [N, A]
    simpa only [mul_assoc] using Nat.mul_le_mul_right m hgrowth
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  have hthree : 3 ≤ 2 ^ k * 3 := by omega
  have hmul : 2 ^ k * (3 * (2 ^ (j + 2) * u)) ≤ 2 ^ k * (2 * A + 6) := calc
    _ = 3 * (2 ^ k * (2 ^ (j + 2) * u)) := by ring
    _ ≤ 2 * (N + 3) := hsize
    _ ≤ 2 * (2 ^ k * A + 2 ^ k * 3) := Nat.mul_le_mul_left 2 (Nat.add_le_add hg hthree)
    _ = _ := by ring
  have hbound := Nat.le_of_mul_le_mul_left hmul hp
  omega

private theorem smallerFromMinusOneRepair {A j u h : ℕ} (hj : 0 < j) (hu : 0 < u)
    (hbound : 2 ^ (j + 2) * u + 16 < A)
    (hold : shortcutStep^[h] (A - 17) = 3 ^ j * u - 5)
    (hphase : ((3 ^ j * u) % 64 = 57 ∨ (3 ^ j * u) % 128 = 25) ∨ (3 ^ j * u) % 32 = 21) :
    MeetsSmaller (A - 17) := by
  have merge (d t : ℕ) (hd : d ≤ 2)
      (ht : shortcutStep^[t] (3 ^ d * (3 ^ j * u) - 1) = shortcutStep^[t] (3 ^ j * u - 5)) :
      MeetsSmaller (A - 17) := by
    let b := 2 ^ (j + d) * u - 1
    have htwo : 2 ≤ (2 : ℕ) ^ (j + d) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ j + d)
    have hpos := Nat.mul_le_mul_left (2 ^ (j + d)) (show 1 ≤ u by omega)
    simp only [Nat.mul_one] at hpos
    have hle := Nat.mul_le_mul_right u
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show j + d ≤ j + 2 by omega))
    have hside : shortcutStep^[j + d] b = 3 ^ d * (3 ^ j * u) - 1 := by
      change shortcutStep^[j + d] (2 ^ (j + d) * u - 1) = _
      rw [adaptive_odd_shift _ _ hu, pow_add,
        show 3 ^ j * 3 ^ d * u = 3 ^ d * (3 ^ j * u) by ring]
    obtain ⟨r, hr⟩ := exists_collatzIterate_eq_shortcutIterate (t + h) (A - 17)
    obtain ⟨s, hs⟩ := exists_collatzIterate_eq_shortcutIterate (t + (j + d)) b
    rw [iterate_add_apply, hold] at hr
    rw [iterate_add_apply, hside] at hs
    exact ⟨b, r, s, by dsimp [b]; omega, by dsimp [b]; omega, hr.trans (ht.symm.trans hs.symm)⟩
  rcases hphase with (hodd | heven) | hfour
  · apply merge 2 6 (by decide)
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using minusOneRepair_afterOdd hodd
  · apply merge 0 7 (by decide)
    simpa only [pow_zero, one_mul] using minusOneRepair_afterEvenOdd heven
  · apply merge 0 5 (by decide)
    simpa only [pow_zero, one_mul] using minusOneRepair_afterFourHalvings hfour

private theorem oneHalving_followupMinusOne {n k m u : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hgrowth : 2187 ^ (n + 1) ≤ 2 ^ k * 2048 ^ (n + 1))
    (hfirst : 2187 ^ (n + 1) * m = 24 * (8 ^ k * u) + 3)
    (hphase : ((9 * (9 ^ k * u)) % 64 = 57 ∨ (9 * (9 ^ k * u)) % 128 = 25) ∨
      (9 * (9 ^ k * u)) % 32 = 21) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) := by
  let A := 2048 ^ (n + 1) * m
  let N := 2187 ^ (n + 1) * m
  let U := 8 ^ k * u
  have hU : 0 < U := by dsimp [U]; positivity
  have hsize : 3 * (2 ^ k * (2 ^ ((2 * k + 2) + 2) * u)) ≤ 2 * (N + 3) := by
    rw [show (2 * k + 2) + 2 = 2 * k + 4 by omega, minusOneRepair_scale]
    change 48 * U ≤ 2 * (N + 3)
    change N = 24 * U + 3 at hfirst
    omega
  have hV : 3 ^ (2 * k + 2) * u = 9 * (9 ^ k * u) := by
    rw [pow_add, pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
    ring
  have htail : shortcutStep^[3 + 3 * k] (N - 17) = 3 ^ (2 * k + 2) * u - 5 := by
    change N = 24 * U + 3 at hfirst
    have he := liftedTrace 3 14 5 3 2 (3 * U) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    rw [Nat.add_comm 3, iterate_add_apply, show N - 17 = 2 ^ 3 * (3 * U) - 14 by norm_num; omega,
      he, show 3 * (3 * U) = 8 ^ k * (9 * u) by dsimp [U]; ring,
      fivePeriods k (9 * u) (by positivity), hV,
      show 9 ^ k * (9 * u) = 9 * (9 ^ k * u) by ring]
  have hold : shortcutStep^[(3 + 3 * k) + 11 * (n + 1)] (A - 17) = 3 ^ (2 * k + 2) * u - 5 := by
    rw [iterate_add_apply, show A = 2048 ^ (n + 1) * m by rfl,
      shortcutIterate_minusSeventeenBlocks (n + 1) m hm]
    exact htail
  exact smallerFromMinusOneRepair (by omega : 0 < 2 * k + 2) hu
    (minusOneRepair_bound hm hgrowth hsize) hold (by simpa only [hV] using hphase)

private theorem twoHalving_followupMinusOne {n k m u : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hgrowth : 2187 ^ (n + 1) ≤ 2 ^ k * 2048 ^ (n + 1))
    (hfirst : 2187 ^ (n + 1) * m + 3 = 12 * (8 ^ k * u))
    (hphase : ((3 * (9 ^ k * u)) % 64 = 57 ∨ (3 * (9 ^ k * u)) % 128 = 25) ∨
      (3 * (9 ^ k * u)) % 32 = 21) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) := by
  let A := 2048 ^ (n + 1) * m
  let N := 2187 ^ (n + 1) * m
  let U := 8 ^ k * u
  have hU : 0 < U := by dsimp [U]; positivity
  have hsize : 3 * (2 ^ k * (2 ^ ((2 * k + 1) + 2) * u)) ≤ 2 * (N + 3) := by
    rw [show (2 * k + 1) + 2 = 2 * k + 3 by omega, minusOneRepair_scale]
    change 24 * U ≤ 2 * (N + 3)
    change N + 3 = 12 * U at hfirst
    omega
  have hV : 3 ^ (2 * k + 1) * u = 3 * (9 ^ k * u) := by
    rw [pow_add, pow_mul, pow_one, show (3 : ℕ) ^ 2 = 9 by decide]
    ring
  have htail : shortcutStep^[2 + 3 * k] (N - 17) = 3 ^ (2 * k + 1) * u - 5 := by
    change N + 3 = 12 * U at hfirst
    rw [Nat.add_comm 2, iterate_add_apply, show N - 17 = 2 ^ 2 * (3 * U - 5) by norm_num; omega,
      shortcutFork_halvings, show 3 * U = 8 ^ k * (3 * u) by dsimp [U]; ring,
      fivePeriods k (3 * u) (by positivity), hV,
      show 9 ^ k * (3 * u) = 3 * (9 ^ k * u) by ring]
  have hold : shortcutStep^[(2 + 3 * k) + 11 * (n + 1)] (A - 17) = 3 ^ (2 * k + 1) * u - 5 := by
    rw [iterate_add_apply, show A = 2048 ^ (n + 1) * m by rfl,
      shortcutIterate_minusSeventeenBlocks (n + 1) m hm]
    exact htail
  exact smallerFromMinusOneRepair (by omega : 0 < 2 * k + 1) hu
    (minusOneRepair_bound hm hgrowth hsize) hold (by simpa only [hV] using hphase)

/-- After a one-halving exit, consecutive odd shortcuts give a smaller
start in the two listed phases when the minus-five replay is long enough. -/
theorem signedSeventeen_oneHalving_followupSingleOdd {n k m u : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hgrowth : 2187 ^ (n + 1) ≤ 2 ^ k * 2048 ^ (n + 1))
    (hfirst : 2187 ^ (n + 1) * m = 24 * (8 ^ k * u) + 3)
    (hphase : (9 * (9 ^ k * u)) % 64 = 57 ∨ (9 * (9 ^ k * u)) % 128 = 25) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) :=
  oneHalving_followupMinusOne hm hu hgrowth hfirst (Or.inl hphase)

/-- The two-halving exit admits the same repair at the corresponding phases. -/
theorem signedSeventeen_twoHalvings_followupSingleOdd {n k m u : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hgrowth : 2187 ^ (n + 1) ≤ 2 ^ k * 2048 ^ (n + 1))
    (hfirst : 2187 ^ (n + 1) * m + 3 = 12 * (8 ^ k * u))
    (hphase : (3 * (9 ^ k * u)) % 64 = 57 ∨ (3 * (9 ^ k * u)) % 128 = 25) :
    MeetsSmaller (2048 ^ (n + 1) * m - 17) :=
  twoHalving_followupMinusOne hm hu hgrowth hfirst (Or.inl hphase)

#print axioms signedSeventeen_oneHalving_followupSingleOdd
#print axioms signedSeventeen_twoHalvings_followupSingleOdd

private theorem smallerOfShortcutContact {a b i j : ℕ} (hb : 0 < b) (hba : b < a)
    (hcontact : shortcutStep^[i] a = shortcutStep^[j] b) : MeetsSmaller a := by
  obtain ⟨r, hr⟩ := exists_collatzIterate_eq_shortcutIterate i a
  obtain ⟨s, hs⟩ := exists_collatzIterate_eq_shortcutIterate j b
  exact ⟨b, r, s, hb, hba, hr.trans (hcontact.trans hs.symm)⟩

private theorem fiveReplay_twoHalvings_cases {a V : ℕ} (hV : 1 < V) (hexit : V % 8 = 1)
    (hneighbors : ∀ (h v : ℕ), 1 ≤ h → Odd v → V = 1 + 2 ^ (h + 2) * v →
      (2 ≤ h ∨ (3 ^ h * v) % 4 = 3) → MeetsSmaller a)
    (hsingle : V % 64 = 57 ∨ V % 128 = 25 → MeetsSmaller a)
    (hfurther : V % 128 = 89 → MeetsSmaller a) : MeetsSmaller a := by
  by_cases hlong : V % 16 = 1
  · obtain ⟨e, v, hv, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd (show V - 1 ≠ 0 by omega)
    have hvmod := Nat.odd_iff.mp hv
    have he : 4 ≤ e := by
      by_contra! he
      interval_cases e <;> norm_num at hfactor <;> omega
    refine hneighbors (e - 2) v (by omega) hv ?_ (Or.inl (by omega))
    rw [show e - 2 + 2 = e by omega]
    omega
  by_cases hupper : V % 32 = 9
  · let v := V / 8
    have hv : Odd v := Nat.odd_iff.mpr (by dsimp [v]; omega)
    refine hneighbors 1 v (by decide) hv ?_ (Or.inr ?_)
    · change V = 1 + 8 * v
      dsimp [v]
      omega
    · change (3 * v) % 4 = 3
      dsimp [v]
      omega
  by_cases hquarter : V % 128 = 89
  · exact hfurther hquarter
  · exact hsingle (by omega)

private theorem fiveReplay_threeHalvings {V : ℕ} (hV : V % 16 = 13) :
    shortcutStep^[4] (V - 5) = shortcutStep^[4] (3 * V - 7) := by
  let q := V / 16
  have hq : V = 13 + 16 * q := by dsimp [q]; omega
  rw [show V - 5 = 8 + 2 ^ 4 * q by rw [hq]; omega,
    show 3 * V - 7 = 32 + 2 ^ 4 * (3 * q) by rw [hq]; omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[4] 8 = 2 by decide, show shortcutStep^[4] 32 = 2 by decide,
    show shortcutSlope 4 8 = 3 by decide, show shortcutSlope 4 32 = 1 by decide, one_mul]

private theorem fiveReplay_exit_cases {a V : ℕ} (hV : 1 < V) (hexit : V % 4 = 1)
    (hpair : ∀ h, (shortcutStep^[h] (V - 5) = shortcutStep^[h] (3 * V - 7) ∨
      shortcutStep^[h] (V - 5) = shortcutStep^[h] (V - 7)) → MeetsSmaller a)
    (hminusOne : (V % 64 = 57 ∨ V % 128 = 25) ∨ V % 32 = 21 → MeetsSmaller a)
    (hfurther : V % 128 = 89 → MeetsSmaller a) (hdeep : V % 32 = 5 → MeetsSmaller a) :
    MeetsSmaller a := by
  by_cases htwo : V % 8 = 1
  · exact fiveReplay_twoHalvings_cases hV htwo
      (fun _ _ hpos hv hshape hphase => hpair _ (laterTwoHalvingGate hpos hv hshape hphase))
      (fun hphase => hminusOne (Or.inl hphase)) hfurther
  by_cases hthree : V % 16 = 13
  · exact hpair 4 (Or.inl (fiveReplay_threeHalvings hthree))
  by_cases hfour : V % 32 = 21
  · exact hminusOne (Or.inr hfour)
  exact hdeep (by omega)

/-- After a one-halving initial exit, a sufficiently long minus-five replay
ending with at least two halvings always gives a smaller start. -/
theorem signedSeventeen_oneHalving_followupAtLeastTwoHalvings {n k m u : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hgrowth : 2187 ^ (n + 1) ≤ 2 ^ (k + 1) * 2048 ^ (n + 1))
    (hfirst : 2187 ^ (n + 1) * m = 192 * (8 ^ k * u) + 3)
    (hexit : (81 * (9 ^ k * u)) % 4 = 1) : MeetsSmaller (2048 ^ (n + 1) * m - 17) := by
  let V := 81 * (9 ^ k * u)
  have hVpos : 1 < V := by
    have hp : 0 < 9 ^ k * u := by positivity
    dsimp [V]
    omega
  have hfirst' : 2187 ^ (n + 1) * m = 24 * (8 ^ (k + 1) * u) + 3 := by
    rw [hfirst, pow_succ]
    ring
  have hVmul : 9 * (9 ^ (k + 1) * u) = V := by dsimp [V]; rw [pow_succ]; ring
  apply fiveReplay_exit_cases hVpos hexit
  · intro h hgate
    have hf : 2187 ^ (n + 1) * m = 64 * (8 ^ k * (3 * u)) + 3 := by rw [hfirst]; ring
    have hs : 27 * (9 ^ k * (3 * u)) = V := by dsimp [V]; ring
    exact oneHalving_followupPhase hm (by positivity) hf (by simpa only [hs] using hgate)
  · intro hphase
    exact oneHalving_followupMinusOne hm hu hgrowth hfirst' (by simpa only [hVmul] using hphase)
  · intro hphase
    have hF : (9 ^ (k + 1) * u) % 128 = 81 := by rw [← hVmul] at hphase; omega
    obtain ⟨hb, hba, hhit, _⟩ := signedSeventeen_oneHalving_followupTwoFurtherHalvings hm hfirst' hF
    exact smallerOfShortcutContact hb hba hhit
  · intro hphase
    have hF : (9 ^ (k + 1) * u) % 32 = 29 := by rw [← hVmul] at hphase; omega
    obtain ⟨hb, hba, hhit, _⟩ := signedSeventeen_oneHalving_followupDeepExit hm hfirst' hF
    exact smallerOfShortcutContact hb hba hhit

/-- The same conclusion holds after the two-halving initial exit. -/
theorem signedSeventeen_twoHalvings_followupAtLeastTwoHalvings {n k m u : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hgrowth : 2187 ^ (n + 1) ≤ 2 ^ (k + 1) * 2048 ^ (n + 1))
    (hfirst : 2187 ^ (n + 1) * m + 3 = 96 * (8 ^ k * u))
    (hexit : (27 * (9 ^ k * u)) % 4 = 1) : MeetsSmaller (2048 ^ (n + 1) * m - 17) := by
  let V := 27 * (9 ^ k * u)
  have hVpos : 1 < V := by
    have hp : 0 < 9 ^ k * u := by positivity
    dsimp [V]
    omega
  have hVmul : 9 * (3 * 9 ^ k * u) = V := by dsimp [V]; ring
  apply fiveReplay_exit_cases hVpos hexit
  · intro h hgate
    have hf : 2187 ^ (n + 1) * m + 3 = 4 * (8 ^ (k + 1) * (3 * u)) := by
      rw [hfirst, pow_succ]
      ring
    have hs : 9 ^ (k + 1) * (3 * u) = V := by dsimp [V]; rw [pow_succ]; ring
    exact twoHalving_followupPhase hm (by positivity) hf (by simpa only [hs] using hgate)
  · intro hphase
    have hf : 2187 ^ (n + 1) * m + 3 = 12 * (8 ^ (k + 1) * u) := by rw [hfirst, pow_succ]; ring
    have hs : 3 * (9 ^ (k + 1) * u) = V := by dsimp [V]; rw [pow_succ]; ring
    exact twoHalving_followupMinusOne hm hu hgrowth hf (by simpa only [hs] using hphase)
  · intro hphase
    have hF : (3 * 9 ^ k * u) % 128 = 81 := by rw [← hVmul] at hphase; omega
    obtain ⟨hb, hba, hhit, _⟩ := signedSeventeen_twoHalving_followupTwoFurtherHalvings hm hfirst hF
    exact smallerOfShortcutContact hb hba hhit
  · intro hphase
    have hF : (3 * 9 ^ k * u) % 32 = 29 := by rw [← hVmul] at hphase; omega
    obtain ⟨hb, hba, hhit, _⟩ := signedSeventeen_twoHalving_followupDeepExit hm hfirst hF
    exact smallerOfShortcutContact hb hba hhit

#print axioms signedSeventeen_oneHalving_followupAtLeastTwoHalvings
#print axioms signedSeventeen_twoHalvings_followupAtLeastTwoHalvings

end CollatzConjecture
