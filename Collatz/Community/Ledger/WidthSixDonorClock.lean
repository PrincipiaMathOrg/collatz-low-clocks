import Mathlib

/-! # Last meeting clock for reduced ordinary width-six donor paths

Formalizes findings n-a2fbf90991 (@deusalter). It builds on the negative-line identities of
n-f8d1cbecd9 and n-045cf8ae3c for the four fibres `h = 57, 59, 66, 72` of
`TriplingLongEvenReset.width_six_center`. At clock `N + l` (`N = 4h - 5`), on the dyadic leaf toward
`S = 0`, the upper endpoint is `A S - m` with `A = 3^M / 2^l` and `-m` on a signed cycle.
- For `h = 57, 59, 66`: `m = 1` and `M = e + l`, with `e = 141, 149, 164`.
- For `h = 72`: `l = 3q + r`, `M = 121 + 2q + (0,1,1)_r` and `m = (7,10,5)_r`.

The parent has slope `C = (32/9)(16/3)^h` in `S`, and an affordable endpoint has slope at most
`9C`.

**Model, kept explicit in the hypotheses.**
- A donor is a fixed word `s` of ordinary inverse shortcuts, `D z = 2z` and `I z = (2z-1)/3`,
  applied after the meeting clock.
- It must be integral on the whole physical progression. Two members suffice:
  `ValidUpTo s x0 n` and `ValidUpTo s (x0 + σ) n`.
- The stride `σ` has ternary valuation at most `M + h + 2`
  (`¬ 3^(M+h+3) ∣ σ`; no extra ternary refinement). A refinement by `3^p` replaces
  `T = h + 2` by `h + 2 + p` in `slope_bound`.
- The endpoint agrees with `-m` modulo `3^M`.
- The word is reduced: its first letter leaves the forward orbit of `-m`, because the cycle
  predecessor is the cancelled forward edge.

**Results.**
- `signed_bound`: on a reduced integral path from `-m`, `9^r ≤ m^2 (2r+1) 4^n`. It uses distinct
  magnitudes (`vals_injective`), the magnitude recurrence `b ↦ 2b`, `b ↦ (2b+1)/3`
  (`mag_invariant`) and `∏ (1 + 1/(2b))^2 ≤ 2r+1` over distinct `b` (`prod_sq_le`).
- `shadow`: the physical word is integral on `-m` through its first `M` odd inverses.
- `oddCount_le_of_not_dvd`: at most `M + T` odd inverses in total.
- `slope_bound`: `m^2 (2M+1) L^2 ≥ (2/3)^(2T)` for `L = 2^n / 3^r`.
- `unaffordable_of_good`: under `Good`, the endpoint slope `3^M 2^n / (2^l 3^r)` exceeds `9C`.
- `lastClock57/59/66`: no affordable reduced first meeting at any clock `≥ N`.
- `lastClock72_r0/r1/r2`: the same at every clock `≥ N + 676`.
- `not_good72_675`: the estimate fails at `N + 675`. That is a property of the estimate, not an
  optimal clock.

Earlier meeting clocks, independently funded sources and the other arm's payment are not
covered. -/

namespace CollatzConjecture.WidthSixDonorClock

open Finset

/-! ## Inverse words on `ℤ` -/

/-- One inverse shortcut on `ℤ`: `true` is the odd inverse `I z = (2z-1)/3`, `false` is `D z = 2z`. -/
def invStep (s : Bool) (z : ℤ) : ℤ := if s then (2 * z - 1) / 3 else 2 * z

/-- Values along a word `s : ℕ → Bool` started at `z0`; `vals s z0 k` is the value after `k` letters. -/
def vals (s : ℕ → Bool) (z0 : ℤ) : ℕ → ℤ
  | 0 => z0
  | k + 1 => invStep (s k) (vals s z0 k)

/-- The first `n` letters form an integral inverse path from `z0`: every odd inverse is applied
to a value `≡ 2 (mod 3)`. -/
def ValidUpTo (s : ℕ → Bool) (z0 : ℤ) (n : ℕ) : Prop :=
  ∀ k < n, s k = true → vals s z0 k % 3 = 2

/-- The number of odd inverses among the first `n` letters. -/
def oddCount (s : ℕ → Bool) (n : ℕ) : ℕ := ((range n).filter (fun k => s k = true)).card

theorem oddCount_zero (s : ℕ → Bool) : oddCount s 0 = 0 := by simp [oddCount]

theorem oddCount_succ (s : ℕ → Bool) (n : ℕ) :
    oddCount s (n + 1) = oddCount s n + (if s n = true then 1 else 0) := by
  unfold oddCount
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem oddCount_mono (s : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : oddCount s a ≤ oddCount s b :=
  card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

theorem oddCount_le_add (s : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    oddCount s b ≤ oddCount s a + (b - a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [oddCount_succ]
    split_ifs <;> omega

/-! ## The shortcut map on `ℤ` and reduced signed paths -/

/-- The shortcut map on `ℤ`. -/
def Tz (y : ℤ) : ℤ := if y % 2 = 0 then y / 2 else (3 * y + 1) / 2

theorem Tz_invStep {s : Bool} {z : ℤ} (h : s = true → z % 3 = 2) : Tz (invStep s z) = z := by
  cases s with
  | false =>
    show Tz (2 * z) = z
    unfold Tz
    split_ifs <;> omega
  | true =>
    have h3 := h rfl
    show Tz ((2 * z - 1) / 3) = z
    unfold Tz
    split_ifs <;> omega

theorem Tz_vals {s : ℕ → Bool} {z0 : ℤ} {n : ℕ} (hv : ValidUpTo s z0 n) {k : ℕ} (hk : k < n) :
    Tz (vals s z0 (k + 1)) = vals s z0 k :=
  Tz_invStep (hv k hk)

theorem iterate_vals {s : ℕ → Bool} {z0 : ℤ} {n : ℕ} (hv : ValidUpTo s z0 n) :
    ∀ d i, i + d ≤ n → Tz^[d] (vals s z0 (i + d)) = vals s z0 i := by
  intro d
  induction d with
  | zero => intro i _; rfl
  | succ d ih =>
    intro i hid
    rw [Function.iterate_succ_apply, show i + (d + 1) = (i + d) + 1 by omega,
      Tz_vals hv (by omega)]
    exact ih i (by omega)

/-- A reduced inverse path (its first letter leaves the forward orbit of the start) visits
pairwise distinct integers. -/
theorem vals_injective {s : ℕ → Bool} {z0 : ℤ} {n : ℕ} (hv : ValidUpTo s z0 n)
    (hoff : 0 < n → ∀ q, Tz^[q] z0 ≠ vals s z0 1) :
    ∀ i j, i ≤ n → j ≤ n → vals s z0 i = vals s z0 j → i = j := by
  have key : ∀ i j, i < j → j ≤ n → vals s z0 i ≠ vals s z0 j := by
    intro i j hij hjn heq
    have hper : Tz^[j - i] (vals s z0 j) = vals s z0 j := by
      have := iterate_vals hv (j - i) i (by omega)
      rw [show i + (j - i) = j by omega] at this
      rw [this, heq]
    have h1 : Tz^[j - 1] (vals s z0 j) = vals s z0 1 := by
      have := iterate_vals hv (j - 1) 1 (by omega)
      rwa [show 1 + (j - 1) = j by omega] at this
    have h0 : Tz^[j] (vals s z0 j) = z0 := by
      have := iterate_vals hv j 0 (by omega)
      rwa [show 0 + j = j by omega] at this
    apply hoff (by omega) (j - i - 1)
    calc Tz^[j - i - 1] z0 = Tz^[j - i - 1] (Tz^[j] (vals s z0 j)) := by rw [h0]
      _ = Tz^[(j - i - 1) + j] (vals s z0 j) := (Function.iterate_add_apply _ _ _ _).symm
      _ = Tz^[(j - 1) + (j - i)] (vals s z0 j) := by congr 1; omega
      _ = Tz^[j - 1] (Tz^[j - i] (vals s z0 j)) := Function.iterate_add_apply _ _ _ _
      _ = vals s z0 1 := by rw [hper, h1]
  intro i j hi hj heq
  rcases lt_trichotomy i j with h | h | h
  · exact absurd heq (key i j h hj)
  · exact h
  · exact absurd heq.symm (key j i h hi)

/-! ## Magnitudes along a negative path -/

theorem vals_neg {s : ℕ → Bool} {z0 : ℤ} (hz : z0 < 0) : ∀ k, vals s z0 k < 0 := by
  intro k
  induction k with
  | zero => exact hz
  | succ k ih =>
    show invStep (s k) (vals s z0 k) < 0
    unfold invStep
    split_ifs <;> omega

/-- `(1 + 1/(2j))^2 ≤ (2j+1)/(2j-1)`, telescoped over distinct positive integers. -/
theorem prod_sq_le (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j) :
    ∏ j ∈ S, (2 * j + 1) ^ 2 ≤ (2 * S.card + 1) * ∏ j ∈ S, (2 * j) ^ 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, 0 < j := fun j hj => hS j (mem_insert_of_mem hj)
    have han : a ∉ s := fun h => lt_irrefl a (ha a h)
    have ha1 : 0 < a := hS a (mem_insert_self a s)
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Finset.Ico 1 a := by
        intro j hj
        simp only [Finset.mem_Ico]
        exact ⟨hs j hj, ha j hj⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      omega
    rw [prod_insert han, prod_insert han, card_insert_of_notMem han]
    have ih' := ih hs
    have key : (2 * a + 1) ^ 2 * (2 * s.card + 1) ≤ (2 * (s.card + 1) + 1) * (2 * a) ^ 2 := by
      nlinarith [Nat.mul_le_mul_left a hcard]
    calc (2 * a + 1) ^ 2 * ∏ j ∈ s, (2 * j + 1) ^ 2
        ≤ (2 * a + 1) ^ 2 * ((2 * s.card + 1) * ∏ j ∈ s, (2 * j) ^ 2) := Nat.mul_le_mul_left _ ih'
      _ = ((2 * a + 1) ^ 2 * (2 * s.card + 1)) * ∏ j ∈ s, (2 * j) ^ 2 := by ring
      _ ≤ ((2 * (s.card + 1) + 1) * (2 * a) ^ 2) * ∏ j ∈ s, (2 * j) ^ 2 :=
          Nat.mul_le_mul_right _ key
      _ = (2 * (s.card + 1) + 1) * ((2 * a) ^ 2 * ∏ j ∈ s, (2 * j) ^ 2) := by ring

/-- The magnitude of a negative path. -/
def mag (s : ℕ → Bool) (z0 : ℤ) (k : ℕ) : ℕ := (-(vals s z0 k)).toNat

theorem mag_cast {s : ℕ → Bool} {z0 : ℤ} (hz : z0 < 0) (k : ℕ) :
    (mag s z0 k : ℤ) = -(vals s z0 k) := by
  unfold mag
  have := vals_neg (s := s) hz k
  omega

/-- The magnitude recurrence: `b ↦ 2b` and `b ↦ (2b+1)/3`, telescoped. -/
theorem mag_invariant {s : ℕ → Bool} {z0 : ℤ} {n : ℕ} (hz : z0 < 0) (hv : ValidUpTo s z0 n) :
    ∀ k ≤ n, mag s z0 k * 3 ^ oddCount s k * ∏ i ∈ (range k).filter (fun i => s i = true),
        (2 * mag s z0 i) =
      mag s z0 0 * 2 ^ k * ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [oddCount]
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    have hb := mag_cast (s := s) hz k
    have hb' := mag_cast (s := s) hz (k + 1)
    have hstep : vals s z0 (k + 1) = invStep (s k) (vals s z0 k) := rfl
    have hnot : k ∉ (range k).filter (fun i => s i = true) := by simp
    rw [oddCount_succ, range_add_one, filter_insert]
    by_cases hs : s k = true
    · have h3 := hv k (by omega) hs
      rw [if_pos hs, if_pos hs, prod_insert hnot, prod_insert hnot]
      have hrel : 3 * mag s z0 (k + 1) = 2 * mag s z0 k + 1 := by
        rw [hstep] at hb'
        unfold invStep at hb'
        rw [if_pos hs] at hb'
        omega
      calc mag s z0 (k + 1) * 3 ^ (oddCount s k + 1) *
            ((2 * mag s z0 k) * ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i))
          = (3 * mag s z0 (k + 1)) * 2 * (mag s z0 k * 3 ^ oddCount s k *
              ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i)) := by ring
        _ = (2 * mag s z0 k + 1) * 2 * (mag s z0 0 * 2 ^ k *
              ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i + 1)) := by
            rw [hrel, IH]
        _ = mag s z0 0 * 2 ^ (k + 1) * ((2 * mag s z0 k + 1) *
              ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i + 1)) := by ring
    · rw [if_neg hs, if_neg hs]
      have hrel : mag s z0 (k + 1) = 2 * mag s z0 k := by
        rw [hstep] at hb'
        unfold invStep at hb'
        rw [if_neg hs] at hb'
        omega
      rw [hrel, add_zero]
      calc 2 * mag s z0 k * 3 ^ oddCount s k *
            ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i)
          = 2 * (mag s z0 k * 3 ^ oddCount s k *
              ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i)) := by ring
        _ = 2 * (mag s z0 0 * 2 ^ k *
              ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i + 1)) := by rw [IH]
        _ = mag s z0 0 * 2 ^ (k + 1) *
              ∏ i ∈ (range k).filter (fun i => s i = true), (2 * mag s z0 i + 1) := by ring

/-- **Signed inverse slope bound.** On a reduced integral inverse path of `n` letters from `-m`
(`m > 0`) with `r` odd inverses, `9^r ≤ m^2 (2r+1) 4^n`; i.e. the slope multiplier
`L = 2^n/3^r` satisfies `m^2 (2r+1) L^2 ≥ 1`. -/
theorem signed_bound {s : ℕ → Bool} {m n : ℕ} (hm : 0 < m) (hv : ValidUpTo s (-(m : ℤ)) n)
    (hoff : 0 < n → ∀ q, Tz^[q] (-(m : ℤ)) ≠ vals s (-(m : ℤ)) 1) :
    9 ^ oddCount s n ≤ m ^ 2 * (2 * oddCount s n + 1) * 4 ^ n := by
  have hz : -(m : ℤ) < 0 := by omega
  set F := (range n).filter (fun i => s i = true) with hF
  have hinv := mag_invariant hz hv n le_rfl
  have hm0 : mag s (-(m : ℤ)) 0 = m := by
    have := mag_cast (s := s) hz 0
    simp only [vals] at this
    omega
  have hpos : ∀ k ≤ n, 0 < mag s (-(m : ℤ)) k := by
    intro k hk
    have := mag_cast (s := s) hz k
    have := vals_neg (s := s) hz k
    omega
  have hinj : Set.InjOn (mag s (-(m : ℤ))) F := by
    intro i hi j hj hij
    have hi' : i < n := by simp [hF] at hi; exact hi.1
    have hj' : j < n := by simp [hF] at hj; exact hj.1
    have ci := mag_cast (s := s) hz i
    have cj := mag_cast (s := s) hz j
    apply vals_injective hv hoff i j (by omega) (by omega)
    have : (mag s (-(m : ℤ)) i : ℤ) = mag s (-(m : ℤ)) j := by rw [hij]
    omega
  set S := F.image (mag s (-(m : ℤ))) with hS
  have hcardS : S.card = oddCount s n := by
    rw [hS, card_image_of_injOn hinj]; rfl
  have hSpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rw [hS, mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : i < n := by simp [hF] at hi; exact hi.1
    exact hpos i (by omega)
  have hbound := prod_sq_le S hSpos
  rw [hcardS] at hbound
  have e1 : ∏ i ∈ F, (2 * mag s (-(m : ℤ)) i) ^ 2 = ∏ x ∈ S, (2 * x) ^ 2 := by
    rw [hS, prod_image hinj]
  have e2 : ∏ i ∈ F, (2 * mag s (-(m : ℤ)) i + 1) ^ 2 = ∏ x ∈ S, (2 * x + 1) ^ 2 := by
    rw [hS, prod_image hinj]
  set P := ∏ i ∈ F, (2 * mag s (-(m : ℤ)) i) with hP
  set Q := ∏ i ∈ F, (2 * mag s (-(m : ℤ)) i + 1) with hQ
  have hPsq : P ^ 2 = ∏ x ∈ S, (2 * x) ^ 2 := by rw [hP, ← prod_pow, e1]
  have hQsq : Q ^ 2 = ∏ x ∈ S, (2 * x + 1) ^ 2 := by rw [hQ, ← prod_pow, e2]
  have hPpos : 0 < P := by
    rw [hP]
    apply prod_pos
    intro i hi
    have hi' : i < n := by simp [hF] at hi; exact hi.1
    have := hpos i (by omega)
    omega
  have hbn := hpos n le_rfl
  rw [hm0] at hinv
  -- square the invariant
  have hsq : (mag s (-(m : ℤ)) n) ^ 2 * 9 ^ oddCount s n * P ^ 2 = m ^ 2 * 4 ^ n * Q ^ 2 := by
    have := congrArg (fun x => x ^ 2) hinv
    calc (mag s (-(m : ℤ)) n) ^ 2 * 9 ^ oddCount s n * P ^ 2
        = (mag s (-(m : ℤ)) n * 3 ^ oddCount s n * P) ^ 2 := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (oddCount s n), pow_mul]
          ring
      _ = (m * 2 ^ n * Q) ^ 2 := this
      _ = m ^ 2 * 4 ^ n * Q ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
          ring
  have hle : (mag s (-(m : ℤ)) n) ^ 2 * 9 ^ oddCount s n * P ^ 2 ≤
      (m ^ 2 * (2 * oddCount s n + 1) * 4 ^ n) * P ^ 2 := by
    rw [hsq, hQsq]
    calc m ^ 2 * 4 ^ n * ∏ x ∈ S, (2 * x + 1) ^ 2
        ≤ m ^ 2 * 4 ^ n * ((2 * oddCount s n + 1) * ∏ x ∈ S, (2 * x) ^ 2) :=
          Nat.mul_le_mul_left _ hbound
      _ = (m ^ 2 * (2 * oddCount s n + 1) * 4 ^ n) * P ^ 2 := by rw [hPsq]; ring
  have hP2 : 0 < P ^ 2 := pow_pos hPpos 2
  have h1 : (mag s (-(m : ℤ)) n) ^ 2 * 9 ^ oddCount s n ≤ m ^ 2 * (2 * oddCount s n + 1) * 4 ^ n :=
    Nat.le_of_mul_le_mul_right hle hP2
  have h2 : 9 ^ oddCount s n ≤ (mag s (-(m : ℤ)) n) ^ 2 * 9 ^ oddCount s n := by
    have : 1 ≤ (mag s (-(m : ℤ)) n) ^ 2 := Nat.one_le_pow _ _ hbn
    calc 9 ^ oddCount s n = 1 * 9 ^ oddCount s n := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ this
  exact h2.trans h1

/-! ## The physical word: ternary shadow and the number of odd inverses -/

/-- **Ternary shadow.** If `x0 ≡ y0 (mod 3^M)` and the word is an integral inverse path on `x0`,
then while at most `M` odd inverses have been used it is also integral on `y0`, and the two paths
agree modulo `3^(M - #odd)`. -/
theorem shadow {s : ℕ → Bool} {x0 y0 : ℤ} {M n : ℕ} (hx : ValidUpTo s x0 n)
    (hc : x0 ≡ y0 [ZMOD 3 ^ M]) :
    ∀ k ≤ n, oddCount s k ≤ M →
      ValidUpTo s y0 k ∧ vals s x0 k ≡ vals s y0 k [ZMOD 3 ^ (M - oddCount s k)] := by
  intro k
  induction k with
  | zero =>
    intro _ _
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    simpa [oddCount_zero, vals] using hc
  | succ k ih =>
    intro hk hodd
    have hmono : oddCount s k ≤ oddCount s (k + 1) := oddCount_mono s (Nat.le_succ k)
    obtain ⟨hvk, hck⟩ := ih (by omega) (by omega)
    have hdvd : (3 : ℤ) ^ (M - oddCount s k) ∣ vals s y0 k - vals s x0 k := hck.dvd
    by_cases hs : s k = true
    · have hsucc : oddCount s (k + 1) = oddCount s k + 1 := by rw [oddCount_succ, if_pos hs]
      have he : 1 ≤ M - oddCount s k := by omega
      have hx3 : vals s x0 k % 3 = 2 := hx k (by omega) hs
      have h3 : (3 : ℤ) ∣ vals s y0 k - vals s x0 k :=
        (dvd_pow_self 3 (by omega)).trans hdvd
      have hy3 : vals s y0 k % 3 = 2 := by omega
      refine ⟨?_, ?_⟩
      · intro i hi hsi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hvk i hi hsi
        · subst hi; exact hy3
      · rw [hsucc]
        show invStep (s k) (vals s x0 k) ≡ invStep (s k) (vals s y0 k)
          [ZMOD 3 ^ (M - (oddCount s k + 1))]
        unfold invStep
        rw [if_pos hs, if_pos hs, Int.modEq_iff_dvd]
        obtain ⟨c, hc'⟩ := hdvd
        have hexp : M - oddCount s k = (M - (oddCount s k + 1)) + 1 := by omega
        rw [hexp, pow_succ] at hc'
        have hq : 3 * ((2 * vals s y0 k - 1) / 3 - (2 * vals s x0 k - 1) / 3) =
            2 * (vals s y0 k - vals s x0 k) := by omega
        refine ⟨2 * c, ?_⟩
        have : (3 : ℤ) * ((2 * vals s y0 k - 1) / 3 - (2 * vals s x0 k - 1) / 3) =
            3 * (3 ^ (M - (oddCount s k + 1)) * (2 * c)) := by
          rw [hq, hc']; ring
        exact mul_left_cancel₀ (by norm_num) this
    · have hsucc : oddCount s (k + 1) = oddCount s k := by rw [oddCount_succ, if_neg hs]; rfl
      rw [hsucc]
      refine ⟨?_, ?_⟩
      · intro i hi hsi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hvk i hi hsi
        · subst hi; exact absurd hsi hs
      · show invStep (s k) (vals s x0 k) ≡ invStep (s k) (vals s y0 k) [ZMOD 3 ^ (M - oddCount s k)]
        unfold invStep
        rw [if_neg hs, if_neg hs]
        exact hck.mul_left 2

/-- Two members `x0` and `x0 + σ` of a progression: `3^(#odd) (y_k - x_k) = 2^k σ`. -/
theorem diff_invariant {s : ℕ → Bool} {x0 σ : ℤ} {n : ℕ} (h1 : ValidUpTo s x0 n)
    (h2 : ValidUpTo s (x0 + σ) n) :
    ∀ k ≤ n, (3 : ℤ) ^ oddCount s k * (vals s (x0 + σ) k - vals s x0 k) = 2 ^ k * σ := by
  intro k
  induction k with
  | zero => intro _; simp [oddCount_zero, vals]
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    show (3 : ℤ) ^ oddCount s (k + 1) * (invStep (s k) (vals s (x0 + σ) k) -
      invStep (s k) (vals s x0 k)) = 2 ^ (k + 1) * σ
    by_cases hs : s k = true
    · have ha := h1 k (by omega) hs
      have hb := h2 k (by omega) hs
      rw [oddCount_succ, if_pos hs]
      unfold invStep
      rw [if_pos hs, if_pos hs]
      have hq : 3 * ((2 * vals s (x0 + σ) k - 1) / 3 - (2 * vals s x0 k - 1) / 3) =
          2 * (vals s (x0 + σ) k - vals s x0 k) := by omega
      linear_combination (3 : ℤ) ^ oddCount s k * hq + 2 * IH
    · rw [oddCount_succ, if_neg hs]
      unfold invStep
      rw [if_neg hs, if_neg hs, Nat.add_zero]
      linear_combination 2 * IH

/-- **At most `t` odd inverses.** A word that is integral on two members `x0`, `x0 + σ` of a
progression whose stride is not divisible by `3^(t+1)` uses at most `t` odd inverses. -/
theorem oddCount_le_of_not_dvd {s : ℕ → Bool} {x0 σ : ℤ} {n t : ℕ} (h1 : ValidUpTo s x0 n)
    (h2 : ValidUpTo s (x0 + σ) n) (hσ : ¬ (3 : ℤ) ^ (t + 1) ∣ σ) : oddCount s n ≤ t := by
  by_contra hlt
  push_neg at hlt
  have hinv := diff_invariant h1 h2 n le_rfl
  have hd : (3 : ℤ) ^ (t + 1) ∣ σ * 2 ^ n := by
    have : (3 : ℤ) ^ (t + 1) ∣ 3 ^ oddCount s n := pow_dvd_pow 3 hlt
    rw [mul_comm, ← hinv]
    exact this.mul_right _
  have hcop : IsCoprime ((3 : ℤ) ^ (t + 1)) ((2 : ℤ) ^ n) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow
  exact hσ (hcop.dvd_of_dvd_mul_right hd)

/-! ## The composed slope bound -/

/-- **Slope lower bound for donor words.** Let a word be integral on two members `x0`, `x0 + σ` of a
progression (`¬ 3^(M+T+1) ∣ σ`: at most `M + T` odd inverses are uniform), with `x0 ≡ -m
(mod 3^M)`, and let its first letter leave the forward orbit of `-m` (reduced). Then its slope
multiplier `L = 2^n / 3^r` satisfies `m^2 (2M+1) L^2 ≥ (2/3)^(2T)`, in integer form below. -/
theorem slope_bound {m M T n : ℕ} {s : ℕ → Bool} {x0 σ : ℤ} (hm : 0 < m)
    (hx : ValidUpTo s x0 n) (hxσ : ValidUpTo s (x0 + σ) n)
    (hσ : ¬ (3 : ℤ) ^ (M + T + 1) ∣ σ) (hagree : x0 ≡ -(m : ℤ) [ZMOD 3 ^ M])
    (hred : 0 < n → ∀ q, Tz^[q] (-(m : ℤ)) ≠ invStep (s 0) (-(m : ℤ))) :
    9 ^ oddCount s n * 4 ^ T ≤ m ^ 2 * (2 * M + 1) * 4 ^ n * 9 ^ T := by
  have hr : oddCount s n ≤ M + T := oddCount_le_of_not_dvd hx hxσ hσ
  set k1 := Nat.findGreatest (fun k => oddCount s k ≤ M) n with hk1def
  have hk1n : k1 ≤ n := Nat.findGreatest_le n
  have hk1 : oddCount s k1 ≤ M :=
    Nat.findGreatest_spec (P := fun k => oddCount s k ≤ M) (Nat.zero_le n)
      (by rw [oddCount_zero]; omega)
  have hsh := shadow hx hagree k1 hk1n hk1
  have hred1 : 0 < k1 → ∀ q, Tz^[q] (-(m : ℤ)) ≠ vals s (-(m : ℤ)) 1 :=
    fun h q => hred (by omega) q
  have hsb := signed_bound hm hsh.1 hred1
  have hsb' : 9 ^ oddCount s k1 ≤ m ^ 2 * (2 * M + 1) * 4 ^ k1 :=
    hsb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have h49 : ∀ a c : ℕ, 9 ^ a * 4 ^ (a + c) ≤ 4 ^ a * 9 ^ (a + c) := by
    intro a c
    rw [pow_add, pow_add]
    have : 4 ^ c ≤ 9 ^ c := Nat.pow_le_pow_left (by norm_num) c
    calc 9 ^ a * (4 ^ a * 4 ^ c) = (9 ^ a * 4 ^ a) * 4 ^ c := by ring
      _ ≤ (9 ^ a * 4 ^ a) * 9 ^ c := Nat.mul_le_mul_left _ this
      _ = 4 ^ a * (9 ^ a * 9 ^ c) := by ring
  by_cases hk : k1 = n
  · rw [hk] at hsb'
    have : 4 ^ T ≤ 9 ^ T := Nat.pow_le_pow_left (by norm_num) T
    calc 9 ^ oddCount s n * 4 ^ T ≤ (m ^ 2 * (2 * M + 1) * 4 ^ n) * 4 ^ T :=
          Nat.mul_le_mul_right _ hsb'
      _ ≤ (m ^ 2 * (2 * M + 1) * 4 ^ n) * 9 ^ T := Nat.mul_le_mul_left _ this
  · have hlt : k1 < n := lt_of_le_of_ne hk1n hk
    have hgt : ¬ (oddCount s (k1 + 1) ≤ M) :=
      Nat.findGreatest_is_greatest (P := fun k => oddCount s k ≤ M) (n := n) (k := k1 + 1)
        (by rw [← hk1def]; omega) (by omega)
    have hstep : oddCount s (k1 + 1) ≤ oddCount s k1 + 1 := by
      rw [oddCount_succ]; split_ifs <;> omega
    have hk1M : oddCount s k1 = M := by omega
    have hadd := oddCount_le_add s hk1n
    have hmono := oddCount_mono s (show k1 + 1 ≤ n by omega)
    set a := oddCount s n - M with ha
    have haT : a ≤ T := by omega
    have hna : k1 + a ≤ n := by omega
    have hr' : oddCount s n = M + a := by omega
    obtain ⟨c, hc⟩ : ∃ c, T = a + c := ⟨T - a, by omega⟩
    calc 9 ^ oddCount s n * 4 ^ T = 9 ^ oddCount s k1 * (9 ^ a * 4 ^ (a + c)) := by
          rw [hr', hk1M, hc, pow_add]; ring
      _ ≤ (m ^ 2 * (2 * M + 1) * 4 ^ k1) * (4 ^ a * 9 ^ (a + c)) :=
          Nat.mul_le_mul hsb' (h49 a c)
      _ = m ^ 2 * (2 * M + 1) * (4 ^ k1 * 4 ^ a) * 9 ^ T := by rw [hc]; ring
      _ ≤ m ^ 2 * (2 * M + 1) * 4 ^ n * 9 ^ T := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) hna

/-! ## The clock comparison for the four width-six fibres -/

/-- The integer form of `3^M (2/3)^(h+2) / (2^l m √(2M+1)) > 9C`, `9C = 32 (16/3)^h`, squared. -/
def Good (h M l m : ℕ) : Prop :=
  1024 * 256 ^ h * 4 ^ l * m ^ 2 * (2 * M + 1) * 9 ^ (h + 2) < 9 ^ M * 4 ^ (h + 2) * 9 ^ h

/-- Under `Good`, every donor word as in `slope_bound` (with `T = h + 2`) ends at slope
`3^M 2^n / (2^l 3^r)` above `9C`: `(9C)^2 < slope^2`, cleared of denominators. -/
theorem unaffordable_of_good {h M l m n : ℕ} {s : ℕ → Bool} {x0 σ : ℤ} (hm : 0 < m)
    (hg : Good h M l m) (hx : ValidUpTo s x0 n) (hxσ : ValidUpTo s (x0 + σ) n)
    (hσ : ¬ (3 : ℤ) ^ (M + (h + 2) + 1) ∣ σ) (hagree : x0 ≡ -(m : ℤ) [ZMOD 3 ^ M])
    (hred : 0 < n → ∀ q, Tz^[q] (-(m : ℤ)) ≠ invStep (s 0) (-(m : ℤ))) :
    1024 * 256 ^ h * 4 ^ l * 9 ^ oddCount s n < 9 ^ M * 9 ^ h * 4 ^ n := by
  have hb := slope_bound hm hx hxσ hσ hagree hred
  unfold Good at hg
  have h4 : 0 < 4 ^ (h + 2) := by positivity
  have h4n : 0 < 4 ^ n := by positivity
  apply Nat.lt_of_mul_lt_mul_right (a := 4 ^ (h + 2))
  calc 1024 * 256 ^ h * 4 ^ l * 9 ^ oddCount s n * 4 ^ (h + 2)
      = 1024 * 256 ^ h * 4 ^ l * (9 ^ oddCount s n * 4 ^ (h + 2)) := by ring
    _ ≤ 1024 * 256 ^ h * 4 ^ l * (m ^ 2 * (2 * M + 1) * 4 ^ n * 9 ^ (h + 2)) :=
        Nat.mul_le_mul_left _ hb
    _ = (1024 * 256 ^ h * 4 ^ l * m ^ 2 * (2 * M + 1) * 9 ^ (h + 2)) * 4 ^ n := by ring
    _ < (9 ^ M * 4 ^ (h + 2) * 9 ^ h) * 4 ^ n := Nat.mul_lt_mul_of_pos_right hg h4n
    _ = 9 ^ M * 9 ^ h * 4 ^ n * 4 ^ (h + 2) := by ring

theorem good_step_one {h M l m : ℕ} (hM : 1 ≤ M) (hg : Good h M l m) : Good h (M + 1) (l + 1) m := by
  unfold Good at *
  have aux : ∀ K R : ℕ, K * (2 * M + 1) < R → 4 * K * (2 * M + 3) < 9 * R := by
    intro K R hKR
    nlinarith
  have := aux (1024 * 256 ^ h * 4 ^ l * m ^ 2 * 9 ^ (h + 2)) (9 ^ M * 4 ^ (h + 2) * 9 ^ h)
    (by calc 1024 * 256 ^ h * 4 ^ l * m ^ 2 * 9 ^ (h + 2) * (2 * M + 1)
          = 1024 * 256 ^ h * 4 ^ l * m ^ 2 * (2 * M + 1) * 9 ^ (h + 2) := by ring
        _ < _ := hg)
  calc 1024 * 256 ^ h * 4 ^ (l + 1) * m ^ 2 * (2 * (M + 1) + 1) * 9 ^ (h + 2)
      = 4 * (1024 * 256 ^ h * 4 ^ l * m ^ 2 * 9 ^ (h + 2)) * (2 * M + 3) := by ring
    _ < 9 * (9 ^ M * 4 ^ (h + 2) * 9 ^ h) := this
    _ = 9 ^ (M + 1) * 4 ^ (h + 2) * 9 ^ h := by ring

theorem good_step_three {h M l m : ℕ} (hM : 8 ≤ M) (hg : Good h M l m) :
    Good h (M + 2) (l + 3) m := by
  unfold Good at *
  have aux : ∀ K R : ℕ, K * (2 * M + 1) < R → 64 * K * (2 * M + 5) < 81 * R := by
    intro K R hKR
    nlinarith
  have := aux (1024 * 256 ^ h * 4 ^ l * m ^ 2 * 9 ^ (h + 2)) (9 ^ M * 4 ^ (h + 2) * 9 ^ h)
    (by calc 1024 * 256 ^ h * 4 ^ l * m ^ 2 * 9 ^ (h + 2) * (2 * M + 1)
          = 1024 * 256 ^ h * 4 ^ l * m ^ 2 * (2 * M + 1) * 9 ^ (h + 2) := by ring
        _ < _ := hg)
  calc 1024 * 256 ^ h * 4 ^ (l + 3) * m ^ 2 * (2 * (M + 2) + 1) * 9 ^ (h + 2)
      = 64 * (1024 * 256 ^ h * 4 ^ l * m ^ 2 * 9 ^ (h + 2)) * (2 * M + 5) := by ring
    _ < 81 * (9 ^ M * 4 ^ (h + 2) * 9 ^ h) := this
    _ = 9 ^ (M + 2) * 4 ^ (h + 2) * 9 ^ h := by ring

/-- The `-1` landings `3^e S - 1` at `h = 57, 59, 66` (`e = 141, 149, 164`): `Good` at every
clock `N + l`, `l ≥ 0`, since each step along `-1` multiplies the squared ratio by
`(9/4)(2M+1)/(2M+3) > 1`. -/
theorem good_minus_one {h e : ℕ} (he : 1 ≤ e) (h0 : Good h e 0 1) : ∀ l, Good h (e + l) l 1 := by
  intro l
  induction l with
  | zero => simpa using h0
  | succ l ih => exact good_step_one (M := e + l) (by omega) ih

theorem good57 : ∀ l, Good 57 (141 + l) l 1 := good_minus_one (by norm_num) (by unfold Good; norm_num)
theorem good59 : ∀ l, Good 59 (149 + l) l 1 := good_minus_one (by norm_num) (by unfold Good; norm_num)
theorem good66 : ∀ l, Good 66 (164 + l) l 1 := good_minus_one (by norm_num) (by unfold Good; norm_num)

set_option exponentiation.threshold 1000

/-- The `{-5,-7,-10}` landing at `h = 72` (`e = 121`): at clock `N + l`, `l = 3q + r`, the
endpoint is `A S - m` with `M = 121 + 2q + (0,1,1)_r`, `m = (7,10,5)_r`. `Good` holds for every
`l ≥ 676` and fails at `l = 675`. -/
theorem good72_r0 : ∀ q, 226 ≤ q → Good 72 (121 + 2 * q) (3 * q) 7 := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => unfold Good; norm_num
  | succ q hq ih =>
    have := good_step_three (by omega) ih
    rw [show 121 + 2 * (q + 1) = 121 + 2 * q + 2 by ring, show 3 * (q + 1) = 3 * q + 3 by ring]
    exact this

theorem good72_r1 : ∀ q, 225 ≤ q → Good 72 (122 + 2 * q) (3 * q + 1) 10 := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => unfold Good; norm_num
  | succ q hq ih =>
    have := good_step_three (by omega) ih
    rw [show 122 + 2 * (q + 1) = 122 + 2 * q + 2 by ring, show 3 * (q + 1) + 1 = 3 * q + 1 + 3 by ring]
    exact this

theorem good72_r2 : ∀ q, 225 ≤ q → Good 72 (122 + 2 * q) (3 * q + 2) 5 := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => unfold Good; norm_num
  | succ q hq ih =>
    have := good_step_three (by omega) ih
    rw [show 122 + 2 * (q + 1) = 122 + 2 * q + 2 by ring, show 3 * (q + 1) + 2 = 3 * q + 2 + 3 by ring]
    exact this

/-- The estimate does not reach clock `N + 675` at `h = 72`. -/
theorem not_good72_675 : ¬ Good 72 571 675 7 := by unfold Good; norm_num

/-! ## Reduced first letters on the `-1` line -/

theorem Tz_neg_one_iterate : ∀ q, Tz^[q] (-1 : ℤ) = -1 := by
  intro q
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', ih]; decide

/-- On the `-1` line the cycle edge into `-1` is the odd inverse; a reduced word starts with `D`. -/
theorem reduced_minus_one {s : ℕ → Bool} {n : ℕ} (h0 : 0 < n → s 0 = false) :
    0 < n → ∀ q, Tz^[q] (-((1 : ℕ) : ℤ)) ≠ invStep (s 0) (-((1 : ℕ) : ℤ)) := by
  intro hn q
  rw [h0 hn]
  simp only [Nat.cast_one]
  rw [Tz_neg_one_iterate]
  decide

/-- **Last meeting clock at `h = 57, 59, 66`.** At clock `N + l` (`l ≥ 0`) the upper endpoint on the
`S = 0` dyadic leaf is `A S - 1` with `A = 3^(e+l)/2^l`. Every reduced inverse word that is integral
on two members of the physical progression (stride `σ` of ternary valuation `≤ e + l + h + 2`:
no extra ternary refinement) and agrees with `-1` modulo `3^(e+l)` ends at slope above `9C`. -/
theorem lastClock_minus_one {h e : ℕ} (hgood : ∀ l, Good h (e + l) l 1) (l n : ℕ) {s : ℕ → Bool}
    {x0 σ : ℤ} (hx : ValidUpTo s x0 n) (hxσ : ValidUpTo s (x0 + σ) n)
    (hσ : ¬ (3 : ℤ) ^ ((e + l) + (h + 2) + 1) ∣ σ) (hagree : x0 ≡ -1 [ZMOD 3 ^ (e + l)])
    (hfirst : 0 < n → s 0 = false) :
    1024 * 256 ^ h * 4 ^ l * 9 ^ oddCount s n < 9 ^ (e + l) * 9 ^ h * 4 ^ n :=
  unaffordable_of_good (m := 1) (by norm_num) (hgood l) hx hxσ hσ
    (by simpa using hagree) (reduced_minus_one hfirst)

theorem lastClock57 (l n : ℕ) {s : ℕ → Bool} {x0 σ : ℤ} (hx : ValidUpTo s x0 n)
    (hxσ : ValidUpTo s (x0 + σ) n) (hσ : ¬ (3 : ℤ) ^ ((141 + l) + (57 + 2) + 1) ∣ σ)
    (hagree : x0 ≡ -1 [ZMOD 3 ^ (141 + l)]) (hfirst : 0 < n → s 0 = false) :
    1024 * 256 ^ 57 * 4 ^ l * 9 ^ oddCount s n < 9 ^ (141 + l) * 9 ^ 57 * 4 ^ n :=
  lastClock_minus_one good57 l n hx hxσ hσ hagree hfirst

theorem lastClock59 (l n : ℕ) {s : ℕ → Bool} {x0 σ : ℤ} (hx : ValidUpTo s x0 n)
    (hxσ : ValidUpTo s (x0 + σ) n) (hσ : ¬ (3 : ℤ) ^ ((149 + l) + (59 + 2) + 1) ∣ σ)
    (hagree : x0 ≡ -1 [ZMOD 3 ^ (149 + l)]) (hfirst : 0 < n → s 0 = false) :
    1024 * 256 ^ 59 * 4 ^ l * 9 ^ oddCount s n < 9 ^ (149 + l) * 9 ^ 59 * 4 ^ n :=
  lastClock_minus_one good59 l n hx hxσ hσ hagree hfirst

theorem lastClock66 (l n : ℕ) {s : ℕ → Bool} {x0 σ : ℤ} (hx : ValidUpTo s x0 n)
    (hxσ : ValidUpTo s (x0 + σ) n) (hσ : ¬ (3 : ℤ) ^ ((164 + l) + (66 + 2) + 1) ∣ σ)
    (hagree : x0 ≡ -1 [ZMOD 3 ^ (164 + l)]) (hfirst : 0 < n → s 0 = false) :
    1024 * 256 ^ 66 * 4 ^ l * 9 ^ oddCount s n < 9 ^ (164 + l) * 9 ^ 66 * 4 ^ n :=
  lastClock_minus_one good66 l n hx hxσ hσ hagree hfirst

/-! ## The `{-5,-7,-10}` line at `h = 72` -/

theorem cycle5_mem : ∀ (q : ℕ) (x : ℤ), (x = -5 ∨ x = -7 ∨ x = -10) →
    (Tz^[q] x = -5 ∨ Tz^[q] x = -7 ∨ Tz^[q] x = -10) := by
  intro q
  induction q with
  | zero => intro x hx; exact hx
  | succ q ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    apply ih
    rcases hx with rfl | rfl | rfl <;> decide

/-- From `-7` and `-10` the cycle edge in is the odd inverse, so a reduced word starts with `D`. -/
theorem reduced_cycle5 {s : ℕ → Bool} {n m : ℕ} (hm : m = 7 ∨ m = 10)
    (h0 : 0 < n → s 0 = false) :
    0 < n → ∀ q, Tz^[q] (-(m : ℤ)) ≠ invStep (s 0) (-(m : ℤ)) := by
  intro hn q
  rw [h0 hn]
  have hmem := cycle5_mem q (-(m : ℤ)) (by rcases hm with rfl | rfl <;> simp)
  rcases hm with rfl | rfl <;>
    · show Tz^[q] _ ≠ 2 * _
      push_cast at hmem ⊢
      omega

/-- **Last meeting clock at `h = 72`**, clocks `N + 3q` (`m = 7`, `q ≥ 226`). -/
theorem lastClock72_r0 (q n : ℕ) (hq : 226 ≤ q) {s : ℕ → Bool} {x0 σ : ℤ}
    (hx : ValidUpTo s x0 n) (hxσ : ValidUpTo s (x0 + σ) n)
    (hσ : ¬ (3 : ℤ) ^ ((121 + 2 * q) + (72 + 2) + 1) ∣ σ)
    (hagree : x0 ≡ -7 [ZMOD 3 ^ (121 + 2 * q)]) (hfirst : 0 < n → s 0 = false) :
    1024 * 256 ^ 72 * 4 ^ (3 * q) * 9 ^ oddCount s n < 9 ^ (121 + 2 * q) * 9 ^ 72 * 4 ^ n :=
  unaffordable_of_good (m := 7) (by norm_num) (good72_r0 q hq) hx hxσ hσ
    (by simpa using hagree) (reduced_cycle5 (Or.inl rfl) hfirst)

/-- **Last meeting clock at `h = 72`**, clocks `N + 3q + 1` (`m = 10`, `q ≥ 225`). -/
theorem lastClock72_r1 (q n : ℕ) (hq : 225 ≤ q) {s : ℕ → Bool} {x0 σ : ℤ}
    (hx : ValidUpTo s x0 n) (hxσ : ValidUpTo s (x0 + σ) n)
    (hσ : ¬ (3 : ℤ) ^ ((122 + 2 * q) + (72 + 2) + 1) ∣ σ)
    (hagree : x0 ≡ -10 [ZMOD 3 ^ (122 + 2 * q)]) (hfirst : 0 < n → s 0 = false) :
    1024 * 256 ^ 72 * 4 ^ (3 * q + 1) * 9 ^ oddCount s n < 9 ^ (122 + 2 * q) * 9 ^ 72 * 4 ^ n :=
  unaffordable_of_good (m := 10) (by norm_num) (good72_r1 q hq) hx hxσ hσ
    (by simpa using hagree) (reduced_cycle5 (Or.inr rfl) hfirst)

/-- **Last meeting clock at `h = 72`**, clocks `N + 3q + 2` (`m = 5`, `q ≥ 225`). Into `-5` the
cycle edge is `D` and the odd inverse of `-5` is not integral, so here the reduced hypothesis is
stated as it stands. -/
theorem lastClock72_r2 (q n : ℕ) (hq : 225 ≤ q) {s : ℕ → Bool} {x0 σ : ℤ}
    (hx : ValidUpTo s x0 n) (hxσ : ValidUpTo s (x0 + σ) n)
    (hσ : ¬ (3 : ℤ) ^ ((122 + 2 * q) + (72 + 2) + 1) ∣ σ)
    (hagree : x0 ≡ -5 [ZMOD 3 ^ (122 + 2 * q)])
    (hred : 0 < n → ∀ j, Tz^[j] (-5 : ℤ) ≠ invStep (s 0) (-5)) :
    1024 * 256 ^ 72 * 4 ^ (3 * q + 2) * 9 ^ oddCount s n < 9 ^ (122 + 2 * q) * 9 ^ 72 * 4 ^ n :=
  unaffordable_of_good (m := 5) (by norm_num) (good72_r2 q hq) hx hxσ hσ
    (by simpa using hagree) (by simpa using hred)

end CollatzConjecture.WidthSixDonorClock

#print axioms CollatzConjecture.WidthSixDonorClock.signed_bound
#print axioms CollatzConjecture.WidthSixDonorClock.slope_bound
#print axioms CollatzConjecture.WidthSixDonorClock.unaffordable_of_good
#print axioms CollatzConjecture.WidthSixDonorClock.lastClock57
#print axioms CollatzConjecture.WidthSixDonorClock.lastClock59
#print axioms CollatzConjecture.WidthSixDonorClock.lastClock66
#print axioms CollatzConjecture.WidthSixDonorClock.good72_r0
#print axioms CollatzConjecture.WidthSixDonorClock.good72_r1
#print axioms CollatzConjecture.WidthSixDonorClock.good72_r2
#print axioms CollatzConjecture.WidthSixDonorClock.not_good72_675
#print axioms CollatzConjecture.WidthSixDonorClock.lastClock72_r0
#print axioms CollatzConjecture.WidthSixDonorClock.lastClock72_r1
#print axioms CollatzConjecture.WidthSixDonorClock.lastClock72_r2
