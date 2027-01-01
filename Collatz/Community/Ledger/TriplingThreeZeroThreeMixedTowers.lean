import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Community.Ledger.TriplingTowerForkRoute

/-!
# 303 at height four: two mixed native towers and the equality-priced DIDR helper

The exact residual arithmetic of the H=4 slice of profile `(3;0,3)` (task `lean-019bc25dc6e3`,
asked for by @williamblount; the whole `(3;0,3)` row is a separate part).

For `j : ℕ` put `B = 1531+2304*j` and `v = 5167+7776*j`, so `v+1 = 16*(323+486*j)` with an odd
cofactor. With `T = shortcutStep` and `3*j+2 = 2^(11*N+1)*s`:

* `B+5 = 768*(3*j+2) = 8^N*(3*2^(8*N+9)*s)` and `v+17 = 2592*(3*j+2) = 2048^N*(5184*s)`;
* one block of the first tower is `T^[3](8*c-5) = 9*c-5` (word `O O H`), one block of the second
  is `T^[11](2048*c-17) = 2187*c-17` (word `O O O O H O O O H H H`). Both are unconditional in `c`;
  the divisibility hypothesis is used only to make the shifted quotient integral `N` times over.
  Induction on `N` peels one block, which gives `mixedTowerThree` and `mixedTowerEleven`, and
  with the per-block minimum at the block's start it gives `mixedLowerThree`, `mixedLowerEleven`.

The helper is recorded at the real letters of `TriplingTowerForkRoute.stepForm`
(`0 = D`, `3 = I`, `5 = R`): `didWord` sends the form of `v` to the form of `9*B-1` with no price
at all, and `rLetter` closes `R` at the form of `B` under that letter's own price test.
`rEdgeUnaffordable` is the point of the exercise: the `R` edge is priced at exactly `B`, so
`pay M9 1531 2304 (1531, 2304) = false` and the edge can only be recorded, never used as a
comparison step. The direct `G` helper at `v` is worse: `v` is `55 mod 72`, hence charged by the
original M9 list, so its cost is `152*v = 513*B-19` (`costV`, `costV_eq`), while `B` itself is
free there (`costB`). No new rank, no new interval and no new class list is introduced.
-/

namespace CollatzConjecture.TriplingThreeZeroThreeMixedTowers

open Function
open private stepForm follow small from Collatz.Community.Ledger.TriplingTowerForkRoute

/-! ### `rfl` restatements of the ledger's letters and prices -/

private theorem letterD (afford : ℕ × ℕ → Bool) (x : ℕ × ℕ) :
    stepForm afford x 0 = some (2*x.1, 2*x.2) := rfl

private theorem letterI (afford : ℕ × ℕ → Bool) (x : ℕ × ℕ) :
    stepForm afford x 3 =
      (if x.1 % 3 = 2 ∧ x.2 % 3 = 0 then some ((2*x.1-1)/3, 2*x.2/3) else none) := rfl

private theorem letterR (afford : ℕ × ℕ → Bool) (x : ℕ × ℕ) :
    stepForm afford x 5 =
      (if x.1 % 81 = 8 ∧ x.2 % 81 = 0 ∧ afford ((x.1+1)/9, x.2/9) = true
        then some (((x.1+1)/9 : ℕ), (x.2/9 : ℕ)) else none) := rfl

private theorem follow_nil (afford : ℕ × ℕ → Bool) (x : ℕ × ℕ) : follow afford x [] = some x := rfl

private theorem small_eq (A S fee : ℕ) (x : ℕ × ℕ) :
    small A S fee x = decide (fee*x.1 < A ∧ fee*x.2 ≤ S) := rfl

private theorem pay_eq (bl : List (ℕ × ℕ)) (A S : ℕ) (x : ℕ × ℕ) :
    TriplingChargedClassRank.pay bl A S x
      = (TriplingChargedClassRank.permit bl x && small A S 1 x) := rfl

/-- `shortcutStep`, restated by `rfl` (no foreign definition is ever unfolded by a tactic). -/
private theorem step_eq (n : ℕ) : shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem stepEven (n k : ℕ) (h : n = 2*k) : shortcutStep n = k := by
  rw [step_eq, if_pos (show Even n by rw [Nat.even_iff]; omega)]; omega

private theorem stepOdd (n k : ℕ) (h : n = 2*k+1) : shortcutStep n = 3*k+2 := by
  rw [step_eq, if_neg (show ¬ Even n by rw [Nat.even_iff]; omega)]; omega

/-! ### The two native blocks -/

private theorem B1 (d : ℕ) : shortcutStep^[1] (8*d+3) = 12*d+5 := by
  rw [Function.iterate_one]
  rw [stepOdd (8*d+3) (4*d+1) (by ring)]; ring

private theorem B2 (d : ℕ) : shortcutStep^[2] (8*d+3) = 18*d+8 := by
  rw [show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply', B1]
  rw [stepOdd (12*d+5) (6*d+2) (by ring)]; ring

private theorem B3 (d : ℕ) : shortcutStep^[3] (8*d+3) = 9*d+4 := by
  rw [show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply', B2]
  rw [stepEven (18*d+8) (9*d+4) (by ring)]

private theorem V1 (d : ℕ) : shortcutStep^[1] (2048*d+2031) = 3072*d+3047 := by
  rw [Function.iterate_one]
  rw [stepOdd (2048*d+2031) (1024*d+1015) (by ring)]; ring

private theorem V2 (d : ℕ) : shortcutStep^[2] (2048*d+2031) = 4608*d+4571 := by
  rw [show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply', V1]
  rw [stepOdd (3072*d+3047) (1536*d+1523) (by ring)]; ring

private theorem V3 (d : ℕ) : shortcutStep^[3] (2048*d+2031) = 6912*d+6857 := by
  rw [show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply', V2]
  rw [stepOdd (4608*d+4571) (2304*d+2285) (by ring)]; ring

private theorem V4 (d : ℕ) : shortcutStep^[4] (2048*d+2031) = 10368*d+10286 := by
  rw [show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply', V3]
  rw [stepOdd (6912*d+6857) (3456*d+3428) (by ring)]; ring

private theorem V5 (d : ℕ) : shortcutStep^[5] (2048*d+2031) = 5184*d+5143 := by
  rw [show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply', V4]
  rw [stepEven (10368*d+10286) (5184*d+5143) (by ring)]

private theorem V6 (d : ℕ) : shortcutStep^[6] (2048*d+2031) = 7776*d+7715 := by
  rw [show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply', V5]
  rw [stepOdd (5184*d+5143) (2592*d+2571) (by ring)]; ring

private theorem V7 (d : ℕ) : shortcutStep^[7] (2048*d+2031) = 11664*d+11573 := by
  rw [show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply', V6]
  rw [stepOdd (7776*d+7715) (3888*d+3857) (by ring)]; ring

private theorem V8 (d : ℕ) : shortcutStep^[8] (2048*d+2031) = 17496*d+17360 := by
  rw [show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply', V7]
  rw [stepOdd (11664*d+11573) (5832*d+5786) (by ring)]; ring

private theorem V9 (d : ℕ) : shortcutStep^[9] (2048*d+2031) = 8748*d+8680 := by
  rw [show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply', V8]
  rw [stepEven (17496*d+17360) (8748*d+8680) (by ring)]

private theorem V10 (d : ℕ) : shortcutStep^[10] (2048*d+2031) = 4374*d+4340 := by
  rw [show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply', V9]
  rw [stepEven (8748*d+8680) (4374*d+4340) (by ring)]

private theorem V11 (d : ℕ) : shortcutStep^[11] (2048*d+2031) = 2187*d+2170 := by
  rw [show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply', V10]
  rw [stepEven (4374*d+4340) (2187*d+2170) (by ring)]


/-! ### Block identities in the shifted form -/

private theorem blockB {x c : ℕ} (h : x + 5 = 8*c) : shortcutStep^[3] x + 5 = 9*c := by
  have hc : 1 ≤ c := by omega
  obtain ⟨d, hd⟩ : ∃ d, x = 8*d+3 := ⟨c-1, by omega⟩
  rw [hd, B3]; omega

private theorem blockV {x c : ℕ} (h : x + 17 = 2048*c) : shortcutStep^[11] x + 17 = 2187*c := by
  have hc : 1 ≤ c := by omega
  obtain ⟨d, hd⟩ : ∃ d, x = 2048*d+2031 := ⟨c-1, by omega⟩
  rw [hd, V11]; omega

private theorem lowBd (d i : ℕ) (hi : i ≤ 3) : 8*d+3 ≤ shortcutStep^[i] (8*d+3) := by
  interval_cases i <;>
    simp only [Function.iterate_zero_apply, B1, B2, B3] <;> omega

private theorem lowVd (d i : ℕ) (hi : i ≤ 11) :
    2048*d+2031 ≤ shortcutStep^[i] (2048*d+2031) := by
  interval_cases i <;>
    simp only [Function.iterate_zero_apply, V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11] <;> omega

/-! ### The towers, by peeling one block per induction step -/

private theorem towerB (N : ℕ) :
    ∀ x c : ℕ, x + 5 = 8^N * c → shortcutStep^[3*N] x + 5 = 9^N * c := by
  induction N with
  | zero => intro x c h; simpa using h
  | succ N ih =>
      intro x c h
      have h8 : x + 5 = 8 * (8^N * c) := by rw [h]; ring
      have hy : shortcutStep^[3] x + 5 = 8^N * (9*c) := by rw [blockB h8]; ring
      have h1 := ih (shortcutStep^[3] x) (9*c) hy
      rw [show 3*(N+1) = 3*N+3 from by ring, Function.iterate_add_apply, h1]; ring

private theorem towerV (N : ℕ) :
    ∀ x c : ℕ, x + 17 = 2048^N * c → shortcutStep^[11*N] x + 17 = 2187^N * c := by
  induction N with
  | zero => intro x c h; simpa using h
  | succ N ih =>
      intro x c h
      have h8 : x + 17 = 2048 * (2048^N * c) := by rw [h]; ring
      have hy : shortcutStep^[11] x + 17 = 2048^N * (2187*c) := by rw [blockV h8]; ring
      have h1 := ih (shortcutStep^[11] x) (2187*c) hy
      rw [show 11*(N+1) = 11*N+11 from by ring, Function.iterate_add_apply, h1]; ring

private theorem lowB (N : ℕ) :
    ∀ x c i : ℕ, x + 5 = 8^N * c → i ≤ 3*N → x ≤ shortcutStep^[i] x := by
  induction N with
  | zero => intro x c i _ hi; have h0 : i = 0 := by omega
            subst h0; simp
  | succ N ih =>
      intro x c i h hi
      have h8 : x + 5 = 8 * (8^N * c) := by rw [h]; ring
      set m := 8^N * c with hm
      have hm1 : 1 ≤ m := by omega
      obtain ⟨d, hd⟩ : ∃ d, x = 8*d+3 := ⟨m-1, by omega⟩
      have hblk : shortcutStep^[3] x + 5 = 9 * m := by rw [hd, B3]; omega
      by_cases hle : i ≤ 3
      · rw [hd]; exact lowBd d i hle
      · have hi3 : i - 3 ≤ 3*N := by omega
        have hy : shortcutStep^[3] x + 5 = 8^N * (9*c) := by rw [hblk, hm]; ring
        have e : shortcutStep^[i] x = shortcutStep^[i-3] (shortcutStep^[3] x) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        have h1 := ih (shortcutStep^[3] x) (9*c) (i-3) hy hi3
        rw [e]; omega

private theorem lowV (N : ℕ) :
    ∀ x c i : ℕ, x + 17 = 2048^N * c → i ≤ 11*N → x ≤ shortcutStep^[i] x := by
  induction N with
  | zero => intro x c i _ hi; have h0 : i = 0 := by omega
            subst h0; simp
  | succ N ih =>
      intro x c i h hi
      have h8 : x + 17 = 2048 * (2048^N * c) := by rw [h]; ring
      set m := 2048^N * c with hm
      have hm1 : 1 ≤ m := by omega
      obtain ⟨d, hd⟩ : ∃ d, x = 2048*d+2031 := ⟨m-1, by omega⟩
      have hblk : shortcutStep^[11] x + 17 = 2187 * m := by rw [hd, V11]; omega
      by_cases hle : i ≤ 11
      · rw [hd]; exact lowVd d i hle
      · have hi3 : i - 11 ≤ 11*N := by omega
        have hy : shortcutStep^[11] x + 17 = 2048^N * (2187*c) := by rw [hblk, hm]; ring
        have e : shortcutStep^[i] x = shortcutStep^[i-11] (shortcutStep^[11] x) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        have h1 := ih (shortcutStep^[11] x) (2187*c) (i-11) hy hi3
        rw [e]; omega

/-! ### The two shifts of the 303 H=4 slice -/

private theorem eight_pow (N : ℕ) : (8:ℕ)^N = 2^(3*N) := by
  rw [show (8:ℕ) = 2^3 from rfl, ← pow_mul]

private theorem two_pow_split (N : ℕ) : (2:ℕ)^(11*N+1) = 2^(3*N) * 2^(8*N+1) := by
  rw [← pow_add]; congr 1; ring

private theorem shiftB (j N s : ℕ) (hs : 3*j+2 = 2^(11*N+1)*s) :
    (1531+2304*j) + 5 = 8^N * (3*2^(8*N+9)*s) := by
  have h1 : (1531+2304*j) + 5 = 768*(3*j+2) := by ring
  have h3 : (2:ℕ)^(8*N+9) = 2^(8*N+1) * 256 := by
    rw [show 8*N+9 = (8*N+1)+8 from by ring, pow_add]; norm_num
  rw [h1, hs, two_pow_split, eight_pow, h3]; ring

private theorem shiftV (j N s : ℕ) (hs : 3*j+2 = 2^(11*N+1)*s) :
    (5167+7776*j) + 17 = 2048^N * (5184*s) := by
  have h1 : (5167+7776*j) + 17 = 2592*(3*j+2) := by ring
  have h2 : (2048:ℕ)^N = 2^(11*N) := by rw [show (2048:ℕ) = 2^11 from rfl, ← pow_mul]
  rw [h1, hs, h2, pow_succ]; ring

/-! ### Public statements: the H=4 slice of profile (3;0,3) -/

/-- The slice's data: `v+1 = 16*(323+486 j)` with an odd cofactor. -/
theorem slice_shape (j : ℕ) :
    (5167+7776*j) + 1 = 16*(323+486*j) ∧ (323+486*j) % 2 = 1 := by
  constructor
  · ring
  · omega

/-- First native tower: three shortcut steps per block on `B+5`. -/
theorem mixedTowerThree (j N : ℕ) (h : 2^(11*N+1) ∣ 3*j+2) :
    8^N * (shortcutStep^[3*N] (1531+2304*j) + 5) = 9^N * ((1531+2304*j) + 5) := by
  obtain ⟨s, hs⟩ := h
  have hB := shiftB j N s hs
  rw [towerB N (1531+2304*j) (3*2^(8*N+9)*s) hB, hB]; ring

/-- Second native tower: eleven shortcut steps per block on `v+17`. -/
theorem mixedTowerEleven (j N : ℕ) (h : 2^(11*N+1) ∣ 3*j+2) :
    2048^N * (shortcutStep^[11*N] (5167+7776*j) + 17) = 2187^N * ((5167+7776*j) + 17) := by
  obtain ⟨s, hs⟩ := h
  have hV := shiftV j N s hs
  rw [towerV N (5167+7776*j) (5184*s) hV, hV]; ring

/-- The whole `B` tower stays at or above `B`. -/
theorem mixedLowerThree (j N i : ℕ) (h : 2^(11*N+1) ∣ 3*j+2) (hi : i ≤ 3*N) :
    1531+2304*j ≤ shortcutStep^[i] (1531+2304*j) := by
  obtain ⟨s, hs⟩ := h
  exact lowB N (1531+2304*j) (3*2^(8*N+9)*s) i (shiftB j N s hs) hi

/-- The whole `v` tower stays at or above `v`. -/
theorem mixedLowerEleven (j N i : ℕ) (h : 2^(11*N+1) ∣ 3*j+2) (hi : i ≤ 11*N) :
    5167+7776*j ≤ shortcutStep^[i] (5167+7776*j) := by
  obtain ⟨s, hs⟩ := h
  exact lowV N (5167+7776*j) (5184*s) i (shiftV j N s hs) hi

/-! ### The DIDR helper, at the real letters of `TriplingTowerForkRoute.stepForm` -/

/-- Letters `D` (0) and `I` (3) never consult `afford`: `D I D` sends the form of `v` to the
form of `9*B-1`, for every pricing function. -/
theorem didWord (afford : ℕ × ℕ → Bool) :
    follow afford (5167, 7776) [0, 3, 0] = some (13778, 20736) := by rfl

/-- Letter `R` (5) sends the form of `9*B-1` to the form of `B`, guarded by its own price test
on the TARGET form. -/
theorem rLetter (afford : ℕ × ℕ → Bool) (h : afford (1531, 2304) = true) :
    stepForm afford (13778, 20736) 5 = some (1531, 2304) := by
  rw [letterR]
  exact if_pos ⟨by norm_num, by norm_num, h⟩

/-- The full word `D I D R` from `v` to `B`, under the price test at `B` only. -/
theorem didrWord (afford : ℕ × ℕ → Bool) (h : afford (1531, 2304) = true) :
    follow afford (5167, 7776) [0, 3, 0, 5] = some (1531, 2304) := by
  have e : follow afford (5167, 7776) [0, 3, 0, 5]
      = (stepForm afford (13778, 20736) 5).bind (fun y => follow afford y []) := rfl
  rw [e, rLetter afford h]
  rfl

/-- The form `(13778, 20736)` is the form of `9*B-1`. -/
theorem formValue (k : ℕ) : 13778 + 20736*k = 9*(1531+2304*k) - 1 := by omega

/-- `I`'s guard at `D v`. -/
theorem didGuard (j : ℕ) : (2*(5167+7776*j)) % 3 = 2 := by omega

/-- `D I D v = 9*B-1`, numerically. -/
theorem didValue (j : ℕ) :
    2*((2*(2*(5167+7776*j))-1)/3) = 9*(1531+2304*j) - 1 := by omega

/-- `R`'s guard at `9*B-1`. -/
theorem rGuard (j : ℕ) : (9*(1531+2304*j) - 1) % 81 = 8 := by omega

/-- `R (D I D v) = B`, numerically. -/
theorem rValue (j : ℕ) : ((9*(1531+2304*j) - 1) + 1)/9 = 1531+2304*j := by omega

/-! ### The original M9 prices -/

private def marksLit : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]

private theorem marks_eq : TriplingClockTwoNine.marks = marksLit := rfl

private theorem marks_div :
    marksLit.all (fun c => decide (c.1 ∣ 2304) && decide (1531 % c.1 ≠ c.2)) = true := by decide

/-- `B` is free for the original M9 class list, for every `j`. -/
theorem freeB (j : ℕ) :
    TriplingChargedClassRank.Free TriplingClockTwoNine.marks (1531+2304*j) := by
  intro c hc
  rw [marks_eq] at hc
  obtain ⟨hd, hr⟩ := Bool.and_eq_true _ _ ▸ List.all_eq_true.mp marks_div c hc
  have hdvd : c.1 ∣ 2304 := of_decide_eq_true hd
  have hne : 1531 % c.1 ≠ c.2 := of_decide_eq_true hr
  obtain ⟨t, ht⟩ := hdvd
  have hmod : (1531+2304*j) % c.1 = 1531 % c.1 := by
    rw [ht, show c.1*t*j = c.1*(t*j) from by ring]
    exact Nat.add_mul_mod_self_left 1531 c.1 (t*j)
  rw [hmod]; exact hne

/-- `v` is charged by the original M9 class list (it is `55 mod 72`), for every `j`. -/
theorem chargedV (j : ℕ) :
    ¬ TriplingChargedClassRank.Free TriplingClockTwoNine.marks (5167+7776*j) := by
  intro hf
  refine hf (72, 55) (by decide) ?_
  show (5167+7776*j) % 72 = 55
  omega

/-- The original M9 cost of `B` is `B`. -/
theorem costB (j : ℕ) :
    TriplingChargedClassRank.rank TriplingClockTwoNine.marks (1531+2304*j) = 1531+2304*j :=
  TriplingChargedClassRank.rank_free (freeB j)

/-- The original M9 cost of `v`, the direct `G` helper, is `152*v`. -/
theorem costV (j : ℕ) :
    TriplingChargedClassRank.rank TriplingClockTwoNine.marks (5167+7776*j)
      = 152*(5167+7776*j) :=
  TriplingChargedClassRank.rank_charged (chargedV j)

/-- `152*v = 513*B - 19`. -/
theorem costV_eq (j : ℕ) : 152*(5167+7776*j) + 19 = 513*(1531+2304*j) := by omega

/-- The `R` edge of the DIDR helper is priced at exactly `B`, so the strict price test of the
original budget `(1531, 2304)` refuses it: it can be recorded, never used as a comparison step. -/
theorem rEdgeUnaffordable :
    TriplingChargedClassRank.pay TriplingClockTwoNine.marks 1531 2304 (1531, 2304) = false := by
  have h : small 1531 2304 1 ((1531, 2304) : ℕ × ℕ) = false := by rw [small_eq]; rfl
  rw [pay_eq, h, Bool.and_false]

end CollatzConjecture.TriplingThreeZeroThreeMixedTowers
