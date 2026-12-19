import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# The first 35-clock donor in the surviving 81st funded-parent class: replay and fees

Part lean-1b449b883325 (asked for by @kelvinleung). For every `k`, with
`b = 62549774974 + 847288609443 k` and `c = 22828992283 + 309237645312 k`
(`309237645312 = 9 · 2^35`):

* `lower_replay`: `T^35 c = 9 b - 1` (parity word 11011111111111110110101100101101001);
* `upper_replay`: `T^35 (9 c - 1) = b` (parity word 01011011011011010111001011100111010);
* `classes`: `c ≡ 667 (mod 1152)` and `b ≡ 15643 (mod 19683)` for every `k`;
* `fee`: `81000 c < 60831 b` for every `k`.

So `b` and `9b - 1` lie on the forward orbits of `9c - 1` and `c`, at the same clock 35, and
`Q P b ↔ Q P c` for every shortcut-invariant `P` (`q_iff`). The frontier / criterion step of the
part (PositiveReversalCells, TernaryReversal33Frontier, TernaryReversalResidual) is not done here.
-/

namespace CollatzConjecture.Donor35Replay
open TowerJumpIsCollatz

def b (k : ℕ) : ℕ := 62549774974 + 847288609443 * k
def c (k : ℕ) : ℕ := 22828992283 + 309237645312 * k

theorem lower_run (k : ℕ) :
    shortcutStep^[35] (309237645312 * k + 22828992283) = 7625597484987 * k + 562947974765 := by
  have a0 : shortcutStep (309237645312 * k + 22828992283) = 463856467968 * k + 34243488425 := by
    rw [ss_odd _ (by omega)]; omega
  have a1 : shortcutStep (463856467968 * k + 34243488425) = 695784701952 * k + 51365232638 := by
    rw [ss_odd _ (by omega)]; omega
  have a2 : shortcutStep (695784701952 * k + 51365232638) = 347892350976 * k + 25682616319 := by
    rw [ss_even _ (by omega)]; omega
  have a3 : shortcutStep (347892350976 * k + 25682616319) = 521838526464 * k + 38523924479 := by
    rw [ss_odd _ (by omega)]; omega
  have a4 : shortcutStep (521838526464 * k + 38523924479) = 782757789696 * k + 57785886719 := by
    rw [ss_odd _ (by omega)]; omega
  have a5 : shortcutStep (782757789696 * k + 57785886719) = 1174136684544 * k + 86678830079 := by
    rw [ss_odd _ (by omega)]; omega
  have a6 : shortcutStep (1174136684544 * k + 86678830079) = 1761205026816 * k + 130018245119 := by
    rw [ss_odd _ (by omega)]; omega
  have a7 : shortcutStep (1761205026816 * k + 130018245119) = 2641807540224 * k + 195027367679 := by
    rw [ss_odd _ (by omega)]; omega
  have a8 : shortcutStep (2641807540224 * k + 195027367679) = 3962711310336 * k + 292541051519 := by
    rw [ss_odd _ (by omega)]; omega
  have a9 : shortcutStep (3962711310336 * k + 292541051519) = 5944066965504 * k + 438811577279 := by
    rw [ss_odd _ (by omega)]; omega
  have a10 : shortcutStep (5944066965504 * k + 438811577279) = 8916100448256 * k + 658217365919 := by
    rw [ss_odd _ (by omega)]; omega
  have a11 : shortcutStep (8916100448256 * k + 658217365919) = 13374150672384 * k + 987326048879 := by
    rw [ss_odd _ (by omega)]; omega
  have a12 : shortcutStep (13374150672384 * k + 987326048879) = 20061226008576 * k + 1480989073319 := by
    rw [ss_odd _ (by omega)]; omega
  have a13 : shortcutStep (20061226008576 * k + 1480989073319) = 30091839012864 * k + 2221483609979 := by
    rw [ss_odd _ (by omega)]; omega
  have a14 : shortcutStep (30091839012864 * k + 2221483609979) = 45137758519296 * k + 3332225414969 := by
    rw [ss_odd _ (by omega)]; omega
  have a15 : shortcutStep (45137758519296 * k + 3332225414969) = 67706637778944 * k + 4998338122454 := by
    rw [ss_odd _ (by omega)]; omega
  have a16 : shortcutStep (67706637778944 * k + 4998338122454) = 33853318889472 * k + 2499169061227 := by
    rw [ss_even _ (by omega)]; omega
  have a17 : shortcutStep (33853318889472 * k + 2499169061227) = 50779978334208 * k + 3748753591841 := by
    rw [ss_odd _ (by omega)]; omega
  have a18 : shortcutStep (50779978334208 * k + 3748753591841) = 76169967501312 * k + 5623130387762 := by
    rw [ss_odd _ (by omega)]; omega
  have a19 : shortcutStep (76169967501312 * k + 5623130387762) = 38084983750656 * k + 2811565193881 := by
    rw [ss_even _ (by omega)]; omega
  have a20 : shortcutStep (38084983750656 * k + 2811565193881) = 57127475625984 * k + 4217347790822 := by
    rw [ss_odd _ (by omega)]; omega
  have a21 : shortcutStep (57127475625984 * k + 4217347790822) = 28563737812992 * k + 2108673895411 := by
    rw [ss_even _ (by omega)]; omega
  have a22 : shortcutStep (28563737812992 * k + 2108673895411) = 42845606719488 * k + 3163010843117 := by
    rw [ss_odd _ (by omega)]; omega
  have a23 : shortcutStep (42845606719488 * k + 3163010843117) = 64268410079232 * k + 4744516264676 := by
    rw [ss_odd _ (by omega)]; omega
  have a24 : shortcutStep (64268410079232 * k + 4744516264676) = 32134205039616 * k + 2372258132338 := by
    rw [ss_even _ (by omega)]; omega
  have a25 : shortcutStep (32134205039616 * k + 2372258132338) = 16067102519808 * k + 1186129066169 := by
    rw [ss_even _ (by omega)]; omega
  have a26 : shortcutStep (16067102519808 * k + 1186129066169) = 24100653779712 * k + 1779193599254 := by
    rw [ss_odd _ (by omega)]; omega
  have a27 : shortcutStep (24100653779712 * k + 1779193599254) = 12050326889856 * k + 889596799627 := by
    rw [ss_even _ (by omega)]; omega
  have a28 : shortcutStep (12050326889856 * k + 889596799627) = 18075490334784 * k + 1334395199441 := by
    rw [ss_odd _ (by omega)]; omega
  have a29 : shortcutStep (18075490334784 * k + 1334395199441) = 27113235502176 * k + 2001592799162 := by
    rw [ss_odd _ (by omega)]; omega
  have a30 : shortcutStep (27113235502176 * k + 2001592799162) = 13556617751088 * k + 1000796399581 := by
    rw [ss_even _ (by omega)]; omega
  have a31 : shortcutStep (13556617751088 * k + 1000796399581) = 20334926626632 * k + 1501194599372 := by
    rw [ss_odd _ (by omega)]; omega
  have a32 : shortcutStep (20334926626632 * k + 1501194599372) = 10167463313316 * k + 750597299686 := by
    rw [ss_even _ (by omega)]; omega
  have a33 : shortcutStep (10167463313316 * k + 750597299686) = 5083731656658 * k + 375298649843 := by
    rw [ss_even _ (by omega)]; omega
  have a34 : shortcutStep (5083731656658 * k + 375298649843) = 7625597484987 * k + 562947974765 := by
    rw [ss_odd _ (by omega)]; omega
  rw [Function.iterate_succ_apply, a0, Function.iterate_succ_apply, a1, Function.iterate_succ_apply, a2, Function.iterate_succ_apply, a3, Function.iterate_succ_apply, a4, Function.iterate_succ_apply, a5, Function.iterate_succ_apply, a6, Function.iterate_succ_apply, a7, Function.iterate_succ_apply, a8, Function.iterate_succ_apply, a9, Function.iterate_succ_apply, a10, Function.iterate_succ_apply, a11, Function.iterate_succ_apply, a12, Function.iterate_succ_apply, a13, Function.iterate_succ_apply, a14, Function.iterate_succ_apply, a15, Function.iterate_succ_apply, a16, Function.iterate_succ_apply, a17, Function.iterate_succ_apply, a18, Function.iterate_succ_apply, a19, Function.iterate_succ_apply, a20, Function.iterate_succ_apply, a21, Function.iterate_succ_apply, a22, Function.iterate_succ_apply, a23, Function.iterate_succ_apply, a24, Function.iterate_succ_apply, a25, Function.iterate_succ_apply, a26, Function.iterate_succ_apply, a27, Function.iterate_succ_apply, a28, Function.iterate_succ_apply, a29, Function.iterate_succ_apply, a30, Function.iterate_succ_apply, a31, Function.iterate_succ_apply, a32, Function.iterate_succ_apply, a33, Function.iterate_succ_apply, a34, Function.iterate_zero_apply]

theorem upper_run (k : ℕ) :
    shortcutStep^[35] (2783138807808 * k + 205460930546) = 847288609443 * k + 62549774974 := by
  have u0 : shortcutStep (2783138807808 * k + 205460930546) = 1391569403904 * k + 102730465273 := by
    rw [ss_even _ (by omega)]; omega
  have u1 : shortcutStep (1391569403904 * k + 102730465273) = 2087354105856 * k + 154095697910 := by
    rw [ss_odd _ (by omega)]; omega
  have u2 : shortcutStep (2087354105856 * k + 154095697910) = 1043677052928 * k + 77047848955 := by
    rw [ss_even _ (by omega)]; omega
  have u3 : shortcutStep (1043677052928 * k + 77047848955) = 1565515579392 * k + 115571773433 := by
    rw [ss_odd _ (by omega)]; omega
  have u4 : shortcutStep (1565515579392 * k + 115571773433) = 2348273369088 * k + 173357660150 := by
    rw [ss_odd _ (by omega)]; omega
  have u5 : shortcutStep (2348273369088 * k + 173357660150) = 1174136684544 * k + 86678830075 := by
    rw [ss_even _ (by omega)]; omega
  have u6 : shortcutStep (1174136684544 * k + 86678830075) = 1761205026816 * k + 130018245113 := by
    rw [ss_odd _ (by omega)]; omega
  have u7 : shortcutStep (1761205026816 * k + 130018245113) = 2641807540224 * k + 195027367670 := by
    rw [ss_odd _ (by omega)]; omega
  have u8 : shortcutStep (2641807540224 * k + 195027367670) = 1320903770112 * k + 97513683835 := by
    rw [ss_even _ (by omega)]; omega
  have u9 : shortcutStep (1320903770112 * k + 97513683835) = 1981355655168 * k + 146270525753 := by
    rw [ss_odd _ (by omega)]; omega
  have u10 : shortcutStep (1981355655168 * k + 146270525753) = 2972033482752 * k + 219405788630 := by
    rw [ss_odd _ (by omega)]; omega
  have u11 : shortcutStep (2972033482752 * k + 219405788630) = 1486016741376 * k + 109702894315 := by
    rw [ss_even _ (by omega)]; omega
  have u12 : shortcutStep (1486016741376 * k + 109702894315) = 2229025112064 * k + 164554341473 := by
    rw [ss_odd _ (by omega)]; omega
  have u13 : shortcutStep (2229025112064 * k + 164554341473) = 3343537668096 * k + 246831512210 := by
    rw [ss_odd _ (by omega)]; omega
  have u14 : shortcutStep (3343537668096 * k + 246831512210) = 1671768834048 * k + 123415756105 := by
    rw [ss_even _ (by omega)]; omega
  have u15 : shortcutStep (1671768834048 * k + 123415756105) = 2507653251072 * k + 185123634158 := by
    rw [ss_odd _ (by omega)]; omega
  have u16 : shortcutStep (2507653251072 * k + 185123634158) = 1253826625536 * k + 92561817079 := by
    rw [ss_even _ (by omega)]; omega
  have u17 : shortcutStep (1253826625536 * k + 92561817079) = 1880739938304 * k + 138842725619 := by
    rw [ss_odd _ (by omega)]; omega
  have u18 : shortcutStep (1880739938304 * k + 138842725619) = 2821109907456 * k + 208264088429 := by
    rw [ss_odd _ (by omega)]; omega
  have u19 : shortcutStep (2821109907456 * k + 208264088429) = 4231664861184 * k + 312396132644 := by
    rw [ss_odd _ (by omega)]; omega
  have u20 : shortcutStep (4231664861184 * k + 312396132644) = 2115832430592 * k + 156198066322 := by
    rw [ss_even _ (by omega)]; omega
  have u21 : shortcutStep (2115832430592 * k + 156198066322) = 1057916215296 * k + 78099033161 := by
    rw [ss_even _ (by omega)]; omega
  have u22 : shortcutStep (1057916215296 * k + 78099033161) = 1586874322944 * k + 117148549742 := by
    rw [ss_odd _ (by omega)]; omega
  have u23 : shortcutStep (1586874322944 * k + 117148549742) = 793437161472 * k + 58574274871 := by
    rw [ss_even _ (by omega)]; omega
  have u24 : shortcutStep (793437161472 * k + 58574274871) = 1190155742208 * k + 87861412307 := by
    rw [ss_odd _ (by omega)]; omega
  have u25 : shortcutStep (1190155742208 * k + 87861412307) = 1785233613312 * k + 131792118461 := by
    rw [ss_odd _ (by omega)]; omega
  have u26 : shortcutStep (1785233613312 * k + 131792118461) = 2677850419968 * k + 197688177692 := by
    rw [ss_odd _ (by omega)]; omega
  have u27 : shortcutStep (2677850419968 * k + 197688177692) = 1338925209984 * k + 98844088846 := by
    rw [ss_even _ (by omega)]; omega
  have u28 : shortcutStep (1338925209984 * k + 98844088846) = 669462604992 * k + 49422044423 := by
    rw [ss_even _ (by omega)]; omega
  have u29 : shortcutStep (669462604992 * k + 49422044423) = 1004193907488 * k + 74133066635 := by
    rw [ss_odd _ (by omega)]; omega
  have u30 : shortcutStep (1004193907488 * k + 74133066635) = 1506290861232 * k + 111199599953 := by
    rw [ss_odd _ (by omega)]; omega
  have u31 : shortcutStep (1506290861232 * k + 111199599953) = 2259436291848 * k + 166799399930 := by
    rw [ss_odd _ (by omega)]; omega
  have u32 : shortcutStep (2259436291848 * k + 166799399930) = 1129718145924 * k + 83399699965 := by
    rw [ss_even _ (by omega)]; omega
  have u33 : shortcutStep (1129718145924 * k + 83399699965) = 1694577218886 * k + 125099549948 := by
    rw [ss_odd _ (by omega)]; omega
  have u34 : shortcutStep (1694577218886 * k + 125099549948) = 847288609443 * k + 62549774974 := by
    rw [ss_even _ (by omega)]; omega
  rw [Function.iterate_succ_apply, u0, Function.iterate_succ_apply, u1, Function.iterate_succ_apply, u2, Function.iterate_succ_apply, u3, Function.iterate_succ_apply, u4, Function.iterate_succ_apply, u5, Function.iterate_succ_apply, u6, Function.iterate_succ_apply, u7, Function.iterate_succ_apply, u8, Function.iterate_succ_apply, u9, Function.iterate_succ_apply, u10, Function.iterate_succ_apply, u11, Function.iterate_succ_apply, u12, Function.iterate_succ_apply, u13, Function.iterate_succ_apply, u14, Function.iterate_succ_apply, u15, Function.iterate_succ_apply, u16, Function.iterate_succ_apply, u17, Function.iterate_succ_apply, u18, Function.iterate_succ_apply, u19, Function.iterate_succ_apply, u20, Function.iterate_succ_apply, u21, Function.iterate_succ_apply, u22, Function.iterate_succ_apply, u23, Function.iterate_succ_apply, u24, Function.iterate_succ_apply, u25, Function.iterate_succ_apply, u26, Function.iterate_succ_apply, u27, Function.iterate_succ_apply, u28, Function.iterate_succ_apply, u29, Function.iterate_succ_apply, u30, Function.iterate_succ_apply, u31, Function.iterate_succ_apply, u32, Function.iterate_succ_apply, u33, Function.iterate_succ_apply, u34, Function.iterate_zero_apply]

theorem lower_replay (k : ℕ) : shortcutStep^[35] (c k) = 9 * b k - 1 := by
  have h := lower_run k
  unfold c b
  rw [show 22828992283 + 309237645312 * k = 309237645312 * k + 22828992283 by ring, h]
  omega

theorem upper_replay (k : ℕ) : shortcutStep^[35] (9 * c k - 1) = b k := by
  have h := upper_run k
  unfold c b
  rw [show 9 * (22828992283 + 309237645312 * k) - 1 = 2783138807808 * k + 205460930546 by omega, h]
  omega

theorem classes (k : ℕ) : c k % 1152 = 667 ∧ b k % 19683 = 15643 := by
  unfold c b
  constructor <;> omega

theorem fee (k : ℕ) : 81000 * c k < 60831 * b k := by
  unfold c b
  omega

/-- The two callbacks agree: `Q P c ↔ Q P b` for every shortcut-invariant `P`. -/
theorem q_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (c k) ↔ P (9 * c k - 1)) ↔ (P (b k) ↔ P (9 * b k - 1)) := by
  have it : ∀ m x, P x ↔ P (shortcutStep^[m] x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (ih x).trans (inv _)
  have h1 := it 35 (c k)
  have h2 := it 35 (9 * c k - 1)
  rw [lower_replay] at h1
  rw [upper_replay] at h2
  rw [h1, h2]
  exact Iff.comm

#print axioms lower_replay
#print axioms upper_replay
#print axioms q_iff

end CollatzConjecture.Donor35Replay
