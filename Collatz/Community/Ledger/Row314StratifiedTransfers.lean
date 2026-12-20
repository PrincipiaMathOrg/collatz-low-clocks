import Collatz.Community.Ledger.Row314DecoupledRank
import Collatz.Community.Ledger.TowerJumpIsCollatz
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314CrossedCallbackReduction
import Collatz.Community.Ledger.Row314CompSixCuts

/-!
# Stratified Rank Transfers for Row 314 (`Row314StratifiedTransfers`)

Formalizes genuinely new infinite affine transfers unlocked by `Row314DecoupledRank`:
1. Universal upward-permitting transfer bridges (`paid_of_direct_stratified`,
   `swapped_of_crossed_stratified`) proving `Row314CommonRank.Paid` / `Original54CrossedRank.Swapped`
   whenever `price c * c < price b * b`, **allowing `c > b`**.
2. **Class A1 (Stratified H1 `2^60 -> 2^30`, `C > B`)**: Five mutually-acyclic infinite even-`h`
   families inside `Shield \ ProtectedTargets` (disjoint from `FootCallerCheap`,
   `ConditionalInterior`, `Six`, `special`, and from all chosen Class A1 helpers), with
   `C/B ∈ {8, 64/9, 27/16}`. Discharged by placing caller `B` at `shieldCap = 2^60` and
   helper `C` at `low = 2^30`.
3. **Class B (Raised-Middle H2 `Middle_c6 \ Direct \ Floor -> Shield`)**: Four uncovered infinite
   `h = 7 + 8*v` families inside `Middle_c6` (disjoint from `Floor`, `Direct_f2_cuts`, `Six`,
   and `special`), including a `C > B` crossed transfer (`C/B = 27/16`), discharged for EVERY
   `shieldFee C ≤ 2^60` and `middleBase = 2^65 ≤ middleFee B`.
-/

namespace CollatzConjecture.Row314StratifiedTransfers

open TowerJumpIsCollatz
open ThreeRow224Price (Live)
open Row314CommonRank (parent Guard Paid)
open Row314SmallerTransfers (Meets)
open Row314CompSixCuts (Six)
open Original54CrossedRank (Swapped)
open Row314DecoupledRank (FeeBounds low shieldCap middleBase price weight at_shield at_middle)

private theorem guard_two {h : ℕ} (family : h % 2 = 0 ∨ h % 8 = 7) : Guard h := by
  rintro (own | comp | ⟨g, w, e, _⟩)
  · norm_num at own; omega
  · norm_num at comp; omega
  · have dvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := dvd
    rw [hz] at e
    unfold Row314SeedContraction.parent at e
    omega

private theorem live_h1 (t : ℕ) : Live (82 + 576 * t) := by
  have eq : 82 + 576 * t = parent (2 * t) := by unfold parent; omega
  rw [eq]
  exact ⟨Or.inr (Or.inr ⟨2 * t, rfl, guard_two (Or.inl (by omega))⟩), Or.inr (by unfold parent; omega)⟩

private theorem live_h2 (v : ℕ) : Live (2098 + 2304 * v) := by
  have eq : 2098 + 2304 * v = parent (7 + 8 * v) := by unfold parent; omega
  rw [eq]
  exact ⟨Or.inr (Or.inr ⟨7 + 8 * v, rfl, guard_two (Or.inr (by omega))⟩), Or.inr (by unfold parent; omega)⟩

private theorem sE {k x : ℕ} (m : ℕ) (he : x = 2 * m) :
    shortcutStep^[Nat.succ k] x = shortcutStep^[k] m := by
  rw [Function.iterate_succ_apply, show shortcutStep x = m by rw [ss_even x (by omega)]; omega]

private theorem sO {k x : ℕ} (m : ℕ) (ho : 3 * x + 1 = 2 * m) :
    shortcutStep^[Nat.succ k] x = shortcutStep^[k] m := by
  rw [Function.iterate_succ_apply, show shortcutStep x = m by rw [ss_odd x (by omega)]; omega]

theorem paid_of_direct_stratified {L ceiling h c : ℕ} {price : ℕ → ℕ}
    (hliveB : Live (parent h)) (hliveC : Live c) (hc_row : c % 288 = 82) (hc_pos : 0 < c)
    (ord : price c * c < price (parent h) * parent h)
    (lo : Meets (parent h) c) (hi : Meets (9 * parent h - 1) (9 * c - 1)) :
    Paid (ThreeRow314Price.weight L price ceiling) h := by
  have wLt : ThreeRow314Price.weight L price ceiling c <
      ThreeRow314Price.weight L price ceiling (parent h) := by
    rw [ThreeRow314Price.at_open314 hliveC hc_row,
      ThreeRow314Price.at_open314 hliveB (by unfold parent; omega)]
    exact ord
  exact Or.inr (Or.inr (Or.inl ⟨c, hc_pos, by omega, wLt, lo, hi⟩))

theorem swapped_of_crossed_stratified {L ceiling : ℕ} {price : ℕ → ℕ} {b c : ℕ}
    (hliveB : Live b) (hb_row : b % 288 = 82)
    (hliveC : Live c) (hc_row : c % 288 = 82) (hc_pos : 0 < c)
    (ord : price c * c < price b * b)
    (lo : Meets b (9 * c - 1)) (hi : Meets (9 * b - 1) c) :
    Swapped (ThreeRow314Price.weight L price ceiling) b := by
  obtain ⟨i, j, e_hi⟩ := hi
  obtain ⟨k, l, e_lo⟩ := lo
  have wLt : ThreeRow314Price.weight L price ceiling c <
      ThreeRow314Price.weight L price ceiling b := by
    rw [ThreeRow314Price.at_open314 hliveC hc_row,
      ThreeRow314Price.at_open314 hliveB hb_row]
    exact ord
  exact ⟨c, i, j, k, l, hc_pos, by omega, wLt, e_hi, e_lo⟩

/-! ## Class A1: Stratified H1 (`2^60 -> 2^30`, `C > B`) mutually-acyclic transfers -/

private theorem h1_a0_lo (u : ℕ) : Meets (328974994 + 2717908992 * u) (2631799954 + 21743271936 * u) := by
  refine ⟨21, 24, ?_⟩
  conv_lhs =>
    rw [sE (164487497 + 1358954496 * u) (by omega)]
    rw [sO (246731246 + 2038431744 * u) (by omega)]
    rw [sE (123365623 + 1019215872 * u) (by omega)]
    rw [sO (185048435 + 1528823808 * u) (by omega)]
    rw [sO (277572653 + 2293235712 * u) (by omega)]
    rw [sO (416358980 + 3439853568 * u) (by omega)]
    rw [sE (208179490 + 1719926784 * u) (by omega)]
    rw [sE (104089745 + 859963392 * u) (by omega)]
    rw [sO (156134618 + 1289945088 * u) (by omega)]
    rw [sE (78067309 + 644972544 * u) (by omega)]
    rw [sO (117100964 + 967458816 * u) (by omega)]
    rw [sE (58550482 + 483729408 * u) (by omega)]
    rw [sE (29275241 + 241864704 * u) (by omega)]
    rw [sO (43912862 + 362797056 * u) (by omega)]
    rw [sE (21956431 + 181398528 * u) (by omega)]
    rw [sO (32934647 + 272097792 * u) (by omega)]
    rw [sO (49401971 + 408146688 * u) (by omega)]
    rw [sO (74102957 + 612220032 * u) (by omega)]
    rw [sO (111154436 + 918330048 * u) (by omega)]
    rw [sE (55577218 + 459165024 * u) (by omega)]
    rw [sE (27788609 + 229582512 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (1315899977 + 10871635968 * u) (by omega)]
    rw [sO (1973849966 + 16307453952 * u) (by omega)]
    rw [sE (986924983 + 8153726976 * u) (by omega)]
    rw [sO (1480387475 + 12230590464 * u) (by omega)]
    rw [sO (2220581213 + 18345885696 * u) (by omega)]
    rw [sO (3330871820 + 27518828544 * u) (by omega)]
    rw [sE (1665435910 + 13759414272 * u) (by omega)]
    rw [sE (832717955 + 6879707136 * u) (by omega)]
    rw [sO (1249076933 + 10319560704 * u) (by omega)]
    rw [sO (1873615400 + 15479341056 * u) (by omega)]
    rw [sE (936807700 + 7739670528 * u) (by omega)]
    rw [sE (468403850 + 3869835264 * u) (by omega)]
    rw [sE (234201925 + 1934917632 * u) (by omega)]
    rw [sO (351302888 + 2902376448 * u) (by omega)]
    rw [sE (175651444 + 1451188224 * u) (by omega)]
    rw [sE (87825722 + 725594112 * u) (by omega)]
    rw [sE (43912861 + 362797056 * u) (by omega)]
    rw [sO (65869292 + 544195584 * u) (by omega)]
    rw [sE (32934646 + 272097792 * u) (by omega)]
    rw [sE (16467323 + 136048896 * u) (by omega)]
    rw [sO (24700985 + 204073344 * u) (by omega)]
    rw [sO (37051478 + 306110016 * u) (by omega)]
    rw [sE (18525739 + 153055008 * u) (by omega)]
    rw [sO (27788609 + 229582512 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h1_a0_hi (u : ℕ) : Meets (2960774945 + 24461180928 * u) (23686199585 + 195689447424 * u) := by
  refine ⟨10, 13, ?_⟩
  conv_lhs =>
    rw [sO (4441162418 + 36691771392 * u) (by omega)]
    rw [sE (2220581209 + 18345885696 * u) (by omega)]
    rw [sO (3330871814 + 27518828544 * u) (by omega)]
    rw [sE (1665435907 + 13759414272 * u) (by omega)]
    rw [sO (2498153861 + 20639121408 * u) (by omega)]
    rw [sO (3747230792 + 30958682112 * u) (by omega)]
    rw [sE (1873615396 + 15479341056 * u) (by omega)]
    rw [sE (936807698 + 7739670528 * u) (by omega)]
    rw [sE (468403849 + 3869835264 * u) (by omega)]
    rw [sO (702605774 + 5804752896 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (35529299378 + 293534171136 * u) (by omega)]
    rw [sE (17764649689 + 146767085568 * u) (by omega)]
    rw [sO (26646974534 + 220150628352 * u) (by omega)]
    rw [sE (13323487267 + 110075314176 * u) (by omega)]
    rw [sO (19985230901 + 165112971264 * u) (by omega)]
    rw [sO (29977846352 + 247669456896 * u) (by omega)]
    rw [sE (14988923176 + 123834728448 * u) (by omega)]
    rw [sE (7494461588 + 61917364224 * u) (by omega)]
    rw [sE (3747230794 + 30958682112 * u) (by omega)]
    rw [sE (1873615397 + 15479341056 * u) (by omega)]
    rw [sO (2810423096 + 23219011584 * u) (by omega)]
    rw [sE (1405211548 + 11609505792 * u) (by omega)]
    rw [sE (702605774 + 5804752896 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h1_stratified_a0 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (2631799954 + 21743271936 * u) * (2631799954 + 21743271936 * u) < price (328974994 + 2717908992 * u) * (328974994 + 2717908992 * u)) :
    Paid (ThreeRow314Price.weight L price ceiling) (1142274 + 9437184 * u) := by
  have hb : 328974994 + 2717908992 * u = parent (1142274 + 9437184 * u) := by unfold parent; omega
  have hlb : Live (parent (1142274 + 9437184 * u)) := by
    rw [← hb, show 328974994 + 2717908992 * u = 82 + 576 * (571137 + 4718592 * u) by omega]
    exact live_h1 _
  have hlc : Live (2631799954 + 21743271936 * u) := by
    rw [show 2631799954 + 21743271936 * u = 82 + 576 * (4569097 + 37748736 * u) by omega]
    exact live_h1 _
  apply paid_of_direct_stratified hlb hlc (by omega) (by omega) (hb ▸ ord)
  · rw [← hb]; exact h1_a0_lo u
  · rw [← hb, show 9 * (328974994 + 2717908992 * u) - 1 = 2960774945 + 24461180928 * u by omega,
        show 9 * (2631799954 + 21743271936 * u) - 1 = 23686199585 + 195689447424 * u by omega]
    exact h1_a0_hi u

theorem h1_decoupled_a0 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L : ℕ} (u : ℕ)
    (inSB : S (328974994 + 2717908992 * u)) (inSC : S (2631799954 + 21743271936 * u))
    (hfb : shieldFee (328974994 + 2717908992 * u) = shieldCap)
    (hfc : shieldFee (2631799954 + 21743271936 * u) ≤ low) :
    Paid (weight R S F M shieldFee offOneFee middleFee L) (1142274 + 9437184 * u) := by
  apply h1_stratified_a0 u
  rw [at_shield (by omega) inSB, at_shield (by omega) inSC, hfb]
  calc
    shieldFee (2631799954 + 21743271936 * u) * (2631799954 + 21743271936 * u)
        ≤ low * (2631799954 + 21743271936 * u) := Nat.mul_le_mul_right _ hfc
    _ < low * (9 * (328974994 + 2717908992 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold low; norm_num)
    _ = (low * 9) * (328974994 + 2717908992 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ shieldCap * (328974994 + 2717908992 * u) :=
          Nat.mul_le_mul_right _ (by unfold low shieldCap; norm_num)

theorem h1_a0_avoids (u : ℕ) : ¬ Six (1142274 + 9437184 * u) ∧ (1142274 + 9437184 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

private theorem h1_a1_lo (u : ℕ) : Meets (1016751826 + 2717908992 * u) (8134014610 + 21743271936 * u) := by
  refine ⟨25, 28, ?_⟩
  conv_lhs =>
    rw [sE (508375913 + 1358954496 * u) (by omega)]
    rw [sO (762563870 + 2038431744 * u) (by omega)]
    rw [sE (381281935 + 1019215872 * u) (by omega)]
    rw [sO (571922903 + 1528823808 * u) (by omega)]
    rw [sO (857884355 + 2293235712 * u) (by omega)]
    rw [sO (1286826533 + 3439853568 * u) (by omega)]
    rw [sO (1930239800 + 5159780352 * u) (by omega)]
    rw [sE (965119900 + 2579890176 * u) (by omega)]
    rw [sE (482559950 + 1289945088 * u) (by omega)]
    rw [sE (241279975 + 644972544 * u) (by omega)]
    rw [sO (361919963 + 967458816 * u) (by omega)]
    rw [sO (542879945 + 1451188224 * u) (by omega)]
    rw [sO (814319918 + 2176782336 * u) (by omega)]
    rw [sE (407159959 + 1088391168 * u) (by omega)]
    rw [sO (610739939 + 1632586752 * u) (by omega)]
    rw [sO (916109909 + 2448880128 * u) (by omega)]
    rw [sO (1374164864 + 3673320192 * u) (by omega)]
    rw [sE (687082432 + 1836660096 * u) (by omega)]
    rw [sE (343541216 + 918330048 * u) (by omega)]
    rw [sE (171770608 + 459165024 * u) (by omega)]
    rw [sE (85885304 + 229582512 * u) (by omega)]
    rw [sE (42942652 + 114791256 * u) (by omega)]
    rw [sE (21471326 + 57395628 * u) (by omega)]
    rw [sE (10735663 + 28697814 * u) (by omega)]
    rw [sO (16103495 + 43046721 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (4067007305 + 10871635968 * u) (by omega)]
    rw [sO (6100510958 + 16307453952 * u) (by omega)]
    rw [sE (3050255479 + 8153726976 * u) (by omega)]
    rw [sO (4575383219 + 12230590464 * u) (by omega)]
    rw [sO (6863074829 + 18345885696 * u) (by omega)]
    rw [sO (10294612244 + 27518828544 * u) (by omega)]
    rw [sE (5147306122 + 13759414272 * u) (by omega)]
    rw [sE (2573653061 + 6879707136 * u) (by omega)]
    rw [sO (3860479592 + 10319560704 * u) (by omega)]
    rw [sE (1930239796 + 5159780352 * u) (by omega)]
    rw [sE (965119898 + 2579890176 * u) (by omega)]
    rw [sE (482559949 + 1289945088 * u) (by omega)]
    rw [sO (723839924 + 1934917632 * u) (by omega)]
    rw [sE (361919962 + 967458816 * u) (by omega)]
    rw [sE (180959981 + 483729408 * u) (by omega)]
    rw [sO (271439972 + 725594112 * u) (by omega)]
    rw [sE (135719986 + 362797056 * u) (by omega)]
    rw [sE (67859993 + 181398528 * u) (by omega)]
    rw [sO (101789990 + 272097792 * u) (by omega)]
    rw [sE (50894995 + 136048896 * u) (by omega)]
    rw [sO (76342493 + 204073344 * u) (by omega)]
    rw [sO (114513740 + 306110016 * u) (by omega)]
    rw [sE (57256870 + 153055008 * u) (by omega)]
    rw [sE (28628435 + 76527504 * u) (by omega)]
    rw [sO (42942653 + 114791256 * u) (by omega)]
    rw [sO (64413980 + 172186884 * u) (by omega)]
    rw [sE (32206990 + 86093442 * u) (by omega)]
    rw [sE (16103495 + 43046721 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h1_a1_hi (u : ℕ) : Meets (9150766433 + 24461180928 * u) (73206131489 + 195689447424 * u) := by
  refine ⟨13, 16, ?_⟩
  conv_lhs =>
    rw [sO (13726149650 + 36691771392 * u) (by omega)]
    rw [sE (6863074825 + 18345885696 * u) (by omega)]
    rw [sO (10294612238 + 27518828544 * u) (by omega)]
    rw [sE (5147306119 + 13759414272 * u) (by omega)]
    rw [sO (7720959179 + 20639121408 * u) (by omega)]
    rw [sO (11581438769 + 30958682112 * u) (by omega)]
    rw [sO (17372158154 + 46438023168 * u) (by omega)]
    rw [sE (8686079077 + 23219011584 * u) (by omega)]
    rw [sO (13029118616 + 34828517376 * u) (by omega)]
    rw [sE (6514559308 + 17414258688 * u) (by omega)]
    rw [sE (3257279654 + 8707129344 * u) (by omega)]
    rw [sE (1628639827 + 4353564672 * u) (by omega)]
    rw [sO (2442959741 + 6530347008 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (109809197234 + 293534171136 * u) (by omega)]
    rw [sE (54904598617 + 146767085568 * u) (by omega)]
    rw [sO (82356897926 + 220150628352 * u) (by omega)]
    rw [sE (41178448963 + 110075314176 * u) (by omega)]
    rw [sO (61767673445 + 165112971264 * u) (by omega)]
    rw [sO (92651510168 + 247669456896 * u) (by omega)]
    rw [sE (46325755084 + 123834728448 * u) (by omega)]
    rw [sE (23162877542 + 61917364224 * u) (by omega)]
    rw [sE (11581438771 + 30958682112 * u) (by omega)]
    rw [sO (17372158157 + 46438023168 * u) (by omega)]
    rw [sO (26058237236 + 69657034752 * u) (by omega)]
    rw [sE (13029118618 + 34828517376 * u) (by omega)]
    rw [sE (6514559309 + 17414258688 * u) (by omega)]
    rw [sO (9771838964 + 26121388032 * u) (by omega)]
    rw [sE (4885919482 + 13060694016 * u) (by omega)]
    rw [sE (2442959741 + 6530347008 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h1_stratified_a1 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (8134014610 + 21743271936 * u) * (8134014610 + 21743271936 * u) < price (1016751826 + 2717908992 * u) * (1016751826 + 2717908992 * u)) :
    Paid (ThreeRow314Price.weight L price ceiling) (3530388 + 9437184 * u) := by
  have hb : 1016751826 + 2717908992 * u = parent (3530388 + 9437184 * u) := by unfold parent; omega
  have hlb : Live (parent (3530388 + 9437184 * u)) := by
    rw [← hb, show 1016751826 + 2717908992 * u = 82 + 576 * (1765194 + 4718592 * u) by omega]
    exact live_h1 _
  have hlc : Live (8134014610 + 21743271936 * u) := by
    rw [show 8134014610 + 21743271936 * u = 82 + 576 * (14121553 + 37748736 * u) by omega]
    exact live_h1 _
  apply paid_of_direct_stratified hlb hlc (by omega) (by omega) (hb ▸ ord)
  · rw [← hb]; exact h1_a1_lo u
  · rw [← hb, show 9 * (1016751826 + 2717908992 * u) - 1 = 9150766433 + 24461180928 * u by omega,
        show 9 * (8134014610 + 21743271936 * u) - 1 = 73206131489 + 195689447424 * u by omega]
    exact h1_a1_hi u

theorem h1_decoupled_a1 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L : ℕ} (u : ℕ)
    (inSB : S (1016751826 + 2717908992 * u)) (inSC : S (8134014610 + 21743271936 * u))
    (hfb : shieldFee (1016751826 + 2717908992 * u) = shieldCap)
    (hfc : shieldFee (8134014610 + 21743271936 * u) ≤ low) :
    Paid (weight R S F M shieldFee offOneFee middleFee L) (3530388 + 9437184 * u) := by
  apply h1_stratified_a1 u
  rw [at_shield (by omega) inSB, at_shield (by omega) inSC, hfb]
  calc
    shieldFee (8134014610 + 21743271936 * u) * (8134014610 + 21743271936 * u)
        ≤ low * (8134014610 + 21743271936 * u) := Nat.mul_le_mul_right _ hfc
    _ < low * (9 * (1016751826 + 2717908992 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold low; norm_num)
    _ = (low * 9) * (1016751826 + 2717908992 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ shieldCap * (1016751826 + 2717908992 * u) :=
          Nat.mul_le_mul_right _ (by unfold low shieldCap; norm_num)

theorem h1_a1_avoids (u : ℕ) : ¬ Six (3530388 + 9437184 * u) ∧ (3530388 + 9437184 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

private theorem h1_a2_lo (u : ℕ) : Meets (1622501074 + 5435817984 * u) (12980008594 + 43486543872 * u) := by
  refine ⟨24, 27, ?_⟩
  conv_lhs =>
    rw [sE (811250537 + 2717908992 * u) (by omega)]
    rw [sO (1216875806 + 4076863488 * u) (by omega)]
    rw [sE (608437903 + 2038431744 * u) (by omega)]
    rw [sO (912656855 + 3057647616 * u) (by omega)]
    rw [sO (1368985283 + 4586471424 * u) (by omega)]
    rw [sO (2053477925 + 6879707136 * u) (by omega)]
    rw [sO (3080216888 + 10319560704 * u) (by omega)]
    rw [sE (1540108444 + 5159780352 * u) (by omega)]
    rw [sE (770054222 + 2579890176 * u) (by omega)]
    rw [sE (385027111 + 1289945088 * u) (by omega)]
    rw [sO (577540667 + 1934917632 * u) (by omega)]
    rw [sO (866311001 + 2902376448 * u) (by omega)]
    rw [sO (1299466502 + 4353564672 * u) (by omega)]
    rw [sE (649733251 + 2176782336 * u) (by omega)]
    rw [sO (974599877 + 3265173504 * u) (by omega)]
    rw [sO (1461899816 + 4897760256 * u) (by omega)]
    rw [sE (730949908 + 2448880128 * u) (by omega)]
    rw [sE (365474954 + 1224440064 * u) (by omega)]
    rw [sE (182737477 + 612220032 * u) (by omega)]
    rw [sO (274106216 + 918330048 * u) (by omega)]
    rw [sE (137053108 + 459165024 * u) (by omega)]
    rw [sE (68526554 + 229582512 * u) (by omega)]
    rw [sE (34263277 + 114791256 * u) (by omega)]
    rw [sO (51394916 + 172186884 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (6490004297 + 21743271936 * u) (by omega)]
    rw [sO (9735006446 + 32614907904 * u) (by omega)]
    rw [sE (4867503223 + 16307453952 * u) (by omega)]
    rw [sO (7301254835 + 24461180928 * u) (by omega)]
    rw [sO (10951882253 + 36691771392 * u) (by omega)]
    rw [sO (16427823380 + 55037657088 * u) (by omega)]
    rw [sE (8213911690 + 27518828544 * u) (by omega)]
    rw [sE (4106955845 + 13759414272 * u) (by omega)]
    rw [sO (6160433768 + 20639121408 * u) (by omega)]
    rw [sE (3080216884 + 10319560704 * u) (by omega)]
    rw [sE (1540108442 + 5159780352 * u) (by omega)]
    rw [sE (770054221 + 2579890176 * u) (by omega)]
    rw [sO (1155081332 + 3869835264 * u) (by omega)]
    rw [sE (577540666 + 1934917632 * u) (by omega)]
    rw [sE (288770333 + 967458816 * u) (by omega)]
    rw [sO (433155500 + 1451188224 * u) (by omega)]
    rw [sE (216577750 + 725594112 * u) (by omega)]
    rw [sE (108288875 + 362797056 * u) (by omega)]
    rw [sO (162433313 + 544195584 * u) (by omega)]
    rw [sO (243649970 + 816293376 * u) (by omega)]
    rw [sE (121824985 + 408146688 * u) (by omega)]
    rw [sO (182737478 + 612220032 * u) (by omega)]
    rw [sE (91368739 + 306110016 * u) (by omega)]
    rw [sO (137053109 + 459165024 * u) (by omega)]
    rw [sO (205579664 + 688747536 * u) (by omega)]
    rw [sE (102789832 + 344373768 * u) (by omega)]
    rw [sE (51394916 + 172186884 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h1_a2_hi (u : ℕ) : Meets (14602509665 + 48922361856 * u) (116820077345 + 391378894848 * u) := by
  refine ⟨13, 16, ?_⟩
  conv_lhs =>
    rw [sO (21903764498 + 73383542784 * u) (by omega)]
    rw [sE (10951882249 + 36691771392 * u) (by omega)]
    rw [sO (16427823374 + 55037657088 * u) (by omega)]
    rw [sE (8213911687 + 27518828544 * u) (by omega)]
    rw [sO (12320867531 + 41278242816 * u) (by omega)]
    rw [sO (18481301297 + 61917364224 * u) (by omega)]
    rw [sO (27721951946 + 92876046336 * u) (by omega)]
    rw [sE (13860975973 + 46438023168 * u) (by omega)]
    rw [sO (20791463960 + 69657034752 * u) (by omega)]
    rw [sE (10395731980 + 34828517376 * u) (by omega)]
    rw [sE (5197865990 + 17414258688 * u) (by omega)]
    rw [sE (2598932995 + 8707129344 * u) (by omega)]
    rw [sO (3898399493 + 13060694016 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (175230116018 + 587068342272 * u) (by omega)]
    rw [sE (87615058009 + 293534171136 * u) (by omega)]
    rw [sO (131422587014 + 440301256704 * u) (by omega)]
    rw [sE (65711293507 + 220150628352 * u) (by omega)]
    rw [sO (98566940261 + 330225942528 * u) (by omega)]
    rw [sO (147850410392 + 495338913792 * u) (by omega)]
    rw [sE (73925205196 + 247669456896 * u) (by omega)]
    rw [sE (36962602598 + 123834728448 * u) (by omega)]
    rw [sE (18481301299 + 61917364224 * u) (by omega)]
    rw [sO (27721951949 + 92876046336 * u) (by omega)]
    rw [sO (41582927924 + 139314069504 * u) (by omega)]
    rw [sE (20791463962 + 69657034752 * u) (by omega)]
    rw [sE (10395731981 + 34828517376 * u) (by omega)]
    rw [sO (15593597972 + 52242776064 * u) (by omega)]
    rw [sE (7796798986 + 26121388032 * u) (by omega)]
    rw [sE (3898399493 + 13060694016 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h1_stratified_a2 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (12980008594 + 43486543872 * u) * (12980008594 + 43486543872 * u) < price (1622501074 + 5435817984 * u) * (1622501074 + 5435817984 * u)) :
    Paid (ThreeRow314Price.weight L price ceiling) (5633684 + 18874368 * u) := by
  have hb : 1622501074 + 5435817984 * u = parent (5633684 + 18874368 * u) := by unfold parent; omega
  have hlb : Live (parent (5633684 + 18874368 * u)) := by
    rw [← hb, show 1622501074 + 5435817984 * u = 82 + 576 * (2816842 + 9437184 * u) by omega]
    exact live_h1 _
  have hlc : Live (12980008594 + 43486543872 * u) := by
    rw [show 12980008594 + 43486543872 * u = 82 + 576 * (22534737 + 75497472 * u) by omega]
    exact live_h1 _
  apply paid_of_direct_stratified hlb hlc (by omega) (by omega) (hb ▸ ord)
  · rw [← hb]; exact h1_a2_lo u
  · rw [← hb, show 9 * (1622501074 + 5435817984 * u) - 1 = 14602509665 + 48922361856 * u by omega,
        show 9 * (12980008594 + 43486543872 * u) - 1 = 116820077345 + 391378894848 * u by omega]
    exact h1_a2_hi u

theorem h1_decoupled_a2 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L : ℕ} (u : ℕ)
    (inSB : S (1622501074 + 5435817984 * u)) (inSC : S (12980008594 + 43486543872 * u))
    (hfb : shieldFee (1622501074 + 5435817984 * u) = shieldCap)
    (hfc : shieldFee (12980008594 + 43486543872 * u) ≤ low) :
    Paid (weight R S F M shieldFee offOneFee middleFee L) (5633684 + 18874368 * u) := by
  apply h1_stratified_a2 u
  rw [at_shield (by omega) inSB, at_shield (by omega) inSC, hfb]
  calc
    shieldFee (12980008594 + 43486543872 * u) * (12980008594 + 43486543872 * u)
        ≤ low * (12980008594 + 43486543872 * u) := Nat.mul_le_mul_right _ hfc
    _ < low * (9 * (1622501074 + 5435817984 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold low; norm_num)
    _ = (low * 9) * (1622501074 + 5435817984 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ shieldCap * (1622501074 + 5435817984 * u) :=
          Nat.mul_le_mul_right _ (by unfold low shieldCap; norm_num)

theorem h1_a2_avoids (u : ℕ) : ¬ Six (5633684 + 18874368 * u) ∧ (5633684 + 18874368 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

private theorem h1_a3_lo (u : ℕ) : Meets (102252373714 + 880602513408 * u) (1552957925921 + 13374150672384 * u) := by
  refine ⟨25, 21, ?_⟩
  conv_lhs =>
    rw [sE (51126186857 + 440301256704 * u) (by omega)]
    rw [sO (76689280286 + 660451885056 * u) (by omega)]
    rw [sE (38344640143 + 330225942528 * u) (by omega)]
    rw [sO (57516960215 + 495338913792 * u) (by omega)]
    rw [sO (86275440323 + 743008370688 * u) (by omega)]
    rw [sO (129413160485 + 1114512556032 * u) (by omega)]
    rw [sO (194119740728 + 1671768834048 * u) (by omega)]
    rw [sE (97059870364 + 835884417024 * u) (by omega)]
    rw [sE (48529935182 + 417942208512 * u) (by omega)]
    rw [sE (24264967591 + 208971104256 * u) (by omega)]
    rw [sO (36397451387 + 313456656384 * u) (by omega)]
    rw [sO (54596177081 + 470184984576 * u) (by omega)]
    rw [sO (81894265622 + 705277476864 * u) (by omega)]
    rw [sE (40947132811 + 352638738432 * u) (by omega)]
    rw [sO (61420699217 + 528958107648 * u) (by omega)]
    rw [sO (92131048826 + 793437161472 * u) (by omega)]
    rw [sE (46065524413 + 396718580736 * u) (by omega)]
    rw [sO (69098286620 + 595077871104 * u) (by omega)]
    rw [sE (34549143310 + 297538935552 * u) (by omega)]
    rw [sE (17274571655 + 148769467776 * u) (by omega)]
    rw [sO (25911857483 + 223154201664 * u) (by omega)]
    rw [sO (38867786225 + 334731302496 * u) (by omega)]
    rw [sO (58301679338 + 502096953744 * u) (by omega)]
    rw [sE (29150839669 + 251048476872 * u) (by omega)]
    rw [sO (43726259504 + 376572715308 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (2329436888882 + 20061226008576 * u) (by omega)]
    rw [sE (1164718444441 + 10030613004288 * u) (by omega)]
    rw [sO (1747077666662 + 15045919506432 * u) (by omega)]
    rw [sE (873538833331 + 7522959753216 * u) (by omega)]
    rw [sO (1310308249997 + 11284439629824 * u) (by omega)]
    rw [sO (1965462374996 + 16926659444736 * u) (by omega)]
    rw [sE (982731187498 + 8463329722368 * u) (by omega)]
    rw [sE (491365593749 + 4231664861184 * u) (by omega)]
    rw [sO (737048390624 + 6347497291776 * u) (by omega)]
    rw [sE (368524195312 + 3173748645888 * u) (by omega)]
    rw [sE (184262097656 + 1586874322944 * u) (by omega)]
    rw [sE (92131048828 + 793437161472 * u) (by omega)]
    rw [sE (46065524414 + 396718580736 * u) (by omega)]
    rw [sE (23032762207 + 198359290368 * u) (by omega)]
    rw [sO (34549143311 + 297538935552 * u) (by omega)]
    rw [sO (51823714967 + 446308403328 * u) (by omega)]
    rw [sO (77735572451 + 669462604992 * u) (by omega)]
    rw [sO (116603358677 + 1004193907488 * u) (by omega)]
    rw [sO (174905038016 + 1506290861232 * u) (by omega)]
    rw [sE (87452519008 + 753145430616 * u) (by omega)]
    rw [sE (43726259504 + 376572715308 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h1_a3_hi (u : ℕ) : Meets (920271363425 + 7925422620672 * u) (172550880658 + 1486016741376 * u) := by
  refine ⟨27, 23, ?_⟩
  conv_lhs =>
    rw [sO (1380407045138 + 11888133931008 * u) (by omega)]
    rw [sE (690203522569 + 5944066965504 * u) (by omega)]
    rw [sO (1035305283854 + 8916100448256 * u) (by omega)]
    rw [sE (517652641927 + 4458050224128 * u) (by omega)]
    rw [sO (776478962891 + 6687075336192 * u) (by omega)]
    rw [sO (1164718444337 + 10030613004288 * u) (by omega)]
    rw [sO (1747077666506 + 15045919506432 * u) (by omega)]
    rw [sE (873538833253 + 7522959753216 * u) (by omega)]
    rw [sO (1310308249880 + 11284439629824 * u) (by omega)]
    rw [sE (655154124940 + 5642219814912 * u) (by omega)]
    rw [sE (327577062470 + 2821109907456 * u) (by omega)]
    rw [sE (163788531235 + 1410554953728 * u) (by omega)]
    rw [sO (245682796853 + 2115832430592 * u) (by omega)]
    rw [sO (368524195280 + 3173748645888 * u) (by omega)]
    rw [sE (184262097640 + 1586874322944 * u) (by omega)]
    rw [sE (92131048820 + 793437161472 * u) (by omega)]
    rw [sE (46065524410 + 396718580736 * u) (by omega)]
    rw [sE (23032762205 + 198359290368 * u) (by omega)]
    rw [sO (34549143308 + 297538935552 * u) (by omega)]
    rw [sE (17274571654 + 148769467776 * u) (by omega)]
    rw [sE (8637285827 + 74384733888 * u) (by omega)]
    rw [sO (12955928741 + 111577100832 * u) (by omega)]
    rw [sO (19433893112 + 167365651248 * u) (by omega)]
    rw [sE (9716946556 + 83682825624 * u) (by omega)]
    rw [sE (4858473278 + 41841412812 * u) (by omega)]
    rw [sE (2429236639 + 20920706406 * u) (by omega)]
    rw [sO (3643854959 + 31381059609 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (86275440329 + 743008370688 * u) (by omega)]
    rw [sO (129413160494 + 1114512556032 * u) (by omega)]
    rw [sE (64706580247 + 557256278016 * u) (by omega)]
    rw [sO (97059870371 + 835884417024 * u) (by omega)]
    rw [sO (145589805557 + 1253826625536 * u) (by omega)]
    rw [sO (218384708336 + 1880739938304 * u) (by omega)]
    rw [sE (109192354168 + 940369969152 * u) (by omega)]
    rw [sE (54596177084 + 470184984576 * u) (by omega)]
    rw [sE (27298088542 + 235092492288 * u) (by omega)]
    rw [sE (13649044271 + 117546246144 * u) (by omega)]
    rw [sO (20473566407 + 176319369216 * u) (by omega)]
    rw [sO (30710349611 + 264479053824 * u) (by omega)]
    rw [sO (46065524417 + 396718580736 * u) (by omega)]
    rw [sO (69098286626 + 595077871104 * u) (by omega)]
    rw [sE (34549143313 + 297538935552 * u) (by omega)]
    rw [sO (51823714970 + 446308403328 * u) (by omega)]
    rw [sE (25911857485 + 223154201664 * u) (by omega)]
    rw [sO (38867786228 + 334731302496 * u) (by omega)]
    rw [sE (19433893114 + 167365651248 * u) (by omega)]
    rw [sE (9716946557 + 83682825624 * u) (by omega)]
    rw [sO (14575419836 + 125524238436 * u) (by omega)]
    rw [sE (7287709918 + 62762119218 * u) (by omega)]
    rw [sE (3643854959 + 31381059609 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h1_stratified_a3 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (172550880658 + 1486016741376 * u) * (172550880658 + 1486016741376 * u) < price (102252373714 + 880602513408 * u) * (102252373714 + 880602513408 * u)) :
    Swapped (ThreeRow314Price.weight L price ceiling) (102252373714 + 880602513408 * u) := by
  have hlb : Live (102252373714 + 880602513408 * u) := by
    rw [show 102252373714 + 880602513408 * u = 82 + 576 * (177521482 + 1528823808 * u) by omega]
    exact live_h1 _
  have hlc : Live (172550880658 + 1486016741376 * u) := by
    rw [show 172550880658 + 1486016741376 * u = 82 + 576 * (299567501 + 2579890176 * u) by omega]
    exact live_h1 _
  exact swapped_of_crossed_stratified hlb (by omega) hlc (by omega) (by omega) ord
    (by rw [show 9 * (172550880658 + 1486016741376 * u) - 1 = 1552957925921 + 13374150672384 * u by omega]; exact h1_a3_lo u)
    (by rw [show 9 * (102252373714 + 880602513408 * u) - 1 = 920271363425 + 7925422620672 * u by omega]; exact h1_a3_hi u)

theorem h1_decoupled_a3 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L : ℕ} (u : ℕ)
    (inSB : S (102252373714 + 880602513408 * u)) (inSC : S (172550880658 + 1486016741376 * u))
    (hfb : shieldFee (102252373714 + 880602513408 * u) = shieldCap)
    (hfc : shieldFee (172550880658 + 1486016741376 * u) ≤ low) :
    Swapped (weight R S F M shieldFee offOneFee middleFee L) (102252373714 + 880602513408 * u) := by
  apply h1_stratified_a3 u
  rw [at_shield (by omega) inSB, at_shield (by omega) inSC, hfb]
  calc
    shieldFee (172550880658 + 1486016741376 * u) * (172550880658 + 1486016741376 * u)
        ≤ low * (172550880658 + 1486016741376 * u) := Nat.mul_le_mul_right _ hfc
    _ < low * (9 * (102252373714 + 880602513408 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold low; norm_num)
    _ = (low * 9) * (102252373714 + 880602513408 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ shieldCap * (102252373714 + 880602513408 * u) :=
          Nat.mul_le_mul_right _ (by unfold low shieldCap; norm_num)

theorem h1_a3_avoids (u : ℕ) : ¬ Six (355042964 + 3057647616 * u) ∧ (355042964 + 3057647616 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

private theorem h1_a4_lo (u : ℕ) : Meets (4150031122 + 10871635968 * u) (29511332434 + 77309411328 * u) := by
  refine ⟨11, 17, ?_⟩
  conv_lhs =>
    rw [sE (2075015561 + 5435817984 * u) (by omega)]
    rw [sO (3112523342 + 8153726976 * u) (by omega)]
    rw [sE (1556261671 + 4076863488 * u) (by omega)]
    rw [sO (2334392507 + 6115295232 * u) (by omega)]
    rw [sO (3501588761 + 9172942848 * u) (by omega)]
    rw [sO (5252383142 + 13759414272 * u) (by omega)]
    rw [sE (2626191571 + 6879707136 * u) (by omega)]
    rw [sO (3939287357 + 10319560704 * u) (by omega)]
    rw [sO (5908931036 + 15479341056 * u) (by omega)]
    rw [sE (2954465518 + 7739670528 * u) (by omega)]
    rw [sE (1477232759 + 3869835264 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (14755666217 + 38654705664 * u) (by omega)]
    rw [sO (22133499326 + 57982058496 * u) (by omega)]
    rw [sE (11066749663 + 28991029248 * u) (by omega)]
    rw [sO (16600124495 + 43486543872 * u) (by omega)]
    rw [sO (24900186743 + 65229815808 * u) (by omega)]
    rw [sO (37350280115 + 97844723712 * u) (by omega)]
    rw [sO (56025420173 + 146767085568 * u) (by omega)]
    rw [sO (84038130260 + 220150628352 * u) (by omega)]
    rw [sE (42019065130 + 110075314176 * u) (by omega)]
    rw [sE (21009532565 + 55037657088 * u) (by omega)]
    rw [sO (31514298848 + 82556485632 * u) (by omega)]
    rw [sE (15757149424 + 41278242816 * u) (by omega)]
    rw [sE (7878574712 + 20639121408 * u) (by omega)]
    rw [sE (3939287356 + 10319560704 * u) (by omega)]
    rw [sE (1969643678 + 5159780352 * u) (by omega)]
    rw [sE (984821839 + 2579890176 * u) (by omega)]
    rw [sO (1477232759 + 3869835264 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h1_a4_hi (u : ℕ) : Meets (37350280097 + 97844723712 * u) (265601991905 + 695784701952 * u) := by
  refine ⟨18, 24, ?_⟩
  conv_lhs =>
    rw [sO (56025420146 + 146767085568 * u) (by omega)]
    rw [sE (28012710073 + 73383542784 * u) (by omega)]
    rw [sO (42019065110 + 110075314176 * u) (by omega)]
    rw [sE (21009532555 + 55037657088 * u) (by omega)]
    rw [sO (31514298833 + 82556485632 * u) (by omega)]
    rw [sO (47271448250 + 123834728448 * u) (by omega)]
    rw [sE (23635724125 + 61917364224 * u) (by omega)]
    rw [sO (35453586188 + 92876046336 * u) (by omega)]
    rw [sE (17726793094 + 46438023168 * u) (by omega)]
    rw [sE (8863396547 + 23219011584 * u) (by omega)]
    rw [sO (13295094821 + 34828517376 * u) (by omega)]
    rw [sO (19942642232 + 52242776064 * u) (by omega)]
    rw [sE (9971321116 + 26121388032 * u) (by omega)]
    rw [sE (4985660558 + 13060694016 * u) (by omega)]
    rw [sE (2492830279 + 6530347008 * u) (by omega)]
    rw [sO (3739245419 + 9795520512 * u) (by omega)]
    rw [sO (5608868129 + 14693280768 * u) (by omega)]
    rw [sO (8413302194 + 22039921152 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (398402987858 + 1043677052928 * u) (by omega)]
    rw [sE (199201493929 + 521838526464 * u) (by omega)]
    rw [sO (298802240894 + 782757789696 * u) (by omega)]
    rw [sE (149401120447 + 391378894848 * u) (by omega)]
    rw [sO (224101680671 + 587068342272 * u) (by omega)]
    rw [sO (336152521007 + 880602513408 * u) (by omega)]
    rw [sO (504228781511 + 1320903770112 * u) (by omega)]
    rw [sO (756343172267 + 1981355655168 * u) (by omega)]
    rw [sO (1134514758401 + 2972033482752 * u) (by omega)]
    rw [sO (1701772137602 + 4458050224128 * u) (by omega)]
    rw [sE (850886068801 + 2229025112064 * u) (by omega)]
    rw [sO (1276329103202 + 3343537668096 * u) (by omega)]
    rw [sE (638164551601 + 1671768834048 * u) (by omega)]
    rw [sO (957246827402 + 2507653251072 * u) (by omega)]
    rw [sE (478623413701 + 1253826625536 * u) (by omega)]
    rw [sO (717935120552 + 1880739938304 * u) (by omega)]
    rw [sE (358967560276 + 940369969152 * u) (by omega)]
    rw [sE (179483780138 + 470184984576 * u) (by omega)]
    rw [sE (89741890069 + 235092492288 * u) (by omega)]
    rw [sO (134612835104 + 352638738432 * u) (by omega)]
    rw [sE (67306417552 + 176319369216 * u) (by omega)]
    rw [sE (33653208776 + 88159684608 * u) (by omega)]
    rw [sE (16826604388 + 44079842304 * u) (by omega)]
    rw [sE (8413302194 + 22039921152 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h1_stratified_a4 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (29511332434 + 77309411328 * u) * (29511332434 + 77309411328 * u) < price (4150031122 + 10871635968 * u) * (4150031122 + 10871635968 * u)) :
    Paid (ThreeRow314Price.weight L price ceiling) (14409830 + 37748736 * u) := by
  have hb : 4150031122 + 10871635968 * u = parent (14409830 + 37748736 * u) := by unfold parent; omega
  have hlb : Live (parent (14409830 + 37748736 * u)) := by
    rw [← hb, show 4150031122 + 10871635968 * u = 82 + 576 * (7204915 + 18874368 * u) by omega]
    exact live_h1 _
  have hlc : Live (29511332434 + 77309411328 * u) := by
    rw [show 29511332434 + 77309411328 * u = 82 + 576 * (51234952 + 134217728 * u) by omega]
    exact live_h1 _
  apply paid_of_direct_stratified hlb hlc (by omega) (by omega) (hb ▸ ord)
  · rw [← hb]; exact h1_a4_lo u
  · rw [← hb, show 9 * (4150031122 + 10871635968 * u) - 1 = 37350280097 + 97844723712 * u by omega,
        show 9 * (29511332434 + 77309411328 * u) - 1 = 265601991905 + 695784701952 * u by omega]
    exact h1_a4_hi u

theorem h1_decoupled_a4 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L : ℕ} (u : ℕ)
    (inSB : S (4150031122 + 10871635968 * u)) (inSC : S (29511332434 + 77309411328 * u))
    (hfb : shieldFee (4150031122 + 10871635968 * u) = shieldCap)
    (hfc : shieldFee (29511332434 + 77309411328 * u) ≤ low) :
    Paid (weight R S F M shieldFee offOneFee middleFee L) (14409830 + 37748736 * u) := by
  apply h1_stratified_a4 u
  rw [at_shield (by omega) inSB, at_shield (by omega) inSC, hfb]
  calc
    shieldFee (29511332434 + 77309411328 * u) * (29511332434 + 77309411328 * u)
        ≤ low * (29511332434 + 77309411328 * u) := Nat.mul_le_mul_right _ hfc
    _ < low * (9 * (4150031122 + 10871635968 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold low; norm_num)
    _ = (low * 9) * (4150031122 + 10871635968 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ shieldCap * (4150031122 + 10871635968 * u) :=
          Nat.mul_le_mul_right _ (by unfold low shieldCap; norm_num)

theorem h1_a4_avoids (u : ℕ) : ¬ Six (14409830 + 37748736 * u) ∧ (14409830 + 37748736 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega


/-! ## Class B: Raised-Middle H2 (`Middle_c6 \ Direct \ Floor -> Shield`) transfers -/

private theorem h2_b0_lo (u : ℕ) : Meets (10164803122 + 10871635968 * u) (2258845138 + 2415919104 * u) := by
  refine ⟨27, 28, ?_⟩
  conv_lhs =>
    rw [sE (5082401561 + 5435817984 * u) (by omega)]
    rw [sO (7623602342 + 8153726976 * u) (by omega)]
    rw [sE (3811801171 + 4076863488 * u) (by omega)]
    rw [sO (5717701757 + 6115295232 * u) (by omega)]
    rw [sO (8576552636 + 9172942848 * u) (by omega)]
    rw [sE (4288276318 + 4586471424 * u) (by omega)]
    rw [sE (2144138159 + 2293235712 * u) (by omega)]
    rw [sO (3216207239 + 3439853568 * u) (by omega)]
    rw [sO (4824310859 + 5159780352 * u) (by omega)]
    rw [sO (7236466289 + 7739670528 * u) (by omega)]
    rw [sO (10854699434 + 11609505792 * u) (by omega)]
    rw [sE (5427349717 + 5804752896 * u) (by omega)]
    rw [sO (8141024576 + 8707129344 * u) (by omega)]
    rw [sE (4070512288 + 4353564672 * u) (by omega)]
    rw [sE (2035256144 + 2176782336 * u) (by omega)]
    rw [sE (1017628072 + 1088391168 * u) (by omega)]
    rw [sE (508814036 + 544195584 * u) (by omega)]
    rw [sE (254407018 + 272097792 * u) (by omega)]
    rw [sE (127203509 + 136048896 * u) (by omega)]
    rw [sO (190805264 + 204073344 * u) (by omega)]
    rw [sE (95402632 + 102036672 * u) (by omega)]
    rw [sE (47701316 + 51018336 * u) (by omega)]
    rw [sE (23850658 + 25509168 * u) (by omega)]
    rw [sE (11925329 + 12754584 * u) (by omega)]
    rw [sO (17887994 + 19131876 * u) (by omega)]
    rw [sE (8943997 + 9565938 * u) (by omega)]
    rw [sO (13415996 + 14348907 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (1129422569 + 1207959552 * u) (by omega)]
    rw [sO (1694133854 + 1811939328 * u) (by omega)]
    rw [sE (847066927 + 905969664 * u) (by omega)]
    rw [sO (1270600391 + 1358954496 * u) (by omega)]
    rw [sO (1905900587 + 2038431744 * u) (by omega)]
    rw [sO (2858850881 + 3057647616 * u) (by omega)]
    rw [sO (4288276322 + 4586471424 * u) (by omega)]
    rw [sE (2144138161 + 2293235712 * u) (by omega)]
    rw [sO (3216207242 + 3439853568 * u) (by omega)]
    rw [sE (1608103621 + 1719926784 * u) (by omega)]
    rw [sO (2412155432 + 2579890176 * u) (by omega)]
    rw [sE (1206077716 + 1289945088 * u) (by omega)]
    rw [sE (603038858 + 644972544 * u) (by omega)]
    rw [sE (301519429 + 322486272 * u) (by omega)]
    rw [sO (452279144 + 483729408 * u) (by omega)]
    rw [sE (226139572 + 241864704 * u) (by omega)]
    rw [sE (113069786 + 120932352 * u) (by omega)]
    rw [sE (56534893 + 60466176 * u) (by omega)]
    rw [sO (84802340 + 90699264 * u) (by omega)]
    rw [sE (42401170 + 45349632 * u) (by omega)]
    rw [sE (21200585 + 22674816 * u) (by omega)]
    rw [sO (31800878 + 34012224 * u) (by omega)]
    rw [sE (15900439 + 17006112 * u) (by omega)]
    rw [sO (23850659 + 25509168 * u) (by omega)]
    rw [sO (35775989 + 38263752 * u) (by omega)]
    rw [sO (53663984 + 57395628 * u) (by omega)]
    rw [sE (26831992 + 28697814 * u) (by omega)]
    rw [sE (13415996 + 14348907 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h2_b0_hi (u : ℕ) : Meets (91483228097 + 97844723712 * u) (20329606241 + 21743271936 * u) := by
  refine ⟨11, 12, ?_⟩
  conv_lhs =>
    rw [sO (137224842146 + 146767085568 * u) (by omega)]
    rw [sE (68612421073 + 73383542784 * u) (by omega)]
    rw [sO (102918631610 + 110075314176 * u) (by omega)]
    rw [sE (51459315805 + 55037657088 * u) (by omega)]
    rw [sO (77188973708 + 82556485632 * u) (by omega)]
    rw [sE (38594486854 + 41278242816 * u) (by omega)]
    rw [sE (19297243427 + 20639121408 * u) (by omega)]
    rw [sO (28945865141 + 30958682112 * u) (by omega)]
    rw [sO (43418797712 + 46438023168 * u) (by omega)]
    rw [sE (21709398856 + 23219011584 * u) (by omega)]
    rw [sE (10854699428 + 11609505792 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (30494409362 + 32614907904 * u) (by omega)]
    rw [sE (15247204681 + 16307453952 * u) (by omega)]
    rw [sO (22870807022 + 24461180928 * u) (by omega)]
    rw [sE (11435403511 + 12230590464 * u) (by omega)]
    rw [sO (17153105267 + 18345885696 * u) (by omega)]
    rw [sO (25729657901 + 27518828544 * u) (by omega)]
    rw [sO (38594486852 + 41278242816 * u) (by omega)]
    rw [sE (19297243426 + 20639121408 * u) (by omega)]
    rw [sE (9648621713 + 10319560704 * u) (by omega)]
    rw [sO (14472932570 + 15479341056 * u) (by omega)]
    rw [sE (7236466285 + 7739670528 * u) (by omega)]
    rw [sO (10854699428 + 11609505792 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h2_middle_b0 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (2258845138 + 2415919104 * u) * (2258845138 + 2415919104 * u) < price (10164803122 + 10871635968 * u) * (10164803122 + 10871635968 * u)) :
    Paid (ThreeRow314Price.weight L price ceiling) (35294455 + 37748736 * u) := by
  have hb : 10164803122 + 10871635968 * u = parent (35294455 + 37748736 * u) := by unfold parent; omega
  have hlb : Live (parent (35294455 + 37748736 * u)) := by
    rw [← hb, show 10164803122 + 10871635968 * u = 2098 + 2304 * (4411806 + 4718592 * u) by omega]
    exact live_h2 _
  have hlc : Live (2258845138 + 2415919104 * u) := by
    rw [show 2258845138 + 2415919104 * u = 82 + 576 * (3921606 + 4194304 * u) by omega]
    exact live_h1 _
  apply paid_of_direct_stratified hlb hlc (by omega) (by omega) (hb ▸ ord)
  · rw [← hb]; exact h2_b0_lo u
  · rw [← hb, show 9 * (10164803122 + 10871635968 * u) - 1 = 91483228097 + 97844723712 * u by omega,
        show 9 * (2258845138 + 2415919104 * u) - 1 = 20329606241 + 21743271936 * u by omega]
    exact h2_b0_hi u

theorem h2_decoupled_b0 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L : ℕ} (u : ℕ)
    (offF : ¬ F (10164803122 + 10871635968 * u)) (inM : M (10164803122 + 10871635968 * u))
    (inS : S (2258845138 + 2415919104 * u)) (hm : middleBase ≤ middleFee (10164803122 + 10871635968 * u)) :
    Paid (weight R S F M shieldFee offOneFee middleFee L) (35294455 + 37748736 * u) := by
  apply h2_middle_b0 u
  have nspec : (10164803122 + 10871635968 * u) % 9437184 ≠ 6010930 := by omega
  rw [at_shield (by omega) inS, at_middle (by omega) nspec offF inM]
  calc
    shieldFee (2258845138 + 2415919104 * u) * (2258845138 + 2415919104 * u)
        ≤ shieldCap * (2258845138 + 2415919104 * u) := Nat.mul_le_mul_right _ (fb.shield_le _ (by omega))
    _ < shieldCap * (2 * (10164803122 + 10871635968 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold shieldCap; norm_num)
    _ = (shieldCap * 2) * (10164803122 + 10871635968 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ middleBase * (10164803122 + 10871635968 * u) :=
          Nat.mul_le_mul_right _ (by unfold shieldCap middleBase; norm_num)
    _ ≤ middleFee (10164803122 + 10871635968 * u) * (10164803122 + 10871635968 * u) := Nat.mul_le_mul_right _ hm

theorem h2_b0_avoids (u : ℕ) : ¬ Six (35294455 + 37748736 * u) ∧ (35294455 + 37748736 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

private theorem h2_b1_lo (u : ℕ) : Meets (7446894130 + 21743271936 * u) (1654865362 + 4831838208 * u) := by
  refine ⟨28, 29, ?_⟩
  conv_lhs =>
    rw [sE (3723447065 + 10871635968 * u) (by omega)]
    rw [sO (5585170598 + 16307453952 * u) (by omega)]
    rw [sE (2792585299 + 8153726976 * u) (by omega)]
    rw [sO (4188877949 + 12230590464 * u) (by omega)]
    rw [sO (6283316924 + 18345885696 * u) (by omega)]
    rw [sE (3141658462 + 9172942848 * u) (by omega)]
    rw [sE (1570829231 + 4586471424 * u) (by omega)]
    rw [sO (2356243847 + 6879707136 * u) (by omega)]
    rw [sO (3534365771 + 10319560704 * u) (by omega)]
    rw [sO (5301548657 + 15479341056 * u) (by omega)]
    rw [sO (7952322986 + 23219011584 * u) (by omega)]
    rw [sE (3976161493 + 11609505792 * u) (by omega)]
    rw [sO (5964242240 + 17414258688 * u) (by omega)]
    rw [sE (2982121120 + 8707129344 * u) (by omega)]
    rw [sE (1491060560 + 4353564672 * u) (by omega)]
    rw [sE (745530280 + 2176782336 * u) (by omega)]
    rw [sE (372765140 + 1088391168 * u) (by omega)]
    rw [sE (186382570 + 544195584 * u) (by omega)]
    rw [sE (93191285 + 272097792 * u) (by omega)]
    rw [sO (139786928 + 408146688 * u) (by omega)]
    rw [sE (69893464 + 204073344 * u) (by omega)]
    rw [sE (34946732 + 102036672 * u) (by omega)]
    rw [sE (17473366 + 51018336 * u) (by omega)]
    rw [sE (8736683 + 25509168 * u) (by omega)]
    rw [sO (13105025 + 38263752 * u) (by omega)]
    rw [sO (19657538 + 57395628 * u) (by omega)]
    rw [sE (9828769 + 28697814 * u) (by omega)]
    rw [sO (14743154 + 43046721 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (827432681 + 2415919104 * u) (by omega)]
    rw [sO (1241149022 + 3623878656 * u) (by omega)]
    rw [sE (620574511 + 1811939328 * u) (by omega)]
    rw [sO (930861767 + 2717908992 * u) (by omega)]
    rw [sO (1396292651 + 4076863488 * u) (by omega)]
    rw [sO (2094438977 + 6115295232 * u) (by omega)]
    rw [sO (3141658466 + 9172942848 * u) (by omega)]
    rw [sE (1570829233 + 4586471424 * u) (by omega)]
    rw [sO (2356243850 + 6879707136 * u) (by omega)]
    rw [sE (1178121925 + 3439853568 * u) (by omega)]
    rw [sO (1767182888 + 5159780352 * u) (by omega)]
    rw [sE (883591444 + 2579890176 * u) (by omega)]
    rw [sE (441795722 + 1289945088 * u) (by omega)]
    rw [sE (220897861 + 644972544 * u) (by omega)]
    rw [sO (331346792 + 967458816 * u) (by omega)]
    rw [sE (165673396 + 483729408 * u) (by omega)]
    rw [sE (82836698 + 241864704 * u) (by omega)]
    rw [sE (41418349 + 120932352 * u) (by omega)]
    rw [sO (62127524 + 181398528 * u) (by omega)]
    rw [sE (31063762 + 90699264 * u) (by omega)]
    rw [sE (15531881 + 45349632 * u) (by omega)]
    rw [sO (23297822 + 68024448 * u) (by omega)]
    rw [sE (11648911 + 34012224 * u) (by omega)]
    rw [sO (17473367 + 51018336 * u) (by omega)]
    rw [sO (26210051 + 76527504 * u) (by omega)]
    rw [sO (39315077 + 114791256 * u) (by omega)]
    rw [sO (58972616 + 172186884 * u) (by omega)]
    rw [sE (29486308 + 86093442 * u) (by omega)]
    rw [sE (14743154 + 43046721 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h2_b1_hi (u : ℕ) : Meets (67022047169 + 195689447424 * u) (14893788257 + 43486543872 * u) := by
  refine ⟨11, 12, ?_⟩
  conv_lhs =>
    rw [sO (100533070754 + 293534171136 * u) (by omega)]
    rw [sE (50266535377 + 146767085568 * u) (by omega)]
    rw [sO (75399803066 + 220150628352 * u) (by omega)]
    rw [sE (37699901533 + 110075314176 * u) (by omega)]
    rw [sO (56549852300 + 165112971264 * u) (by omega)]
    rw [sE (28274926150 + 82556485632 * u) (by omega)]
    rw [sE (14137463075 + 41278242816 * u) (by omega)]
    rw [sO (21206194613 + 61917364224 * u) (by omega)]
    rw [sO (31809291920 + 92876046336 * u) (by omega)]
    rw [sE (15904645960 + 46438023168 * u) (by omega)]
    rw [sE (7952322980 + 23219011584 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (22340682386 + 65229815808 * u) (by omega)]
    rw [sE (11170341193 + 32614907904 * u) (by omega)]
    rw [sO (16755511790 + 48922361856 * u) (by omega)]
    rw [sE (8377755895 + 24461180928 * u) (by omega)]
    rw [sO (12566633843 + 36691771392 * u) (by omega)]
    rw [sO (18849950765 + 55037657088 * u) (by omega)]
    rw [sO (28274926148 + 82556485632 * u) (by omega)]
    rw [sE (14137463074 + 41278242816 * u) (by omega)]
    rw [sE (7068731537 + 20639121408 * u) (by omega)]
    rw [sO (10603097306 + 30958682112 * u) (by omega)]
    rw [sE (5301548653 + 15479341056 * u) (by omega)]
    rw [sO (7952322980 + 23219011584 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h2_middle_b1 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (1654865362 + 4831838208 * u) * (1654865362 + 4831838208 * u) < price (7446894130 + 21743271936 * u) * (7446894130 + 21743271936 * u)) :
    Paid (ThreeRow314Price.weight L price ceiling) (25857271 + 75497472 * u) := by
  have hb : 7446894130 + 21743271936 * u = parent (25857271 + 75497472 * u) := by unfold parent; omega
  have hlb : Live (parent (25857271 + 75497472 * u)) := by
    rw [← hb, show 7446894130 + 21743271936 * u = 2098 + 2304 * (3232158 + 9437184 * u) by omega]
    exact live_h2 _
  have hlc : Live (1654865362 + 4831838208 * u) := by
    rw [show 1654865362 + 4831838208 * u = 82 + 576 * (2873030 + 8388608 * u) by omega]
    exact live_h1 _
  apply paid_of_direct_stratified hlb hlc (by omega) (by omega) (hb ▸ ord)
  · rw [← hb]; exact h2_b1_lo u
  · rw [← hb, show 9 * (7446894130 + 21743271936 * u) - 1 = 67022047169 + 195689447424 * u by omega,
        show 9 * (1654865362 + 4831838208 * u) - 1 = 14893788257 + 43486543872 * u by omega]
    exact h2_b1_hi u

theorem h2_decoupled_b1 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L : ℕ} (u : ℕ)
    (offF : ¬ F (7446894130 + 21743271936 * u)) (inM : M (7446894130 + 21743271936 * u))
    (inS : S (1654865362 + 4831838208 * u)) (hm : middleBase ≤ middleFee (7446894130 + 21743271936 * u)) :
    Paid (weight R S F M shieldFee offOneFee middleFee L) (25857271 + 75497472 * u) := by
  apply h2_middle_b1 u
  have nspec : (7446894130 + 21743271936 * u) % 9437184 ≠ 6010930 := by omega
  rw [at_shield (by omega) inS, at_middle (by omega) nspec offF inM]
  calc
    shieldFee (1654865362 + 4831838208 * u) * (1654865362 + 4831838208 * u)
        ≤ shieldCap * (1654865362 + 4831838208 * u) := Nat.mul_le_mul_right _ (fb.shield_le _ (by omega))
    _ < shieldCap * (2 * (7446894130 + 21743271936 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold shieldCap; norm_num)
    _ = (shieldCap * 2) * (7446894130 + 21743271936 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ middleBase * (7446894130 + 21743271936 * u) :=
          Nat.mul_le_mul_right _ (by unfold shieldCap middleBase; norm_num)
    _ ≤ middleFee (7446894130 + 21743271936 * u) * (7446894130 + 21743271936 * u) := Nat.mul_le_mul_right _ hm

theorem h2_b1_avoids (u : ℕ) : ¬ Six (25857271 + 75497472 * u) ∧ (25857271 + 75497472 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

private theorem h2_b2_lo (u : ℕ) : Meets (10164803122 + 21743271936 * u) (2258845138 + 4831838208 * u) := by
  refine ⟨28, 29, ?_⟩
  conv_lhs =>
    rw [sE (5082401561 + 10871635968 * u) (by omega)]
    rw [sO (7623602342 + 16307453952 * u) (by omega)]
    rw [sE (3811801171 + 8153726976 * u) (by omega)]
    rw [sO (5717701757 + 12230590464 * u) (by omega)]
    rw [sO (8576552636 + 18345885696 * u) (by omega)]
    rw [sE (4288276318 + 9172942848 * u) (by omega)]
    rw [sE (2144138159 + 4586471424 * u) (by omega)]
    rw [sO (3216207239 + 6879707136 * u) (by omega)]
    rw [sO (4824310859 + 10319560704 * u) (by omega)]
    rw [sO (7236466289 + 15479341056 * u) (by omega)]
    rw [sO (10854699434 + 23219011584 * u) (by omega)]
    rw [sE (5427349717 + 11609505792 * u) (by omega)]
    rw [sO (8141024576 + 17414258688 * u) (by omega)]
    rw [sE (4070512288 + 8707129344 * u) (by omega)]
    rw [sE (2035256144 + 4353564672 * u) (by omega)]
    rw [sE (1017628072 + 2176782336 * u) (by omega)]
    rw [sE (508814036 + 1088391168 * u) (by omega)]
    rw [sE (254407018 + 544195584 * u) (by omega)]
    rw [sE (127203509 + 272097792 * u) (by omega)]
    rw [sO (190805264 + 408146688 * u) (by omega)]
    rw [sE (95402632 + 204073344 * u) (by omega)]
    rw [sE (47701316 + 102036672 * u) (by omega)]
    rw [sE (23850658 + 51018336 * u) (by omega)]
    rw [sE (11925329 + 25509168 * u) (by omega)]
    rw [sO (17887994 + 38263752 * u) (by omega)]
    rw [sE (8943997 + 19131876 * u) (by omega)]
    rw [sO (13415996 + 28697814 * u) (by omega)]
    rw [sE (6707998 + 14348907 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (1129422569 + 2415919104 * u) (by omega)]
    rw [sO (1694133854 + 3623878656 * u) (by omega)]
    rw [sE (847066927 + 1811939328 * u) (by omega)]
    rw [sO (1270600391 + 2717908992 * u) (by omega)]
    rw [sO (1905900587 + 4076863488 * u) (by omega)]
    rw [sO (2858850881 + 6115295232 * u) (by omega)]
    rw [sO (4288276322 + 9172942848 * u) (by omega)]
    rw [sE (2144138161 + 4586471424 * u) (by omega)]
    rw [sO (3216207242 + 6879707136 * u) (by omega)]
    rw [sE (1608103621 + 3439853568 * u) (by omega)]
    rw [sO (2412155432 + 5159780352 * u) (by omega)]
    rw [sE (1206077716 + 2579890176 * u) (by omega)]
    rw [sE (603038858 + 1289945088 * u) (by omega)]
    rw [sE (301519429 + 644972544 * u) (by omega)]
    rw [sO (452279144 + 967458816 * u) (by omega)]
    rw [sE (226139572 + 483729408 * u) (by omega)]
    rw [sE (113069786 + 241864704 * u) (by omega)]
    rw [sE (56534893 + 120932352 * u) (by omega)]
    rw [sO (84802340 + 181398528 * u) (by omega)]
    rw [sE (42401170 + 90699264 * u) (by omega)]
    rw [sE (21200585 + 45349632 * u) (by omega)]
    rw [sO (31800878 + 68024448 * u) (by omega)]
    rw [sE (15900439 + 34012224 * u) (by omega)]
    rw [sO (23850659 + 51018336 * u) (by omega)]
    rw [sO (35775989 + 76527504 * u) (by omega)]
    rw [sO (53663984 + 114791256 * u) (by omega)]
    rw [sE (26831992 + 57395628 * u) (by omega)]
    rw [sE (13415996 + 28697814 * u) (by omega)]
    rw [sE (6707998 + 14348907 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h2_b2_hi (u : ℕ) : Meets (91483228097 + 195689447424 * u) (20329606241 + 43486543872 * u) := by
  refine ⟨11, 12, ?_⟩
  conv_lhs =>
    rw [sO (137224842146 + 293534171136 * u) (by omega)]
    rw [sE (68612421073 + 146767085568 * u) (by omega)]
    rw [sO (102918631610 + 220150628352 * u) (by omega)]
    rw [sE (51459315805 + 110075314176 * u) (by omega)]
    rw [sO (77188973708 + 165112971264 * u) (by omega)]
    rw [sE (38594486854 + 82556485632 * u) (by omega)]
    rw [sE (19297243427 + 41278242816 * u) (by omega)]
    rw [sO (28945865141 + 61917364224 * u) (by omega)]
    rw [sO (43418797712 + 92876046336 * u) (by omega)]
    rw [sE (21709398856 + 46438023168 * u) (by omega)]
    rw [sE (10854699428 + 23219011584 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (30494409362 + 65229815808 * u) (by omega)]
    rw [sE (15247204681 + 32614907904 * u) (by omega)]
    rw [sO (22870807022 + 48922361856 * u) (by omega)]
    rw [sE (11435403511 + 24461180928 * u) (by omega)]
    rw [sO (17153105267 + 36691771392 * u) (by omega)]
    rw [sO (25729657901 + 55037657088 * u) (by omega)]
    rw [sO (38594486852 + 82556485632 * u) (by omega)]
    rw [sE (19297243426 + 41278242816 * u) (by omega)]
    rw [sE (9648621713 + 20639121408 * u) (by omega)]
    rw [sO (14472932570 + 30958682112 * u) (by omega)]
    rw [sE (7236466285 + 15479341056 * u) (by omega)]
    rw [sO (10854699428 + 23219011584 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h2_middle_b2 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (2258845138 + 4831838208 * u) * (2258845138 + 4831838208 * u) < price (10164803122 + 21743271936 * u) * (10164803122 + 21743271936 * u)) :
    Paid (ThreeRow314Price.weight L price ceiling) (35294455 + 75497472 * u) := by
  have hb : 10164803122 + 21743271936 * u = parent (35294455 + 75497472 * u) := by unfold parent; omega
  have hlb : Live (parent (35294455 + 75497472 * u)) := by
    rw [← hb, show 10164803122 + 21743271936 * u = 2098 + 2304 * (4411806 + 9437184 * u) by omega]
    exact live_h2 _
  have hlc : Live (2258845138 + 4831838208 * u) := by
    rw [show 2258845138 + 4831838208 * u = 82 + 576 * (3921606 + 8388608 * u) by omega]
    exact live_h1 _
  apply paid_of_direct_stratified hlb hlc (by omega) (by omega) (hb ▸ ord)
  · rw [← hb]; exact h2_b2_lo u
  · rw [← hb, show 9 * (10164803122 + 21743271936 * u) - 1 = 91483228097 + 195689447424 * u by omega,
        show 9 * (2258845138 + 4831838208 * u) - 1 = 20329606241 + 43486543872 * u by omega]
    exact h2_b2_hi u

theorem h2_decoupled_b2 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L : ℕ} (u : ℕ)
    (offF : ¬ F (10164803122 + 21743271936 * u)) (inM : M (10164803122 + 21743271936 * u))
    (inS : S (2258845138 + 4831838208 * u)) (hm : middleBase ≤ middleFee (10164803122 + 21743271936 * u)) :
    Paid (weight R S F M shieldFee offOneFee middleFee L) (35294455 + 75497472 * u) := by
  apply h2_middle_b2 u
  have nspec : (10164803122 + 21743271936 * u) % 9437184 ≠ 6010930 := by omega
  rw [at_shield (by omega) inS, at_middle (by omega) nspec offF inM]
  calc
    shieldFee (2258845138 + 4831838208 * u) * (2258845138 + 4831838208 * u)
        ≤ shieldCap * (2258845138 + 4831838208 * u) := Nat.mul_le_mul_right _ (fb.shield_le _ (by omega))
    _ < shieldCap * (2 * (10164803122 + 21743271936 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold shieldCap; norm_num)
    _ = (shieldCap * 2) * (10164803122 + 21743271936 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ middleBase * (10164803122 + 21743271936 * u) :=
          Nat.mul_le_mul_right _ (by unfold shieldCap middleBase; norm_num)
    _ ≤ middleFee (10164803122 + 21743271936 * u) * (10164803122 + 21743271936 * u) := Nat.mul_le_mul_right _ hm

theorem h2_b2_avoids (u : ℕ) : ¬ Six (35294455 + 75497472 * u) ∧ (35294455 + 75497472 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

private theorem h2_b3_lo (u : ℕ) : Meets (28948923442 + 2087354105856 * u) (439661774753 + 31701690482688 * u) := by
  refine ⟨33, 29, ?_⟩
  conv_lhs =>
    rw [sE (14474461721 + 1043677052928 * u) (by omega)]
    rw [sO (21711692582 + 1565515579392 * u) (by omega)]
    rw [sE (10855846291 + 782757789696 * u) (by omega)]
    rw [sO (16283769437 + 1174136684544 * u) (by omega)]
    rw [sO (24425654156 + 1761205026816 * u) (by omega)]
    rw [sE (12212827078 + 880602513408 * u) (by omega)]
    rw [sE (6106413539 + 440301256704 * u) (by omega)]
    rw [sO (9159620309 + 660451885056 * u) (by omega)]
    rw [sO (13739430464 + 990677827584 * u) (by omega)]
    rw [sE (6869715232 + 495338913792 * u) (by omega)]
    rw [sE (3434857616 + 247669456896 * u) (by omega)]
    rw [sE (1717428808 + 123834728448 * u) (by omega)]
    rw [sE (858714404 + 61917364224 * u) (by omega)]
    rw [sE (429357202 + 30958682112 * u) (by omega)]
    rw [sE (214678601 + 15479341056 * u) (by omega)]
    rw [sO (322017902 + 23219011584 * u) (by omega)]
    rw [sE (161008951 + 11609505792 * u) (by omega)]
    rw [sO (241513427 + 17414258688 * u) (by omega)]
    rw [sO (362270141 + 26121388032 * u) (by omega)]
    rw [sO (543405212 + 39182082048 * u) (by omega)]
    rw [sE (271702606 + 19591041024 * u) (by omega)]
    rw [sE (135851303 + 9795520512 * u) (by omega)]
    rw [sO (203776955 + 14693280768 * u) (by omega)]
    rw [sO (305665433 + 22039921152 * u) (by omega)]
    rw [sO (458498150 + 33059881728 * u) (by omega)]
    rw [sE (229249075 + 16529940864 * u) (by omega)]
    rw [sO (343873613 + 24794911296 * u) (by omega)]
    rw [sO (515810420 + 37192366944 * u) (by omega)]
    rw [sE (257905210 + 18596183472 * u) (by omega)]
    rw [sE (128952605 + 9298091736 * u) (by omega)]
    rw [sO (193428908 + 13947137604 * u) (by omega)]
    rw [sE (96714454 + 6973568802 * u) (by omega)]
    rw [sE (48357227 + 3486784401 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sO (659492662130 + 47552535724032 * u) (by omega)]
    rw [sE (329746331065 + 23776267862016 * u) (by omega)]
    rw [sO (494619496598 + 35664401793024 * u) (by omega)]
    rw [sE (247309748299 + 17832200896512 * u) (by omega)]
    rw [sO (370964622449 + 26748301344768 * u) (by omega)]
    rw [sO (556446933674 + 40122452017152 * u) (by omega)]
    rw [sE (278223466837 + 20061226008576 * u) (by omega)]
    rw [sO (417335200256 + 30091839012864 * u) (by omega)]
    rw [sE (208667600128 + 15045919506432 * u) (by omega)]
    rw [sE (104333800064 + 7522959753216 * u) (by omega)]
    rw [sE (52166900032 + 3761479876608 * u) (by omega)]
    rw [sE (26083450016 + 1880739938304 * u) (by omega)]
    rw [sE (13041725008 + 940369969152 * u) (by omega)]
    rw [sE (6520862504 + 470184984576 * u) (by omega)]
    rw [sE (3260431252 + 235092492288 * u) (by omega)]
    rw [sE (1630215626 + 117546246144 * u) (by omega)]
    rw [sE (815107813 + 58773123072 * u) (by omega)]
    rw [sO (1222661720 + 88159684608 * u) (by omega)]
    rw [sE (611330860 + 44079842304 * u) (by omega)]
    rw [sE (305665430 + 22039921152 * u) (by omega)]
    rw [sE (152832715 + 11019960576 * u) (by omega)]
    rw [sO (229249073 + 16529940864 * u) (by omega)]
    rw [sO (343873610 + 24794911296 * u) (by omega)]
    rw [sE (171936805 + 12397455648 * u) (by omega)]
    rw [sO (257905208 + 18596183472 * u) (by omega)]
    rw [sE (128952604 + 9298091736 * u) (by omega)]
    rw [sE (64476302 + 4649045868 * u) (by omega)]
    rw [sE (32238151 + 2324522934 * u) (by omega)]
    rw [sO (48357227 + 3486784401 * u) (by omega)]
    rw [Function.iterate_zero_apply]
private theorem h2_b3_hi (u : ℕ) : Meets (260540310977 + 18786186952704 * u) (48851308306 + 3522410053632 * u) := by
  refine ⟨12, 8, ?_⟩
  conv_lhs =>
    rw [sO (390810466466 + 28179280429056 * u) (by omega)]
    rw [sE (195405233233 + 14089640214528 * u) (by omega)]
    rw [sO (293107849850 + 21134460321792 * u) (by omega)]
    rw [sE (146553924925 + 10567230160896 * u) (by omega)]
    rw [sO (219830887388 + 15850845241344 * u) (by omega)]
    rw [sE (109915443694 + 7925422620672 * u) (by omega)]
    rw [sE (54957721847 + 3962711310336 * u) (by omega)]
    rw [sO (82436582771 + 5944066965504 * u) (by omega)]
    rw [sO (123654874157 + 8916100448256 * u) (by omega)]
    rw [sO (185482311236 + 13374150672384 * u) (by omega)]
    rw [sE (92741155618 + 6687075336192 * u) (by omega)]
    rw [sE (46370577809 + 3343537668096 * u) (by omega)]
    rw [Function.iterate_zero_apply]
  conv_rhs =>
    rw [sE (24425654153 + 1761205026816 * u) (by omega)]
    rw [sO (36638481230 + 2641807540224 * u) (by omega)]
    rw [sE (18319240615 + 1320903770112 * u) (by omega)]
    rw [sO (27478860923 + 1981355655168 * u) (by omega)]
    rw [sO (41218291385 + 2972033482752 * u) (by omega)]
    rw [sO (61827437078 + 4458050224128 * u) (by omega)]
    rw [sE (30913718539 + 2229025112064 * u) (by omega)]
    rw [sO (46370577809 + 3343537668096 * u) (by omega)]
    rw [Function.iterate_zero_apply]

theorem h2_middle_b3 {L ceiling : ℕ} {price : ℕ → ℕ} (u : ℕ)
    (ord : price (48851308306 + 3522410053632 * u) * (48851308306 + 3522410053632 * u) < price (28948923442 + 2087354105856 * u) * (28948923442 + 2087354105856 * u)) :
    Swapped (ThreeRow314Price.weight L price ceiling) (28948923442 + 2087354105856 * u) := by
  have hlb : Live (28948923442 + 2087354105856 * u) := by
    rw [show 28948923442 + 2087354105856 * u = 2098 + 2304 * (12564636 + 905969664 * u) by omega]
    exact live_h2 _
  have hlc : Live (48851308306 + 3522410053632 * u) := by
    rw [show 48851308306 + 3522410053632 * u = 82 + 576 * (84811299 + 6115295232 * u) by omega]
    exact live_h1 _
  exact swapped_of_crossed_stratified hlb (by omega) hlc (by omega) (by omega) ord
    (by rw [show 9 * (48851308306 + 3522410053632 * u) - 1 = 439661774753 + 31701690482688 * u by omega]; exact h2_b3_lo u)
    (by rw [show 9 * (28948923442 + 2087354105856 * u) - 1 = 260540310977 + 18786186952704 * u by omega]; exact h2_b3_hi u)

theorem h2_decoupled_b3 {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L : ℕ} (u : ℕ)
    (offF : ¬ F (28948923442 + 2087354105856 * u)) (inM : M (28948923442 + 2087354105856 * u))
    (inS : S (48851308306 + 3522410053632 * u)) (hm : middleBase ≤ middleFee (28948923442 + 2087354105856 * u)) :
    Swapped (weight R S F M shieldFee offOneFee middleFee L) (28948923442 + 2087354105856 * u) := by
  apply h2_middle_b3 u
  have nspec : (28948923442 + 2087354105856 * u) % 9437184 ≠ 6010930 := by omega
  rw [at_shield (by omega) inS, at_middle (by omega) nspec offF inM]
  calc
    shieldFee (48851308306 + 3522410053632 * u) * (48851308306 + 3522410053632 * u)
        ≤ shieldCap * (48851308306 + 3522410053632 * u) := Nat.mul_le_mul_right _ (fb.shield_le _ (by omega))
    _ < shieldCap * (2 * (28948923442 + 2087354105856 * u)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by unfold shieldCap; norm_num)
    _ = (shieldCap * 2) * (28948923442 + 2087354105856 * u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ middleBase * (28948923442 + 2087354105856 * u) :=
          Nat.mul_le_mul_right _ (by unfold shieldCap middleBase; norm_num)
    _ ≤ middleFee (28948923442 + 2087354105856 * u) * (28948923442 + 2087354105856 * u) := Nat.mul_le_mul_right _ hm

theorem h2_b3_avoids (u : ℕ) : ¬ Six (100517095 + 7247757312 * u) ∧ (100517095 + 7247757312 * u) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega


#print axioms paid_of_direct_stratified
#print axioms swapped_of_crossed_stratified
#print axioms h1_decoupled_a0
#print axioms h1_decoupled_a3
#print axioms h1_decoupled_a4
#print axioms h2_decoupled_b0
#print axioms h2_decoupled_b2
#print axioms h2_decoupled_b3

end CollatzConjecture.Row314StratifiedTransfers
