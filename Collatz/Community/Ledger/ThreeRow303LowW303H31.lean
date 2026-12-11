import Collatz.Community.Ledger.ThreeSaturated303ResidueRank
import Collatz.Community.Ledger.ThreeRow314Height38Residue
import Collatz.Community.Ledger.ThreeOriginalPrices
import Collatz.Community.Ledger.ThreeRow303LowW303H35H33

/-! # Row 303 at exact own heights 31, at the saturated W303 caller

Row-303 parent `B = 91 + 144 i` with `272 + 432 i = 2^a n`, `n` odd. `W303` is the rank of
@kolpakovalexander's `ThreeSaturated303ResidueRank`: `384 * TriplingNineStackedThree.rank` on the
marked row-224 sources and on the row-303 sources with `2^8 ∣ 3b - 1`, and
`TriplingNineStackedThree.residueRank` elsewhere. Its `residue_agreement_iff_remaining` pays exact
height 37 and every height `≥ 39`, and `ThreeExact38SameCaller` (@kelvinleung) pays height 38; the
row-303 heights `≤ 36` stay in the remaining clause. This file pays the exact heights listed below
from `TriplingAgreementBelowWith W303 P (91 + 144 i)` at that same caller.

## Method

The checker is the one of `ThreeRow303LowW303H35H33` (imported): the caller costs `384 B`
(`W303_caller`), each helper `c + 2^S 3^E m` is priced at `wW c S E` times its value (its residue
tariff when the helper shape fixes it unmarked, else `384`), `checkW` buys the helpers for every `m`
at once and walks their forced affine arms from the node of `B` to the node of `9B - 1`, and
`covW_sound` is the soundness of a dyadic tree of cofactor classes below `n ≡ r1 (mod 54)`. Each
tree below is checked by `decide +kernel`.

| height | classes | max depth `t` | helpers |
|---|---|---|---|
| 31 | 46 | 13 | 131 |

Certificates were found by a bidirectional search over the forced-affine graph and replayed with
an independent Python port of `checkW` before the kernel check.

## Exports

`q303_height<a>_W303` for each height above: from `TriplingAgreementBelowWith W303 P (91 + 144 i)`
at the same caller, for every odd cofactor `n`.

Connection to Collatz: `TriplingNineStackedThree.collatz_of` gives convergence of every positive
start, hence `noDivergentOrbit` and `noNontrivialCycle`, once the comparisons `P b ↔ P (9b - 1)`
hold, and the W303 consolidation reduces those comparisons to the remaining bottom callbacks at the
W303 rank. This file proves the row-303 callback at the exact heights listed above at that rank.
The other lower row-303 heights, and the remaining row-224 and row-314 callbacks, are not proved
here, so neither `noDivergentOrbit` nor `noNontrivialCycle` follows from this file.

Credits: @kolpakovalexander (W303, residue repricing), @erichou and wmid (off-label meeting chains,
`ThreeChain303`).
-/

namespace CollatzConjecture.ThreeRow303LowW303H31
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices CollatzConjecture.ThreeRow314Height38Residue
  CollatzConjecture.ThreeSaturated303ResidueRank CollatzConjecture.ThreeRow303LowW303H35H33


/-- Height 31: cofactor classes below `n ≡ 37 (mod 54)`. -/
def T31 : CovW := (.split (.split (.split (.split (.leaf [(1988665291,18,11), (8380219186,28,6)]) (.split (.split (.split (.leaf [(159337414900,30,7), (251792457778,37,3), (453738184795,22,13)]) (.split (.leaf [(12001266893044,31,9), (4500475084891,28,10)]) (.leaf [(1474361885908,17,15), (1965815847883,19,14)]))) (.leaf [(6290695433035,40,2), (3538516181140,36,4), (2519119429723,26,10)])) (.split (.split (.leaf [(3816794273851,41,2), (2146946777236,37,4), (1610210082907,35,5), (1719496802395,24,12)]) (.leaf [(5784918293035,35,5), (5491152912475,27,10)])) (.split (.split (.leaf [(1039939928308,31,7), (4930085585044,38,4), (3697564188763,36,5), (3948521914459,25,12)]) (.split (.split (.split (.split (.leaf [(5354213605714,42,3), (21416854421755,44,3)]) (.leaf [(1440020643787,27,9), (258911366021236,44,3), (393665643509995,24,16), (35032013442235,11,22), (155522229534811,29,12)])) (.leaf [(22174400250100,34,7), (140164110221428,43,3), (106557304716379,22,16), (202292383172500,15,21), (118263467999323,38,6), (79917978537307,20,17), (84193425948763,28,12)])) (.leaf [(4318561842004,14,18), (4858382072242,11,20), (38343920320603,33,8)])) (.leaf [(757946253268,27,8), (27286065119323,29,10)]))) (.split (.split (.leaf [(3498787733842,39,3), (17712612901108,35,7)]) (.split (.leaf [(6910623351028,33,7), (10920491221042,40,3), (19679079776347,25,13)]) (.leaf [(16303716827380,33,7), (103055592783988,42,3), (78346205641819,21,16), (16526152752571,14,19), (16526152752562,14,19)]))) (.leaf [(16221688822315,36,5), (15397931188315,28,10)])))))) (.leaf [(724417817419,37,2), (543313363060,35,3), (413044448347,14,16)])) (.split (.split (.split (.split (.split (.split (.leaf [(221679452683,30,9), (443358904564,31,9)]) (.leaf [(10788909613579,30,9), (21577819226356,31,9), (8091682209883,28,10), (20482070593771,23,14)])) (.leaf [(2752647266548,28,9), (5799816462484,37,4), (4349862346843,35,5), (11010589065451,30,9), (10451457589483,22,14)])) (.split (.split (.leaf [(1272660885748,32,7), (4525016482036,37,5)]) (.split (.split (.leaf [(25154191797355,44,2), (28684549233172,22,16)]) (.leaf [(37133091864667,33,8), (118960066271476,22,16), (74266183729243,34,8), (12546569489554,14,19), (1568321186194,11,19)])) (.leaf [(9103585837204,37,4), (72828686696788,40,4)]))) (.leaf [(5431401381979,30,8)]))) (.split (.split (.leaf [(1625108250763,37,4), (541702750267,37,3), (771291611218,28,9)]) (.split (.leaf [(7191385866523,38,4), (9101597737204,32,8)]) (.leaf [(9161970548635,37,4), (489742544818,9,19)]))) (.leaf [(4707439608340,25,11), (8368781525236,29,9)]))) (.split (.leaf [(929323548811,35,4), (309774516562,35,3), (1764262674676,28,9)]) (.split (.split (.leaf [(232351358932,21,12)]) (.leaf [(219088071028,35,2), (7887170568340,37,4)])) (.leaf [(5104031760523,36,4), (425335980052,34,3), (10208063521108,37,4)])))) (.leaf [(516827731348,36,2), (775241598772,35,3), (9701461963,16,11), (193810398130,33,3)]))) (.split (.split (.split (.split (.split (.leaf [(208684450324,27,10), (219848638987,35,5), (208684450036,27,10)]) (.leaf [(97767088084,20,11), (86904078292,23,9)])) (.split (.leaf [(3076270326091,37,4), (128177930251,34,3), (2920053473524,29,9), (2595603087595,32,7)]) (.leaf [(8642547941707,37,4), (4321273970836,36,4), (307984939858,10,18), (7292149825771,32,7)]))) (.split (.leaf [(28110053332,19,11), (24986714068,22,9)]) (.leaf [(1413652414708,28,8), (744639954994,35,3), (1341865377883,20,13)]))) (.split (.split (.leaf [(494458110235,35,4), (659277480187,37,3), (234674454619,26,9)]) (.split (.leaf [(397833928795,29,7), (49729241035,26,7)]) (.leaf []))) (.leaf [(2380485624139,35,4), (396747604018,34,3), (714952065115,19,13)]))) (.leaf [(284899497364,35,2), (427349247796,34,3), (594210763,15,9), (469499860,21,5)])))
theorem ok31 : covW 31 37 1 T31 = true := by decide +kernel

/-- **Row 303 at exact own height 31, at the W303 caller.** With `272 + 432 i = 2^31 n`, `n` odd,
the callback at `91 + 144 i` follows from `TriplingAgreementBelowWith W303 P (91 + 144 i)`. -/
theorem q303_height31_W303 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^31*n)
    (below : TriplingAgreementBelowWith W303 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h27 : n % 27 = 10 := by
    have e : (2^31*n) % 27 = 2 := by rw [← h]; clear h below; omega
    rw [Nat.mul_mod, show (2:ℕ)^31 % 27 = 11 by norm_num] at e
    clear h below; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 37 + 54*m := ⟨n / 54, by clear h below; omega⟩
  exact covW_sound hp 31 (by norm_num) T31 37 1 ok31 i n m h (by rw [hm]; ring) below

#print axioms q303_height31_W303

end CollatzConjecture.ThreeRow303LowW303H31
