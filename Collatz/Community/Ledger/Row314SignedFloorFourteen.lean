import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Exact62Wallet00
import Collatz.Community.Ledger.Row314Exact62Wallet01
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Exact62Wallet07
import Collatz.Community.Ledger.Row314Exact62Wallet09
import Collatz.Community.Ledger.Row314Exact62Wallet10
import Collatz.Community.Ledger.Row314Exact62Wallet11
import Collatz.Community.Ledger.Row314Exact62Wallet12
import Collatz.Community.Ledger.Row314Exact62Wallet15
import Collatz.Community.Ledger.Row314Exact62Wallet17

/-!
# Fourteen whole raw classes from fifteen signed Floor certificates

For each `r` in `selected` and every natural `k`, the original comparison `Q` at the buyer of
`s = r + 14348907 * k`, from shortcut invariance and the buyer's own original `Below` alone
(`selected_original`).

Each class holds an upper expansion and an upper contraction certificate with fee-one wallets.
The upper source head has crest `1` or `3` modulo 4 (`crest_cases`); the expansion pays crest
3 and the contraction crest 1. A certificate lives on its native class `r0 + m0 * j` and is
read at `j = (r - r0) / m0 + (14348907 / m0) * k`.

For each certificate `i`: `donor i`, its wallet `wallet i` from the landed
`Row314Exact62Coupons` theorem named beside it, the signed Floor check `checked i` at the native
clock and orientation, and the producer `cert i`.
-/
namespace CollatzConjecture.Row314SignedFloorFourteen
open Function
open Row314RegisteredCarryCharts (source buyer)
open Row314DirectAffineCoupons (Form val stock)
open Row314SignedCarryBuyer (Sign Crest)
open Row314SignedFloorBuyer (check original)
set_option autoImplicit false
set_option maxRecDepth 50000

/-- Every head has crest `1` or `3` modulo 4. -/
theorem crest_cases (X : ℕ) : Crest X 1 ∨ Crest X 3 := by
  obtain ⟨e, m, odd, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero X)
  have hm : m % 2 = 1 := Nat.odd_iff.mp odd
  have whole : Odd (3^e*m) := (Odd.pow (by decide)).mul odd
  have parity : 3^e*m % 2 = 1 := Nat.odd_iff.mp whole
  have split : 3^e*m % 4 = 1 ∨ 3^e*m % 4 = 3 := by omega
  rcases split with c | c
  · exact Or.inl ⟨e, m, h, hm, c⟩
  · exact Or.inr ⟨e, m, h, hm, c⟩

/-! ### The fifteen certificates -/

/-- Certificate 0: expansion on `12086536 mod 14348907`, crossed, clocks 24/83.
`floor49_52/TICKETS.jsonl.xz`, registry path `["floor","Direct","gate0"]`. -/
def donor0 : Form := (73318773042323663671775026, 87042659012253300578844672)

/-- From `Row314Exact62Coupons.wallet257` at `3793523804301377 + 4503599627370496 * j`. -/
theorem wallet0 (j : ℕ) : stock (val donor0 j) = val donor0 j := by
  have landed := Row314Exact62Coupons.wallet257 (3793523804301377+4503599627370496*j)
  have shape : val donor0 j =
      31129325362+19327352832*(3793523804301377+4503599627370496*j) := by
    show 73318773042323663671775026+87042659012253300578844672*j = _
    omega
  rw [shape]
  exact landed

theorem checked0 : check 12086536 14348907 donor0 83 true .plus = true := by
  decide +kernel

theorem cert0 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (12086536+14348907*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (12086536+14348907*j))) :
    ThreeLowPairRank.Q P (buyer (12086536+14348907*j)) :=
  original 12086536 14348907 donor0 83 true .plus wallet0 checked0 j side inv prior

/-- Certificate 1: contraction on `139368 mod 177147`, straight, clocks 24/80.
`floor49_52/TICKETS.jsonl.xz`, registry path `["floor","Interior","b124416_42162",0]`. -/
def donor1 : Form := (25679912768008503741010738, 32640997129594987717066752)

/-- From `Row314Exact62Coupons.wallet185` at `885788239814910 + 1125899906842624 * j`. -/
theorem wallet1 (j : ℕ) : stock (val donor1 j) = val donor1 j := by
  have landed := Row314Exact62Coupons.wallet185 (885788239814910+1125899906842624*j)
  have shape : val donor1 j =
      9824523058+28991029248*(885788239814910+1125899906842624*j) := by
    show 25679912768008503741010738+32640997129594987717066752*j = _
    omega
  rw [shape]
  exact landed

theorem checked1 : check 139368 177147 donor1 80 false .minus = true := by
  decide +kernel

theorem cert1 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (139368+177147*j)-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (139368+177147*j))) :
    ThreeLowPairRank.Q P (buyer (139368+177147*j)) :=
  original 139368 177147 donor1 80 false .minus wallet1 checked1 j side inv prior

/-- Certificate 2: contraction on `9708 mod 19683`, straight, clocks 24/77.
`floor49_52/TICKETS.jsonl.xz`, registry path `["floor","Interior","b41472_12772",0]`. -/
def donor2 : Form := (670815380639630444237362, 1360041547066457821544448)

/-- From `Row314Exact62Coupons.wallet8` at `555329339901300 + 1125899906842624 * j`. -/
theorem wallet2 (j : ℕ) : stock (val donor2 j) = val donor2 j := by
  have landed := Row314Exact62Coupons.wallet8 (555329339901300+1125899906842624*j)
  have shape : val donor2 j =
      372019762+1207959552*(555329339901300+1125899906842624*j) := by
    show 670815380639630444237362+1360041547066457821544448*j = _
    omega
  rw [shape]
  exact landed

theorem checked2 : check 9708 19683 donor2 77 false .minus = true := by
  decide +kernel

theorem cert2 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (9708+19683*j)-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (9708+19683*j))) :
    ThreeLowPairRank.Q P (buyer (9708+19683*j)) :=
  original 9708 19683 donor2 77 false .minus wallet2 checked2 j side inv prior

/-- Certificate 3: expansion on `2540888 mod 4782969`, crossed, clocks 24/83.
`floor53_54/TICKETS.jsonl.xz`, registry path `["floor","Called","of729_90","book729_90",0,"b81_28",0,150,256]`. -/
def donor3 : Form := (46240247809135208644950322, 87042659012253300578844672)

/-- From `Row314Exact62Coupons.wallet227` at `4784954071162393 + 9007199254740992 * j`. -/
theorem wallet3 (j : ℕ) : stock (val donor3 j) = val donor3 j := by
  have landed := Row314Exact62Coupons.wallet227 (4784954071162393+9007199254740992*j)
  have shape : val donor3 j =
      5704726834+9663676416*(4784954071162393+9007199254740992*j) := by
    show 46240247809135208644950322+87042659012253300578844672*j = _
    omega
  rw [shape]
  exact landed

theorem checked3 : check 2540888 4782969 donor3 83 true .plus = true := by
  decide +kernel

theorem cert3 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (2540888+4782969*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (2540888+4782969*j))) :
    ThreeLowPairRank.Q P (buyer (2540888+4782969*j)) :=
  original 2540888 4782969 donor3 83 true .plus wallet3 checked3 j side inv prior

/-- Certificate 4: contraction on `1081421 mod 1594323`, straight, clocks 24/93.
`floor53_54/TICKETS.jsonl.xz`, registry path `["floor","Called","of729_218","book729_218",17,"b81_28",0,22,256]`. -/
def donor4 : Form := (60457572401854542431168489266, 89131682828547379792736944128)

/-- From `Row314Exact62Coupons.wallet304` at `6109537975726657 + 9007199254740992 * j`. -/
theorem wallet4 (j : ℕ) : stock (val donor4 j) = val donor4 j := by
  have landed := Row314Exact62Coupons.wallet304 (6109537975726657+9007199254740992*j)
  have shape : val donor4 j =
      900625065778+9895604649984*(6109537975726657+9007199254740992*j) := by
    show 60457572401854542431168489266+89131682828547379792736944128*j = _
    omega
  rw [shape]
  exact landed

theorem checked4 : check 1081421 1594323 donor4 93 false .minus = true := by
  decide +kernel

theorem cert4 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (1081421+1594323*j)-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (1081421+1594323*j))) :
    ThreeLowPairRank.Q P (buyer (1081421+1594323*j)) :=
  original 1081421 1594323 donor4 93 false .minus wallet4 checked4 j side inv prior

/-- Certificate 5: contraction on `694 mod 729`, straight, clocks 24/74.
`floor47_48/returned/complete/L0-TICKETS.jsonl.xz`, registry path `["floor","Interior","b41472_12772",0]`. -/
def donor5 : Form := (161907515753222791533106, 170005193383307227693056)

/-- From `Row314Exact62Coupons.wallet8` at `134033888374122 + 140737488355328 * j`. -/
theorem wallet5 (j : ℕ) : stock (val donor5 j) = val donor5 j := by
  have landed := Row314Exact62Coupons.wallet8 (134033888374122+140737488355328*j)
  have shape : val donor5 j =
      372019762+1207959552*(134033888374122+140737488355328*j) := by
    show 161907515753222791533106+170005193383307227693056*j = _
    omega
  rw [shape]
  exact landed

theorem checked5 : check 694 729 donor5 74 false .minus = true := by
  decide +kernel

theorem cert5 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (694+729*j)-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (694+729*j))) :
    ThreeLowPairRank.Q P (buyer (694+729*j)) :=
  original 694 729 donor5 74 false .minus wallet5 checked5 j side inv prior

/-- Certificate 6: expansion on `1733691 mod 4782969`, crossed, clocks 24/87.
`floor55_56/pilot/N0-TICKETS.jsonl.xz`, registry path `["floor","Interior","b41472_17586",8]`. -/
def donor6 : Form := (504808117624673017272732466, 1392682544196052809261514752)

/-- From `Row314Exact62Coupons.wallet36` at `13059422105361216 + 36028797018963968 * j`. -/
theorem wallet6 (j : ℕ) : stock (val donor6 j) = val donor6 j := by
  have landed := Row314Exact62Coupons.wallet36 (13059422105361216+36028797018963968*j)
  have shape : val donor6 j =
      16391605042+38654705664*(13059422105361216+36028797018963968*j) := by
    show 504808117624673017272732466+1392682544196052809261514752*j = _
    omega
  rw [shape]
  exact landed

theorem checked6 : check 1733691 4782969 donor6 87 true .plus = true := by
  decide +kernel

theorem cert6 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (1733691+4782969*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (1733691+4782969*j))) :
    ThreeLowPairRank.Q P (buyer (1733691+4782969*j)) :=
  original 1733691 4782969 donor6 87 true .plus wallet6 checked6 j side inv prior

/-- Certificate 7: expansion on `1485933 mod 4782969`, straight, clocks 24/90.
`floor55_56/pilot/N0-TICKETS.jsonl.xz`, registry path `["floor","Called","of729_114","book729_114",0,"b81_69",0,6380,8192]`. -/
def donor7 : Form := (10384010445874463454754934578, 33424381060705267422276354048)

/-- From `Row314Exact62Coupons.wallet415` at `11193128869543782 + 36028797018963968 * j`. -/
theorem wallet7 (j : ℕ) : stock (val donor7 j) = val donor7 j := by
  have landed := Row314Exact62Coupons.wallet415 (11193128869543782+36028797018963968*j)
  have shape : val donor7 j =
      722641784626+927712935936*(11193128869543782+36028797018963968*j) := by
    show 10384010445874463454754934578+33424381060705267422276354048*j = _
    omega
  rw [shape]
  exact landed

theorem checked7 : check 1485933 4782969 donor7 90 false .plus = true := by
  decide +kernel

theorem cert7 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (1485933+4782969*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (1485933+4782969*j))) :
    ThreeLowPairRank.Q P (buyer (1485933+4782969*j)) :=
  original 1485933 4782969 donor7 90 false .plus wallet7 checked7 j side inv prior

/-- Certificate 8: expansion on `6329143 mod 14348907`, crossed, clocks 24/82.
`floor55_56/after_N1/N1-TICKETS.jsonl.xz`, registry path `["floor","Interior","b41472_33508",0]`. -/
def donor8 : Form := (19196774361973188861923890, 43521329506126650289422336)

/-- From `Row314Exact62Coupons.wallet98` at `15891901620538026 + 36028797018963968 * j`. -/
theorem wallet8 (j : ℕ) : stock (val donor8 j) = val donor8 j := by
  have landed := Row314Exact62Coupons.wallet98 (15891901620538026+36028797018963968*j)
  have shape : val donor8 j =
      975999538+1207959552*(15891901620538026+36028797018963968*j) := by
    show 19196774361973188861923890+43521329506126650289422336*j = _
    omega
  rw [shape]
  exact landed

theorem checked8 : check 6329143 14348907 donor8 82 true .plus = true := by
  decide +kernel

theorem cert8 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (6329143+14348907*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (6329143+14348907*j))) :
    ThreeLowPairRank.Q P (buyer (6329143+14348907*j)) :=
  original 6329143 14348907 donor8 82 true .plus wallet8 checked8 j side inv prior

/-- Certificate 9: expansion on `3080256 mod 4782969`, straight, clocks 24/90.
`floor55_56/after_N3/N3-TICKETS.jsonl.xz`, registry path `["floor","Called","of729_357","book729_357",0,"b81_69",0,3650,8192]`. -/
def donor9 : Form := (21525470799442885928847052594, 33424381060705267422276354048)

/-- From `Row314Exact62Coupons.wallet413` at `23202727875865105 + 36028797018963968 * j`. -/
theorem wallet9 (j : ℕ) : stock (val donor9 j) = val donor9 j := by
  have landed := Row314Exact62Coupons.wallet413 (23202727875865105+36028797018963968*j)
  have shape : val donor9 j =
      413404139314+927712935936*(23202727875865105+36028797018963968*j) := by
    show 21525470799442885928847052594+33424381060705267422276354048*j = _
    omega
  rw [shape]
  exact landed

theorem checked9 : check 3080256 4782969 donor9 90 false .plus = true := by
  decide +kernel

theorem cert9 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (3080256+4782969*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (3080256+4782969*j))) :
    ThreeLowPairRank.Q P (buyer (3080256+4782969*j)) :=
  original 3080256 4782969 donor9 90 false .plus wallet9 checked9 j side inv prior

/-- Certificate 10: contraction on `1174 mod 19683`, straight, clocks 24/82.
`floor55_56/after_N4/N4-TICKETS.jsonl.xz`, registry path `["floor","Interior","b41472_12772",0]`. -/
def donor10 : Form := (2596457165212124713882162, 43521329506126650289422336)

/-- From `Row314Exact62Coupons.wallet8` at `2149457041763700 + 36028797018963968 * j`. -/
theorem wallet10 (j : ℕ) : stock (val donor10 j) = val donor10 j := by
  have landed := Row314Exact62Coupons.wallet8 (2149457041763700+36028797018963968*j)
  have shape : val donor10 j =
      372019762+1207959552*(2149457041763700+36028797018963968*j) := by
    show 2596457165212124713882162+43521329506126650289422336*j = _
    omega
  rw [shape]
  exact landed

theorem checked10 : check 1174 19683 donor10 82 false .minus = true := by
  decide +kernel

theorem cert10 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (1174+19683*j)-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (1174+19683*j))) :
    ThreeLowPairRank.Q P (buyer (1174+19683*j)) :=
  original 1174 19683 donor10 82 false .minus wallet10 checked10 j side inv prior

/-- Certificate 11: contraction on `7323857 mod 14348907`, straight, clocks 24/92.
`floor55_56/after_N5/N5-TICKETS.jsonl.xz`, registry path `["floor","Called","of729_548","book729_548",0,"b243_126",0,73269,131072]`. -/
def donor11 : Form := (22746949430850305564797707058, 44565841414273689896368472064)

/-- From `Row314Exact62Coupons.wallet272` at `36779075535742361 + 72057594037927936 * j`. -/
theorem wallet11 (j : ℕ) : stock (val donor11 j) = val donor11 j := by
  have landed := Row314Exact62Coupons.wallet272 (36779075535742361+72057594037927936*j)
  have shape : val donor11 j =
      345734783794+618475290624*(36779075535742361+72057594037927936*j) := by
    show 22746949430850305564797707058+44565841414273689896368472064*j = _
    omega
  rw [shape]
  exact landed

theorem checked11 : check 7323857 14348907 donor11 92 false .minus = true := by
  decide +kernel

theorem cert11 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (7323857+14348907*j)-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (7323857+14348907*j))) :
    ThreeLowPairRank.Q P (buyer (7323857+14348907*j)) :=
  original 7323857 14348907 donor11 92 false .minus wallet11 checked11 j side inv prior

/-- Certificate 12: expansion on `10647359 mod 14348907`, crossed, clocks 24/91.
`floor55_56/after_N6/N6-TICKETS.jsonl.xz`, registry path `["floor","Called","of729_600","book729_600",0,"b243_157",2,2593,8192]`. -/
def donor12 : Form := (49603972447761568444829306674, 66848762121410534844552708096)

/-- From `Row314Exact62Coupons.wallet374` at `53469096448153430 + 72057594037927936 * j`. -/
theorem wallet12 (j : ℕ) : stock (val donor12 j) = val donor12 j := by
  have landed := Row314Exact62Coupons.wallet374 (53469096448153430+72057594037927936*j)
  have shape : val donor12 j =
      293740646194+927712935936*(53469096448153430+72057594037927936*j) := by
    show 49603972447761568444829306674+66848762121410534844552708096*j = _
    omega
  rw [shape]
  exact landed

theorem checked12 : check 10647359 14348907 donor12 91 true .plus = true := by
  decide +kernel

theorem cert12 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (10647359+14348907*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (10647359+14348907*j))) :
    ThreeLowPairRank.Q P (buyer (10647359+14348907*j)) :=
  original 10647359 14348907 donor12 91 true .plus wallet12 checked12 j side inv prior

/-- Certificate 13: expansion on `4674579 mod 4782969`, straight, clocks 24/90.
`floor55_56/after_N7/N7-TICKETS.jsonl.xz`, registry path `["floor","Called","of729_600","book729_600",0,"b81_69",0,919,8192]`. -/
def donor13 : Form := (32666931153011308402939170610, 33424381060705267422276354048)

/-- From `Row314Exact62Coupons.wallet414` at `35212326882186428 + 36028797018963968 * j`. -/
theorem wallet13 (j : ℕ) : stock (val donor13 j) = val donor13 j := by
  have landed := Row314Exact62Coupons.wallet414 (35212326882186428+36028797018963968*j)
  have shape : val donor13 j =
      104166494002+927712935936*(35212326882186428+36028797018963968*j) := by
    show 32666931153011308402939170610+33424381060705267422276354048*j = _
    omega
  rw [shape]
  exact landed

theorem checked13 : check 4674579 4782969 donor13 90 false .plus = true := by
  decide +kernel

theorem cert13 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (4674579+4782969*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (4674579+4782969*j))) :
    ThreeLowPairRank.Q P (buyer (4674579+4782969*j)) :=
  original 4674579 4782969 donor13 90 false .plus wallet13 checked13 j side inv prior

/-- Certificate 14: expansion on `5864390 mod 14348907`, crossed, clocks 24/91.
`floor55_56/after_N7/N7-TICKETS.jsonl.xz`, registry path `["floor","Called","of729_114","book729_114",0,"b243_157",2,8054,8192]`. -/
def donor14 : Form := (27321051740624723496645070642, 66848762121410534844552708096)

/-- From `Row314Exact62Coupons.wallet375` at `29449898435510784 + 72057594037927936 * j`. -/
theorem wallet14 (j : ℕ) : stock (val donor14 j) = val donor14 j := by
  have landed := Row314Exact62Coupons.wallet375 (29449898435510784+72057594037927936*j)
  have shape : val donor14 j =
      912215936818+927712935936*(29449898435510784+72057594037927936*j) := by
    show 27321051740624723496645070642+66848762121410534844552708096*j = _
    omega
  rw [shape]
  exact landed

theorem checked14 : check 5864390 14348907 donor14 91 true .plus = true := by
  decide +kernel

theorem cert14 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (5864390+14348907*j)-1)) 3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (5864390+14348907*j))) :
    ThreeLowPairRank.Q P (buyer (5864390+14348907*j)) :=
  original 5864390 14348907 donor14 91 true .plus wallet14 checked14 j side inv prior

/-! ### The fourteen classes -/

/-- `1485933`: expansion certificate 7, contraction certificate 2. -/
theorem buyer_1485933 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1485933+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (1485933+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (1485933+14348907*k)-1)) with c | c
  · have wide : 1485933+14348907*k = 9708+19683*(75+729*k) := by omega
    rw [wide] at c prior ⊢
    exact cert2 (75+729*k) c inv prior
  · have wide : 1485933+14348907*k = 1485933+4782969*(0+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert7 (0+3*k) c inv prior

/-- `1733691`: expansion certificate 6, contraction certificate 1. -/
theorem buyer_1733691 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1733691+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (1733691+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (1733691+14348907*k)-1)) with c | c
  · have wide : 1733691+14348907*k = 139368+177147*(9+81*k) := by omega
    rw [wide] at c prior ⊢
    exact cert1 (9+81*k) c inv prior
  · have wide : 1733691+14348907*k = 1733691+4782969*(0+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert6 (0+3*k) c inv prior

/-- `4674579`: expansion certificate 13, contraction certificate 2. -/
theorem buyer_4674579 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (4674579+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (4674579+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (4674579+14348907*k)-1)) with c | c
  · have wide : 4674579+14348907*k = 9708+19683*(237+729*k) := by omega
    rw [wide] at c prior ⊢
    exact cert2 (237+729*k) c inv prior
  · have wide : 4674579+14348907*k = 4674579+4782969*(0+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert13 (0+3*k) c inv prior

/-- `5864390`: expansion certificate 14, contraction certificate 4. -/
theorem buyer_5864390 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (5864390+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (5864390+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (5864390+14348907*k)-1)) with c | c
  · have wide : 5864390+14348907*k = 1081421+1594323*(3+9*k) := by omega
    rw [wide] at c prior ⊢
    exact cert4 (3+9*k) c inv prior
  · exact cert14 k c inv prior

/-- `6329143`: expansion certificate 8, contraction certificate 5. -/
theorem buyer_6329143 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (6329143+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (6329143+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (6329143+14348907*k)-1)) with c | c
  · have wide : 6329143+14348907*k = 694+729*(8681+19683*k) := by omega
    rw [wide] at c prior ⊢
    exact cert5 (8681+19683*k) c inv prior
  · exact cert8 k c inv prior

/-- `6516660`: expansion certificate 6, contraction certificate 1. -/
theorem buyer_6516660 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (6516660+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (6516660+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (6516660+14348907*k)-1)) with c | c
  · have wide : 6516660+14348907*k = 139368+177147*(36+81*k) := by omega
    rw [wide] at c prior ⊢
    exact cert1 (36+81*k) c inv prior
  · have wide : 6516660+14348907*k = 1733691+4782969*(1+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert6 (1+3*k) c inv prior

/-- `7323857`: expansion certificate 3, contraction certificate 11. -/
theorem buyer_7323857 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (7323857+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (7323857+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (7323857+14348907*k)-1)) with c | c
  · exact cert11 k c inv prior
  · have wide : 7323857+14348907*k = 2540888+4782969*(1+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert3 (1+3*k) c inv prior

/-- `9457548`: expansion certificate 13, contraction certificate 2. -/
theorem buyer_9457548 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (9457548+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (9457548+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (9457548+14348907*k)-1)) with c | c
  · have wide : 9457548+14348907*k = 9708+19683*(480+729*k) := by omega
    rw [wide] at c prior ⊢
    exact cert2 (480+729*k) c inv prior
  · have wide : 9457548+14348907*k = 4674579+4782969*(1+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert13 (1+3*k) c inv prior

/-- `10647359`: expansion certificate 12, contraction certificate 4. -/
theorem buyer_10647359 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (10647359+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (10647359+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (10647359+14348907*k)-1)) with c | c
  · have wide : 10647359+14348907*k = 1081421+1594323*(6+9*k) := by omega
    rw [wide] at c prior ⊢
    exact cert4 (6+9*k) c inv prior
  · exact cert12 k c inv prior

/-- `11051871`: expansion certificate 7, contraction certificate 2. -/
theorem buyer_11051871 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (11051871+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (11051871+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (11051871+14348907*k)-1)) with c | c
  · have wide : 11051871+14348907*k = 9708+19683*(561+729*k) := by omega
    rw [wide] at c prior ⊢
    exact cert2 (561+729*k) c inv prior
  · have wide : 11051871+14348907*k = 1485933+4782969*(2+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert7 (2+3*k) c inv prior

/-- `11299629`: expansion certificate 6, contraction certificate 1. -/
theorem buyer_11299629 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (11299629+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (11299629+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (11299629+14348907*k)-1)) with c | c
  · have wide : 11299629+14348907*k = 139368+177147*(63+81*k) := by omega
    rw [wide] at c prior ⊢
    exact cert1 (63+81*k) c inv prior
  · have wide : 11299629+14348907*k = 1733691+4782969*(2+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert6 (2+3*k) c inv prior

/-- `12086536`: expansion certificate 0, contraction certificate 10. -/
theorem buyer_12086536 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (12086536+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (12086536+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (12086536+14348907*k)-1)) with c | c
  · have wide : 12086536+14348907*k = 1174+19683*(614+729*k) := by omega
    rw [wide] at c prior ⊢
    exact cert10 (614+729*k) c inv prior
  · exact cert0 k c inv prior

/-- `12646194`: expansion certificate 9, contraction certificate 2. -/
theorem buyer_12646194 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (12646194+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (12646194+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (12646194+14348907*k)-1)) with c | c
  · have wide : 12646194+14348907*k = 9708+19683*(642+729*k) := by omega
    rw [wide] at c prior ⊢
    exact cert2 (642+729*k) c inv prior
  · have wide : 12646194+14348907*k = 3080256+4782969*(2+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert9 (2+3*k) c inv prior

/-- `14240517`: expansion certificate 13, contraction certificate 2. -/
theorem buyer_14240517 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (14240517+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (14240517+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (14240517+14348907*k)-1)) with c | c
  · have wide : 14240517+14348907*k = 9708+19683*(723+729*k) := by omega
    rw [wide] at c prior ⊢
    exact cert2 (723+729*k) c inv prior
  · have wide : 14240517+14348907*k = 4674579+4782969*(2+3*k) := by omega
    rw [wide] at c prior ⊢
    exact cert13 (2+3*k) c inv prior

/-! ### The selected list -/

/-- The fourteen raw residues modulo `14348907`. -/
def selected : List ℕ :=
  [1485933, 1733691, 4674579, 5864390, 6329143, 6516660, 7323857, 9457548, 10647359, 11051871, 11299629, 12086536, 12646194, 14240517]

theorem count : selected.length = 14 ∧ selected.Nodup ∧
    (selected.all fun r => decide (r < 14348907)) = true := by
  decide +kernel

/-- The original buyer of every lift of every selected class. -/
theorem selected_original (r : ℕ) (member : r ∈ selected) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (r+14348907*k)) := by
  simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact buyer_1485933 k inv prior
  · exact buyer_1733691 k inv prior
  · exact buyer_4674579 k inv prior
  · exact buyer_5864390 k inv prior
  · exact buyer_6329143 k inv prior
  · exact buyer_6516660 k inv prior
  · exact buyer_7323857 k inv prior
  · exact buyer_9457548 k inv prior
  · exact buyer_10647359 k inv prior
  · exact buyer_11051871 k inv prior
  · exact buyer_11299629 k inv prior
  · exact buyer_12086536 k inv prior
  · exact buyer_12646194 k inv prior
  · exact buyer_14240517 k inv prior

#print axioms crest_cases
#print axioms wallet0
#print axioms checked0
#print axioms cert0
#print axioms wallet1
#print axioms checked1
#print axioms cert1
#print axioms wallet2
#print axioms checked2
#print axioms cert2
#print axioms wallet3
#print axioms checked3
#print axioms cert3
#print axioms wallet4
#print axioms checked4
#print axioms cert4
#print axioms wallet5
#print axioms checked5
#print axioms cert5
#print axioms wallet6
#print axioms checked6
#print axioms cert6
#print axioms wallet7
#print axioms checked7
#print axioms cert7
#print axioms wallet8
#print axioms checked8
#print axioms cert8
#print axioms wallet9
#print axioms checked9
#print axioms cert9
#print axioms wallet10
#print axioms checked10
#print axioms cert10
#print axioms wallet11
#print axioms checked11
#print axioms cert11
#print axioms wallet12
#print axioms checked12
#print axioms cert12
#print axioms wallet13
#print axioms checked13
#print axioms cert13
#print axioms wallet14
#print axioms checked14
#print axioms cert14
#print axioms buyer_1485933
#print axioms buyer_1733691
#print axioms buyer_4674579
#print axioms buyer_5864390
#print axioms buyer_6329143
#print axioms buyer_6516660
#print axioms buyer_7323857
#print axioms buyer_9457548
#print axioms buyer_10647359
#print axioms buyer_11051871
#print axioms buyer_11299629
#print axioms buyer_12086536
#print axioms buyer_12646194
#print axioms buyer_14240517
#print axioms count
#print axioms selected_original
end CollatzConjecture.Row314SignedFloorFourteen
