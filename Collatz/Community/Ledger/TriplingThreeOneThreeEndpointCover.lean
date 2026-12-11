import Collatz.Community.Ledger.TriplingJoint224225Seven

/-! # (3;1,3) H22/H24 endpoint cover (Kolpakov n-ef25c89f1b; cells of n-3404521ba5)

Letters along each word: `T` is `shortcutStep`, `D` is `x ↦ 2x` (since `shortcutStep (2x) = x`),
`I` is `x ↦ (2x-1)/3` at `x % 3 = 2` with an odd result, `g` is `9c-1 ↦ c` and `G` is `c ↦ 9c-1`,
both through the original `Below` at `B` with `c % 9 = 1` and `rank c < rank B`.
Every point is affine in the cell parameter `t`; every parity, residue and `Free` test is constant
in `t` (gate coefficients are multiples of 576), and prices are linear. The endpoint is paid by
the 38-interval hypothesis. -/

namespace CollatzConjecture.TriplingThreeOneThreeEndpointCover
set_option maxHeartbeats 0
open TriplingJoint224225Seven

theorem free_mod (n : ℕ) : Free n ↔ Free (n % 576) := by
  have key : ∀ c ∈ marks, c.1 ∣ 576 := by decide
  constructor
  · intro h c hc
    rw [Nat.mod_mod_of_dvd _ (key c hc)]; exact h c hc
  · intro h c hc
    have := h c hc
    rwa [Nat.mod_mod_of_dvd _ (key c hc)] at this

theorem tE {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h : x % 2 = 0) (e : x / 2 = y) : P x ↔ P y := by
  rw [hp x]; unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr h), e]

theorem tO {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h : x % 2 = 1) (e : (3 * x + 1) / 2 = y) : P x ↔ P y := by
  rw [hp x]; unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h), e]

theorem dD {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (e : y = 2 * x) : P x ↔ P y :=
  (tE hp (x := y) (by omega) (by omega)).symm

theorem iI {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h : y % 2 = 1) (e : 3 * y + 1 = 2 * x) : P x ↔ P y :=
  (tO hp (x := y) h (by omega)).symm

theorem gg {P : ℕ → Prop} {B : ℕ} (below : TriplingAgreementBelowWith rank P B) {x c : ℕ}
    (hc : 0 < c) (h9 : c % 9 = 1) (hr : rank c < rank B) (e : 9 * c - 1 = x) : P x ↔ P c := by
  have h := below c hc h9 hr
  rw [e] at h; exact h.symm

theorem gG {P : ℕ → Prop} {B : ℕ} (below : TriplingAgreementBelowWith rank P B) {c x : ℕ}
    (hc : 0 < c) (h9 : c % 9 = 1) (hr : rank c < rank B) (e : 9 * c - 1 = x) : P c ↔ P x := by
  have h := below c hc h9 hr
  rw [e] at h; exact h

theorem rank_free {n : ℕ} (h : Free n) : rank n = n := by
  show TriplingChargedClassRank.rank marks n = n
  unfold TriplingChargedClassRank.rank; rw [if_pos h]

theorem rank_charged {n : ℕ} (h : ¬Free n) : rank n = 152 * n := by
  show TriplingChargedClassRank.rank marks n = 152 * n
  unfold TriplingChargedClassRank.rank; rw [if_neg h]

/-- Cell `q = 263 + 486 t` (H24), word `TDDIDIIDDIIDDDIIDIgTTTTT`. -/
theorem cell_h24_263 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (4831838208*t+2614760182) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (4831838208*t+2614760182)) :
    P (344373768*t+186358647) ↔ P 1 := by
  refine (tO hp (y := (516560652*t+279537971)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (1033121304*t+559075942)) (by omega)).trans ?_
  refine (dD hp (y := (2066242608*t+1118151884)) (by omega)).trans ?_
  refine (iI hp (y := (1377495072*t+745434589)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2754990144*t+1490869178)) (by omega)).trans ?_
  refine (iI hp (y := (1836660096*t+993912785)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (1224440064*t+662608523)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2448880128*t+1325217046)) (by omega)).trans ?_
  refine (dD hp (y := (4897760256*t+2650434092)) (by omega)).trans ?_
  refine (iI hp (y := (3265173504*t+1766956061)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (2176782336*t+1177970707)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (4353564672*t+2355941414)) (by omega)).trans ?_
  refine (dD hp (y := (8707129344*t+4711882828)) (by omega)).trans ?_
  refine (dD hp (y := (17414258688*t+9423765656)) (by omega)).trans ?_
  refine (iI hp (y := (11609505792*t+6282510437)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (7739670528*t+4188340291)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (15479341056*t+8376680582)) (by omega)).trans ?_
  refine (iI hp (y := (10319560704*t+5584453721)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (1146617856*t+620494858)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (1146617856*t+620494858) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (4831838208*t+2614760182) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (573308928*t+310247429)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (859963392*t+465371144)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (429981696*t+232685572)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (214990848*t+116342786)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (107495424*t+58171393)) (by omega) (by omega)).trans ?_
  exact interval (107495424*t+58171393) (by omega) (by omega)

/-- Cell `q = 2267 + 3888 t` (H22), word `TDGTTTIDIIDDDIIDIgTTTTTTT`. -/
theorem cell_h22_2267 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (9663676416*t+5634659062) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (9663676416*t+5634659062)) :
    P (918330048*t+535456335) ↔ P 1 := by
  refine (tO hp (y := (1377495072*t+803184503)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2754990144*t+1606369006)) (by omega)).trans ?_
  refine (gG below (x := (24794911296*t+14457321053)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2754990144*t+1606369006) % 576 = 46 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+5634659062) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tO hp (y := (37192366944*t+21685981580)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (18596183472*t+10842990790)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (9298091736*t+5421495395)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (6198727824*t+3614330263)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (12397455648*t+7228660526)) (by omega)).trans ?_
  refine (iI hp (y := (8264970432*t+4819107017)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (5509980288*t+3212738011)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (11019960576*t+6425476022)) (by omega)).trans ?_
  refine (dD hp (y := (22039921152*t+12850952044)) (by omega)).trans ?_
  refine (dD hp (y := (44079842304*t+25701904088)) (by omega)).trans ?_
  refine (iI hp (y := (29386561536*t+17134602725)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (19591041024*t+11423068483)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (39182082048*t+22846136966)) (by omega)).trans ?_
  refine (iI hp (y := (26121388032*t+15230757977)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (2902376448*t+1692306442)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2902376448*t+1692306442) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+5634659062) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (1451188224*t+846153221)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (2176782336*t+1269229832)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1088391168*t+634614916)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (544195584*t+317307458)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (272097792*t+158653729)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (408146688*t+237980594)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (204073344*t+118990297)) (by omega) (by omega)).trans ?_
  exact interval (204073344*t+118990297) (by omega) (by omega)

/-- Cell `q = 1295 + 3888 t` (H22), word `TDGTTTIDIIDDDIIDIgTTTTTTT`. -/
theorem cell_h22_1295 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (9663676416*t+3218739958) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (9663676416*t+3218739958)) :
    P (918330048*t+305873823) ↔ P 1 := by
  refine (tO hp (y := (1377495072*t+458810735)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2754990144*t+917621470)) (by omega)).trans ?_
  refine (gG below (x := (24794911296*t+8258593229)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2754990144*t+917621470) % 576 = 478 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+3218739958) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tO hp (y := (37192366944*t+12387889844)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (18596183472*t+6193944922)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (9298091736*t+3096972461)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (6198727824*t+2064648307)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (12397455648*t+4129296614)) (by omega)).trans ?_
  refine (iI hp (y := (8264970432*t+2752864409)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (5509980288*t+1835242939)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (11019960576*t+3670485878)) (by omega)).trans ?_
  refine (dD hp (y := (22039921152*t+7340971756)) (by omega)).trans ?_
  refine (dD hp (y := (44079842304*t+14681943512)) (by omega)).trans ?_
  refine (iI hp (y := (29386561536*t+9787962341)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (19591041024*t+6525308227)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (39182082048*t+13050616454)) (by omega)).trans ?_
  refine (iI hp (y := (26121388032*t+8700410969)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (2902376448*t+966712330)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2902376448*t+966712330) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+3218739958) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (1451188224*t+483356165)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (2176782336*t+725034248)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1088391168*t+362517124)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (544195584*t+181258562)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (272097792*t+90629281)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (408146688*t+135943922)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (204073344*t+67971961)) (by omega) (by omega)).trans ?_
  exact interval (204073344*t+67971961) (by omega) (by omega)

/-- Cell `q = 3239 + 3888 t` (H22), word `TDGTTTIDIIDDDIIDIgTTTTTTT`. -/
theorem cell_h22_3239 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (9663676416*t+8050578166) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (9663676416*t+8050578166)) :
    P (918330048*t+765038847) ↔ P 1 := by
  refine (tO hp (y := (1377495072*t+1147558271)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2754990144*t+2295116542)) (by omega)).trans ?_
  refine (gG below (x := (24794911296*t+20656048877)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2754990144*t+2295116542) % 576 = 190 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+8050578166) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tO hp (y := (37192366944*t+30984073316)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (18596183472*t+15492036658)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (9298091736*t+7746018329)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (6198727824*t+5164012219)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (12397455648*t+10328024438)) (by omega)).trans ?_
  refine (iI hp (y := (8264970432*t+6885349625)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (5509980288*t+4590233083)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (11019960576*t+9180466166)) (by omega)).trans ?_
  refine (dD hp (y := (22039921152*t+18360932332)) (by omega)).trans ?_
  refine (dD hp (y := (44079842304*t+36721864664)) (by omega)).trans ?_
  refine (iI hp (y := (29386561536*t+24481243109)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (19591041024*t+16320828739)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (39182082048*t+32641657478)) (by omega)).trans ?_
  refine (iI hp (y := (26121388032*t+21761104985)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (2902376448*t+2417900554)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2902376448*t+2417900554) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+8050578166) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (1451188224*t+1208950277)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (2176782336*t+1813425416)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1088391168*t+906712708)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (544195584*t+453356354)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (272097792*t+226678177)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (408146688*t+340017266)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (204073344*t+170008633)) (by omega) (by omega)).trans ?_
  exact interval (204073344*t+170008633) (by omega) (by omega)

/-- Cell `q = 323 + 3888 t` (H22), word `TDGTTTIDIIDDDIIDIgTTTTTTT`. -/
theorem cell_h22_323 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (9663676416*t+802820854) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (9663676416*t+802820854)) :
    P (918330048*t+76291311) ↔ P 1 := by
  refine (tO hp (y := (1377495072*t+114436967)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2754990144*t+228873934)) (by omega)).trans ?_
  refine (gG below (x := (24794911296*t+2059865405)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2754990144*t+228873934) % 576 = 334 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+802820854) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tO hp (y := (37192366944*t+3089798108)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (18596183472*t+1544899054)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (9298091736*t+772449527)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (6198727824*t+514966351)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (12397455648*t+1029932702)) (by omega)).trans ?_
  refine (iI hp (y := (8264970432*t+686621801)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (5509980288*t+457747867)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (11019960576*t+915495734)) (by omega)).trans ?_
  refine (dD hp (y := (22039921152*t+1830991468)) (by omega)).trans ?_
  refine (dD hp (y := (44079842304*t+3661982936)) (by omega)).trans ?_
  refine (iI hp (y := (29386561536*t+2441321957)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (19591041024*t+1627547971)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (39182082048*t+3255095942)) (by omega)).trans ?_
  refine (iI hp (y := (26121388032*t+2170063961)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (2902376448*t+241118218)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (2902376448*t+241118218) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (9663676416*t+802820854) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (1451188224*t+120559109)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (2176782336*t+180838664)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1088391168*t+90419332)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (544195584*t+45209666)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (272097792*t+22604833)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (408146688*t+33907250)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (204073344*t+16953625)) (by omega) (by omega)).trans ?_
  exact interval (204073344*t+16953625) (by omega) (by omega)

/-- Cell `q = 809 + 1944 t` (H22), word `TTTTTDDIIIDDIIDDDIIDIgTTTTT`. -/
theorem cell_h22_809 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (4831838208*t+2010780406) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (4831838208*t+2010780406)) :
    P (459165024*t+191082567) ↔ P 1 := by
  refine (tO hp (y := (688747536*t+286623851)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1033121304*t+429935777)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1549681956*t+644903666)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (774840978*t+322451833)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1162261467*t+483677750)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2324522934*t+967355500)) (by omega)).trans ?_
  refine (dD hp (y := (4649045868*t+1934711000)) (by omega)).trans ?_
  refine (iI hp (y := (3099363912*t+1289807333)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (2066242608*t+859871555)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (1377495072*t+573247703)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2754990144*t+1146495406)) (by omega)).trans ?_
  refine (dD hp (y := (5509980288*t+2292990812)) (by omega)).trans ?_
  refine (iI hp (y := (3673320192*t+1528660541)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (2448880128*t+1019107027)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (4897760256*t+2038214054)) (by omega)).trans ?_
  refine (dD hp (y := (9795520512*t+4076428108)) (by omega)).trans ?_
  refine (dD hp (y := (19591041024*t+8152856216)) (by omega)).trans ?_
  refine (iI hp (y := (13060694016*t+5435237477)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (8707129344*t+3623491651)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (17414258688*t+7246983302)) (by omega)).trans ?_
  refine (iI hp (y := (11609505792*t+4831322201)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (1289945088*t+536813578)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (1289945088*t+536813578) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (4831838208*t+2010780406) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (644972544*t+268406789)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (967458816*t+402610184)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (483729408*t+201305092)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (241864704*t+100652546)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (120932352*t+50326273)) (by omega) (by omega)).trans ?_
  exact interval (120932352*t+50326273) (by omega) (by omega)

/-- Cell `q = 1781 + 7776 t` (H22), word `TTTTTIDIIGTTDDIIDDIIDDDIIDIgTTTTTTTTTTT`. -/
theorem cell_h22_1781 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (19327352832*t+4426699510) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (19327352832*t+4426699510)) :
    P (1836660096*t+420665079) ↔ P 1 := by
  refine (tO hp (y := (2754990144*t+630997619)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (4132485216*t+946496429)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (6198727824*t+1419744644)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (3099363912*t+709872322)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1549681956*t+354936161)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (1033121304*t+236624107)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2066242608*t+473248214)) (by omega)).trans ?_
  refine (iI hp (y := (1377495072*t+315498809)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (918330048*t+210332539)) (by omega) (by omega)).trans ?_
  refine (gG below (x := (8264970432*t+1892992850)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (918330048*t+210332539) % 576 = 379 by omega]; decide), rank_free (by rw [free_mod, show (19327352832*t+4426699510) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (4132485216*t+946496425)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (6198727824*t+1419744638)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (12397455648*t+2839489276)) (by omega)).trans ?_
  refine (dD hp (y := (24794911296*t+5678978552)) (by omega)).trans ?_
  refine (iI hp (y := (16529940864*t+3785985701)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (11019960576*t+2523990467)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (22039921152*t+5047980934)) (by omega)).trans ?_
  refine (dD hp (y := (44079842304*t+10095961868)) (by omega)).trans ?_
  refine (iI hp (y := (29386561536*t+6730641245)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (19591041024*t+4487094163)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (39182082048*t+8974188326)) (by omega)).trans ?_
  refine (dD hp (y := (78364164096*t+17948376652)) (by omega)).trans ?_
  refine (dD hp (y := (156728328192*t+35896753304)) (by omega)).trans ?_
  refine (iI hp (y := (104485552128*t+23931168869)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (69657034752*t+15954112579)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (139314069504*t+31908225158)) (by omega)).trans ?_
  refine (iI hp (y := (92876046336*t+21272150105)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (10319560704*t+2363572234)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (10319560704*t+2363572234) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (19327352832*t+4426699510) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (5159780352*t+1181786117)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (7739670528*t+1772679176)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (3869835264*t+886339588)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1934917632*t+443169794)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (967458816*t+221584897)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1451188224*t+332377346)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (725594112*t+166188673)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1088391168*t+249283010)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (544195584*t+124641505)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (816293376*t+186962258)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (408146688*t+93481129)) (by omega) (by omega)).trans ?_
  exact interval (408146688*t+93481129) (by omega) (by omega)

/-- Cell `q = 5669 + 7776 t` (H22), word `TTTTTIDIIGTTDDIIDDIIDDDIIDIgTTTTTTTTTTT`. -/
theorem cell_h22_5669 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (19327352832*t+14090375926) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (19327352832*t+14090375926)) :
    P (1836660096*t+1338995127) ↔ P 1 := by
  refine (tO hp (y := (2754990144*t+2008492691)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (4132485216*t+3012739037)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (6198727824*t+4519108556)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (3099363912*t+2259554278)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1549681956*t+1129777139)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (1033121304*t+753184759)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2066242608*t+1506369518)) (by omega)).trans ?_
  refine (iI hp (y := (1377495072*t+1004246345)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (918330048*t+669497563)) (by omega) (by omega)).trans ?_
  refine (gG below (x := (8264970432*t+6025478066)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (918330048*t+669497563) % 576 = 91 by omega]; decide), rank_free (by rw [free_mod, show (19327352832*t+14090375926) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (4132485216*t+3012739033)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (6198727824*t+4519108550)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (12397455648*t+9038217100)) (by omega)).trans ?_
  refine (dD hp (y := (24794911296*t+18076434200)) (by omega)).trans ?_
  refine (iI hp (y := (16529940864*t+12050956133)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (11019960576*t+8033970755)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (22039921152*t+16067941510)) (by omega)).trans ?_
  refine (dD hp (y := (44079842304*t+32135883020)) (by omega)).trans ?_
  refine (iI hp (y := (29386561536*t+21423922013)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (19591041024*t+14282614675)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (39182082048*t+28565229350)) (by omega)).trans ?_
  refine (dD hp (y := (78364164096*t+57130458700)) (by omega)).trans ?_
  refine (dD hp (y := (156728328192*t+114260917400)) (by omega)).trans ?_
  refine (iI hp (y := (104485552128*t+76173944933)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (69657034752*t+50782629955)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (139314069504*t+101565259910)) (by omega)).trans ?_
  refine (iI hp (y := (92876046336*t+67710173273)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (10319560704*t+7523352586)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (10319560704*t+7523352586) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (19327352832*t+14090375926) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (5159780352*t+3761676293)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (7739670528*t+5642514440)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (3869835264*t+2821257220)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1934917632*t+1410628610)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (967458816*t+705314305)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1451188224*t+1057971458)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (725594112*t+528985729)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1088391168*t+793478594)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (544195584*t+396739297)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (816293376*t+595108946)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (408146688*t+297554473)) (by omega) (by omega)).trans ?_
  exact interval (408146688*t+297554473) (by omega) (by omega)

/-- Cell `q = 3725 + 7776 t` (H22), word `TTTTTTTDDIDDIDDDIIDIgTTTTT`. -/
theorem cell_h22_3725 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (19327352832*t+9258537718) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (19327352832*t+9258537718)) :
    P (1836660096*t+879830103) ↔ P 1 := by
  refine (tO hp (y := (2754990144*t+1319745155)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (4132485216*t+1979617733)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (6198727824*t+2969426600)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (3099363912*t+1484713300)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1549681956*t+742356650)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (774840978*t+371178325)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (1162261467*t+556767488)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (2324522934*t+1113534976)) (by omega)).trans ?_
  refine (dD hp (y := (4649045868*t+2227069952)) (by omega)).trans ?_
  refine (iI hp (y := (3099363912*t+1484713301)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (6198727824*t+2969426602)) (by omega)).trans ?_
  refine (dD hp (y := (12397455648*t+5938853204)) (by omega)).trans ?_
  refine (iI hp (y := (8264970432*t+3959235469)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (16529940864*t+7918470938)) (by omega)).trans ?_
  refine (dD hp (y := (33059881728*t+15836941876)) (by omega)).trans ?_
  refine (dD hp (y := (66119763456*t+31673883752)) (by omega)).trans ?_
  refine (iI hp (y := (44079842304*t+21115922501)) (by omega) (by omega)).trans ?_
  refine (iI hp (y := (29386561536*t+14077281667)) (by omega) (by omega)).trans ?_
  refine (dD hp (y := (58773123072*t+28154563334)) (by omega)).trans ?_
  refine (iI hp (y := (39182082048*t+18769708889)) (by omega) (by omega)).trans ?_
  refine (gg below (c := (4353564672*t+2085523210)) (by omega) (by omega)
    (by rw [rank_free (by rw [free_mod, show (4353564672*t+2085523210) % 576 = 10 by omega]; decide), rank_free (by rw [free_mod, show (19327352832*t+9258537718) % 576 = 118 by omega]; decide)]; omega) (by omega)).trans ?_
  refine (tE hp (y := (2176782336*t+1042761605)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (3265173504*t+1564142408)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1632586752*t+782071204)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (816293376*t+391035602)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (408146688*t+195517801)) (by omega) (by omega)).trans ?_
  exact interval (408146688*t+195517801) (by omega) (by omega)

/-- Cell `q = 7613 + 7776 t` (H22), word `TTTTTTT`. -/
theorem cell_h22_7613 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (interval : ∀ x, 0 < x → 38 * x < (19327352832*t+18922214134) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (19327352832*t+18922214134)) :
    P (1836660096*t+1798160151) ↔ P 1 := by
  refine (tO hp (y := (2754990144*t+2697240227)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (4132485216*t+4045860341)) (by omega) (by omega)).trans ?_
  refine (tO hp (y := (6198727824*t+6068790512)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (3099363912*t+3034395256)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (1549681956*t+1517197628)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (774840978*t+758598814)) (by omega) (by omega)).trans ?_
  refine (tE hp (y := (387420489*t+379299407)) (by omega) (by omega)).trans ?_
  exact interval (387420489*t+379299407) (by omega) (by omega)


/-- (H24) For `q % 486 = 263`, with `v = 2^24 q - 1`, `u = (1+8v)/27`, `B = 2u`,
`C = 1 + 3^11 q` and `R = 4C - 1`: `P R ↔ P 1`. -/
theorem h24 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) (hq : q % 486 = 263)
    (interval : ∀ x, 0 < x → 38 * x < 2 * ((1 + 8 * (2 ^ 24 * q - 1)) / 27) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (2 * ((1 + 8 * (2 ^ 24 * q - 1)) / 27))) :
    P (4 * (1 + 3 ^ 11 * q) - 1) ↔ P 1 := by
  have hc : q % 486 = 263 := by omega
  rcases hc with h
  · obtain ⟨t, rfl⟩ : ∃ t, q = 263 + 486 * t := ⟨q / 486, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 24 * (263 + 486 * t) - 1)) / 27) = 4831838208 * t + 2614760182 := by
      rw [show (2:ℕ) ^ 24 = 16777216 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 11 * (263 + 486 * t)) - 1 = 344373768 * t + 186358647 := by
      rw [show (3:ℕ) ^ 11 = 177147 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h24_263 hp t interval below

/-- (H22) For `q % 486 = 323`, with `v = 2^22 q - 1`, `B = 2((1+8v)/27)`, `C = 1 + 3^10 q`,
`R = 4C - 1`: `P R ↔ P 1`. No hypothesis on `C` is needed: the nine cells cover the class. -/
theorem h22 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) (hq : q % 486 = 323)
    (interval : ∀ x, 0 < x → 38 * x < 2 * ((1 + 8 * (2 ^ 22 * q - 1)) / 27) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (2 * ((1 + 8 * (2 ^ 22 * q - 1)) / 27))) :
    P (4 * (1 + 3 ^ 10 * q) - 1) ↔ P 1 := by
  have hc : q % 3888 = 2267 ∨ q % 3888 = 1295 ∨ q % 3888 = 3239 ∨ q % 3888 = 323 ∨ q % 1944 = 809 ∨ q % 7776 = 1781 ∨ q % 7776 = 5669 ∨ q % 7776 = 3725 ∨ q % 7776 = 7613 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, q = 2267 + 3888 * t := ⟨q / 3888, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (2267 + 3888 * t) - 1)) / 27) = 9663676416 * t + 5634659062 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (2267 + 3888 * t)) - 1 = 918330048 * t + 535456335 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_2267 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 1295 + 3888 * t := ⟨q / 3888, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (1295 + 3888 * t) - 1)) / 27) = 9663676416 * t + 3218739958 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (1295 + 3888 * t)) - 1 = 918330048 * t + 305873823 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_1295 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 3239 + 3888 * t := ⟨q / 3888, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (3239 + 3888 * t) - 1)) / 27) = 9663676416 * t + 8050578166 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (3239 + 3888 * t)) - 1 = 918330048 * t + 765038847 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_3239 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 323 + 3888 * t := ⟨q / 3888, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (323 + 3888 * t) - 1)) / 27) = 9663676416 * t + 802820854 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (323 + 3888 * t)) - 1 = 918330048 * t + 76291311 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_323 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 809 + 1944 * t := ⟨q / 1944, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (809 + 1944 * t) - 1)) / 27) = 4831838208 * t + 2010780406 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (809 + 1944 * t)) - 1 = 459165024 * t + 191082567 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_809 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 1781 + 7776 * t := ⟨q / 7776, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (1781 + 7776 * t) - 1)) / 27) = 19327352832 * t + 4426699510 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (1781 + 7776 * t)) - 1 = 1836660096 * t + 420665079 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_1781 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 5669 + 7776 * t := ⟨q / 7776, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (5669 + 7776 * t) - 1)) / 27) = 19327352832 * t + 14090375926 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (5669 + 7776 * t)) - 1 = 1836660096 * t + 1338995127 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_5669 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 3725 + 7776 * t := ⟨q / 7776, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (3725 + 7776 * t) - 1)) / 27) = 19327352832 * t + 9258537718 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (3725 + 7776 * t)) - 1 = 1836660096 * t + 879830103 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_3725 hp t interval below
  · obtain ⟨t, rfl⟩ : ∃ t, q = 7613 + 7776 * t := ⟨q / 7776, by omega⟩
    have eB : 2 * ((1 + 8 * (2 ^ 22 * (7613 + 7776 * t) - 1)) / 27) = 19327352832 * t + 18922214134 := by
      rw [show (2:ℕ) ^ 22 = 4194304 by norm_num]; omega
    have eR : 4 * (1 + 3 ^ 10 * (7613 + 7776 * t)) - 1 = 1836660096 * t + 1798160151 := by
      rw [show (3:ℕ) ^ 10 = 59049 by norm_num]; omega
    rw [eB] at interval below
    rw [eR]
    exact cell_h22_7613 hp t interval below

/-- The requested packaging: `q % 486 = 323 → ¬ Free C → P R ↔ P 1` (the `Free` hypothesis is unused). -/
theorem h22_packaged {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) (hq : q % 486 = 323)
    (interval : ∀ x, 0 < x → 38 * x < 2 * ((1 + 8 * (2 ^ 22 * q - 1)) / 27) → (P x ↔ P 1))
    (below : TriplingAgreementBelowWith rank P (2 * ((1 + 8 * (2 ^ 22 * q - 1)) / 27)))
    (_hC : ¬ Free (1 + 3 ^ 10 * q)) :
    P (4 * (1 + 3 ^ 10 * q) - 1) ↔ P 1 :=
  h22 hp q hq interval below

/-- Correction to the task: on the cell `q = 323 + 3888 t`, `C` is not always free;
at `q = 323`, `C = 19072828 ≡ 28 (mod 288)`. -/
theorem not_free_C_323 : ¬ Free (1 + 3 ^ 10 * 323) := by
  rw [free_mod]; decide

#print axioms h24
#print axioms h22
#print axioms h22_packaged
#print axioms not_free_C_323

end CollatzConjecture.TriplingThreeOneThreeEndpointCover
