import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet, height 45, by a cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `45` as
`X_45(n) ↔ X_49(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 27 dyadic classes `n = r mod 2^t` below, which partition them
exactly (the top theorem proves the partition in Lean from `n % 2 = 1`).
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^45 r`
(or `9c ≤ 1 + 2^49 r`) and the slope, both numerals here. One parent is one application of
`link`, which folds the purchase and both arms into a single lemma. Certificates and the exact
replay are wmid's class files; this file was re-verified in exact integers before Lean (every
arm normal form, the label join by direct `T` iteration, every price and rank, for 84 cofactors
per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A45
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000

/-! ## The forced words, checked by `decide`: `297` runs on the class centres -/

theorem d1 : shortcutStep^[41] 155855773237780 = 3050936351 ∧ oddc 41 155855773237780 = 16 := by decide
theorem d2 : shortcutStep^[41] 1402701959140019 = 2224132599797 ∧ oddc 41 1402701959140019 = 20 := by decide
theorem d3 : shortcutStep^[34] 1217623226635 = 3050936351 ∧ oddc 34 1217623226635 = 16 := by decide
theorem d4 : shortcutStep^[34] 10958609039714 = 9152809040 ∧ oddc 34 10958609039714 = 15 := by decide
theorem d5 : shortcutStep^[32] 33822867403 = 247125844421 ∧ oddc 32 33822867403 = 22 := by decide
theorem d6 : shortcutStep^[32] 304405806626 = 9152809040 ∧ oddc 32 304405806626 = 17 := by decide
theorem d7 : shortcutStep^[32] 221911833378907 = 4864177995738133 ∧ oddc 32 221911833378907 = 23 := by decide
theorem d8 : shortcutStep^[32] 1997206500410162 = 247125844421 ∧ oddc 32 1997206500410162 = 12 := by decide
theorem d9 : shortcutStep^[43] 207807697649746 = 4864177995738133 ∧ oddc 43 207807697649746 = 30 := by decide
theorem d10 : shortcutStep^[43] 1870269278847713 = 180154740582892 ∧ oddc 43 1870269278847713 = 25 := by decide
theorem d11 : shortcutStep^[24] 210642873090130 = 180154740582892 ∧ oddc 24 210642873090130 = 15 := by decide
theorem d12 : shortcutStep^[24] 1895785857811169 = 540464221748666 ∧ oddc 24 1895785857811169 = 14 := by decide
theorem d13 : shortcutStep^[21] 236973232226395 = 540464221748666 ∧ oddc 21 236973232226395 = 14 := by decide
theorem d14 : shortcutStep^[21] 2132759090037554 = 20017193398100 ∧ oddc 21 2132759090037554 = 9 := by decide
theorem d15 : shortcutStep^[3] 659002251791 = 2224132599797 ∧ oddc 3 659002251791 = 3 := by decide
theorem d16 : shortcutStep^[3] 5931020266103 = 20017193398100 ∧ oddc 3 5931020266103 = 3 := by decide
theorem d17 : shortcutStep^[5] 313810596091 = 794333071358 ∧ oddc 5 313810596091 = 4 := by decide
theorem d18 : shortcutStep^[5] 2824295364818 = 2382999214067 ∧ oddc 5 2824295364818 = 3 := by decide
theorem d19 : shortcutStep^[38] 187861869527707 = 2382999214067 ∧ oddc 38 187861869527707 = 20 := by decide
theorem d20 : shortcutStep^[38] 1690756825749362 = 264777690455 ∧ oddc 38 1690756825749362 = 16 := by decide
theorem d21 : shortcutStep^[30] 178322008965364 = 264777690455 ∧ oddc 30 178322008965364 = 13 := by decide
theorem d22 : shortcutStep^[30] 1604898080688275 = 64340978779669 ∧ oddc 30 1604898080688275 = 16 := by decide
theorem d23 : shortcutStep^[30] 59440669655122 = 64340978779673 ∧ oddc 30 59440669655122 = 19 := by decide
theorem d24 : shortcutStep^[30] 534966026896097 = 64340978779669 ∧ oddc 30 534966026896097 = 17 := by decide
theorem d25 : shortcutStep^[21] 253899891671410 = 794333071354 ∧ oddc 21 253899891671410 = 8 := by decide
theorem d26 : shortcutStep^[21] 2285099025042689 = 64340978779673 ∧ oddc 21 2285099025042689 = 10 := by decide
theorem d27 : shortcutStep^[33] 158508452413531 = 579068809016542 ∧ oddc 33 158508452413531 = 22 := by decide
theorem d28 : shortcutStep^[33] 1426576071721778 = 794333071354 ∧ oddc 33 1426576071721778 = 14 := by decide
theorem d29 : shortcutStep^[44] 148434069749842 = 579068809016542 ∧ oddc 44 148434069749842 = 29 := by decide
theorem d30 : shortcutStep^[44] 1335906627748577 = 1737206427049604 ∧ oddc 44 1335906627748577 = 28 := by decide
theorem d31 : shortcutStep^[25] 150459195064402 = 1737206427049604 ∧ oddc 25 150459195064402 = 18 := by decide
theorem d32 : shortcutStep^[25] 1354132755579617 = 579068809016519 ∧ oddc 25 1354132755579617 = 15 := by decide
theorem d33 : shortcutStep^[22] 169266594447451 = 579068809016519 ∧ oddc 22 169266594447451 = 15 := by decide
theorem d34 : shortcutStep^[22] 1523399350027058 = 2382999214060 ∧ oddc 22 1523399350027058 = 8 := by decide
theorem d35 : shortcutStep^[4] 470715894137 = 794333071358 ∧ oddc 4 470715894137 = 3 := by decide
theorem d36 : shortcutStep^[4] 4236443047217 = 2382999214060 ∧ oddc 4 4236443047217 = 2 := by decide
theorem d37 : shortcutStep^[30] 53496602689780 = 26477769046 ∧ oddc 30 53496602689780 = 12 := by decide
theorem d38 : shortcutStep^[30] 481469424208019 = 19302293633966 ∧ oddc 30 481469424208019 = 16 := by decide
theorem d39 : shortcutStep^[30] 17832200896594 = 57906880901903 ∧ oddc 30 17832200896594 = 20 := by decide
theorem d40 : shortcutStep^[30] 160489808069345 = 19302293633966 ∧ oddc 30 160489808069345 = 17 := by decide
theorem d41 : shortcutStep^[19] 19042491875419 = 57906880901903 ∧ oddc 19 19042491875419 = 13 := by decide
theorem d42 : shortcutStep^[19] 171382426878770 = 238299921407 ∧ oddc 19 171382426878770 = 6 := by decide
theorem d43 : shortcutStep^[5] 94143178829 = 26477769046 ∧ oddc 5 94143178829 = 2 := by decide
theorem d44 : shortcutStep^[5] 847288609445 = 238299921407 ∧ oddc 5 847288609445 = 2 := by decide
theorem d45 : shortcutStep^[36] 380420285794066 = 238299921407 ∧ oddc 36 380420285794066 = 16 := by decide
theorem d46 : shortcutStep^[36] 3423782572146593 = 79433307136 ∧ oddc 36 3423782572146593 = 13 := by decide
theorem d47 : shortcutStep^[38] 507227047723252 = 79433307136 ∧ oddc 38 507227047723252 = 16 := by decide
theorem d48 : shortcutStep^[38] 4565043429509267 = 6434097877961 ∧ oddc 38 4565043429509267 = 18 := by decide
theorem d49 : shortcutStep^[5] 7625597484989 = 6434097877961 ∧ oddc 5 7625597484989 = 3 := by decide
theorem d50 : shortcutStep^[38] 1070812656305938 = 1509232835573 ∧ oddc 38 1070812656305938 = 18 := by decide
theorem d51 : shortcutStep^[38] 9637313906753441 = 503077611860 ∧ oddc 38 9637313906753441 = 15 := by decide
theorem d52 : shortcutStep^[34] 602332119171316 = 503077611860 ∧ oddc 34 602332119171316 = 15 := by decide
theorem d53 : shortcutStep^[34] 5420989072541843 = 366743579043748 ∧ oddc 34 5420989072541843 = 19 := by decide
theorem d54 : shortcutStep^[33] 903498178756987 = 503077611857 ∧ oddc 33 903498178756987 = 14 := by decide
theorem d55 : shortcutStep^[33] 8131483608812882 = 366743579043748 ∧ oddc 33 8131483608812882 = 18 := by decide
theorem d56 : shortcutStep^[5] 5366161193140 = 503077611857 ∧ oddc 5 5366161193140 = 1 := by decide
theorem d57 : shortcutStep^[5] 48295450738259 = 40749286560407 ∧ oddc 5 48295450738259 = 3 := by decide
theorem d58 : shortcutStep^[5] 1788720397715 = 1509232835573 ∧ oddc 5 1788720397715 = 3 := by decide
theorem d59 : shortcutStep^[5] 16098483579419 = 40749286560407 ∧ oddc 5 16098483579419 = 4 := by decide
theorem d60 : shortcutStep^[31] 909442245722356 = 2025549331955 ∧ oddc 31 909442245722356 = 14 := by decide
theorem d61 : shortcutStep^[31] 8184980211501203 = 164069495887970 ∧ oddc 31 8184980211501203 = 16 := by decide
theorem d62 : shortcutStep^[47] 336450558099547 = 164069495887970 ∧ oddc 47 336450558099547 = 29 := by decide
theorem d63 : shortcutStep^[47] 3028055022895922 = 25006781876 ∧ oddc 47 3028055022895922 = 19 := by decide
theorem d64 : shortcutStep^[47] 1009351674296443 = 25006781876 ∧ oddc 47 1009351674296443 = 20 := by decide
theorem d65 : shortcutStep^[47] 9084165068667986 = 18229943987513 ∧ oddc 47 9084165068667986 = 24 := by decide
theorem d66 : shortcutStep^[42] 851640475187467 = 18229943987549 ∧ oddc 42 851640475187467 = 23 := by decide
theorem d67 : shortcutStep^[42] 7664764276687202 = 18229943987513 ∧ oddc 42 7664764276687202 = 21 := by decide
theorem d68 : shortcutStep^[26] 767341894828114 = 164069495887942 ∧ oddc 26 767341894828114 = 15 := by decide
theorem d69 : shortcutStep^[26] 6906077053453025 = 18229943987549 ∧ oddc 26 6906077053453025 = 11 := by decide
theorem d70 : shortcutStep^[45] 757013755723858 = 4429876388974445 ∧ oddc 45 757013755723858 = 30 := by decide
theorem d71 : shortcutStep^[45] 6813123801514721 = 164069495887942 ∧ oddc 45 6813123801514721 = 25 := by decide
theorem d72 : shortcutStep^[34] 808393107308635 = 4429876388974445 ∧ oddc 34 808393107308635 = 23 := by decide
theorem d73 : shortcutStep^[34] 7275537965777714 = 675183110650 ∧ oddc 34 7275537965777714 = 13 := by decide
theorem d74 : shortcutStep^[6] 1600434040061 = 2025549331955 ∧ oddc 6 1600434040061 = 4 := by decide
theorem d75 : shortcutStep^[6] 14403906360533 = 675183110650 ∧ oddc 6 14403906360533 = 1 := by decide
theorem d76 : shortcutStep^[37] 690392370511963 = 157635398009987 ∧ oddc 37 690392370511963 = 22 := by decide
theorem d77 : shortcutStep^[37] 6213531334607666 = 1946116024816 ∧ oddc 37 6213531334607666 = 16 := by decide
theorem d78 : shortcutStep^[21] 1866164203782379 = 157635398009987 ∧ oddc 21 1866164203782379 = 11 := by decide
theorem d79 : shortcutStep^[21] 16795477834041410 = 472906194029957 ∧ oddc 21 16795477834041410 = 10 := by decide
theorem d80 : shortcutStep^[26] 737250055815259 = 472906194029957 ∧ oddc 26 737250055815259 = 16 := by decide
theorem d81 : shortcutStep^[26] 6635250502337330 = 5838348074444 ∧ oddc 26 6635250502337330 = 10 := by decide
theorem d82 : shortcutStep^[6] 4613015762525 = 1946116024816 ∧ oddc 6 4613015762525 = 3 := by decide
theorem d83 : shortcutStep^[6] 41517141862709 = 5838348074444 ∧ oddc 6 41517141862709 = 2 := by decide
theorem d84 : shortcutStep^[31] 1337415067238644 = 110324037688 ∧ oddc 31 1337415067238644 = 11 := by decide
theorem d85 : shortcutStep^[31] 12036735605147795 = 80426223474488 ∧ oddc 31 12036735605147795 = 15 := by decide
theorem d86 : shortcutStep^[31] 445805022412882 = 6514524101433527 ∧ oddc 31 445805022412882 = 22 := by decide
theorem d87 : shortcutStep^[31] 4012245201715937 = 80426223474488 ∧ oddc 31 4012245201715937 = 16 := by decide
theorem d88 : shortcutStep^[20] 476062296883291 = 6514524101433527 ∧ oddc 20 476062296883291 = 15 := by decide
theorem d89 : shortcutStep^[20] 4284560671949618 = 8936247052721 ∧ oddc 20 4284560671949618 = 7 := by decide
theorem d90 : shortcutStep^[6] 2353579470677 = 110324037688 ∧ oddc 6 2353579470677 = 1 := by decide
theorem d91 : shortcutStep^[6] 21182215236077 = 8936247052721 ∧ oddc 6 21182215236077 = 3 := by decide
theorem d92 : shortcutStep^[44] 1269111296360980 = 27948756215 ∧ oddc 44 1269111296360980 = 18 := by decide
theorem d93 : shortcutStep^[44] 11422001667248819 = 754616417786 ∧ oddc 44 11422001667248819 = 19 := by decide
theorem d94 : shortcutStep^[37] 29744796006667 = 27948756215 ∧ oddc 37 29744796006667 = 17 := by decide
theorem d95 : shortcutStep^[37] 267703164060002 = 251538805916 ∧ oddc 37 267703164060002 = 17 := by decide
theorem d96 : shortcutStep^[34] 413122166740 = 6791547760067 ∧ oddc 34 413122166740 = 24 := by decide
theorem d97 : shortcutStep^[34] 3718099500659 = 251538805916 ∧ oddc 34 3718099500659 = 19 := by decide
theorem d98 : shortcutStep^[6] 5366161193141 = 754616417786 ∧ oddc 6 5366161193141 = 2 := by decide
theorem d99 : shortcutStep^[6] 48295450738253 = 6791547760067 ∧ oddc 6 48295450738253 = 2 := by decide
theorem d100 : shortcutStep^[19] 123776197189876 = 516316496381 ∧ oddc 19 123776197189876 = 7 := by decide
theorem d101 : shortcutStep^[19] 1113985774708883 = 41821636206809 ∧ oddc 19 1113985774708883 = 9 := by decide
theorem d102 : shortcutStep^[47] 771857162700283 = 57368499598 ∧ oddc 47 771857162700283 = 21 := by decide
theorem d103 : shortcutStep^[47] 6946714464302546 = 41821636206809 ∧ oddc 47 6946714464302546 = 25 := by decide
theorem d104 : shortcutStep^[28] 782387814334708 = 57368499598 ∧ oddc 28 782387814334708 = 9 := by decide
theorem d105 : shortcutStep^[28] 7041490329012371 = 125464908620218 ∧ oddc 28 7041490329012371 = 14 := by decide
theorem d106 : shortcutStep^[30] 347727917482075 = 376394725860632 ∧ oddc 30 347727917482075 = 19 := by decide
theorem d107 : shortcutStep^[30] 3129551257338674 = 125464908620218 ∧ oddc 30 3129551257338674 = 16 := by decide
theorem d108 : shortcutStep^[41] 325627240513618 = 376394725860632 ∧ oddc 41 325627240513618 = 26 := by decide
theorem d109 : shortcutStep^[41] 2930645164622561 = 41821636206737 ∧ oddc 41 2930645164622561 = 22 := by decide
theorem d110 : shortcutStep^[27] 391193907167323 = 376394725860620 ∧ oddc 27 391193907167323 = 17 := by decide
theorem d111 : shortcutStep^[27] 3520745164505906 = 41821636206737 ∧ oddc 27 3520745164505906 = 13 := by decide
theorem d112 : shortcutStep^[38] 366330645577810 = 376394725860620 ∧ oddc 38 366330645577810 = 24 := by decide
theorem d113 : shortcutStep^[38] 3296975810200289 = 125464908620206 ∧ oddc 38 3296975810200289 = 21 := by decide
theorem d114 : shortcutStep^[19] 371328591568978 = 125464908620206 ∧ oddc 19 371328591568978 = 11 := by decide
theorem d115 : shortcutStep^[19] 3341957324120801 = 376394725860614 ∧ oddc 19 3341957324120801 = 10 := by decide
theorem d116 : shortcutStep^[9] 88118015382091 = 4646848467415 ∧ oddc 9 88118015382091 = 3 := by decide
theorem d117 : shortcutStep^[9] 793062138438818 = 376394725860614 ∧ oddc 9 793062138438818 = 5 := by decide
theorem d118 : shortcutStep^[26] 586790860750939 = 3387552532745312 ∧ oddc 26 586790860750939 = 18 := by decide
theorem d119 : shortcutStep^[26] 5281117746758450 = 4646848467415 ∧ oddc 26 5281117746758450 = 10 := by decide
theorem d120 : shortcutStep^[37] 549495968366674 = 3387552532745312 ∧ oddc 37 549495968366674 = 25 := by decide
theorem d121 : shortcutStep^[37] 4945463715300065 = 13940545402244 ∧ oddc 37 4945463715300065 = 18 := by decide
theorem d122 : shortcutStep^[7] 7343167948507 = 13940545402246 ∧ oddc 7 7343167948507 = 5 := by decide
theorem d123 : shortcutStep^[7] 66088511536562 = 13940545402244 ∧ oddc 7 66088511536562 = 3 := by decide
theorem d124 : shortcutStep^[6] 1223861324753 = 516316496381 ∧ oddc 6 1223861324753 = 3 := by decide
theorem d125 : shortcutStep^[6] 11014751922761 = 13940545402246 ∧ oddc 6 11014751922761 = 4 := by decide
theorem d126 : shortcutStep^[27] 1354132755579124 = 595749803515 ∧ oddc 27 1354132755579124 = 10 := by decide
theorem d127 : shortcutStep^[27] 12187194800212115 = 144767202254077 ∧ oddc 27 12187194800212115 = 13 := by decide
theorem d128 : shortcutStep^[46] 1335906627748075 = 434301606762230 ∧ oddc 46 1335906627748075 = 28 := by decide
theorem d129 : shortcutStep^[46] 12023159649732674 = 144767202254077 ∧ oddc 46 12023159649732674 = 25 := by decide
theorem d130 : shortcutStep^[24] 507799783342171 = 434301606762230 ∧ oddc 24 507799783342171 = 15 := by decide
theorem d131 : shortcutStep^[24] 4570198050079538 = 16085244694898 ∧ oddc 24 4570198050079538 = 10 := by decide
theorem d132 : shortcutStep^[37] 1902101428961371 = 11726143382578634 ∧ oddc 37 1902101428961371 = 25 := by decide
theorem d133 : shortcutStep^[37] 17118912860652338 = 16085244694898 ∧ oddc 37 17118912860652338 = 17 := by decide
theorem d134 : shortcutStep^[48] 1781208836997202 = 11726143382578634 ∧ oddc 48 1781208836997202 = 32 := by decide
theorem d135 : shortcutStep^[48] 16030879532974817 = 3908714460859541 ∧ oddc 48 16030879532974817 = 29 := by decide
theorem d136 : shortcutStep^[29] 1805510340771922 = 3908714460859541 ∧ oddc 29 1805510340771922 = 19 := by decide
theorem d137 : shortcutStep^[29] 16249593066947297 = 144767202254057 ∧ oddc 29 16249593066947297 = 14 := by decide
theorem d138 : shortcutStep^[7] 25418658283291 = 144767202254063 ∧ oddc 7 25418658283291 = 6 := by decide
theorem d139 : shortcutStep^[7] 228767924549618 = 144767202254057 ∧ oddc 7 228767924549618 = 4 := by decide
theorem d140 : shortcutStep^[6] 4236443047217 = 595749803515 ∧ oddc 6 4236443047217 = 2 := by decide
theorem d141 : shortcutStep^[6] 38127987424937 = 144767202254063 ∧ oddc 6 38127987424937 = 5 := by decide
theorem d142 : shortcutStep^[44] 645688203411547 = 2518949319220837 ∧ oddc 44 645688203411547 = 29 := by decide
theorem d143 : shortcutStep^[44] 5811193830703922 = 1151782953463 ∧ oddc 44 5811193830703922 = 20 := by decide
theorem d144 : shortcutStep^[39] 1634398264885483 = 22670543872987625 ∧ oddc 39 1634398264885483 = 27 := by decide
theorem d145 : shortcutStep^[39] 14709584383969346 = 2518949319220837 ∧ oddc 39 14709584383969346 = 23 := by decide
theorem d146 : shortcutStep^[28] 581775554248786 = 22670543872987625 ∧ oddc 28 581775554248786 = 21 := by decide
theorem d147 : shortcutStep^[28] 5235979988239073 = 839649773073611 ∧ oddc 28 5235979988239073 = 16 := by decide
theorem d148 : shortcutStep^[36] 612899349332050 = 839649773073611 ∧ oddc 36 612899349332050 = 23 := by decide
theorem d149 : shortcutStep^[36] 5516094143988449 = 31098139743467 ∧ oddc 36 5516094143988449 = 18 := by decide
theorem d150 : shortcutStep^[6] 2730152185985 = 1151782953463 ∧ oddc 6 2730152185985 = 3 := by decide
theorem d151 : shortcutStep^[6] 24571369673849 = 31098139743467 ∧ oddc 6 24571369673849 = 4 := by decide
theorem d152 : shortcutStep^[29] 120367356051700 = 39716653568 ∧ oddc 29 120367356051700 = 11 := by decide
theorem d153 : shortcutStep^[29] 1083306204465299 = 1072349646329 ∧ oddc 29 1083306204465299 = 12 := by decide
theorem d154 : shortcutStep^[33] 71328803586139 = 7035686029556063 ∧ oddc 33 71328803586139 = 25 := by decide
theorem d155 : shortcutStep^[33] 641959232275250 = 1072349646329 ∧ oddc 33 641959232275250 = 15 := by decide
theorem d156 : shortcutStep^[44] 66795331387474 = 7035686029556063 ∧ oddc 44 66795331387474 = 32 := by decide
theorem d157 : shortcutStep^[44] 601157982487265 = 3217048938983 ∧ oddc 44 601157982487265 = 23 := by decide
theorem d158 : shortcutStep^[6] 282429536483 = 39716653568 ∧ oddc 6 282429536483 = 2 := by decide
theorem d159 : shortcutStep^[6] 2541865828331 = 3217048938983 ∧ oddc 6 2541865828331 = 4 := by decide
theorem d160 : shortcutStep^[6] 345191655700 = 16180858861 ∧ oddc 6 345191655700 = 1 := by decide
theorem d161 : shortcutStep^[6] 3106724901299 = 1310649567736 ∧ oddc 6 3106724901299 = 3 := by decide
theorem d162 : shortcutStep^[45] 489832430175595 = 436883189246 ∧ oddc 45 489832430175595 = 22 := by decide
theorem d163 : shortcutStep^[45] 4408491871580354 = 16180858861 ∧ oddc 45 4408491871580354 = 17 := by decide
theorem d164 : shortcutStep^[28] 662020458283252 = 436883189246 ∧ oddc 28 662020458283252 = 11 := by decide
theorem d165 : shortcutStep^[28] 5958184124549267 = 3931948703198 ∧ oddc 28 5958184124549267 = 11 := by decide
theorem d166 : shortcutStep^[6] 1035574967099 = 1310649567736 ∧ oddc 6 1035574967099 = 4 := by decide
theorem d167 : shortcutStep^[6] 9320174703875 = 3931948703198 ∧ oddc 6 9320174703875 = 3 := by decide
theorem d168 : shortcutStep^[38] 2578404159260020 = 14955036220 ∧ oddc 38 2578404159260020 = 13 := by decide
theorem d169 : shortcutStep^[38] 23205637433340179 = 10902221404325 ∧ oddc 38 23205637433340179 = 17 := by decide
theorem d170 : shortcutStep^[44] 75453985454635 = 32706664212953 ∧ oddc 44 75453985454635 = 27 := by decide
theorem d171 : shortcutStep^[44] 679085869091714 = 14955036220 ∧ oddc 44 679085869091714 = 18 := by decide
theorem d172 : shortcutStep^[35] 2900704679166034 = 7947719403747589 ∧ oddc 35 2900704679166034 = 23 := by decide
theorem d173 : shortcutStep^[35] 26106342112494305 = 32706664212953 ∧ oddc 35 26106342112494305 = 16 := by decide
theorem d174 : shortcutStep^[24] 3097578678386779 = 7947719403747589 ∧ oddc 24 3097578678386779 = 16 := by decide
theorem d175 : shortcutStep^[24] 27878208105481010 = 294359977916579 ∧ oddc 24 27878208105481010 = 11 := by decide
theorem d176 : shortcutStep^[8] 34456403450683 = 10902221404318 ∧ oddc 8 34456403450683 = 4 := by decide
theorem d177 : shortcutStep^[8] 310107631056146 = 294359977916579 ∧ oddc 8 310107631056146 = 5 := by decide
theorem d178 : shortcutStep^[7] 5742733908449 = 10902221404325 ∧ oddc 7 5742733908449 = 5 := by decide
theorem d179 : shortcutStep^[7] 51684605176025 = 10902221404318 ∧ oddc 7 51684605176025 = 3 := by decide
theorem d180 : shortcutStep^[40] 2348273369088667 = 7446872543935 ∧ oddc 40 2348273369088667 = 20 := by decide
theorem d181 : shortcutStep^[40] 21134460321798002 = 7446872543939 ∧ oddc 40 21134460321798002 = 18 := by decide
theorem d182 : shortcutStep^[40] 7044820107264244 = 7446872543939 ∧ oddc 40 7044820107264244 = 19 := by decide
theorem d183 : shortcutStep^[40] 63403380965378195 = 67021852895396 ∧ oddc 40 63403380965378195 = 19 := by decide
theorem d184 : shortcutStep^[7] 11767897353377 = 7446872543935 ∧ oddc 7 11767897353377 = 4 := by decide
theorem d185 : shortcutStep^[7] 105911076180377 = 67021852895396 ∧ oddc 7 105911076180377 = 4 := by decide
theorem d186 : shortcutStep^[45] 2204245935784027 = 12898757720836412 ∧ oddc 45 2204245935784027 = 30 := by decide
theorem d187 : shortcutStep^[45] 19838213422056242 = 1965974351599 ∧ oddc 45 19838213422056242 = 20 := by decide
theorem d188 : shortcutStep^[40] 5579497524953323 = 4299585906945476 ∧ oddc 40 5579497524953323 = 25 := by decide
theorem d189 : shortcutStep^[40] 50215477724579906 = 12898757720836412 ∧ oddc 40 50215477724579906 = 24 := by decide
theorem d190 : shortcutStep^[18] 2120857532614747 = 4299585906945476 ∧ oddc 18 2120857532614747 = 12 := by decide
theorem d191 : shortcutStep^[18] 19087717793532722 = 53081307493154 ∧ oddc 18 19087717793532722 = 6 := by decide
theorem d192 : shortcutStep^[7] 9320174703875 = 1965974351599 ∧ oddc 7 9320174703875 = 3 := by decide
theorem d193 : shortcutStep^[7] 83881572334859 = 53081307493154 ∧ oddc 7 83881572334859 = 4 := by decide
theorem d194 : shortcutStep^[27] 1940923616331250 = 284636017235 ∧ oddc 27 1940923616331250 = 9 := by decide
theorem d195 : shortcutStep^[27] 17468312546981249 = 23055517396034 ∧ oddc 27 17468312546981249 = 11 := by decide
theorem d196 : shortcutStep^[48] 2553065999695963 = 1867496909077316 ∧ oddc 48 2553065999695963 = 30 := by decide
theorem d197 : shortcutStep^[48] 22977593997263666 = 284636017235 ∧ oddc 48 22977593997263666 = 20 := by decide
theorem d198 : shortcutStep^[32] 2300353915650130 = 16807472181695852 ∧ oddc 32 2300353915650130 = 22 := by decide
theorem d199 : shortcutStep^[32] 20703185240851169 = 1867496909077316 ∧ oddc 32 20703185240851169 = 18 := by decide
theorem d200 : shortcutStep^[21] 2456481451917403 = 16807472181695852 ∧ oddc 21 2456481451917403 = 15 := by decide
theorem d201 : shortcutStep^[21] 22108333067256626 = 69166552188050 ∧ oddc 21 22108333067256626 = 8 := by decide
theorem d202 : shortcutStep^[10] 874401844945204 = 69166552188050 ∧ oddc 10 874401844945204 = 4 := by decide
theorem d203 : shortcutStep^[10] 7869616604506835 = 1867496909077306 ∧ oddc 10 7869616604506835 = 5 := by decide
theorem d204 : shortcutStep^[29] 2587898155106386 = 5602490727231926 ∧ oddc 29 2587898155106386 = 19 := by decide
theorem d205 : shortcutStep^[29] 23291083395957473 = 1867496909077306 ∧ oddc 29 23291083395957473 = 16 := by decide
theorem d206 : shortcutStep^[21] 2456481451917394 = 207499656564146 ∧ oddc 21 2456481451917394 = 11 := by decide
theorem d207 : shortcutStep^[21] 22108333067256545 = 5602490727231926 ∧ oddc 21 22108333067256545 = 12 := by decide
theorem d208 : shortcutStep^[40] 2423418116898898 = 16807472181695825 ∧ oddc 40 2423418116898898 = 27 := by decide
theorem d209 : shortcutStep^[40] 21810763052090081 = 207499656564146 ∧ oddc 40 21810763052090081 = 21 := by decide
theorem d210 : shortcutStep^[29] 2587898155106395 = 16807472181695825 ∧ oddc 29 2587898155106395 = 20 := by decide
theorem d211 : shortcutStep^[29] 23291083395957554 = 207499656564148 ∧ oddc 29 23291083395957554 = 14 := by decide
theorem d212 : shortcutStep^[24] 2183539068371035 = 622498969692442 ∧ oddc 24 2183539068371035 = 14 := by decide
theorem d213 : shortcutStep^[24] 19651851615339314 = 207499656564148 ∧ oddc 24 19651851615339314 = 11 := by decide
theorem d214 : shortcutStep^[27] 1940923616329810 = 5602490727231989 ∧ oddc 27 1940923616329810 = 18 := by decide
theorem d215 : shortcutStep^[27] 17468312546968289 = 622498969692442 ∧ oddc 27 17468312546968289 = 14 := by decide
theorem d216 : shortcutStep^[46] 1914799499771986 = 453801748905791540 ∧ oddc 46 1914799499771986 = 34 := by decide
theorem d217 : shortcutStep^[46] 17233195497947873 = 5602490727231989 ∧ oddc 46 17233195497947873 = 28 := by decide
theorem d218 : shortcutStep^[35] 2044759036133467 = 453801748905791540 ∧ oddc 35 2044759036133467 = 27 := by decide
theorem d219 : shortcutStep^[35] 18402831325201202 = 2561724155113 ∧ oddc 35 18402831325201202 = 14 := by decide
theorem d220 : shortcutStep^[7] 4048156689563 = 23055517396034 ∧ oddc 7 4048156689563 = 6 := by decide
theorem d221 : shortcutStep^[7] 36433410206051 = 2561724155113 ∧ oddc 7 36433410206051 = 2 := by decide
theorem d222 : shortcutStep^[43] 1786775114612827 = 516336354706139 ∧ oddc 43 1786775114612827 = 26 := by decide
theorem d223 : shortcutStep^[43] 16080976031515442 = 19123568692825 ∧ oddc 43 16080976031515442 = 21 := by decide
theorem d224 : shortcutStep^[24] 1811152560586843 = 516336354706139 ∧ oddc 24 1811152560586843 = 14 := by decide
theorem d225 : shortcutStep^[24] 16300373045281586 = 19123568692820 ∧ oddc 24 16300373045281586 = 9 := by decide
theorem d226 : shortcutStep^[7] 10073320134491 = 19123568692825 ∧ oddc 7 10073320134491 = 5 := by decide
theorem d227 : shortcutStep^[7] 90659881210403 = 19123568692820 ∧ oddc 7 90659881210403 = 3 := by decide
theorem d228 : shortcutStep^[45] 200385994162420 = 2206480754 ∧ oddc 45 200385994162420 = 18 := by decide
theorem d229 : shortcutStep^[45] 1803473947461779 = 4825573408475 ∧ oddc 45 1803473947461779 = 23 := by decide
theorem d230 : shortcutStep^[40] 6262062316075 = 178724941055 ∧ oddc 40 6262062316075 = 22 := by decide
theorem d231 : shortcutStep^[40] 56358560844674 = 2206480754 ∧ oddc 40 56358560844674 = 16 := by decide
theorem d232 : shortcutStep^[48] 1603087953297499 = 1172614338257876 ∧ oddc 48 1603087953297499 = 30 := by decide
theorem d233 : shortcutStep^[48] 14427791579677490 = 178724941055 ∧ oddc 48 14427791579677490 = 20 := by decide
theorem d234 : shortcutStep^[24] 1371059415023698 = 10553529044320919 ∧ oddc 24 1371059415023698 = 17 := by decide
theorem d235 : shortcutStep^[24] 12339534735213281 = 1172614338257876 ∧ oddc 24 12339534735213281 = 13 := by decide
theorem d236 : shortcutStep^[43] 1352605460594770 = 390871446085961 ∧ oddc 43 1352605460594770 = 26 := by decide
theorem d237 : shortcutStep^[43] 12173449145352929 = 10553529044320919 ∧ oddc 43 12173449145352929 = 27 := by decide
theorem d238 : shortcutStep^[32] 1444408272617563 = 390871446085961 ∧ oddc 32 1444408272617563 = 19 := by decide
theorem d239 : shortcutStep^[32] 12999674453558066 = 4825573408469 ∧ oddc 32 12999674453558066 = 13 := by decide
theorem d240 : shortcutStep^[7] 2541865828331 = 4825573408475 ∧ oddc 7 2541865828331 = 5 := by decide
theorem d241 : shortcutStep^[7] 22876792454963 = 4825573408469 ∧ oddc 7 22876792454963 = 3 := by decide
theorem d242 : shortcutStep^[32] 4868190844748020 = 5421323211985 ∧ oddc 32 4868190844748020 = 14 := by decide
theorem d243 : shortcutStep^[32] 43813717602732179 = 1317381540511925 ∧ oddc 32 43813717602732179 = 17 := by decide
theorem d244 : shortcutStep^[24] 4620978028413163 = 1317381540511925 ∧ oddc 24 4620978028413163 = 14 := by decide
theorem d245 : shortcutStep^[24] 41588802255718466 = 48791908907849 ∧ oddc 24 41588802255718466 = 9 := by decide
theorem d246 : shortcutStep^[7] 8567029273259 = 5421323211985 ∧ oddc 7 8567029273259 = 4 := by decide
theorem d247 : shortcutStep^[7] 77103263459315 = 48791908907849 ∧ oddc 7 77103263459315 = 4 := by decide
theorem d248 : shortcutStep^[31] 1404285820600564 = 1042562156152 ∧ oddc 31 1404285820600564 = 13 := by decide
theorem d249 : shortcutStep^[31] 12638572385405075 = 9383059405358 ∧ oddc 31 12638572385405075 = 13 := by decide
theorem d250 : shortcutStep^[20] 499865411727307 = 9383059405358 ∧ oddc 20 499865411727307 = 9 := by decide
theorem d251 : shortcutStep^[20] 4498788705545762 = 760027811833687 ∧ oddc 20 4498788705545762 = 11 := by decide
theorem d252 : shortcutStep^[47] 1558557732372283 = 760027811833687 ∧ oddc 47 1558557732372283 = 29 := by decide
theorem d253 : shortcutStep^[47] 14027019591350546 = 3127686468452 ∧ oddc 47 14027019591350546 = 22 := by decide
theorem d254 : shortcutStep^[8] 3295011258947 = 1042562156152 ∧ oddc 8 3295011258947 = 4 := by decide
theorem d255 : shortcutStep^[8] 29655101330507 = 3127686468452 ∧ oddc 8 29655101330507 = 3 := by decide
theorem d256 : shortcutStep^[30] 9809939518193908 = 14566082695937 ∧ oddc 30 9809939518193908 = 13 := by decide
theorem d257 : shortcutStep^[30] 88289455663745171 = 43698248087798 ∧ oddc 30 88289455663745171 = 12 := by decide
theorem d258 : shortcutStep^[8] 15345338148803 = 14566082695937 ∧ oddc 8 15345338148803 = 5 := by decide
theorem d259 : shortcutStep^[8] 138108043339211 = 43698248087798 ∧ oddc 8 138108043339211 = 4 := by decide
theorem d260 : shortcutStep^[30] 3550837003516459 = 1757461920371 ∧ oddc 30 3550837003516459 = 12 := by decide
theorem d261 : shortcutStep^[30] 31957533031648130 = 585820640123 ∧ oddc 30 31957533031648130 = 9 := by decide
theorem d262 : shortcutStep^[47] 2627283034570843 = 142354415549821 ∧ oddc 47 2627283034570843 = 27 := by decide
theorem d263 : shortcutStep^[47] 23645547311137586 = 1757461920371 ∧ oddc 47 23645547311137586 = 21 := by decide
theorem d264 : shortcutStep^[39] 2493866317971538 = 3843569219845166 ∧ oddc 39 2493866317971538 = 25 := by decide
theorem d265 : shortcutStep^[39] 22444796861743841 = 142354415549821 ∧ oddc 39 22444796861743841 = 20 := by decide
theorem d266 : shortcutStep^[28] 2663127752638555 = 3843569219845166 ∧ oddc 28 2663127752638555 = 18 := by decide
theorem d267 : shortcutStep^[28] 23968149773746994 = 15817157283314 ∧ oddc 28 23968149773746994 = 11 := by decide
theorem d268 : shortcutStep^[8] 5554447550795 = 585820640123 ∧ oddc 8 5554447550795 = 3 := by decide
theorem d269 : shortcutStep^[8] 49990027957139 = 15817157283314 ∧ oddc 8 49990027957139 = 4 := by decide
theorem d270 : shortcutStep^[33] 10003864702943476 = 5570260662863 ∧ oddc 33 10003864702943476 = 14 := by decide
theorem d271 : shortcutStep^[33] 90034782326491283 = 12182160069678626 ∧ oddc 33 90034782326491283 = 19 := by decide
theorem d272 : shortcutStep^[25] 9495855948497131 = 12182160069678626 ∧ oddc 25 9495855948497131 = 16 := by decide
theorem d273 : shortcutStep^[25] 85462703536474178 = 150397037897267 ∧ oddc 25 85462703536474178 = 10 := by decide
theorem d274 : shortcutStep^[8] 17604774440651 = 5570260662863 ∧ oddc 8 17604774440651 = 4 := by decide
theorem d275 : shortcutStep^[8] 158442969965843 = 150397037897267 ∧ oddc 8 158442969965843 = 5 := by decide
theorem d276 : shortcutStep^[46] 2738608586883163 = 2670954881587316 ∧ oddc 46 2738608586883163 = 29 := by decide
theorem d277 : shortcutStep^[46] 24647477281948466 = 3663861291616 ∧ oddc 46 24647477281948466 = 21 := by decide
theorem d278 : shortcutStep^[41] 6932102985548011 = 2670954881587318 ∧ oddc 41 6932102985548011 = 25 := by decide
theorem d279 : shortcutStep^[41] 62388926869932098 = 2670954881587316 ∧ oddc 41 62388926869932098 = 23 := by decide
theorem d280 : shortcutStep^[30] 2467530799054930 = 2670954881587318 ∧ oddc 30 2467530799054930 = 19 := by decide
theorem d281 : shortcutStep^[30] 22207777191494369 = 8012864644761944 ∧ oddc 30 22207777191494369 = 18 := by decide
theorem d282 : shortcutStep^[38] 2599538619580498 = 8012864644761944 ∧ oddc 38 2599538619580498 = 25 := by decide
theorem d283 : shortcutStep^[38] 23395847576224481 = 890318293862438 ∧ oddc 38 23395847576224481 = 21 := by decide
theorem d284 : shortcutStep^[22] 7026679501996267 = 296772764620814 ∧ oddc 22 7026679501996267 = 11 := by decide
theorem d285 : shortcutStep^[22] 63240115517966402 = 890318293862438 ∧ oddc 22 63240115517966402 = 10 := by decide
theorem d286 : shortcutStep^[8] 11579610995723 = 3663861291616 ∧ oddc 8 11579610995723 = 4 := by decide
theorem d287 : shortcutStep^[8] 104216498961491 = 296772764620814 ∧ oddc 8 104216498961491 = 6 := by decide
theorem d288 : shortcutStep^[46] 5588542726078555 = 1816828388288359 ∧ oddc 46 5588542726078555 = 28 := by decide
theorem d289 : shortcutStep^[46] 50296884534706994 = 22429980102329 ∧ oddc 46 50296884534706994 = 22 := by decide
theorem d290 : shortcutStep^[41] 14145998775386347 = 16351455494595239 ∧ oddc 41 14145998775386347 = 26 := by decide
theorem d291 : shortcutStep^[41] 127313988978477122 = 1816828388288359 ∧ oddc 41 127313988978477122 = 22 := by decide
theorem d292 : shortcutStep^[30] 5035367728152658 = 16351455494595239 ∧ oddc 30 5035367728152658 = 20 := by decide
theorem d293 : shortcutStep^[30] 45318309553373921 = 5450485164865076 ∧ oddc 30 45318309553373921 = 17 := by decide
theorem d294 : shortcutStep^[22] 14338996382122219 = 201869820920929 ∧ oddc 22 14338996382122219 = 10 := by decide
theorem d295 : shortcutStep^[22] 129050967439099970 = 5450485164865076 ∧ oddc 22 129050967439099970 = 11 := by decide
theorem d296 : shortcutStep^[8] 23629937885579 = 22429980102329 ∧ oddc 8 23629937885579 = 5 := by decide
theorem d297 : shortcutStep^[8] 212669440970195 = 201869820920929 ∧ oddc 8 212669440970195 = 5 := by decide

/-! ## Arithmetic -/

/-- Residues of a parent `c + 2^S 3^E m` with `S ≥ 5`, `E ≥ 2`: it sits in the same row as its
centre and keeps `c % 9`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 144 = c % 144
      ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]
  exact ⟨by omega, by omega, by omega⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-! ## Arms: one `affine_run` each, no parity assumption on the class variable `m` -/

/-- `k` forced steps on `c + 2^k 3^E m` reach `T^k(c) + 3^(E+o) m`. -/
theorem arm {c k o v E D m : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hD : E + o = D) : P (c + 2^k*3^E*m) ↔ P (v + 3^D*m) := by
  have h1 : c + 2^k*3^E*m = c + 2^k*(3^E*m) := by ring
  rw [h1, affine_run hp k, hr, ho, show (3:ℕ)^o*(3^E*m) = 3^(E+o)*m by ring, hD]

/-- The same for the upper arm `9b - 1` of `b = c + 2^k 3^E m`. -/
theorem up {c u k o v E D m : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hD : E + 2 + o = D) :
    P (9*(c + 2^k*3^E*m) - 1) ↔ P (v + 3^D*m) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*m) = 2^k*3^(E+2)*m by ring,
    arm hp hr ho (rfl : E + 2 + o = E + 2 + o), hD]

/-! ## Labels, as orbit values (no parity assumption) -/

/-- Even grade: `X_(2g)(n) ↔ P(1 + 3^g n)`, which is `T^(2g)` of the label. -/
theorem lab_even (g n : ℕ) : P (1 + 2^(2*g)*n) ↔ P (1 + 3^g*n) := by
  have h1 := grade_transport hp g 0 n
  rw [show (0:ℕ) + 2*g = 2*g by ring, show (2:ℕ)^0*3^g*n = 3^g*n by ring] at h1
  exact h1.symm

/-- Odd grade: `X_(2g+1)(n) ↔ P(2 + 3^(g+1) n)`, which is `T^(2g+1)` of the label. -/
theorem lab_odd (g n : ℕ) : P (1 + 2^(2*g+1)*n) ↔ P (2 + 3^(g+1)*n) := by
  have t1 : P (1 + 2^1*3^g*n) ↔ P (1 + 2^(2*g+1)*n) := by
    have h1 := grade_transport hp g 1 n
    rw [show (1:ℕ) + 2*g = 2*g+1 by ring] at h1
    exact h1
  have t2 : P (1 + 2^1*3^g*n) ↔ P (2 + 3^(g+1)*n) := by
    rw [show (1:ℕ) + 2^1*3^g*n = 1 + 2*(3^g*n) by ring, hp (1 + 2*(3^g*n)), step_one_two,
      show (2:ℕ) + 3*(3^g*n) = 2 + 3^(g+1)*n by ring]
  exact t1.symm.trans t2

/-! ## Buying one parent on the class -/

/-- A bottom parent `1 mod 9`, below the source at this height on the whole class: the callback
`below` pays for it. The price splits into the constant term `hQ` and the slope `hR`. -/
theorem buyC {k m c S E Q R : ℕ} (hsrc : 736 + 2592*k = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 9*c ≤ 1 + Q) (hR : 9*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (82 + 288*k) (Or.inr (Or.inr (by omega)))]
  have h1 : 9*(2^S*3^E*m) ≤ R*m := by
    calc 9*(2^S*3^E*m) = (9*(2^S*3^E))*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right m hR
  obtain ⟨X, hX⟩ : ∃ X, 2^S*3^E*m = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R*m = Z := ⟨_, rfl⟩
  rw [hX] at h1 ⊢
  rw [hZ] at h1 hsrc
  omega

/-- **The folded helper step.** One parent `c + 2^S 3^E m` of the class, bought by `below` and
run on both arms in a single lemma: the whole `q` / `lo` / `up` block of one helper, with the
numeral side conditions bundled into `hn` so a call site is one line. `hlo` and `hup` are the
two `decide` facts of the helper's centre and of `9c - 1`. -/
theorem link {k m : ℕ} (c S E : ℕ) {u Q R vl vu ol ou Dl Du : ℕ}
    (hsrc : 736 + 2592*k = Q + R*m) (hb : Bottom c)
    (hlo : shortcutStep^[S] c = vl ∧ oddc S c = ol)
    (hup : shortcutStep^[S] u = vu ∧ oddc S u = ou)
    (hn : 5 ≤ S ∧ 2 ≤ E ∧ c % 9 = 1 ∧ 0 < c ∧ 9*c ≤ 1 + Q ∧ 9*(2^S*3^E) ≤ R ∧ 9*c - 1 = u
      ∧ E + ol = Dl ∧ E + 2 + ou = Du)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (vl + 3^Dl*m) ↔ P (vu + 3^Du*m) := by
  obtain ⟨hS, hE, hc9, hc0, hQ, hR, hu, hDl, hDu⟩ := hn
  obtain ⟨m288, m144, m9⟩ := facts c S E m hS hE
  have hbot : Bottom (c + 2^S*3^E*m) := by
    rcases hb with h1 | h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have q := buyC hp hsrc hbot (by omega) hc0 hQ hR below
  have hl2 : P (c + 2^S*3^E*m) ↔ P (vl + 3^Dl*m) := arm hp hlo.1 hlo.2 hDl
  have hu2 : P (9*(c + 2^S*3^E*m) - 1) ↔ P (vu + 3^Du*m) :=
    up hp (by omega) hu hup.1 hup.2 hDu
  exact hl2.symm.trans (q.trans hu2)

/-! ## The classes -/

/-- The class `n = 7 mod 8` of height 45: 7 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^45*(7 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(7 + 8*m)) ↔ P (1 + 2^49*(7 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^49*7 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (3050936351 + 3^20*m) ↔ P (2224132599797 + 3^26*m) :=
    link hp 155855773237780 41 4 hsrc (Or.inl (by norm_num)) d1 d2 (by norm_num) below
  have e2 : P (3050936351 + 3^20*m) ↔ P (9152809040 + 3^21*m) :=
    link hp 1217623226635 34 4 hsrc (Or.inr (Or.inl (by norm_num))) d3 d4 (by norm_num) below
  have e3 : P (247125844421 + 3^24*m) ↔ P (9152809040 + 3^21*m) :=
    link hp 33822867403 32 2 hsrc (Or.inr (Or.inl (by norm_num))) d5 d6 (by norm_num) below
  have e4 : P (4864177995738133 + 3^33*m) ↔ P (247125844421 + 3^24*m) :=
    link hp 221911833378907 32 10 hsrc (Or.inr (Or.inl (by norm_num))) d7 d8 (by norm_num) below
  have e5 : P (4864177995738133 + 3^33*m) ↔ P (180154740582892 + 3^30*m) :=
    link hp 207807697649746 43 3 hsrc (Or.inr (Or.inr (by norm_num))) d9 d10 (by norm_num) below
  have e6 : P (180154740582892 + 3^30*m) ↔ P (540464221748666 + 3^31*m) :=
    link hp 210642873090130 24 15 hsrc (Or.inr (Or.inr (by norm_num))) d11 d12 (by norm_num) below
  have e7 : P (540464221748666 + 3^31*m) ↔ P (20017193398100 + 3^28*m) :=
    link hp 236973232226395 21 17 hsrc (Or.inr (Or.inl (by norm_num))) d13 d14 (by norm_num) below
  have L10 := lab_odd hp 22 (7 + 8*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(7 + 8*m)) ↔ P (2224132599797 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(7 + 8*m) = 659002251791 + 2^3*3^23*m by ring]
    exact arm hp d15.1 d15.2 (by norm_num)
  have L20 := lab_odd hp 24 (7 + 8*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(7 + 8*m)) ↔ P (20017193398100 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(7 + 8*m) = 5931020266103 + 2^3*3^25*m by ring]
    exact arm hp d16.1 d16.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 5 mod 16` of height 45: 9 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^45*(5 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(5 + 16*m)) ↔ P (1 + 2^49*(5 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^49*5 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (794333071358 + 3^26*m) ↔ P (2382999214067 + 3^27*m) :=
    link hp 313810596091 5 22 hsrc (Or.inr (Or.inl (by norm_num))) d17 d18 (by norm_num) below
  have e2 : P (2382999214067 + 3^27*m) ↔ P (264777690455 + 3^25*m) :=
    link hp 187861869527707 38 7 hsrc (Or.inr (Or.inl (by norm_num))) d19 d20 (by norm_num) below
  have e3 : P (264777690455 + 3^25*m) ↔ P (64340978779669 + 3^30*m) :=
    link hp 178322008965364 30 12 hsrc (Or.inl (by norm_num)) d21 d22 (by norm_num) below
  have e4 : P (64340978779673 + 3^30*m) ↔ P (64340978779669 + 3^30*m) :=
    link hp 59440669655122 30 11 hsrc (Or.inr (Or.inr (by norm_num))) d23 d24 (by norm_num) below
  have e5 : P (794333071354 + 3^26*m) ↔ P (64340978779673 + 3^30*m) :=
    link hp 253899891671410 21 18 hsrc (Or.inr (Or.inr (by norm_num))) d25 d26 (by norm_num) below
  have e6 : P (579068809016542 + 3^32*m) ↔ P (794333071354 + 3^26*m) :=
    link hp 158508452413531 33 10 hsrc (Or.inr (Or.inl (by norm_num))) d27 d28 (by norm_num) below
  have e7 : P (579068809016542 + 3^32*m) ↔ P (1737206427049604 + 3^33*m) :=
    link hp 148434069749842 44 3 hsrc (Or.inr (Or.inr (by norm_num))) d29 d30 (by norm_num) below
  have e8 : P (1737206427049604 + 3^33*m) ↔ P (579068809016519 + 3^32*m) :=
    link hp 150459195064402 25 15 hsrc (Or.inr (Or.inr (by norm_num))) d31 d32 (by norm_num) below
  have e9 : P (579068809016519 + 3^32*m) ↔ P (2382999214060 + 3^27*m) :=
    link hp 169266594447451 22 17 hsrc (Or.inr (Or.inl (by norm_num))) d33 d34 (by norm_num) below
  have L10 := lab_odd hp 22 (5 + 16*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(5 + 16*m)) ↔ P (794333071358 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(5 + 16*m) = 470715894137 + 2^4*3^23*m by ring]
    exact arm hp d35.1 d35.2 (by norm_num)
  have L20 := lab_odd hp 24 (5 + 16*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(5 + 16*m)) ↔ P (2382999214060 + 3^27*m) := by
    rw [L20, show 2 + 3^25*(5 + 16*m) = 4236443047217 + 2^4*3^25*m by ring]
    exact arm hp d36.1 d36.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.trans
    (e8.trans
    (e9))))))))).trans L2.symm)

/-- The class `n = 1 mod 32` of height 45: 3 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^45*(1 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(1 + 32*m)) ↔ P (1 + 2^49*(1 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^49*1 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (26477769046 + 3^25*m) ↔ P (19302293633966 + 3^31*m) :=
    link hp 53496602689780 30 13 hsrc (Or.inl (by norm_num)) d37 d38 (by norm_num) below
  have e2 : P (57906880901903 + 3^32*m) ↔ P (19302293633966 + 3^31*m) :=
    link hp 17832200896594 30 12 hsrc (Or.inr (Or.inr (by norm_num))) d39 d40 (by norm_num) below
  have e3 : P (57906880901903 + 3^32*m) ↔ P (238299921407 + 3^27*m) :=
    link hp 19042491875419 19 19 hsrc (Or.inr (Or.inl (by norm_num))) d41 d42 (by norm_num) below
  have L10 := lab_odd hp 22 (1 + 32*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(1 + 32*m)) ↔ P (26477769046 + 3^25*m) := by
    rw [L10, show 2 + 3^23*(1 + 32*m) = 94143178829 + 2^5*3^23*m by ring]
    exact arm hp d43.1 d43.2 (by norm_num)
  have L20 := lab_odd hp 24 (1 + 32*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(1 + 32*m)) ↔ P (238299921407 + 3^27*m) := by
    rw [L20, show 2 + 3^25*(1 + 32*m) = 847288609445 + 2^5*3^25*m by ring]
    exact arm hp d44.1 d44.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 9 mod 32` of height 45: 2 parents link the two labels. -/
theorem cls4 (k m : ℕ) (h : 46 + 162*k = 2^45*(9 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(9 + 32*m)) ↔ P (1 + 2^49*(9 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^49*9 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (238299921407 + 3^25*m) ↔ P (79433307136 + 3^24*m) :=
    link hp 380420285794066 36 9 hsrc (Or.inr (Or.inr (by norm_num))) d45 d46 (by norm_num) below
  have e2 : P (79433307136 + 3^24*m) ↔ P (6434097877961 + 3^28*m) :=
    link hp 507227047723252 38 8 hsrc (Or.inl (by norm_num)) d47 d48 (by norm_num) below
  have L10 := lab_odd hp 22 (9 + 32*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(9 + 32*m)) ↔ P (238299921407 + 3^25*m) := by
    rw [L10, show 2 + 3^23*(9 + 32*m) = 847288609445 + 2^5*3^23*m by ring]
    exact arm hp d44.1 d44.2 (by norm_num)
  have L20 := lab_odd hp 24 (9 + 32*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(9 + 32*m)) ↔ P (6434097877961 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(9 + 32*m) = 7625597484989 + 2^5*3^25*m by ring]
    exact arm hp d49.1 d49.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 19 mod 32` of height 45: 4 parents link the two labels. -/
theorem cls5 (k m : ℕ) (h : 46 + 162*k = 2^45*(19 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(19 + 32*m)) ↔ P (1 + 2^49*(19 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^49*19 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1509232835573 + 3^26*m) ↔ P (503077611860 + 3^25*m) :=
    link hp 1070812656305938 38 8 hsrc (Or.inr (Or.inr (by norm_num))) d50 d51 (by norm_num) below
  have e2 : P (503077611860 + 3^25*m) ↔ P (366743579043748 + 3^31*m) :=
    link hp 602332119171316 34 10 hsrc (Or.inl (by norm_num)) d52 d53 (by norm_num) below
  have e3 : P (503077611857 + 3^25*m) ↔ P (366743579043748 + 3^31*m) :=
    link hp 903498178756987 33 11 hsrc (Or.inr (Or.inl (by norm_num))) d54 d55 (by norm_num) below
  have e4 : P (503077611857 + 3^25*m) ↔ P (40749286560407 + 3^29*m) :=
    link hp 5366161193140 5 24 hsrc (Or.inl (by norm_num)) d56 d57 (by norm_num) below
  have L10 := lab_odd hp 22 (19 + 32*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(19 + 32*m)) ↔ P (1509232835573 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(19 + 32*m) = 1788720397715 + 2^5*3^23*m by ring]
    exact arm hp d58.1 d58.2 (by norm_num)
  have L20 := lab_odd hp 24 (19 + 32*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(19 + 32*m)) ↔ P (40749286560407 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(19 + 32*m) = 16098483579419 + 2^5*3^25*m by ring]
    exact arm hp d59.1 d59.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 17 mod 64` of height 45: 7 parents link the two labels. -/
theorem cls6 (k m : ℕ) (h : 46 + 162*k = 2^45*(17 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(17 + 64*m)) ↔ P (1 + 2^49*(17 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*17 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2025549331955 + 3^27*m) ↔ P (164069495887970 + 3^31*m) :=
    link hp 909442245722356 31 13 hsrc (Or.inl (by norm_num)) d60 d61 (by norm_num) below
  have e2 : P (164069495887970 + 3^31*m) ↔ P (25006781876 + 3^23*m) :=
    link hp 336450558099547 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d62 d63 (by norm_num) below
  have e3 : P (25006781876 + 3^23*m) ↔ P (18229943987513 + 3^29*m) :=
    link hp 1009351674296443 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d64 d65 (by norm_num) below
  have e4 : P (18229943987549 + 3^29*m) ↔ P (18229943987513 + 3^29*m) :=
    link hp 851640475187467 42 6 hsrc (Or.inr (Or.inl (by norm_num))) d66 d67 (by norm_num) below
  have e5 : P (164069495887942 + 3^31*m) ↔ P (18229943987549 + 3^29*m) :=
    link hp 767341894828114 26 16 hsrc (Or.inr (Or.inr (by norm_num))) d68 d69 (by norm_num) below
  have e6 : P (4429876388974445 + 3^34*m) ↔ P (164069495887942 + 3^31*m) :=
    link hp 757013755723858 45 4 hsrc (Or.inr (Or.inr (by norm_num))) d70 d71 (by norm_num) below
  have e7 : P (4429876388974445 + 3^34*m) ↔ P (675183110650 + 3^26*m) :=
    link hp 808393107308635 34 11 hsrc (Or.inr (Or.inl (by norm_num))) d72 d73 (by norm_num) below
  have L10 := lab_odd hp 22 (17 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(17 + 64*m)) ↔ P (2025549331955 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(17 + 64*m) = 1600434040061 + 2^6*3^23*m by ring]
    exact arm hp d74.1 d74.2 (by norm_num)
  have L20 := lab_odd hp 24 (17 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(17 + 64*m)) ↔ P (675183110650 + 3^26*m) := by
    rw [L20, show 2 + 3^25*(17 + 64*m) = 14403906360533 + 2^6*3^25*m by ring]
    exact arm hp d75.1 d75.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 49 mod 64` of height 45: 3 parents link the two labels. -/
theorem cls7 (k m : ℕ) (h : 46 + 162*k = 2^45*(49 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(49 + 64*m)) ↔ P (1 + 2^49*(49 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*49 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (157635398009987 + 3^30*m) ↔ P (1946116024816 + 3^26*m) :=
    link hp 690392370511963 37 8 hsrc (Or.inr (Or.inl (by norm_num))) d76 d77 (by norm_num) below
  have e2 : P (157635398009987 + 3^30*m) ↔ P (472906194029957 + 3^31*m) :=
    link hp 1866164203782379 21 19 hsrc (Or.inr (Or.inl (by norm_num))) d78 d79 (by norm_num) below
  have e3 : P (472906194029957 + 3^31*m) ↔ P (5838348074444 + 3^27*m) :=
    link hp 737250055815259 26 15 hsrc (Or.inr (Or.inl (by norm_num))) d80 d81 (by norm_num) below
  have L10 := lab_odd hp 22 (49 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(49 + 64*m)) ↔ P (1946116024816 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(49 + 64*m) = 4613015762525 + 2^6*3^23*m by ring]
    exact arm hp d82.1 d82.2 (by norm_num)
  have L20 := lab_odd hp 24 (49 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(49 + 64*m)) ↔ P (5838348074444 + 3^27*m) := by
    rw [L20, show 2 + 3^25*(49 + 64*m) = 41517141862709 + 2^6*3^25*m by ring]
    exact arm hp d83.1 d83.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 25 mod 64` of height 45: 3 parents link the two labels. -/
theorem cls8 (k m : ℕ) (h : 46 + 162*k = 2^45*(25 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(25 + 64*m)) ↔ P (1 + 2^49*(25 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*25 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (110324037688 + 3^24*m) ↔ P (80426223474488 + 3^30*m) :=
    link hp 1337415067238644 31 13 hsrc (Or.inl (by norm_num)) d84 d85 (by norm_num) below
  have e2 : P (6514524101433527 + 3^34*m) ↔ P (80426223474488 + 3^30*m) :=
    link hp 445805022412882 31 12 hsrc (Or.inr (Or.inr (by norm_num))) d86 d87 (by norm_num) below
  have e3 : P (6514524101433527 + 3^34*m) ↔ P (8936247052721 + 3^28*m) :=
    link hp 476062296883291 20 19 hsrc (Or.inr (Or.inl (by norm_num))) d88 d89 (by norm_num) below
  have L10 := lab_odd hp 22 (25 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(25 + 64*m)) ↔ P (110324037688 + 3^24*m) := by
    rw [L10, show 2 + 3^23*(25 + 64*m) = 2353579470677 + 2^6*3^23*m by ring]
    exact arm hp d90.1 d90.2 (by norm_num)
  have L20 := lab_odd hp 24 (25 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(25 + 64*m)) ↔ P (8936247052721 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(25 + 64*m) = 21182215236077 + 2^6*3^25*m by ring]
    exact arm hp d91.1 d91.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 57 mod 64` of height 45: 3 parents link the two labels. -/
theorem cls9 (k m : ℕ) (h : 46 + 162*k = 2^45*(57 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(57 + 64*m)) ↔ P (1 + 2^49*(57 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*57 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (27948756215 + 3^22*m) ↔ P (754616417786 + 3^25*m) :=
    link hp 1269111296360980 44 4 hsrc (Or.inl (by norm_num)) d92 d93 (by norm_num) below
  have e2 : P (27948756215 + 3^22*m) ↔ P (251538805916 + 3^24*m) :=
    link hp 29744796006667 37 5 hsrc (Or.inr (Or.inl (by norm_num))) d94 d95 (by norm_num) below
  have e3 : P (6791547760067 + 3^27*m) ↔ P (251538805916 + 3^24*m) :=
    link hp 413122166740 34 3 hsrc (Or.inl (by norm_num)) d96 d97 (by norm_num) below
  have L10 := lab_odd hp 22 (57 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(57 + 64*m)) ↔ P (754616417786 + 3^25*m) := by
    rw [L10, show 2 + 3^23*(57 + 64*m) = 5366161193141 + 2^6*3^23*m by ring]
    exact arm hp d98.1 d98.2 (by norm_num)
  have L20 := lab_odd hp 24 (57 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(57 + 64*m)) ↔ P (6791547760067 + 3^27*m) := by
    rw [L20, show 2 + 3^25*(57 + 64*m) = 48295450738253 + 2^6*3^25*m by ring]
    exact arm hp d99.1 d99.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 13 mod 64` of height 45: 12 parents link the two labels. -/
theorem cls10 (k m : ℕ) (h : 46 + 162*k = 2^45*(13 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(13 + 64*m)) ↔ P (1 + 2^49*(13 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*13 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (516316496381 + 3^26*m) ↔ P (41821636206809 + 3^30*m) :=
    link hp 123776197189876 19 19 hsrc (Or.inl (by norm_num)) d100 d101 (by norm_num) below
  have e2 : P (57368499598 + 3^24*m) ↔ P (41821636206809 + 3^30*m) :=
    link hp 771857162700283 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d102 d103 (by norm_num) below
  have e3 : P (57368499598 + 3^24*m) ↔ P (125464908620218 + 3^31*m) :=
    link hp 782387814334708 28 15 hsrc (Or.inl (by norm_num)) d104 d105 (by norm_num) below
  have e4 : P (376394725860632 + 3^32*m) ↔ P (125464908620218 + 3^31*m) :=
    link hp 347727917482075 30 13 hsrc (Or.inr (Or.inl (by norm_num))) d106 d107 (by norm_num) below
  have e5 : P (376394725860632 + 3^32*m) ↔ P (41821636206737 + 3^30*m) :=
    link hp 325627240513618 41 6 hsrc (Or.inr (Or.inr (by norm_num))) d108 d109 (by norm_num) below
  have e6 : P (376394725860620 + 3^32*m) ↔ P (41821636206737 + 3^30*m) :=
    link hp 391193907167323 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d110 d111 (by norm_num) below
  have e7 : P (376394725860620 + 3^32*m) ↔ P (125464908620206 + 3^31*m) :=
    link hp 366330645577810 38 8 hsrc (Or.inr (Or.inr (by norm_num))) d112 d113 (by norm_num) below
  have e8 : P (125464908620206 + 3^31*m) ↔ P (376394725860614 + 3^32*m) :=
    link hp 371328591568978 19 20 hsrc (Or.inr (Or.inr (by norm_num))) d114 d115 (by norm_num) below
  have e9 : P (4646848467415 + 3^28*m) ↔ P (376394725860614 + 3^32*m) :=
    link hp 88118015382091 9 25 hsrc (Or.inr (Or.inl (by norm_num))) d116 d117 (by norm_num) below
  have e10 : P (3387552532745312 + 3^34*m) ↔ P (4646848467415 + 3^28*m) :=
    link hp 586790860750939 26 16 hsrc (Or.inr (Or.inl (by norm_num))) d118 d119 (by norm_num) below
  have e11 : P (3387552532745312 + 3^34*m) ↔ P (13940545402244 + 3^29*m) :=
    link hp 549495968366674 37 9 hsrc (Or.inr (Or.inr (by norm_num))) d120 d121 (by norm_num) below
  have e12 : P (13940545402246 + 3^29*m) ↔ P (13940545402244 + 3^29*m) :=
    link hp 7343167948507 7 24 hsrc (Or.inr (Or.inl (by norm_num))) d122 d123 (by norm_num) below
  have L10 := lab_odd hp 22 (13 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(13 + 64*m)) ↔ P (516316496381 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(13 + 64*m) = 1223861324753 + 2^6*3^23*m by ring]
    exact arm hp d124.1 d124.2 (by norm_num)
  have L20 := lab_odd hp 24 (13 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(13 + 64*m)) ↔ P (13940545402246 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(13 + 64*m) = 11014751922761 + 2^6*3^25*m by ring]
    exact arm hp d125.1 d125.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.trans
    (e6.symm.trans
    (e7.trans
    (e8.trans
    (e9.symm.trans
    (e10.symm.trans
    (e11.trans
    (e12.symm)))))))))))).trans L2.symm)

/-- The class `n = 45 mod 64` of height 45: 7 parents link the two labels. -/
theorem cls11 (k m : ℕ) (h : 46 + 162*k = 2^45*(45 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(45 + 64*m)) ↔ P (1 + 2^49*(45 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*45 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (595749803515 + 3^25*m) ↔ P (144767202254077 + 3^30*m) :=
    link hp 1354132755579124 27 15 hsrc (Or.inl (by norm_num)) d126 d127 (by norm_num) below
  have e2 : P (434301606762230 + 3^31*m) ↔ P (144767202254077 + 3^30*m) :=
    link hp 1335906627748075 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d128 d129 (by norm_num) below
  have e3 : P (434301606762230 + 3^31*m) ↔ P (16085244694898 + 3^28*m) :=
    link hp 507799783342171 24 16 hsrc (Or.inr (Or.inl (by norm_num))) d130 d131 (by norm_num) below
  have e4 : P (11726143382578634 + 3^34*m) ↔ P (16085244694898 + 3^28*m) :=
    link hp 1902101428961371 37 9 hsrc (Or.inr (Or.inl (by norm_num))) d132 d133 (by norm_num) below
  have e5 : P (11726143382578634 + 3^34*m) ↔ P (3908714460859541 + 3^33*m) :=
    link hp 1781208836997202 48 2 hsrc (Or.inr (Or.inr (by norm_num))) d134 d135 (by norm_num) below
  have e6 : P (3908714460859541 + 3^33*m) ↔ P (144767202254057 + 3^30*m) :=
    link hp 1805510340771922 29 14 hsrc (Or.inr (Or.inr (by norm_num))) d136 d137 (by norm_num) below
  have e7 : P (144767202254063 + 3^30*m) ↔ P (144767202254057 + 3^30*m) :=
    link hp 25418658283291 7 24 hsrc (Or.inr (Or.inl (by norm_num))) d138 d139 (by norm_num) below
  have L10 := lab_odd hp 22 (45 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(45 + 64*m)) ↔ P (595749803515 + 3^25*m) := by
    rw [L10, show 2 + 3^23*(45 + 64*m) = 4236443047217 + 2^6*3^23*m by ring]
    exact arm hp d140.1 d140.2 (by norm_num)
  have L20 := lab_odd hp 24 (45 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(45 + 64*m)) ↔ P (144767202254063 + 3^30*m) := by
    rw [L20, show 2 + 3^25*(45 + 64*m) = 38127987424937 + 2^6*3^25*m by ring]
    exact arm hp d141.1 d141.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.trans
    (e6.trans
    (e7.symm))))))).trans L2.symm)

/-- The class `n = 29 mod 64` of height 45: 4 parents link the two labels. -/
theorem cls12 (k m : ℕ) (h : 46 + 162*k = 2^45*(29 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(29 + 64*m)) ↔ P (1 + 2^49*(29 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*29 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2518949319220837 + 3^33*m) ↔ P (1151782953463 + 3^26*m) :=
    link hp 645688203411547 44 4 hsrc (Or.inr (Or.inl (by norm_num))) d142 d143 (by norm_num) below
  have e2 : P (22670543872987625 + 3^35*m) ↔ P (2518949319220837 + 3^33*m) :=
    link hp 1634398264885483 39 8 hsrc (Or.inr (Or.inl (by norm_num))) d144 d145 (by norm_num) below
  have e3 : P (22670543872987625 + 3^35*m) ↔ P (839649773073611 + 3^32*m) :=
    link hp 581775554248786 28 14 hsrc (Or.inr (Or.inr (by norm_num))) d146 d147 (by norm_num) below
  have e4 : P (839649773073611 + 3^32*m) ↔ P (31098139743467 + 3^29*m) :=
    link hp 612899349332050 36 9 hsrc (Or.inr (Or.inr (by norm_num))) d148 d149 (by norm_num) below
  have L10 := lab_odd hp 22 (29 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(29 + 64*m)) ↔ P (1151782953463 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(29 + 64*m) = 2730152185985 + 2^6*3^23*m by ring]
    exact arm hp d150.1 d150.2 (by norm_num)
  have L20 := lab_odd hp 24 (29 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(29 + 64*m)) ↔ P (31098139743467 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(29 + 64*m) = 24571369673849 + 2^6*3^25*m by ring]
    exact arm hp d151.1 d151.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 3 mod 64` of height 45: 3 parents link the two labels. -/
theorem cls13 (k m : ℕ) (h : 46 + 162*k = 2^45*(3 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(3 + 64*m)) ↔ P (1 + 2^49*(3 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*3 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (39716653568 + 3^25*m) ↔ P (1072349646329 + 3^28*m) :=
    link hp 120367356051700 29 14 hsrc (Or.inl (by norm_num)) d152 d153 (by norm_num) below
  have e2 : P (7035686029556063 + 3^36*m) ↔ P (1072349646329 + 3^28*m) :=
    link hp 71328803586139 33 11 hsrc (Or.inr (Or.inl (by norm_num))) d154 d155 (by norm_num) below
  have e3 : P (7035686029556063 + 3^36*m) ↔ P (3217048938983 + 3^29*m) :=
    link hp 66795331387474 44 4 hsrc (Or.inr (Or.inr (by norm_num))) d156 d157 (by norm_num) below
  have L10 := lab_odd hp 22 (3 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(3 + 64*m)) ↔ P (39716653568 + 3^25*m) := by
    rw [L10, show 2 + 3^23*(3 + 64*m) = 282429536483 + 2^6*3^23*m by ring]
    exact arm hp d158.1 d158.2 (by norm_num)
  have L20 := lab_odd hp 24 (3 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(3 + 64*m)) ↔ P (3217048938983 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(3 + 64*m) = 2541865828331 + 2^6*3^25*m by ring]
    exact arm hp d159.1 d159.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 11 mod 64` of height 45: 3 parents link the two labels. -/
theorem cls14 (k m : ℕ) (h : 46 + 162*k = 2^45*(11 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(11 + 64*m)) ↔ P (1 + 2^49*(11 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^49*11 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (16180858861 + 3^23*m) ↔ P (1310649567736 + 3^27*m) :=
    link hp 345191655700 6 22 hsrc (Or.inl (by norm_num)) d160 d161 (by norm_num) below
  have e2 : P (436883189246 + 3^26*m) ↔ P (16180858861 + 3^23*m) :=
    link hp 489832430175595 45 4 hsrc (Or.inr (Or.inl (by norm_num))) d162 d163 (by norm_num) below
  have e3 : P (436883189246 + 3^26*m) ↔ P (3931948703198 + 3^28*m) :=
    link hp 662020458283252 28 15 hsrc (Or.inl (by norm_num)) d164 d165 (by norm_num) below
  have L10 := lab_odd hp 22 (11 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(11 + 64*m)) ↔ P (1310649567736 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(11 + 64*m) = 1035574967099 + 2^6*3^23*m by ring]
    exact arm hp d166.1 d166.2 (by norm_num)
  have L20 := lab_odd hp 24 (11 + 64*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(11 + 64*m)) ↔ P (3931948703198 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(11 + 64*m) = 9320174703875 + 2^6*3^25*m by ring]
    exact arm hp d167.1 d167.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 61 mod 128` of height 45: 5 parents link the two labels. -/
theorem cls15 (k m : ℕ) (h : 46 + 162*k = 2^45*(61 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(61 + 128*m)) ↔ P (1 + 2^49*(61 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^49*61 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (14955036220 + 3^22*m) ↔ P (10902221404325 + 3^28*m) :=
    link hp 2578404159260020 38 9 hsrc (Or.inl (by norm_num)) d168 d169 (by norm_num) below
  have e2 : P (32706664212953 + 3^29*m) ↔ P (14955036220 + 3^22*m) :=
    link hp 75453985454635 44 2 hsrc (Or.inr (Or.inl (by norm_num))) d170 d171 (by norm_num) below
  have e3 : P (7947719403747589 + 3^34*m) ↔ P (32706664212953 + 3^29*m) :=
    link hp 2900704679166034 35 11 hsrc (Or.inr (Or.inr (by norm_num))) d172 d173 (by norm_num) below
  have e4 : P (7947719403747589 + 3^34*m) ↔ P (294359977916579 + 3^31*m) :=
    link hp 3097578678386779 24 18 hsrc (Or.inr (Or.inl (by norm_num))) d174 d175 (by norm_num) below
  have e5 : P (10902221404318 + 3^28*m) ↔ P (294359977916579 + 3^31*m) :=
    link hp 34456403450683 8 24 hsrc (Or.inr (Or.inl (by norm_num))) d176 d177 (by norm_num) below
  have L10 := lab_odd hp 22 (61 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(61 + 128*m)) ↔ P (10902221404325 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(61 + 128*m) = 5742733908449 + 2^7*3^23*m by ring]
    exact arm hp d178.1 d178.2 (by norm_num)
  have L20 := lab_odd hp 24 (61 + 128*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(61 + 128*m)) ↔ P (10902221404318 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(61 + 128*m) = 51684605176025 + 2^7*3^25*m by ring]
    exact arm hp d179.1 d179.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm))))).trans L2.symm)

/-- The class `n = 125 mod 128` of height 45: 2 parents link the two labels. -/
theorem cls16 (k m : ℕ) (h : 46 + 162*k = 2^45*(125 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(125 + 128*m)) ↔ P (1 + 2^49*(125 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^49*125 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (7446872543935 + 3^27*m) ↔ P (7446872543939 + 3^27*m) :=
    link hp 2348273369088667 40 7 hsrc (Or.inr (Or.inl (by norm_num))) d180 d181 (by norm_num) below
  have e2 : P (7446872543939 + 3^27*m) ↔ P (67021852895396 + 3^29*m) :=
    link hp 7044820107264244 40 8 hsrc (Or.inl (by norm_num)) d182 d183 (by norm_num) below
  have L10 := lab_odd hp 22 (125 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(125 + 128*m)) ↔ P (7446872543935 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(125 + 128*m) = 11767897353377 + 2^7*3^23*m by ring]
    exact arm hp d184.1 d184.2 (by norm_num)
  have L20 := lab_odd hp 24 (125 + 128*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(125 + 128*m)) ↔ P (67021852895396 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(125 + 128*m) = 105911076180377 + 2^7*3^25*m by ring]
    exact arm hp d185.1 d185.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 99 mod 128` of height 45: 3 parents link the two labels. -/
theorem cls17 (k m : ℕ) (h : 46 + 162*k = 2^45*(99 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(99 + 128*m)) ↔ P (1 + 2^49*(99 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^49*99 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (12898757720836412 + 3^34*m) ↔ P (1965974351599 + 3^26*m) :=
    link hp 2204245935784027 45 4 hsrc (Or.inr (Or.inl (by norm_num))) d186 d187 (by norm_num) below
  have e2 : P (4299585906945476 + 3^33*m) ↔ P (12898757720836412 + 3^34*m) :=
    link hp 5579497524953323 40 8 hsrc (Or.inr (Or.inl (by norm_num))) d188 d189 (by norm_num) below
  have e3 : P (4299585906945476 + 3^33*m) ↔ P (53081307493154 + 3^29*m) :=
    link hp 2120857532614747 18 21 hsrc (Or.inr (Or.inl (by norm_num))) d190 d191 (by norm_num) below
  have L10 := lab_odd hp 22 (99 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(99 + 128*m)) ↔ P (1965974351599 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(99 + 128*m) = 9320174703875 + 2^7*3^23*m by ring]
    exact arm hp d192.1 d192.2 (by norm_num)
  have L20 := lab_odd hp 24 (99 + 128*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(99 + 128*m)) ↔ P (53081307493154 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(99 + 128*m) = 83881572334859 + 2^7*3^25*m by ring]
    exact arm hp d193.1 d193.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 43 mod 128` of height 45: 13 parents link the two labels. -/
theorem cls18 (k m : ℕ) (h : 46 + 162*k = 2^45*(43 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(43 + 128*m)) ↔ P (1 + 2^49*(43 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^49*43 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (284636017235 + 3^25*m) ↔ P (23055517396034 + 3^29*m) :=
    link hp 1940923616331250 27 16 hsrc (Or.inr (Or.inr (by norm_num))) d194 d195 (by norm_num) below
  have e2 : P (1867496909077316 + 3^33*m) ↔ P (284636017235 + 3^25*m) :=
    link hp 2553065999695963 48 3 hsrc (Or.inr (Or.inl (by norm_num))) d196 d197 (by norm_num) below
  have e3 : P (16807472181695852 + 3^35*m) ↔ P (1867496909077316 + 3^33*m) :=
    link hp 2300353915650130 32 13 hsrc (Or.inr (Or.inr (by norm_num))) d198 d199 (by norm_num) below
  have e4 : P (16807472181695852 + 3^35*m) ↔ P (69166552188050 + 3^30*m) :=
    link hp 2456481451917403 21 20 hsrc (Or.inr (Or.inl (by norm_num))) d200 d201 (by norm_num) below
  have e5 : P (69166552188050 + 3^30*m) ↔ P (1867496909077306 + 3^33*m) :=
    link hp 874401844945204 10 26 hsrc (Or.inl (by norm_num)) d202 d203 (by norm_num) below
  have e6 : P (5602490727231926 + 3^34*m) ↔ P (1867496909077306 + 3^33*m) :=
    link hp 2587898155106386 29 15 hsrc (Or.inr (Or.inr (by norm_num))) d204 d205 (by norm_num) below
  have e7 : P (207499656564146 + 3^31*m) ↔ P (5602490727231926 + 3^34*m) :=
    link hp 2456481451917394 21 20 hsrc (Or.inr (Or.inr (by norm_num))) d206 d207 (by norm_num) below
  have e8 : P (16807472181695825 + 3^35*m) ↔ P (207499656564146 + 3^31*m) :=
    link hp 2423418116898898 40 8 hsrc (Or.inr (Or.inr (by norm_num))) d208 d209 (by norm_num) below
  have e9 : P (16807472181695825 + 3^35*m) ↔ P (207499656564148 + 3^31*m) :=
    link hp 2587898155106395 29 15 hsrc (Or.inr (Or.inl (by norm_num))) d210 d211 (by norm_num) below
  have e10 : P (622498969692442 + 3^32*m) ↔ P (207499656564148 + 3^31*m) :=
    link hp 2183539068371035 24 18 hsrc (Or.inr (Or.inl (by norm_num))) d212 d213 (by norm_num) below
  have e11 : P (5602490727231989 + 3^34*m) ↔ P (622498969692442 + 3^32*m) :=
    link hp 1940923616329810 27 16 hsrc (Or.inr (Or.inr (by norm_num))) d214 d215 (by norm_num) below
  have e12 : P (453801748905791540 + 3^38*m) ↔ P (5602490727231989 + 3^34*m) :=
    link hp 1914799499771986 46 4 hsrc (Or.inr (Or.inr (by norm_num))) d216 d217 (by norm_num) below
  have e13 : P (453801748905791540 + 3^38*m) ↔ P (2561724155113 + 3^27*m) :=
    link hp 2044759036133467 35 11 hsrc (Or.inr (Or.inl (by norm_num))) d218 d219 (by norm_num) below
  have L10 := lab_odd hp 22 (43 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(43 + 128*m)) ↔ P (23055517396034 + 3^29*m) := by
    rw [L10, show 2 + 3^23*(43 + 128*m) = 4048156689563 + 2^7*3^23*m by ring]
    exact arm hp d220.1 d220.2 (by norm_num)
  have L20 := lab_odd hp 24 (43 + 128*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(43 + 128*m)) ↔ P (2561724155113 + 3^27*m) := by
    rw [L20, show 2 + 3^25*(43 + 128*m) = 36433410206051 + 2^7*3^25*m by ring]
    exact arm hp d221.1 d221.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8.symm.trans
    (e9.trans
    (e10.symm.trans
    (e11.symm.trans
    (e12.symm.trans
    (e13))))))))))))).trans L2.symm)

/-- The class `n = 107 mod 128` of height 45: 2 parents link the two labels. -/
theorem cls19 (k m : ℕ) (h : 46 + 162*k = 2^45*(107 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(107 + 128*m)) ↔ P (1 + 2^49*(107 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^49*107 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (516336354706139 + 3^31*m) ↔ P (19123568692825 + 3^28*m) :=
    link hp 1786775114612827 43 5 hsrc (Or.inr (Or.inl (by norm_num))) d222 d223 (by norm_num) below
  have e2 : P (516336354706139 + 3^31*m) ↔ P (19123568692820 + 3^28*m) :=
    link hp 1811152560586843 24 17 hsrc (Or.inr (Or.inl (by norm_num))) d224 d225 (by norm_num) below
  have L10 := lab_odd hp 22 (107 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(107 + 128*m)) ↔ P (19123568692825 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(107 + 128*m) = 10073320134491 + 2^7*3^23*m by ring]
    exact arm hp d226.1 d226.2 (by norm_num)
  have L20 := lab_odd hp 24 (107 + 128*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(107 + 128*m)) ↔ P (19123568692820 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(107 + 128*m) = 90659881210403 + 2^7*3^25*m by ring]
    exact arm hp d227.1 d227.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 27 mod 128` of height 45: 6 parents link the two labels. -/
theorem cls20 (k m : ℕ) (h : 46 + 162*k = 2^45*(27 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(27 + 128*m)) ↔ P (1 + 2^49*(27 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^49*27 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2206480754 + 3^21*m) ↔ P (4825573408475 + 3^28*m) :=
    link hp 200385994162420 45 3 hsrc (Or.inl (by norm_num)) d228 d229 (by norm_num) below
  have e2 : P (178724941055 + 3^25*m) ↔ P (2206480754 + 3^21*m) :=
    link hp 6262062316075 40 3 hsrc (Or.inr (Or.inl (by norm_num))) d230 d231 (by norm_num) below
  have e3 : P (1172614338257876 + 3^33*m) ↔ P (178724941055 + 3^25*m) :=
    link hp 1603087953297499 48 3 hsrc (Or.inr (Or.inl (by norm_num))) d232 d233 (by norm_num) below
  have e4 : P (10553529044320919 + 3^35*m) ↔ P (1172614338257876 + 3^33*m) :=
    link hp 1371059415023698 24 18 hsrc (Or.inr (Or.inr (by norm_num))) d234 d235 (by norm_num) below
  have e5 : P (390871446085961 + 3^32*m) ↔ P (10553529044320919 + 3^35*m) :=
    link hp 1352605460594770 43 6 hsrc (Or.inr (Or.inr (by norm_num))) d236 d237 (by norm_num) below
  have e6 : P (390871446085961 + 3^32*m) ↔ P (4825573408469 + 3^28*m) :=
    link hp 1444408272617563 32 13 hsrc (Or.inr (Or.inl (by norm_num))) d238 d239 (by norm_num) below
  have L10 := lab_odd hp 22 (27 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(27 + 128*m)) ↔ P (4825573408475 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(27 + 128*m) = 2541865828331 + 2^7*3^23*m by ring]
    exact arm hp d240.1 d240.2 (by norm_num)
  have L20 := lab_odd hp 24 (27 + 128*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(27 + 128*m)) ↔ P (4825573408469 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(27 + 128*m) = 22876792454963 + 2^7*3^25*m by ring]
    exact arm hp d241.1 d241.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 91 mod 128` of height 45: 2 parents link the two labels. -/
theorem cls21 (k m : ℕ) (h : 46 + 162*k = 2^45*(91 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(91 + 128*m)) ↔ P (1 + 2^49*(91 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^49*91 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (5421323211985 + 3^27*m) ↔ P (1317381540511925 + 3^32*m) :=
    link hp 4868190844748020 32 13 hsrc (Or.inl (by norm_num)) d242 d243 (by norm_num) below
  have e2 : P (1317381540511925 + 3^32*m) ↔ P (48791908907849 + 3^29*m) :=
    link hp 4620978028413163 24 18 hsrc (Or.inr (Or.inl (by norm_num))) d244 d245 (by norm_num) below
  have L10 := lab_odd hp 22 (91 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(91 + 128*m)) ↔ P (5421323211985 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(91 + 128*m) = 8567029273259 + 2^7*3^23*m by ring]
    exact arm hp d246.1 d246.2 (by norm_num)
  have L20 := lab_odd hp 24 (91 + 128*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(91 + 128*m)) ↔ P (48791908907849 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(91 + 128*m) = 77103263459315 + 2^7*3^25*m by ring]
    exact arm hp d247.1 d247.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 35 mod 256` of height 45: 3 parents link the two labels. -/
theorem cls22 (k m : ℕ) (h : 46 + 162*k = 2^45*(35 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(35 + 256*m)) ↔ P (1 + 2^49*(35 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^49*35 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1042562156152 + 3^27*m) ↔ P (9383059405358 + 3^29*m) :=
    link hp 1404285820600564 31 14 hsrc (Or.inl (by norm_num)) d248 d249 (by norm_num) below
  have e2 : P (9383059405358 + 3^29*m) ↔ P (760027811833687 + 3^33*m) :=
    link hp 499865411727307 20 20 hsrc (Or.inr (Or.inl (by norm_num))) d250 d251 (by norm_num) below
  have e3 : P (760027811833687 + 3^33*m) ↔ P (3127686468452 + 3^28*m) :=
    link hp 1558557732372283 47 4 hsrc (Or.inr (Or.inl (by norm_num))) d252 d253 (by norm_num) below
  have L10 := lab_odd hp 22 (35 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(35 + 256*m)) ↔ P (1042562156152 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(35 + 256*m) = 3295011258947 + 2^8*3^23*m by ring]
    exact arm hp d254.1 d254.2 (by norm_num)
  have L20 := lab_odd hp 24 (35 + 256*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(35 + 256*m)) ↔ P (3127686468452 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(35 + 256*m) = 29655101330507 + 2^8*3^25*m by ring]
    exact arm hp d255.1 d255.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 163 mod 256` of height 45: 1 parents link the two labels. -/
theorem cls23 (k m : ℕ) (h : 46 + 162*k = 2^45*(163 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(163 + 256*m)) ↔ P (1 + 2^49*(163 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^49*163 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (14566082695937 + 3^28*m) ↔ P (43698248087798 + 3^29*m) :=
    link hp 9809939518193908 30 15 hsrc (Or.inl (by norm_num)) d256 d257 (by norm_num) below
  have L10 := lab_odd hp 22 (163 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(163 + 256*m)) ↔ P (14566082695937 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(163 + 256*m) = 15345338148803 + 2^8*3^23*m by ring]
    exact arm hp d258.1 d258.2 (by norm_num)
  have L20 := lab_odd hp 24 (163 + 256*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(163 + 256*m)) ↔ P (43698248087798 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(163 + 256*m) = 138108043339211 + 2^8*3^25*m by ring]
    exact arm hp d259.1 d259.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 59 mod 256` of height 45: 4 parents link the two labels. -/
theorem cls24 (k m : ℕ) (h : 46 + 162*k = 2^45*(59 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(59 + 256*m)) ↔ P (1 + 2^49*(59 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^49*59 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1757461920371 + 3^27*m) ↔ P (585820640123 + 3^26*m) :=
    link hp 3550837003516459 30 15 hsrc (Or.inr (Or.inl (by norm_num))) d260 d261 (by norm_num) below
  have e2 : P (142354415549821 + 3^31*m) ↔ P (1757461920371 + 3^27*m) :=
    link hp 2627283034570843 47 4 hsrc (Or.inr (Or.inl (by norm_num))) d262 d263 (by norm_num) below
  have e3 : P (3843569219845166 + 3^34*m) ↔ P (142354415549821 + 3^31*m) :=
    link hp 2493866317971538 39 9 hsrc (Or.inr (Or.inr (by norm_num))) d264 d265 (by norm_num) below
  have e4 : P (3843569219845166 + 3^34*m) ↔ P (15817157283314 + 3^29*m) :=
    link hp 2663127752638555 28 16 hsrc (Or.inr (Or.inl (by norm_num))) d266 d267 (by norm_num) below
  have L10 := lab_odd hp 22 (59 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(59 + 256*m)) ↔ P (585820640123 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(59 + 256*m) = 5554447550795 + 2^8*3^23*m by ring]
    exact arm hp d268.1 d268.2 (by norm_num)
  have L20 := lab_odd hp 24 (59 + 256*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(59 + 256*m)) ↔ P (15817157283314 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(59 + 256*m) = 49990027957139 + 2^8*3^25*m by ring]
    exact arm hp d269.1 d269.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 187 mod 256` of height 45: 2 parents link the two labels. -/
theorem cls25 (k m : ℕ) (h : 46 + 162*k = 2^45*(187 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(187 + 256*m)) ↔ P (1 + 2^49*(187 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^49*187 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (5570260662863 + 3^27*m) ↔ P (12182160069678626 + 3^34*m) :=
    link hp 10003864702943476 33 13 hsrc (Or.inl (by norm_num)) d270 d271 (by norm_num) below
  have e2 : P (12182160069678626 + 3^34*m) ↔ P (150397037897267 + 3^30*m) :=
    link hp 9495855948497131 25 18 hsrc (Or.inr (Or.inl (by norm_num))) d272 d273 (by norm_num) below
  have L10 := lab_odd hp 22 (187 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(187 + 256*m)) ↔ P (5570260662863 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(187 + 256*m) = 17604774440651 + 2^8*3^23*m by ring]
    exact arm hp d274.1 d274.2 (by norm_num)
  have L20 := lab_odd hp 24 (187 + 256*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(187 + 256*m)) ↔ P (150397037897267 + 3^30*m) := by
    rw [L20, show 2 + 3^25*(187 + 256*m) = 158442969965843 + 2^8*3^25*m by ring]
    exact arm hp d275.1 d275.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 123 mod 256` of height 45: 5 parents link the two labels. -/
theorem cls26 (k m : ℕ) (h : 46 + 162*k = 2^45*(123 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(123 + 256*m)) ↔ P (1 + 2^49*(123 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^49*123 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2670954881587316 + 3^33*m) ↔ P (3663861291616 + 3^27*m) :=
    link hp 2738608586883163 46 4 hsrc (Or.inr (Or.inl (by norm_num))) d276 d277 (by norm_num) below
  have e2 : P (2670954881587318 + 3^33*m) ↔ P (2670954881587316 + 3^33*m) :=
    link hp 6932102985548011 41 8 hsrc (Or.inr (Or.inl (by norm_num))) d278 d279 (by norm_num) below
  have e3 : P (2670954881587318 + 3^33*m) ↔ P (8012864644761944 + 3^34*m) :=
    link hp 2467530799054930 30 14 hsrc (Or.inr (Or.inr (by norm_num))) d280 d281 (by norm_num) below
  have e4 : P (8012864644761944 + 3^34*m) ↔ P (890318293862438 + 3^32*m) :=
    link hp 2599538619580498 38 9 hsrc (Or.inr (Or.inr (by norm_num))) d282 d283 (by norm_num) below
  have e5 : P (296772764620814 + 3^31*m) ↔ P (890318293862438 + 3^32*m) :=
    link hp 7026679501996267 22 20 hsrc (Or.inr (Or.inl (by norm_num))) d284 d285 (by norm_num) below
  have L10 := lab_odd hp 22 (123 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(123 + 256*m)) ↔ P (3663861291616 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(123 + 256*m) = 11579610995723 + 2^8*3^23*m by ring]
    exact arm hp d286.1 d286.2 (by norm_num)
  have L20 := lab_odd hp 24 (123 + 256*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(123 + 256*m)) ↔ P (296772764620814 + 3^31*m) := by
    rw [L20, show 2 + 3^25*(123 + 256*m) = 104216498961491 + 2^8*3^25*m by ring]
    exact arm hp d287.1 d287.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm))))).trans L2.symm)

/-- The class `n = 251 mod 256` of height 45: 4 parents link the two labels. -/
theorem cls27 (k m : ℕ) (h : 46 + 162*k = 2^45*(251 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^45*(251 + 256*m)) ↔ P (1 + 2^49*(251 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^49*251 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1816828388288359 + 3^32*m) ↔ P (22429980102329 + 3^28*m) :=
    link hp 5588542726078555 46 4 hsrc (Or.inr (Or.inl (by norm_num))) d288 d289 (by norm_num) below
  have e2 : P (16351455494595239 + 3^34*m) ↔ P (1816828388288359 + 3^32*m) :=
    link hp 14145998775386347 41 8 hsrc (Or.inr (Or.inl (by norm_num))) d290 d291 (by norm_num) below
  have e3 : P (16351455494595239 + 3^34*m) ↔ P (5450485164865076 + 3^33*m) :=
    link hp 5035367728152658 30 14 hsrc (Or.inr (Or.inr (by norm_num))) d292 d293 (by norm_num) below
  have e4 : P (201869820920929 + 3^30*m) ↔ P (5450485164865076 + 3^33*m) :=
    link hp 14338996382122219 22 20 hsrc (Or.inr (Or.inl (by norm_num))) d294 d295 (by norm_num) below
  have L10 := lab_odd hp 22 (251 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(251 + 256*m)) ↔ P (22429980102329 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(251 + 256*m) = 23629937885579 + 2^8*3^23*m by ring]
    exact arm hp d296.1 d296.2 (by norm_num)
  have L20 := lab_odd hp 24 (251 + 256*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(251 + 256*m)) ↔ P (201869820920929 + 3^30*m) := by
    rw [L20, show 2 + 3^25*(251 + 256*m) = 212669440970195 + 2^8*3^25*m by ring]
    exact arm hp d297.1 d297.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm)))).trans L2.symm)

/-- **Row 314 at the original Three wallet, height 45, every physical cofactor.** -/
theorem q314_a45 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^45*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rw [src314 hp k 45 n h]
  rcases (show n % 8 = 7 ∨ n % 16 = 5 ∨ n % 32 = 1 ∨ n % 32 = 9 ∨ n % 32 = 19 ∨ n % 64 = 17 ∨ n % 64 = 49 ∨ n % 64 = 25 ∨ n % 64 = 57 ∨ n % 64 = 13 ∨ n % 64 = 45 ∨ n % 64 = 29 ∨ n % 64 = 3 ∨ n % 64 = 11 ∨ n % 128 = 61 ∨ n % 128 = 125 ∨ n % 128 = 99 ∨ n % 128 = 43 ∨ n % 128 = 107 ∨ n % 128 = 27 ∨ n % 128 = 91 ∨ n % 256 = 35 ∨ n % 256 = 163 ∨ n % 256 = 59 ∨ n % 256 = 187 ∨ n % 256 = 123 ∨ n % 256 = 251 by clear h below hp; omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls1 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls2 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls3 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls4 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 19 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls5 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 17 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls6 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 49 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls7 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 25 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls8 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 57 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls9 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 13 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls10 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 45 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls11 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 29 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls12 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls13 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls14 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 61 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls15 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 125 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls16 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 99 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls17 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 43 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls18 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 107 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls19 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 27 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls20 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 91 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls21 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 35 + 256*m := ⟨n/256, by clear h below hp; omega⟩
    exact cls22 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 163 + 256*m := ⟨n/256, by clear h below hp; omega⟩
    exact cls23 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 59 + 256*m := ⟨n/256, by clear h below hp; omega⟩
    exact cls24 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 187 + 256*m := ⟨n/256, by clear h below hp; omega⟩
    exact cls25 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 123 + 256*m := ⟨n/256, by clear h below hp; omega⟩
    exact cls26 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 251 + 256*m := ⟨n/256, by clear h below hp; omega⟩
    exact cls27 hp k m h below

end CollatzConjecture.ThreeSplit314A45
