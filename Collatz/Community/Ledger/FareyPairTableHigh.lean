import Mathlib
import Collatz.Community.Ledger.FareyPairTable
import Collatz.Community.Ledger.CycleCertificate

/-! # Farey pairs of `log₂ 3` at the levels `2^76 … 2^115`

`FareyPairTable` lists the pair of (semi)convergents `p'/q' < log₂ 3 < log₂ (3 + 2^(-J)) < p/q`
with `p q' - p' q = 1` at each level `2^J` where it changes, up to `2^72`. This file continues
the list: `pairJ` below is the pair that first passes at `m = 2^J`, for every change between
`2^73` and `2^119` (`FareyPairTwoPow120` has the next one). Both power comparisons of each row
are `PowerCompare` checks; the rows are arithmetic facts with no hypothesis on Collatz orbits.

A row at level `J` applies to every `m ≥ 2^J` (`FareyPair.mono`): a shortcut cycle with all points
`≥ m` has at least `q + q'` odd steps and period at least `p + p'` (`CycleMinimumBelow`), and
under the hypothesis that every start up to `2^J'`, `J ≤ J'`, reaches `1` it gives the
`CycleCertificate.Certificate (2^J') (q + q') (p + p' - 1)` (`certificate`, `certificate_of_le`;
`certificate_of_lt` for the hypothesis "every start below `2^J'`", as in `verified_two_pow_71`).

| level | odd steps `q + q'` | shortcut period `p + p'` |
|---|---|---|
| `2^76` | `890638885193` | `1411629234715` |
| `2^79` | `1643749725074` | `2605281674813` |
| `2^80` | `2396860564955` | `3798934114911` |
| `2^81` | `3149971404836` | `4992586555009` |
| `2^82` | `4656193084598` | `7379891435205` |
| `2^83` | `5409303924479` | `8573543875303` |
| `2^85` | `11571718688839` | `18340740190704` |
| `2^88` | `64021008208555` | `101470897268921` |
| `2^91` | `116470297728271` | `184601054347138` |
| `2^92` | `168919587247987` | `267731211425355` |
| `2^93` | `221368876767703` | `350861368503572` |
| `2^94` | `326267455807135` | `517121682660006` |
| `2^95` | `378716745326851` | `600251839738223` |
| `2^96` | `431166034846567` | `683381996816440` |
| `2^97` | `914781359212850` | `1449894150711097` |
| `2^98` | `1398396683579133` | `2216406304605754` |
| `2^99` | `2365627332311699` | `3749430612395068` |
| `2^100` | `3332857981044265` | `5282454920184382` |
| `2^101` | `4300088629776831` | `6815479227973696` |
| `2^102` | `5267319278509397` | `8348503535763010` |
| `2^103` | `5750934602875680` | `9115015689657667` |
| `2^104` | `11985484530117643` | `18996543533209991` |
| `2^105` | `18220034457359606` | `28878071376762315` |
| `2^106` | `24454584384601569` | `38759599220314639` |
| `2^107` | `43158234166327458` | `68404182750971611` |
| `2^108` | `61861883948053347` | `98048766281628583` |
| `2^109` | `86800083657021199` | `137574877655837879` |
| `2^110` | `105503733438747088` | `167219461186494851` |
| `2^111` | `117972833293231014` | `186982516873599499` |
| `2^112` | `124207383220472977` | `196864044717151823` |
| `2^113` | `130441933147714940` | `206745572560704147` |
| `2^115` | `397560349370386783` | `630118245525664765` |
-/

namespace CollatzConjecture.FareyPairTableHigh

open CollatzConjecture FareyPairTable

/-- The certificate of a Farey pair at level `2^J`, given the verification hypothesis `hB`. -/
theorem certificate {J p q p' q' N K : ℕ} (h : FareyPair (2 ^ J) p q p' q')
    (hB : ∀ x, 0 < x → x ≤ 2 ^ J → ReachesOne x) (hN : q + q' = N) (hK : p + p' = K + 1) :
    CycleCertificate.Certificate (2 ^ J) N K :=
  CycleCertificate.Certificate.of_farey hB (Nat.le_succ _) h.det h.low h.num hN hK

/-- A pair found at level `2^J` serves every verification level `2^J'` with `J ≤ J'`. -/
theorem certificate_of_le {J J' p q p' q' N K : ℕ} (hJ : J ≤ J')
    (h : FareyPair (2 ^ J) p q p' q') (hB : ∀ x, 0 < x → x ≤ 2 ^ J' → ReachesOne x)
    (hN : q + q' = N) (hK : p + p' = K + 1) : CycleCertificate.Certificate (2 ^ J') N K :=
  certificate (h.mono (Nat.pow_le_pow_right (by norm_num) hJ)) hB hN hK

/-- The same with the verification hypothesis in the form "every start below `2^J'`". -/
theorem certificate_of_lt {J J' p q p' q' N K : ℕ} (hJ : J ≤ J')
    (h : FareyPair (2 ^ J) p q p' q') (hB : ∀ x, 0 < x → x < 2 ^ J' → ReachesOne x)
    (hN : q + q' = N) (hK : p + p' = K + 1) : CycleCertificate.Certificate (2 ^ J' - 1) N K :=
  CycleCertificate.Certificate.of_farey (m := 2 ^ J)
    (fun x hx hle => hB x hx (by have := Nat.two_pow_pos J'; omega))
    (by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hJ
      have := Nat.two_pow_pos J'
      omega) h.det h.low h.num hN hK

/-- With every start below `2^71` verified, the pair of level `2^68` still applies: a nontrivial
cycle has at least `72057431991` odd steps and shortcut period at least `114208327604`. -/
theorem verified_two_pow_71 (hB : ∀ x, 0 < x → x < 2 ^ 71 → ReachesOne x) :
    CycleCertificate.Certificate (2 ^ 71 - 1) 72057431991 114208327603 :=
  certificate_of_lt (J := 68) (by norm_num) pair68 hB (by norm_num) (by norm_num)

theorem pair76 : FareyPair (2 ^ 76) 217976794617 137528045312
    1193652440098 753110839881 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair79 : FareyPair (2 ^ 79) 1411629234715 890638885193
    1193652440098 753110839881 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair80 : FareyPair (2 ^ 80) 2605281674813 1643749725074
    1193652440098 753110839881 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair81 : FareyPair (2 ^ 81) 3798934114911 2396860564955
    1193652440098 753110839881 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair82 : FareyPair (2 ^ 82) 6186238995107 3903082244717
    1193652440098 753110839881 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair83 : FareyPair (2 ^ 83) 7379891435205 4656193084598
    1193652440098 753110839881 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair85 : FareyPair (2 ^ 85) 8573543875303 5409303924479
    9767196315401 6162414764360 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair88 : FareyPair (2 ^ 88) 18340740190704 11571718688839
    83130157078217 52449289519716 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair91 : FareyPair (2 ^ 91) 101470897268921 64021008208555
    83130157078217 52449289519716 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair92 : FareyPair (2 ^ 92) 184601054347138 116470297728271
    83130157078217 52449289519716 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair93 : FareyPair (2 ^ 93) 267731211425355 168919587247987
    83130157078217 52449289519716 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair94 : FareyPair (2 ^ 94) 433991525581789 273818166287419
    83130157078217 52449289519716 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair95 : FareyPair (2 ^ 95) 517121682660006 326267455807135
    83130157078217 52449289519716 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair96 : FareyPair (2 ^ 96) 600251839738223 378716745326851
    83130157078217 52449289519716 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair97 : FareyPair (2 ^ 97) 683381996816440 431166034846567
    766512153894657 483615324366283 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair98 : FareyPair (2 ^ 98) 1449894150711097 914781359212850
    766512153894657 483615324366283 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair99 : FareyPair (2 ^ 99) 2982918458500411 1882012007945416
    766512153894657 483615324366283 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair100 : FareyPair (2 ^ 100) 4515942766289725 2849242656677982
    766512153894657 483615324366283 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair101 : FareyPair (2 ^ 101) 6048967074079039 3816473305410548
    766512153894657 483615324366283 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair102 : FareyPair (2 ^ 102) 7581991381868353 4783703954143114
    766512153894657 483615324366283 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair103 : FareyPair (2 ^ 103) 8348503535763010 5267319278509397
    766512153894657 483615324366283 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair104 : FareyPair (2 ^ 104) 9115015689657667 5750934602875680
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair105 : FareyPair (2 ^ 105) 18996543533209991 11985484530117643
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair106 : FareyPair (2 ^ 106) 28878071376762315 18220034457359606
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair107 : FareyPair (2 ^ 107) 58522654907419287 36923684239085495
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair108 : FareyPair (2 ^ 108) 88167238438076259 55627334020811384
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair109 : FareyPair (2 ^ 109) 127693349812285555 80565533729779236
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair110 : FareyPair (2 ^ 110) 157337933342942527 99269183511505125
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair111 : FareyPair (2 ^ 111) 177100989030047175 111738283365989051
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair112 : FareyPair (2 ^ 112) 186982516873599499 117972833293231014
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair113 : FareyPair (2 ^ 113) 196864044717151823 124207383220472977
    9881527843552324 6234549927241963 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair115 : FareyPair (2 ^ 115) 206745572560704147 130441933147714940
    423372672964960618 267118416222671843 :=
  FareyPair.of_check (f := 72) (by norm_num) (by decide +kernel) (by decide +kernel)

end CollatzConjecture.FareyPairTableHigh
