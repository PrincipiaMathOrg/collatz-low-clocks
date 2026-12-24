import Mathlib
import Collatz.Community.Ledger.CycleCertificate
import Collatz.Community.Ledger.PowerCompare

/-! # Eliahou's cycle bounds as a function of the verification level

For each level `2^J` below, **conditional on the hypothesis** `hB` that every `0 < x ≤ 2^J` reaches
`1`, a `CycleCertificate.Certificate (2^J) N K`: a nontrivial cycle has at least `N` odd steps
and shortcut period at least `K + 1`, and a `collatzStep` periodic point of period `≤ K + N` is
`1`, `2` or `4` (apply the theorems of `CycleCertificate`). Each entry is one Farey pair
`p'/q' < log₂ 3 < log₂ (3 + 2^(-J)) < p/q` of (semi)convergents of `log₂ 3`
(`FareyCycleCertificate`), with both power comparisons checked by `PowerCompare`. `J` is the
least level at which the pair passes, and `N = q + q'` is the next upper (semi)convergent
denominator, so the table is the full staircase of this method from `2^29` to `2^72`.

| level | odd steps `≥` | shortcut period `≥` | `collatzStep` period `≥` | pair `p/q`, `p'/q'` |
|---|---|---|---|---|
| `2^29` | `47468` | `75235` | `122703` | `24727/15601`, `50508/31867` |
| `2^31` | `79335` | `125743` | `205078` | `75235/47468`, `50508/31867` |
| `2^33` | `190537` | `301994` | `492531` | `125743/79335`, `176251/111202` |
| `2^40` | `10781274` | `17087915` | `27869189` | `301994/190537`, `16785921/10590737` |
| `2^49` | `64497107` | `102225496` | `166722603` | `17087915/10781274`, `85137581/53715833` |
| `2^52` | `118212940` | `187363077` | `305576017` | `102225496/64497107`, `85137581/53715833` |
| `2^53` | `171928773` | `272500658` | `444429431` | `187363077/118212940`, `85137581/53715833` |
| `2^55` | `397573379` | `630138897` | `1027712276` | `272500658/171928773`, `357638239/225644606` |
| `2^61` | `6586818670` | `10439860591` | `17026679261` | `630138897/397573379`, `9809721694/6189245291` |
| `2^68` | `72057431991` | `114208327604` | `186265759595` | `10439860591/6586818670`, `103768467013/65470613321` |
| `2^72` | `137528045312` | `217976794617` | `355504839929` | `114208327604/72057431991`, `103768467013/65470613321` |

No level is asserted here: `hB` is a hypothesis. The ledger's own verification currently reaches
`2^27` (`DescentTwoPow27`); published exhaustive computations cover `2^68`, which gives the
classical `114208327604`. -/

namespace CollatzConjecture.EliahouTable

open CollatzConjecture CycleCertificate

/-- A Farey pair checked by `PowerCompare` at level `m = 2^J`. -/
theorem of_check {J p q p' q' N K f : ℕ} (hB : ∀ x, 0 < x → x ≤ 2 ^ J → ReachesOne x)
    (hdet : p * q' = p' * q + 1) (hlow : PowerCompare.check 2 p' 3 q' f = true)
    (hnum : PowerCompare.check (3 * 2 ^ J + 1) q 2 (p + J * q) f = true)
    (hN : q + q' = N) (hK : p + p' = K + 1) : Certificate (2 ^ J) N K :=
  Certificate.of_farey (m := 2 ^ J) hB (Nat.le_succ _) hdet
    (PowerCompare.pow_lt_pow_of_check hlow)
    (by rw [← pow_mul, ← pow_add]; exact PowerCompare.pow_lt_pow_of_check hnum) hN hK

theorem level29 (hB : ∀ x, 0 < x → x ≤ 2 ^ 29 → ReachesOne x) :
    Certificate (2 ^ 29) 47468 75234 :=
  of_check (p := 24727) (q := 15601) (p' := 50508) (q' := 31867) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level31 (hB : ∀ x, 0 < x → x ≤ 2 ^ 31 → ReachesOne x) :
    Certificate (2 ^ 31) 79335 125742 :=
  of_check (p := 75235) (q := 47468) (p' := 50508) (q' := 31867) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level33 (hB : ∀ x, 0 < x → x ≤ 2 ^ 33 → ReachesOne x) :
    Certificate (2 ^ 33) 190537 301993 :=
  of_check (p := 125743) (q := 79335) (p' := 176251) (q' := 111202) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level40 (hB : ∀ x, 0 < x → x ≤ 2 ^ 40 → ReachesOne x) :
    Certificate (2 ^ 40) 10781274 17087914 :=
  of_check (p := 301994) (q := 190537) (p' := 16785921) (q' := 10590737) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level49 (hB : ∀ x, 0 < x → x ≤ 2 ^ 49 → ReachesOne x) :
    Certificate (2 ^ 49) 64497107 102225495 :=
  of_check (p := 17087915) (q := 10781274) (p' := 85137581) (q' := 53715833) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level52 (hB : ∀ x, 0 < x → x ≤ 2 ^ 52 → ReachesOne x) :
    Certificate (2 ^ 52) 118212940 187363076 :=
  of_check (p := 102225496) (q := 64497107) (p' := 85137581) (q' := 53715833) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level53 (hB : ∀ x, 0 < x → x ≤ 2 ^ 53 → ReachesOne x) :
    Certificate (2 ^ 53) 171928773 272500657 :=
  of_check (p := 187363077) (q := 118212940) (p' := 85137581) (q' := 53715833) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level55 (hB : ∀ x, 0 < x → x ≤ 2 ^ 55 → ReachesOne x) :
    Certificate (2 ^ 55) 397573379 630138896 :=
  of_check (p := 272500658) (q := 171928773) (p' := 357638239) (q' := 225644606) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level61 (hB : ∀ x, 0 < x → x ≤ 2 ^ 61 → ReachesOne x) :
    Certificate (2 ^ 61) 6586818670 10439860590 :=
  of_check (p := 630138897) (q := 397573379) (p' := 9809721694) (q' := 6189245291) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level68 (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x) :
    Certificate (2 ^ 68) 72057431991 114208327603 :=
  of_check (p := 10439860591) (q := 6586818670) (p' := 103768467013) (q' := 65470613321) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem level72 (hB : ∀ x, 0 < x → x ≤ 2 ^ 72 → ReachesOne x) :
    Certificate (2 ^ 72) 137528045312 217976794616 :=
  of_check (p := 114208327604) (q := 72057431991) (p' := 103768467013) (q' := 65470613321) (f := 48) hB
    (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

end CollatzConjecture.EliahouTable
