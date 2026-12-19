import Collatz.Community.Ledger.UniversalAffineMerger
import Collatz.Ledger.OddMergerObstruction

/-! # Explicit upper-arm mergers on the family h = 679 + 1024 s, helper 143 + 216 s

For the companion-five callers `parent h = 82 + 288 h`, `h = 679 + 1024 s`, and the smaller
helper index `143 + 216 s`, the lower arms meet for every `s` (clocks 11 and 4).  Here the
upper arms `9 * parent h - 1` and `9 * parent helper - 1` are shown to meet, with explicit
clocks and explicit common value, on the five classes
`s = 4+8t, 14+16t, 10+32t, 1+64t, 50+64t` (one quarter of all `s`, no threshold).  Each class
is then `Row314CommonRank.Paid` at any `ThreeRow314Price.weight L price mult` whose price does
not rise from the caller to the helper. -/

namespace CollatzConjecture.Row314Family679UpperArms
open Function
open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
open Row314CompFiveTwinAutomaton (comp5_paid_same_fee)

private theorem land (t : ℕ) {i a s u e m : ℕ} (stride : s = 2^i*u)
    (base : shortcutStep^[i] a = e) (slope : shortcutSlope i a*u = m) :
    shortcutStep^[i] (a+s*t) = e+m*t := by
  rw [stride, Nat.mul_assoc, shortcutIterate_add_pow, ← Nat.mul_assoc, base, slope]

/-- The lower arms meet on the whole family, clocks 11 and 4. -/
theorem lower (s : ℕ) :
    shortcutStep^[11] (parent (679+1024*s)) = shortcutStep^[4] (parent (143+216*s)) := by
  have a : parent (679+1024*s) = 195634+2^11*(144*s) := by
    unfold Row314CommonRank.parent; omega
  have b : parent (143+216*s) = 41266+2^4*(3888*s) := by
    unfold Row314CommonRank.parent; omega
  rw [a, b, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[11] 195634 = 23213 by decide +kernel,
    show shortcutStep^[4] 41266 = 23213 by decide +kernel,
    show shortcutSlope 11 195634 = 243 by decide +kernel,
    show shortcutSlope 4 41266 = 9 by decide +kernel]
  omega


/-- Class `s = 4+8t`: the upper arm of the caller, clock 18. -/
theorem caller_one (t : ℕ) :
    shortcutStep^[18] (9*parent (4775+8192*t)-1) = 309788+531441*t := by
  have a : 9*parent (4775+8192*t)-1 = 12377537+21233664*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=81) (by decide) (by decide +kernel) (by decide +kernel)

/-- Class `s = 4+8t`: the upper arm of the helper, clock 11. -/
theorem helper_one (t : ℕ) :
    shortcutStep^[11] (9*parent (1007+1728*t)-1) = 309788+531441*t := by
  have a : 9*parent (1007+1728*t)-1 = 2610881+4478976*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=2187) (by decide) (by decide +kernel) (by decide +kernel)

theorem upper_one (t : ℕ) :
    shortcutStep^[18] (9*parent (4775+8192*t)-1) =
      shortcutStep^[11] (9*parent (1007+1728*t)-1) := by
  rw [caller_one, helper_one]

theorem paid_one {L mult : ℕ} {price : ℕ → ℕ} (t : ℕ)
    (le : price (parent (1007+1728*t)) ≤ price (parent (4775+8192*t)))
    (pos : 0 < price (parent (4775+8192*t))) :
    Paid (ThreeRow314Price.weight L price mult) (4775+8192*t) := by
  have lo := lower (4+8*t)
  rw [show 679+1024*(4+8*t) = 4775+8192*t by omega,
    show 143+216*(4+8*t) = 1007+1728*t by omega] at lo
  exact comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, lo⟩ ⟨18, 11, upper_one t⟩


/-- Class `s = 14+16t`: the upper arm of the caller, clock 19. -/
theorem caller_two (t : ℕ) :
    shortcutStep^[19] (9*parent (15015+16384*t)-1) = 1461134+1594323*t := by
  have a : 9*parent (15015+16384*t)-1 = 38919617+42467328*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=81) (by decide) (by decide +kernel) (by decide +kernel)

/-- Class `s = 14+16t`: the upper arm of the helper, clock 12. -/
theorem helper_two (t : ℕ) :
    shortcutStep^[12] (9*parent (3167+3456*t)-1) = 1461134+1594323*t := by
  have a : 9*parent (3167+3456*t)-1 = 8209601+8957952*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=2187) (by decide) (by decide +kernel) (by decide +kernel)

theorem upper_two (t : ℕ) :
    shortcutStep^[19] (9*parent (15015+16384*t)-1) =
      shortcutStep^[12] (9*parent (3167+3456*t)-1) := by
  rw [caller_two, helper_two]

theorem paid_two {L mult : ℕ} {price : ℕ → ℕ} (t : ℕ)
    (le : price (parent (3167+3456*t)) ≤ price (parent (15015+16384*t)))
    (pos : 0 < price (parent (15015+16384*t))) :
    Paid (ThreeRow314Price.weight L price mult) (15015+16384*t) := by
  have lo := lower (14+16*t)
  rw [show 679+1024*(14+16*t) = 15015+16384*t by omega,
    show 143+216*(14+16*t) = 3167+3456*t by omega] at lo
  exact comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, lo⟩ ⟨19, 12, upper_two t⟩


/-- Class `s = 10+32t`: the upper arm of the caller, clock 20. -/
theorem caller_three (t : ℕ) :
    shortcutStep^[20] (9*parent (10919+32768*t)-1) = 1593830+4782969*t := by
  have a : 9*parent (10919+32768*t)-1 = 28302785+84934656*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=81) (by decide) (by decide +kernel) (by decide +kernel)

/-- Class `s = 10+32t`: the upper arm of the helper, clock 13. -/
theorem helper_three (t : ℕ) :
    shortcutStep^[13] (9*parent (2303+6912*t)-1) = 1593830+4782969*t := by
  have a : 9*parent (2303+6912*t)-1 = 5970113+17915904*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=2187) (by decide) (by decide +kernel) (by decide +kernel)

theorem upper_three (t : ℕ) :
    shortcutStep^[20] (9*parent (10919+32768*t)-1) =
      shortcutStep^[13] (9*parent (2303+6912*t)-1) := by
  rw [caller_three, helper_three]

theorem paid_three {L mult : ℕ} {price : ℕ → ℕ} (t : ℕ)
    (le : price (parent (2303+6912*t)) ≤ price (parent (10919+32768*t)))
    (pos : 0 < price (parent (10919+32768*t))) :
    Paid (ThreeRow314Price.weight L price mult) (10919+32768*t) := by
  have lo := lower (10+32*t)
  rw [show 679+1024*(10+32*t) = 10919+32768*t by omega,
    show 143+216*(10+32*t) = 2303+6912*t by omega] at lo
  exact comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, lo⟩ ⟨20, 13, upper_three t⟩


/-- Class `s = 1+64t`: the upper arm of the caller, clock 21. -/
theorem caller_four (t : ℕ) :
    shortcutStep^[21] (9*parent (1703+65536*t)-1) = 124310+4782969*t := by
  have a : 9*parent (1703+65536*t)-1 = 4414913+169869312*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=81) (by decide) (by decide +kernel) (by decide +kernel)

/-- Class `s = 1+64t`: the upper arm of the helper, clock 14. -/
theorem helper_four (t : ℕ) :
    shortcutStep^[14] (9*parent (359+13824*t)-1) = 124310+4782969*t := by
  have a : 9*parent (359+13824*t)-1 = 931265+35831808*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=2187) (by decide) (by decide +kernel) (by decide +kernel)

theorem upper_four (t : ℕ) :
    shortcutStep^[21] (9*parent (1703+65536*t)-1) =
      shortcutStep^[14] (9*parent (359+13824*t)-1) := by
  rw [caller_four, helper_four]

theorem paid_four {L mult : ℕ} {price : ℕ → ℕ} (t : ℕ)
    (le : price (parent (359+13824*t)) ≤ price (parent (1703+65536*t)))
    (pos : 0 < price (parent (1703+65536*t))) :
    Paid (ThreeRow314Price.weight L price mult) (1703+65536*t) := by
  have lo := lower (1+64*t)
  rw [show 679+1024*(1+64*t) = 1703+65536*t by omega,
    show 143+216*(1+64*t) = 359+13824*t by omega] at lo
  exact comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, lo⟩ ⟨21, 14, upper_four t⟩


/-- Class `s = 50+64t`: the upper arm of the caller, clock 21. -/
theorem caller_five (t : ℕ) :
    shortcutStep^[21] (9*parent (51879+65536*t)-1) = 11358812+14348907*t := by
  have a : 9*parent (51879+65536*t)-1 = 134471105+169869312*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=81) (by decide) (by decide +kernel) (by decide +kernel)

/-- Class `s = 50+64t`: the upper arm of the helper, clock 14. -/
theorem helper_five (t : ℕ) :
    shortcutStep^[14] (9*parent (10943+13824*t)-1) = 11358812+14348907*t := by
  have a : 9*parent (10943+13824*t)-1 = 28364993+35831808*t := by
    unfold Row314CommonRank.parent; omega
  rw [a]
  exact land t (u:=2187) (by decide) (by decide +kernel) (by decide +kernel)

theorem upper_five (t : ℕ) :
    shortcutStep^[21] (9*parent (51879+65536*t)-1) =
      shortcutStep^[14] (9*parent (10943+13824*t)-1) := by
  rw [caller_five, helper_five]

theorem paid_five {L mult : ℕ} {price : ℕ → ℕ} (t : ℕ)
    (le : price (parent (10943+13824*t)) ≤ price (parent (51879+65536*t)))
    (pos : 0 < price (parent (51879+65536*t))) :
    Paid (ThreeRow314Price.weight L price mult) (51879+65536*t) := by
  have lo := lower (50+64*t)
  rw [show 679+1024*(50+64*t) = 51879+65536*t by omega,
    show 143+216*(50+64*t) = 10943+13824*t by omega] at lo
  exact comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, lo⟩ ⟨21, 14, upper_five t⟩


/-- One quarter of the family at once: the five classes in terms of `s`. -/
theorem paid_quarter {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (cls : s % 8 = 4 ∨ s % 16 = 14 ∨ s % 32 = 10 ∨ s % 64 = 1 ∨ s % 64 = 50)
    (le : price (parent (143+216*s)) ≤ price (parent (679+1024*s)))
    (pos : 0 < price (parent (679+1024*s))) :
    Paid (ThreeRow314Price.weight L price mult) (679+1024*s) := by
  rcases cls with c | c | c | c | c
  · have hs : s = 4+8*(s/8) := by omega
    have eh : 679+1024*s = 4775+8192*(s/8) := by omega
    have ec : 143+216*s = 1007+1728*(s/8) := by omega
    rw [eh]
    rw [eh, ec] at le
    rw [eh] at pos
    exact paid_one (s/8) le pos
  · have hs : s = 14+16*(s/16) := by omega
    have eh : 679+1024*s = 15015+16384*(s/16) := by omega
    have ec : 143+216*s = 3167+3456*(s/16) := by omega
    rw [eh]
    rw [eh, ec] at le
    rw [eh] at pos
    exact paid_two (s/16) le pos
  · have hs : s = 10+32*(s/32) := by omega
    have eh : 679+1024*s = 10919+32768*(s/32) := by omega
    have ec : 143+216*s = 2303+6912*(s/32) := by omega
    rw [eh]
    rw [eh, ec] at le
    rw [eh] at pos
    exact paid_three (s/32) le pos
  · have hs : s = 1+64*(s/64) := by omega
    have eh : 679+1024*s = 1703+65536*(s/64) := by omega
    have ec : 143+216*s = 359+13824*(s/64) := by omega
    rw [eh]
    rw [eh, ec] at le
    rw [eh] at pos
    exact paid_four (s/64) le pos
  · have hs : s = 50+64*(s/64) := by omega
    have eh : 679+1024*s = 51879+65536*(s/64) := by omega
    have ec : 143+216*s = 10943+13824*(s/64) := by omega
    rw [eh]
    rw [eh, ec] at le
    rw [eh] at pos
    exact paid_five (s/64) le pos

#print axioms lower
#print axioms paid_quarter
#print axioms caller_one
#print axioms helper_one
#print axioms paid_one
#print axioms caller_two
#print axioms helper_two
#print axioms paid_two
#print axioms caller_three
#print axioms helper_three
#print axioms paid_three
#print axioms caller_four
#print axioms helper_four
#print axioms paid_four
#print axioms caller_five
#print axioms helper_five
#print axioms paid_five

end CollatzConjecture.Row314Family679UpperArms
