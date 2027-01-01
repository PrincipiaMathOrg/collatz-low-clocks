import Collatz.Community.Ledger.PureBelowQuarterCatalogue
import Collatz.Community.Ledger.PurePackedSteps

namespace CollatzConjecture.PureJointGreedy887
open Function TriplingNineStackedThree PureBelowQuarterCatalogue
open private physical from Collatz.Community.Ledger.PureBelowQuarterCatalogue

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1000

def entry : Entry :=
  ⟨75241295014185600784187532989253535719922952648998824463345420712832556061820630037669189844531876536480098629322714405,
    139914378223320436975214025506800814554805621982482731472697148791875194967018291139922327039960024977875259644763439104,
    16324473848022016341311476, 18864974482835913207447552,
    18388875478858654225051, 21250649172913403461632, 38, 5, 37, 4, true, 1⟩

def grade (v : ℕ) : ℕ := entry.first + entry.period * v
def buyer (v : ℕ) : ℕ := 2^(812+66*grade v)-12
def lower (v : ℕ) : ℕ := (3^(808+66*grade v)-1)/8
def upper (v : ℕ) : ℕ := (3^(518+42*grade v)-49)/8

theorem valid : Valid entry := by decide +kernel

private theorem threePhase (b d v r : ℕ) (bound : r<2^356)
    (start : Nat.powMod 3 b (2^356)=r)
    (jump : Nat.powMod 3 d (2^356)=1) :
    (3^(b+d*v))%(2^356)=r := by
  have h₁ : Nat.ModEq (2^356) (3^b) r := by
    change 3^b%(2^356)=r%(2^356)
    rw [←Nat.powMod_def, start, Nat.mod_eq_of_lt bound]
  have h₂ : Nat.ModEq (2^356) (3^d) 1 := by
    change 3^d%(2^356)=1%(2^356)
    rw [←Nat.powMod_def, jump, Nat.mod_eq_of_lt (by decide : 1 < (2:ℕ)^356)]
  have h := h₁.mul (h₂.pow v)
  change (3^b*(3^d)^v)%(2^356)=(r*1^v)%(2^356) at h
  rw [←pow_mul, ←pow_add, one_pow, mul_one] at h
  exact h.trans (Nat.mod_eq_of_lt bound)

theorem lowerMod (v : ℕ) : lower v % (2^353)=12029206794017356507968423376153636073761146853857337688526152745770335333522273978130287796941807203677369 := by
  let x : ℕ := 3^(808+66*grade v)
  have h : x % (2^356)=96233654352138852063747387009229088590089174830858701508209221966162682668178191825042302375534457629418953 := by
    change 3^(808+66*(entry.first+entry.period*v))%(2^356)=_
    rw [show 808+66*(entry.first+entry.period*v) =
      808+66*entry.first+(66*entry.period)*v by ring]
    exact threePhase _ _ v _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have split := Nat.mod_add_div x (2^356)
  rw [h] at split
  change ((x-1)/8)%(2^353)=_
  omega

theorem upperMod (v : ℕ) : upper v % (2^353)=8043849970860454386990332414091474275869992608014275328693780504693965787248679235524683121097024760387606 := by
  let x : ℕ := 3^(518+42*grade v)
  have h : x % (2^356)=64350799766883635095922659312731794206959940864114202629550244037551726297989433884197464968776198083100897 := by
    change 3^(518+42*(entry.first+entry.period*v))%(2^356)=_
    rw [show 518+42*(entry.first+entry.period*v) =
      518+42*entry.first+(42*entry.period)*v by ring]
    exact threePhase _ _ v _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have split := Nat.mod_add_div x (2^356)
  rw [h] at split
  change ((x-49)/8)%(2^353)=_
  omega

private theorem squeeze {x r : ℕ} (phase : x % (2^353) = r)
    (large : 2^812 ≤ x)
    (head : 2^101 * (shortcutStep^[353] r) < 2^812)
    (slope : 2^101 * shortcutSlope 353 r ≤ 2^353) :
    2^100 * (shortcutStep^[353] x) < x := by
  let q := x / (2^353)
  have split := Nat.mod_add_div x (2^353)
  rw [phase] at split
  change r + 2^353 * q = x at split
  have cap : 2^353 * q ≤ x := by
    rw [← split]
    exact Nat.le_add_left _ _
  have affine := shortcutIterate_add_pow 353 r q
  rw [split] at affine
  have bias := head.trans_le large
  have tail := Nat.mul_le_mul_right q slope
  have double : 2^101 * (shortcutStep^[353] x) < x+x := calc
    _ = 2^101 * (shortcutStep^[353] r) + (2^101 * shortcutSlope 353 r)*q := by
      rw [affine, Nat.mul_add, ← Nat.mul_assoc]
    _ < x+2^353*q := Nat.add_lt_add_of_lt_of_le bias tail
    _ ≤ x+x := Nat.add_le_add_left cap x
  rw [show (2:ℕ)^101 = 2*2^100 by decide +kernel, Nat.mul_assoc] at double
  omega

theorem shrink (v : ℕ) :
    2^100 * (shortcutStep^[353] (lower v)) < lower v ∧
    2^100 * (shortcutStep^[353] (upper v)) < upper v := by
  have lo : 2^812 ≤ lower v := by
    have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
      (show 808 ≤ 808+66*grade v by omega)
    have base : (2:ℕ)^812 ≤ (3^808-1)/8 := by decide +kernel
    exact base.trans (Nat.div_le_div_right (Nat.sub_le_sub_right h 1))
  have hi : 2^812 ≤ upper v := by
    have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
      (show 518 ≤ 518+42*grade v by omega)
    have base : (2:ℕ)^812 ≤ (3^518-49)/8 := by decide +kernel
    exact base.trans (Nat.div_le_div_right (Nat.sub_le_sub_right h 49))
  exact ⟨squeeze (lowerMod v) lo (by decide +kernel) (by decide +kernel),
    squeeze (upperMod v) hi (by decide +kernel) (by decide +kernel)⟩

theorem witness (v : ℕ) : ∃ C, 0<C ∧ 887*C<buyer v := by
  obtain ⟨q, eq⟩ := physical (r := entry)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  change buyer v=parent entry q at eq
  refine ⟨donor entry q, ?_, ?_⟩
  · change 0 < 18388875478858654225051 + 21250649172913403461632*q
    omega
  · rw [eq]
    change 887*(18388875478858654225051 + 21250649172913403461632*q) <
      16324473848022016341311476 + 18864974482835913207447552*q
    omega

theorem purchases (v : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (buyer v) →
      (P (buyer v) ↔ P (9*buyer v-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (buyer v) →
      (P (buyer v) ↔ P (9*buyer v-1))) :=
  purchase valid inv v (buyer v) rfl

#print axioms valid
#print axioms lowerMod
#print axioms upperMod
#print axioms shrink
#print axioms witness
#print axioms purchases
end CollatzConjecture.PureJointGreedy887
