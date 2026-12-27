import Collatz.Community.Ledger.PureBelowQuarterCatalogue
import Collatz.Community.Ledger.PurePackedSteps

namespace CollatzConjecture.PureJointTerminalHalving887
open Function TriplingNineStackedThree PureBelowQuarterCatalogue
open private physical from Collatz.Community.Ledger.PureBelowQuarterCatalogue

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1000

def entry : Entry :=
  ⟨9657523770686575663635793014401326944859704900760393889571585450171399482996015715943887641977236007985398238568613710014234806305309,
    39382396351895035008579888883447845624155402800444343357275122628922564470175652844652000353769540316516670750180478065584868083892224,
    16324473848022016341311476, 18864974482835913207447552,
    18388875478858654225051, 21250649172913403461632, 38, 5, 37, 4, true, 1⟩

def grade (v : ℕ) : ℕ := entry.first + entry.period * v
def buyer (v : ℕ) : ℕ := 2^(812+66*grade v)-12
def lower (v : ℕ) : ℕ := (3^(808+66*grade v)-1)/8
def upper (v : ℕ) : ℕ := (3^(518+42*grade v)-49)/8

theorem valid : Valid entry := by decide +kernel

private theorem threePhase (b d v r : ℕ) (bound : r<2^404)
    (start : Nat.powMod 3 b (2^404)=r)
    (jump : Nat.powMod 3 d (2^404)=1) :
    (3^(b+d*v))%(2^404)=r := by
  have h₁ : Nat.ModEq (2^404) (3^b) r := by
    change 3^b%(2^404)=r%(2^404)
    rw [←Nat.powMod_def, start, Nat.mod_eq_of_lt bound]
  have h₂ : Nat.ModEq (2^404) (3^d) 1 := by
    change 3^d%(2^404)=1%(2^404)
    rw [←Nat.powMod_def, jump, Nat.mod_eq_of_lt (by decide : 1 < (2:ℕ)^404)]
  have h := h₁.mul (h₂.pow v)
  change (3^b*(3^d)^v)%(2^404)=(r*1^v)%(2^404) at h
  rw [←pow_mul, ←pow_add, one_pow, mul_one] at h
  exact h.trans (Nat.mod_eq_of_lt bound)

theorem lowerMod (v : ℕ) : lower v % (2^401)=2040202153996114458458945609452663044092501765802768764472201138167461319544633873028553097529414132338019124818233520785 := by
  let x : ℕ := 3^(808+66*grade v)
  have h : x % (2^404)=16321617231968915667671564875621304352740014126422150115777609105339690556357070984228424780235313058704152998545868166281 := by
    change 3^(808+66*(entry.first+entry.period*v))%(2^404)=_
    rw [show 808+66*(entry.first+entry.period*v) =
      808+66*entry.first+(66*entry.period)*v by ring]
    exact threePhase _ _ v _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have split := Nat.mod_add_div x (2^404)
  rw [h] at split
  change ((x-1)/8)%(2^401)=_
  omega

theorem upperMod (v : ℕ) : upper v % (2^401)=3525235671757904906953666080535906214668709408865156457888223268474363061004539307157510409227527682119714917313134800654 := by
  let x : ℕ := 3^(518+42*grade v)
  have h : x % (2^404)=28201885374063239255629328644287249717349675270921251663105786147794904488036314457260083273820221456957719338505078405281 := by
    change 3^(518+42*(entry.first+entry.period*v))%(2^404)=_
    rw [show 518+42*(entry.first+entry.period*v) =
      518+42*entry.first+(42*entry.period)*v by ring]
    exact threePhase _ _ v _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have split := Nat.mod_add_div x (2^404)
  rw [h] at split
  change ((x-49)/8)%(2^401)=_
  omega

private theorem terminalPhase {x r : ℕ} (phase : x % (2^401) = r)
    (small : (shortcutStep^[144] r) % (2^257) = 2^256) :
    (shortcutStep^[144] x) % (2^257) = 2^256 := by
  let q := x / (2^401)
  have split := Nat.mod_add_div x (2^401)
  rw [phase] at split
  change r + 2^401 * q = x at split
  have atClock : r + 2^144 * (2^257*q) = x := by
    rw [← Nat.mul_assoc, ← pow_add]
    exact split
  have affine := shortcutIterate_add_pow 144 r (2^257*q)
  rw [atClock] at affine
  have multiple : (2:ℕ)^257 ∣ shortcutSlope 144 r * (2^257*q) := by
    refine ⟨shortcutSlope 144 r*q, ?_⟩
    ring
  rw [affine, Nat.add_mod, Nat.mod_eq_zero_of_dvd multiple, Nat.add_zero, Nat.mod_mod]
  exact small

/-- Both arms undergo exactly 256 halvings from their clock-144 values. -/
theorem simultaneousHalving (v : ℕ) :
    (shortcutStep^[144] (lower v)) % (2^257) = 2^256 ∧
    (shortcutStep^[144] (upper v)) % (2^257) = 2^256 := by
  exact ⟨terminalPhase (lowerMod v) (by decide +kernel),
    terminalPhase (upperMod v) (by decide +kernel)⟩

private theorem squeeze {x r : ℕ} (phase : x % (2^401) = r)
    (large : 2^812 ≤ x)
    (head : (3*2^285) * (shortcutStep^[400] r) < 2^812)
    (slope : (3*2^285) * shortcutSlope 400 r ≤ 2*2^400) :
    2^285 * (shortcutStep^[400] x) < x := by
  let q := x / (2^401)
  have split := Nat.mod_add_div x (2^401)
  rw [phase] at split
  change r + 2^401 * q = x at split
  have atClock : r + 2^400 * (2*q) = x := by
    rw [← Nat.mul_assoc, ← pow_succ]
    exact split
  have cap : 2^400 * (2*q) ≤ x := by
    rw [← atClock]
    exact Nat.le_add_left _ _
  have affine := shortcutIterate_add_pow 400 r (2*q)
  rw [atClock] at affine
  have bias := head.trans_le large
  have tail := Nat.mul_le_mul_right (2*q) slope
  have triple : (3*2^285) * (shortcutStep^[400] x) < 3*x := calc
    _ = (3*2^285) * (shortcutStep^[400] r) + ((3*2^285) * shortcutSlope 400 r)*(2*q) := by
      rw [affine, Nat.mul_add, ← Nat.mul_assoc]
    _ < x+(2*2^400)*(2*q) := Nat.add_lt_add_of_lt_of_le bias tail
    _ = x+2*(2^400*(2*q)) := by rw [Nat.mul_assoc]
    _ ≤ x+2*x := Nat.add_le_add_left (Nat.mul_le_mul_left 2 cap) x
    _ = 3*x := by omega
  rw [Nat.mul_assoc] at triple
  omega

theorem shrink (v : ℕ) :
    2^285 * (shortcutStep^[400] (lower v)) < lower v ∧
    2^285 * (shortcutStep^[400] (upper v)) < upper v := by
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
#print axioms simultaneousHalving
#print axioms shrink
#print axioms witness
#print axioms purchases
end CollatzConjecture.PureJointTerminalHalving887
