import Collatz.Community.Ledger.Ray29SecondStock
import Collatz.Community.Ledger.Row314PositiveFloor

/-! Ray 29: the two bridge tickets idx7 and idx8 of n-8404f666f6.

Both come from book `b4608_1202` (indices 7 and 8) with `q = 2^28`.
They are genuine universal tickets at the original price: for every `t`,
`Floor LowDonors f(t)`, `f(t) % 2304 = 2098`, not `Raised`, and `f(t) < 2^30 B(t)`
with `B(t) = 5004055690642 + 2972033482752 t`.

Labels at depth 31 on the branch `r = 1439908675 mod 2^31` (the 69-bit sample
`85256784123507458883` reduced mod `2^31`): the raw port of each bridge matches port 122
(`pool[60]`, raw), and its `9f-1` port matches port 2103 (`pool[1050]`, `9f-1`).
Port `2i+2` is the raw form of `pool[i]` and `2i+3` is its `9f-1` form, as in n-48fa505d67.
The `9f-1` ports match nothing at depth 30 (checked outside Lean; not stated here).

Either bridge closes the whole branch: `bypass7` / `bypass8` give `Q P (buyer t)` for every
`t ≡ 1439908675 mod 2^31` from the original-price funding hypothesis of `Ray29SecondPool.wallet`,
through a 10-link walk (nine landed pool tickets plus one bridge) certified by `check`. -/
namespace CollatzConjecture.Ray29BridgeTickets
open NativeUpperPathAPI Ray29SecondPool
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

noncomputable section

def f7 : Form := ⟨3184037856345506505778,1891079497931380752384,58⟩
def f8 : Form := ⟨943418624102372298034,560319851238927630336,61⟩

def e7 : Entry := I .b4608_1202Path 7 f7.a f7.s f7.e
def e8 : Entry := I .b4608_1202Path 8 f8.a f8.s f8.e

theorem e7_test : e7.test = true := by decide +kernel
theorem e8_test : e8.test = true := by decide +kernel

/-- Bridge idx7 is a universal ticket below `2^30 B(t)`. -/
theorem ready7 : Ready 3184037856345506505778 1891079497931380752384 := e7.pay e7_test
/-- Bridge idx8 is a universal ticket below `2^30 B(t)`. -/
theorem ready8 : Ready 943418624102372298034 560319851238927630336 := e8.pay e8_test

theorem ticket7 (t : ℕ) : Row314PositiveFloor.Ticket (3184037856345506505778+1891079497931380752384*t) ∧
    3184037856345506505778+1891079497931380752384*t < 2^30*(5004055690642+2972033482752*t) := by
  obtain ⟨fl,five,nr,lt⟩ := ready7 t
  exact ⟨⟨five,nr,fl⟩,lt⟩

theorem ticket8 (t : ℕ) : Row314PositiveFloor.Ticket (943418624102372298034+560319851238927630336*t) ∧
    943418624102372298034+560319851238927630336*t < 2^30*(5004055690642+2972033482752*t) := by
  obtain ⟨fl,five,nr,lt⟩ := ready8 t
  exact ⟨⟨five,nr,fl⟩,lt⟩

/-- Port 122 (raw `pool[60]`), port 115 (`9f-1` of `pool[56]`), port 2103 (`9f-1` of `pool[1050]`). -/
def p60 : Form := ⟨1886837248204744598578,1120639702477855260672,62⟩
def p56 : Form := ⟨199002366021594156850,118192468620711297024,54⟩
def p1050 : Form := ⟨8404891999639773490,4991874990165983232,32⟩

theorem pool60 : pool[60]!.a=p60.a ∧ pool[60]!.s=p60.s ∧ pool[60]!.e=p60.e := by decide +kernel
theorem pool56 : pool[56]!.a=p56.a ∧ pool[56]!.s=p56.s ∧ pool[56]!.e=p56.e := by decide +kernel
theorem pool1050 : pool[1050]!.a=p1050.a ∧ pool[1050]!.s=p1050.s ∧ pool[1050]!.e=p1050.e := by
  decide +kernel

def r31 : ℕ := 1439908675

theorem raw7 : Match r31 31 f7 p60 := by decide +kernel
theorem raw8 : Match r31 31 f8 p60 := by decide +kernel
theorem raw7' : Match r31 31 f7 (upper p56) := by decide +kernel
theorem raw8' : Match r31 31 f8 (upper p56) := by decide +kernel
theorem up7 : Match r31 31 (upper f7) (upper p1050) := by decide +kernel
theorem up8 : Match r31 31 (upper f8) (upper p1050) := by decide +kernel

/-- Label transfer on the depth-31 branch, for any shortcut-invariant `P`. -/
theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    (P (value f7 (r31+2^31*z)) ↔ P (value p60 (r31+2^31*z))) ∧
    (P (value f8 (r31+2^31*z)) ↔ P (value p60 (r31+2^31*z))) ∧
    (P (value (upper f7) (r31+2^31*z)) ↔ P (value (upper p1050) (r31+2^31*z))) ∧
    (P (value (upper f8) (r31+2^31*z)) ↔ P (value (upper p1050) (r31+2^31*z))) :=
  ⟨agree inv raw7 z, agree inv raw8 z, agree inv up7 z, agree inv up8 z⟩

/-- The walk `B → … → 9B-1` at depth 31: pool entries 774, 178, 175, 173, 855, 1019, 1050,
the bridge, then 56 and 150. -/
def book7 : List Entry := [
I .b124416_8370Path 1 559062888577992055090 332041393326771929088 65,
I .b4608_2738Path 5 3685229000395996978 2188749418902061056 53,
I .b4608_2738Path 4 4533522650924650534450 2692572175765579235328 49,
I .b4608_2738Path 3 4776056784513212085298 2836619246897071128576 57,
I .b41472_34660Path 14 78618218675097083698 46693320936577302528 59,
I .b41472_40420Path 0 6640902320703031090 3944197523094110208 38,
I .b41472_40420Path 6 8404891999639773490 4991874990165983232 32,
e7,
I .b4608_1202Path 4 199002366021594156850 118192468620711297024 54,
I .b4608_1202Path 21 8735357630577521458 5188146770730811392 59]
def book8 : List Entry := [
I .b124416_8370Path 1 559062888577992055090 332041393326771929088 65,
I .b4608_2738Path 5 3685229000395996978 2188749418902061056 53,
I .b4608_2738Path 4 4533522650924650534450 2692572175765579235328 49,
I .b4608_2738Path 3 4776056784513212085298 2836619246897071128576 57,
I .b41472_34660Path 14 78618218675097083698 46693320936577302528 59,
I .b41472_40420Path 0 6640902320703031090 3944197523094110208 38,
I .b41472_40420Path 6 8404891999639773490 4991874990165983232 32,
e8,
I .b4608_1202Path 4 199002366021594156850 118192468620711297024 54,
I .b4608_1202Path 21 8735357630577521458 5188146770730811392 59]
def menu7 := (book7.map Entry.form).toArray
def menu8 := (book8.map Entry.form).toArray
def walk : List ℕ := [0, 2, 5, 6, 8, 10, 12, 15, 17, 19]

theorem book7_ok : book7.all Entry.test = true := by decide +kernel
theorem book8_ok : book8.all Entry.test = true := by decide +kernel
theorem walk7_ok : check menu7 r31 31 (upper start) start walk = true := by decide +kernel
theorem walk8_ok : check menu8 r31 31 (upper start) start walk = true := by decide +kernel

/-- Bridge idx7 pays the ray-29 buyer on the whole class `t ≡ r31 mod 2^31`. -/
theorem bypass7 {t : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ c, Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧
      c<2^30*buyer t → Q P c)
    (hit : t%2^31=r31) : Q P (buyer t) := by
  have a := chain inv walk7_ok (t/2^31)
  have eq : r31+2^31*(t/2^31)=t := by rw [← hit]; exact Nat.mod_add_div _ _
  rw [eq] at a
  have y := a (walletAux book7 book7_ok t fund)
  rw [upper_value (by decide : 0 < start.a)] at y
  exact y

/-- Bridge idx8 alone also pays the same class (same walk, bridge idx8 in slot 7). -/
theorem bypass8 {t : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ c, Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧
      c<2^30*buyer t → Q P c)
    (hit : t%2^31=r31) : Q P (buyer t) := by
  have a := chain inv walk8_ok (t/2^31)
  have eq : r31+2^31*(t/2^31)=t := by rw [← hit]; exact Nat.mod_add_div _ _
  rw [eq] at a
  have y := a (walletAux book8 book8_ok t fund)
  rw [upper_value (by decide : 0 < start.a)] at y
  exact y

end
#print axioms ticket7
#print axioms ticket8
#print axioms labels
#print axioms pool1050
#print axioms bypass7
#print axioms bypass8
end CollatzConjecture.Ray29BridgeTickets
