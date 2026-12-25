import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Axis36OddGate
import Collatz.Community.Ledger.ShortcutBasics

/- B08, gate 4 of b729_521. A three-step transfer of the plus pair
   to an actual Q caller. The original buyer and both helper arms are kept. -/
namespace CollatzConjecture.Axis36ShortReturn
open Function Axis36OddGate
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

def index (t : ℕ) := 489+512*t
def gate (t : ℕ) := 35+64*index t
def donor (t : ℕ) := 213379730002+223154201664*t

theorem arms3 (a : ℕ) :
    shortcutStep^[3] (8*a+2)=3*a+1 ∧
    shortcutStep^[3] (9*(8*a+2)+2)=9*(3*a+1)-1 := by
  rw [show 8*a+2=2*(2*(2*a)+1) by omega]
  have l : shortcutStep^[3] (2*(2*(2*a)+1))=3*a+1 := by
    rw [iterate_succ_apply,shortcutStep_two_mul,iterate_succ_apply,
      shortcutStep_two_mul_add_one,show 3*(2*a)+2=2*(3*a+1) by omega,
      iterate_one,shortcutStep_two_mul]
  refine ⟨l,?_⟩
  rw [show 9*(2*(2*(2*a)+1))+2=2*(2*(2*(9*a+2)+1)) by omega,
      iterate_succ_apply,shortcutStep_two_mul,iterate_succ_apply,shortcutStep_two_mul,
      iterate_one,shortcutStep_two_mul_add_one]
  omega

/-- The original Q(c) is reached before the (3,-1) comparison. -/
theorem transfer (t : ℕ) :
    shortcutStep^[3] (N (index t)) = donor t ∧
    shortcutStep^[3] (9*N (index t)+2) = 9*donor t-1 := by
  let a := 71126576667+74384733888*t
  rw [show N (index t)=8*a+2 by unfold a N index; omega,
    show donor t=3*a+1 by unfold donor a; omega]
  exact arms3 a

theorem smaller (t : ℕ) : donor t < B (gate t) := by
  unfold donor B gate index
  omega

variable {P : ℕ → Prop}

theorem replace (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (h : Helpers P (gate t)) : Agree P (B (gate t)) ↔ Agree P (donor t) := by
  obtain ⟨a,b⟩ := transfer t
  exact (gate35 inv (index t) h).trans (iff_congr
    (invariantLabel_of_iterate_eq inv a) (invariantLabel_of_iterate_eq inv b))

/-- Two further ways to reach a signed (2,1) pair in reverse order. -/
theorem reverse2197 (t : ℕ) :
    let c := 32914 + 294912*t
    let y := 2197 + 19683*t
    shortcutStep^[15] c=9*y+1 ∧ shortcutStep^[15] (9*c-1)=y := by
  intro c y
  rw [show 9*c-1=296225+2^15*(81*t) by unfold c; omega,
      show c=32914+2^15*(9*t) by unfold c; omega,
      shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,
      show shortcutStep^[15] 32914=19774 by rfl,show shortcutStep^[15] 296225=2197 by rfl,
      show shortcutOddCount 15 32914=9 by rfl,show shortcutOddCount 15 296225=5 by rfl]
  unfold y
  omega

theorem reverse5653 (t : ℕ) :
    let c := 254098 + 294912*t
    let y := 5653 + 6561*t
    shortcutStep^[15] c=9*y+1 ∧ shortcutStep^[15] (9*c-1)=y := by
  intro c y
  rw [show 9*c-1=2286881+2^15*(81*t) by unfold c; omega,
      show c=254098+2^15*(9*t) by unfold c; omega,
      shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,
      show shortcutStep^[15] 254098=50878 by rfl,show shortcutStep^[15] 2286881=5653 by rfl,
      show shortcutOddCount 15 254098=8 by rfl,show shortcutOddCount 15 2286881=4 by rfl]
  unfold y
  omega

open Row314CommonRank (Below parent)
open Row314CrossedFloorBatchCriterion (weight)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314RepriceLower (DirectImages)
open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private actual rate Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The remaining source-side price premise, for the buyer only. -/
def Unmarked (b : ℕ) : Prop := ¬ Discounted b

private theorem actual_even {x : ℕ} (one : x%576=82) :
    weight x=rate x*x := by
  obtain ⟨t,rfl⟩ : ∃ t, x=parent (2*t) := ⟨x/576, by unfold parent; omega⟩
  exact actual (live_of_guard (guard_one t))

private theorem shield_rate {x : ℕ} (one : x%576=82) (s : Shield x) :
    rate x ≤ K*2^30 := by
  have ef : fee x=2^30 := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six _ (by omega)]
    exact Row314FlexiblePrice.at_low _ one s
  unfold rate Row314OwnTwoLift.subsetFee
  split
  · exact Nat.mul_pos (Nat.succ_pos _) (by decide : 0 < (2:ℕ)^30)
  · rw [ef]

private theorem ordinary_rate {x : ℕ} (one : x%576=82) (nm : Unmarked x) :
    K*2^30 ≤ rate x := by
  have ef : 2^30 ≤ fee x := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six _ (by omega)]
    unfold Row314FlexiblePrice.price
    rw [if_pos one]
    split
    · exact le_rfl
    · unfold Row314FootRank.factor
      exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold rate Row314OwnTwoLift.subsetFee
  rw [if_neg (show ¬ Discounted x from nm)]
  exact Nat.mul_le_mul_left K ef

/-- The actual original price, even if the helper itself is discounted. -/
theorem cheaper {c b : ℕ} (hc : c%576=82) (hb : b%576=82)
    (sc : Shield c) (nm : Unmarked b) (lt : c < b) : weight c < weight b := by
  rw [actual_even hc,actual_even hb]
  have pos : 0 < K*2^30 := Nat.mul_pos (Nat.succ_pos _) (by decide)
  exact (Nat.mul_le_mul_right c (shield_rate hc sc)).trans_lt
    ((Nat.mul_lt_mul_of_pos_left lt pos).trans_le (Nat.mul_le_mul_right b (ordinary_rate hb nm)))

theorem pay (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (helpers : Helpers P (gate t)) (nm : Unmarked (B (gate t)))
    (below : Below weight P (B (gate t))) (s : Shield (donor t)) :
    Agree P (B (gate t)) := by
  apply (replace inv t helpers).mpr
  apply below (donor t) (by unfold donor; omega) (by unfold donor; omega)
  exact cheaper (by unfold donor; omega) (by unfold B gate index; omega) s nm (smaller t)

/-- Nine progressions in the parameter of v=489+512t. -/
inductive Lane : ℕ → Prop where
  | ray4 (u : ℕ) : Lane (6077929+8388608*u)
  | ray8 (u : ℕ) : Lane (48172014+134217728*u)
  | ray9 (u : ℕ) : Lane (24812009+134217728*u)
  | ray10 (u : ℕ) : Lane (102619625+134217728*u)
  | ray11 (u : ℕ) : Lane (201100270+268435456*u)
  | ray15 (u : ℕ) : Lane (452649193+536870912*u)
  | ray16 (u : ℕ) : Lane (256762089+536870912*u)
  | ray22 (u : ℕ) : Lane (58816993+268435456*u)
  | ray28 (u : ℕ) : Lane (251066849+268435456*u)

theorem Lane.direct {t : ℕ} (h : Lane t) : DirectImages (donor t) := by
  cases h with
  | ray4 u =>
    rw [show donor (6077929+8388608*u)=5086988434+4831838208*(280703853+387420489*u) by unfold donor; omega]
    exact .ray4 (280703853+387420489*u)
  | ray8 u =>
    rw [show donor (48172014+134217728*u)=94931992018+77309411328*(139048885+387420489*u) by unfold donor; omega]
    exact .ray8 (139048885+387420489*u)
  | ray9 u =>
    rw [show donor (24812009+134217728*u)=136744552594+77309411328*(71620053+387420489*u) by unfold donor; omega]
    exact .ray9 (71620053+387420489*u)
  | ray10 u =>
    rw [show donor (102619625+134217728*u)=154156157074+77309411328*(296212326+387420489*u) by unfold donor; omega]
    exact .ray10 (296212326+387420489*u)
  | ray11 u =>
    rw [show donor (201100270+268435456*u)=161728380370+154618822656*(290238727+387420489*u) by unfold donor; omega]
    exact .ray11 (290238727+387420489*u)
  | ray15 u =>
    rw [show donor (452649193+536870912*u)=357017716882+309237645312*(326643831+387420489*u) by unfold donor; omega]
    exact .ray15 (326643831+387420489*u)
  | ray16 u =>
    rw [show donor (256762089+536870912*u)=498764220562+309237645312*(185286428+387420489*u) by unfold donor; omega]
    exact .ray16 (185286428+387420489*u)
  | ray22 u =>
    rw [show donor (58816993+268435456*u)=1761198548626+1391569403904*(9431982+43046721*u) by unfold donor; omega]
    exact .ray22 (9431982+43046721*u)
  | ray28 u =>
    rw [show donor (251066849+268435456*u)=2399057815186+1391569403904*(40261463+43046721*u) by unfold donor; omega]
    exact .ray28 (40261463+43046721*u)

/-- On these progressions the helper is in the actual Shield by construction.
    Neither an additional helper price nor a proof of the terminal pair is
    required. The three original gate hypotheses and buyer status remain. -/
theorem pay_nine (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ} (h : Lane t)
    (helpers : Helpers P (gate t)) (nm : Unmarked (B (gate t)))
    (below : Below weight P (B (gate t))) : Agree P (B (gate t)) :=
  pay inv t helpers nm below (Row314CarrySixShield.direct h.direct)

#print axioms transfer
#print axioms replace
#print axioms reverse2197
#print axioms reverse5653
#print axioms cheaper
#print axioms Lane.direct
#print axioms pay_nine
end CollatzConjecture.Axis36ShortReturn
