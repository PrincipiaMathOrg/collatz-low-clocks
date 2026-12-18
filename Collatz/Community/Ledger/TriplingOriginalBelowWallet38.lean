import Mathlib
import Collatz.Community.Ledger.TriplingClockTwoNineVerified

namespace PrincipiaOneFamily.OriginalBelowWallet38

/-- The identity-rank interval is only a local gate consumer.  Its synthetic
parent is a numeric wallet, not an extra global tripling assumption. -/
def IdentityInterval (P : ℕ → Prop) : Prop :=
  ∀ C n : ℕ, 0<n → 38*n<C →
    (∀ c : ℕ, 0<c → c%9=1 → c<C → (P c ↔ P (9*c-1))) → (P n ↔ P 1)

theorem low_of_original_budget {P : ℕ → Prop} {V : ℕ → ℕ} {L B n : ℕ}
    (interval : IdentityInterval P) (dominated : ∀ c, V c ≤ L*c)
    (original : ∀ c : ℕ, 0<c → c%9=1 → V c<V B → (P c ↔ P (9*c-1)))
    (positive : 0<n) (small : 38*L*n<V B) : P n ↔ P 1 := by
  apply interval (38*n+1) n positive (by omega)
  intro c hc admitted affordable
  apply original c hc admitted
  have cn : c≤38*n := by omega
  calc
    V c ≤ L*c := dominated c
    _ ≤ L*(38*n) := Nat.mul_le_mul_left L cn
    _ = 38*L*n := by ac_rfl
    _ < V B := small

theorem low_of_original_at_target {P : ℕ → Prop} {V : ℕ → ℕ} {L B n : ℕ}
    (interval : IdentityInterval P) (dominated : ∀ c, V c ≤ L*c)
    (atParent : V B=B)
    (original : ∀ c : ℕ, 0<c → c%9=1 → V c<V B → (P c ↔ P (9*c-1)))
    (positive : 0<n) (small : 38*L*n<B) : P n ↔ P 1 := by
  apply low_of_original_budget interval dominated original positive
  rwa [atParent]

def multiplier : ℕ := 1769481
def wallet : ℕ := 38*multiplier

theorem wallet_value : wallet=67240278 := by decide
theorem multiplier_positive : 0 < (multiplier : ℕ) := by decide

/-- One reusable rank operator; the cheap set may be the full target class
or a decidable sparse subset. -/
def rankFor (cheap : ℕ → Bool) (c : ℕ) : ℕ := if cheap c then c else multiplier*c

theorem rankFor_le (cheap : ℕ → Bool) (c : ℕ) : rankFor cheap c ≤ multiplier*c := by
  unfold rankFor
  split
  · exact Nat.le_mul_of_pos_left _ multiplier_positive
  · exact le_rfl

theorem rankFor_target {cheap : ℕ → Bool} {B : ℕ} (target : cheap B=true) :
    rankFor cheap B=B := by
  unfold rankFor
  rw [target]
  rfl

def fullCheap (c : ℕ) : Bool := c%144==10
def fullRank : ℕ → ℕ := rankFor fullCheap

theorem fullRank_target {B : ℕ} (target : B%144=10) : fullRank B=B := by
  exact rankFor_target (beq_iff_eq.mpr target)

theorem formula_bound_core {V : ℕ → ℕ}
    (formula : ∀ c, V c = if c%144=10 then c else multiplier*c) (c : ℕ) :
    V c ≤ multiplier*c := by
  rw [formula c]
  split
  · exact Nat.le_mul_of_pos_left _ multiplier_positive
  · exact le_rfl

theorem formula_target_core {V : ℕ → ℕ} {B : ℕ}
    (formula : ∀ c, V c = if c%144=10 then c else multiplier*c)
    (target : B%144=10) : V B=B := by
  rw [formula B,ite_eq_left target]

/-- Shrinking the cheap set raises prices. This comparison does not, by
itself, transport a proof expecting the stronger original-Below context. -/
theorem rankFor_mono {small large : ℕ → Bool}
    (subset : ∀ c, small c=true → large c=true) (c : ℕ) :
    rankFor large c ≤ rankFor small c := by
  by_cases cheap : small c=true
  · rw [rankFor_target cheap,rankFor_target (subset c cheap)]
  · have no : small c=false := Bool.eq_false_iff.mpr cheap
    unfold rankFor
    rw [no]
    exact rankFor_le large c

theorem rankFor_other {cheap : ℕ → Bool} {B : ℕ} (other : cheap B=false) :
    rankFor cheap B=multiplier*B := by
  unfold rankFor
  rw [other]
  rfl

theorem below_restrict_cheap_set {Q : ℕ → Prop} {small large : ℕ → Bool} {B : ℕ}
    (subset : ∀ c, small c=true → large c=true) (member : small B=true)
    (below : ∀ c, 0<c → c%9=1 → rankFor large c<rankFor large B → Q c) :
    ∀ c, 0<c → c%9=1 → rankFor small c<rankFor small B → Q c := by
  intro c positive admitted request
  apply below c positive admitted
  rw [rankFor_target (subset B member)]
  rw [rankFor_target member] at request
  exact (rankFor_mono subset c).trans_lt request

/-- A noncheap parent has the richer C*B wallet, so the C price bound
cancels and the ordinary 38-interval below B is available. -/
theorem low_noncheap38 {P : ℕ → Prop} (cheap : ℕ → Bool) {B n : ℕ}
    (interval : IdentityInterval P) (other : cheap B=false)
    (below : ∀ c, 0<c → c%9=1 → rankFor cheap c<rankFor cheap B → (P c ↔ P (9*c-1)))
    (positive : 0<n) (small : 38*n<B) : P n ↔ P 1 := by
  apply low_of_original_budget interval (rankFor_le cheap) below positive
  rw [rankFor_other other]
  calc
    38*multiplier*n = multiplier*(38*n) := by ac_rfl
    _ < multiplier*B := Nat.mul_lt_mul_of_pos_left small multiplier_positive

/-- The wallet coefficient needed by the r=58 ordinary lower-arm chain. -/
theorem lower_gap58 : 27*wallet*3^58+(27*wallet+2) < 128*4^58 := by decide +kernel

theorem lower_funded_generic (B a U W M : ℕ) (positive : 0<a)
    (profile : 27*B+2=128*U*a)
    (gap : 27*M*W+(27*M+2)<128*U) : M*(1+W*a)<B := by
  have scaled := Nat.mul_lt_mul_of_pos_right gap positive
  have constant := Nat.mul_le_mul_left (27*M+2) (show 1≤a from positive)
  nlinarith only [scaled,constant,profile]

theorem lower_funded58 (B a : ℕ) (positive : 0<a)
    (profile : 27*B+2=128*4^58*a) : wallet*(1+3^58*a)<B :=
  lower_funded_generic B a (4^58) (3^58) wallet positive profile lower_gap58

theorem lower_coordinates120 {h u w : ℕ} (height : 120≤h) (positive : 0<w)
    (profile : 27*u+1=4*2^h*w) :
    ∃ a, 0<a ∧ 27*(2*u)+2=128*4^58*a := by
  let q := h-120
  have he : h=120+q := by omega
  refine ⟨2^q*w,Nat.mul_pos (pow_pos (by decide) _) positive,?_⟩
  have coefficient : (4:ℕ)*2^120=64*4^58 := by decide
  have scaled : 27*u+1=64*4^58*(2^q*w) := by
    rw [he,pow_add] at profile
    calc
      27*u+1=4*(2^120*2^q)*w := profile
      _ = (4*2^120)*(2^q*w) := by ring
      _ = 64*4^58*(2^q*w) := by rw [coefficient]
  nlinarith only [scaled]

theorem lower_paid120 {h u w : ℕ} (height : 120≤h) (positive : 0<w)
    (profile : 27*u+1=4*2^h*w) :
    ∃ a, 0<a ∧ 27*(2*u)+2=128*4^58*a ∧ wallet*(1+3^58*a)<2*u := by
  obtain ⟨a,pa,ha⟩ := lower_coordinates120 height positive profile
  exact ⟨a,pa,ha,lower_funded58 (2*u) a pa ha⟩

#print axioms low_of_original_budget
#print axioms rankFor_le
#print axioms lower_gap58
#print axioms lower_paid120

end PrincipiaOneFamily.OriginalBelowWallet38

namespace CollatzConjecture.TriplingOriginalBelowWallet38
open PrincipiaOneFamily.OriginalBelowWallet38

/-- Identity prices satisfy the accepted M9 interval's complete price
interface, with no rank-compatibility or global agreement hypothesis. -/
theorem identity_prices : TriplingChargedClassRank.Prices
    TriplingClockTwoNine.marks (fun c : ℕ => c) := by
  intro x k permitted
  exact le_rfl

theorem identity_interval {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) : IdentityInterval P := by
  intro C n positive small below
  exact TriplingClockTwoNineVerified.interval (V := fun c : ℕ => c)
    hp identity_prices below positive small

/-- The same original induction hypothesis at B buys the entire local
38L interval below V(B). The synthetic identity parent is only a wallet. -/
theorem low_of_originalBelow_budget {P : ℕ → Prop} {V : ℕ → ℕ} {L B n : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (dominated : ∀ c, V c≤L*c)
    (below : TriplingAgreementBelowWith V P B) (positive : 0<n)
    (small : 38*L*n<V B) : P n ↔ P 1 :=
  low_of_original_budget (identity_interval hp) dominated below positive small

theorem low_of_originalBelow {P : ℕ → Prop} {V : ℕ → ℕ} {L B n : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (dominated : ∀ c, V c≤L*c)
    (atParent : V B=B) (below : TriplingAgreementBelowWith V P B)
    (positive : 0<n) (small : 38*L*n<B) : P n ↔ P 1 :=
  low_of_original_at_target (identity_interval hp) dominated atParent below positive small

/-- Exact formula adapter for the full last-family rank, independent of
which canonical module ultimately owns that rank's declaration. -/
theorem full_formula_bound {V : ℕ → ℕ}
    (formula : ∀ c, V c = if c%144=10 then c else multiplier*c) (c : ℕ) :
    V c ≤ multiplier*c := formula_bound_core formula c

theorem full_formula_target {V : ℕ → ℕ} {B : ℕ}
    (formula : ∀ c, V c = if c%144=10 then c else multiplier*c)
    (target : B%144=10) : V B=B := formula_target_core formula target

theorem low_full_formula {P : ℕ → Prop} {V : ℕ → ℕ} {B n : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (formula : ∀ c, V c = if c%144=10 then c else multiplier*c)
    (target : B%144=10) (below : TriplingAgreementBelowWith V P B)
    (positive : 0<n) (small : wallet*n<B) : P n ↔ P 1 := by
  exact low_of_originalBelow hp (full_formula_bound formula)
    (full_formula_target formula target) below positive small

/-- Sparse cheap sets use the exact same wallet, from their own original
Below hypothesis. There is no transfer through the stronger full-F Below. -/
theorem low_cheap_set {P : ℕ → Prop} (cheap : ℕ → Bool) {B n : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (member : cheap B=true)
    (below : TriplingAgreementBelowWith (rankFor cheap) P B)
    (positive : 0<n) (small : wallet*n<B) : P n ↔ P 1 :=
  low_of_originalBelow hp (rankFor_le cheap) (rankFor_target member)
    below positive small

/-- At a noncheap parent the rank wallet can be stronger. This version
keeps V(B) explicitly and needs no membership assumption. -/
theorem low_cheap_set_budget {P : ℕ → Prop} (cheap : ℕ → Bool) {B n : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (rankFor cheap) P B)
    (positive : 0<n) (small : wallet*n<rankFor cheap B) : P n ↔ P 1 :=
  low_of_originalBelow_budget hp (rankFor_le cheap) below positive small

theorem low_noncheap {P : ℕ → Prop} (cheap : ℕ → Bool) {B n : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (other : cheap B=false)
    (below : TriplingAgreementBelowWith (rankFor cheap) P B)
    (positive : 0<n) (small : 38*n<B) : P n ↔ P 1 :=
  low_noncheap38 cheap (identity_interval hp) other below positive small

#print axioms identity_prices
#print axioms low_of_originalBelow
#print axioms low_full_formula
#print axioms low_cheap_set

end CollatzConjecture.TriplingOriginalBelowWallet38
